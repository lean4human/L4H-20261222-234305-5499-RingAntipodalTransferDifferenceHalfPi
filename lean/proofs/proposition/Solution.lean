import Target

open MeasureTheory intervalIntegral

noncomputable def negFrequency (d : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (((-((d : ℝ)*θ) : ℝ) : ℂ) * Complex.I)

theorem negFrequency_continuous (d : ℤ) : Continuous (negFrequency d) := by
  unfold negFrequency
  fun_prop

theorem negFrequency_append (d : ℤ) (θ ψ : ℝ) :
    negFrequency d (θ+ψ) = negFrequency d θ * negFrequency d ψ := by
  unfold negFrequency
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem negFrequency_pi (d : ℤ) : negFrequency d Real.pi = (-1 : ℂ)^(-d) := by
  unfold negFrequency
  have h : (((-((d:ℝ)*Real.pi) : ℝ) : ℂ) * Complex.I)
      = ((-d : ℤ) : ℂ) * (↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem negFrequency_semicircle_of_ne_zero {d : ℤ} (hd : d ≠ 0) (φ : ℝ) :
    (∫ θ in φ..φ+Real.pi, negFrequency d θ) =
      (negFrequency d (φ+Real.pi) - negFrequency d φ) / (-((d : ℤ) : ℂ)*Complex.I) := by
  let a : ℂ := -((d : ℤ) : ℂ)*Complex.I
  have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hd)) Complex.I_ne_zero
  have hD (x : ℝ) : HasDerivAt (fun y => negFrequency d y / a) (negFrequency d x) x := by
    have hL : HasDerivAt (fun y : ℝ => a*(y : ℂ)) a x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul a)
    have hE : ∀ y : ℝ, a*(y : ℂ) = (((-((d:ℝ)*y) : ℝ) : ℂ) * Complex.I) := by
      intro y
      dsimp [a]
      push_cast
      ring
    have hh := hL.cexp.div_const a
    simp only [hE, mul_div_cancel_right₀ _ ha] at hh
    exact hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    ((negFrequency_continuous d).intervalIntegrable _ _), sub_div]

theorem negFrequency_semicircle_even {d : ℤ} (hd : d ≠ 0) (he : Even d) (φ : ℝ) :
    (∫ θ in φ..φ+Real.pi, negFrequency d θ) = 0 := by
  rw [negFrequency_semicircle_of_ne_zero hd, negFrequency_append, negFrequency_pi,
    he.neg.neg_one_zpow, mul_one, sub_self, zero_div]

theorem negFrequency_semicircle_odd {d : ℤ} (ho : Odd d) (φ : ℝ) :
    (∫ θ in φ..φ+Real.pi, negFrequency d θ) =
      2 * negFrequency d φ / (((d : ℤ) : ℂ)*Complex.I) := by
  have hd : d ≠ 0 := by
    intro he
    subst d
    exact (by decide : ¬ Odd (0 : ℤ)) ho
  rw [negFrequency_semicircle_of_ne_zero hd, negFrequency_append, negFrequency_pi,
    ho.neg.neg_one_zpow, neg_mul, div_neg_eq_neg_div, ← neg_div]
  congr 1
  ring

theorem negFrequency_semicircle_zero (φ : ℝ) :
    (∫ θ in φ..φ+Real.pi, negFrequency 0 θ) = ↑Real.pi := by
  simp [negFrequency, intervalIntegral.integral_const, add_sub_cancel_left]

theorem negFrequency_pi_half_of_odd {d : ℤ} (ho : Odd d) :
    negFrequency d (Real.pi / 2) =
      - (↑(Real.sin ((d : ℝ)*(Real.pi/2))) : ℂ) * Complex.I := by
  unfold negFrequency
  rw [Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hc : Real.cos ((d : ℝ)*(Real.pi/2)) = 0 := by
    obtain ⟨k,hk⟩ := ho
    rw [hk]
    push_cast
    have he : ((2 : ℝ) * k + 1) * (Real.pi / 2) = Real.pi/2 + k*Real.pi := by ring
    rw [he, Real.cos_add, Real.cos_pi_div_two, Real.sin_int_mul_pi]
    ring
  rw [hc]
  simp

noncomputable def ringProduct (c : ℤ → ℂ) (m n : ℤ) (θ : ℝ) : ℂ :=
   starRingEnd ℂ (c m) * c n *
    (negFrequency (m^2-n^2) (Real.pi/2) * negFrequency (m-n) θ)

theorem ringProduct_continuous (c : ℤ → ℂ) (m n : ℤ) :
    Continuous (ringProduct c m n) := by
  unfold ringProduct
  exact continuous_const.mul (continuous_const.mul (negFrequency_continuous _))

theorem ringProduct_integral (c : ℤ → ℂ) (m n : ℤ) (φ : ℝ) :
    (∫ θ in φ..φ+Real.pi, (ringProduct c m n θ).re) =
    (starRingEnd ℂ (c m) * c n * (negFrequency (m^2-n^2) (Real.pi/2)) *
      (∫ θ in φ..φ+Real.pi, negFrequency (m-n) θ)).re := by
  change (∫ θ in φ..φ+Real.pi, Complex.reCLM (ringProduct c m n θ)) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm ((ringProduct_continuous c m n).intervalIntegrable _ _)]
  unfold ringProduct
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_const_mul, Complex.reCLM_apply]

theorem ringTransfer_difference_term (c : ℤ → ℂ) (φ : ℝ) (m n : ℤ) :
    (1/2 : ℝ) * (((m+n : ℤ):ℝ)*Real.sinc (Real.pi/2*((m^2-n^2 : ℤ):ℝ)) *
      (starRingEnd ℂ (c m)*c n*negFrequency (m-n) φ).re -
      ((m+n : ℤ):ℝ)*Real.sinc (Real.pi/2*((m^2-n^2 : ℤ):ℝ)) *
      (starRingEnd ℂ (c m)*c n*negFrequency (m-n) (φ+Real.pi)).re) =
      (if n = m then Complex.normSq (c m) else 0) -
       (1/Real.pi) * (∫ θ in φ..φ+Real.pi, (ringProduct c m n θ).re) := by
  rw [ringProduct_integral]
  by_cases he : n=m
  · subst n
    rw [ite_eq_left rfl, sub_self, sub_self, negFrequency_semicircle_zero]
    simp [negFrequency, ← Complex.normSq_eq_conj_mul_self, Complex.mul_re]
    field_simp [Real.pi_ne_zero]
    ring
  rw [ite_eq_right he]
  rcases Int.even_or_odd (m-n) with hp | hp
  · rw [negFrequency_append, negFrequency_pi, hp.neg.neg_one_zpow, mul_one,
      sub_self, mul_zero, negFrequency_semicircle_even (sub_ne_zero.mpr (Ne.symm he)) hp]
    simp
  · have hsum : m+n ≠ 0 := by
      intro h
      rw [Int.odd_iff] at hp
      omega
    have hsqne : m^2-n^2 ≠ 0 := by
      rw [show m^2-n^2 = (m-n)*(m+n) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm he)) hsum
    have ho : Odd (m^2-n^2) := by
      rw [show m^2-n^2 = (m-n)*(m+n) by ring]
      exact hp.mul (by rw [Int.odd_iff] at hp ⊢; omega)
    have hrealne : Real.pi/2 * ((m^2-n^2 : ℤ):ℝ) ≠ 0 := by
      exact mul_ne_zero (div_ne_zero Real.pi_ne_zero (by norm_num)) (by exact_mod_cast hsqne)
    let s := Real.sin (((m^2-n^2:ℤ):ℝ)*(Real.pi/2))
    have hsinc : ((m+n : ℤ):ℝ)*Real.sinc (Real.pi/2*((m^2-n^2 : ℤ):ℝ)) =
      2 * s / (Real.pi * ((m-n:ℤ):ℝ)) := by
      rw [Real.sinc_of_ne_zero hrealne]
      have h : ((m^2-n^2:ℤ):ℝ) = ((m-n:ℤ):ℝ) * ((m+n:ℤ):ℝ) := by exact_mod_cast (show m^2-n^2 = (m-n)*(m+n) by ring)
      rw [h,show Real.pi/2 * (((m-n:ℤ):ℝ)*((m+n:ℤ):ℝ)) = ((m^2-n^2:ℤ):ℝ)*(Real.pi/2) by rw [h];ring]
      unfold s
      rw [h]
      have hmn : (((m-n:ℤ):ℝ)) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (Ne.symm he))
      have hsm : (((m+n:ℤ):ℝ)) ≠ 0 := by exact_mod_cast hsum
      field_simp
    rw [hsinc, negFrequency_append, negFrequency_pi, hp.neg.neg_one_zpow, mul_neg_one,
      mul_neg, Complex.neg_re, negFrequency_semicircle_odd hp, negFrequency_pi_half_of_odd ho]
    have hdc : ((m-n:ℤ):ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (Ne.symm he))
    have hf : starRingEnd ℂ (c m) * c n * (-(↑s : ℂ)*Complex.I) *
        (2*negFrequency (m-n) φ / (((m-n:ℤ):ℂ)*Complex.I)) =
      - (↑(2*s / ((m-n:ℤ):ℝ)) : ℂ) *
        (starRingEnd ℂ (c m)*c n*negFrequency (m-n) φ) := by
      push_cast
      field_simp
    rw [hf, neg_mul, Complex.neg_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp
    ring

theorem ringDensity_expand (N : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    Complex.normSq (ringInitialWave N c (Real.pi/2) θ) =
     (1/(2*Real.pi)) * ∑ m ∈ Finset.Icc (-(N:ℤ)) N,
       ∑ n ∈ Finset.Icc (-(N:ℤ)) N, (ringProduct c m n θ).re := by
  unfold ringInitialWave
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  have hs : Real.sqrt (2*Real.pi) ≠ 0 := by positivity
  have hnorm : (Real.sqrt (2*Real.pi))⁻¹ * (Real.sqrt (2*Real.pi))⁻¹ = 1/(2*Real.pi) := by
    have h := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
    field_simp [hs, Real.pi_ne_zero]
    linarith [h]
  rw [hnorm]
  congr 1
  rw [← Complex.ofReal_re (Complex.normSq _), Complex.normSq_eq_conj_mul_self,
    map_sum, Finset.sum_mul_sum]
  simp_rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  unfold ringProduct negFrequency
  rw [← Complex.exp_add]
  have harg :
      (((m : ℝ) * θ + (m : ℝ)^2 * (Real.pi/2) : ℝ) : ℂ) * (-Complex.I)
        + (((n : ℝ) * θ + (n : ℝ)^2 * (Real.pi/2) : ℝ) : ℂ) * Complex.I =
      ((-((((m^2-n^2 : ℤ) : ℝ) * (Real.pi/2))) : ℝ) : ℂ) * Complex.I
        + ((-((((m-n : ℤ) : ℝ) * θ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [← harg, Complex.exp_add]
  ring

theorem ringSum_if_diag (N : ℕ) (c : ℤ → ℂ) :
    (∑ m ∈ Finset.Icc (-(N:ℤ)) N,
      ∑ n ∈ Finset.Icc (-(N:ℤ)) N, if n=m then Complex.normSq (c m) else 0) =
      ∑ m ∈ Finset.Icc (-(N:ℤ)) N, Complex.normSq (c m) := by
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_eq_single_of_mem m hm (by intro n _ he; simp [he]), ite_eq_left rfl]

theorem ringDensity_integral (N : ℕ) (c : ℤ → ℂ) (φ : ℝ) :
    (∫ θ in φ..φ+Real.pi, Complex.normSq (ringInitialWave N c (Real.pi/2) θ)) =
     (1/(2*Real.pi)) * (∑ m ∈ Finset.Icc (-(N:ℤ)) N,
       ∑ n ∈ Finset.Icc (-(N:ℤ)) N, ∫ θ in φ..φ+Real.pi, (ringProduct c m n θ).re) := by
  simp_rw [ringDensity_expand]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hf (m n : ℤ) : Continuous fun θ => (ringProduct c m n θ).re :=
    Complex.continuous_re.comp (ringProduct_continuous c m n)
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    exact intervalIntegral.integral_finsetSum (fun n _ => (hf m n).intervalIntegrable _ _)
  · intro m _
    exact (continuous_finsetSum _ (fun n _ => hf m n)).intervalIntegrable _ _

theorem wishpool_solution : wishpool_target_prop := by
  intro N c φ hnorm
  rw [ringDensity_integral]
  have hpi : Real.pi/2/Real.pi = (1/2 : ℝ) := by field_simp
  unfold ringTransfer
  rw [hpi, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hf (d : ℤ) (θ : ℝ) :
      Complex.exp (((-((d:ℝ)*θ) : ℝ) : ℂ)*Complex.I) = negFrequency d θ := rfl
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, hf]
  simp_rw [ringTransfer_difference_term, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [ringSum_if_diag, hnorm]
  ring
