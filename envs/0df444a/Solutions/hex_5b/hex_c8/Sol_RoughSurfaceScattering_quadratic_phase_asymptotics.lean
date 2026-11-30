-- Prove2me | solution 1 for RoughSurfaceScattering.quadratic_phase_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T07:51:26.984487+00:00
-- url     : https://prove2.me/submissions/9430c08c-6638-43dd-a649-03bf43970081

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology



lemma norm_cexp_gauss (b : ℂ) (hb : 0 ≤ b.re) (s : ℝ) : ‖Complex.exp (-b * (s : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have : (-b * (s : ℂ) ^ 2).re = -(b.re * s ^ 2) := by
    rw [← Complex.ofReal_pow, neg_mul, Complex.neg_re, Complex.re_mul_ofReal]
  rw [this, Real.exp_le_one_iff]
  have := sq_nonneg s
  nlinarith

lemma integral_inv_sq (R T : ℝ) (hR : 0 < R) (hRT : R ≤ T) :
    ∫ s in R..T, (s ^ 2)⁻¹ = R⁻¹ - T⁻¹ := by
  have h : ∀ s ∈ Set.uIcc R T, HasDerivAt (fun s : ℝ => -s⁻¹) ((s ^ 2)⁻¹) s := by
    intro s hs
    rw [Set.uIcc_of_le hRT] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have := (hasDerivAt_inv hs0).neg
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · ring
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hRT]
    exact (continuousOn_pow 2).inv₀ fun s hs => pow_ne_zero 2 (by linarith [hs.1])

/-- uniform tail bound for Gaussian / Fresnel integrals -/
lemma gauss_tail (b : ℂ) (hb : 0 ≤ b.re) (hb0 : b ≠ 0) (R T : ℝ) (hR : 0 < R) (hRT : R ≤ T) :
    ‖∫ s in R..T, Complex.exp (-b * (s : ℂ) ^ 2)‖ ≤ 1 / (‖b‖ * R) := by
  have hpos : ∀ s ∈ Set.uIcc R T, 0 < s := fun s hs => by
    rw [Set.uIcc_of_le hRT] at hs; linarith [hs.1]
  set u : ℝ → ℂ := fun s => -1 / (2 * b * s)
  set u' : ℝ → ℂ := fun s => 1 / (2 * b * (s : ℂ) ^ 2)
  set v : ℝ → ℂ := fun s => Complex.exp (-b * (s : ℂ) ^ 2)
  set v' : ℝ → ℂ := fun s => Complex.exp (-b * (s : ℂ) ^ 2) * (-2 * b * s)
  have hu : ∀ s ∈ Set.uIcc R T, HasDerivAt u (u' s) s := by
    intro s hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (hpos s hs).ne'
    have h1 : HasDerivAt (fun s : ℝ => 2 * b * (s : ℂ)) (2 * b) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (2 * b)
    have h2 := (hasDerivAt_const s (-1 : ℂ)).div h1 (mul_ne_zero (mul_ne_zero two_ne_zero hb0) hs0)
    refine h2.congr_deriv ?_
    simp only [u']
    field_simp
    ring
  have hv : ∀ s ∈ Set.uIcc R T, HasDerivAt v (v' s) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -b * (s : ℂ) ^ 2) (-b * (2 * (s : ℂ))) s := by
      have := (((hasDerivAt_id s).ofReal_comp).pow 2).const_mul (-b)
      simpa using this
    exact h1.cexp.congr_deriv (by simp only [v']; ring)
  have hu'i : IntervalIntegrable u' volume R T := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (by fun_prop) fun s hs => ?_
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (hpos s hs).ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero hb0) (pow_ne_zero 2 hs0)
  have hv'i : IntervalIntegrable v' volume R T := Continuous.intervalIntegrable (by fun_prop) _ _
  have heq : ∫ s in R..T, Complex.exp (-b * (s : ℂ) ^ 2) = ∫ s in R..T, u s * v' s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (hpos s hs).ne'
    simp only [u, v']
    field_simp
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'i hv'i]
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hT : 0 < T := by linarith
  have hu_n : ∀ s : ℝ, 0 < s → ‖u s‖ = 1 / (2 * ‖b‖ * s) := by
    intro s hs
    simp only [u, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
    norm_num
  have hu'_n : ∀ s : ℝ, 0 < s → ‖u' s‖ = (2 * ‖b‖)⁻¹ * (s ^ 2)⁻¹ := by
    intro s hs
    simp only [u', norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
    norm_num
    ring
  have e1 : ‖u T * v T‖ ≤ 1 / (2 * ‖b‖ * T) := by
    rw [norm_mul, hu_n T hT]
    exact mul_le_of_le_one_right (by positivity) (norm_cexp_gauss b hb T)
  have e2 : ‖u R * v R‖ ≤ 1 / (2 * ‖b‖ * R) := by
    rw [norm_mul, hu_n R hR]
    exact mul_le_of_le_one_right (by positivity) (norm_cexp_gauss b hb R)
  have e3 : ‖∫ s in R..T, u' s * v s‖ ≤ (2 * ‖b‖)⁻¹ * (R⁻¹ - T⁻¹) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hRT).trans ?_
    rw [← integral_inv_sq R T hR hRT, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hRT ?_ ?_ fun s hs => ?_
    · exact (hu'i.mul_continuousOn (by fun_prop)).norm
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hRT]
      exact continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun s hs =>
        pow_ne_zero 2 (by linarith [hs.1]))
    · have hs0 : 0 < s := by linarith [hs.1]
      rw [norm_mul, hu'_n s hs0]
      exact mul_le_of_le_one_right (by positivity) (norm_cexp_gauss b hb s)
  calc ‖u T * v T - u R * v R - ∫ s in R..T, u' s * v s‖
      ≤ ‖u T * v T‖ + ‖u R * v R‖ + ‖∫ s in R..T, u' s * v s‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 1 / (2 * ‖b‖ * T) + 1 / (2 * ‖b‖ * R) + (2 * ‖b‖)⁻¹ * (R⁻¹ - T⁻¹) := by gcongr
    _ = 1 / (‖b‖ * R) := by field_simp; ring

lemma gauss_window (b : ℂ) (hb : 0 < b.re) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ‖(∫ s in (-A)..B, Complex.exp (-b * (s : ℂ) ^ 2)) - (Real.pi / b) ^ (1 / 2 : ℂ)‖ ≤
      1 / (‖b‖ * A) + 1 / (‖b‖ * B) := by
  have hb0 : b ≠ 0 := fun h => by rw [h, Complex.zero_re] at hb; exact lt_irrefl 0 hb
  set f : ℝ → ℂ := fun s => Complex.exp (-b * (s : ℂ) ^ 2)
  have hfi : Integrable f := integrable_cexp_neg_mul_sq hb
  have hlim : Tendsto (fun T : ℝ => ∫ s in (-T)..T, f s) atTop (𝓝 (∫ s, f s)) :=
    intervalIntegral_tendsto_integral hfi tendsto_neg_atTop_atBot tendsto_id
  rw [← integral_gaussian_complex hb]
  have hint : ∀ p q : ℝ, IntervalIntegrable f volume p q :=
    fun p q => Continuous.intervalIntegrable (by fun_prop) p q
  have hsym : ∀ T : ℝ, ∫ s in (-T)..(-A), f s = ∫ s in A..T, f s := by
    intro T
    have := intervalIntegral.integral_comp_neg (a := A) (b := T) f
    rw [← this]
    simp only [f, Complex.ofReal_neg, neg_sq]
  have hbd : ∀ᶠ T in atTop, ‖(∫ s in (-A)..B, f s) - ∫ s in (-T)..T, f s‖ ≤
      1 / (‖b‖ * A) + 1 / (‖b‖ * B) := by
    filter_upwards [eventually_ge_atTop (max A B)] with T hT
    have hAT : A ≤ T := (le_max_left _ _).trans hT
    have hBT : B ≤ T := (le_max_right _ _).trans hT
    have hsplit : ∫ s in (-T)..T, f s =
        (∫ s in (-T)..(-A), f s) + (∫ s in (-A)..B, f s) + ∫ s in B..T, f s := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    rw [hsplit, hsym T]
    have e : (∫ s in (-A)..B, f s) -
        ((∫ s in A..T, f s) + (∫ s in (-A)..B, f s) + ∫ s in B..T, f s) =
        -((∫ s in A..T, f s) + ∫ s in B..T, f s) := by ring
    rw [e, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (gauss_tail b hb.le hb0 A T hA hAT)
      (gauss_tail b hb.le hb0 B T hB hBT))
  exact le_of_tendsto ((tendsto_const_nhds.sub hlim).norm) hbd

theorem fresnel_bound (lam : ℝ) (hlam : 0 < lam) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ‖(∫ s in (-A)..B, Complex.exp (-(Complex.I * lam) * (s : ℂ) ^ 2)) -
      (Real.sqrt (Real.pi / lam) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))‖ ≤
      1 / (lam * A) + 1 / (lam * B) := by
  set b : ℝ → ℂ := fun ε => (ε : ℂ) + Complex.I * lam
  have hbn : ∀ ε : ℝ, lam ≤ ‖b ε‖ := fun ε => by
    have := Complex.abs_im_le_norm (b ε)
    simp only [b, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.ofReal_im,
      add_zero] at this
    rwa [abs_of_pos hlam] at this
  have hb0 : ∀ ε : ℝ, b ε ≠ 0 := fun ε h => by
    have := hbn ε; rw [h, norm_zero] at this; linarith
  set F : ℝ → ℂ := fun ε =>
    (∫ s in (-A)..B, Complex.exp (-b ε * (s : ℂ) ^ 2)) - (Real.pi / b ε) ^ (1 / 2 : ℂ)
  have hFb : ∀ ε : ℝ, 0 < ε → ‖F ε‖ ≤ 1 / (lam * A) + 1 / (lam * B) := by
    intro ε hε
    have hre : 0 < (b ε).re := by simp [b, hε]
    refine (gauss_window (b ε) hre A B hA hB).trans ?_
    have h1 : 1 / (‖b ε‖ * A) ≤ 1 / (lam * A) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (hbn ε) hA.le)
    have h2 : 1 / (‖b ε‖ * B) ≤ 1 / (lam * B) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (hbn ε) hB.le)
    linarith
  -- continuity of `F` at `0`
  have hslit : (Real.pi : ℂ) / b 0 ∈ Complex.slitPlane := by
    have e : (Real.pi : ℂ) / b 0 = ((Real.pi / lam : ℝ) : ℂ) * (-Complex.I) := by
      simp only [b, Complex.ofReal_zero, zero_add]
      have : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
      rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero this)]
      push_cast
      rw [show (Real.pi : ℂ) / lam * -Complex.I * (Complex.I * lam) =
        Real.pi * (lam / lam) * (-(Complex.I * Complex.I)) by ring, div_self this, Complex.I_mul_I]
      ring
    rw [e, Complex.mem_slitPlane_iff]
    right
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, Complex.I_im,
      Complex.neg_re, Complex.I_re, zero_mul, add_zero, neg_zero]
    have : 0 < Real.pi / lam := by positivity
    linarith
  have hFc : ContinuousAt F 0 := by
    have h1 : Continuous fun ε : ℝ => ∫ s in (-A)..B, Complex.exp (-b ε * (s : ℂ) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by simp only [b]; fun_prop) _ _
    have h2 : ContinuousAt (fun ε : ℝ => (Real.pi : ℂ) / b ε) 0 :=
      (continuous_const.continuousAt).div (by simp only [b]; fun_prop) (hb0 0)
    exact h1.continuousAt.sub ((continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit).comp (f := fun ε : ℝ => (Real.pi : ℂ) / b ε) h2)
  have hF0 : ‖F 0‖ ≤ 1 / (lam * A) + 1 / (lam * B) := by
    have ht : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := hFc.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht.norm ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using hFb ε hε
  -- the value at `0`
  have hval : (Real.pi / b 0) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / lam) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4)) := by
    have e : (Real.pi : ℂ) / b 0 = ((Real.pi / lam : ℝ) : ℂ) * (-Complex.I) := by
      simp only [b, Complex.ofReal_zero, zero_add]
      have : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
      rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero this)]
      push_cast
      rw [show (Real.pi : ℂ) / lam * -Complex.I * (Complex.I * lam) =
        Real.pi * (lam / lam) * (-(Complex.I * Complex.I)) by ring, div_self this, Complex.I_mul_I]
      ring
    have hr : 0 < Real.pi / lam := by positivity
    rw [e, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne')
      (neg_ne_zero.mpr Complex.I_ne_zero)), Complex.log_ofReal_mul hr
      (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have : F 0 = (∫ s in (-A)..B, Complex.exp (-(Complex.I * lam) * (s : ℂ) ^ 2)) -
      (Real.sqrt (Real.pi / lam) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4)) := by
    simp only [F, hval]
    simp [b]
  rw [← this]
  exact hF0


/-- integration by parts away from the stationary point `0` -/
lemma quad_outer (μ x : ℝ) (hμ : 0 < μ) (hx : 0 < x) (w w' : ℝ → ℝ) (p q L M : ℝ) (hpq : p ≤ q)
    (h0 : ∀ s ∈ Set.Icc p q, s ≠ 0)
    (hw : ∀ s ∈ Set.Icc p q, HasDerivAt w (w' s) s)
    (hw'c : ContinuousOn w' (Set.Icc p q)) (hwc : ContinuousOn w (Set.Icc p q))
    (hL : ∀ s ∈ Set.Icc p q, |w s| ≤ L * |s|)
    (hM : ∀ s ∈ Set.Icc p q, |w' s * s - w s| ≤ M * s ^ 2) :
    ‖∫ s in p..q, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (w s : ℂ)‖ ≤
      (2 * L + M * (q - p)) / (2 * μ * x) := by
  have hk : (-2 * Complex.I * (μ * x : ℂ)) ≠ 0 := by
    have : (μ * x : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hμ hx).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) this
  set K : ℂ := -2 * Complex.I * (μ * x : ℂ)
  have hKn : ‖K‖ = 2 * μ * x := by
    simp only [K, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hμ,
      abs_of_pos hx]
    ring
  set u : ℝ → ℂ := fun s => ((w s / s : ℝ) : ℂ) / K
  set u' : ℝ → ℂ := fun s => (((w' s * s - w s) / s ^ 2 : ℝ) : ℂ) / K
  set v : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2)
  set v' : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (K * s)
  have hu : ∀ s ∈ Set.uIcc p q, HasDerivAt u (u' s) s := by
    intro s hs
    rw [Set.uIcc_of_le hpq] at hs
    have := (((hw s hs).div (hasDerivAt_id s) (h0 s hs)).ofReal_comp).div_const K
    refine this.congr_deriv ?_
    simp only [u', id]
    congr 2
    field_simp
  have hv : ∀ s ∈ Set.uIcc p q, HasDerivAt v (v' s) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -(Complex.I * (μ * x)) * (s : ℂ) ^ 2)
        (-(Complex.I * (μ * x)) * (2 * (s : ℂ))) s := by
      have := (((hasDerivAt_id s).ofReal_comp).pow 2).const_mul (-(Complex.I * (μ * x : ℂ)))
      simpa using this
    exact h1.cexp.congr_deriv (by simp only [v', K]; ring)
  have hu'i : IntervalIntegrable u' volume p q := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpq]
    refine (Complex.continuous_ofReal.comp_continuousOn ?_).div_const K
    exact ((hw'c.mul continuousOn_id).sub hwc).div (continuousOn_id.pow 2)
      (fun s hs => pow_ne_zero 2 (h0 s hs))
  have hv'i : IntervalIntegrable v' volume p q := Continuous.intervalIntegrable (by fun_prop) _ _
  have heq : ∫ s in p..q, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (w s : ℂ) =
      ∫ s in p..q, u s * v' s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hpq] at hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast h0 s hs
    simp only [u, v']
    push_cast
    field_simp
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'i hv'i]
  have hvn : ∀ s : ℝ, ‖v s‖ = 1 := by
    intro s
    simp only [v]
    rw [show -(Complex.I * ((μ : ℂ) * (x : ℂ))) * (s : ℂ) ^ 2 = ((-(μ * x * s ^ 2)) : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hun : ∀ s ∈ Set.Icc p q, ‖u s‖ ≤ L / (2 * μ * x) := by
    intro s hs
    simp only [u, norm_div, hKn, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    have hs := abs_pos.mpr (h0 s hs)
    rw [div_le_iff₀ hs]
    exact hL s ‹_›
  have hu'n : ∀ s ∈ Set.Icc p q, ‖u' s‖ ≤ M / (2 * μ * x) := by
    intro s hs
    simp only [u', norm_div, hKn, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    have hs2 : 0 < s ^ 2 := by have := h0 s hs; positivity
    rw [abs_of_pos hs2, div_le_iff₀ hs2]
    exact hM s hs
  have hpI : p ∈ Set.Icc p q := ⟨le_rfl, hpq⟩
  have hqI : q ∈ Set.Icc p q := ⟨hpq, le_rfl⟩
  have hI : ‖∫ s in p..q, u' s * v s‖ ≤ M / (2 * μ * x) * |q - p| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le hpq] at hs
    rw [norm_mul, hvn, mul_one]
    exact hu'n s ⟨hs.1.le, hs.2⟩
  calc ‖u q * v q - u p * v p - ∫ s in p..q, u' s * v s‖
      ≤ ‖u q * v q‖ + ‖u p * v p‖ + ‖∫ s in p..q, u' s * v s‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ L / (2 * μ * x) + L / (2 * μ * x) + M / (2 * μ * x) * |q - p| := by
        rw [norm_mul, norm_mul, hvn, hvn, mul_one, mul_one]
        exact add_le_add (add_le_add (hun q hqI) (hun p hpI)) hI
    _ = (2 * L + M * (q - p)) / (2 * μ * x) := by
        rw [abs_of_nonneg (by linarith)]; field_simp; ring

theorem solution (μ : ℝ) (hμ : 0 < μ) (σ1 σ2 η : ℝ) (h1 : 0 < σ1) (h2 : 0 < σ2)
    (hη : 0 < η) (G : ℝ → ℝ) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.Ioo (-σ1 - η) (σ2 + η))) :
    Filter.Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) *
        (∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (G s : ℂ)) -
        ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4)))
      Filter.atTop (nhds 0) := by
  set U := Set.Ioo (-σ1 - η) (σ2 + η) with hUdef
  set I := Set.Icc (-σ1) σ2 with hIdef
  have hUo : IsOpen U := isOpen_Ioo
  have hIU : I ⊆ U := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hG1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv G) U := hG.deriv_of_isOpen hUo (by simp)
  have hG2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv G)) U := hG1.deriv_of_isOpen hUo (by simp)
  have hdG : ∀ s ∈ U, HasDerivAt G (deriv G s) s := fun s hs =>
    ((hG.differentiableOn (by simp)) s hs).differentiableAt (hUo.mem_nhds hs) |>.hasDerivAt
  have hdG1 : ∀ s ∈ U, HasDerivAt (deriv G) (deriv (deriv G) s) s := fun s hs =>
    ((hG1.differentiableOn (by simp)) s hs).differentiableAt (hUo.mem_nhds hs) |>.hasDerivAt
  obtain ⟨L0, hL0⟩ := (isCompact_Icc (a := -σ1) (b := σ2)).exists_bound_of_continuousOn
    (hG1.continuousOn.mono hIU)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -σ1) (b := σ2)).exists_bound_of_continuousOn
    (hG2.continuousOn.mono hIU)
  set L := max L0 0
  set M := max M0 0
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  set w : ℝ → ℝ := fun s => G s - G 0
  -- first-order Taylor
  have hL : ∀ s ∈ I, |w s| ≤ L * |s| := by
    intro s hs
    have := (convex_Icc (-σ1) σ2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G) (f' := deriv G) (C := L)
      (fun r hr => (hdG r (hIU hr)).hasDerivWithinAt)
      (fun r hr => (hL0 r hr).trans (le_max_left _ _)) h0I hs
    simpa [w, Real.norm_eq_abs] using this
  -- second-order Taylor
  have hM : ∀ s ∈ I, |deriv G s * s - w s| ≤ M * s ^ 2 := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ I := Set.uIcc_subset_Icc h0I hs
    set k : ℝ → ℝ := fun r => deriv G r * r - (G r - G 0)
    have hk : ∀ r ∈ Set.uIcc 0 s, HasDerivWithinAt k (deriv (deriv G) r * r) (Set.uIcc 0 s) r := by
      intro r hr
      have h := ((hdG1 r (hIU (hsub hr))).mul (hasDerivAt_id r)).sub
        ((hdG r (hIU (hsub hr))).sub_const (G 0))
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp only [id]; ring
    have hb : ∀ r ∈ Set.uIcc 0 s, ‖deriv (deriv G) r * r‖ ≤ M * |s| := by
      intro r hr
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hr' : |r| ≤ |s| := by
        rcases le_total 0 s with h | h
        · rw [Set.uIcc_of_le h] at hr; rw [abs_of_nonneg hr.1, abs_of_nonneg h]; exact hr.2
        · rw [Set.uIcc_of_ge h] at hr
          rw [abs_of_nonpos hr.2, abs_of_nonpos h]; linarith [hr.1]
      exact mul_le_mul ((hM0 r (hsub hr)).trans (le_max_left _ _)) hr' (abs_nonneg _)
        (le_max_right _ _)
    have := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le hk hb
      Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [k, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at this
    simpa [w, sq_abs, pow_two, mul_assoc] using this
  -- bound for the `w` part
  set C1 : ℝ := (2 * L + M * (σ1 + σ2)) / μ
  have hw_cont : ContinuousOn w I := (hG.continuousOn.mono hIU).sub continuousOn_const
  have hw_der : ∀ s ∈ I, HasDerivAt w (deriv G s) s := fun s hs => (hdG s (hIU hs)).sub_const _
  have hI1 : ∀ x : ℝ, 0 < x →
      ‖∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (w s : ℂ)‖ ≤
        C1 / x := by
    intro x hx
    set f : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (w s : ℂ)
    have hfi : ∀ p q, p ∈ I → q ∈ I → IntervalIntegrable f volume p q := by
      intro p q hp hq
      refine ContinuousOn.intervalIntegrable ?_
      have hsub : Set.uIcc p q ⊆ I := Set.uIcc_subset_Icc hp hq
      exact ((by fun_prop : Continuous fun s : ℝ =>
        Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2)).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn (hw_cont.mono hsub))
    have hbd : ∀ ε : ℝ, 0 < ε → ε < min σ1 σ2 → ‖∫ s in (-σ1)..σ2, f s‖ ≤ 2 * L * ε ^ 2 + C1 / x := by
      intro ε hε hεm
      have hε1 : ε < σ1 := lt_of_lt_of_le hεm (min_le_left _ _)
      have hε2 : ε < σ2 := lt_of_lt_of_le hεm (min_le_right _ _)
      have m1 : -ε ∈ I := ⟨by linarith, by linarith⟩
      have m2 : ε ∈ I := ⟨by linarith, by linarith⟩
      have mA : -σ1 ∈ I := ⟨le_rfl, by linarith⟩
      have mB : σ2 ∈ I := ⟨by linarith, le_rfl⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (hfi _ _ mA m1) (hfi _ _ m1 mB),
        ← intervalIntegral.integral_add_adjacent_intervals (hfi _ _ m1 m2) (hfi _ _ m2 mB)]
      have hsubA : Set.Icc (-σ1) (-ε) ⊆ I := Set.Icc_subset_Icc le_rfl (by linarith)
      have hsubB : Set.Icc ε σ2 ⊆ I := Set.Icc_subset_Icc (by linarith) le_rfl
      have o1 := quad_outer μ x hμ hx w (deriv G) (-σ1) (-ε) L M (by linarith)
        (fun s hs => by linarith [hs.2]) (fun s hs => hw_der s (hsubA hs))
        (hG1.continuousOn.mono (hsubA.trans hIU)) (hw_cont.mono hsubA)
        (fun s hs => hL s (hsubA hs)) (fun s hs => hM s (hsubA hs))
      have o3 := quad_outer μ x hμ hx w (deriv G) ε σ2 L M (by linarith)
        (fun s hs => by linarith [hs.1]) (fun s hs => hw_der s (hsubB hs))
        (hG1.continuousOn.mono (hsubB.trans hIU)) (hw_cont.mono hsubB)
        (fun s hs => hL s (hsubB hs)) (fun s hs => hM s (hsubB hs))
      have o2 : ‖∫ s in (-ε)..ε, f s‖ ≤ L * ε * |ε - -ε| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        rw [Set.uIoc_of_le (by linarith)] at hs
        have hsI : s ∈ I := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simp only [f, norm_mul]
        rw [show -(Complex.I * ((μ : ℂ) * (x : ℂ))) * (s : ℂ) ^ 2 = ((-(μ * x * s ^ 2)) : ℝ) *
          Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        refine (hL s hsI).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have hM0' : 0 ≤ M := le_max_right _ _
      have hL0' : 0 ≤ L := le_max_right _ _
      have e1 : (2 * L + M * (-ε - -σ1)) / (2 * μ * x) ≤ C1 / (2 * x) := by
        rw [show C1 / (2 * x) = (2 * L + M * (σ1 + σ2)) / (2 * μ * x) by simp only [C1]; field_simp]
        gcongr; linarith
      have e3 : (2 * L + M * (σ2 - ε)) / (2 * μ * x) ≤ C1 / (2 * x) := by
        rw [show C1 / (2 * x) = (2 * L + M * (σ1 + σ2)) / (2 * μ * x) by simp only [C1]; field_simp]
        gcongr; linarith
      have hab : |ε - -ε| = 2 * ε := by rw [abs_of_pos (by linarith)]; ring
      rw [hab] at o2
      calc ‖(∫ s in (-σ1)..(-ε), f s) + ((∫ s in (-ε)..ε, f s) + ∫ s in ε..σ2, f s)‖
          ≤ ‖∫ s in (-σ1)..(-ε), f s‖ + (‖∫ s in (-ε)..ε, f s‖ + ‖∫ s in ε..σ2, f s‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ C1 / (2 * x) + (L * ε * (2 * ε) + C1 / (2 * x)) :=
            add_le_add (o1.trans e1) (add_le_add o2 (o3.trans e3))
        _ = 2 * L * ε ^ 2 + C1 / x := by field_simp; ring
    have hlim : Tendsto (fun ε : ℝ => 2 * L * ε ^ 2 + C1 / x) (𝓝[>] 0) (𝓝 (C1 / x)) := by
      have : Tendsto (fun ε : ℝ => 2 * L * ε ^ 2 + C1 / x) (𝓝 0) (𝓝 (2 * L * 0 ^ 2 + C1 / x)) :=
        ((continuous_const.mul (continuous_pow 2)).add continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min h1 h2)] with ε hε using hbd ε hε.1 hε.2
  set L0' : ℂ := (Real.sqrt (Real.pi / μ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))
  set K : ℝ := |G 0| * (1 / (μ * σ1) + 1 / (μ * σ2)) + C1
  have hmain : ∀ x : ℝ, 0 < x → ‖(Real.sqrt x : ℂ) *
      (∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (G s : ℂ)) -
      ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))‖ ≤
      K / Real.sqrt x := by
    intro x hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    set e : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2)
    have hec : Continuous e := by fun_prop
    -- the Fresnel part
    have hsub : (Real.sqrt x : ℂ) * ∫ s in (-σ1)..σ2, e s =
        ∫ u in (-(σ1 * Real.sqrt x))..(σ2 * Real.sqrt x),
          Complex.exp (-(Complex.I * μ) * (u : ℂ) ^ 2) := by
      have h := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ => Complex.exp (-(Complex.I * μ) * (u : ℂ) ^ 2)) (c := Real.sqrt x) hs.ne'
        (a := -σ1) (b := σ2)
      have hcongr : ∫ s in (-σ1)..σ2, e s =
          ∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * μ) * ((Real.sqrt x * s : ℝ) : ℂ) ^ 2) := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [e]
        congr 1
        push_cast
        have : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = x := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
        rw [mul_pow, this]
        ring
      rw [hcongr, h, Complex.real_smul]
      have hsc : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      rw [show Real.sqrt x * -σ1 = -(σ1 * Real.sqrt x) by ring,
        show Real.sqrt x * σ2 = σ2 * Real.sqrt x by ring]
      push_cast
      field_simp
    have hfr := fresnel_bound μ hμ (σ1 * Real.sqrt x) (σ2 * Real.sqrt x) (by positivity)
      (by positivity)
    rw [← hsub] at hfr
    -- splitting `G = G 0 + w`
    have hsplit : ∫ s in (-σ1)..σ2, e s * (G s : ℂ) =
        (G 0 : ℂ) * (∫ s in (-σ1)..σ2, e s) + ∫ s in (-σ1)..σ2, e s * (w s : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [w]; push_cast; ring
      · exact (hec.const_mul _).intervalIntegrable _ _
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        exact hec.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hw_cont)
    have hId := hI1 x hx
    have e1 : (Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s * (G s : ℂ)) -
        ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4)) =
        (G 0 : ℂ) * ((Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s) - L0') +
          (Real.sqrt x : ℂ) * ∫ s in (-σ1)..σ2, e s * (w s : ℂ) := by
      rw [hsplit]; simp only [L0']; push_cast; ring
    show ‖(Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s * (G s : ℂ)) -
        ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))‖ ≤ _
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hs]
    have b1 : |G 0| * ‖(Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s) - L0'‖ ≤
        |G 0| * (1 / (μ * σ1) + 1 / (μ * σ2)) / Real.sqrt x := by
      refine (mul_le_mul_of_nonneg_left hfr (abs_nonneg _)).trans (le_of_eq ?_)
      field_simp
    have b2 : Real.sqrt x * ‖∫ s in (-σ1)..σ2, e s * (w s : ℂ)‖ ≤ C1 / Real.sqrt x := by
      refine (mul_le_mul_of_nonneg_left hId hs.le).trans (le_of_eq ?_)
      field_simp
      linear_combination C1 * hss
    calc _ ≤ |G 0| * (1 / (μ * σ1) + 1 / (μ * σ2)) / Real.sqrt x + C1 / Real.sqrt x :=
          add_le_add b1 b2
      _ = K / Real.sqrt x := by simp only [K]; ring
  have hlim : Tendsto (fun x : ℝ => K / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with x hx using hmain x hx
