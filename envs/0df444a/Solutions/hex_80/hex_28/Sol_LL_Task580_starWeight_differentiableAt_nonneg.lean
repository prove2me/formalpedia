-- Prove2me | solution 1 for LL_Task580.starWeight_differentiableAt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:13:57.64232+00:00
-- url     : https://prove2.me/submissions/4bca11d3-fb79-4809-a4df-37b0923b593f

import Mathlib
import Definitions.hex_87.hex_cd.Def_LL_Task580_mconv
import Definitions.hex_02.hex_a2.Def_LL_Task580_eta2
import Definitions.hex_2b.hex_a9.Def_LL_Task580_etaT2
import Definitions.hex_02.hex_ef.Def_LL_Task580_starWeight

namespace Sol_LL_Task580

open LL_Task580 MeasureTheory Set Filter Topology

/-- The derivative of `etaT2`. -/
noncomputable def swD (x : ℝ) : ℝ :=
  if 0 < x then (2 * x - x ^ 3) * Real.exp (-(x ^ 2) / 2) else 0

lemma sw_etaT2_pos {x : ℝ} (hx : 0 < x) : etaT2 x = x ^ 2 * Real.exp (-(x ^ 2) / 2) := by
  simp only [etaT2, if_pos hx]

lemma sw_hasDerivAt_smooth (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2 * Real.exp (-(y ^ 2) / 2))
      ((2 * x - x ^ 3) * Real.exp (-(x ^ 2) / 2)) x := by
  have h := (hasDerivAt_pow 2 x).fun_mul (((hasDerivAt_pow 2 x).fun_neg.div_const 2).exp)
  refine h.congr_deriv ?_
  norm_num
  ring

lemma sw_etaT2_hasDerivAt (x : ℝ) : HasDerivAt etaT2 (swD x) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hev : etaT2 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp only [etaT2, if_neg (not_lt.2 (le_of_lt (Set.mem_Iio.1 hy)))]
    rw [show swD x = 0 by simp only [swD, if_neg (not_lt.2 hx.le)]]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · subst hx
    rw [show swD 0 = 0 by simp [swD], hasDerivAt_iff_isLittleO]
    have h0 : etaT2 0 = 0 := by simp [etaT2]
    have hO : (fun y : ℝ => etaT2 y) =O[𝓝 0] fun y => y ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall (fun y => ?_))
      simp only [etaT2]
      split_ifs with hy
      · have he : Real.exp (-(y ^ 2) / 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg y])
        have he0 := Real.exp_pos (-(y ^ 2) / 2)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg y]
      · simp only [norm_zero]; positivity
    have := hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2))
    simpa [h0] using this
  · have hev : etaT2 =ᶠ[𝓝 x] fun y => y ^ 2 * Real.exp (-(y ^ 2) / 2) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact sw_etaT2_pos hy
    rw [show swD x = (2 * x - x ^ 3) * Real.exp (-(x ^ 2) / 2) by simp only [swD, if_pos hx]]
    exact (sw_hasDerivAt_smooth x).congr_of_eventuallyEq hev

lemma sw_comp (y x : ℝ) : HasDerivAt (fun x => etaT2 (x / y)) (swD (x / y) * (1 / y)) x := by
  have h1 : HasDerivAt etaT2 (swD (x / y)) (x / y) := sw_etaT2_hasDerivAt (x / y)
  have h2 : HasDerivAt (fun x : ℝ => x / y) (1 / y) x := (hasDerivAt_id' x).div_const y
  exact h1.comp x h2

lemma sw_swD_abs (x : ℝ) : |swD x| ≤ 4 := by
  unfold swD
  split_ifs with hx
  · have hu : 0 ≤ x ^ 2 / 2 := by positivity
    have he := Real.quadratic_le_exp_of_nonneg hu
    rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg, abs_mul,
      abs_of_pos (inv_pos.2 (Real.exp_pos _)), ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h1 : |2 * x - x ^ 3| ≤ 2 * x + x ^ 3 := by
      rw [abs_le]; constructor <;> nlinarith [pow_pos hx 3]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (x - 1)), sq_nonneg (x - 1)]
  · simp

lemma sw_etaT2_abs (x : ℝ) : |etaT2 x| ≤ 2 := by
  unfold etaT2
  split_ifs with hx
  · have he := Real.add_one_le_exp (x ^ 2 / 2)
    rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg, abs_mul,
      abs_of_pos (inv_pos.2 (Real.exp_pos _)), ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      abs_of_nonneg (by positivity)]
    nlinarith
  · simp

lemma sw_eta2_zero {y : ℝ} (hy : y ∉ Icc (1 / 4 : ℝ) 1) : eta2 y = 0 := by
  unfold eta2
  split_ifs with h
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have key : Real.log 2 ≤ |Real.log (2 * y)| := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      rcases hy with hy | hy
      · have hl : Real.log (2 * y) < Real.log (1 / 2) := Real.log_lt_log (by positivity) (by linarith)
        rw [one_div, Real.log_inv] at hl
        rw [abs_of_neg (by linarith)]
        linarith
      · have hl : Real.log 2 < Real.log (2 * y) := Real.log_lt_log (by norm_num) (by linarith)
        rw [abs_of_pos (by linarith)]
        linarith
    rw [max_eq_right (by linarith)]
    ring
  · rfl

lemma sw_eta2_abs (t : ℝ) : |eta2 t| ≤ 3 := by
  unfold eta2
  split_ifs
  · have hm0 : 0 ≤ max (Real.log 2 - |Real.log (2 * t)|) 0 := le_max_right _ _
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hm0)]
    have hm : max (Real.log 2 - |Real.log (2 * t)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * t))]) (Real.log_nonneg (by norm_num))
    have : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  · simp

lemma sw_eta2_meas : Measurable eta2 := by
  unfold eta2
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma sw_etaT2_meas : Measurable etaT2 := by
  unfold etaT2
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma sw_swD_meas : Measurable swD := by
  unfold swD
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma sw_mconv_hasDerivAt (x0 : ℝ) :
    HasDerivAt (mconv eta2 etaT2)
      (∫ y in Ioi (0 : ℝ), eta2 y * (swD (x0 / y) * (1 / y)) / y) x0 := by
  have hm1 := sw_eta2_meas
  have hm2 := sw_etaT2_meas
  have hm3 := sw_swD_meas
  set bnd : ℝ → ℝ := (Icc (1 / 4 : ℝ) 1).indicator (fun _ => (192 : ℝ)) with hbnd_def
  have hbnd : Integrable bnd ((volume : Measure ℝ).restrict (Ioi 0)) :=
    ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc).restrict
  set bnd2 : ℝ → ℝ := (Icc (1 / 4 : ℝ) 1).indicator (fun _ => (24 : ℝ)) with hbnd2_def
  have hbnd2 : Integrable bnd2 ((volume : Measure ℝ).restrict (Ioi 0)) :=
    ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc).restrict
  have hinv : ∀ y : ℝ, y ∈ Icc (1 / 4 : ℝ) 1 → 1 / y ≤ 4 := by
    intro y hy
    simp only [mem_Icc] at hy
    rw [div_le_iff₀ (by linarith)]; linarith
  have hF_int : Integrable (fun y => eta2 y * etaT2 (x0 / y) / y)
      ((volume : Measure ℝ).restrict (Ioi 0)) := by
    refine Integrable.mono' hbnd2
      ((by fun_prop : Measurable fun y => eta2 y * etaT2 (x0 / y) / y).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    simp only [mem_Ioi] at hy
    by_cases hyI : y ∈ Icc (1 / 4 : ℝ) 1
    · rw [hbnd2_def, indicator_of_mem hyI, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hy,
        div_eq_mul_one_div _ y]
      have := hinv y hyI
      calc |eta2 y| * |etaT2 (x0 / y)| * (1 / y) ≤ 3 * 2 * 4 := by
            gcongr
            · exact sw_eta2_abs y
            · exact sw_etaT2_abs _
        _ = 24 := by norm_num
    · rw [hbnd2_def, indicator_of_notMem hyI, sw_eta2_zero hyI]
      simp
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ).restrict (Ioi 0)) (s := univ) (x₀ := x0)
    (F := fun x y => eta2 y * etaT2 (x / y) / y)
    (F' := fun x y => eta2 y * (swD (x / y) * (1 / y)) / y) (bound := bnd)
    Filter.univ_mem
    (Eventually.of_forall (fun x =>
      (by fun_prop : Measurable fun y => eta2 y * etaT2 (x / y) / y).aestronglyMeasurable))
    hF_int
    ((by fun_prop : Measurable fun y => eta2 y * (swD (x0 / y) * (1 / y)) / y).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy x _ => by
      simp only [mem_Ioi] at hy
      by_cases hyI : y ∈ Icc (1 / 4 : ℝ) 1
      · rw [hbnd_def, indicator_of_mem hyI, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
          abs_of_pos (one_div_pos.2 hy), abs_of_pos hy, div_eq_mul_one_div _ y]
        have := hinv y hyI
        calc |eta2 y| * (|swD (x / y)| * (1 / y)) * (1 / y) ≤ 3 * (4 * 4) * 4 := by
              gcongr
              · exact sw_eta2_abs y
              · exact sw_swD_abs _
          _ = 192 := by norm_num
      · rw [hbnd_def, indicator_of_notMem hyI, sw_eta2_zero hyI]
        simp))
    hbnd
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun y _ x _ =>
      ((sw_comp y x).const_mul (eta2 y)).div_const y))
  exact key.2

theorem starWeight_differentiableAt_nonneg :
    ∀ s : ℝ, 0 ≤ s → DifferentiableAt ℝ starWeight s := by
  intro s _
  have h := (sw_mconv_hasDerivAt (49 * s)).comp s ((hasDerivAt_id' s).const_mul 49)
  exact h.differentiableAt

end Sol_LL_Task580

open LL_Task580 in
theorem solution :
    ∀ s : ℝ, 0 ≤ s → DifferentiableAt ℝ starWeight s := Sol_LL_Task580.starWeight_differentiableAt_nonneg
