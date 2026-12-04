-- Prove2me | solution 1 for infinitePositiveMeanSuppliesSupportAndInfiniteTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:12:21.429085+00:00
-- url     : https://prove2.me/submissions/e02d5c0e-0464-4788-85fb-0bbb43044dcc

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
theorem solution
    (A : Measure ℝ) [IsProbabilityMeasure A]
    (hMean : (∫⁻ y, ENNReal.ofReal y ∂A) = ⊤) :
    (∃ a : ℝ, 0 < a ∧ a ∈ A.support) ∧
      (∫⁻ s in Ici (0:ℝ), A (Ioi s) ∂volume) = ⊤
 := by
  constructor
  · by_contra h
    have hn : A (Ioi 0) = 0 := measure_mono_null
      (fun x hx hmem => h ⟨x,hx,hmem⟩) (Measure.measure_compl_support (μ := A))
    have he : ∀ᵐ x ∂A, x ≤ 0 := by
      rw [ae_iff]
      have hx : {x : ℝ | ¬ x ≤ 0} = Ioi 0 := by ext x; exact not_le
      rw [hx,hn]
    have hzero : (fun y : ℝ => ENNReal.ofReal y) =ᵐ[A] (fun _ => 0) :=
      he.mono (fun _ hx => ENNReal.ofReal_eq_zero.mpr hx)
    rw [lintegral_congr_ae hzero] at hMean
    simpa using hMean
  · let f (y : ℝ) := max 0 y
    have hEq (y : ℝ) : ENNReal.ofReal (f y) = ENNReal.ofReal y := by
      rcases le_total 0 y with hy | hy
      · rw [show f y = y from max_eq_right hy]
      · rw [show f y = 0 from max_eq_left hy,ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr hy]
    have hLayer : (∫⁻ y, ENNReal.ofReal (f y) ∂A) = ∫⁻ s in Ioi (0:ℝ), A {y | s < f y} ∂volume :=
      lintegral_eq_lintegral_meas_lt A
      (Eventually.of_forall (fun y : ℝ => (le_max_left 0 y : 0 ≤ f y)))
      (measurable_const.max measurable_id).aemeasurable
    have hset (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : {y : ℝ | s < f y} = Ioi s := by
      ext y
      change s < max 0 y ↔ s < y
      rw [lt_max_iff]
      exact or_iff_right (not_lt_of_ge (le_of_lt hs))
    calc
      _ = ∫⁻ s in Ioi (0:ℝ), A (Ioi s) ∂volume := by rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici).symm]
      _ = ∫⁻ s in Ioi (0:ℝ), A {y | s < f y} ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioi (fun s hs => congrArg A (hset s hs).symm)
      _ = ∫⁻ y, ENNReal.ofReal (f y) ∂A := hLayer.symm
      _ = ∫⁻ y, ENNReal.ofReal y ∂A := lintegral_congr hEq
      _ = ⊤ := hMean
