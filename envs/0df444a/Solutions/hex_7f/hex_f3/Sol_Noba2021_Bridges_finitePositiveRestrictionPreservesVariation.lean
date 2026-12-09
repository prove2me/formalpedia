-- Prove2me | solution 1 for Noba2021.Bridges.finitePositiveRestrictionPreservesVariation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:39:18.632987+00:00
-- url     : https://prove2.me/submissions/8c3d06ad-12ed-4016-bae9-fb37c40cd54e

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hμ : IsLevyMeasure μ) (hF : μ (Ioi 0) < ⊤) :
    IsLevyMeasure (μ.restrict (Iio 0)) ∧
    ((∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂μ) < ⊤ ↔
      (∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂(μ.restrict (Iio 0))) < ⊤) := by
  let A := Iio (0:ℝ)
  let B := Ioi (0:ℝ)
  let S := {z : ℝ | |z| < 1}
  have h0 : ∀ᵐ z ∂μ, z ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not,setOf_eq_eq_singleton] using hμ.1
  have he : μ.restrict Aᶜ = μ.restrict B := by
    apply Measure.restrict_congr_set
    filter_upwards [h0] with z hz
    apply propext
    change (¬ z < 0) ↔ 0 < z
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hz.symm,fun h => h.not_gt⟩
  have hs : μ.restrict A+μ.restrict B=μ := by
    rw [← he]
    exact Measure.restrict_add_restrict_compl measurableSet_Iio
  have hS : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have hP : (∫⁻ z in S, ENNReal.ofReal |z| ∂μ.restrict B) < ⊤ := by
    calc
      _ ≤ ∫⁻ _ : ℝ in S, (1:ℝ≥0∞) ∂μ.restrict B := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with z hz
        exact ENNReal.ofReal_le_one.mpr hz.le
      _ ≤ μ B := by
        rw [lintegral_const,one_mul,Measure.restrict_apply_univ,Measure.restrict_apply hS]
        exact measure_mono inter_subset_right
      _ < _ := hF
  refine ⟨⟨le_antisymm ((Measure.restrict_le_self (s:=A)) {0} |>.trans_eq hμ.1) bot_le,
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hμ.2⟩,?_⟩
  have hsum : (∫⁻ z in S, ENNReal.ofReal |z| ∂μ) =
      (∫⁻ z in S, ENNReal.ofReal |z| ∂μ.restrict A) +
      (∫⁻ z in S, ENNReal.ofReal |z| ∂μ.restrict B) := by
    rw [← lintegral_add_measure,← Measure.restrict_add,hs]
  rw [hsum,ENNReal.add_lt_top]
  exact ⟨And.left,fun h => ⟨h,hP⟩⟩
