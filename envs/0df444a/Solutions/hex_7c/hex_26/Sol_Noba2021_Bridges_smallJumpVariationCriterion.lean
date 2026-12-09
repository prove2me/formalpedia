-- Prove2me | solution 1 for Noba2021.Bridges.smallJumpVariationCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:22:52.367018+00:00
-- url     : https://prove2.me/submissions/d8e0cb29-5b53-470e-b233-47428e02f3cb

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hμ : IsLevyMeasure μ) :
    (∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂μ) < ⊤ ↔
      Integrable (fun z : ℝ => min 1 |z|) μ := by
  let S := {z : ℝ | |z| < 1}
  have hSm : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have hn : ∀ᵐ z ∂μ.restrict S, 0 ≤ |z| := Filter.Eventually.of_forall abs_nonneg
  have hsmall : (∫⁻ z, ENNReal.ofReal |z| ∂μ.restrict S) < ⊤ ↔
      Integrable (fun z : ℝ => |z|) (μ.restrict S) := by
    rw [Integrable, hasFiniteIntegral_iff_ofReal hn]
    exact ⟨fun h => ⟨measurable_abs.aestronglyMeasurable,h⟩,fun h => h.2⟩
  have hEq : (fun z : ℝ => min 1 |z|) =ᵐ[μ.restrict S] (fun z => |z|) := by
    filter_upwards [ae_restrict_mem hSm] with z hz
    exact min_eq_right hz.le
  have hlEq : Sᶜ = {z : ℝ | 1 ≤ |z|} := by ext z; simp [S,not_lt]
  have hfin : IsFiniteMeasure (μ.restrict Sᶜ) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ,hlEq]
    exact hμ.measure_setOf_abs_ge_lt_top (show (0:ℝ) < 1 from zero_lt_one)
  have hl : IntegrableOn (fun z : ℝ => min 1 |z|) Sᶜ μ := by
    letI := hfin
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_const.min measurable_abs).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (abs_nonneg z))]
      exact min_le_left _ _)
  rw [← integrableOn_univ, ← union_compl_self S, integrableOn_union]
  constructor
  · intro h
    exact ⟨(hsmall.mp h).congr hEq.symm,hl⟩
  · rintro ⟨h,_⟩
    exact hsmall.mpr (h.congr hEq)
