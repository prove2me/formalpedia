-- Prove2me | solution 1 for Annulus.relWidthMeasure_coordSlab
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:06.58207+00:00
-- url     : https://prove2.me/submissions/a0afb6e8-0760-4a55-9b0f-943d2be9d202

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Theorems.hex_82.hex_b7.Thm_Annulus_inner_integral_relDensity

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (a b : ℝ) :
    relWidthMeasure {y : Plane | a ≤ y 0 ∧ y 0 ≤ b} =
      ∫⁻ t in Icc a b, (Ioo (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (1 / 2)) t := by
  let e : Plane ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have he : ∀ y : Plane, e y = (y 0, y 1) := fun y => rfl
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (1 / (2 * π * √(1 - (p.1 ^ 2 + p.2 ^ 2))))
  have hF : Measurable F := by fun_prop
  have hdens : ∀ y : Plane, relDensity y = F (e y) := by
    intro y
    simp only [relDensity, F, he, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]
  have hpre : {y : Plane | a ≤ y 0 ∧ y 0 ≤ b} = e ⁻¹' (Icc a b ×ˢ univ) := by
    ext y
    simp [he]
  rw [relWidthMeasure, withDensity_apply' _, hpre]
  simp_rw [hdens]
  rw [hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding F, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr (fun t => ?_)
  exact inner_integral_relDensity t
end Annulus
