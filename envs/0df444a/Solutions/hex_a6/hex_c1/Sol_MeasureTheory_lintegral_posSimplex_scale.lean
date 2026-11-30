-- Prove2me | solution 1 for MeasureTheory.lintegral_posSimplex_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:54:19.828343+00:00
-- url     : https://prove2.me/submissions/156bc156-fbad-4c29-a276-3b9c7f1f2e50

module
public import Definitions.hex_8b.hex_9a.Def_StdSimplexMeasure_Integral_Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_37.hex_40.Thm_MeasureTheory_Measure_volume_map_smul_free_coords
public import Theorems.hex_fc.hex_63.Thm_measurableSet_posSimplex
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Fintype (card)
public section
noncomputable section
open MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical
namespace MeasureTheory
theorem _root_.solution
    {α : Type*} [Fintype α] (i : α) (c : ℝ) (hc : 0 < c)
    (g : ({j : α // j ≠ i} → ℝ) → ENNReal) :
    ∫⁻ y in posSimplex {j : α // j ≠ i} c, g y =
      ENNReal.ofReal (c ^ (Fintype.card α - 1)) *
        ∫⁻ x in posSimplex {j : α // j ≠ i} 1, g (c • x) := by
  let e : ({j : α // j ≠ i} → ℝ) ≃ᵐ ({j : α // j ≠ i} → ℝ) :=
    (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  let h : ({j : α // j ≠ i} → ℝ) → ENNReal :=
    (posSimplex {j : α // j ≠ i} c).indicator g
  have hs : ∀ x : {j : α // j ≠ i} → ℝ,
      x ∈ posSimplex {j : α // j ≠ i} 1 ↔
        c • x ∈ posSimplex {j : α // j ≠ i} c := by
    intro x
    simp only [posSimplex, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨hx, hsum⟩
      refine ⟨fun q => mul_nonneg hc.le (hx q), ?_⟩
      rw [← Finset.mul_sum]
      nlinarith
    · rintro ⟨hx, hsum⟩
      refine ⟨fun q => nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hx q) hc, ?_⟩
      rw [← Finset.mul_sum] at hsum
      nlinarith
  let A : ENNReal := ENNReal.ofReal (c ^ (Fintype.card α - 1))
  have hmap : Measure.map e volume = A⁻¹ • volume := by
    rw [show A⁻¹ = ENNReal.ofReal (c ^ (Fintype.card α - 1))⁻¹ by
      exact (ENNReal.ofReal_inv_of_pos (pow_pos hc _)).symm]
    simpa [e] using volume_map_smul_free_coords i c hc
  have hi : (∫⁻ x, h (c • x)) = A⁻¹ * ∫⁻ x, h x := by
    change (∫⁻ x, h (e x)) = _
    rw [← e.measurableEmbedding.lintegral_map h, hmap, lintegral_smul_measure]
    rfl
  have hA0 : A ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hc _)
  have hAtop : A ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← lintegral_indicator (measurableSet_posSimplex _ _)]
  have hil : (∫⁻ x, h (c • x)) =
      ∫⁻ x in posSimplex {j : α // j ≠ i} 1, g (c • x) := by
    rw [← lintegral_indicator (measurableSet_posSimplex _ _)]
    apply lintegral_congr
    intro x
    simp only [h, Set.indicator_apply]
    rw [if_congr (hs x).symm rfl rfl]
  rw [← hil, hi, ← mul_assoc, ENNReal.mul_inv_cancel hA0 hAtop, one_mul]
end MeasureTheory
