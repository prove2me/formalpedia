-- Prove2me | solution 1 for MeasureTheory.integral_posSimplexFin_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:10:19.238729+00:00
-- url     : https://prove2.me/submissions/b8136099-3b53-4f9f-863b-c59bdecd8de9

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_86.hex_79.Thm_measurableSet_posSimplexFin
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
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open MeasureTheory
namespace MeasureTheory
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin n → ℝ) → E) {r : ℝ} (hr : 0 < r) :
    ∫ v in posSimplexFin n r, g v =
      r ^ n • ∫ v in posSimplexFin n 1, g (r • v) := by
  let G := (posSimplexFin n r).indicator g
  have hmem (v : Fin n → ℝ) : r • v ∈ posSimplexFin n r ↔ v ∈ posSimplexFin n 1 := by
    simp only [posSimplexFin, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    constructor
    · intro h
      exact ⟨fun k => by nlinarith [h.1 k], by nlinarith [h.2]⟩
    · intro h
      exact ⟨fun k => mul_nonneg hr.le (h.1 k), by nlinarith [h.2]⟩
  have H := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin n → ℝ)) G r (hR := hr.le)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at H
  have heq : (fun v => G (r • v)) = (posSimplexFin n 1).indicator (fun v => g (r • v)) := by
    funext v
    simp [G, Set.indicator_apply, hmem]
  rw [heq, integral_indicator (measurableSet_posSimplexFin _ _)] at H
  rw [H, smul_inv_smul₀ (pow_ne_zero n hr.ne')]
  exact (integral_indicator (measurableSet_posSimplexFin _ _)).symm
end MeasureTheory
