-- Prove2me | solution 1 for MeasureTheory.finSimplexPoint_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:28:54.03097+00:00
-- url     : https://prove2.me/submissions/30dc0b59-4564-4be5-b796-1e7de9dd2a44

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
theorem _root_.solution {v : Fin n → ℝ} (hv : v ∈ posSimplexFin n 1) :
    finSimplexPoint v ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) := by
  constructor
  · intro k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simpa [finSimplexPoint] using sub_nonneg.mpr hv.2
    · simpa [finSimplexPoint] using hv.1 l
  · simp [finSimplexPoint, Fin.sum_univ_castSucc]
end MeasureTheory
