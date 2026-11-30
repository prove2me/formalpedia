-- Prove2me | solution 1 for MeasureTheory.Measure.sum_stdSimplexAggregateFiberCard_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:34.767407+00:00
-- url     : https://prove2.me/submissions/b3888b17-4f00-4ca3-8fef-331a1ed0fdd0

module
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Dirac
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
public import Definitions.hex_47.hex_b5.Def_StdSimplexMeasure_Measure_Aggregation
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_fd.hex_ff.Thm_stdSimplexAggregateFiberCard_pos
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
public import Theorems.hex_60.hex_61.Thm_sum_stdSimplexAggregateFiberCard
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
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace MeasureTheory.Measure
theorem _root_.solution
    {κ : Type*} [Fintype κ] {f : ι → κ} (hf : Function.Surjective f) :
    ∑ k, (stdSimplexAggregateFiberCard f k - 1) =
      Fintype.card ι - Fintype.card κ := by
  have hpos : ∀ k, 1 ≤ stdSimplexAggregateFiberCard f k := fun k =>
    stdSimplexAggregateFiberCard_pos hf k
  have hsum : (∑ k, (stdSimplexAggregateFiberCard f k - 1)) + Fintype.card κ =
      Fintype.card ι := by
    rw [← sum_stdSimplexAggregateFiberCard f]
    calc
      (∑ k, (stdSimplexAggregateFiberCard f k - 1)) + Fintype.card κ =
          (∑ k, (stdSimplexAggregateFiberCard f k - 1)) + ∑ _k : κ, 1 := by simp
      _ = ∑ k, ((stdSimplexAggregateFiberCard f k - 1) + 1) :=
        Finset.sum_add_distrib.symm
      _ = ∑ k, stdSimplexAggregateFiberCard f k := by
        apply Finset.sum_congr rfl
        intro k _
        exact Nat.sub_add_cancel (hpos k)
  omega
end MeasureTheory.Measure
