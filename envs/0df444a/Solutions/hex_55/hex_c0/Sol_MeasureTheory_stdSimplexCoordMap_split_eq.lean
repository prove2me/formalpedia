-- Prove2me | solution 1 for MeasureTheory.stdSimplexCoordMap_split_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:14:57.495822+00:00
-- url     : https://prove2.me/submissions/98cfa8b0-f99a-4f85-b34d-ba4efbe620c1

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
theorem _root_.solution (i j : ι) (hij : i ≠ j)
    (t : ℝ) (v : {q : ι // q ≠ i} → ℝ) (h_sum : ∑ q, v q = 1) :
    let C := {q : {q : ι // q ≠ j} // q ≠ ⟨i, hij⟩}
    let e := stdSimplexDoubleComplementEquiv i j hij
    stdSimplexCoordMap j ((Homeomorph.funSplitAt ℝ ⟨i, hij⟩).symm
      (t, fun q : C ↦ (1 - t) * v (e.symm q))) =
    stdSimplexCoordMap i (fun q ↦ (1 - t) * v q) := by
  dsimp only
  let ii : {q : ι // q ≠ j} := ⟨i, hij⟩
  let jj : {q : ι // q ≠ i} := ⟨j, hij.symm⟩
  let e := stdSimplexDoubleComplementEquiv i j hij
  let y : {q : {q : ι // q ≠ j} // q ≠ ii} → ℝ :=
    fun q => (1 - t) * v (e.symm q)
  let z := (Homeomorph.funSplitAt ℝ ii).symm (t, y)
  have hz : (Homeomorph.funSplitAt ℝ ii) z = (t, y) :=
    (Homeomorph.funSplitAt ℝ ii).apply_symm_apply (t, y)
  have hzself : z ii = t := congrArg Prod.fst hz
  have hzrest : (fun q : {q : {q : ι // q ≠ j} // q ≠ ii} => z q) = y :=
    congrArg Prod.snd hz
  have hsum_rest : (∑ q : {q : {q : ι // q ≠ i} // q ≠ jj}, v q) = 1 - v jj := by
    have h := Fintype.sum_eq_add_sum_subtype_ne v jj
    rw [h_sum] at h
    linarith
  ext q
  by_cases hqi : q = i
  · subst q
    rw [stdSimplexCoordMap_apply_of_ne j i hij, stdSimplexCoordMap_apply_self]
    change z ii = 1 - ∑ q, (1 - t) * v q
    rw [hzself, ← Finset.mul_sum, h_sum]
    ring
  by_cases hqj : q = j
  · subst q
    rw [stdSimplexCoordMap_apply_self, stdSimplexCoordMap_apply_of_ne i j hij.symm]
    change 1 - ∑ q, z q = (1 - t) * v jj
    rw [Fintype.sum_eq_add_sum_subtype_ne z ii, hzself, hzrest]
    simp only [y, ← Finset.mul_sum]
    have hreindex : (∑ q, v (e.symm q)) =
        ∑ q : {q : {q : ι // q ≠ i} // q ≠ jj}, v q := by
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [hreindex, hsum_rest]
    ring
  · rw [stdSimplexCoordMap_apply_of_ne j q hqj,
      stdSimplexCoordMap_apply_of_ne i q hqi]
    change z ⟨q, hqj⟩ = (1 - t) * v ⟨q, hqi⟩
    have hne : (⟨q, hqj⟩ : {q : ι // q ≠ j}) ≠ ii := by
      intro h
      exact hqi (congrArg Subtype.val h)
    rw [congrFun hzrest ⟨⟨q, hqj⟩, hne⟩]
    rfl
end MeasureTheory
