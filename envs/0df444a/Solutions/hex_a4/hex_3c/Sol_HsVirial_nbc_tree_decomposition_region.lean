-- Prove2me | solution 1 for HsVirial.nbc_tree_decomposition_region
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:11.497181+00:00
-- url     : https://prove2.me/submissions/a0f70df4-0f59-4690-a1bf-941d63dcbe5e

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_c5.hex_08.Thm_HsVirial_mem_graphNBCTreeSubsets_iff_mem_treeUniverse_and_region
import Theorems.hex_fb.hex_cf.Thm_P2M_HsVirial_nbc_tree_decomposition__c35c1a9eb406

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
open Classical
namespace HsVirial
theorem _root_.solution {X : Type*}
    (active : X → Sym2 V → Bool) (x : X) :
    (if (overlapGraph (active x)).Connected then
        NBC (overlapGraph (active x)) else 0) =
      ∑ T ∈ treeUniverse, if x ∈ nbcRegion active T then 1 else 0 := by
  classical
  calc
    (if (overlapGraph (active x)).Connected then
        NBC (overlapGraph (active x)) else 0) =
        ∑ T ∈ treeUniverse,
          if T ∈ graphNBCTreeSubsets (overlapGraph (active x)) then 1 else 0 :=
      nbc_tree_decomposition' (active x)
    _ = ∑ T ∈ treeUniverse, if x ∈ nbcRegion active T then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      by_cases h : T ∈ graphNBCTreeSubsets (overlapGraph (active x))
      · rw [if_pos h, if_pos
          ((mem_graphNBCTreeSubsets_iff_mem_treeUniverse_and_region active x hT).mp h)]
      · rw [if_neg h, if_neg
          ((mem_graphNBCTreeSubsets_iff_mem_treeUniverse_and_region active x hT).not.mp h)]
end HsVirial
