-- Prove2me | solution 1 for HsVirial.mem_treeUniverse_of_mem_graphNBCTreeSubsets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:25.488882+00:00
-- url     : https://prove2.me/submissions/f45aace9-98cc-42ec-9cda-4cdfed9b1987

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_38.hex_1b.Thm_HsVirial_graphNBCTreeSubsets_subset_treeUniverse

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {x : Sym2 V → Bool} {T : Finset (Sym2 V)}
    (hT : T ∈ graphNBCTreeSubsets (overlapGraph x)) :
    T ∈ treeUniverse := by
  exact graphNBCTreeSubsets_subset_treeUniverse hT
end HsVirial
