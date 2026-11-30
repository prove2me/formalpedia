-- Prove2me | solution 1 for HsVirial.bond_prod_eq_zero_of_not_subset_active
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:23.087136+00:00
-- url     : https://prove2.me/submissions/72c882e0-5a86-45b0-af2a-5fc9a4a4c97b

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
omit [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution {x : Sym2 V → Bool}
    {A : Finset (Sym2 V)} (hA : ¬ A ⊆ activeEdgeFinset x) :
    (∏ e ∈ A, bond x e) = 0 := by
  classical
  rcases Finset.not_subset.mp hA with ⟨e, heA, heactive⟩
  apply Finset.prod_eq_zero heA
  have heinactive : ¬activeEdge x e := by
    intro h
    apply heactive
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  simp [bond, heinactive]
end HsVirial
