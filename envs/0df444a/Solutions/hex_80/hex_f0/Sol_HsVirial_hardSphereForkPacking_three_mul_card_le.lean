-- Prove2me | solution 1 for HsVirial.hardSphereForkPacking_three_mul_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:15.209145+00:00
-- url     : https://prove2.me/submissions/3fb794fb-c1a9-4fee-b1b7-569317774385

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Theorems.hex_b1.hex_a9.Thm_HsVirial_hardSphereForkSupport_card_of_mem_forkPacking
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat}
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    3 * P.card ≤ k := by
  classical
  have hdisj : (P : Set (HardSphereForkTriple k)).PairwiseDisjoint
      hardSphereForkSupport := by
    intro f hf g hg hfg
    change Disjoint (hardSphereForkSupport f) (hardSphereForkSupport g)
    apply Finset.disjoint_left.mpr
    exact fun x hxf hxg => hP.2 f hf g hg hfg x hxf hxg
  have hsum : ∑ f ∈ P, (hardSphereForkSupport f).card = 3 * P.card := by
    calc
      ∑ f ∈ P, (hardSphereForkSupport f).card = ∑ _f ∈ P, 3 := by
        apply Finset.sum_congr rfl
        intro f hf
        exact hardSphereForkSupport_card_of_mem_forkPacking hP hf
      _ = 3 * P.card := by simp [Nat.mul_comm]
  calc
    3 * P.card = (P.biUnion hardSphereForkSupport).card := by
      rw [Finset.card_biUnion hdisj, hsum]
    _ ≤ (Finset.univ : Finset (Fin k)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = k := by simp
end HsVirial
