-- Prove2me | solution 1 for HsVirial.hardSphereTreeParentEdge_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:25.096359+00:00
-- url     : https://prove2.me/submissions/28f014be-c255-4444-bdac-4a7e6166b2be

import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_89.hex_8a.Thm_HsVirial_hardSphereTreeParent_dist_succ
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
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    Function.Injective (hardSphereTreeParentEdge hT) := by
  intro i j hij
  by_contra hne
  have hij' :
      s(hardSphereTreeParent hT i, hardSphereFreeParticleIndex i) =
        s(hardSphereTreeParent hT j, hardSphereFreeParticleIndex j) := hij
  rcases (Sym2.eq_iff.mp hij') with hsame | hcross
  · exact hne (Fin.ext (by
      have hval := congrArg Fin.val hsame.2
      simpa [hardSphereFreeParticleIndex] using hval))
  · have hi := hardSphereTreeParent_dist_succ hT i
    have hj := hardSphereTreeParent_dist_succ hT j
    rw [hcross.1] at hi
    rw [hcross.2] at hi
    rw [← hcross.2] at hi
    rw [← hcross.2] at hj
    omega
end HsVirial
