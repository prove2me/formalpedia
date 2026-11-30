-- Prove2me | solution 1 for HsVirial.hardSphereForkMember_oriented_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:01.081901+00:00
-- url     : https://prove2.me/submissions/e0273481-94e4-479f-a099-fd0ba1fc547c

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_5c.hex_fa.Thm_HsVirial_hardSphereForkMemberEdge_eq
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
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    {hT : T ∈ treeUniverse (V := Fin k)}
    (hP : hardSphereForkPacking T P)
    {f : HardSphereForkTriple k} (hf : f ∈ P) (j : Fin 2)
    (he : hardSphereForkMemberEdge f j ∈ T)
    (r : HardSphereConfiguration k 3) :
    (if hardSphereForkMemberReversed hT f j he then
        -hardSphereTreeDifference hT r
          (hardSphereForkMemberIndex hT f j he)
      else
        hardSphereTreeDifference hT r
          (hardSphereForkMemberIndex hT f j he)) =
      hardSpherePosition r (hardSphereForkMemberVertex f j) -
        hardSpherePosition r f.1 := by
  have hfork := hP.1 f hf
  have hedge := hardSphereTreeParentEdge_hardSphereForkMemberIndex hT f j he
  rw [hardSphereForkMemberEdge_eq] at hedge
  rcases Sym2.eq_iff.mp hedge with hsame | hcross
  · have hparent : hardSphereTreeParent hT
        (hardSphereForkMemberIndex hT f j he) = f.1 := hsame.1
    have hchild : hardSphereFreeParticleIndex
        (hardSphereForkMemberIndex hT f j he) =
      hardSphereForkMemberVertex f j := hsame.2
    simp [hardSphereForkMemberReversed, hparent,
      hardSphereTreeDifference, hchild]
  · have hparent : hardSphereTreeParent hT
        (hardSphereForkMemberIndex hT f j he) =
      hardSphereForkMemberVertex f j := hcross.1
    have hchild : hardSphereFreeParticleIndex
        (hardSphereForkMemberIndex hT f j he) = f.1 := hcross.2
    have hne : hardSphereForkMemberVertex f j ≠ f.1 := by
      fin_cases j
      · exact ne_of_gt hfork.1
      · exact ne_of_gt (lt_trans hfork.1 hfork.2.1)
    simp [hardSphereForkMemberReversed, hparent, hne,
      hardSphereTreeDifference, hchild]
end HsVirial
