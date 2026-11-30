-- Prove2me | solution 1 for HsVirial.hardSphereForkPackingBlockMap_snd_member_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:39.573474+00:00
-- url     : https://prove2.me/submissions/810c85e8-0829-428d-9e90-5300932866ae

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_ef.hex_b3.Thm_HsVirial_hardSphereForkPackingMember_oriented_difference
import Theorems.hex_47.hex_ee.Thm_HsVirial_hardSphereForkPackingIndexEquiv_member
import Theorems.hex_d3.hex_13.Thm_HsVirial_hardSphereForkPackingRawBlockMap_flat_apply
import Theorems.hex_27.hex_3d.Thm_HsVirial_hardSphereForkPackingFlatReversed_member
import Theorems.hex_0d.hex_df.Thm_HsVirial_hardSphereForkPackingSignedBlockMap_snd_apply
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_eb.hex_17.Thm_HsVirial_hardSphereTreeDifferencePositionMap_apply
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
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (r : HardSphereConfiguration k 3) (i : Fin P.card) :
    ((hardSphereForkPackingBlockMap hT hP r).1 i).2 =
      hardSpherePosition r
          (hardSphereForkMemberVertex (P.equivFin.symm i).val 1) -
        hardSpherePosition r (P.equivFin.symm i).val.1 := by
  change ((hardSphereForkPackingSignedBlockMap hT hP
    (hardSphereForkPackingRawBlockMap hT hP r)).1 i).2 = _
  rw [hardSphereForkPackingSignedBlockMap_snd_apply,
    hardSphereForkPackingFlatReversed_member,
    hardSphereForkPackingRawBlockMap_flat_apply,
    hardSphereForkPackingIndexEquiv_member,
    hardSphereTreeDifferencePositionMap_apply]
  simpa [hardSphereApplyReversal] using
    (hardSphereForkPackingMember_oriented_difference hP i 1 r)
end HsVirial
