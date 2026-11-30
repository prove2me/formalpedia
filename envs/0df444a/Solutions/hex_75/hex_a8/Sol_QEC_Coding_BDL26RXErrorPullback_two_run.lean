-- Prove2me | solution 1 for QEC.Coding.BDL26RXErrorPullback.two_run
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T10:22:01.14092+00:00
-- url     : https://prove2.me/submissions/b236430e-6338-4816-a045-f990d49614d8

import Definitions.hex_05.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Indexed
import Definitions.hex_1b.hex_f2.Def_QEC_Coding_FiniteAlternatingConstruction_FiniteCohomology
import Definitions.hex_42.hex_0d.Def_QEC_Coding_FiniteAlternatingConstruction_RXErrorPullback_EmbeddedReadout
import Definitions.hex_09.hex_0f.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks_Snapshots
import Definitions.hex_51.hex_a7.Def_QEC_Coding_FiniteAlternatingConstruction_RXErrorPullback
import Theorems.hex_53.hex_ea.Thm_QEC_Coding_BDL26RXErrorPullback_updated_delta
import Theorems.hex_f7.hex_41.Thm_QEC_Coding_BDL26RXErrorPullback_pullback_of_compatible

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXErrorPullback
open Classical BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge BDL26RXCohomology BDL26AlternatingCochain
open BDL26RZCohomology (mem_cocycle_iff mem_boundary_iff)
open MultiscaleDecoder BDL26OwnerIncidenceMasks
variable (S : OddScale) (depth : Nat) (i : StepIndex depth)
namespace QEC.Coding.BDL26RXErrorPullback
theorem _root_.solution (_above : 2 ≤ i.val) (h : i.val % 2 = 0) (a b : Upper S depth i) :
    ∃ (l : Lower S depth i) (p : Potential S depth i),
      ((indexedDecoderData S depth).selectedMap i).map1 l =
        a + b + (run S depth i h a).correction + (run S depth i h b).correction +
          (indexedFamily S depth).coboundary0 i.succ p ∧
      (indexedFamily S depth).coboundary1 i.castSucc l =
        (run S depth i h a).coarse.val + (run S depth i h b).coarse.val ∧
      ((indexedDecoderData S depth).selectedMap i).map2
        ((run S depth i h a).coarse.val + (run S depth i h b).coarse.val) =
          (indexedFamily S depth).coboundary1 i.succ (updated S depth i h a b) ∧
      (indexedFamily S depth).coboundary1 i.succ
        ((indexedFamily S depth).coboundary0 i.succ p) = 0 :=
  pullback_of_compatible S depth i h (updated S depth i h a b)
    (coarseSum S depth i h a b) (updated_delta S depth i h a b)
end QEC.Coding.BDL26RXErrorPullback
