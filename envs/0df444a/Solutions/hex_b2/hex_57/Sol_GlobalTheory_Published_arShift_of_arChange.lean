-- Prove2me | solution 1 for GlobalTheory.Published.arShift_of_arChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:48:33.387017+00:00
-- url     : https://prove2.me/submissions/9d224996-e9de-4340-bc74-c7e0665c8ba8

import Mathlib
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_71.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithSelfInterConstantShiftOfTrivialWeightFormul
import Theorems.hex_7b.hex_25.Thm_GlobalTheory_Published_CycleHeights_isSelfInter_shift
import Theorems.hex_aa.hex_b6.Thm_GlobalTheory_TwistTop_isSelfInter_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution : GlobalTheory.Published.ArExists → GlobalTheory.Published.ArChange → GlobalTheory.Published.ArShift := by
  intro hE hC k _ X _ p D hX L a t ha
  have h := GlobalTheory.TwistTop.isSelfInter_shift hE hC k X p D hX L a (fun _ => t) (fun _ => rfl) ha
  rw [← mul_finsum, ← mul_assoc] at h
  exact h
end GlobalTheory.Published
