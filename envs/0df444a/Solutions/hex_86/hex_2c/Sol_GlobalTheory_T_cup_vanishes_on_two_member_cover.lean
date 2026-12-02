-- Prove2me | solution 1 for GlobalTheory.T.cup_vanishes_on_two_member_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:06:15.626481+00:00
-- url     : https://prove2.me/submissions/98958177-3bc3-4f40-91d5-175463dd557b

import Mathlib
import Definitions.hex_af.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupVanishesOnTwoMemberCover
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupVanishesOnTwoMemberCoverStatement
import Theorems.hex_fc.hex_d1.Thm_GlobalTheory_EtC_a6supp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.EtC.DivisorSupportCondition := by
  first | (exact @GlobalTheory.EtC.a6supp) | (exact GlobalTheory.EtC.a6supp) | (intros; apply GlobalTheory.EtC.a6supp  <;> assumption)
end _root_.GlobalTheory.T
