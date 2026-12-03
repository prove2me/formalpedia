-- Prove2me | solution 1 for GlobalTheory.T.cupProduct_gradedCommRingAxioms_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:48:01.312354+00:00
-- url     : https://prove2.me/submissions/17604140-ef08-4826-af2e-c921e829ba6b

import Mathlib
import Definitions.hex_e5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductGradedCommRingAxiomsHold
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductGradedCommRingAxiomsHoldStatement
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_EtC_a6ring_holds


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
theorem _root_.solution : GlobalTheory.EtC.DivisorRingCompatibility := by
  first | (exact @GlobalTheory.EtC.a6ring_holds) | (exact GlobalTheory.EtC.a6ring_holds) | (intros; apply GlobalTheory.EtC.a6ring_holds  <;> assumption)
end _root_.GlobalTheory.T
