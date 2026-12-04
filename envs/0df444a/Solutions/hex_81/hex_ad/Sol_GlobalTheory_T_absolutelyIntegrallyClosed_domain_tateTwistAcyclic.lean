-- Prove2me | solution 1 for GlobalTheory.T.absolutelyIntegrallyClosed_domain_tateTwistAcyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:33:13.807581+00:00
-- url     : https://prove2.me/submissions/201215e0-5a74-4442-965b-0b475c5de664

import Mathlib
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsolutelyIntegrallyClosedDomainTateTwistAcyclic
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsolutelyIntegrallyClosedDomainTateTwistAcyclicStatement
import Theorems.hex_80.hex_57.Thm_GlobalTheory_EtC_b5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.EtC.B5 := by
  first | (exact @GlobalTheory.EtC.b5) | (exact GlobalTheory.EtC.b5) | (intros; apply GlobalTheory.EtC.b5  <;> assumption)
end _root_.GlobalTheory.T
