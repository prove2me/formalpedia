-- Prove2me | solution 2 for GlobalTheory.T.normLineDecompositionsOfBaseSpace_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:00:51.435048+00:00
-- url     : https://prove2.me/submissions/3fdb40a1-b68f-432e-be45-293b85b5e9a8

import Mathlib
import Definitions.hex_07.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLineDecompositionsOfBaseSpaceProof
import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_3c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLineDecompositionsOfBaseSpaceProofStatement
import Theorems.hex_42.hex_ca.Thm_GlobalTheory_Proof_normLineDecompositionsOfBaseSpace_proof_recordDec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents.RecordDecSt D := by
  first | exact @GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof.recordDec | exact GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof.recordDec | (intros; apply GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof.recordDec <;> assumption)
end _root_.GlobalTheory.T
