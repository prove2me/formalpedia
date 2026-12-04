-- Prove2me | solution 1 for GlobalTheory.T.adic_completion_quotient_ker_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:27.736833+00:00
-- url     : https://prove2.me/submissions/89f34b3a-1514-4e51-8ef5-11ce56d15750

import Mathlib
import Definitions.hex_e2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionQuotientKerEq
import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionQuotientKerEqStatement
import Theorems.hex_f6.hex_94.Thm_GlobalTheory_PadicComplQuot_quot_completion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (A : Type) [CommRing A], IsSMulRegular A (p : A) → Function.Surjective ((Ideal.Quotient.mk (Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)})).comp (algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A))) ∧ RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)})).comp (algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A))) = Ideal.span {(p : A)} := by
  first | exact @GlobalTheory.PadicComplQuot.quot_completion | exact GlobalTheory.PadicComplQuot.quot_completion | (intros; apply GlobalTheory.PadicComplQuot.quot_completion <;> assumption)
end _root_.GlobalTheory.T
