-- Prove2me | solution 1 for GlobalTheory.T.modDepthGE_two_of_regular_quotient_no_socle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:28.387813+00:00
-- url     : https://prove2.me/submissions/dbeee200-264d-484b-96c6-3947e5da0752

import Mathlib
import Definitions.hex_7b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfRegularQuotientNoSocle
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_da.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfRegularQuotientNoSocleStatement
import Theorems.hex_a8.hex_8f.Thm_GlobalTheory_modDepthGE_two_of_isSMulRegular_of_quotSMulTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Type) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M] [Nontrivial M] (x : S), x ∈ maximalIdeal S → IsSMulRegular M x → (∀ u : M, (∀ a ∈ maximalIdeal S, a • u ∈ x • (⊤ : Submodule S M)) → u ∈ x • (⊤ : Submodule S M)) → ReciprocityTheory.CA.ModDepthGE S M 2 := by
  first | exact @GlobalTheory.modDepthGE_two_of_isSMulRegular_of_quotSMulTop | exact GlobalTheory.modDepthGE_two_of_isSMulRegular_of_quotSMulTop | (intros; apply GlobalTheory.modDepthGE_two_of_isSMulRegular_of_quotSMulTop <;> assumption)
end _root_.GlobalTheory.T
