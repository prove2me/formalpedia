-- Prove2me | solution 1 for GlobalTheory.T.modDepthGE_two_quotient_pow_free_over_regularLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:33:00.470539+00:00
-- url     : https://prove2.me/submissions/3b78b64b-dee5-43fe-ae5b-1fb7b39472c6

import Mathlib
import Definitions.hex_58.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoQuotientPowFreeOverRegularLocalRing
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_07.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoQuotientPowFreeOverRegularLocalRingStatement
import Theorems.hex_e6.hex_eb.Thm_GlobalTheory_modDepthGE_two_quotient_pow_of_free_of_isRegularLocalRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], 3 ≤ ringKrullDim R → ∀ f ∈ maximalIdeal R, f ≠ 0 → ∀ (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Free R B] [Nontrivial B] (k : ℕ), 1 ≤ k → ReciprocityTheory.CA.ModDepthGE R (B ⧸ (Ideal.span {f}).map (algebraMap R B) ^ k) 2 := by
  first | (exact @GlobalTheory.modDepthGE_two_quotient_pow_of_free_of_isRegularLocalRing) | (exact GlobalTheory.modDepthGE_two_quotient_pow_of_free_of_isRegularLocalRing) | (intros; apply GlobalTheory.modDepthGE_two_quotient_pow_of_free_of_isRegularLocalRing  <;> assumption)
end _root_.GlobalTheory.T
