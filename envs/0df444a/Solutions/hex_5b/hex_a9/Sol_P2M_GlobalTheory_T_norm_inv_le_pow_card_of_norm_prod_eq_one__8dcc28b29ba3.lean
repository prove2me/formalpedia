-- Prove2me | solution 1 for P2M_GlobalTheory_T_norm_inv_le_pow_card_of_norm_prod_eq_one__8dcc28b29ba3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:34.996849+00:00
-- url     : https://prove2.me/submissions/c05934db-6fa7-42d7-8865-f991d9a7ff5d

import Mathlib
import Definitions.hex_ff.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormInvLePowCardOfNormProdEqOne
import Mathlib
import Definitions.hex_06.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormInvLePowCardOfNormProdEqOneStatement
import Theorems.hex_95.hex_b8.Thm_GlobalTheory_norm_inv_le_pow_card_of_norm_prod_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Multiset ℂˣ) (M : ℝ), 1 ≤ M → (∀ b ∈ B, ‖(b : ℂ)‖ ≤ M) → ‖(B.map fun b : ℂˣ => (b : ℂ)).prod‖ = 1 → ∀ b ∈ B, ‖((b⁻¹ : ℂˣ) : ℂ)‖ ≤ M ^ B.card := by
  first | exact @GlobalTheory.norm_inv_le_pow_card_of_norm_prod_eq_one | exact GlobalTheory.norm_inv_le_pow_card_of_norm_prod_eq_one | (intros; apply GlobalTheory.norm_inv_le_pow_card_of_norm_prod_eq_one <;> assumption)
end _root_.GlobalTheory.T
