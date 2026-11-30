-- Prove2me | solution 1 for GlobalTheory.T.integralCasimirElement_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:41.66887+00:00
-- url     : https://prove2.me/submissions/f1f7b8a9-a878-4ba3-80a6-7e7641146d9d

import Mathlib
import Definitions.hex_4b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCasimirElementMulPos
import Mathlib
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjugateGramSymm
import Definitions.hex_e0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCasimirElementMulPosStatement
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_CasimirOrder_casimir_mul_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CasimirOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [Ring O] {r : ℕ} (x : Module.Basis (Fin r) ℤ O) (s : O →+ O) (φ : O →+ ℤ), (∀ a b, s (a * b) = s b * s a) → (∀ a, s (s a) = a) → (∀ a b, φ (a * b) = φ (b * a)) → (∀ a, φ (s a) = φ a) → (∀ a, a ≠ 0 → 0 < φ (s a * a)) → ∀ u, u ≠ 0 → 0 < φ (s (casimir (⇑x) s φ * u) * u) := by
  first | (exact @GlobalTheory.CasimirOrder.casimir_mul_pos) | (exact GlobalTheory.CasimirOrder.casimir_mul_pos) | (intros; apply GlobalTheory.CasimirOrder.casimir_mul_pos  <;> assumption)
end _root_.GlobalTheory.T
