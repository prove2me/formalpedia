-- Prove2me | solution 1 for GlobalTheory.T.upperTriangular_near_unitDiagonal_of_twistedGram_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:12.737216+00:00
-- url     : https://prove2.me/submissions/db706ae6-5032-4dab-8252-27ea61381174

import Mathlib
import Definitions.hex_2a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularNearUnitDiagonalOfTwistedGramNear
import Mathlib
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularNearUnitDiagonalOfTwistedGramNearStatement
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_upperTriangular_near_diag_of_gram_near


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (r : ℕ) (ε : Fin r → ℝ) (b : Matrix (Fin r) (Fin r) ℂ) (δ : ℝ), (∀ a, ε a = 1 ∨ ε a = -1) → 0 ≤ δ → (r : ℝ) * δ ≤ 1 / 100 → (∀ a c : Fin r, c < a → b a c = 0) → (∀ a c : Fin r, ‖(bᵀ * Matrix.diagonal (fun a => ((ε a : ℝ) : ℂ)) * b.map (starRingEnd ℂ)) a c - Matrix.diagonal (fun a => ((ε a : ℝ) : ℂ)) a c‖ ≤ 3 * δ) → (∀ a : Fin r, |‖b a a‖ ^ 2 - 1| ≤ 6 * δ) ∧ ∀ a c : Fin r, a < c → ‖b a c‖ ≤ 6 * δ := by
  first | exact @GlobalTheory.upperTriangular_near_diag_of_gram_near | exact GlobalTheory.upperTriangular_near_diag_of_gram_near | (intros; apply GlobalTheory.upperTriangular_near_diag_of_gram_near <;> assumption)
end _root_.GlobalTheory.T
