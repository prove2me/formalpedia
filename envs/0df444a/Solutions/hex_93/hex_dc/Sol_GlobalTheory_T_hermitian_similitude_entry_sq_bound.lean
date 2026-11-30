-- Prove2me | solution 1 for GlobalTheory.T.hermitian_similitude_entry_sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:35:00.44673+00:00
-- url     : https://prove2.me/submissions/aa870333-8826-471c-93c3-eaa50ad5ecf3

import Mathlib
import Definitions.hex_7d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSimilitudeEntrySqBound
import Mathlib
import Definitions.hex_2a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSimilitudeEntrySqBoundStatement
import Theorems.hex_9b.hex_92.Thm_GlobalTheory_herm_scale_entry_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ), P.IsHermitian → (∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ P *ᵥ x).re) → ∃ K : ℝ, ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (s : ℝ), 0 < s → Yᴴ * P * Y = (s : ℂ) • P → ∀ i j, ‖Y i j‖ ^ 2 ≤ K * s := by
  first | (exact @GlobalTheory.herm_scale_entry_bound) | (exact GlobalTheory.herm_scale_entry_bound) | (intros; apply GlobalTheory.herm_scale_entry_bound  <;> assumption)
end _root_.GlobalTheory.T
