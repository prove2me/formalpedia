-- Prove2me | solution 1 for GlobalTheory.LatticeFactsFlagMeasures.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T04:14:46.904935+00:00
-- url     : https://prove2.me/submissions/f62dfa12-b285-49dd-854d-b37974d6e9b3

import Mathlib
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisMore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LatticeFactsFlagMeasures
namespace GlobalTheory.LatticeFactsFlagMeasures
theorem _root_.solution : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (a b : ℝ), (∀ (i j : Fin n), ‖A i j‖ ≤ a) → (∀ (i j : Fin n), ‖B i j‖ ≤ b) → ∀ (i j : Fin n), ‖(A * B) i j‖ ≤ (↑n : ℝ) * (a * b) := by
  intro n A B a b hA hB i j
  rw [Matrix.mul_apply]
  calc ‖∑ k, A i k * B k j‖ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, a * b := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        have ha : 0 ≤ a := le_trans (norm_nonneg _) (hA i k)
        exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha
    _ = (n : ℝ) * (a * b) := by simp
end GlobalTheory.LatticeFactsFlagMeasures
