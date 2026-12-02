-- Prove2me | solution 1 for SpencerEight.Supplement.theorem_7_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:59:38.726427+00:00
-- url     : https://prove2.me/submissions/9ec639f4-f4c4-48d3-a9bd-c9bf6be99abc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e0.hex_9f.Def_SpencerEight_IsSymmContraction
import Definitions.hex_72.hex_ba.Def_SpencerEight_signedSum
import Theorems.hex_49.hex_e0.Thm_SpencerEight_theorem_8_1

section
open scoped Matrix.Norms.L2Operator

namespace SpencerEight.Supplement
theorem chk_theorem_7_1 (n : ℕ) (A : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i, IsSymmContraction (A i)) :
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ‖signedSum A ε‖ ≤ 156000 * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => 1, fun i => i.elim0, ?_⟩
    have : signedSum A (fun _ : Fin 0 => (1:ℝ)) = 0 := by
      simp [signedSum]
    rw [this]; simp
  · obtain ⟨ε, h1, h2, -⟩ := SpencerEight.theorem_8_1 (N := n) (n := n) hn le_rfl A hA
    refine ⟨ε, h1, h2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)


end SpencerEight.Supplement
end

theorem solution : type_of% @SpencerEight.Supplement.chk_theorem_7_1 := @SpencerEight.Supplement.chk_theorem_7_1
