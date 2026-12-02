-- Prove2me | solution 1 for SpencerEight.Supplement.theorem_5_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:59:39.008281+00:00
-- url     : https://prove2.me/submissions/2265e04d-b828-436d-87b6-0bf811026e03
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e0.hex_9f.Def_SpencerEight_IsSymmContraction
import Definitions.hex_72.hex_ba.Def_SpencerEight_signedSum
import Theorems.hex_49.hex_e0.Thm_SpencerEight_theorem_8_1

section
open scoped Matrix.Norms.L2Operator

namespace SpencerEight.Supplement

theorem chk_theorem_5_3 (n : ℕ) (hn : 1 ≤ n) (A : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i, IsSymmContraction (A i)) :
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ‖signedSum A ε‖ ≤ 7000000000 * Real.sqrt n := by
  obtain ⟨ε, h1, h2, -⟩ := SpencerEight.theorem_8_1 (N := n) (n := n) hn le_rfl A hA
  refine ⟨ε, h1, h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)


end SpencerEight.Supplement
end

theorem solution : type_of% @SpencerEight.Supplement.chk_theorem_5_3 := @SpencerEight.Supplement.chk_theorem_5_3
