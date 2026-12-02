-- Prove2me | solution 1 for TreeCoverLB.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:27:40.416044+00:00
-- url     : https://prove2.me/submissions/291e5331-6855-42db-a8ef-83fd03b72e32
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_88.hex_5a.Def_TreeCoverLB_IsFinMetric
import Definitions.hex_1f.hex_4d.Def_TreeCoverLB_WeightedTree
import Definitions.hex_91.hex_c5.Def_TreeCoverLB_IsTreeCover
import Theorems.hex_3c.hex_74.Thm_TreeCoverLB_theorem_4_3
import Theorems.hex_92.hex_df.Thm_TreeCoverLB_theorem_5_1

section
open Classical

namespace TreeCoverLB

theorem chk_theorem_1_1 (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ dist : Fin n → Fin n → ℝ, IsFinMetric dist ∧
        ∀ (T : Fin k → WeightedTree (Fin n)) (α : ℝ), IsTreeCover dist T α →
          c * (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1) ^ 2) ≤ α := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (k - 1)
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc, N₀, h⟩ := theorem_4_3 p k (by omega) ((k - 1) ^ 2 - 1)
    (theorem_5_1 k hk p hp1)
  have hexp : (((k - 1) ^ 2 - 1 : ℕ) : ℝ) + 1 = ((k : ℝ) - 1) ^ 2 := by
    have h1 : 1 ≤ (k - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [Nat.cast_sub h1, Nat.cast_pow, h2]; ring
  refine ⟨c, hc, N₀, fun n hn => ?_⟩
  simpa only [hexp] using h n hn

end TreeCoverLB
end

theorem solution : type_of% @TreeCoverLB.chk_theorem_1_1 := @TreeCoverLB.chk_theorem_1_1
