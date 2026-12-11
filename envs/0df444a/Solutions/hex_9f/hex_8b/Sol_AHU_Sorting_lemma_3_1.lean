-- Prove2me | solution 1 for AHU.Sorting.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:37:59.351255+00:00
-- url     : https://prove2.me/submissions/8519c4d7-5417-484a-a847-5d07d0e315f9

import Mathlib
import Definitions.hex_02.hex_37.Def_AHU_Sorting_BinTree

namespace AHU.Sorting

theorem lemma_3_1_aux : ∀ (t : BinTree), t.numLeaves ≤ 2 ^ t.height := by
  intro t
  induction t with
  | leaf => simp [BinTree.height, BinTree.numLeaves]
  | onlyLeft l ih =>
      simp only [BinTree.height, BinTree.numLeaves]
      exact ih.trans (by exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  | onlyRight r ih =>
      simp only [BinTree.height, BinTree.numLeaves]
      exact ih.trans (by exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  | both l r ihl ihr =>
      simp only [BinTree.height, BinTree.numLeaves]
      have hl : l.numLeaves ≤ 2 ^ max l.height r.height := ihl.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
      have hr : r.numLeaves ≤ 2 ^ max l.height r.height := ihr.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
      calc l.numLeaves + r.numLeaves
          ≤ 2 ^ max l.height r.height + 2 ^ max l.height r.height := Nat.add_le_add hl hr
        _ = 2 * 2 ^ max l.height r.height := by ring
        _ = 2 ^ (max l.height r.height + 1) := by rw [pow_succ]; ring

theorem lemma_3_1 (t : BinTree) (h : ℕ) (ht : t.height = h) : t.numLeaves ≤ 2 ^ h := by
  rw [← ht]
  exact lemma_3_1_aux t

end AHU.Sorting

theorem solution (t : AHU.Sorting.BinTree) (h : ℕ) (ht : t.height = h) : t.numLeaves ≤ 2 ^ h :=
  AHU.Sorting.lemma_3_1 t h ht
