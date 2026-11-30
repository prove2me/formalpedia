-- Prove2me | solution 1 for FullHolant.Supplement.eq_F_62_translation_table
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:25:41.987445+00:00
-- url     : https://prove2.me/submissions/835fdddc-b8a6-43b6-934f-59bd76fc3a47

import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic

theorem solution :
    (∀ h t : Fin 8, h.val ≠ 0 →
        t.val ^^^ h.val < 8 ∧ (t.val ^^^ h.val) ^^^ h.val = t.val ∧ t.val ^^^ h.val ≠ t.val) ∧
    (∀ a b : Fin 8, a ≠ b →
        a.val ^^^ b.val < 8 ∧ a.val ^^^ b.val ≠ 0 ∧ b.val = a.val ^^^ (a.val ^^^ b.val) ∧
        ∀ h : Fin 8, b.val = a.val ^^^ h.val → h.val = a.val ^^^ b.val) ∧
    (∀ row ∈ ([(1, [(0, 1), (2, 3), (4, 5), (6, 7)]), (2, [(0, 2), (1, 3), (4, 6), (5, 7)]),
              (3, [(0, 3), (1, 2), (4, 7), (5, 6)]), (4, [(0, 4), (1, 5), (2, 6), (3, 7)]),
              (5, [(0, 5), (1, 4), (2, 7), (3, 6)]), (6, [(0, 6), (1, 7), (2, 4), (3, 5)]),
              (7, [(0, 7), (1, 6), (2, 5), (3, 4)])] : List (ℕ × List (ℕ × ℕ))),
        (∀ e ∈ row.2, e.1 ^^^ e.2 = row.1) ∧
        (row.2.flatMap (fun e => [e.1, e.2])).Nodup ∧
        (row.2.flatMap (fun e => [e.1, e.2])).length = 8 ∧
        ∀ x ∈ row.2.flatMap (fun e => [e.1, e.2]), x < 8) ∧
    7 * 4 = Nat.choose 8 2 := by
  refine ⟨by decide, by decide, by decide, by decide⟩
