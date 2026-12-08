-- Prove2me | solution 1 for FreeProbCore.catalan_pos_and_table
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:56:41.646462+00:00
-- url     : https://prove2.me/submissions/6470e8f5-b8b0-49ae-9c33-0e5145565bb5

import Definitions.hex_84.hex_79.Def_FreeProbCore_8B4TNQ

open FreeProbCore

theorem solution (n : Nat) :
    1 ≤ catalan n ∧
    (catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14) := by
  have hvec_pos : ∀ (m : Nat) (i : Fin (m + 1)), 1 ≤ catalanVec m i := by
    intro m
    induction m with
    | zero => intro i; exact Nat.le_refl 1
    | succ k ih =>
      intro i
      change 1 ≤ if h : i.val < k + 1 then catalanVec k ⟨i.val, h⟩
                 else sumFinNat (fun j : Fin (k + 1) => catalanVec k j * catalanVec k ⟨k - j.val, by omega⟩)
      split
      · exact ih _
      · have hge_last : ∀ {r : Nat} (f : Fin (r + 1) → Nat), f (Fin.last r) ≤ sumFinNat f := by
          intro r f; unfold sumFinNat; omega
        have hl := hge_last (fun j : Fin (k + 1) => catalanVec k j * catalanVec k ⟨k - j.val, by omega⟩)
        have ha := ih (Fin.last k)
        have hb := ih ⟨k - (Fin.last k).val, by omega⟩
        have hmul : 1 ≤ catalanVec k (Fin.last k) * catalanVec k ⟨k - (Fin.last k).val, by omega⟩ :=
          Nat.mul_le_mul ha hb
        omega
  exact ⟨hvec_pos n (Fin.last n), rfl, rfl, rfl, rfl, rfl⟩
