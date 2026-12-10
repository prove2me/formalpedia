-- Prove2me | solution 1 for YM191Core.add_le_add_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:33:18.871943+00:00
-- url     : https://prove2.me/submissions/2fd0e236-4641-417a-8db2-6567826de884

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k + a ≤ k + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih
