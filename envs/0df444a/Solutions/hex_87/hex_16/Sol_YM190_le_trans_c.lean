-- Prove2me | solution 1 for YM190.le_trans_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:50:20.475023+00:00
-- url     : https://prove2.me/submissions/2c8d72e4-271b-4a40-920d-cd11102a25d8

theorem solution {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih
