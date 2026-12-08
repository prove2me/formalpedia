-- Prove2me | solution 1 for YM181.add_le_add_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:15:14.667709+00:00
-- url     : https://prove2.me/submissions/a45dbc5a-e1c4-495d-a00a-fadc5800c5e9

theorem solution {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction c with
  | zero => rw [Nat.zero_add, Nat.zero_add]; exact h
  | succ k ih => rw [Nat.succ_add, Nat.succ_add]; exact Nat.succ_le_succ ih
