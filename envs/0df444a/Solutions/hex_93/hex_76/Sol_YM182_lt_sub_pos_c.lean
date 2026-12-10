-- Prove2me | solution 1 for YM182.lt_sub_pos_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:29:28.076062+00:00
-- url     : https://prove2.me/submissions/e9b09eab-982d-40ec-af92-e00a7a9059c8

theorem solution (a b : Nat) (h : b < a) : 0 < a - b := by
  induction b generalizing a with
  | zero =>
    rw [Nat.sub_zero]
    exact h
  | succ k ih =>
    cases a with
    | zero => cases h
    | succ a' =>
      rw [Nat.succ_sub_succ]
      exact ih a' (Nat.lt_of_succ_lt_succ h)
