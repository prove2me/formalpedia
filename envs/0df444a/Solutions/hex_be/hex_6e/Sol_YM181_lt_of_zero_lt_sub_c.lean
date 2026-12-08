-- Prove2me | solution 1 for YM181.lt_of_zero_lt_sub_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:16:39.444397+00:00
-- url     : https://prove2.me/submissions/f2767343-c421-4b67-bc79-eeb3a55ffa15

theorem solution {r s : Nat} (h : 0 < r - s) : s < r := by
  induction s generalizing r with
  | zero =>
    rw [Nat.sub_zero] at h
    exact h
  | succ k ih =>
    cases r with
    | zero =>
      rw [Nat.zero_sub] at h
      cases h
    | succ r' =>
      rw [Nat.succ_sub_succ] at h
      exact Nat.succ_lt_succ (ih h)
