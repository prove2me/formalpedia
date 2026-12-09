-- Prove2me | solution 1 for TwinModuleCore.split_mult_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:18:33.485582+00:00
-- url     : https://prove2.me/submissions/b6c94fb4-8186-40cc-bedc-031bc108af2f

theorem solution (a b : Nat) (ha : 2 ≤ a) (hab : a ≤ b) :
    2 + (a - 2) + (b - a) + (a - 2) + 1 + 1 = a + b := by
  omega
