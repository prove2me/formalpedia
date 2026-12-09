-- Prove2me | solution 2 for JoinMultipartiteSNFCore.classical_even_wheel_gcd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:18:43.724901+00:00
-- url     : https://prove2.me/submissions/e1012dfa-1cc7-4940-8b16-bdc13e43d68d

theorem solution (s : Nat) :
    Nat.gcd s (1 - 1) = s := by
  simp [Nat.gcd_zero_right]
