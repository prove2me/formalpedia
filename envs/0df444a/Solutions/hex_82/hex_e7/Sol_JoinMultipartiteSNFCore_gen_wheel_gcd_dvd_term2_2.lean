-- Prove2me | solution 2 for JoinMultipartiteSNFCore.gen_wheel_gcd_dvd_term2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:17:30.302628+00:00
-- url     : https://prove2.me/submissions/f8d7f853-3a98-481f-b579-ca7b0f6176ac

theorem solution (a s : Nat) :
    Nat.gcd s (a - 1) ∣ 2 * (a - 1) := by
  exact Nat.dvd_trans (Nat.gcd_dvd_right s (a - 1)) (Nat.dvd_mul_left (a - 1) 2)
