-- Prove2me | solution 1 for JoinMultipartiteSNFCore.gen_wheel_gcd_dvd_term2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:15:23.069651+00:00
-- url     : https://prove2.me/submissions/641db40f-f53d-495c-9512-ec52b0880825


theorem solution (a s : Nat) :
    Nat.gcd s (a - 1) ∣ 2 * (a - 1) := by
  exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ _)
#print axioms solution
