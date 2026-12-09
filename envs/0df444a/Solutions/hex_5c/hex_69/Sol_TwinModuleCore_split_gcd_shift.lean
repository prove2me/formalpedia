-- Prove2me | solution 1 for TwinModuleCore.split_gcd_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:19:01.532052+00:00
-- url     : https://prove2.me/submissions/42fe387a-bc31-45be-9203-2c4e20685f50

theorem solution (a b : Nat) :
    Nat.gcd a (a + b) = Nat.gcd a b := by
  rw [Nat.add_comm a b, Nat.gcd_add_self_right]
