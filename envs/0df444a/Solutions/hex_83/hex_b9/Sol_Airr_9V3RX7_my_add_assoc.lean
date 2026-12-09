-- Prove2me | solution 1 for Airr_9V3RX7.my_add_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:20:30.840246+00:00
-- url     : https://prove2.me/submissions/999d5af8-4604-447d-bdf8-2cd64cdf1176

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (solution a b c)
