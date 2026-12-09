-- Prove2me | solution 1 for TwinModuleCore.split_lcm_dvd_prod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:20:35.883437+00:00
-- url     : https://prove2.me/submissions/a1d09cb2-1da3-41f7-9b3f-19bbc2730a9e

theorem solution (a b : Nat) :
    Nat.lcm a (a + b) ∣ a * (a + b) := by
  refine ⟨Nat.gcd a (a + b), ?_⟩
  rw [Nat.mul_comm (Nat.lcm a (a + b)) (Nat.gcd a (a + b)), Nat.gcd_mul_lcm]
