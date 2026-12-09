-- Prove2me | solution 1 for FrontierF134.cp_lap_factor_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:22:26.699132+00:00
-- url     : https://prove2.me/submissions/24fdb5f0-e03e-4282-acfb-6f146b039a3c

theorem solution (n : Nat) :
    (4 * (n - 1)) ∣ (4 * n * (n - 1)) := by
  refine ⟨n, ?_⟩
  rw [Nat.mul_assoc 4 (n - 1) n, Nat.mul_comm (n - 1) n, ← Nat.mul_assoc 4 n (n - 1)]
