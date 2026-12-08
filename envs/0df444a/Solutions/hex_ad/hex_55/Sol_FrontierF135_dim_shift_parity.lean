-- Prove2me | solution 1 for FrontierF135.dim_shift_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:28:36.487451+00:00
-- url     : https://prove2.me/submissions/e4b723b6-4c15-48c2-8443-c75268563878

theorem solution (d : Nat) :
    (d % 2 = 0 → (d - 1 + 1) % 2 = 0 ∨ d = 0) ∧ (d % 2 = 1 → (d - 1 + 1) % 2 = 1) := by
  constructor <;> intro h <;> omega
