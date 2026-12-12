-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.cn_phi_and_sm_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:32:23.374555+00:00
-- url     : https://prove2.me/submissions/0cd8ca2c-3a76-4660-a024-e4bfbcb7b0bf

theorem solution (n : Int) :
    4 * n + 2 * n * (n - 1) = 2 * n * (n + 1) ∧
    n * (n + 1) - 1 = n * n + n - 1 := by
  constructor <;> grind
