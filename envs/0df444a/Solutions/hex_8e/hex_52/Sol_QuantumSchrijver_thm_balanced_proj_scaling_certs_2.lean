-- Prove2me | solution 2 for QuantumSchrijver.thm_balanced_proj_scaling_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:49:06.976571+00:00
-- url     : https://prove2.me/submissions/7c2fa470-f454-4d53-883a-2422b58e499e

theorem solution :
    ((2 - 1)^1 = 1 ∧ 2^1 = 2) ∧
    ((3 - 1)^2 = 4 ∧ 3^2 = 9) ∧
    ((4 - 1)^3 = 27 ∧ 4^3 = 64) ∧
    ((5 - 1)^4 = 256 ∧ 5^4 = 625) := by
  decide
