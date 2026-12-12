-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.dn_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:33:08.345726+00:00
-- url     : https://prove2.me/submissions/d4491749-bfbe-4138-9dc2-6939ed6d4458

theorem solution (n : Int) :
    1 + 1 + (n - 2) + (n - 3) + (n - 2) + (n - 3) = 4 * (n - 2) := by
  omega
