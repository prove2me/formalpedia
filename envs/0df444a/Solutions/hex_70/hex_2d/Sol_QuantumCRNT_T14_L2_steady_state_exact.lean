-- Prove2me | solution 1 for QuantumCRNT.T14_L2_steady_state_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:37:22.24808+00:00
-- url     : https://prove2.me/submissions/78620a5b-f173-4217-9143-884bfb55c10d

theorem solution (k12 k21 Om g : Int) :
    (4 * (Om * Om) + 2 * g * k21 + k12 * k21 + k21 * k21) +
    (4 * (Om * Om) + 2 * g * k12 + k12 * k12 + k12 * k21) =
    8 * (Om * Om) + 2 * g * k12 + 2 * g * k21 + k12 * k12 + 2 * (k12 * k21) + k21 * k21 := by
  omega
