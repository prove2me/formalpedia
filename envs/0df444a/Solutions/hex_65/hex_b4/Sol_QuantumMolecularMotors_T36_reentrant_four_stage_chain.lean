-- Prove2me | solution 1 for QuantumMolecularMotors.T36_reentrant_four_stage_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:21:36.702955+00:00
-- url     : https://prove2.me/submissions/e6f7a4e3-472f-430d-af4e-9361030b2357

theorem solution :
    -1 < 0 ∧ 3 * 32 < 113 ∧ 3 * 817 > 2440 ∧
    3 * (36 * 8 * 16 + 4 * 49) < 24 * (36 * 16 + 49) := by
  exact ⟨by decide, by decide, by decide, by decide⟩
