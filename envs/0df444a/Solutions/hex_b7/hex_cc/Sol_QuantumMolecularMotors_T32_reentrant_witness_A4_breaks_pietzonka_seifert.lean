-- Prove2me | solution 1 for QuantumMolecularMotors.T32_reentrant_witness_A4_breaks_pietzonka_seifert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:20:40.618879+00:00
-- url     : https://prove2.me/submissions/65d7cdfb-3226-4d24-8c67-62ace97ee9e0

theorem solution :
    (16 * 6 * 16 + 2 * 49) = 2 * 817 ∧
    16 * (16 * 16 + 49) = 2 * 2440 ∧
    3 * 817 > 2440 := by
  exact ⟨by decide, by decide, by decide⟩
