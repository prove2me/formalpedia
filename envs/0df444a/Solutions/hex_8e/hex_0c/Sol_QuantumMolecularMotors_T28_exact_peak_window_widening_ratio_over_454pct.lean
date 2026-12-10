-- Prove2me | solution 1 for QuantumMolecularMotors.T28_exact_peak_window_widening_ratio_over_454pct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:19:44.582533+00:00
-- url     : https://prove2.me/submissions/b18f0800-b276-4e2a-add1-87a56efbb8d3

theorem solution :
    6300 * 6300 * 5 > 14087 * 14087 ∧
    49 * 100 < 16 * 324 := by
  exact ⟨by decide, by decide⟩
