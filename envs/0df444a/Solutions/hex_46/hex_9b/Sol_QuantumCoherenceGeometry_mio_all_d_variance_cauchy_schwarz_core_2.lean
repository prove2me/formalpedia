-- Prove2me | solution 2 for QuantumCoherenceGeometry.mio_all_d_variance_cauchy_schwarz_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:23:24.157792+00:00
-- url     : https://prove2.me/submissions/e99b89c6-2b1a-4a4a-9837-2af18918d769

theorem solution (d Z S : Int)
    (hcs : Z * Z ≤ d * S) :
    (Z * Z - S) * d ≤ (d - 1) * (Z * Z) ∧
    (d - 1) * (Z * Z) - (Z * Z - S) * d = d * S - Z * Z := by
  have hid : (d - 1) * (Z * Z) - (Z * Z - S) * d = d * S - Z * Z := by grind
  exact ⟨by omega, hid⟩
