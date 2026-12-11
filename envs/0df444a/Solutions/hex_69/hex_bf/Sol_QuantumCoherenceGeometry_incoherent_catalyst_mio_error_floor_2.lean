-- Prove2me | solution 2 for QuantumCoherenceGeometry.incoherent_catalyst_mio_error_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:29:39.85218+00:00
-- url     : https://prove2.me/submissions/286dbc77-51f3-419c-aa4d-0c121d1def0f

theorem solution (Frho Ftau Fout Dist : Int)
    (hmono : Fout ≤ Frho) (hlt : Frho < Ftau) (hvar : 2 * (Ftau - Fout) ≤ Dist) :
    2 * (Ftau - Frho) ≤ Dist ∧ 0 < Dist := by
  omega
