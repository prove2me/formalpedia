-- Prove2me | solution 1 for QuantumCoherenceGeometry.incoherent_catalyst_mio_error_floor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:27:34.792708+00:00
-- url     : https://prove2.me/submissions/1d42184c-bd0c-4dda-b148-fcc42b7aeb2f

import Mathlib
theorem solution (Frho Ftau Fout Dist : Int)
    (hmono : Fout ≤ Frho) (hlt : Frho < Ftau) (hvar : 2 * (Ftau - Fout) ≤ Dist) :
    2 * (Ftau - Frho) ≤ Dist ∧ 0 < Dist := by
  constructor <;> omega
