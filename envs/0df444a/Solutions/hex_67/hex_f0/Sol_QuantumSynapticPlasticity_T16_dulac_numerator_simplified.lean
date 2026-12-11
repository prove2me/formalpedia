-- Prove2me | solution 1 for QuantumSynapticPlasticity.T16_dulac_numerator_simplified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:50:09.570778+00:00
-- url     : https://prove2.me/submissions/e2527a7c-90dd-4304-aa2d-f8aa048777bd

theorem solution (y2 z2 : Int) :
    (1 - y2 - z2) + 3 * y2 = 1 + 2 * y2 - z2 := by omega
