-- Prove2me | solution 1 for GaussianEllipticWickTuran.srg_clebsch_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:05:45.897749+00:00
-- url     : https://prove2.me/submissions/b9d8100a-f24d-4fd4-a5bb-fbae3915d919

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution : srgBWitnessMatches 16 5 1 (-3) 5 9 16 := by decide
