-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.cert_diam2_n6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:04:05.049578+00:00
-- url     : https://prove2.me/submissions/c9bcfe86-cba6-40a0-876e-ae80f4b8a79f

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution : checkDiamThreshold 2 6 = true := by decide
