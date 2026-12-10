-- Prove2me | solution 1 for YMThetaVacuum.lam4_leeyang_strip_strictly_increasing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:08:42.868795+00:00
-- url     : https://prove2.me/submissions/f5c678d7-1fcc-4766-ad03-fbde76b04af1

import Definitions.hex_c9.hex_4e.Def_ThetaVacuumCerts_8SHBBM

open YMThetaVacuum

theorem solution : isStrictlyIncreasing lam4Strips = true := by
  decide
