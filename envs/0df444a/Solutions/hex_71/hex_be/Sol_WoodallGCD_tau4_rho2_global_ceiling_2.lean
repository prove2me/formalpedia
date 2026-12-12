-- Prove2me | solution 2 for WoodallGCD.tau4_rho2_global_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:52:31.421868+00:00
-- url     : https://prove2.me/submissions/651a53c1-e6a4-4e3d-97f6-d05cfaf7d047

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (phi : Int) (h : 2 * phi ≥ -1) : phi ≥ 0 := by omega
