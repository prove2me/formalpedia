-- Prove2me | solution 1 for HelmGearSNFCore.t13_gear_d_top_2n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:45:25.422247+00:00
-- url     : https://prove2.me/submissions/d160bdc5-3c73-40fe-a600-eb6368eba45b

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution (n : Nat) : 2 * n = n + n := by omega
