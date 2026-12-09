-- Prove2me | solution 1 for HelmGearSNFCore.t14_helm_lq_nonzero_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:45:36.709053+00:00
-- url     : https://prove2.me/submissions/f161b942-1d5c-443e-b453-65d34dc8a253

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution (n : Nat) (hn : n ≥ 3) :
    (2 * n - 2) + 2 = 2 * n := by omega
