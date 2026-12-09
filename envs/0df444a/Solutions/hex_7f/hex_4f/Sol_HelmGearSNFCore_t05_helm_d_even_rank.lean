-- Prove2me | solution 1 for HelmGearSNFCore.t05_helm_d_even_rank
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:43:28.878395+00:00
-- url     : https://prove2.me/submissions/1f3ca7de-d753-4da6-89b1-cf226d6d7b78

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution (n : Nat) (hn : n ≥ 4) :
    n + (n - 2) + 3 = 2 * n + 1 := by omega
