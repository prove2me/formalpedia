-- Prove2me | solution 1 for HelmGearSNFCore.t04_helm_d_odd_rank
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:43:17.463639+00:00
-- url     : https://prove2.me/submissions/78ae204c-4079-49ba-88e1-c4e64588cd52

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution (n : Nat) (hn : n ≥ 3) :
    (n + 1) + (n - 1) + 1 = 2 * n + 1 := by omega
