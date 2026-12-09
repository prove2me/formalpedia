-- Prove2me | solution 1 for HelmGearSNFCore.t10_helm_q_odd_n3_n5_n7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:44:40.924474+00:00
-- url     : https://prove2.me/submissions/e75bb15e-c64b-4bcc-83d9-cfaeecf21ca1

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution :
    4 * 3 * fib 3 = 24 ∧ 4 * 5 * fib 5 = 100 ∧ 4 * 7 * fib 7 = 364 := by decide
