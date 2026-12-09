-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t12_petersen_tau
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:03:47.337133+00:00
-- url     : https://prove2.me/submissions/6b2486b5-5a9b-4c38-ae14-ffea078f3df4

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution :
    5 * 20^2 = 2000 ∧ 2 * 10 * 10 * 10 = 2000 := by
  decide
