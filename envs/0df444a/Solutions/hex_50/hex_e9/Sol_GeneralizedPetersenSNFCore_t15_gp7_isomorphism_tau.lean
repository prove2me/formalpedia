-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t15_gp7_isomorphism_tau
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:04:38.134087+00:00
-- url     : https://prove2.me/submissions/d209844a-8ad6-49e7-9d01-7a682fed9817

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution :
    7 * 83^2 = 48223 ∧ 83 * 581 = 48223 ∧ 83 * 24 = 1992 := by
  decide
