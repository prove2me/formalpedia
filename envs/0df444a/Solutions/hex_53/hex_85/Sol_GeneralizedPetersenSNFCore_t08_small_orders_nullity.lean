-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t08_small_orders_nullity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:02:51.18064+00:00
-- url     : https://prove2.me/submissions/ed15aecd-13c8-46b9-9aed-6d4015371772

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution :
    nullityGP2A 6 = 2 ∧ nullityGP2A 7 = 0 ∧ nullityGP2A 9 = 2 ∧
    nullityGP2A 15 = 2 ∧ nullityGP2A 20 = 4 := by
  decide
