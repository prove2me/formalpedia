-- Prove2me | solution 1 for UnconditionalPebbling.prop_4_3_split_budget_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:02:41.143471+00:00
-- url     : https://prove2.me/submissions/930f0494-6bfd-449a-80a3-e8f871d03f13

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution (a b c_h c_h' tot s_K s_I : Nat)
    (ha : 1 ≤ a) (htot : a + b + 1 ≤ tot) (hsK : s_K ≤ a - 1) (hsI : s_I ≤ b)
    (hch1 : 1 ≤ c_h) (hacc : 2 * c_h' = tot + c_h - s_K - s_I) :
    2 ≤ c_h' := by
  omega
