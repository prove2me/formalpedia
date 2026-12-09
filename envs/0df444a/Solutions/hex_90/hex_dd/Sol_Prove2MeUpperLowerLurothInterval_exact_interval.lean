-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.exact_interval
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:08:16.768822+00:00
-- url     : https://prove2.me/submissions/32eaf4a3-848f-47a8-8844-98bab1f96803
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Theorems.hex_29.hex_5a.Thm_Prove2MeUpperLowerLurothInterval_setSum_subset_Ioc
import Theorems.hex_24.hex_a9.Thm_Prove2MeUpperLowerLurothInterval_Ioc_subset_setSum

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    setSum (upperDigitSet k) (lowerDigitSet k) = Set.Ioc (diameter k) (1 + diameter k) := by
  exact Set.Subset.antisymm (setSum_subset_Ioc k hk) (Ioc_subset_setSum k hk)
