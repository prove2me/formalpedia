-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_subset_Icc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:27:29.821388+00:00
-- url     : https://prove2.me/submissions/f9f4f4fc-a96c-47f4-8941-73e7aa2fdac0

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Theorems.hex_d9.hex_ee.Thm_Prove2MeUpperLowerLurothInterval_lowerDigitSet_subset_Ioc

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    closure (lowerDigitSet k) ⊆ Set.Icc 0 (diameter k) := by
  exact isClosed_Icc.closure_subset_iff.mpr (Set.Subset.trans (lowerDigitSet_subset_Ioc k hk) Set.Ioc_subset_Icc_self)
