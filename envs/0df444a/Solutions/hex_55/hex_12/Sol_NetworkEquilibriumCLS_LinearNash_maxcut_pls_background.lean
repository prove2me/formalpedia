-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.maxcut_pls_background
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:14.052791+00:00
-- url     : https://prove2.me/submissions/e464294b-3b15-4941-b631-93650acc35c6

import Theorems.hex_34.hex_ba.Thm_NetworkEquilibriumCLS_LinearNash_maxcut_in_pls
import Theorems.hex_4c.hex_a2.Thm_NetworkEquilibriumCLS_LinearNash_localopt_to_maxcut
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

open NetworkEquilibriumCLS.LinearNash

theorem solution : PLSComplete maxcutSearch :=
  ⟨maxcut_in_pls, fun R hR => ConstrSOSP.searchReduces_trans _ _ _ hR.2 localopt_to_maxcut⟩
