-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.boolean_local_search
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:52:46.463868+00:00
-- url     : https://prove2.me/submissions/b5519958-77ef-47c0-a05e-fd1e9c0612fe

import Theorems.hex_bf.hex_50.Thm_NetworkEquilibriumCLS_LinearNash_discrete_local_search
import Theorems.hex_55.hex_12.Thm_NetworkEquilibriumCLS_LinearNash_maxcut_pls_background
import Theorems.hex_7c.hex_8f.Thm_NetworkEquilibriumCLS_LinearNash_localopt_in_pls
import Theorems.hex_b9.hex_d9.Thm_NetworkEquilibriumCLS_LinearNash_maxcut_boolean_reduces
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

open NetworkEquilibriumCLS.LinearNash

theorem solution : SearchReduces quadraticSearch booleanSearch :=
  ConstrSOSP.searchReduces_trans _ _ _ discrete_local_search
    (ConstrSOSP.searchReduces_trans _ _ _ (maxcut_pls_background.2 _ localopt_in_pls)
      maxcut_boolean_reduces)
