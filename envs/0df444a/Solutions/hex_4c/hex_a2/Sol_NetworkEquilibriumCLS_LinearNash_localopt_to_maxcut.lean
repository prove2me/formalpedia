-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.localopt_to_maxcut
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:12:33.874671+00:00
-- url     : https://prove2.me/submissions/9ae67d22-39ad-4187-92e7-e29cf35038f1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b2.hex_9e.Thm_NetworkEquilibriumCLS_LinearNash_localopt_to_circuitflip
import Theorems.hex_fa.hex_69.Thm_NetworkEquilibriumCLS_LinearNash_circuitflip_to_maxcut
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

open NetworkEquilibriumCLS.LinearNash

theorem solution : SearchReduces ConstrSOSP.LocalOpt maxcutSearch :=
  ConstrSOSP.searchReduces_trans _ _ _ localopt_to_circuitflip circuitflip_to_maxcut
