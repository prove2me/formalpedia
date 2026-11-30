-- Prove2me | solution 2 for NetworkEquilibriumCLS.LinearNash.localopt_to_maxcut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:08:52.693084+00:00
-- url     : https://prove2.me/submissions/371c0c90-7fed-42c8-9216-a77e6405cad6

import Theorems.hex_35.hex_37.Thm_NetworkEquilibriumCLS_LinearNash_localopt_to_circuitflipB
import Theorems.hex_f7.hex_c7.Thm_NetworkEquilibriumCLS_LinearNash_circuitflipB_to_norflip
import Theorems.hex_70.hex_71.Thm_NetworkEquilibriumCLS_LinearNash_norflip_to_maxcut
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

open NetworkEquilibriumCLS.LinearNash

theorem solution : SearchReduces ConstrSOSP.LocalOpt maxcutSearch :=
  ConstrSOSP.searchReduces_trans _ _ _ localopt_to_circuitflipB
    (ConstrSOSP.searchReduces_trans _ _ _ circuitflipB_to_norflip norflip_to_maxcut)
