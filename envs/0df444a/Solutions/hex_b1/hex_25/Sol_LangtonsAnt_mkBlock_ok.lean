-- Prove2me | solution 1 for LangtonsAnt.mkBlock_ok
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:22.889694+00:00
-- url     : https://prove2.me/submissions/66f64f27-2979-4faa-812b-d139668f7ab6

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_29.hex_e2.Thm_LangtonsAnt_crun_fst
import Theorems.hex_97.hex_c0.Thm_LangtonsAnt_crun_snd

open LangtonsAnt in
theorem solution (c : CSt) : (mkBlock c).Ok c.abs where
  start := rfl
  stop := crun_fst P c
  ps := crun_snd P c
  blk := fun z h => mem_toList_of_contains c.black z h
  blk' := fun z h => by
    have e : (run P c.abs).col z = (crun P c).1.black.contains z := by rw [← crun_fst P c]; rfl
    rw [e] at h
    exact mem_toList_of_contains _ z h
