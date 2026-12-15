-- Prove2me | solution 1 for LangtonsAnt.crunFast_blank_pos
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:25.564275+00:00
-- url     : https://prove2.me/submissions/2135c62f-07be-404a-9f0e-ed4716d9939b

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
import Theorems.hex_a0.hex_af.Thm_LangtonsAnt_abs_crunFast
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs

open LangtonsAnt in
theorem solution (t : Nat) : (crunFast t (initC [])).pos = bpos t := by
  show (crunFast t (initC [])).abs.pos = bpos t
  rw [abs_crunFast, initC_abs]
  rfl
