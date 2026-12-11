-- Prove2me | solution 1 for TaoFinitaryISP.isp0_iff_fisp0
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:30:02.251551+00:00
-- url     : https://prove2.me/submissions/935a7b1a-ccc4-4907-aae3-85c718682621
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Theorems.hex_00.hex_6b.Thm_TaoFinitaryISP_isp0_iff_isp1
import Theorems.hex_96.hex_13.Thm_TaoFinitaryISP_isp1_iff_isp2
import Theorems.hex_b0.hex_2c.Thm_TaoFinitaryISP_isp2_iff_fisp0
import Mathlib

open TaoFinitaryISP

theorem solution : ISP0 ↔ FISP0 :=
  isp0_iff_isp1.trans (isp1_iff_isp2.trans isp2_iff_fisp0)
