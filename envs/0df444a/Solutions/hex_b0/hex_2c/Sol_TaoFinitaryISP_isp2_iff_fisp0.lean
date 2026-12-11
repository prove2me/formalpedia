-- Prove2me | solution 1 for TaoFinitaryISP.isp2_iff_fisp0
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T14:00:18.51508+00:00
-- url     : https://prove2.me/submissions/fc67311a-60bf-4a24-8109-3484387b3a60

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Theorems.hex_f2.hex_7a.Thm_TaoFinitaryISP_fisp0_imp_isp2
import Theorems.hex_08.hex_89.Thm_TaoFinitaryISP_isp2_imp_fisp0

open TaoFinitaryISP in
theorem solution : ISP2 ↔ FISP0 := ⟨isp2_imp_fisp0, fisp0_imp_isp2⟩
