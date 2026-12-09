-- Prove2me | solution 1 for RHX1000000.Slab.cell_09
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T09:34:05.585036+00:00
-- url     : https://prove2.me/submissions/175b7b99-fd79-4b05-8e32-b3e86715bfa5

import Definitions.hex_69.hex_82.Def_RHX_Slab1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_a5.hex_ba.Thm_RHX1000000_Run_C09_blk0
import Theorems.hex_6e.hex_30.Thm_RHX1000000_Run_C09_blk1
import Theorems.hex_95.hex_d7.Thm_RHX1000000_Run_C09_blk2
import Theorems.hex_65.hex_ab.Thm_RHX1000000_Run_C09_blk3
import Theorems.hex_2e.hex_f0.Thm_RHX1000000_Run_C09_blk4
import Theorems.hex_76.hex_c5.Thm_RHX1000000_Run_C09_blk5
import Theorems.hex_70.hex_85.Thm_RHX1000000_Run_C09_blk6
import Theorems.hex_3a.hex_a5.Thm_RHX1000000_Run_C09_blk7
import Theorems.hex_cf.hex_d0.Thm_RHX1000000_Run_C09_blk8
import Theorems.hex_77.hex_05.Thm_RHX1000000_Run_C09_blk9
import Theorems.hex_c4.hex_cf.Thm_RHX1000000_Run_C09_run
import Theorems.hex_93.hex_54.Thm_RHX_accBeq_eq
import Theorems.hex_05.hex_a8.Thm_RHX_accsBeq_eq
import Theorems.hex_22.hex_be.Thm_RHX_boxOK_of_run
import Theorems.hex_fd.hex_63.Thm_RHX_cellOK_of_run
import Theorems.hex_14.hex_7a.Thm_RHX_pieceOK_of_run
import Theorems.hex_71.hex_2a.Thm_RHX_runO_add
import Theorems.hex_4a.hex_49.Thm_RHX_runO_chain
import Theorems.hex_ae.hex_a7.Thm_RHX_runO_succ
import Theorems.hex_4e.hex_19.Thm_RHX_stoBeq_eq
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Slab.C09
end RHX1000000.Slab.C09

theorem RHX1000000.Slab.cell_09 : Arb4.cellOK RHX1000000.Slab.S 9 = true :=
  RHX.cellOK_of_run _ _ _ RHX1000000.Run.C09.run (by decide +kernel)
open ArbEcon.Off in
theorem solution : Arb4.cellOK RHX1000000.Slab.S 9 = true := by
  apply RHX1000000.Slab.cell_09 <;> assumption
