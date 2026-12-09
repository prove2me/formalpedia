-- Prove2me | solution 1 for RHX1000000.Slab.cell_08
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T09:34:03.685322+00:00
-- url     : https://prove2.me/submissions/bcb248d4-c569-4aa4-8fc1-9e97fbf1ef1a

import Definitions.hex_69.hex_82.Def_RHX_Slab1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_84.hex_60.Thm_RHX1000000_Run_C08_blk0
import Theorems.hex_2e.hex_5e.Thm_RHX1000000_Run_C08_blk1
import Theorems.hex_20.hex_2b.Thm_RHX1000000_Run_C08_blk2
import Theorems.hex_4f.hex_11.Thm_RHX1000000_Run_C08_blk3
import Theorems.hex_9c.hex_7e.Thm_RHX1000000_Run_C08_blk4
import Theorems.hex_a6.hex_18.Thm_RHX1000000_Run_C08_blk5
import Theorems.hex_f6.hex_36.Thm_RHX1000000_Run_C08_blk6
import Theorems.hex_33.hex_fa.Thm_RHX1000000_Run_C08_blk7
import Theorems.hex_07.hex_d7.Thm_RHX1000000_Run_C08_blk8
import Theorems.hex_16.hex_bf.Thm_RHX1000000_Run_C08_blk9
import Theorems.hex_a0.hex_cf.Thm_RHX1000000_Run_C08_run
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

namespace RHX1000000.Slab.C08
end RHX1000000.Slab.C08

theorem RHX1000000.Slab.cell_08 : Arb4.cellOK RHX1000000.Slab.S 8 = true :=
  RHX.cellOK_of_run _ _ _ RHX1000000.Run.C08.run (by decide +kernel)
open ArbEcon.Off in
theorem solution : Arb4.cellOK RHX1000000.Slab.S 8 = true := by
  apply RHX1000000.Slab.cell_08 <;> assumption
