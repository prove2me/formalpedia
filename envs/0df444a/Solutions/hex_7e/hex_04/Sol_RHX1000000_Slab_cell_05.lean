-- Prove2me | solution 1 for RHX1000000.Slab.cell_05
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T09:09:03.226159+00:00
-- url     : https://prove2.me/submissions/d702ff19-b561-488d-a9de-7c8cb65ca7f6

import Definitions.hex_69.hex_82.Def_RHX_Slab1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_7c.hex_98.Thm_RHX1000000_Run_C05_blk0
import Theorems.hex_c3.hex_02.Thm_RHX1000000_Run_C05_blk1
import Theorems.hex_fd.hex_1b.Thm_RHX1000000_Run_C05_blk2
import Theorems.hex_bc.hex_a0.Thm_RHX1000000_Run_C05_blk3
import Theorems.hex_f4.hex_b4.Thm_RHX1000000_Run_C05_blk4
import Theorems.hex_b3.hex_73.Thm_RHX1000000_Run_C05_blk5
import Theorems.hex_f5.hex_ac.Thm_RHX1000000_Run_C05_blk6
import Theorems.hex_f0.hex_13.Thm_RHX1000000_Run_C05_blk7
import Theorems.hex_8a.hex_3f.Thm_RHX1000000_Run_C05_blk8
import Theorems.hex_17.hex_13.Thm_RHX1000000_Run_C05_blk9
import Theorems.hex_89.hex_2c.Thm_RHX1000000_Run_C05_run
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

namespace RHX1000000.Slab.C05
end RHX1000000.Slab.C05

theorem RHX1000000.Slab.cell_05 : Arb4.cellOK RHX1000000.Slab.S 5 = true :=
  RHX.cellOK_of_run _ _ _ RHX1000000.Run.C05.run (by decide +kernel)
open ArbEcon.Off in
theorem solution : Arb4.cellOK RHX1000000.Slab.S 5 = true := by
  apply RHX1000000.Slab.cell_05 <;> assumption
