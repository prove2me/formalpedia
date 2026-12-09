-- Prove2me | solution 1 for RHX1000000.Slab.cell_07
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T09:27:24.008701+00:00
-- url     : https://prove2.me/submissions/945aee28-11b4-4ac9-ad61-674279535528

import Definitions.hex_69.hex_82.Def_RHX_Slab1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_d4.hex_69.Thm_RHX1000000_Run_C07_blk0
import Theorems.hex_c5.hex_98.Thm_RHX1000000_Run_C07_blk1
import Theorems.hex_30.hex_2e.Thm_RHX1000000_Run_C07_blk2
import Theorems.hex_35.hex_dd.Thm_RHX1000000_Run_C07_blk3
import Theorems.hex_5f.hex_1d.Thm_RHX1000000_Run_C07_blk4
import Theorems.hex_87.hex_bc.Thm_RHX1000000_Run_C07_blk5
import Theorems.hex_cd.hex_69.Thm_RHX1000000_Run_C07_blk6
import Theorems.hex_69.hex_14.Thm_RHX1000000_Run_C07_blk7
import Theorems.hex_45.hex_a7.Thm_RHX1000000_Run_C07_blk8
import Theorems.hex_ad.hex_2d.Thm_RHX1000000_Run_C07_blk9
import Theorems.hex_49.hex_37.Thm_RHX1000000_Run_C07_run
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

namespace RHX1000000.Slab.C07
end RHX1000000.Slab.C07

theorem RHX1000000.Slab.cell_07 : Arb4.cellOK RHX1000000.Slab.S 7 = true :=
  RHX.cellOK_of_run _ _ _ RHX1000000.Run.C07.run (by decide +kernel)
open ArbEcon.Off in
theorem solution : Arb4.cellOK RHX1000000.Slab.S 7 = true := by
  apply RHX1000000.Slab.cell_07 <;> assumption
