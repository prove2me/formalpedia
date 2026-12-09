-- Prove2me | solution 1 for RHX1000000.Slab.cell_06
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T09:24:38.252843+00:00
-- url     : https://prove2.me/submissions/55c44bcb-1c71-4a91-8bcb-a8c9f83916ac

import Definitions.hex_69.hex_82.Def_RHX_Slab1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_aa.hex_bb.Thm_RHX1000000_Run_C06_blk0
import Theorems.hex_0b.hex_3a.Thm_RHX1000000_Run_C06_blk1
import Theorems.hex_78.hex_b7.Thm_RHX1000000_Run_C06_blk2
import Theorems.hex_91.hex_97.Thm_RHX1000000_Run_C06_blk3
import Theorems.hex_74.hex_b4.Thm_RHX1000000_Run_C06_blk4
import Theorems.hex_49.hex_96.Thm_RHX1000000_Run_C06_blk5
import Theorems.hex_c0.hex_dc.Thm_RHX1000000_Run_C06_blk6
import Theorems.hex_04.hex_af.Thm_RHX1000000_Run_C06_blk7
import Theorems.hex_c5.hex_5a.Thm_RHX1000000_Run_C06_blk8
import Theorems.hex_9e.hex_85.Thm_RHX1000000_Run_C06_blk9
import Theorems.hex_6f.hex_49.Thm_RHX1000000_Run_C06_run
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

namespace RHX1000000.Slab.C06
end RHX1000000.Slab.C06

theorem RHX1000000.Slab.cell_06 : Arb4.cellOK RHX1000000.Slab.S 6 = true :=
  RHX.cellOK_of_run _ _ _ RHX1000000.Run.C06.run (by decide +kernel)
open ArbEcon.Off in
theorem solution : Arb4.cellOK RHX1000000.Slab.S 6 = true := by
  apply RHX1000000.Slab.cell_06 <;> assumption
