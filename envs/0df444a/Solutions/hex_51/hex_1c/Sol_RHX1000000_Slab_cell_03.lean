-- Prove2me | solution 1 for RHX1000000.Slab.cell_03
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:59:17.398243+00:00
-- url     : https://prove2.me/submissions/8ff48dff-45c5-40fe-82ee-3fedb9431077

import Definitions.hex_69.hex_82.Def_RHX_Slab1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_a4.hex_80.Thm_RHX1000000_Run_C03_blk0
import Theorems.hex_0e.hex_da.Thm_RHX1000000_Run_C03_blk1
import Theorems.hex_c5.hex_d2.Thm_RHX1000000_Run_C03_blk2
import Theorems.hex_a3.hex_8f.Thm_RHX1000000_Run_C03_blk3
import Theorems.hex_a4.hex_4b.Thm_RHX1000000_Run_C03_blk4
import Theorems.hex_b2.hex_a1.Thm_RHX1000000_Run_C03_blk5
import Theorems.hex_18.hex_f8.Thm_RHX1000000_Run_C03_blk6
import Theorems.hex_dc.hex_ac.Thm_RHX1000000_Run_C03_blk7
import Theorems.hex_e1.hex_75.Thm_RHX1000000_Run_C03_blk8
import Theorems.hex_7d.hex_95.Thm_RHX1000000_Run_C03_blk9
import Theorems.hex_d7.hex_73.Thm_RHX1000000_Run_C03_run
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

namespace RHX1000000.Slab.C03
end RHX1000000.Slab.C03

theorem RHX1000000.Slab.cell_03 : Arb4.cellOK RHX1000000.Slab.S 3 = true :=
  RHX.cellOK_of_run _ _ _ RHX1000000.Run.C03.run (by decide +kernel)
open ArbEcon.Off in
theorem solution : Arb4.cellOK RHX1000000.Slab.S 3 = true := by
  apply RHX1000000.Slab.cell_03 <;> assumption
