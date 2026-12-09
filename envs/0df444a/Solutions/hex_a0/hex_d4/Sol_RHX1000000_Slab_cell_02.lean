-- Prove2me | solution 1 for RHX1000000.Slab.cell_02
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:46:24.333096+00:00
-- url     : https://prove2.me/submissions/6e3874d3-4983-4f5b-9845-c46d64224084

import Definitions.hex_69.hex_82.Def_RHX_Slab1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_ff.hex_65.Thm_RHX1000000_Run_C02_blk0
import Theorems.hex_39.hex_a4.Thm_RHX1000000_Run_C02_blk1
import Theorems.hex_ce.hex_ea.Thm_RHX1000000_Run_C02_blk2
import Theorems.hex_e0.hex_ac.Thm_RHX1000000_Run_C02_blk3
import Theorems.hex_31.hex_56.Thm_RHX1000000_Run_C02_blk4
import Theorems.hex_7c.hex_04.Thm_RHX1000000_Run_C02_blk5
import Theorems.hex_90.hex_c9.Thm_RHX1000000_Run_C02_blk6
import Theorems.hex_3a.hex_cc.Thm_RHX1000000_Run_C02_blk7
import Theorems.hex_0f.hex_19.Thm_RHX1000000_Run_C02_blk8
import Theorems.hex_dd.hex_8a.Thm_RHX1000000_Run_C02_blk9
import Theorems.hex_3d.hex_13.Thm_RHX1000000_Run_C02_run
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

namespace RHX1000000.Slab.C02
end RHX1000000.Slab.C02

theorem RHX1000000.Slab.cell_02 : Arb4.cellOK RHX1000000.Slab.S 2 = true :=
  RHX.cellOK_of_run _ _ _ RHX1000000.Run.C02.run (by decide +kernel)
open ArbEcon.Off in
theorem solution : Arb4.cellOK RHX1000000.Slab.S 2 = true := by
  apply RHX1000000.Slab.cell_02 <;> assumption
