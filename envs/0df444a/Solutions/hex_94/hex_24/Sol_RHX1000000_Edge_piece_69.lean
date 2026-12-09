-- Prove2me | solution 1 for RHX1000000.Edge.piece_69
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:11:03.503612+00:00
-- url     : https://prove2.me/submissions/dd53742d-6b2b-4feb-a1a7-76d51e40277e

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_a4.hex_d3.Thm_RHX1000000_Run_E69_blk0
import Theorems.hex_00.hex_de.Thm_RHX1000000_Run_E69_blk1
import Theorems.hex_70.hex_2d.Thm_RHX1000000_Run_E69_blk2
import Theorems.hex_4f.hex_4c.Thm_RHX1000000_Run_E69_blk3
import Theorems.hex_73.hex_a2.Thm_RHX1000000_Run_E69_blk4
import Theorems.hex_53.hex_4e.Thm_RHX1000000_Run_E69_blk5
import Theorems.hex_bc.hex_0f.Thm_RHX1000000_Run_E69_blk6
import Theorems.hex_8d.hex_73.Thm_RHX1000000_Run_E69_blk7
import Theorems.hex_72.hex_78.Thm_RHX1000000_Run_E69_blk8
import Theorems.hex_6c.hex_2e.Thm_RHX1000000_Run_E69_blk9
import Theorems.hex_6f.hex_5f.Thm_RHX1000000_Run_E69_run
import Theorems.hex_93.hex_54.Thm_RHX_accBeq_eq
import Theorems.hex_05.hex_a8.Thm_RHX_accsBeq_eq
import Theorems.hex_22.hex_be.Thm_RHX_boxOK_of_run
import Theorems.hex_fd.hex_63.Thm_RHX_cellOK_of_run
import Theorems.hex_89.hex_99.Thm_RHX_pieceJ_of
import Theorems.hex_dd.hex_3a.Thm_RHX_pieceOK_of
import Theorems.hex_14.hex_7a.Thm_RHX_pieceOK_of_run
import Theorems.hex_71.hex_2a.Thm_RHX_runO_add
import Theorems.hex_4a.hex_49.Thm_RHX_runO_chain
import Theorems.hex_ae.hex_a7.Thm_RHX_runO_succ
import Theorems.hex_4e.hex_19.Thm_RHX_stoBeq_eq
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Edge.P69
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 69) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E69.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 69) (RHX1000000.Edge.E.pc 69) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (69 + 1)) (RHX1000000.Edge.E.pc 69) = true := by decide +kernel
end RHX1000000.Edge.P69

theorem RHX1000000.Edge.piece_69 : H11K.pieceJ RHX1000000.Edge.E 69 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P69.ok RHX1000000.Edge.P69.i1 RHX1000000.Edge.P69.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 69 = true := by
  apply RHX1000000.Edge.piece_69 <;> assumption
