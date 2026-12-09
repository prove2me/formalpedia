-- Prove2me | solution 1 for RHX1000000.Edge.piece_02
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T01:16:04.394008+00:00
-- url     : https://prove2.me/submissions/6c81278c-4fca-439c-9fc4-b088e0e1eeee

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_39.hex_70.Thm_RHX1000000_Run_E02_blk0
import Theorems.hex_fc.hex_0b.Thm_RHX1000000_Run_E02_blk1
import Theorems.hex_63.hex_3c.Thm_RHX1000000_Run_E02_blk2
import Theorems.hex_fd.hex_89.Thm_RHX1000000_Run_E02_blk3
import Theorems.hex_47.hex_94.Thm_RHX1000000_Run_E02_blk4
import Theorems.hex_c3.hex_67.Thm_RHX1000000_Run_E02_blk5
import Theorems.hex_de.hex_9c.Thm_RHX1000000_Run_E02_blk6
import Theorems.hex_7c.hex_cf.Thm_RHX1000000_Run_E02_blk7
import Theorems.hex_35.hex_45.Thm_RHX1000000_Run_E02_blk8
import Theorems.hex_3b.hex_47.Thm_RHX1000000_Run_E02_blk9
import Theorems.hex_5b.hex_a0.Thm_RHX1000000_Run_E02_run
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

namespace RHX1000000.Edge.P02
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 2) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E02.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 2) (RHX1000000.Edge.E.pc 2) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (2 + 1)) (RHX1000000.Edge.E.pc 2) = true := by decide +kernel
end RHX1000000.Edge.P02

theorem RHX1000000.Edge.piece_02 : H11K.pieceJ RHX1000000.Edge.E 2 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P02.ok RHX1000000.Edge.P02.i1 RHX1000000.Edge.P02.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 2 = true := by
  apply RHX1000000.Edge.piece_02 <;> assumption
