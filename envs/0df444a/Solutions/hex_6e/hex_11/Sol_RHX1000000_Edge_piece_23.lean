-- Prove2me | solution 1 for RHX1000000.Edge.piece_23
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T03:16:43.479153+00:00
-- url     : https://prove2.me/submissions/b5b70d82-9988-44a1-af23-e7ef6866e41b

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_87.hex_b9.Thm_RHX1000000_Run_E23_blk0
import Theorems.hex_94.hex_9c.Thm_RHX1000000_Run_E23_blk1
import Theorems.hex_57.hex_02.Thm_RHX1000000_Run_E23_blk2
import Theorems.hex_47.hex_2b.Thm_RHX1000000_Run_E23_blk3
import Theorems.hex_d6.hex_b9.Thm_RHX1000000_Run_E23_blk4
import Theorems.hex_7d.hex_e7.Thm_RHX1000000_Run_E23_blk5
import Theorems.hex_6f.hex_1b.Thm_RHX1000000_Run_E23_blk6
import Theorems.hex_bd.hex_47.Thm_RHX1000000_Run_E23_blk7
import Theorems.hex_1b.hex_35.Thm_RHX1000000_Run_E23_blk8
import Theorems.hex_3d.hex_ac.Thm_RHX1000000_Run_E23_blk9
import Theorems.hex_39.hex_8c.Thm_RHX1000000_Run_E23_run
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

namespace RHX1000000.Edge.P23
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 23) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E23.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 23) (RHX1000000.Edge.E.pc 23) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (23 + 1)) (RHX1000000.Edge.E.pc 23) = true := by decide +kernel
end RHX1000000.Edge.P23

theorem RHX1000000.Edge.piece_23 : H11K.pieceJ RHX1000000.Edge.E 23 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P23.ok RHX1000000.Edge.P23.i1 RHX1000000.Edge.P23.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 23 = true := by
  apply RHX1000000.Edge.piece_23 <;> assumption
