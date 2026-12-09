-- Prove2me | solution 1 for RHX1000000.Edge.piece_60
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T07:10:02.048674+00:00
-- url     : https://prove2.me/submissions/1f404169-587c-4c35-9132-9edc526da3e6

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_01.hex_4e.Thm_RHX1000000_Run_E60_blk0
import Theorems.hex_5d.hex_6a.Thm_RHX1000000_Run_E60_blk1
import Theorems.hex_92.hex_3c.Thm_RHX1000000_Run_E60_blk2
import Theorems.hex_5c.hex_ed.Thm_RHX1000000_Run_E60_blk3
import Theorems.hex_62.hex_d4.Thm_RHX1000000_Run_E60_blk4
import Theorems.hex_b3.hex_7a.Thm_RHX1000000_Run_E60_blk5
import Theorems.hex_93.hex_1a.Thm_RHX1000000_Run_E60_blk6
import Theorems.hex_83.hex_89.Thm_RHX1000000_Run_E60_blk7
import Theorems.hex_32.hex_b1.Thm_RHX1000000_Run_E60_blk8
import Theorems.hex_d0.hex_8f.Thm_RHX1000000_Run_E60_blk9
import Theorems.hex_c6.hex_e3.Thm_RHX1000000_Run_E60_run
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

namespace RHX1000000.Edge.P60
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 60) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E60.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 60) (RHX1000000.Edge.E.pc 60) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (60 + 1)) (RHX1000000.Edge.E.pc 60) = true := by decide +kernel
end RHX1000000.Edge.P60

theorem RHX1000000.Edge.piece_60 : H11K.pieceJ RHX1000000.Edge.E 60 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P60.ok RHX1000000.Edge.P60.i1 RHX1000000.Edge.P60.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 60 = true := by
  apply RHX1000000.Edge.piece_60 <;> assumption
