-- Prove2me | solution 1 for RHX1000000.Edge.piece_16
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:31:06.351695+00:00
-- url     : https://prove2.me/submissions/6078b9cc-c601-44ff-9eba-04118f030e9f

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_6e.hex_8c.Thm_RHX1000000_Run_E16_blk0
import Theorems.hex_a0.hex_f3.Thm_RHX1000000_Run_E16_blk1
import Theorems.hex_00.hex_b0.Thm_RHX1000000_Run_E16_blk2
import Theorems.hex_02.hex_83.Thm_RHX1000000_Run_E16_blk3
import Theorems.hex_95.hex_8b.Thm_RHX1000000_Run_E16_blk4
import Theorems.hex_16.hex_20.Thm_RHX1000000_Run_E16_blk5
import Theorems.hex_ad.hex_5e.Thm_RHX1000000_Run_E16_blk6
import Theorems.hex_f1.hex_1c.Thm_RHX1000000_Run_E16_blk7
import Theorems.hex_f1.hex_e1.Thm_RHX1000000_Run_E16_blk8
import Theorems.hex_64.hex_21.Thm_RHX1000000_Run_E16_blk9
import Theorems.hex_0b.hex_9c.Thm_RHX1000000_Run_E16_run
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

namespace RHX1000000.Edge.P16
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 16) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E16.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 16) (RHX1000000.Edge.E.pc 16) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (16 + 1)) (RHX1000000.Edge.E.pc 16) = true := by decide +kernel
end RHX1000000.Edge.P16

theorem RHX1000000.Edge.piece_16 : H11K.pieceJ RHX1000000.Edge.E 16 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P16.ok RHX1000000.Edge.P16.i1 RHX1000000.Edge.P16.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 16 = true := by
  apply RHX1000000.Edge.piece_16 <;> assumption
