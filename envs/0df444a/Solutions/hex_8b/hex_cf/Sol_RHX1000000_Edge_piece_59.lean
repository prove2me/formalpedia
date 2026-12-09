-- Prove2me | solution 1 for RHX1000000.Edge.piece_59
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T07:03:45.959284+00:00
-- url     : https://prove2.me/submissions/67a319e0-6b02-4c4a-821d-210cd3409961

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_27.hex_22.Thm_RHX1000000_Run_E59_blk0
import Theorems.hex_26.hex_45.Thm_RHX1000000_Run_E59_blk1
import Theorems.hex_a6.hex_65.Thm_RHX1000000_Run_E59_blk2
import Theorems.hex_83.hex_a0.Thm_RHX1000000_Run_E59_blk3
import Theorems.hex_81.hex_3e.Thm_RHX1000000_Run_E59_blk4
import Theorems.hex_7f.hex_d2.Thm_RHX1000000_Run_E59_blk5
import Theorems.hex_51.hex_e7.Thm_RHX1000000_Run_E59_blk6
import Theorems.hex_05.hex_2f.Thm_RHX1000000_Run_E59_blk7
import Theorems.hex_76.hex_bf.Thm_RHX1000000_Run_E59_blk8
import Theorems.hex_bb.hex_a1.Thm_RHX1000000_Run_E59_blk9
import Theorems.hex_ad.hex_b6.Thm_RHX1000000_Run_E59_run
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

namespace RHX1000000.Edge.P59
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 59) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E59.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 59) (RHX1000000.Edge.E.pc 59) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (59 + 1)) (RHX1000000.Edge.E.pc 59) = true := by decide +kernel
end RHX1000000.Edge.P59

theorem RHX1000000.Edge.piece_59 : H11K.pieceJ RHX1000000.Edge.E 59 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P59.ok RHX1000000.Edge.P59.i1 RHX1000000.Edge.P59.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 59 = true := by
  apply RHX1000000.Edge.piece_59 <;> assumption
