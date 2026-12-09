-- Prove2me | solution 1 for RHX1000000.Edge.piece_55
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T06:41:00.606798+00:00
-- url     : https://prove2.me/submissions/6d007aed-e536-4fa5-838c-29eb0df16b4d

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_e8.hex_a3.Thm_RHX1000000_Run_E55_blk0
import Theorems.hex_01.hex_47.Thm_RHX1000000_Run_E55_blk1
import Theorems.hex_5b.hex_58.Thm_RHX1000000_Run_E55_blk2
import Theorems.hex_12.hex_d5.Thm_RHX1000000_Run_E55_blk3
import Theorems.hex_bd.hex_b7.Thm_RHX1000000_Run_E55_blk4
import Theorems.hex_ef.hex_b3.Thm_RHX1000000_Run_E55_blk5
import Theorems.hex_a0.hex_24.Thm_RHX1000000_Run_E55_blk6
import Theorems.hex_34.hex_13.Thm_RHX1000000_Run_E55_blk7
import Theorems.hex_9c.hex_51.Thm_RHX1000000_Run_E55_blk8
import Theorems.hex_00.hex_ea.Thm_RHX1000000_Run_E55_blk9
import Theorems.hex_2f.hex_c3.Thm_RHX1000000_Run_E55_run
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

namespace RHX1000000.Edge.P55
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 55) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E55.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 55) (RHX1000000.Edge.E.pc 55) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (55 + 1)) (RHX1000000.Edge.E.pc 55) = true := by decide +kernel
end RHX1000000.Edge.P55

theorem RHX1000000.Edge.piece_55 : H11K.pieceJ RHX1000000.Edge.E 55 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P55.ok RHX1000000.Edge.P55.i1 RHX1000000.Edge.P55.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 55 = true := by
  apply RHX1000000.Edge.piece_55 <;> assumption
