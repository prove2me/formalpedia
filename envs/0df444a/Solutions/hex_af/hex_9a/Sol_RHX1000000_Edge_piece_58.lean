-- Prove2me | solution 1 for RHX1000000.Edge.piece_58
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T06:53:59.06669+00:00
-- url     : https://prove2.me/submissions/a11f6ac6-ad15-499e-9d7a-dfa540ec8efa

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_c6.hex_e5.Thm_RHX1000000_Run_E58_blk0
import Theorems.hex_38.hex_66.Thm_RHX1000000_Run_E58_blk1
import Theorems.hex_51.hex_24.Thm_RHX1000000_Run_E58_blk2
import Theorems.hex_ae.hex_6d.Thm_RHX1000000_Run_E58_blk3
import Theorems.hex_b4.hex_e6.Thm_RHX1000000_Run_E58_blk4
import Theorems.hex_f2.hex_89.Thm_RHX1000000_Run_E58_blk5
import Theorems.hex_5c.hex_9d.Thm_RHX1000000_Run_E58_blk6
import Theorems.hex_ef.hex_0e.Thm_RHX1000000_Run_E58_blk7
import Theorems.hex_d3.hex_29.Thm_RHX1000000_Run_E58_blk8
import Theorems.hex_aa.hex_db.Thm_RHX1000000_Run_E58_blk9
import Theorems.hex_76.hex_3c.Thm_RHX1000000_Run_E58_run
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

namespace RHX1000000.Edge.P58
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 58) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E58.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 58) (RHX1000000.Edge.E.pc 58) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (58 + 1)) (RHX1000000.Edge.E.pc 58) = true := by decide +kernel
end RHX1000000.Edge.P58

theorem RHX1000000.Edge.piece_58 : H11K.pieceJ RHX1000000.Edge.E 58 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P58.ok RHX1000000.Edge.P58.i1 RHX1000000.Edge.P58.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 58 = true := by
  apply RHX1000000.Edge.piece_58 <;> assumption
