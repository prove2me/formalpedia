-- Prove2me | solution 1 for RHX1000000.Edge.piece_72
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:21:01.911434+00:00
-- url     : https://prove2.me/submissions/6571afa4-9d07-49d6-952f-630d0751246b

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_03.hex_42.Thm_RHX1000000_Run_E72_blk0
import Theorems.hex_09.hex_82.Thm_RHX1000000_Run_E72_blk1
import Theorems.hex_be.hex_94.Thm_RHX1000000_Run_E72_blk2
import Theorems.hex_22.hex_c9.Thm_RHX1000000_Run_E72_blk3
import Theorems.hex_95.hex_22.Thm_RHX1000000_Run_E72_blk4
import Theorems.hex_d4.hex_25.Thm_RHX1000000_Run_E72_blk5
import Theorems.hex_16.hex_6e.Thm_RHX1000000_Run_E72_blk6
import Theorems.hex_41.hex_55.Thm_RHX1000000_Run_E72_blk7
import Theorems.hex_e6.hex_5d.Thm_RHX1000000_Run_E72_blk8
import Theorems.hex_14.hex_b6.Thm_RHX1000000_Run_E72_blk9
import Theorems.hex_dd.hex_8f.Thm_RHX1000000_Run_E72_run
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

namespace RHX1000000.Edge.P72
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 72) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E72.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 72) (RHX1000000.Edge.E.pc 72) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (72 + 1)) (RHX1000000.Edge.E.pc 72) = true := by decide +kernel
end RHX1000000.Edge.P72

theorem RHX1000000.Edge.piece_72 : H11K.pieceJ RHX1000000.Edge.E 72 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P72.ok RHX1000000.Edge.P72.i1 RHX1000000.Edge.P72.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 72 = true := by
  apply RHX1000000.Edge.piece_72 <;> assumption
