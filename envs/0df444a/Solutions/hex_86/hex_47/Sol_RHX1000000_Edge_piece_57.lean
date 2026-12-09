-- Prove2me | solution 1 for RHX1000000.Edge.piece_57
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T06:50:46.024162+00:00
-- url     : https://prove2.me/submissions/8f7cf084-5f29-4ba0-9159-1366c39c4ead

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_79.hex_8b.Thm_RHX1000000_Run_E57_blk0
import Theorems.hex_1b.hex_90.Thm_RHX1000000_Run_E57_blk1
import Theorems.hex_82.hex_a3.Thm_RHX1000000_Run_E57_blk2
import Theorems.hex_45.hex_ec.Thm_RHX1000000_Run_E57_blk3
import Theorems.hex_50.hex_ef.Thm_RHX1000000_Run_E57_blk4
import Theorems.hex_96.hex_d5.Thm_RHX1000000_Run_E57_blk5
import Theorems.hex_51.hex_a1.Thm_RHX1000000_Run_E57_blk6
import Theorems.hex_16.hex_97.Thm_RHX1000000_Run_E57_blk7
import Theorems.hex_f3.hex_d4.Thm_RHX1000000_Run_E57_blk8
import Theorems.hex_33.hex_8c.Thm_RHX1000000_Run_E57_blk9
import Theorems.hex_c7.hex_4c.Thm_RHX1000000_Run_E57_run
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

namespace RHX1000000.Edge.P57
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 57) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E57.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 57) (RHX1000000.Edge.E.pc 57) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (57 + 1)) (RHX1000000.Edge.E.pc 57) = true := by decide +kernel
end RHX1000000.Edge.P57

theorem RHX1000000.Edge.piece_57 : H11K.pieceJ RHX1000000.Edge.E 57 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P57.ok RHX1000000.Edge.P57.i1 RHX1000000.Edge.P57.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 57 = true := by
  apply RHX1000000.Edge.piece_57 <;> assumption
