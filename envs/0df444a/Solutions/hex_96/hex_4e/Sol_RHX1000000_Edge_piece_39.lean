-- Prove2me | solution 1 for RHX1000000.Edge.piece_39
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T04:49:59.828689+00:00
-- url     : https://prove2.me/submissions/eec7d14f-f158-48ca-b6e0-c85700a74a86

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_94.hex_ab.Thm_RHX1000000_Run_E39_blk0
import Theorems.hex_3c.hex_4d.Thm_RHX1000000_Run_E39_blk1
import Theorems.hex_ba.hex_82.Thm_RHX1000000_Run_E39_blk2
import Theorems.hex_ba.hex_ff.Thm_RHX1000000_Run_E39_blk3
import Theorems.hex_ed.hex_d1.Thm_RHX1000000_Run_E39_blk4
import Theorems.hex_97.hex_70.Thm_RHX1000000_Run_E39_blk5
import Theorems.hex_cf.hex_0b.Thm_RHX1000000_Run_E39_blk6
import Theorems.hex_b6.hex_0e.Thm_RHX1000000_Run_E39_blk7
import Theorems.hex_03.hex_fd.Thm_RHX1000000_Run_E39_blk8
import Theorems.hex_6b.hex_7d.Thm_RHX1000000_Run_E39_blk9
import Theorems.hex_b4.hex_45.Thm_RHX1000000_Run_E39_run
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

namespace RHX1000000.Edge.P39
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 39) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E39.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 39) (RHX1000000.Edge.E.pc 39) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (39 + 1)) (RHX1000000.Edge.E.pc 39) = true := by decide +kernel
end RHX1000000.Edge.P39

theorem RHX1000000.Edge.piece_39 : H11K.pieceJ RHX1000000.Edge.E 39 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P39.ok RHX1000000.Edge.P39.i1 RHX1000000.Edge.P39.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 39 = true := by
  apply RHX1000000.Edge.piece_39 <;> assumption
