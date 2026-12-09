-- Prove2me | solution 1 for RHX1000000.Edge.piece_30
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T03:55:32.136511+00:00
-- url     : https://prove2.me/submissions/6e94b7f8-9395-47ad-a409-d3ddf56d082f

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_8c.hex_9f.Thm_RHX1000000_Run_E30_blk0
import Theorems.hex_89.hex_f4.Thm_RHX1000000_Run_E30_blk1
import Theorems.hex_7f.hex_70.Thm_RHX1000000_Run_E30_blk2
import Theorems.hex_3a.hex_73.Thm_RHX1000000_Run_E30_blk3
import Theorems.hex_4b.hex_f3.Thm_RHX1000000_Run_E30_blk4
import Theorems.hex_eb.hex_5b.Thm_RHX1000000_Run_E30_blk5
import Theorems.hex_ab.hex_00.Thm_RHX1000000_Run_E30_blk6
import Theorems.hex_bc.hex_dd.Thm_RHX1000000_Run_E30_blk7
import Theorems.hex_f1.hex_9f.Thm_RHX1000000_Run_E30_blk8
import Theorems.hex_8c.hex_14.Thm_RHX1000000_Run_E30_blk9
import Theorems.hex_25.hex_54.Thm_RHX1000000_Run_E30_run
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

namespace RHX1000000.Edge.P30
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 30) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E30.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 30) (RHX1000000.Edge.E.pc 30) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (30 + 1)) (RHX1000000.Edge.E.pc 30) = true := by decide +kernel
end RHX1000000.Edge.P30

theorem RHX1000000.Edge.piece_30 : H11K.pieceJ RHX1000000.Edge.E 30 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P30.ok RHX1000000.Edge.P30.i1 RHX1000000.Edge.P30.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 30 = true := by
  apply RHX1000000.Edge.piece_30 <;> assumption
