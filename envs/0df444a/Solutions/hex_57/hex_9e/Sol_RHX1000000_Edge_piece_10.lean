-- Prove2me | solution 1 for RHX1000000.Edge.piece_10
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T01:58:44.926451+00:00
-- url     : https://prove2.me/submissions/cbf6f69b-f536-44bd-a107-bd1eac06caaf

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_6a.hex_41.Thm_RHX1000000_Run_E10_blk0
import Theorems.hex_a9.hex_14.Thm_RHX1000000_Run_E10_blk1
import Theorems.hex_8c.hex_ec.Thm_RHX1000000_Run_E10_blk2
import Theorems.hex_b0.hex_55.Thm_RHX1000000_Run_E10_blk3
import Theorems.hex_91.hex_01.Thm_RHX1000000_Run_E10_blk4
import Theorems.hex_92.hex_70.Thm_RHX1000000_Run_E10_blk5
import Theorems.hex_a8.hex_ce.Thm_RHX1000000_Run_E10_blk6
import Theorems.hex_cb.hex_59.Thm_RHX1000000_Run_E10_blk7
import Theorems.hex_96.hex_0b.Thm_RHX1000000_Run_E10_blk8
import Theorems.hex_02.hex_f1.Thm_RHX1000000_Run_E10_blk9
import Theorems.hex_cd.hex_82.Thm_RHX1000000_Run_E10_run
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

namespace RHX1000000.Edge.P10
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 10) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E10.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 10) (RHX1000000.Edge.E.pc 10) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (10 + 1)) (RHX1000000.Edge.E.pc 10) = true := by decide +kernel
end RHX1000000.Edge.P10

theorem RHX1000000.Edge.piece_10 : H11K.pieceJ RHX1000000.Edge.E 10 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P10.ok RHX1000000.Edge.P10.i1 RHX1000000.Edge.P10.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 10 = true := by
  apply RHX1000000.Edge.piece_10 <;> assumption
