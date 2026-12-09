-- Prove2me | solution 1 for RHX1000000.Edge.piece_31
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T04:02:04.210307+00:00
-- url     : https://prove2.me/submissions/e49c068d-51e4-4b63-9624-623bb7516594

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_70.hex_05.Thm_RHX1000000_Run_E31_blk0
import Theorems.hex_4b.hex_30.Thm_RHX1000000_Run_E31_blk1
import Theorems.hex_3b.hex_5e.Thm_RHX1000000_Run_E31_blk2
import Theorems.hex_4d.hex_47.Thm_RHX1000000_Run_E31_blk3
import Theorems.hex_8f.hex_af.Thm_RHX1000000_Run_E31_blk4
import Theorems.hex_09.hex_1b.Thm_RHX1000000_Run_E31_blk5
import Theorems.hex_0f.hex_db.Thm_RHX1000000_Run_E31_blk6
import Theorems.hex_10.hex_d7.Thm_RHX1000000_Run_E31_blk7
import Theorems.hex_fd.hex_04.Thm_RHX1000000_Run_E31_blk8
import Theorems.hex_86.hex_75.Thm_RHX1000000_Run_E31_blk9
import Theorems.hex_a0.hex_39.Thm_RHX1000000_Run_E31_run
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

namespace RHX1000000.Edge.P31
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 31) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E31.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 31) (RHX1000000.Edge.E.pc 31) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (31 + 1)) (RHX1000000.Edge.E.pc 31) = true := by decide +kernel
end RHX1000000.Edge.P31

theorem RHX1000000.Edge.piece_31 : H11K.pieceJ RHX1000000.Edge.E 31 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P31.ok RHX1000000.Edge.P31.i1 RHX1000000.Edge.P31.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 31 = true := by
  apply RHX1000000.Edge.piece_31 <;> assumption
