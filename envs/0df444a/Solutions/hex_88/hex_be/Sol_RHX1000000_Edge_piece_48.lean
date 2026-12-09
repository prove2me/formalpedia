-- Prove2me | solution 1 for RHX1000000.Edge.piece_48
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T05:49:36.208792+00:00
-- url     : https://prove2.me/submissions/f88a6ef3-5022-42e1-a0f3-f108979b78ba

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_9e.hex_fb.Thm_RHX1000000_Run_E48_blk0
import Theorems.hex_5f.hex_77.Thm_RHX1000000_Run_E48_blk1
import Theorems.hex_d1.hex_55.Thm_RHX1000000_Run_E48_blk2
import Theorems.hex_10.hex_ce.Thm_RHX1000000_Run_E48_blk3
import Theorems.hex_2c.hex_a7.Thm_RHX1000000_Run_E48_blk4
import Theorems.hex_09.hex_a3.Thm_RHX1000000_Run_E48_blk5
import Theorems.hex_3d.hex_57.Thm_RHX1000000_Run_E48_blk6
import Theorems.hex_e9.hex_e9.Thm_RHX1000000_Run_E48_blk7
import Theorems.hex_ce.hex_0b.Thm_RHX1000000_Run_E48_blk8
import Theorems.hex_ee.hex_c1.Thm_RHX1000000_Run_E48_blk9
import Theorems.hex_e3.hex_4c.Thm_RHX1000000_Run_E48_run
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

namespace RHX1000000.Edge.P48
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 48) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E48.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 48) (RHX1000000.Edge.E.pc 48) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (48 + 1)) (RHX1000000.Edge.E.pc 48) = true := by decide +kernel
end RHX1000000.Edge.P48

theorem RHX1000000.Edge.piece_48 : H11K.pieceJ RHX1000000.Edge.E 48 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P48.ok RHX1000000.Edge.P48.i1 RHX1000000.Edge.P48.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 48 = true := by
  apply RHX1000000.Edge.piece_48 <;> assumption
