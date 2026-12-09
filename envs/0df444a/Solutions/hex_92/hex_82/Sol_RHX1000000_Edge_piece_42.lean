-- Prove2me | solution 1 for RHX1000000.Edge.piece_42
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T05:06:05.871359+00:00
-- url     : https://prove2.me/submissions/521c349e-6889-4273-820a-31efb2b5e441

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_92.hex_c9.Thm_RHX1000000_Run_E42_blk0
import Theorems.hex_2f.hex_3f.Thm_RHX1000000_Run_E42_blk1
import Theorems.hex_49.hex_d9.Thm_RHX1000000_Run_E42_blk2
import Theorems.hex_3f.hex_7c.Thm_RHX1000000_Run_E42_blk3
import Theorems.hex_bf.hex_40.Thm_RHX1000000_Run_E42_blk4
import Theorems.hex_aa.hex_9b.Thm_RHX1000000_Run_E42_blk5
import Theorems.hex_f1.hex_cf.Thm_RHX1000000_Run_E42_blk6
import Theorems.hex_98.hex_51.Thm_RHX1000000_Run_E42_blk7
import Theorems.hex_4d.hex_cb.Thm_RHX1000000_Run_E42_blk8
import Theorems.hex_10.hex_10.Thm_RHX1000000_Run_E42_blk9
import Theorems.hex_2b.hex_8a.Thm_RHX1000000_Run_E42_run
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

namespace RHX1000000.Edge.P42
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 42) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E42.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 42) (RHX1000000.Edge.E.pc 42) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (42 + 1)) (RHX1000000.Edge.E.pc 42) = true := by decide +kernel
end RHX1000000.Edge.P42

theorem RHX1000000.Edge.piece_42 : H11K.pieceJ RHX1000000.Edge.E 42 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P42.ok RHX1000000.Edge.P42.i1 RHX1000000.Edge.P42.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 42 = true := by
  apply RHX1000000.Edge.piece_42 <;> assumption
