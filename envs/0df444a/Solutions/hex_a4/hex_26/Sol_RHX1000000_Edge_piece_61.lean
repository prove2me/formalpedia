-- Prove2me | solution 1 for RHX1000000.Edge.piece_61
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T07:13:24.59369+00:00
-- url     : https://prove2.me/submissions/8335be5e-40be-4c28-88a5-bd4bc3b17a1a

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_e9.hex_72.Thm_RHX1000000_Run_E61_blk0
import Theorems.hex_fe.hex_97.Thm_RHX1000000_Run_E61_blk1
import Theorems.hex_1c.hex_f9.Thm_RHX1000000_Run_E61_blk2
import Theorems.hex_c8.hex_f3.Thm_RHX1000000_Run_E61_blk3
import Theorems.hex_0c.hex_bc.Thm_RHX1000000_Run_E61_blk4
import Theorems.hex_b7.hex_43.Thm_RHX1000000_Run_E61_blk5
import Theorems.hex_83.hex_9d.Thm_RHX1000000_Run_E61_blk6
import Theorems.hex_f0.hex_0e.Thm_RHX1000000_Run_E61_blk7
import Theorems.hex_27.hex_30.Thm_RHX1000000_Run_E61_blk8
import Theorems.hex_88.hex_c5.Thm_RHX1000000_Run_E61_blk9
import Theorems.hex_85.hex_eb.Thm_RHX1000000_Run_E61_run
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

namespace RHX1000000.Edge.P61
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 61) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E61.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 61) (RHX1000000.Edge.E.pc 61) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (61 + 1)) (RHX1000000.Edge.E.pc 61) = true := by decide +kernel
end RHX1000000.Edge.P61

theorem RHX1000000.Edge.piece_61 : H11K.pieceJ RHX1000000.Edge.E 61 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P61.ok RHX1000000.Edge.P61.i1 RHX1000000.Edge.P61.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 61 = true := by
  apply RHX1000000.Edge.piece_61 <;> assumption
