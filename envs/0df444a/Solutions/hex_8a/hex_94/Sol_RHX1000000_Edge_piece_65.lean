-- Prove2me | solution 1 for RHX1000000.Edge.piece_65
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T07:41:59.521108+00:00
-- url     : https://prove2.me/submissions/cd56a50e-4c65-4c2e-ad19-f9629cb6f16a

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_8c.hex_88.Thm_RHX1000000_Run_E65_blk0
import Theorems.hex_ca.hex_48.Thm_RHX1000000_Run_E65_blk1
import Theorems.hex_b0.hex_fa.Thm_RHX1000000_Run_E65_blk2
import Theorems.hex_1f.hex_df.Thm_RHX1000000_Run_E65_blk3
import Theorems.hex_31.hex_24.Thm_RHX1000000_Run_E65_blk4
import Theorems.hex_78.hex_45.Thm_RHX1000000_Run_E65_blk5
import Theorems.hex_fa.hex_e2.Thm_RHX1000000_Run_E65_blk6
import Theorems.hex_b5.hex_b2.Thm_RHX1000000_Run_E65_blk7
import Theorems.hex_dc.hex_a5.Thm_RHX1000000_Run_E65_blk8
import Theorems.hex_c5.hex_6a.Thm_RHX1000000_Run_E65_blk9
import Theorems.hex_5d.hex_5a.Thm_RHX1000000_Run_E65_run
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

namespace RHX1000000.Edge.P65
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 65) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E65.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 65) (RHX1000000.Edge.E.pc 65) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (65 + 1)) (RHX1000000.Edge.E.pc 65) = true := by decide +kernel
end RHX1000000.Edge.P65

theorem RHX1000000.Edge.piece_65 : H11K.pieceJ RHX1000000.Edge.E 65 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P65.ok RHX1000000.Edge.P65.i1 RHX1000000.Edge.P65.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 65 = true := by
  apply RHX1000000.Edge.piece_65 <;> assumption
