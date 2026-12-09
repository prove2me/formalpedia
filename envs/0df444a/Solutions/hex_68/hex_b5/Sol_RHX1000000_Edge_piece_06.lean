-- Prove2me | solution 1 for RHX1000000.Edge.piece_06
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T01:39:11.348968+00:00
-- url     : https://prove2.me/submissions/f8b8e440-15fe-486d-a735-70c99628c78c

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_bd.hex_65.Thm_RHX1000000_Run_E06_blk0
import Theorems.hex_e3.hex_3d.Thm_RHX1000000_Run_E06_blk1
import Theorems.hex_c2.hex_dd.Thm_RHX1000000_Run_E06_blk2
import Theorems.hex_57.hex_f2.Thm_RHX1000000_Run_E06_blk3
import Theorems.hex_ab.hex_8b.Thm_RHX1000000_Run_E06_blk4
import Theorems.hex_4a.hex_05.Thm_RHX1000000_Run_E06_blk5
import Theorems.hex_dd.hex_23.Thm_RHX1000000_Run_E06_blk6
import Theorems.hex_dd.hex_dc.Thm_RHX1000000_Run_E06_blk7
import Theorems.hex_92.hex_98.Thm_RHX1000000_Run_E06_blk8
import Theorems.hex_2b.hex_cc.Thm_RHX1000000_Run_E06_blk9
import Theorems.hex_aa.hex_4e.Thm_RHX1000000_Run_E06_run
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

namespace RHX1000000.Edge.P06
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 6) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E06.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 6) (RHX1000000.Edge.E.pc 6) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (6 + 1)) (RHX1000000.Edge.E.pc 6) = true := by decide +kernel
end RHX1000000.Edge.P06

theorem RHX1000000.Edge.piece_06 : H11K.pieceJ RHX1000000.Edge.E 6 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P06.ok RHX1000000.Edge.P06.i1 RHX1000000.Edge.P06.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 6 = true := by
  apply RHX1000000.Edge.piece_06 <;> assumption
