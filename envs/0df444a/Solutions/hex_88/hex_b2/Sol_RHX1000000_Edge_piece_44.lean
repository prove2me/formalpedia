-- Prove2me | solution 1 for RHX1000000.Edge.piece_44
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T05:19:08.862737+00:00
-- url     : https://prove2.me/submissions/215096f9-97bf-4110-8174-3276fe6d6746

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_23.hex_b0.Thm_RHX1000000_Run_E44_blk0
import Theorems.hex_12.hex_6b.Thm_RHX1000000_Run_E44_blk1
import Theorems.hex_40.hex_02.Thm_RHX1000000_Run_E44_blk2
import Theorems.hex_a8.hex_9a.Thm_RHX1000000_Run_E44_blk3
import Theorems.hex_d6.hex_e5.Thm_RHX1000000_Run_E44_blk4
import Theorems.hex_22.hex_cd.Thm_RHX1000000_Run_E44_blk5
import Theorems.hex_b8.hex_9d.Thm_RHX1000000_Run_E44_blk6
import Theorems.hex_c5.hex_e1.Thm_RHX1000000_Run_E44_blk7
import Theorems.hex_af.hex_1e.Thm_RHX1000000_Run_E44_blk8
import Theorems.hex_ca.hex_d3.Thm_RHX1000000_Run_E44_blk9
import Theorems.hex_d8.hex_ad.Thm_RHX1000000_Run_E44_run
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

namespace RHX1000000.Edge.P44
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 44) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E44.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 44) (RHX1000000.Edge.E.pc 44) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (44 + 1)) (RHX1000000.Edge.E.pc 44) = true := by decide +kernel
end RHX1000000.Edge.P44

theorem RHX1000000.Edge.piece_44 : H11K.pieceJ RHX1000000.Edge.E 44 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P44.ok RHX1000000.Edge.P44.i1 RHX1000000.Edge.P44.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 44 = true := by
  apply RHX1000000.Edge.piece_44 <;> assumption
