-- Prove2me | solution 1 for RHX1000000.Run.E01.run
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T01:06:19.820184+00:00
-- url     : https://prove2.me/submissions/a82be367-77aa-4205-9a15-b114df8cecca

import Theorems.hex_8e.hex_05.Thm_RHX1000000_Run_E01_blk0
import Theorems.hex_89.hex_ed.Thm_RHX1000000_Run_E01_blk1
import Theorems.hex_d7.hex_a1.Thm_RHX1000000_Run_E01_blk2
import Theorems.hex_51.hex_68.Thm_RHX1000000_Run_E01_blk3
import Theorems.hex_08.hex_16.Thm_RHX1000000_Run_E01_blk4
import Theorems.hex_79.hex_b0.Thm_RHX1000000_Run_E01_blk5
import Theorems.hex_ba.hex_e2.Thm_RHX1000000_Run_E01_blk6
import Theorems.hex_04.hex_65.Thm_RHX1000000_Run_E01_blk7
import Theorems.hex_59.hex_fe.Thm_RHX1000000_Run_E01_blk8
import Theorems.hex_13.hex_07.Thm_RHX1000000_Run_E01_blk9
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

namespace RHX1000000.Run.E01

theorem run : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨63, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 299998 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S60 := by
  have g0 := blk0
  have g1 := RHX.runO_chain _ _ g0 blk1
  have g2 := RHX.runO_chain _ _ g1 blk2
  have g3 := RHX.runO_chain _ _ g2 blk3
  have g4 := RHX.runO_chain _ _ g3 blk4
  have g5 := RHX.runO_chain _ _ g4 blk5
  have g6 := RHX.runO_chain _ _ g5 blk6
  have g7 := RHX.runO_chain _ _ g6 blk7
  have g8 := RHX.runO_chain _ _ g7 blk8
  have g9 := RHX.runO_chain _ _ g8 blk9
  exact g9

end RHX1000000.Run.E01
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.E01 in
theorem solution : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨63, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 299998 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S60 := by
  apply RHX1000000.Run.E01.run <;> assumption
