-- Prove2me | solution 1 for RHX1000000.Run.C06.run
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T09:18:14.958419+00:00
-- url     : https://prove2.me/submissions/4d2f3407-61d8-4f65-a8bc-2d5b5acebd45

import Theorems.hex_aa.hex_bb.Thm_RHX1000000_Run_C06_blk0
import Theorems.hex_0b.hex_3a.Thm_RHX1000000_Run_C06_blk1
import Theorems.hex_78.hex_b7.Thm_RHX1000000_Run_C06_blk2
import Theorems.hex_91.hex_97.Thm_RHX1000000_Run_C06_blk3
import Theorems.hex_74.hex_b4.Thm_RHX1000000_Run_C06_blk4
import Theorems.hex_49.hex_96.Thm_RHX1000000_Run_C06_blk5
import Theorems.hex_c0.hex_dc.Thm_RHX1000000_Run_C06_blk6
import Theorems.hex_04.hex_af.Thm_RHX1000000_Run_C06_blk7
import Theorems.hex_c5.hex_5a.Thm_RHX1000000_Run_C06_blk8
import Theorems.hex_9e.hex_85.Thm_RHX1000000_Run_C06_blk9
import Theorems.hex_93.hex_54.Thm_RHX_accBeq_eq
import Theorems.hex_05.hex_a8.Thm_RHX_accsBeq_eq
import Theorems.hex_22.hex_be.Thm_RHX_boxOK_of_run
import Theorems.hex_fd.hex_63.Thm_RHX_cellOK_of_run
import Theorems.hex_14.hex_7a.Thm_RHX_pieceOK_of_run
import Theorems.hex_71.hex_2a.Thm_RHX_runO_add
import Theorems.hex_4a.hex_49.Thm_RHX_runO_chain
import Theorems.hex_ae.hex_a7.Thm_RHX_runO_succ
import Theorems.hex_4e.hex_19.Thm_RHX_stoBeq_eq
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Run.C06

theorem run : runO (ArbEcon.OrderK.cfg64 16384000025 14) (⟨33, 0, 40, 2 ^ 2560, 256⟩ : ArbEcon.Off.OCfg) 299999 (StO.init (ArbEcon.OrderK.cfg64 16384000025 14) 5) = S60 := by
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

end RHX1000000.Run.C06
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.C06 in
theorem solution : runO (ArbEcon.OrderK.cfg64 16384000025 14) (⟨33, 0, 40, 2 ^ 2560, 256⟩ : ArbEcon.Off.OCfg) 299999 (StO.init (ArbEcon.OrderK.cfg64 16384000025 14) 5) = S60 := by
  apply RHX1000000.Run.C06.run <;> assumption
