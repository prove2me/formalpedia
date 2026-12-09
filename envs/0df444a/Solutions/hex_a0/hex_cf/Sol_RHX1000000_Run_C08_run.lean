-- Prove2me | solution 1 for RHX1000000.Run.C08.run
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T09:29:40.250904+00:00
-- url     : https://prove2.me/submissions/145f2f28-6773-478e-8c5c-7f336d63a561

import Theorems.hex_84.hex_60.Thm_RHX1000000_Run_C08_blk0
import Theorems.hex_2e.hex_5e.Thm_RHX1000000_Run_C08_blk1
import Theorems.hex_20.hex_2b.Thm_RHX1000000_Run_C08_blk2
import Theorems.hex_4f.hex_11.Thm_RHX1000000_Run_C08_blk3
import Theorems.hex_9c.hex_7e.Thm_RHX1000000_Run_C08_blk4
import Theorems.hex_a6.hex_18.Thm_RHX1000000_Run_C08_blk5
import Theorems.hex_f6.hex_36.Thm_RHX1000000_Run_C08_blk6
import Theorems.hex_33.hex_fa.Thm_RHX1000000_Run_C08_blk7
import Theorems.hex_07.hex_d7.Thm_RHX1000000_Run_C08_blk8
import Theorems.hex_16.hex_bf.Thm_RHX1000000_Run_C08_blk9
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

namespace RHX1000000.Run.C08

theorem run : runO (ArbEcon.OrderK.cfg64 16384000025 14) (⟨37, 0, 40, 2 ^ 2560, 256⟩ : ArbEcon.Off.OCfg) 299999 (StO.init (ArbEcon.OrderK.cfg64 16384000025 14) 5) = S60 := by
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

end RHX1000000.Run.C08
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.C08 in
theorem solution : runO (ArbEcon.OrderK.cfg64 16384000025 14) (⟨37, 0, 40, 2 ^ 2560, 256⟩ : ArbEcon.Off.OCfg) 299999 (StO.init (ArbEcon.OrderK.cfg64 16384000025 14) 5) = S60 := by
  apply RHX1000000.Run.C08.run <;> assumption
