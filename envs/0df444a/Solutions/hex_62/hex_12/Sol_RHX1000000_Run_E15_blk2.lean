-- Prove2me | solution 1 for RHX1000000.Run.E15.blk2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:11:48.868017+00:00
-- url     : https://prove2.me/submissions/18e975c3-6853-4fcf-91f0-7c76955fb8d0

import Definitions.hex_b9.hex_4f.Def_RHX1E6_RunE15
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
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

namespace RHX1000000.Run.E15
theorem c13 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨49, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S12) S13 = true := by decide +kernel
theorem c14 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨49, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S13) S14 = true := by decide +kernel
theorem c15 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨49, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S14) S15 = true := by decide +kernel
theorem c16 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨49, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S15) S16 = true := by decide +kernel
theorem c17 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨49, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S16) S17 = true := by decide +kernel
theorem c18 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨49, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S17) S18 = true := by decide +kernel

theorem blk2 : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨49, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 30000 S12 = S18 := by
  have h13 := RHX.stoBeq_eq c13
  have h14 := RHX.runO_chain _ _ (a := 5000) (b := 5000) h13 (RHX.stoBeq_eq c14)
  have h15 := RHX.runO_chain _ _ (a := 10000) (b := 5000) h14 (RHX.stoBeq_eq c15)
  have h16 := RHX.runO_chain _ _ (a := 15000) (b := 5000) h15 (RHX.stoBeq_eq c16)
  have h17 := RHX.runO_chain _ _ (a := 20000) (b := 5000) h16 (RHX.stoBeq_eq c17)
  have h18 := RHX.runO_chain _ _ (a := 25000) (b := 5000) h17 (RHX.stoBeq_eq c18)
  exact h18

end RHX1000000.Run.E15
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.E15 in
theorem solution : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨49, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 30000 S12 = S18 := by
  apply RHX1000000.Run.E15.blk2 <;> assumption
