-- Prove2me | solution 1 for RHX1000000.Run.E22.blk5
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:53:55.310194+00:00
-- url     : https://prove2.me/submissions/4588b4f1-69e7-459b-88ef-71f1b311de38

import Definitions.hex_46.hex_40.Def_RHX1E6_RunE22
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

namespace RHX1000000.Run.E22
theorem c31 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨21, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S30) S31 = true := by decide +kernel
theorem c32 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨21, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S31) S32 = true := by decide +kernel
theorem c33 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨21, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S32) S33 = true := by decide +kernel
theorem c34 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨21, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S33) S34 = true := by decide +kernel
theorem c35 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨21, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S34) S35 = true := by decide +kernel
theorem c36 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨21, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S35) S36 = true := by decide +kernel

theorem blk5 : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨21, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 30000 S30 = S36 := by
  have h31 := RHX.stoBeq_eq c31
  have h32 := RHX.runO_chain _ _ (a := 5000) (b := 5000) h31 (RHX.stoBeq_eq c32)
  have h33 := RHX.runO_chain _ _ (a := 10000) (b := 5000) h32 (RHX.stoBeq_eq c33)
  have h34 := RHX.runO_chain _ _ (a := 15000) (b := 5000) h33 (RHX.stoBeq_eq c34)
  have h35 := RHX.runO_chain _ _ (a := 20000) (b := 5000) h34 (RHX.stoBeq_eq c35)
  have h36 := RHX.runO_chain _ _ (a := 25000) (b := 5000) h35 (RHX.stoBeq_eq c36)
  exact h36

end RHX1000000.Run.E22
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.E22 in
theorem solution : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨21, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 30000 S30 = S36 := by
  apply RHX1000000.Run.E22.blk5 <;> assumption
