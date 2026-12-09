-- Prove2me | solution 1 for RHX1000000.Run.E02.blk7
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T01:06:31.877914+00:00
-- url     : https://prove2.me/submissions/493add82-6cdb-4280-b458-5b4dcfd4c9fa

import Definitions.hex_b3.hex_8e.Def_RHX1E6_RunE02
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

namespace RHX1000000.Run.E02
theorem c43 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨31, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S42) S43 = true := by decide +kernel
theorem c44 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨31, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S43) S44 = true := by decide +kernel
theorem c45 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨31, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S44) S45 = true := by decide +kernel
theorem c46 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨31, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S45) S46 = true := by decide +kernel
theorem c47 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨31, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S46) S47 = true := by decide +kernel
theorem c48 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨31, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S47) S48 = true := by decide +kernel

theorem blk7 : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨31, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 30000 S42 = S48 := by
  have h43 := RHX.stoBeq_eq c43
  have h44 := RHX.runO_chain _ _ (a := 5000) (b := 5000) h43 (RHX.stoBeq_eq c44)
  have h45 := RHX.runO_chain _ _ (a := 10000) (b := 5000) h44 (RHX.stoBeq_eq c45)
  have h46 := RHX.runO_chain _ _ (a := 15000) (b := 5000) h45 (RHX.stoBeq_eq c46)
  have h47 := RHX.runO_chain _ _ (a := 20000) (b := 5000) h46 (RHX.stoBeq_eq c47)
  have h48 := RHX.runO_chain _ _ (a := 25000) (b := 5000) h47 (RHX.stoBeq_eq c48)
  exact h48

end RHX1000000.Run.E02
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.E02 in
theorem solution : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨31, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 30000 S42 = S48 := by
  apply RHX1000000.Run.E02.blk7 <;> assumption
