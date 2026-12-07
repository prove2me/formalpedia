-- Prove2me | solution 2 for GlobalTheory.TypeComplement.toSubmodule_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:44:16.273664+00:00
-- url     : https://prove2.me/submissions/f259c845-e39b-4518-90df-56caef7f40c1

import Mathlib
import Definitions.hex_df.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplementWithoutCommonIrreducibleTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TypeComplement
variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
theorem solution : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
