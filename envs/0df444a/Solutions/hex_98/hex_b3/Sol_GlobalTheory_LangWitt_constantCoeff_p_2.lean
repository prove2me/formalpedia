-- Prove2me | solution 2 for GlobalTheory.LangWitt.constantCoeff_p
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:30.23274+00:00
-- url     : https://prove2.me/submissions/f8105980-8b51-4da4-8b36-1e99d960e8ce

import Mathlib
import Definitions.hex_be.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
import Definitions.hex_83.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangXRoot
import Definitions.hex_6c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobEqMulField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.LangWitt
open Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
local notation "𝕎" => WittVector p
theorem solution : WittVector.constantCoeff (p : 𝕎 k) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
