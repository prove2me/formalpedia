-- Prove2me | solution 1 for GlobalTheory.Glue.DPsi.thL_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:59:08.723333+00:00
-- url     : https://prove2.me/submissions/c7edf7c6-72ca-4386-9b93-163128a9e70f

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_59.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmulKaehlerDReparametrizationEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.DPsi
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.Glue.DPsi
theorem _root_.solution : thL (0 : Lau p) = 0 := by
  ext r
  simp [thL]
end GlobalTheory.Glue.DPsi
