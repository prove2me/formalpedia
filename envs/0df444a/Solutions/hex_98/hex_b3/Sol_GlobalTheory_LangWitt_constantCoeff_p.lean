-- Prove2me | solution 1 for GlobalTheory.LangWitt.constantCoeff_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:21:23.545852+00:00
-- url     : https://prove2.me/submissions/7dd9d17b-a87f-4867-9f5b-d44f92ccc08e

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
namespace GlobalTheory.LangWitt
theorem _root_.solution : WittVector.constantCoeff (p : 𝕎 k) = 0 := by
  rw [map_natCast, CharP.cast_eq_zero]
end GlobalTheory.LangWitt
