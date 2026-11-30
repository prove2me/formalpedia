-- Prove2me | solution 1 for GlobalTheory.LangWitt.constantCoeff_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:20:36.994136+00:00
-- url     : https://prove2.me/submissions/aadcbc20-0c02-4d9b-ac1e-a259a93941cf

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
theorem _root_.solution (x : 𝕎 k) :
    WittVector.constantCoeff (WittVector.frobenius x) = frobenius k p (WittVector.constantCoeff x) := by
  show (WittVector.frobenius x).coeff 0 = frobenius k p (x.coeff 0)
  rw [WittVector.coeff_frobenius_charP, frobenius_def]
end GlobalTheory.LangWitt
