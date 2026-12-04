-- Prove2me | solution 1 for GlobalTheory.T.exists_standardAdelicAddChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:14:59.017133+00:00
-- url     : https://prove2.me/submissions/9a7b9947-ce2a-480a-846e-b869d7c282dd

import Mathlib
import Definitions.hex_ff.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStandardAdelicAddChar
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_44.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStandardAdelicAddCharStatement
import Theorems.hex_3e.hex_e1.Thm_GlobalTheory_CuspGeneric_exists_stdPsi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], ∃ ψ : AddChar (Ad E) ℂ, StdPsi ψ := by
  first | exact @GlobalTheory.CuspGeneric.exists_stdPsi | exact GlobalTheory.CuspGeneric.exists_stdPsi | (intros; apply GlobalTheory.CuspGeneric.exists_stdPsi <;> assumption)
end _root_.GlobalTheory.T
