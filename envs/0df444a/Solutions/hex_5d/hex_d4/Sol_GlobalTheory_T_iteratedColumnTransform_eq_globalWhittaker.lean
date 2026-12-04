-- Prove2me | solution 1 for GlobalTheory.T.iteratedColumnTransform_eq_globalWhittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:28:33.067482+00:00
-- url     : https://prove2.me/submissions/513ff20e-f18d-4b1a-9d43-39efd38b02a1

import Mathlib
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IteratedColumnTransformEqGlobalWhittaker
import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_54.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IteratedColumnTransformEqGlobalWhittakerStatement
import Theorems.hex_3b.hex_8a.Thm_GlobalTheory_CuspGeneric_WhitEq_whit_eq_whittaker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (F : GA E a → ℂ), 0 < a → Continuous F → (∀ (γ : GL (Fin a) E) (g : GA E a), F (ratGL E a γ * g) = F g) → GlobalTheory.CuspGeneric.whit (Circle.coeHom.compAddChar (GroundTheory.Global.adelicChar E)) (a - 1) F = GlobalTheory.JSW.whit F := by
  first | exact @GlobalTheory.CuspGeneric.WhitEq.whit_eq_whittaker | exact GlobalTheory.CuspGeneric.WhitEq.whit_eq_whittaker | (intros; apply GlobalTheory.CuspGeneric.WhitEq.whit_eq_whittaker <;> assumption)
end _root_.GlobalTheory.T
