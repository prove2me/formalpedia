-- Prove2me | solution 1 for GlobalTheory.T.isPsh_comp_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:28:58.424994+00:00
-- url     : https://prove2.me/submissions/b456cd36-2e10-41f0-ba1b-092612fc7e5d

import Mathlib
import Definitions.hex_01.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCompAnalytic
import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ab.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCompAnalyticStatement
import Theorems.hex_5d.hex_73.Thm_GlobalTheory_PshPullback_isPsh_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D D' : ℕ) (U : Set (Fin D → ℂ)) (V : Set (Fin D' → ℂ)) (φ : (Fin D → ℂ) → ℝ) (h : (Fin D' → ℂ) → (Fin D → ℂ)), IsOpen U → IsOpen V → ReciprocityTheory.AnForm.A.IsPsh U φ → AnalyticOnNhd ℂ h V → Set.MapsTo h V U → ReciprocityTheory.AnForm.A.IsPsh V (φ ∘ h) := by
  first | exact @GlobalTheory.PshPullback.isPsh_comp | exact GlobalTheory.PshPullback.isPsh_comp | (intros; apply GlobalTheory.PshPullback.isPsh_comp <;> assumption)
end _root_.GlobalTheory.T
