-- Prove2me | solution 1 for GlobalTheory.T.sign_cone_weight_translation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:31:28.31972+00:00
-- url     : https://prove2.me/submissions/5c196247-f3ef-4dd7-95af-fba1e6c6b01f

import Mathlib
import Definitions.hex_e3.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightTranslation
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_a8.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightTranslationStatement
import Theorems.hex_16.hex_dd.Thm_GlobalTheory_CompanionTheory_ChainSum_chainSum_rest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ m : ℕ, (∀ y : (Fin m → SignType) → ℝ, Measurable (gam y)) ∧ (∀ (y : (Fin m → SignType) → ℝ) a b, gam (fun e => y e + sdot e b) (a + b) = gam y a) ∧ ∀ (y y' : (Fin m → SignType) → ℝ) e s t a, (∀ e', SLe e e' ∨ SLe e' e → y e' = y' e') → gam (Function.update y e s) a - gam (Function.update y e t) a = gam (Function.update y' e s) a - gam (Function.update y' e t) a := by
  first | exact @GlobalTheory.CompanionTheory.ChainSum.chainSum_rest | exact GlobalTheory.CompanionTheory.ChainSum.chainSum_rest | (intros; apply GlobalTheory.CompanionTheory.ChainSum.chainSum_rest <;> assumption)
end _root_.GlobalTheory.T
