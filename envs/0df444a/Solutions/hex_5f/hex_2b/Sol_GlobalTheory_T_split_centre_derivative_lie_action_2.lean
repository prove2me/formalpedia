-- Prove2me | solution 2 for GlobalTheory.T.split_centre_derivative_lie_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:50.749751+00:00
-- url     : https://prove2.me/submissions/629e6f96-d80b-4c99-b9d7-091e59ceee2a

import Mathlib
import Definitions.hex_f3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreDerivativeLieAction
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_29.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreDerivativeLieActionStatement
import Theorems.hex_40.hex_9f.Thm_GlobalTheory_CompanionTheory_CuspFinDeriv_hasDerivAt_splitCentre
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a) (g : GA E a) (s : ℝ), HasDerivAt (fun s : ℝ => φ.1 (g * GlobalTheory.UnitaryBC.splitCentre E a s)) ((lie E a (oneL E a) φ).1 (g * GlobalTheory.UnitaryBC.splitCentre E a s)) s := by
  first | exact @GlobalTheory.CompanionTheory.CuspFinDeriv.hasDerivAt_splitCentre | exact GlobalTheory.CompanionTheory.CuspFinDeriv.hasDerivAt_splitCentre | (intros; apply GlobalTheory.CompanionTheory.CuspFinDeriv.hasDerivAt_splitCentre <;> assumption)
end _root_.GlobalTheory.T
