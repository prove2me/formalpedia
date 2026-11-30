-- Prove2me | solution 1 for GlobalTheory.T.smooth_phi_minus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:45:44.219385+00:00
-- url     : https://prove2.me/submissions/0aa6025a-911b-4220-b8bf-c4da17a1bc82

import Mathlib
import Definitions.hex_3c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinus
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_51.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinusStatement
import Theorems.hex_53.hex_99.Thm_GlobalTheory_CompanionTheory_BZMirSmooth_smPhiMinus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.BZMir.Fun.SmPhiMinus k := by
  first | exact @GlobalTheory.CompanionTheory.BZMirSmooth.smPhiMinus | exact GlobalTheory.CompanionTheory.BZMirSmooth.smPhiMinus | (intros; apply GlobalTheory.CompanionTheory.BZMirSmooth.smPhiMinus <;> assumption)
end _root_.GlobalTheory.T
