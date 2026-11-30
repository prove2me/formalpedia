-- Prove2me | solution 1 for GlobalTheory.T.smooth_psi_minus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:17:34.684124+00:00
-- url     : https://prove2.me/submissions/013d584b-6e86-4e15-a5ca-1b1d4f137554

import Mathlib
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_29.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinusStatement
import Theorems.hex_ea.hex_a8.Thm_GlobalTheory_CompanionTheory_BZMirFun_smPsiMinus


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.BZMir.Fun.SmPsiMinus k := by
  first | exact @GlobalTheory.CompanionTheory.BZMirFun.smPsiMinus | exact GlobalTheory.CompanionTheory.BZMirFun.smPsiMinus | (intros; apply GlobalTheory.CompanionTheory.BZMirFun.smPsiMinus <;> assumption)
end _root_.GlobalTheory.T
