-- Prove2me | solution 3 for GlobalTheory.T.unitary_swap_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:59.953763+00:00
-- url     : https://prove2.me/submissions/207eac96-2965-4812-8a6b-d7da8b5340e1

import Mathlib
import Definitions.hex_09.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySwapReduction
import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_f4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySwapReductionStatement
import Theorems.hex_ae.hex_1c.Thm_GlobalTheory_CompanionTheory_SwapRoot_swapStepU
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.SphericalProduct.SwapStepU := by
  first | exact @GlobalTheory.CompanionTheory.SwapRoot.swapStepU | exact GlobalTheory.CompanionTheory.SwapRoot.swapStepU | (intros; apply GlobalTheory.CompanionTheory.SwapRoot.swapStepU <;> assumption)
end _root_.GlobalTheory.T
