-- Prove2me | solution 2 for GlobalTheory.T.unitary_swap_reduction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:10:12.431434+00:00
-- url     : https://prove2.me/submissions/9dd4dcd9-76ed-4e67-988d-546be2bdadd9

import Mathlib
import Definitions.hex_09.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySwapReduction
import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_f4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySwapReductionStatement
import Theorems.hex_ae.hex_1c.Thm_GlobalTheory_CompanionTheory_SwapRoot_swapStepU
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
theorem _root_.solution : PositivityTheory.SphericalProduct.SwapStepU := by
  first
  | exact GlobalTheory.CompanionTheory.SwapRoot.swapStepU
  | (intros; exact GlobalTheory.CompanionTheory.SwapRoot.swapStepU)
  | (apply GlobalTheory.CompanionTheory.SwapRoot.swapStepU <;> first | assumption | infer_instance)
