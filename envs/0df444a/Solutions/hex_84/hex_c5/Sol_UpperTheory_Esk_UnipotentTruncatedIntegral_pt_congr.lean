-- Prove2me | solution 1 for UpperTheory.Esk.UnipotentTruncatedIntegral.pt_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:20:37.110372+00:00
-- url     : https://prove2.me/submissions/fa65b383-b57a-4432-8839-a716899734c7

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_58.hex_1a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTruncatedIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTruncatedIntegral
open UpperTheory.Esk
namespace UpperTheory.Esk.UnipotentTruncatedIntegral
theorem _root_.solution {x x' y y' : ℝ} (hx : x = x') (hy : y = y') (h : y ≠ 0) (h' : y' ≠ 0) : pt x y h = pt x' y' h' := by
  subst hx; subst hy; rfl
end UpperTheory.Esk.UnipotentTruncatedIntegral
