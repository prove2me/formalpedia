-- Prove2me | solution 1 for UpperTheory.Esk.UnipotentIntegrandLemmas.pt_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:51:54.394004+00:00
-- url     : https://prove2.me/submissions/466e0500-c39e-48cc-80ab-6fc315997a8b

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_7c.hex_3f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_SigmaFiniteInverseAbsDensity
import Definitions.hex_d0.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HaarIcc
import Definitions.hex_f5.hex_0b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IntegralProdLog
import Definitions.hex_2d.hex_5d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UnipotentIntegrandVanishesProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentIntegrandLemmas
namespace UpperTheory.Esk.UnipotentIntegrandLemmas
theorem _root_.solution {a a' c c' : ℝ} (h1 : a = a') (h2 : c = c') (hc : c ≠ 0) (hc' : c' ≠ 0) :
    pt a c hc = pt a' c' hc' := by
  subst h1
  subst h2
  rfl
end UpperTheory.Esk.UnipotentIntegrandLemmas
