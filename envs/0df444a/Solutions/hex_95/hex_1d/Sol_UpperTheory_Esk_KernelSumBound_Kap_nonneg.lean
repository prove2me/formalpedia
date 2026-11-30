-- Prove2me | solution 1 for UpperTheory.Esk.KernelSumBound.Kap_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:01.11332+00:00
-- url     : https://prove2.me/submissions/284a66bc-8b52-44ed-93b0-9498a418121b

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_04.hex_4c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSumBoundedProof
import Theorems.hex_dc.hex_cb.Thm_UpperTheory_Esk_KernelSumBound_kap_nonneg__dccbb4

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
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelSumBound
namespace UpperTheory.Esk.KernelSumBound
theorem _root_.solution {I : Type} [Fintype I] (k : I → ℕ) (z w : X I) : 0 ≤ Kap k z w := by
  unfold Kap
  exact Finset.prod_nonneg fun v _ => Real.rpow_nonneg (kap_nonneg _ _) _
end UpperTheory.Esk.KernelSumBound
