-- Prove2me | solution 1 for UpperTheory.Esk.TruncationKernelLemmas.uX_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:54:10.558519+00:00
-- url     : https://prove2.me/submissions/ddb2d085-12ce-4f78-8ab7-f9f68d61c8f0

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_3e.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfEcut
import Theorems.hex_3e.hex_ab.Thm_UpperTheory_Esk_TruncationKernelLemmas_kap_bs_pos
import Theorems.hex_b7.hex_c6.Thm_UpperTheory_Esk_TruncationKernelLemmas_Kap_nonneg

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.TruncationKernelLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.TruncationKernelLemmas
theorem _root_.solution {I : Type} [Fintype I] (hk0 : ∀ z w : P, 0 ≤ kap z w) (z : X I) : 0 < uX z := by
  classical
  unfold uX
  refine Finset.sum_pos' (fun e _ => Kap_nonneg hk0 _ _ _) ⟨fun v => decide (0 < (z v).1.im), Finset.mem_univ _, ?_⟩
  exact Finset.prod_pos fun v _ => Real.rpow_pos_of_pos (kap_bs_pos z v) _
end UpperTheory.Esk.TruncationKernelLemmas
