-- Prove2me | solution 1 for GlobalTheory.PowerSumDiv.eval_esymm_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:11:35.156318+00:00
-- url     : https://prove2.me/submissions/fc10957e-da59-4006-8be9-94c4316eb6b6

import Mathlib
import Definitions.hex_ee.hex_fa.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_TendstoPrimeIdealZetaSumUniv
import Definitions.hex_60.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOneLeNormPsumMultiset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial
open GlobalTheory GlobalTheory.PowerSumDiv
variable {σ : Type} [Fintype σ]
namespace GlobalTheory.PowerSumDiv
theorem _root_.solution (f : σ → ℂ) :
    MvPolynomial.eval f (esymm σ ℂ (Fintype.card σ)) = ∏ i, f i := by
  rw [← Finset.card_univ, esymm, Finset.powersetCard_self]
  simp
end GlobalTheory.PowerSumDiv
