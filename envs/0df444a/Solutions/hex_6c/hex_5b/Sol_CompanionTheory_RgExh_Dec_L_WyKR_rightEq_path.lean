-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.WyKR.rightEq_path
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:48:43.382094+00:00
-- url     : https://prove2.me/submissions/e5eb2fcb-1cae-4bee-a84a-efbbe776a019

import Definitions.hex_35.hex_27.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CommuteOmTensRho
import Definitions.hex_bf.hex_bd.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_StepCoefApply
import Theorems.hex_73.hex_c5.Thm_CompanionTheory_RgExh_Dec_L_WyKR_rightEq_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.WyKR
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {X : GMod n}
namespace CompanionTheory.RgExh.Dec.L.WyKR
theorem _root_.solution : ∀ {X : GMod n} (A : KAct ε X) {I : Type} {c : CoefFam X I}, RightEq A c →
    ∀ (χ : Fin n → ℂ) (ss : List (Fin n)),
      RightEq (pathAct A χ ss) (X := path X χ ss) (fun p : I × List (Fin n) => pathCoef X (c p.1) χ ss p.2)
  | _, A, _, c, hc, χ, [] => fun p v g k => hc p.1 v g k
  | X, A, I, c, hc, χ, s :: ss => by
    have h := solution (stepAct A (χ s)) (rightEq_step A hc (χ s)) (χ + Pi.single s 1) ss
    intro p v g k
    exact h ((p.1, p.2.headD s), p.2.tail) v g k
end CompanionTheory.RgExh.Dec.L.WyKR
