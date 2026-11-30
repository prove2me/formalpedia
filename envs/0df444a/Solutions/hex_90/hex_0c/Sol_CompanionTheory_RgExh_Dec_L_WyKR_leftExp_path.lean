-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.WyKR.leftExp_path
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:18:09.405181+00:00
-- url     : https://prove2.me/submissions/cd3615c6-765b-443c-bcb9-7dadcfcb8bfc

import Definitions.hex_ae.hex_39.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CoefFam
import Definitions.hex_53.hex_2f.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_KlfStepCoefApply
import Theorems.hex_9d.hex_16.Thm_CompanionTheory_RgExh_Dec_L_WyKR_leftExp_step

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
namespace CompanionTheory.RgExh.Dec.L.WyKR
theorem _root_.solution {ε : Fin n → Bool} {X : GMod n} {I : Type} {c : CoefFam X I} (h : LeftExp ε c)
    (χ : Fin n → ℂ) (ss : List (Fin n)) :
    LeftExp ε (X := path X χ ss) (fun p : I × List (Fin n) => pathCoef X (c p.1) χ ss p.2) := by
  induction ss generalizing X I χ with
  | nil =>
    rintro ⟨i, js⟩
    obtain ⟨r, is, β, B, hB, hc⟩ := h i
    exact ⟨r, fun l => (is l, js), β, B, hB, hc⟩
  | cons s ss ih =>
    rintro ⟨i, js⟩
    obtain ⟨r, is, β, B, hB, hc⟩ := ih (leftExp_step h (χ s)) (χ + Pi.single s 1) ((i, js.headD s), js.tail)
    exact ⟨r, fun l => ((is l).1.1, (is l).1.2 :: (is l).2), β, B, hB, hc⟩
end CompanionTheory.RgExh.Dec.L.WyKR
