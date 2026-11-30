-- Prove2me | solution 1 for GlobalTheory.Harm.blockPoly_isWeightedHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:51:04.285533+00:00
-- url     : https://prove2.me/submissions/00b41592-3c92-40bb-a606-8e65e4820683

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Theorems.hex_9e.hex_51.Thm_GlobalTheory_Harm_det_isWeightedHomogeneous
import Theorems.hex_9a.hex_2d.Thm_GlobalTheory_Harm_sum_smul_sum_lead


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] {M : Type*} [AddCommMonoid M]
    (w : T → Fin p ⊕ Fin q → M) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (col : T → (i : Fin p) → Fin (i.val + 1) → κ) (col' : T → (i : Fin q) → Fin (i.val + 1) → κ) :
    IsWeightedHomogeneous (rowWeight w) (blockPoly R c c' col col')
      (∑ t, ((∑ a, partOf (c t) a • w t (Sum.inl a)) + ∑ b, partOf (c' t) b • w t (Sum.inr b))) := by
  refine IsWeightedHomogeneous.prod _ _ _ fun t _ => ?_
  rw [← sum_smul_sum_lead, ← sum_smul_sum_lead]
  refine IsWeightedHomogeneous.mul ?_ ?_
  · refine IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ _
    exact det_isWeightedHomogeneous _ _ _ fun a b => isWeightedHomogeneous_X R (rowWeight w) _
  · refine IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ _
    exact det_isWeightedHomogeneous _ _ _ fun a b => isWeightedHomogeneous_X R (rowWeight w) _
end GlobalTheory.Harm
