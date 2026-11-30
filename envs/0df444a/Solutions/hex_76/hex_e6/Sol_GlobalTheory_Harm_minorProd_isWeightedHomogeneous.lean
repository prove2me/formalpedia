-- Prove2me | solution 1 for GlobalTheory.Harm.minorProd_isWeightedHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:12:42.68057+00:00
-- url     : https://prove2.me/submissions/3afaae8a-c24d-437f-8d94-c9cabd0b12bb

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_9a.hex_2d.Thm_GlobalTheory_Harm_sum_smul_sum_lead
import Theorems.hex_c7.hex_01.Thm_GlobalTheory_Harm_rowForm_isWeightedHomogeneous
import Theorems.hex_9e.hex_51.Thm_GlobalTheory_Harm_det_isWeightedHomogeneous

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
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ] {M : Type*} [AddCommMonoid M]
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] (w : T → Fin p ⊕ Fin q → M)
    (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) :
    IsWeightedHomogeneous (rowWeight w) (minorProd c c' ε φ)
      (∑ t, ((∑ a, partOf (c t) a • w t (Sum.inl a)) + ∑ b, partOf (c' t) b • w t (Sum.inr b))) := by
  refine IsWeightedHomogeneous.prod _ _ _ fun t _ => ?_
  rw [← sum_smul_sum_lead, ← sum_smul_sum_lead]
  refine IsWeightedHomogeneous.mul ?_ ?_
  · refine IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ _
    exact det_isWeightedHomogeneous _ _ _ fun a b => rowForm_isWeightedHomogeneous w t _ _
  · refine IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ _
    exact det_isWeightedHomogeneous _ _ _ fun a b => rowForm_isWeightedHomogeneous w t _ _
end GlobalTheory.Harm
