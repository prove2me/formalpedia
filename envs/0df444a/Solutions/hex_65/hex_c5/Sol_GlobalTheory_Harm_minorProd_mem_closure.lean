-- Prove2me | solution 1 for GlobalTheory.Harm.minorProd_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:27:38.644355+00:00
-- url     : https://prove2.me/submissions/b8dd5dbb-73bf-4f1d-a2be-8f48a18aa38c

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Theorems.hex_e1.hex_00.Thm_GlobalTheory_Harm_det_mem_of_forall_mem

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
variable [Fintype κ] {ι ι' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) :
    minorProd c c' ε φ ∈ Subring.closure (formSet ε φ) := by
  refine prod_mem fun t _ => mul_mem (prod_mem fun i _ => pow_mem ?_ _)
    (prod_mem fun i _ => pow_mem ?_ _)
  · exact det_mem_of_forall_mem _ _ fun a b => Subring.subset_closure (Or.inl ⟨_, _, _, rfl⟩)
  · exact det_mem_of_forall_mem _ _ fun a b => Subring.subset_closure (Or.inr ⟨_, _, _, rfl⟩)
end GlobalTheory.Harm
