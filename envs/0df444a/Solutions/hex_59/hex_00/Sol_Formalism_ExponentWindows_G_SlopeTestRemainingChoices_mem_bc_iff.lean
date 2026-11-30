-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.mem_bc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:29:59.746346+00:00
-- url     : https://prove2.me/submissions/87046d6e-eea1-4537-959e-c6d31606e76e

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (X : Submodule LL D) (v : Ks ⊗[LL] D) :
    v ∈ X.baseChange Ks ↔ (X.mkQ).lTensor Ks v = 0 := by
  first
    | have hex := lTensor_exact Ks (LinearMap.exact_subtype_mkQ X) (Submodule.mkQ_surjective X)
    | have hex := lTensor_exact (Q := Ks) (LinearMap.exact_subtype_mkQ X) (Submodule.mkQ_surjective X)
  rw [hex v]
  have hsm : ∀ (k : Ks) (y : Ks ⊗[LL] X),
      (X.subtype.lTensor Ks) (k • y) = k • (X.subtype.lTensor Ks) y := by
    intro k y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [TensorProduct.smul_tmul']
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  constructor
  · intro hv
    have hv' := hv
    first
      | rw [Submodule.baseChange_eq_span] at hv'
      | unfold Submodule.baseChange at hv'
    refine Submodule.span_induction (p := fun w _ => w ∈ Set.range (X.subtype.lTensor Ks))
      ?_ ?_ ?_ ?_ hv'
    · rintro x ⟨y, hy, rfl⟩
      exact ⟨(1 : Ks) ⊗ₜ[LL] (⟨y, hy⟩ : X), by simp⟩
    · exact ⟨0, map_zero _⟩
    · rintro x y _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, map_add _ _ _⟩
    · rintro k x _ ⟨a, rfl⟩
      exact ⟨k • a, hsm k a⟩
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
      first
        | exact Submodule.tmul_mem_baseChange_of_mem a b.2
        | (rw [show a ⊗ₜ[LL] (b : D) = a • ((1 : Ks) ⊗ₜ[LL] (b : D)) by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
           exact Submodule.smul_mem _ a (Submodule.subset_span ⟨b, b.2, rfl⟩))
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
