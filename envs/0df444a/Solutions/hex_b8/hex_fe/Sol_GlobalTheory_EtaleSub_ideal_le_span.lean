-- Prove2me | solution 1 for GlobalTheory.EtaleSub.ideal_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:29:54.606594+00:00
-- url     : https://prove2.me/submissions/44b80cc7-c5a5-4dd8-8462-4a01c1f2a706

import Mathlib
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan
import Theorems.hex_32.hex_38.Thm_GlobalTheory_EtaleSub_tensor_le_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.EtaleSub
namespace GlobalTheory.EtaleSub
theorem _root_.solution {A W O : Type} [CommRing A] [CommRing W] [Algebra A W] [CommRing O]
    [Algebra A O] [Module.Free A O] [Module.Finite A O] (φ : W →ₐ[A] W)
    (hs : ∀ y, ∃ b, φ b - b = y)
    (hI : ∀ I : Ideal W, (∀ x ∈ I, φ x ∈ I) → I ≤ Ideal.span {x | x ∈ I ∧ φ x = x})
    (I : Ideal (O ⊗[A] W)) (hU : ∀ x ∈ I, Algebra.TensorProduct.map (AlgHom.id O O) φ x ∈ I) :
    I ≤ Ideal.span {x | x ∈ I ∧ Algebra.TensorProduct.map (AlgHom.id O O) φ x = x} := by
  let e := Algebra.TensorProduct.comm A W O
  have hc : ∀ b : W ⊗[A] O, e (TensorProduct.map φ.toLinearMap LinearMap.id b) =
      Algebra.TensorProduct.map (AlgHom.id O O) φ (e b) := by
    intro b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul a w => simp [e]
    | add x y hx hy => simp only [map_add, hx, hy]
  let U : Submodule W (W ⊗[A] O) := (I.comap e.toRingEquiv.toRingHom).restrictScalars W
  have hUm : ∀ x, x ∈ U ↔ e x ∈ I := fun x => Iff.rfl
  have h := tensor_le_span φ hs hI U fun x hx => by
    rw [hUm, hc]; exact hU _ hx
  intro x hx
  obtain ⟨y, rfl⟩ := e.surjective x
  have hy := h ((hUm y).2 hx)
  clear hx
  induction hy using Submodule.span_induction with
  | mem z hz => exact Ideal.subset_span ⟨hz.1, by rw [← hc, hz.2]⟩
  | zero => simp
  | add z w _ _ hz hw => rw [map_add]; exact Ideal.add_mem _ hz hw
  | smul a z _ hz => rw [Algebra.smul_def, map_mul]; exact Ideal.mul_mem_left _ _ hz
end GlobalTheory.EtaleSub
