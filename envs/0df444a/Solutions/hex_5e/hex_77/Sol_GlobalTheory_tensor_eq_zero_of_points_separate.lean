-- Prove2me | solution 1 for GlobalTheory.tensor_eq_zero_of_points_separate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:34:41.566264+00:00
-- url     : https://prove2.me/submissions/4aa0565e-53ce-4ffb-b448-a128dfd509ef

import Mathlib
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPointsSeparate
import Theorems.hex_e0.hex_d2.Thm_GlobalTheory_fractionRing_tensor_eq_zero_of_points

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (C C' : Type) [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] [Module.Flat R C'], Finite (C →ₐ[R] K) → (∀ a : C, (∀ ψ : C →ₐ[R] K, ψ a = 0) → a = 0) → (∀ a : C', (∀ ψ : C' →ₐ[R] K, ψ a = 0) → a = 0) → ∀ d : C ⊗[R] C', (∀ Ψ : C ⊗[R] C' →ₐ[R] K, Ψ d = 0) → d = 0 := by
  intro R K _ _ _ _ _ C C' _ _ _ _ _ hfin h h' d hd
  classical
  letI : Fintype (C →ₐ[R] K) := Fintype.ofFinite _
  let e : C →ₗ[R] ((C →ₐ[R] K) → K) := LinearMap.pi fun ψ => ψ.toLinearMap
  have he : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact h a fun ψ => congrFun ha ψ
  have hinj : Function.Injective (e.rTensor C') :=
    Module.Flat.rTensor_preserves_injective_linearMap e he
  let P := TensorProduct.piLeft R C' (fun _ : (C →ₐ[R] K) => K)
  have key : ∀ (x : C ⊗[R] C') (ψ : C →ₐ[R] K) (ψ' : C' →ₐ[R] K),
      Algebra.TensorProduct.productMap (AlgHom.id R K) ψ' (P (e.rTensor C' x) ψ)
        = Algebra.TensorProduct.productMap ψ ψ' x := by
    intro x ψ ψ'
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [P, e, TensorProduct.piLeft]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  apply hinj
  apply P.injective
  funext ψ
  rw [map_zero, map_zero]
  apply fractionRing_tensor_eq_zero_of_points R K C' h'
  intro ψ'
  rw [key]
  exact hd _
end GlobalTheory
