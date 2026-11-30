-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FirstApprox.res_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:43:23.612086+00:00
-- url     : https://prove2.me/submissions/6687eba9-d495-46ff-bfe5-6a1f716d8425

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_02.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFiniteAlgebraJacobsonRadical
import Definitions.hex_86.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOneAddJacobsonTensor
import Definitions.hex_90.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicAlgebraHilbertNinety

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstApprox
namespace GlobalTheory.CompanionTheory.FirstApprox
theorem _root_.solution (O O' R κ A : Type) [CommRing O] [CommRing O'] [Algebra O O'] [CommRing R] [Algebra O R] [CommRing κ] [Algebra O κ] [CommRing A] [Algebra O A] [Algebra κ A] [IsScalarTower O κ A] (π : R →ₐ[O] A) (hπ : Function.Surjective π) : ∃ ψ : O' ⊗[O] R →+* (κ ⊗[O] O') ⊗[κ] A, Function.Surjective ψ ∧ RingHom.ker ψ ≤ Ideal.map (Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R) (RingHom.ker π) ∧ (∀ x : R, ψ ((Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R) x) = Algebra.TensorProduct.includeRight (π x)) ∧ ∀ (f : O' →ₐ[O] O') (s : O' ⊗[O] R), ψ (Algebra.TensorProduct.map f (AlgHom.id O R) s) = Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id κ κ) f) (AlgHom.id κ A) (ψ s) := by
  let ψ : O' ⊗[O] R →+* (κ ⊗[O] O') ⊗[κ] A :=
    (((Algebra.TensorProduct.comm κ A (κ ⊗[O] O') :
        A ⊗[κ] (κ ⊗[O] O') →+* (κ ⊗[O] O') ⊗[κ] A).comp
      ((Algebra.TensorProduct.cancelBaseChange O κ κ A O').symm :
        A ⊗[O] O' →+* A ⊗[κ] (κ ⊗[O] O'))).comp
      (Algebra.TensorProduct.comm O O' A : O' ⊗[O] A →+* A ⊗[O] O')).comp
      (Algebra.TensorProduct.map (AlgHom.id O O') π : O' ⊗[O] R →+* O' ⊗[O] A)
  have hψ : ∀ t, ψ t = Algebra.TensorProduct.comm κ A (κ ⊗[O] O')
      ((Algebra.TensorProduct.cancelBaseChange O κ κ A O').symm
        (Algebra.TensorProduct.comm O O' A (Algebra.TensorProduct.map (AlgHom.id O O') π t))) :=
    fun t => rfl
  have hψt : ∀ (x : O') (r : R), ψ (x ⊗ₜ[O] r) = (1 ⊗ₜ[O] x) ⊗ₜ[κ] π r := by
    intro x r
    rw [hψ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.comm_tmul]
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨t, ht⟩ := Algebra.TensorProduct.map_surjective (AlgHom.id O O') π Function.surjective_id hπ
      ((Algebra.TensorProduct.comm O O' A).symm ((Algebra.TensorProduct.cancelBaseChange O κ κ A O')
        ((Algebra.TensorProduct.comm κ A (κ ⊗[O] O')).symm w)))
    refine ⟨t, ?_⟩
    rw [hψ, ht]
    simp only [AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
  · intro t ht
    have hm : Algebra.TensorProduct.map (AlgHom.id O O') π t = 0 := by
      rw [RingHom.mem_ker, hψ] at ht
      simpa using ht
    have hker : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id O O') π) =
        Ideal.map (Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R) (RingHom.ker π) := by
      rw [Algebra.TensorProduct.map_ker _ _ Function.surjective_id hπ,
        (RingHom.injective_iff_ker_eq_bot (AlgHom.id O O')).mp Function.injective_id, Ideal.map_bot,
        bot_sup_eq]
    rw [← hker]
    exact hm
  · intro x
    simp only [Algebra.TensorProduct.includeRight_apply, hψt, ← Algebra.TensorProduct.one_def]
  · intro f s
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x r => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hψt]
    | add x y hx hy => simp only [map_add, hx, hy]
end GlobalTheory.CompanionTheory.FirstApprox
