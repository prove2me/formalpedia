-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FirstApprox.res_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:23.792485+00:00
-- url     : https://prove2.me/submissions/38fabc19-b735-47d7-b935-02658d2f0ab4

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
section
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.FirstApprox
private theorem tensorProduct_congr_refl_pow_tmul_lemma {O O' κ : Type} [CommRing O] [CommRing O']
    [Algebra O O'] [CommRing κ] [Algebra O κ] (τ : O' ≃ₐ[O] O') (j : ℕ) (k : κ) (x : O') :
    (Algebra.TensorProduct.congr (AlgEquiv.refl : κ ≃ₐ[κ] κ) τ ^ j) (k ⊗ₜ[O] x) =
      k ⊗ₜ[O] (τ ^ j) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ', AlgEquiv.mul_apply,
      Algebra.TensorProduct.congr_apply]
    exact Algebra.TensorProduct.map_tmul ..
end GlobalTheory.CompanionTheory.FirstApprox
end

set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstApprox
namespace GlobalTheory.CompanionTheory.FirstApprox
theorem _root_.solution (O O' κ : Type) [CommRing O] [CommRing O'] [Algebra O O'] [CommRing κ] [Algebra O κ] (ℓ : ℕ) (τ : O' ≃ₐ[O] O') (hs : Function.Surjective (algebraMap O κ)) (hℓ : 0 < ℓ) (hτ : τ ^ ℓ = 1) (hfix : ∀ z : O', τ z = z → z ∈ Set.range (algebraMap O O')) (htr : ∃ a : O', ∑ j ∈ Finset.range ℓ, (τ ^ j) a = 1) (z : κ ⊗[O] O') (hz : Algebra.TensorProduct.congr (AlgEquiv.refl : κ ≃ₐ[κ] κ) τ z = z) : z ∈ Set.range (algebraMap κ (κ ⊗[O] O')) := by
  obtain ⟨a, ha⟩ := htr
  obtain ⟨σ, hσ⟩ : ∃ σ : κ ⊗[O] O' ≃ₐ[κ] κ ⊗[O] O',
      σ = Algebra.TensorProduct.congr (AlgEquiv.refl : κ ≃ₐ[κ] κ) τ := ⟨_, rfl⟩
  rw [← hσ] at hz
  have hpow : ∀ (j : ℕ) (k : κ) (x : O'), (σ ^ j) (k ⊗ₜ[O] x) = k ⊗ₜ[O] (τ ^ j) x := by
    intro j k x
    rw [hσ]
    exact tensorProduct_congr_refl_pow_tmul_lemma τ j k x
  have hzfix : ∀ j : ℕ, (σ ^ j) z = z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hz]
  have htrace : ∀ t : κ ⊗[O] O',
      ∑ j ∈ Finset.range ℓ, (σ ^ j) t ∈ Set.range (algebraMap κ (κ ⊗[O] O')) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul k x =>
      have hfx : τ (∑ j ∈ Finset.range ℓ, (τ ^ j) x) = ∑ j ∈ Finset.range ℓ, (τ ^ j) x := by
        rw [map_sum]
        have e := (Finset.sum_range_succ' (fun j => (τ ^ j) x) ℓ).symm.trans
          (Finset.sum_range_succ (fun j => (τ ^ j) x) ℓ)
        rw [hτ, pow_zero] at e
        rw [← add_right_cancel e]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ', AlgEquiv.mul_apply]
      obtain ⟨c, hc⟩ := hfix _ hfx
      refine ⟨c • k, ?_⟩
      simp only [hpow]
      rw [← TensorProduct.tmul_sum, ← hc, Algebra.algebraMap_eq_smul_one (A := O') c,
        ← TensorProduct.smul_tmul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨u₁, hu₁⟩ := h₁
      obtain ⟨u₂, hu₂⟩ := h₂
      exact ⟨u₁ + u₂, by simp only [map_add, Finset.sum_add_distrib, hu₁, hu₂]⟩
  have key : ∑ j ∈ Finset.range ℓ, (σ ^ j) ((1 ⊗ₜ[O] a) * z) = z := by
    simp only [map_mul, hpow, hzfix]
    rw [← Finset.sum_mul, ← TensorProduct.tmul_sum, ha, ← Algebra.TensorProduct.one_def, one_mul]
  rw [← key]
  exact htrace _
end GlobalTheory.CompanionTheory.FirstApprox
