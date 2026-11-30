-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Dblock.AmiBc.contraction_lTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:05.266109+00:00
-- url     : https://prove2.me/submissions/43480fe9-8178-4c86-8f6e-12bfd10df3b4

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_a3.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftCommLTensorNatural
import Theorems.hex_d6.hex_29.Thm_GlobalTheory_CompanionTheory_Dblock_AmiBc_leftComm_lTensor_natural

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.AmiBc
namespace GlobalTheory.CompanionTheory.Dblock.AmiBc
theorem _root_.solution :
    ∀ (A : Type) [CommRing A](B : Type) [CommRing B] [Algebra A B] (C : Type) [AddCommGroup C] [Module A C] (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module A (K n)] (d : ∀ n, K n →ₗ[A] K (n + 1)) (H : ∀ n, K (n + 1) →ₗ[A] B ⊗[A] K n), ((∀ z, H 0 (d 0 z) = (1 : B) ⊗ₜ[A] z) ∧ ∀ n z, (d n).lTensor B (H n z) + H (n + 1) (d (n + 1) z) = (1 : B) ⊗ₜ[A] z) → ∃ H₁ : ∀ n, C ⊗[A] K (n + 1) →ₗ[A] B ⊗[A] (C ⊗[A] K n), (∀ z, H₁ 0 ((d 0).lTensor C z) = (1 : B) ⊗ₜ[A] z) ∧ ∀ n z, ((d n).lTensor C).lTensor B (H₁ n z) + H₁ (n + 1) ((d (n + 1)).lTensor C z) = (1 : B) ⊗ₜ[A] z := by
  intro A _ B _ _ C _ _ K _ _ d H ⟨h0, hS⟩
  refine ⟨fun n => (TensorProduct.leftComm A C B (K n)).toLinearMap ∘ₗ (H n).lTensor C, ?_, ?_⟩
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c k =>
      simp [h0, TensorProduct.leftComm_tmul]
    | add x y hx hy =>
      simp only [map_add, hx, hy, TensorProduct.tmul_add]
  · intro n z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c k =>
      have key := congrArg (fun t => TensorProduct.leftComm A C B (K (n + 1)) (c ⊗ₜ[A] t)) (hS n k)
      simp only [TensorProduct.tmul_add, map_add] at key
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul]
      rw [leftComm_lTensor_natural, key, TensorProduct.leftComm_tmul]
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add]
      rw [← hx, ← hy]
      abel
end GlobalTheory.CompanionTheory.Dblock.AmiBc
