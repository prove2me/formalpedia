-- Prove2me | solution 1 for P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:53:09.294894+00:00
-- url     : https://prove2.me/submissions/c9446e09-4f68-48e0-b720-606d47bc3d8a

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_4f.hex_84.Thm_GlobalTheory_GenericFreeness_HasBasisAway_exists_pow_smul_eq_zero
import Theorems.hex_32.hex_57.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_coker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GenericFreeness
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {R} {A₀ : Type*} [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
  {A : Type*} [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (φ : A₀ →ₐ[R] A)
namespace GlobalTheory
namespace exists_pow_smul_mem_range_of_surjective_baseChange
theorem _root_.solution.{w}
    (h : ∀ a : R, a ≠ 0 → ∃ (K : Type w) (_ : CommRing K) (_ : Nontrivial K) (_ : Algebra R K),
      IsUnit (algebraMap R K a) ∧
        Function.Surjective (Algebra.TensorProduct.map (AlgHom.id K K) φ)) :
    ∃ a : R, a ≠ 0 ∧ ∀ y : A, ∃ (n : ℕ) (x : A₀), φ x = a ^ n • y := by
  obtain ⟨a, ha0, ha⟩ := exists_hasBasisAway_coker φ
  obtain ⟨K, _, _, _, hK, hsurj⟩ := h a ha0
  refine ⟨a, ha0, fun y => ?_⟩
  haveI : Subsingleton (K ⊗[R] (A ⧸ LinearMap.range φ.toLinearMap)) := by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective K
      (LinearMap.range φ.toLinearMap).mkQ_surjective z
    obtain ⟨z, rfl⟩ := hsurj z
    induction z with
    | zero => simp
    | tmul c x =>
      have : (LinearMap.range φ.toLinearMap).mkQ (φ x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
      rw [Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul, this, tmul_zero]
    | add z w hz hw => rw [map_add, map_add, hz, hw, add_zero]
  obtain ⟨n, hn⟩ := ha.exists_pow_smul_eq_zero K hK ((LinearMap.range φ.toLinearMap).mkQ y)
  rw [← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero] at hn
  exact ⟨n, hn⟩
end exists_pow_smul_mem_range_of_surjective_baseChange
end GlobalTheory
