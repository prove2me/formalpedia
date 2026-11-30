-- Prove2me | solution 1 for P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:11:59.156244+00:00
-- url     : https://prove2.me/submissions/11d34adc-bb61-4eb1-b3a2-9c59810bcb40

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_00.hex_33.Thm_GlobalTheory_exists_pow_smul_mem_range_of_dense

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
namespace exists_baseChange_surjective_of_dense
theorem _root_.solution.{w} {D : Set (PrimeSpectrum R)} (hD : Dense D)
    (h : ∀ x ∈ D, Function.Surjective (Algebra.TensorProduct.map
      (AlgHom.id x.asIdeal.ResidueField x.asIdeal.ResidueField) φ)) :
    ∃ a : R, a ≠ 0 ∧ ∀ (R' : Type w) [CommRing R'] [Algebra R R'],
      IsUnit (algebraMap R R' a) →
        Function.Surjective (Algebra.TensorProduct.map (AlgHom.id R' R') φ) := by
  obtain ⟨a, ha0, ha⟩ := exists_pow_smul_mem_range_of_dense φ hD h
  refine ⟨a, ha0, fun R' _ _ hu z => ?_⟩
  change z ∈ (Algebra.TensorProduct.map (AlgHom.id R' R') φ).range
  induction z with
  | zero => exact zero_mem _
  | tmul c y =>
    obtain ⟨n, x, hx⟩ := ha y
    obtain ⟨u, hu⟩ := (hu.pow n).exists_left_inv
    refine ⟨(c * u) ⊗ₜ x, ?_⟩
    change Algebra.TensorProduct.map (AlgHom.id R' R') φ _ = _
    rw [Algebra.TensorProduct.map_tmul, hx, ← smul_tmul, Algebra.smul_def, map_pow,
      AlgHom.id_apply, mul_comm, mul_assoc, hu, mul_one]
  | add z w hz hw => exact add_mem hz hw
end exists_baseChange_surjective_of_dense
end GlobalTheory
