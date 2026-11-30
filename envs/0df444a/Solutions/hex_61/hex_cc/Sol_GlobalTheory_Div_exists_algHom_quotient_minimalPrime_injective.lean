-- Prove2me | solution 1 for GlobalTheory.Div.exists_algHom_quotient_minimalPrime_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:04:09.469204+00:00
-- url     : https://prove2.me/submissions/aefe293b-5059-4d7d-a526-8d3d7527501a

import Mathlib
import Definitions.hex_2a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveEmbeddingMinimalPrime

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
open GlobalTheory GlobalTheory.Div
namespace GlobalTheory.Div
theorem _root_.solution (R K : Type) [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K] [Algebra R K] [IsFractionRing R K] (D : Type) [CommRing D] [Algebra R D] [Module.Flat R D] [Algebra.IsAlgebraic R D] (P : Ideal D) (hP : P ∈ minimalPrimes D) : ∃ em : D ⧸ P →ₐ[R] K, Function.Injective em := by
  haveI hPp : P.IsPrime := hP.1.1
  have hinj : Function.Injective (algebraMap R (D ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra h0
    have hreg : IsSMulRegular D r :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h0)
    have hnz : algebraMap R D r ∈ nonZeroDivisors D := by
      rw [mem_nonZeroDivisors_iff_left]
      intro x hx
      apply hreg
      simp only [smul_zero]
      rw [Algebra.smul_def]; exact hx
    have hmem : algebraMap R D r ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact hr
    exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP) hmem hnz
  haveI : FaithfulSMul R (D ⧸ P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  haveI : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective R K)
  haveI : Algebra.IsAlgebraic R (D ⧸ P) :=
    ⟨fun x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (Algebra.IsAlgebraic.isAlgebraic (R := R) y).algHom (Ideal.Quotient.mkₐ R P)⟩
  haveI : Module.IsTorsionFree R (D ⧸ P) := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  haveI : Module.IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective R K)
  let f : D ⧸ P →ₐ[R] K := IsAlgClosed.lift
  refine ⟨f, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra h0
  obtain ⟨y, r, hr, hy⟩ : ∃ y : D ⧸ P, ∃ r : R, r ≠ 0 ∧ x * y = algebraMap R _ r := by
    obtain ⟨r, hr, y, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) x).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h0)
    exact ⟨y, r, hr, hy.symm⟩
  have := congrArg f hy
  rw [map_mul, hx, zero_mul, AlgHom.commutes] at this
  exact hr (IsFractionRing.injective R K (by rw [← this, map_zero]))
end GlobalTheory.Div
