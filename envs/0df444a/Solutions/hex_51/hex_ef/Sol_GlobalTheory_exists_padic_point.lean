-- Prove2me | solution 1 for GlobalTheory.exists_padic_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:38:10.79235+00:00
-- url     : https://prove2.me/submissions/43a88f6f-40f9-4c04-bf51-b40c2e496e3a

import Mathlib
import Definitions.hex_57.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeEqBotOrMaximalIdealOfIsFieldAway
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Theorems.hex_da.hex_35.Thm_GlobalTheory_finite_quotient_of_finiteType_int
import Theorems.hex_b9.hex_29.Thm_GlobalTheory_exists_padicInt_algHom_comap_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing TensorProduct
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory
theorem _root_.solution {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.FiniteType ℤ A] (m : Ideal A) [m.IsMaximal] (hp : (p : A) ∈ m) {f : A} (hf : f ≠ 0) :
    ∃ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] K)
      (y : A →+* integralClosure ℤ_[p] K),
      (maximalIdeal (integralClosure ℤ_[p] K)).comap y = m ∧ y f ≠ 0 := by
  letI := Ideal.Quotient.field m
  haveI := finite_quotient_of_finiteType_int m
  haveI : CharP (A ⧸ m) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk m), Ideal.Quotient.eq_zero_iff_mem]; exact hp)
  letI : Algebra ℤ_[p] (A ⊗[ℤ] ℤ_[p]) := Algebra.TensorProduct.rightAlgebra
  haveI : IsNoetherianRing (ℤ_[p] ⊗[ℤ] A) := Algebra.FiniteType.isNoetherianRing ℤ_[p] _
  haveI : IsNoetherianRing (A ⊗[ℤ] ℤ_[p]) :=
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm ℤ ℤ_[p] A).toRingEquiv
  let ρ : A ⊗[ℤ] ℤ_[p] →ₐ[A] A ⧸ m := Algebra.TensorProduct.lift (Algebra.ofId A (A ⧸ m))
    ((ZMod.castHom (dvd_refl p) (A ⧸ m)).comp PadicInt.toZMod).toIntAlgHom
    fun _ _ => Commute.all _ _
  have hρ : Function.Surjective ρ := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨algebraMap A _ a, ρ.commutes a⟩
  let m' : Ideal (A ⊗[ℤ] ℤ_[p]) := RingHom.ker ρ
  haveI : m'.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ hρ
  haveI : Finite ((A ⊗[ℤ] ℤ_[p]) ⧸ m') :=
    Finite.of_equiv _ (Ideal.quotientKerAlgEquivOfSurjective hρ).symm.toEquiv
  have hmm : ∀ a : A, algebraMap A (A ⊗[ℤ] ℤ_[p]) a ∈ m' ↔ a ∈ m := fun a => by
    rw [RingHom.mem_ker, ρ.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem
  haveI : m'.LiesOver m := ⟨Ideal.ext fun a => (hmm a).symm⟩
  obtain ⟨q, hqm, hq, hq0⟩ := m'.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal A)) (q := m)
    bot_le
  obtain ⟨K, hK, y, hy, hyf⟩ := exists_padicInt_algHom_comap_eq (p := p) m'
    (by rw [← map_natCast (algebraMap A (A ⊗[ℤ] ℤ_[p])), hmm]; exact hp) hq hqm
    (f := algebraMap A _ f) (by
      rw [← map_natCast (algebraMap A (A ⊗[ℤ] ℤ_[p])), ← map_mul,
        ← Ideal.mem_of_liesOver q (⊥ : Ideal A), Ideal.mem_bot]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hf)
  refine ⟨K, hK, y.toRingHom.comp (algebraMap A _), ?_, hyf⟩
  ext a
  rw [← hmm, ← hy]
  rfl
end GlobalTheory
