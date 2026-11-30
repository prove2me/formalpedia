-- Prove2me | solution 1 for Nikodym.LowerBound.ringKrullDim_quotient_add_one_of_mem_minimalPrimes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:44:10.434932+00:00
-- url     : https://prove2.me/submissions/9847db22-4911-4a71-b883-1cef004af1bd

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_52.hex_1a.Thm_Nikodym_LowerBound_ringKrullDim_eq_of_isIntegral
import Theorems.hex_f6.hex_cb.Thm_Nikodym_LowerBound_ringKrullDim_mvPolynomial_fin_eq
import Theorems.hex_65.hex_4d.Thm_Nikodym_LowerBound_height_eq_of_isMaximal_mvPolynomial_fin
import Theorems.hex_9f.hex_d8.Thm_Nikodym_LowerBound_exists_mvPolynomial_algHom_injective_isIntegral
section
namespace Nikodym.LowerBound
open Ideal
section IntegralExtension
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
end IntegralExtension
section MvPolynomial
variable (K : Type*) [Field K]
end MvPolynomial
section AffineDomain
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
end AffineDomain
section Normalized
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] {s : ℕ}
  [Algebra (MvPolynomial (Fin s) K) A] [Algebra.IsIntegral (MvPolynomial (Fin s) K) A]
  [FaithfulSMul (MvPolynomial (Fin s) K) A] [IsNoetherianRing A]
include K in
/-- Blueprint A01 (5), auxiliary: over a fixed Noether normalization in `s` variables, a prime of
height one in `A` has quotient of dimension `s - 1`. -/
private theorem ringKrullDim_quotient_add_one_aux (P : Ideal A) [P.IsPrime] (hP : P.height = 1) :
    ringKrullDim (A ⧸ P) + 1 = s := by
  set S := MvPolynomial (Fin s) K
  set Q := P.under S with hQ
  haveI := Ideal.over_under (A := S) P
  have hQbot : Q ≠ ⊥ := Ideal.under_ne_bot S (Ideal.ne_bot_of_height_eq_one hP)
  have hQ1 : Q.height = 1 := by
    apply le_antisymm
    · have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown Q P
      rw [hP] at h
      exact h ▸ le_self_add
    · exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr
        (by rwa [Ne, Ideal.height_eq_zero_iff_eq_bot]))
  obtain ⟨p, hpQ, hp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (inferInstance : Q.IsPrime) hQbot
  have hQp : Q = Ideal.span {p} := Ideal.eq_span_singleton_of_height_eq_one hQ1 hpQ hp
  have h1 : ringKrullDim (A ⧸ P) = ringKrullDim (S ⧸ Q) := ringKrullDim_eq_of_isIntegral
  have h2 : ringKrullDim (S ⧸ Q) + 1 ≤ s := by
    rw [hQp, ← ringKrullDim_mvPolynomial_fin_eq K s]
    exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hp.ne_zero)
  have h3 : (s : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Q) + 1 := by
    obtain ⟨𝔫, h𝔫, hQ𝔫⟩ := Q.exists_le_maximal Ideal.IsPrime.ne_top'
    haveI := h𝔫
    have h := Ideal.height_le_ringKrullDim_quotient_add_one (p := 𝔫) (r := p) (hQ𝔫 hpQ)
    rwa [height_eq_of_isMaximal_mvPolynomial_fin K s 𝔫 h𝔫, WithBot.coe_natCast, ← hQp] at h
  rw [h1]
  exact le_antisymm h2 h3
end Normalized
section AffineDomain
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
end AffineDomain
section StrictInclusion
variable {R : Type*} [CommRing R]
end StrictInclusion
section PolynomialQuotient
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
end PolynomialQuotient
end Nikodym.LowerBound
end

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
include K
namespace Nikodym.LowerBound
theorem _root_.solution {f : A} (hf : f ≠ 0) {P : Ideal A}
    (hP : P ∈ (Ideal.span {f}).minimalPrimes) :
    ringKrullDim (A ⧸ P) + 1 = ringKrullDim A := by
  obtain ⟨s, g, hinj, hint, hs⟩ := exists_mvPolynomial_algHom_injective_isIntegral K A
  letI : Algebra (MvPolynomial (Fin s) K) A := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) K) A := ⟨hint⟩
  haveI : FaithfulSMul (MvPolynomial (Fin s) K) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  haveI : P.IsPrime := hP.1.1
  have hfP : f ∈ P := hP.1.2 (Ideal.mem_span_singleton_self f)
  have hPbot : P ≠ ⊥ := fun h ↦ hf ((Submodule.mem_bot A).mp (h ▸ hfP))
  have hP1 : P.height = 1 := by
    haveI : (Ideal.span {f}).IsPrincipal := ⟨⟨f, rfl⟩⟩
    apply le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP)
    exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr
      (by rwa [Ne, Ideal.height_eq_zero_iff_eq_bot]))
  rw [hs]
  exact ringKrullDim_quotient_add_one_aux K P hP1
end Nikodym.LowerBound
