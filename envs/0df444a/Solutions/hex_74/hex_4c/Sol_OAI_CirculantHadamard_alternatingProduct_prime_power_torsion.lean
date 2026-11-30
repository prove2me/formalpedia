-- Prove2me | solution 1 for OAI.CirculantHadamard.alternatingProduct_prime_power_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T12:12:23.292773+00:00
-- url     : https://prove2.me/submissions/84087a59-86b1-452b-804b-b0e7dbfe67d5

-- Generated from openai/math@1581d4c lean/OAI/LinearAlgebra/CirculantHadamard/AlternatingTorsion.lean:L61-L95
-- (upload_full_project.md Phase 4): solution for node OAI.CirculantHadamard.alternatingProduct_prime_power_torsion. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_ba.hex_8a.Def_CirculantHadamard
import Definitions.hex_05.hex_b1.Def_OAI_LinearAlgebra_CirculantHadamard_Basic
import Definitions.hex_2b.hex_35.Def_OAI_LinearAlgebra_CirculantHadamard_Witnesses
import Definitions.hex_d4.hex_29.Def_OAI_LinearAlgebra_CirculantHadamard_MatrixBridge
import Definitions.hex_ef.hex_0d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicRing
import Definitions.hex_1d.hex_30.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicNorm
import Definitions.hex_c9.hex_96.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjection
import Definitions.hex_bd.hex_87.Def_OAI_LinearAlgebra_CirculantHadamard_LocalDVR
import Definitions.hex_9a.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_IntegerTwoLocal
import Definitions.hex_41.hex_e2.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluation
import Definitions.hex_62.hex_51.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicPolynomial
import Definitions.hex_8b.hex_3c.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedConjugation
import Definitions.hex_16.hex_50.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicIntegerEvaluation
import Definitions.hex_50.hex_53.Def_OAI_LinearAlgebra_CirculantHadamard_DyadicRemainder
import Definitions.hex_b8.hex_11.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedEisenstein
import Definitions.hex_9c.hex_b3.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedLocal
import Definitions.hex_ea.hex_84.Def_OAI_LinearAlgebra_CirculantHadamard_OrderHalving
import Definitions.hex_7b.hex_37.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryBlocks
import Definitions.hex_ed.hex_7f.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryCoefficients
import Definitions.hex_01.hex_5e.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicRings
import Definitions.hex_79.hex_77.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeComponents
import Definitions.hex_e9.hex_ea.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeCharacterEvaluations
import Definitions.hex_4e.hex_6c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryEvaluation
import Definitions.hex_a1.hex_f9.Def_OAI_LinearAlgebra_CirculantHadamard_LocalizationMaps
import Definitions.hex_7e.hex_a2.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalization
import Definitions.hex_0f.hex_b0.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalRing
import Definitions.hex_c4.hex_c9.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingProducts
import Definitions.hex_0a.hex_6a.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryProductTransport
import Definitions.hex_fc.hex_46.Def_OAI_LinearAlgebra_CirculantHadamard_FirstOrderResidue
import Definitions.hex_53.hex_b8.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryResidue
import Definitions.hex_4c.hex_6c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalFamily
import Definitions.hex_38.hex_0b.Def_OAI_LinearAlgebra_CirculantHadamard_ResidueOneAssociation
import Definitions.hex_dc.hex_ec.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicLocalBase
import Definitions.hex_4a.hex_01.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicAwayLocal
import Definitions.hex_3a.hex_09.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjectionPolynomial
import Definitions.hex_d2.hex_2d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluationAt
import Definitions.hex_55.hex_83.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicProjection
import Definitions.hex_4f.hex_40.Def_OAI_LinearAlgebra_CirculantHadamard_LocalComparison
import Definitions.hex_7b.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_CoefficientEvaluation
import Definitions.hex_cb.hex_10.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingLocalization
import Definitions.hex_00.hex_cb.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicAdjoin
import Definitions.hex_a0.hex_ca.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingTorsion
import Theorems.hex_ca.hex_6e.Thm_OAI_CirculantHadamard_AlternatingLocalization_actual_local_character_association
import Theorems.hex_a0.hex_a5.Thm_OAI_CirculantHadamard_AlternatingLocalization_exists_unit_of_edges
import Theorems.hex_a2.hex_bc.Thm_OAI_CirculantHadamard_CyclotomicLocalBase_maximalIdeal_eq_span
import Theorems.hex_27.hex_a7.Thm_OAI_CirculantHadamard_CyclotomicRings_prime_not_dvd_awayOrder
import Theorems.hex_a6.hex_94.Thm_OAI_CirculantHadamard_exists_integral_alternating_root_of_unity

-- ---- from OAI.LinearAlgebra.CirculantHadamard.CyclotomicRings ----
namespace OAI

/-!
# The concrete coefficient rings for the prime comparisons

The chosen roots and all coefficient rings live in `ℂ`. The away ring is
proved to be generated by one actual primitive root of order prime to the
omitted prime. No equality of root-generated rings is an input hypothesis.
-/

noncomputable section

namespace CirculantHadamard.CyclotomicRings

open scoped BigOperators

theorem I_isPrimitiveRoot : IsPrimitiveRoot Complex.I 4 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by norm_num) Complex.I_pow_four
  intro j hj0 hj4
  interval_cases j <;>
    norm_num [pow_one, Complex.I_sq, Complex.I_pow_three, Complex.ext_iff]

private theorem primitive_mul {z w : ℂ} {m n : ℕ}
    (hz : IsPrimitiveRoot z m) (hw : IsPrimitiveRoot w n) (hcop : m.Coprime n) :
    IsPrimitiveRoot (z * w) (m * n) := by
  have horder := (Commute.all z w).orderOf_mul_eq_mul_orderOf_of_coprime
    (by simpa only [← hz.eq_orderOf, ← hw.eq_orderOf] using hcop)
  rw [← hz.eq_orderOf, ← hw.eq_orderOf] at horder
  rw [← horder]
  exact IsPrimitiveRoot.orderOf _

theorem prime_roots_prod_primitive (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    IsPrimitiveRoot (∏ p ∈ s, rho p) (∏ p ∈ s, p) := by
  classical
  revert hs
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert p s hp ih =>
      intro hs
      have hpp := hs p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      apply primitive_mul (rho_isPrimitiveRoot p hpp.ne_zero) (ih hsp)
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes hpp (hsp q hq)).mpr
      intro heq
      exact hp (heq.symm ▸ hq)

theorem etaOf_isPrimitiveRoot (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hodd : ∀ p ∈ s, Odd p) :
    IsPrimitiveRoot (etaOf s) (orderOfSet s) := by
  apply primitive_mul I_isPrimitiveRoot (prime_roots_prod_primitive s hs)
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  simpa using ((hodd p hp).coprime_two_left.pow_left 2)

theorem orderOfSet_pos (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < orderOfSet s :=
  Nat.mul_pos (by decide) (Finset.prod_pos (fun p hp => (hs p hp).pos))

theorem rootRing_eq_singleton (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hodd : ∀ p ∈ s, Odd p) :
    rootRing s = Algebra.adjoin ℤ ({etaOf s} : Set ℂ) := by
  classical
  have hη := etaOf_isPrimitiveRoot s hs hodd
  let : NeZero (orderOfSet s) := ⟨(orderOfSet_pos s hs).ne'⟩
  have hηmem : etaOf s ∈ rootRing s :=
    (rootRing s).mul_mem (I_mem_rootRing s)
      ((rootRing s).prod_mem (fun q hq => rho_mem_rootRing s q hq))
  have hpower {z : ℂ} (hz : z ^ orderOfSet s = 1) :
      z ∈ Algebra.adjoin ℤ ({etaOf s} : Set ℂ) := by
    obtain ⟨j, _, hj⟩ := hη.eq_pow_of_pow_eq_one hz
    rw [← hj]
    exact (Algebra.adjoin ℤ ({etaOf s} : Set ℂ)).pow_mem
      (Algebra.subset_adjoin (by simp)) j
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro z (hI | ⟨q, hq, rfl⟩)
    · rcases hI with rfl
      apply hpower
      exact (I_isPrimitiveRoot.pow_eq_one_iff_dvd _).mpr (dvd_mul_right 4 _)
    · apply hpower
      apply ((rho_isPrimitiveRoot q (hs q hq).ne_zero).pow_eq_one_iff_dvd _).mpr
      exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hq).trans (dvd_mul_left _ 4)
  · apply Algebra.adjoin_le
    simpa using hηmem

theorem eta_isPrimitiveRoot (u p : ℕ) (hu : Odd u) :
    IsPrimitiveRoot (eta u p) (awayOrder u p) := by
  apply etaOf_isPrimitiveRoot
  · intro q hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  · intro q hq
    exact hu.of_dvd_nat (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq))

theorem awayRing_eq_singleton (u p : ℕ) (hu : Odd u) :
    awayRing u p = Algebra.adjoin ℤ ({eta u p} : Set ℂ) := by
  apply rootRing_eq_singleton
  · intro q hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  · intro q hq
    exact hu.of_dvd_nat (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq))

end CirculantHadamard.CyclotomicRings

end

end OAI

-- ---- from OAI.LinearAlgebra.CirculantHadamard.PrimeComponents ----
namespace OAI

/-!
# Actual primary components of the cyclic group of order u²

The prime set is the literal finite set of prime factors of `u`. The exponent
of each component is `(u ^ 2).factorization p`, hence twice the exponent in u.
Factorization and coprimality supply the hypotheses of the finite Chinese
remainder theorem. Its coordinates are the canonical reduction maps.

The generator of each primary component is the inverse image of its unit
coordinate vector. Its additive order is proved to be the full prime power,
and the complementary integer factor of u² is proved prime to p.
-/

noncomputable section

namespace CirculantHadamard.PrimeComponents

open scoped BigOperators

theorem order_dvd_square (u p : ℕ) : order u p ∣ u ^ 2 :=
  Nat.ordProj_dvd (u ^ 2) p

theorem order_mul_cofactor (u p : ℕ) : order u p * cofactor u p = u ^ 2 := by
  exact Nat.mul_div_cancel' (order_dvd_square u p)

theorem cofactor_coprime {u p : ℕ} (hu : 0 < u) (hp : p ∈ primes u) :
    Nat.Coprime p (cofactor u p) :=
  Nat.coprime_ordCompl (prime_of_mem hp) (pow_ne_zero 2 hu.ne')

end CirculantHadamard.PrimeComponents

end

end OAI

-- ---- from OAI.LinearAlgebra.CirculantHadamard.PrimeCharacterEvaluations ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

universe uR uS uT uA

/-!
# Actual prime-component character evaluations

The partial-evaluation homomorphism retains one cyclic coordinate and evaluates
the others. Its multiplication and subsequent evaluation laws follow from its
construction, rather than assumptions attached to the factors of a norm equation.
-/

noncomputable section

namespace CirculantHadamard.PrimeCharacterEvaluations

open scoped BigOperators
open CyclicRing

section WeightedProjection

variable {R : Type uR} {S : Type uS} {T : Type uT} [Semiring R] [CommSemiring S] [CommSemiring T]
variable {n m : ℕ}

/-- Norm preservation is a consequence of the constructed ring homomorphism.
In particular it does not require the residual group algebra to be a domain. -/
theorem weightedProjection_product (φ : R →+* S) (f : ZMod n →+ ZMod m)
    (χ : Multiplicative (ZMod n) →* S) (x y : Elem R n) (r : R)
    (hxy : x * y = scalar n r) :
    weightedProjection φ f χ x * weightedProjection φ f χ y = scalar m (φ r) := by
  rw [← map_mul, hxy, weightedProjection_scalar]

end WeightedProjection

open PrimeComponents CyclotomicRings

section RootCharacters
variable {A : Type uA} [CommMonoid A]

end RootCharacters

theorem partialEvaluation_product (u : ℕ) (hu : 0 < u) (p : PrimeIndex u)
    (S : Finset (PrimeIndex u)) (x y : Elem GaussianRing (u ^ 2))
    (hxy : x * y = scalar (u ^ 2) ((u ^ 2 : ℕ) : GaussianRing)) :
    partialEvaluation u hu p S x * partialEvaluation u hu p S y =
      scalar (order u p.val) ((u ^ 2 : ℕ) : awayRing u p.val) := by
  unfold partialEvaluation
  simpa only [map_natCast] using weightedProjection_product
    (gaussianToAway u p.val).toRingHom (coordinate u hu p) (awayCharacter u hu p S)
    x y ((u ^ 2 : ℕ) : GaussianRing) hxy

theorem subsetEvaluation_ne_zero (u : ℕ) [NeZero (u ^ 2)] (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (x : Elem GaussianRing (u ^ 2))
    (hx : x * ringStar x = scalar (u ^ 2) ((u ^ 2 : ℕ) : GaussianRing)) :
    subsetEvaluation u hu S x ≠ 0 := by
  intro h
  have hn := subsetEvaluation_norm u hu S x hx
  rw [h, zero_mul] at hn
  exact (Nat.cast_ne_zero.mpr (pow_ne_zero 2 hu.ne')) hn.symm

end CirculantHadamard.PrimeCharacterEvaluations

end

end OAI

-- ---- from OAI.LinearAlgebra.CirculantHadamard.LocalizationMaps ----
namespace OAI

universe uA uB

/-!
# Maps between coefficient localizations and maximal ideals over primes

The localization map uses the actual contraction of the target prime ideal.
Its denominator condition follows from the definition of contraction; no
integrality is needed for this map. Integrality is used separately to prove
maximality of contractions and existence of maximal ideals over rational primes.
-/

namespace CirculantHadamard

section LocalizationMap

variable {A : Type uA} {B : Type uB} [CommRing A] [CommRing B]

/-- Integral coefficient extensions preserve maximality on contraction. -/
theorem maximal_comap_of_integral (f : A →+* B) (hf : f.IsIntegral)
    (m : Ideal B) [m.IsMaximal] : (m.comap f).IsMaximal :=
  Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f hf m

end LocalizationMap

end CirculantHadamard

end OAI

-- ---- from OAI.LinearAlgebra.CirculantHadamard.ResidueTorsion ----
namespace OAI

universe uR uK

/-!
# Torsion in the kernel of a residue map

The geometric-sum argument works for any ring homomorphism from a domain
to a field of characteristic `p`. In a local-ring application the map is
the residue homomorphism; the domain itself need not have characteristic `p`.
-/

namespace CirculantHadamard

open scoped BigOperators

variable {R : Type uR} {K : Type uK} [CommRing R] [IsDomain R] [Field K]

/-- A root whose image is one is trivial if one of its torsion exponents
is not divisible by the target characteristic. -/
theorem eq_one_of_residue_one_of_not_dvd {p m : ℕ} [CharP K p]
    (f : R →+* K) (z : R) (hmap : f z = 1) (hpow : z ^ m = 1)
    (hm : ¬ p ∣ m) : z = 1 := by
  by_contra hne
  have hprod : (∑ i ∈ Finset.range m, z ^ i) * (z - 1) = 0 := by
    rw [geom_sum_mul, hpow, sub_self]
  have hsum : (∑ i ∈ Finset.range m, z ^ i) = 0 :=
    (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne)
  have hcast : (m : K) = 0 := by
    have h := congrArg f hsum
    simpa only [map_sum, map_pow, hmap, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, map_zero] using h
  exact hm ((CharP.cast_eq_zero_iff K p m).mp hcast)

theorem exists_prime_power_of_residue_one {p : ℕ} [CharP K p]
    (f : R →+* K) (z : R) (hp : p.Prime) (hmap : f z = 1)
    (hfinite : ∃ N : ℕ, 0 < N ∧ z ^ N = 1) :
    ∃ a : ℕ, z ^ (p ^ a) = 1 := by
  obtain ⟨N, hN, hpow⟩ := hfinite
  obtain ⟨a, m, hm, hNm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hN.ne' p hp.ne_one
  refine ⟨a, eq_one_of_residue_one_of_not_dvd f (z ^ (p ^ a)) ?_ ?_ hm⟩
  · rw [map_pow, hmap, one_pow]
  · rw [← pow_mul, ← hNm]
    exact hpow

end CirculantHadamard

end OAI

-- ---- from OAI.LinearAlgebra.CirculantHadamard.CyclotomicAwayLocal ----
namespace OAI

universe uR uS

/-!
# The actual away coefficient localization

The prime ideal is the contraction of a maximal ideal of the actual global
root ring. Its maximality follows from integrality of the coefficient
inclusion, and the single-generator theorem identifies its localization
with the unramified cyclotomic construction.
-/

noncomputable section

namespace CirculantHadamard.CyclotomicAwayLocal

open CyclotomicRings IsLocalRing

/-- Integrality follows from the genuine finite integer module structure of
the global root ring, through the coefficient inclusion. -/
theorem awayInclusion_isIntegral (u p : ℕ) :
    (awayInclusion u p).toRingHom.IsIntegral := by
  apply RingHom.IsIntegral.tower_top (algebraMap ℤ (awayRing u p))
    (awayInclusion u p).toRingHom
  rw [show (awayInclusion u p).toRingHom.comp (algebraMap ℤ (awayRing u p)) =
    algebraMap ℤ (B u) from Subsingleton.elim _ _]
  exact Algebra.IsIntegral.isIntegral

theorem awayMaximal (u p : ℕ) (m : Ideal (B u)) [m.IsMaximal] :
    (awayPrime u p m).IsMaximal :=
  maximal_comap_of_integral (awayInclusion u p).toRingHom
    (awayInclusion_isIntegral u p) m

private theorem natCast_mem_comap_of_mem {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
    (f : R →+* S) (m : Ideal S) (p : ℕ) (h : (p : S) ∈ m) :
    (p : R) ∈ m.comap f := by
  change f (p : R) ∈ m
  simpa only [map_natCast] using h

theorem prime_mem_awayPrime (u p : ℕ) (m : Ideal (B u))
    (hpm : (p : B u) ∈ m) : (p : awayRing u p) ∈ awayPrime u p m :=
  natCast_mem_comap_of_mem (awayInclusion u p).toRingHom m p hpm

private theorem maximalIdeal_eq_span_of_eq (S : Subalgebra ℤ ℂ) {z : ℂ} {L p : ℕ}
    (hS : S = CyclotomicLocalBase.Order z) (hz : IsPrimitiveRoot z L)
    (hp : p.Prime) (hpL : ¬ p ∣ L) (m : Ideal S) [m.IsMaximal]
    (hpm : (p : S) ∈ m) :
    maximalIdeal (Localization.AtPrime m) = Ideal.span {(p : Localization.AtPrime m)} := by
  subst S
  exact CyclotomicLocalBase.maximalIdeal_eq_span hz hp hpL m hpm

/-- The maximal ideal of the exact contracted localization is generated by
the rational prime; no ring-property premise is assumed. -/
theorem awayLocal_maximalIdeal_eq_span (u p : ℕ) (hu : Odd u)
    (hp : p ∈ u.primeFactors) (m : Ideal (B u)) [m.IsMaximal]
    (hpm : (p : B u) ∈ m) :
    maximalIdeal (AwayLocal u p m) = Ideal.span {(p : AwayLocal u p m)} := by
  let := awayMaximal u p m
  exact maximalIdeal_eq_span_of_eq (awayRing u p) (awayRing_eq_singleton u p hu)
    (eta_isPrimitiveRoot u p hu) (Nat.prime_of_mem_primeFactors hp)
    (prime_not_dvd_awayOrder u p hu hp) (awayPrime u p m)
    (prime_mem_awayPrime u p m hpm)

theorem awayLocal_prime_ne_zero (u p : ℕ) (hp : p ∈ u.primeFactors)
    (m : Ideal (B u)) [m.IsPrime] : (p : AwayLocal u p m) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem awayLocal_isDiscreteValuationRing (u p : ℕ) (hu : Odd u)
    (hp : p ∈ u.primeFactors) (m : Ideal (B u)) [m.IsMaximal]
    (hpm : (p : B u) ∈ m) : IsDiscreteValuationRing (AwayLocal u p m) :=
  LocalDVR.isDiscreteValuationRing_of_maximalIdeal_eq_span
    (awayLocal_prime_ne_zero u p hp m)
    (awayLocal_maximalIdeal_eq_span u p hu hp m hpm)

end CirculantHadamard.CyclotomicAwayLocal

end

end OAI

-- ---- from OAI.LinearAlgebra.CirculantHadamard.AlternatingLocalization ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

universe uR uK uAZero uS uL uI uk

/-!
# Local representatives of the fixed alternating product

All local rings are actual localizations at maximal ideals. Their maps
into the common fraction field are canonical. The adjoined-root comparison
map is constructed from the actual base-ring inclusion and cyclotomic relation.
Membership in every maximal localization implies membership in the base ring.
-/

noncomputable section

namespace CirculantHadamard.AlternatingLocalization

open scoped BigOperators

theorem toFraction_injective {R : Type uR} [CommRing R] [IsDomain R]
    (K : Type uK) [Field K] [Algebra R K] [IsFractionRing R K]
    (m : MaximalSpectrum R) : Function.Injective (toFraction K m) := by
  apply IsLocalization.injective_of_map_algebraMap_zero
    (M := m.asIdeal.primeCompl) (AtMaximal R m) (toFraction K m).toRingHom
  intro a ha
  change toFraction K m (algebraMap R (AtMaximal R m) a) = 0 at ha
  rw [AlgHom.commutes] at ha
  have ha0 : a = 0 := IsFractionRing.injective R K (by simpa only [map_zero] using ha)
  rw [ha0, map_zero]

/-- The integral representative and a local representative of the same fixed
fraction agree under the actual coefficient localization map. -/
theorem local_representative_eq {R : Type uR} [CommRing R] [IsDomain R]
    (K : Type uK) [Field K] [Algebra R K] [IsFractionRing R K]
    (m : MaximalSpectrum R) (b : R) (v : AtMaximal R m)
    (h : algebraMap R K b = toFraction K m v) :
    algebraMap R (AtMaximal R m) b = v := by
  apply toFraction_injective K m
  simpa only [AlgHom.commutes] using h

section ActualComparisonMap

variable {A₀ : Type uAZero} {R : Type uR} [CommRing A₀] [CommRing R]

/-- Residue characteristic is derived from membership of the rational prime,
not assumed as an independent property of the chosen maximal ideal. -/
theorem residue_charP (m : MaximalSpectrum R) (p : ℕ) (hp : p.Prime)
    (hpm : (p : R) ∈ m.asIdeal) :
    CharP (IsLocalRing.ResidueField (AtMaximal R m)) p := by
  let k := IsLocalRing.ResidueField (AtMaximal R m)
  have hpzero : (p : k) = 0 := by
    have hm : algebraMap R (AtMaximal R m) (p : R) ∈
        IsLocalRing.maximalIdeal (AtMaximal R m) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (AtMaximal R m) m.asIdeal _).mpr hpm
    simpa only [map_natCast] using (IsLocalRing.residue_eq_zero_iff _).mpr hm
  exact (CharP.charP_iff_prime_eq_zero hp).mpr hpzero

end ActualComparisonMap

/-- The local association is converted to the actual fraction-field quotient
only after the augmentation image is known to be nonzero. -/
theorem local_edge_of_associated {R : Type uR} {K : Type uK} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (m : MaximalSpectrum R)
    (a b : R) (hb : algebraMap R K b ≠ 0)
    (h : LocalComparison.ResidueOneAssociated (IsLocalRing.residue (AtMaximal R m))
      (algebraMap R (AtMaximal R m) a) (algebraMap R (AtMaximal R m) b)) :
    ∃ v : (AtMaximal R m)ˣ,
      toFraction K m (v : AtMaximal R m) = algebraMap R K a / algebraMap R K b ∧
      IsLocalRing.residue (AtMaximal R m) (v : AtMaximal R m) = 1 := by
  obtain ⟨v, hv, hres⟩ := h
  refine ⟨v, ?_, hres⟩
  apply (eq_div_iff hb).mpr
  have hmap := congrArg (toFraction K m) hv
  simpa only [map_mul, AlgHom.commutes] using hmap.symm

section AlternatingUnits

variable {I : Type uI} {R : Type uR} {K : Type uK} {k : Type uk} [DecidableEq I] [CommRing R] [Field K] [Field k]

end AlternatingUnits

section MaximalCover

variable {I : Type uI} {R : Type uR} {K : Type uK} [DecidableEq I] [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

end MaximalCover

section ConcreteComparison

open CyclicRing

/-- Bezout makes the complementary integer factor a unit in the actual
localization at any prime containing `p`. -/
theorem coprime_natCast_isUnit {R : Type uR} [CommRing R]
    (I : Ideal R) [I.IsPrime] (p c : ℕ) (hpc : Nat.Coprime p c)
    (hpI : (p : R) ∈ I) : IsUnit (c : Localization.AtPrime I) := by
  have hcI : (c : R) ∉ I := by
    intro hc
    obtain ⟨a, b, hab⟩ := hpc.cast (R := R)
    have hone : (1 : R) ∈ I := by
      rw [← hab]
      exact I.add_mem (I.mul_mem_left a hpI) (I.mul_mem_left b hc)
    exact (inferInstance : I.IsPrime).ne_top (I.eq_top_iff_one.mpr hone)
  simpa only [map_natCast] using
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime I) I (c : R)).mpr hcI

variable {A₀ : Type uAZero} {R : Type uR} [CommRing A₀] [CommRing R]

end ConcreteComparison

section ActualAlternatingProduct

open CyclotomicRings PrimeComponents PrimeCharacterEvaluations CyclicRing

/-- The selected element of B satisfies the actual cyclotomic relation. -/
theorem rhoB_cyclotomic_root (u : ℕ) (p : PrimeIndex u) :
    (Polynomial.cyclotomic p.val (B u)).eval (rhoB u p) = 0 := by
  have hp := prime_of_mem p.property
  apply Subtype.val_injective
  change (B u).val ((Polynomial.cyclotomic p.val (B u)).eval (rhoB u p)) =
    (B u).val (0 : B u)
  rw [map_zero]
  change (B u).val.toRingHom
    ((Polynomial.cyclotomic p.val (B u)).eval (rhoB u p)) = 0
  rw [← Polynomial.cyclotomic.eval_apply]
  exact (rho_isPrimitiveRoot p.val hp.ne_zero).isRoot_cyclotomic hp.pos

theorem subset_evaluations_local_associated (u : ℕ) [NeZero (u ^ 2)]
    (hu : 0 < u) (huodd : Odd u)
    (x : Elem GaussianRing (u ^ 2))
    (hx : x * ringStar x = scalar (u ^ 2) ((u ^ 2 : ℕ) : GaussianRing))
    (p : PrimeIndex u) (m : MaximalSpectrum (B u))
    (hpm : (p.val : B u) ∈ m.asIdeal)
    (S : Finset (PrimeIndex u)) (hpS : p ∉ S) :
    LocalComparison.ResidueOneAssociated (IsLocalRing.residue (AtMaximal (B u) m))
      (algebraMap (B u) (AtMaximal (B u) m) (subsetEvaluation u hu (insert p S) x))
      (algebraMap (B u) (AtMaximal (B u) m) (subsetEvaluation u hu S x)) := by
  let f := (awayInclusion u p.val).toRingHom
  let A := AtComap f m
  let : NeZero p.val := ⟨(prime_of_mem p.property).ne_zero⟩
  let : CharZero A := CyclotomicAwayLocal.awayLocal_charZero u p.val m.asIdeal
  let : IsDiscreteValuationRing A :=
    CyclotomicAwayLocal.awayLocal_isDiscreteValuationRing u p.val huodd p.property m.asIdeal hpm
  have hmax : IsLocalRing.maximalIdeal A = Ideal.span {(p.val : A)} :=
    CyclotomicAwayLocal.awayLocal_maximalIdeal_eq_span u p.val huodd p.property m.asIdeal hpm
  let e := exponent u p.val - 1
  have he : exponent u p.val = e + 1 := by
    dsimp [e]
    have hpos := exponent_pos hu p.property
    omega
  have hn : order u p.val = p.val ^ (e + 1) := by rw [order, he]
  have hc : IsUnit (cofactor u p.val : A) :=
    coprime_natCast_isUnit (m.asIdeal.comap f) p.val (cofactor u p.val)
      (cofactor_coprime hu p.property)
      (CyclotomicAwayLocal.prime_mem_awayPrime u p.val m.asIdeal hpm)
  let F := partialEvaluation u hu p S x
  let K := partialEvaluation u hu p S (ringStar x)
  have hnum : u ^ 2 = p.val ^ (e + 1) * cofactor u p.val := by
    rw [← hn]
    exact (order_mul_cofactor u p.val).symm
  have hFK : F * K = scalar (order u p.val)
      ((p.val : awayRing u p.val) ^ (e + 1) * (cofactor u p.val : awayRing u p.val)) := by
    dsimp [F, K]
    rw [partialEvaluation_product u hu p S x (ringStar x) hx]
    apply congrArg (scalar (order u p.val))
    exact_mod_cast hnum
  have h := actual_local_character_association f m p.val (prime_of_mem p.property)
    hpm hmax (rhoB u p) (rhoB_pow u p) (rhoB_cyclotomic_root u p)
    (order u p.val) e (cofactor u p.val) hn
    (root_order_pow u hu p (rhoB u p) (rhoB_pow u p)) hc F K hFK
  change LocalComparison.ResidueOneAssociated _
    (algebraMap (B u) (AtMaximal (B u) m) (partialAtRoot u hu p F))
    (algebraMap (B u) (AtMaximal (B u) m) (partialAtOne u p F)) at h
  simpa only [F, partialEvaluation_at_root_apply,
    partialEvaluation_at_one_apply u hu p S hpS x] using h

/-- The denominator is nonzero because it is an actual evaluated norm factor. -/
theorem exists_local_edge_unit (u : ℕ) [NeZero (u ^ 2)]
    (hu : 0 < u) (huodd : Odd u)
    (x : Elem GaussianRing (u ^ 2))
    (hx : x * ringStar x = scalar (u ^ 2) ((u ^ 2 : ℕ) : GaussianRing))
    (p : PrimeIndex u) (m : MaximalSpectrum (B u))
    (hpm : (p.val : B u) ∈ m.asIdeal)
    (S : Finset (PrimeIndex u)) (hpS : p ∉ S) :
    ∃ v : (AtMaximal (B u) m)ˣ,
      toFraction (FractionRing (B u)) m (v : AtMaximal (B u) m) =
        algebraMap (B u) (FractionRing (B u)) (subsetEvaluation u hu (insert p S) x) /
          algebraMap (B u) (FractionRing (B u)) (subsetEvaluation u hu S x) ∧
      IsLocalRing.residue (AtMaximal (B u) m) (v : AtMaximal (B u) m) = 1 := by
  apply local_edge_of_associated m _ _
  · intro hz
    apply subsetEvaluation_ne_zero u hu S x hx
    apply IsFractionRing.injective (B u) (FractionRing (B u))
    simpa only [map_zero] using hz
  · exact subset_evaluations_local_associated u hu huodd x hx p m hpm S hpS

/-- At every maximal ideal over p, the one fixed global alternating product
is the image of a unit with residue one. No edge comparison is an input. -/
theorem exists_local_unit_alternatingProduct (u : ℕ) [NeZero (u ^ 2)]
    (hu : 0 < u) (huodd : Odd u)
    (x : Elem GaussianRing (u ^ 2))
    (hx : x * ringStar x = scalar (u ^ 2) ((u ^ 2 : ℕ) : GaussianRing))
    (p : PrimeIndex u) (m : MaximalSpectrum (B u))
    (hpm : (p.val : B u) ∈ m.asIdeal) :
    ∃ v : (AtMaximal (B u) m)ˣ,
      toFraction (FractionRing (B u)) m (v : AtMaximal (B u) m) =
        alternatingProduct (Finset.univ : Finset (PrimeIndex u))
          (fun S => algebraMap (B u) (FractionRing (B u)) (subsetEvaluation u hu S x)) ∧
      IsLocalRing.residue (AtMaximal (B u) m) (v : AtMaximal (B u) m) = 1 := by
  classical
  apply exists_unit_of_edges (toFraction (FractionRing (B u)) m).toRingHom
    (IsLocalRing.residue (AtMaximal (B u) m)) Finset.univ p (Finset.mem_univ p)
  intro S hS
  have hpS : p ∉ S := fun hp =>
    (Finset.mem_erase.mp ((Finset.mem_powerset.mp hS) hp)).1 rfl
  exact exists_local_edge_unit u hu huodd x hx p m hpm S hpS

end ActualAlternatingProduct

end CirculantHadamard.AlternatingLocalization

end

end OAI

-- ---- from OAI.LinearAlgebra.CirculantHadamard.AlternatingTorsion ----
namespace OAI

/-!
# The actual alternating character product has odd torsion

The index is the full set of prime divisors of u. The local comparison and
all-maximal-ideal argument are applied to the actual partial evaluations of
the given constant-norm group-ring element. No edge-comparison, integrality,
complex-norm, or torsion conclusion is assumed.
-/

noncomputable section

namespace CirculantHadamard

open CyclotomicRings PrimeComponents PrimeCharacterEvaluations
open AlternatingLocalization

/-- The same alternating product is killed by a power of every actual prime
dividing u. The maximal ideal and characteristic-p residue field are built
from the concrete integral coefficient ring. -/
theorem alternatingProduct_prime_power_torsion (u : ℕ) [NeZero (u ^ 2)]
    (hu : 1 < u) (huodd : Odd u) (x : CyclicRing.Elem GaussianRing (u ^ 2))
    (hx : x * CyclicRing.ringStar x =
      CyclicRing.scalar (u ^ 2) ((u ^ 2 : ℕ) : GaussianRing))
    (p : PrimeIndex u) :
    ∃ a : ℕ, (alternatingValue u (lt_trans Nat.zero_lt_one hu) x) ^ (p.val ^ a) = 1 := by
  classical
  let hu0 : 0 < u := lt_trans Nat.zero_lt_one hu
  obtain ⟨z, hz, hfinite⟩ := exists_integral_alternating_root_of_unity u hu huodd x hx
  have hp : p.val.Prime := prime_of_mem p.property
  obtain ⟨m, hm, _, hpm⟩ := exists_maximal_ideal_over_nat_prime_of_charZero (B u) hp
  let M : MaximalSpectrum (B u) := ⟨m, hm⟩
  let : Algebra (B u) (AtMaximal (B u) M) := B_local_algebra u M
  obtain ⟨v, hv, hvres⟩ :=
    exists_local_unit_alternatingProduct u hu0 huodd x hx p M hpm
  have hlocal : algebraMap (B u) (AtMaximal (B u) M) z =
      (v : AtMaximal (B u) M) :=
    local_representative_eq (FractionRing (B u)) M z v (hz.trans hv.symm)
  let : CharP (IsLocalRing.ResidueField (AtMaximal (B u) M)) p.val :=
    residue_charP M p.val hp hpm
  let f : B u →+* IsLocalRing.ResidueField (AtMaximal (B u) M) :=
    (IsLocalRing.residue (AtMaximal (B u) M)).comp
      (algebraMap (B u) (AtMaximal (B u) M))
  have hres : f z = 1 := by
    change IsLocalRing.residue (AtMaximal (B u) M)
      (algebraMap (B u) (AtMaximal (B u) M) z) = 1
    rw [hlocal]
    exact hvres
  obtain ⟨a, ha⟩ := exists_prime_power_of_residue_one f z hp hres hfinite
  refine ⟨a, ?_⟩
  have h := congrArg (algebraMap (B u) (FractionRing (B u))) ha
  simpa only [map_pow, map_one, hz] using h

end CirculantHadamard

end

end OAI

-- ---- platform node ----
open OAI OAI.CirculantHadamard
open CyclotomicRings PrimeComponents PrimeCharacterEvaluations
open AlternatingLocalization


theorem solution : type_of% @_root_.OAI.CirculantHadamard.alternatingProduct_prime_power_torsion := @_root_.OAI.CirculantHadamard.alternatingProduct_prime_power_torsion
