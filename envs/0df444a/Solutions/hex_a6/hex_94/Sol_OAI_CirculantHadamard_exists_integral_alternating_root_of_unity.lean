-- Prove2me | solution 1 for OAI.CirculantHadamard.exists_integral_alternating_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T12:08:25.497727+00:00
-- url     : https://prove2.me/submissions/2874e637-4763-46a3-ae16-d4f15f34ba4b

-- Generated from openai/math@1581d4c lean/OAI/LinearAlgebra/CirculantHadamard/AlternatingTorsion.lean:L31-L59
-- (upload_full_project.md Phase 4): solution for node OAI.CirculantHadamard.exists_integral_alternating_root_of_unity. The node keeps its source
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
import Theorems.hex_b9.hex_a4.Thm_OAI_CirculantHadamard_AlternatingLocalization_exists_integral_alternatingProduct
import Theorems.hex_d1.hex_e3.Thm_OAI_CirculantHadamard_B_root_of_unity
import Theorems.hex_78.hex_5e.Thm_OAI_CirculantHadamard_card_even_subsets_eq_card_odd_subsets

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

private theorem map_star_of_pow_eq_one (S : Subalgebra ℤ ℂ) [StarRing S]
    (hstar : ∀ x : S, ((star x : S) : ℂ) = star (x : ℂ))
    (σ : S →+* ℂ) (x : S) (n : ℕ) (hn : n ≠ 0) (hx : (x : ℂ) ^ n = 1) :
    σ (star x) = star (σ x) := by
  have hxS : x ^ n = 1 := Subtype.ext hx
  have hsource : star x = x ^ (n - 1) := by
    apply Subtype.ext
    simpa only [hstar, Subalgebra.coe_pow] using star_eq_pow_pred_of_pow_eq_one hn hx
  have htarget : σ x ^ n = 1 := by rw [← map_pow, hxS, map_one]
  rw [hsource, map_pow, star_eq_pow_pred_of_pow_eq_one hn htarget]

private theorem map_star_adjoin (S : Set ℂ) [StarRing (Algebra.adjoin ℤ S)]
    (hstar : ∀ x : Algebra.adjoin ℤ S, ((star x : Algebra.adjoin ℤ S) : ℂ) = star (x : ℂ))
    (hS : ∀ z ∈ S, ∃ n : ℕ, n ≠ 0 ∧ z ^ n = 1)
    (σ : Algebra.adjoin ℤ S →+* ℂ) (x : Algebra.adjoin ℤ S) :
    σ (star x) = star (σ x) := by
  rcases x with ⟨x, hx⟩
  refine Algebra.adjoin_induction
    (p := fun z hz => σ (star (⟨z, hz⟩ : Algebra.adjoin ℤ S)) =
      star (σ (⟨z, hz⟩ : Algebra.adjoin ℤ S))) ?_ ?_ ?_ ?_ hx
  · intro z hz
    obtain ⟨n, hn, hzn⟩ := hS z hz
    exact map_star_of_pow_eq_one _ hstar σ ⟨z, Algebra.subset_adjoin hz⟩ n hn hzn
  · intro a
    change σ (star (a : Algebra.adjoin ℤ S)) = star (σ (a : Algebra.adjoin ℤ S))
    simp
  · intro z w hz hw hzp hwp
    change σ (star ((⟨z, hz⟩ : Algebra.adjoin ℤ S) + ⟨w, hw⟩)) =
      star (σ ((⟨z, hz⟩ : Algebra.adjoin ℤ S) + ⟨w, hw⟩))
    simpa only [star_add, map_add] using congrArg₂ (· + ·) hzp hwp
  · intro z w hz hw hzp hwp
    change σ (star ((⟨z, hz⟩ : Algebra.adjoin ℤ S) * ⟨w, hw⟩)) =
      star (σ ((⟨z, hz⟩ : Algebra.adjoin ℤ S) * ⟨w, hw⟩))
    simpa only [star_mul, map_mul] using congrArg₂ (· * ·) hwp hzp

/-- Every complex-valued ring map respects the actual conjugation. -/
theorem map_star_rootRing (s : Finset ℕ) (σ : rootRing s →+* ℂ) (x : rootRing s) :
    σ (star x) = star (σ x) := by
  apply @map_star_adjoin (({Complex.I} : Set ℂ) ∪ rho '' (s : Set ℕ))
    (rootRingStarRing s) (coe_star_rootRing s) ?_ σ x
  rintro z (hI | ⟨p, _, rfl⟩)
  · rcases hI with rfl
    exact ⟨4, by decide, Complex.I_pow_four⟩
  · exact rho_finite_order p

theorem map_star_B (u : ℕ) (σ : B u →+* ℂ) (x : B u) :
    σ (star x) = star (σ x) := map_star_rootRing _ σ x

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

theorem primes_nonempty {u : ℕ} (hu : 1 < u) : (primes u).Nonempty :=
  Nat.nonempty_primeFactors.mpr hu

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

end WeightedProjection

open PrimeComponents CyclotomicRings

section RootCharacters
variable {A : Type uA} [CommMonoid A]

end RootCharacters

theorem subsetEvaluation_ne_zero (u : ℕ) [NeZero (u ^ 2)] (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (x : Elem GaussianRing (u ^ 2))
    (hx : x * ringStar x = scalar (u ^ 2) ((u ^ 2 : ℕ) : GaussianRing)) :
    subsetEvaluation u hu S x ≠ 0 := by
  intro h
  have hn := subsetEvaluation_norm u hu S x hx
  rw [h, zero_mul] at hn
  exact (Nat.cast_ne_zero.mpr (pow_ne_zero 2 hu.ne')) hn.symm

/-- Every complex embedding has the required norm. Compatibility with conjugation
is derived from the actual adjoined roots in `map_star_B`. -/
theorem subsetEvaluation_map_norm (u : ℕ) [NeZero (u ^ 2)] (hu : 0 < u)
    (S : Finset (PrimeIndex u)) (x : Elem GaussianRing (u ^ 2))
    (hx : x * ringStar x = scalar (u ^ 2) ((u ^ 2 : ℕ) : GaussianRing))
    (σ : B u →+* ℂ) : ‖σ (subsetEvaluation u hu S x)‖ = (u : ℝ) := by
  have hn := congrArg (fun z : B u => ‖σ z‖) (subsetEvaluation_norm u hu S x hx)
  simp only [map_mul, map_star_B, norm_mul, norm_star, map_natCast] at hn
  rw [RCLike.norm_natCast, Nat.cast_pow] at hn
  nlinarith [norm_nonneg (σ (subsetEvaluation u hu S x)), (show (0 : ℝ) ≤ (u : ℝ) from Nat.cast_nonneg u)]

end CirculantHadamard.PrimeCharacterEvaluations

end

end OAI

-- ---- from OAI.LinearAlgebra.CirculantHadamard.AlternatingProducts ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
private theorem ite_eq_left.{u} {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t e : α} : (ite c t e) = t := @if_pos c h hc α t e
private theorem ite_eq_right.{u} {c : Prop} {h : Decidable c} (hc : ¬c) {α : Sort u} {t e : α} : (ite c t e) = e := @if_neg c h hc α t e

namespace OAI

universe uI uG uH

/-!
# Alternating products over literal finite subsets

The exponent is `(-1)^card S`. Pairing subsets along `p` follows from the
powerset decomposition, with the quotient orientation `x S / x (insert p S)`.

The definition and pairing are valid in a division commutative monoid, so they
apply both to actual field values and to units. Cancellation of a constant
family is stated in a commutative group. No local comparison, nonvanishing,
integrality, or torsion statement is assumed or inferred.
-/

namespace CirculantHadamard

open scoped BigOperators

variable {I : Type uI}

theorem subsetSign_of_even (S : Finset I) (h : Even S.card) : subsetSign S = 1 := by
  simpa only [subsetSign] using (h.neg_one_pow : (-1 : ℤ) ^ S.card = 1)

theorem subsetSign_of_odd (S : Finset I) (h : Odd S.card) : subsetSign S = -1 := by
  simpa only [subsetSign] using (h.neg_one_pow : (-1 : ℤ) ^ S.card = -1)

theorem map_evenSubsetProduct {G : Type uG} {H : Type uH} [CommMonoid G] [CommMonoid H]
    (f : G →* H) (t : Finset I) (x : Finset I → G) :
    f (evenSubsetProduct t x) = evenSubsetProduct t (fun S => f (x S)) := by
  simp only [evenSubsetProduct, map_prod]

theorem map_oddSubsetProduct {G : Type uG} {H : Type uH} [CommMonoid G] [CommMonoid H]
    (f : G →* H) (t : Finset I) (x : Finset I → G) :
    f (oddSubsetProduct t x) = oddSubsetProduct t (fun S => f (x S)) := by
  simp only [oddSubsetProduct, map_prod]

section DivisionCommMonoid

variable {G : Type uG} [DivisionCommMonoid G]

/-- Even subsets contribute the value itself; odd subsets contribute its inverse. -/
theorem alternatingProduct_eq_parity (t : Finset I) (x : Finset I → G) :
    alternatingProduct t x =
      ∏ S ∈ t.powerset, if Even S.card then x S else (x S)⁻¹ := by
  classical
  apply Finset.prod_congr rfl
  intro S _
  by_cases h : Even S.card
  · simp only [subsetSign_of_even S h, zpow_one, ite_eq_left h]
  · have ho : Odd S.card := Nat.not_even_iff_odd.mp h
    simp only [subsetSign_of_odd S ho, zpow_neg_one, ite_eq_right h]

/-- Collect the signed powers as a quotient of two ordinary products.
Both products themselves make sense before passing to a fraction field. -/
theorem alternatingProduct_eq_even_div_odd (t : Finset I) (x : Finset I → G) :
    alternatingProduct t x = evenSubsetProduct t x / oddSubsetProduct t x := by
  classical
  rw [alternatingProduct_eq_parity, evenSubsetProduct, oddSubsetProduct,
    Finset.prod_filter, Finset.prod_filter, div_eq_mul_inv,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro S _
  by_cases h : Even S.card
  · simp [h, Nat.not_odd_iff_even.mpr h]
  · simp [h, Nat.not_even_iff_odd.mp h]

end DivisionCommMonoid

section CommGroup

variable {G : Type uG} {H : Type uH} [CommGroup G] [DivisionCommMonoid H]

end CommGroup

section FiniteUniverse

variable [Fintype I] {G : Type uG} [DivisionCommMonoid G]

end FiniteUniverse

end CirculantHadamard

end OAI

-- ---- from OAI.LinearAlgebra.CirculantHadamard.AlternatingNorm ----
namespace OAI

universe uR uIota

/-!
# Complex norms after clearing an alternating-product denominator

The integral alternating product is related to its character values by a
polynomial identity in the coefficient ring. Applying an arbitrary complex
ring homomorphism to that identity is legitimate even before knowing that the
homomorphism extends to the fraction field. Equal numbers of numerator and
denominator factors, all of the same positive norm, then force norm one.
-/

namespace CirculantHadamard.AlternatingNorm

open scoped BigOperators

theorem norm_map_prod_of_const {R : Type uR} {ι : Type uIota} [CommRing R]
    (σ : R →+* ℂ) (x : ι → R) (s : Finset ι) (c : ℝ)
    (hx : ∀ i ∈ s, ‖σ (x i)‖ = c) :
    ‖σ (∏ i ∈ s, x i)‖ = c ^ s.card := by
  classical
  rw [map_prod, norm_prod]
  calc
    (∏ i ∈ s, ‖σ (x i)‖) = ∏ _i ∈ s, c := Finset.prod_congr rfl hx
    _ = c ^ s.card := by simp

/-- The numerator and denominator have equally many character factors.
Only a genuine cleared identity in `R` is required; there is no assumed norm
bound on `z`, no injectivity assumption on `σ`, and no fraction-field extension.
-/
theorem norm_eq_one_of_balanced_products {R : Type uR} {ι : Type uIota} [CommRing R]
    (σ : R →+* ℂ) (x : ι → R) (numerator denominator : Finset ι)
    (z : R) (c : ℝ) (hc : 0 < c)
    (hcard : numerator.card = denominator.card)
    (hnumerator : ∀ i ∈ numerator, ‖σ (x i)‖ = c)
    (hdenominator : ∀ i ∈ denominator, ‖σ (x i)‖ = c)
    (hclear : z * (∏ i ∈ denominator, x i) = ∏ i ∈ numerator, x i) :
    ‖σ z‖ = 1 := by
  have hmap := congrArg σ hclear
  rw [map_mul] at hmap
  have hnorm := congrArg norm hmap
  rw [norm_mul,
    norm_map_prod_of_const σ x denominator c hdenominator,
    norm_map_prod_of_const σ x numerator c hnumerator,
    hcard] at hnorm
  have hpositive : 0 < c ^ denominator.card := pow_pos hc _
  nlinarith

end CirculantHadamard.AlternatingNorm

end OAI

-- ---- from OAI.LinearAlgebra.CirculantHadamard.AlternatingField ----
namespace OAI

universe uI uK uR

/-!
# Clearing the actual alternating fraction

The field formula for an integral alternating product is first converted to
an identity in its coefficient ring. Arbitrary complex homomorphisms are then
applied to that identity, without extending them to the field of fractions.
The only nonvanishing inputs are the individual character values.
-/

namespace CirculantHadamard

open scoped BigOperators

theorem oddSubsetProduct_ne_zero {I : Type uI} {K : Type uK} [Field K]
    (t : Finset I) (x : Finset I → K)
    (hx : ∀ S ⊆ t, x S ≠ 0) : oddSubsetProduct t x ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro S hS
  exact hx S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)

/-- An equality in the fraction field genuinely clears to the coefficient
ring. The field embedding is used only to reflect this polynomial identity. -/
theorem cleared_alternatingProduct_identity {I : Type uI} {R : Type uR} {K : Type uK}
    [CommRing R] [Field K] (f : R →+* K) (hf : Function.Injective f)
    (t : Finset I) (x : Finset I → R) (z : R)
    (hx : ∀ S ⊆ t, f (x S) ≠ 0)
    (hz : f z = alternatingProduct t (fun S => f (x S))) :
    z * oddSubsetProduct t x = evenSubsetProduct t x := by
  have hodd : f (oddSubsetProduct t x) =
      oddSubsetProduct t (fun S => f (x S)) :=
    map_oddSubsetProduct f.toMonoidHom t x
  have heven : f (evenSubsetProduct t x) =
      evenSubsetProduct t (fun S => f (x S)) :=
    map_evenSubsetProduct f.toMonoidHom t x
  apply hf
  rw [map_mul, hodd, heven, hz, alternatingProduct_eq_even_div_odd]
  exact div_mul_cancel₀ _ (oddSubsetProduct_ne_zero t (fun S => f (x S)) hx)

/-- Once the actual alternating fraction belongs to the coefficient ring,
every complex homomorphism has modulus one if each character value has the
same positive modulus. Subset parity supplies the equal factor counts. -/
theorem norm_hom_integral_alternatingProduct {I : Type uI} {R : Type uR} {K : Type uK}
    [CommRing R] [Field K] (f : R →+* K) (hf : Function.Injective f)
    (t : Finset I) (ht : t.Nonempty) (x : Finset I → R) (z : R)
    (hx : ∀ S ⊆ t, f (x S) ≠ 0)
    (hz : f z = alternatingProduct t (fun S => f (x S)))
    (σ : R →+* ℂ) (c : ℝ) (hc : 0 < c)
    (hnorm : ∀ S ⊆ t, ‖σ (x S)‖ = c) : ‖σ z‖ = 1 := by
  classical
  apply AlternatingNorm.norm_eq_one_of_balanced_products σ x
    (t.powerset.filter (fun S => Even S.card))
    (t.powerset.filter (fun S => Odd S.card)) z c hc
    (card_even_subsets_eq_card_odd_subsets t ht)
  · intro S hS
    exact hnorm S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  · intro S hS
    exact hnorm S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  · exact cleared_alternatingProduct_identity f hf t x z hx hz

end CirculantHadamard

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

/-- Denominator removal and all complex homomorphisms are discharged for the
actual character values before invoking Kronecker's criterion. -/
theorem exists_integral_alternating_root_of_unity (u : ℕ) [NeZero (u ^ 2)]
    (hu : 1 < u) (huodd : Odd u) (x : CyclicRing.Elem GaussianRing (u ^ 2))
    (hx : x * CyclicRing.ringStar x =
      CyclicRing.scalar (u ^ 2) ((u ^ 2 : ℕ) : GaussianRing)) :
    ∃ z : B u,
      algebraMap (B u) (FractionRing (B u)) z =
        alternatingValue u (lt_trans Nat.zero_lt_one hu) x ∧
      ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  classical
  let hu0 : 0 < u := lt_trans Nat.zero_lt_one hu
  obtain ⟨z, hz⟩ := exists_integral_alternatingProduct u hu0 huodd x hx
  refine ⟨z, hz, B_root_of_unity u z ?_⟩
  intro σ
  have ht : (Finset.univ : Finset (PrimeIndex u)).Nonempty := by
    obtain ⟨p, hp⟩ := primes_nonempty hu
    exact ⟨⟨p, hp⟩, Finset.mem_univ _⟩
  have hne : ∀ S ⊆ (Finset.univ : Finset (PrimeIndex u)),
      algebraMap (B u) (FractionRing (B u)) (subsetEvaluation u hu0 S x) ≠ 0 := by
    intro S _ hS
    apply subsetEvaluation_ne_zero u hu0 S x hx
    apply IsFractionRing.injective (B u) (FractionRing (B u))
    simpa only [map_zero] using hS
  exact norm_hom_integral_alternatingProduct
    (algebraMap (B u) (FractionRing (B u)))
    (IsFractionRing.injective (B u) (FractionRing (B u)))
    Finset.univ ht (fun S => subsetEvaluation u hu0 S x) z hne hz σ (u : ℝ)
    (by exact_mod_cast hu0) (fun S _ => subsetEvaluation_map_norm u hu0 S x hx σ)

end CirculantHadamard

end

end OAI

-- ---- platform node ----
open OAI OAI.CirculantHadamard
open CyclotomicRings PrimeComponents PrimeCharacterEvaluations
open AlternatingLocalization


theorem solution : type_of% @_root_.OAI.CirculantHadamard.exists_integral_alternating_root_of_unity := @_root_.OAI.CirculantHadamard.exists_integral_alternating_root_of_unity
