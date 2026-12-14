-- Prove2me | solution 1 for FourCubes.Minimum.reduced_pair_sum_polynomial_norm
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:00:03.156165+00:00
-- url     : https://prove2.me/submissions/4809b1e5-6ecb-44e6-b27e-59cf59010c8c

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_39.hex_41.Def_FourCubesMinimum_FourCubes_MinimumPairSumContent
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Theorems.hex_f9.hex_b1.Thm_FourCubes_Minimum_associated_norm_of_relPrime_fraction

set_option autoImplicit false


section

namespace FourCubes.Minimum

variable {R : Type*} [CommRing R] [GCDMonoid R]





variable [IsDomain R]









/-- After removing a nonzero pair-sum gcd, the two remaining linear
factors in each cube sum give the corresponding Eisenstein norm form. -/
private theorem reduced_pair_sum_norm_identity {A : Type*} [CommRing A] [IsDomain A]
    {x y z w g a c : A} (hg : g ≠ 0)
    (hcube : x^3+y^3+z^3+w^3 = 0)
    (hleft : x+y = g*a) (hright : z+w = -(g*c)) :
    a*(x^2-x*y+y^2) = c*(z^2-z*w+w^2) := by
  apply mul_left_cancel₀ hg
  linear_combination hcube - (x^2-x*y+y^2)*hleft - (z^2-z*w+w^2)*hright



end FourCubes.Minimum

end

section


namespace FourCubes.Minimum




open MvPolynomial





private theorem eisenstein_conjugation_involutive {σ : Type*} :
    Function.Involutive (eisensteinConjugation σ) := by
  intro p
  apply MvPolynomial.ext
  intro m
  simp only [eisensteinConjugation,mapEquiv_apply,coeff_map]
  exact star_star _



private theorem extend_rational_coefficients_injective {σ : Type*} :
    Function.Injective (extendRationalCoefficients (σ := σ)) :=
  map_injective _ (algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K).injective

private theorem eisenstein_conjugation_extends_rational {σ : Type*} (p : MvPolynomial σ ℚ) :
    eisensteinConjugation σ (extendRationalCoefficients p) = extendRationalCoefficients p := by
  apply MvPolynomial.ext
  intro m
  simp only [eisensteinConjugation,mapEquiv_apply,extendRationalCoefficients,coeff_map]
  change star (algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K _) = algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K _
  apply QuadraticAlgebra.ext <;> simp

private theorem rational_of_fixed_eisenstein_coefficient {c : p2m_FourCubes_MinimumPolynomialNorm_K} (hc : star c = c) :
    algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K c.re = c := by
  apply QuadraticAlgebra.ext
  · rfl
  · have h := congrArg QuadraticAlgebra.im hc
    simp only [QuadraticAlgebra.im_star] at h
    change 0 = c.im
    linarith

private theorem rational_of_fixed_eisenstein_polynomial {σ : Type*} {p : MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K}
    (hp : eisensteinConjugation σ p = p) :
    ∃ q : MvPolynomial σ ℚ, extendRationalCoefficients q = p := by
  classical
  refine ⟨coordinatePolynomial false p,?_⟩
  unfold coordinatePolynomial
  simp only [extendRationalCoefficients,map_sum,map_monomial]
  conv_rhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  apply rational_of_fixed_eisenstein_coefficient
  have hm := congrArg (fun q : MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K => q.coeff m) hp
  simpa [eisensteinConjugation,coeff_map] using hm

private theorem rational_norm_polynomial {σ : Type*} (p : MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K) :
    ∃ q : MvPolynomial σ ℚ, extendRationalCoefficients q = p*eisensteinConjugation σ p := by
  apply rational_of_fixed_eisenstein_polynomial
  rw [map_mul,eisenstein_conjugation_involutive p,mul_comm]

private theorem rational_relPrime_extends_eisenstein {σ : Type*} {a c : MvPolynomial σ ℚ}
    (hac : IsRelPrime a c) : IsRelPrime (extendRationalCoefficients a) (extendRationalCoefficients c) := by
  intro p hpa hpc
  obtain ⟨d,hd⟩ := rational_norm_polynomial p
  have hdiv (v : MvPolynomial σ ℚ) (hv : p ∣ extendRationalCoefficients v) : d ∣ v^2 := by
    obtain ⟨q,hq⟩ := hv
    obtain ⟨e,he⟩ := rational_norm_polynomial q
    refine ⟨e,extend_rational_coefficients_injective ?_⟩
    have h := congrArg (fun z => z*eisensteinConjugation σ z) hq
    rw [eisenstein_conjugation_extends_rational,map_mul] at h
    rw [map_pow,map_mul,hd,he,pow_two]
    exact h.trans (by ring)
  have hu := (hac.pow_left.pow_right : IsRelPrime (a^2) (c^2)) (hdiv a hpa) (hdiv c hpc)
  have hu' := hu.map extendRationalCoefficients
  rw [hd] at hu'
  exact isUnit_of_dvd_unit (dvd_mul_right _ _) hu'



private theorem eisenstein_linear_form_ne_zero {σ : Type*} {x y : MvPolynomial σ ℚ} (h : x+y ≠ 0) :
    eisensteinLinearForm x y ≠ 0 := by
  intro hz
  have hy : y = 0 := by
    ext m
    have hm := congrArg (fun p : MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K => (p.coeff m).im) hz
    simpa [eisensteinLinearForm,extendRationalCoefficients,coeff_C_mul,coeff_map,
      QuadraticAlgebra.algebraMap_eq,QuadraticAlgebra.omega,QuadraticAlgebra.im_mul] using hm
  have hx : x = 0 := by
    apply extend_rational_coefficients_injective
    simpa [eisensteinLinearForm,hy] using hz
  exact h (by simp [hx,hy])

private theorem eisenstein_linear_form_norm {σ : Type*} (x y : MvPolynomial σ ℚ) :
    eisensteinLinearForm x y * eisensteinConjugation σ (eisensteinLinearForm x y) =
      extendRationalCoefficients (x^2-x*y+y^2) := by
  let ω : p2m_FourCubes_MinimumPolynomialNorm_K := QuadraticAlgebra.omega
  have hsum : C ω + C (star ω) = (-1 : MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K) := by
    rw [← C_add]
    have hw : ω + star ω = -1 := by
      apply QuadraticAlgebra.ext <;> norm_num [ω,QuadraticAlgebra.omega,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    rw [hw,map_neg,map_one]
  have hmul : C ω * C (star ω) = (1 : MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K) := by
    rw [← C_mul]
    have hw : ω * star ω = 1 := by
      apply QuadraticAlgebra.ext <;> norm_num [ω,QuadraticAlgebra.omega,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    rw [hw,map_one]
  have hC : eisensteinConjugation σ (C ω) = C (star ω) := by simp [eisensteinConjugation]
  change (extendRationalCoefficients x + C ω*extendRationalCoefficients y) *
      eisensteinConjugation σ (extendRationalCoefficients x + C ω*extendRationalCoefficients y) = _
  rw [map_add,map_mul,hC,eisenstein_conjugation_extends_rational,eisenstein_conjugation_extends_rational,
    map_add,map_sub,map_pow,map_mul,map_pow]
  linear_combination (extendRationalCoefficients x * extendRationalCoefficients y)*hsum +
    (extendRationalCoefficients y)^2*hmul

/-- The relatively prime reduced pair sum in §5.2 is, up to a nonzero
rational constant, the norm of a polynomial with Eisenstein coefficients. -/
theorem _root_.solution {σ : Type*} {x y z w g a c : MvPolynomial σ ℚ}
    (hg : g ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hac : IsRelPrime a c)
    (hcube : x^3+y^3+z^3+w^3 = 0)
    (hleft : x+y = g*a) (hright : z+w = -(g*c)) :
    ∃ k : ℚ, k ≠ 0 ∧ ∃ R : MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K,
      extendRationalCoefficients a = C (algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K k) * (R*eisensteinConjugation σ R) := by
  let B := MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K
  letI : GCDMonoid B := UniqueFactorizationMonoid.toGCDMonoid _
  let f := extendRationalCoefficients (σ := σ)
  let τ := eisensteinConjugation σ
  have he : f a * (eisensteinLinearForm x y * τ (eisensteinLinearForm x y)) =
      f c * (eisensteinLinearForm z w * τ (eisensteinLinearForm z w)) := by
    rw [show τ = eisensteinConjugation σ from rfl,eisenstein_linear_form_norm,eisenstein_linear_form_norm]
    simpa only [map_mul] using congrArg f (reduced_pair_sum_norm_identity hg hcube hleft hright)
  obtain ⟨R,u,hu⟩ := associated_norm_of_relPrime_fraction τ eisenstein_conjugation_involutive
    (rational_relPrime_extends_eisenstein hac)
    (eisenstein_linear_form_ne_zero (hright ▸ neg_ne_zero.mpr (mul_ne_zero hg hc)))
    (eisenstein_linear_form_ne_zero (hleft ▸ mul_ne_zero hg ha)) he
  obtain ⟨k,hk,hku⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hku,mul_comm] at hu
  have hnorm : τ (R*τ R) = R*τ R := by
    rw [map_mul,show τ (τ R) = R from eisenstein_conjugation_involutive R,mul_comm]
  have hR : R*τ R ≠ 0 := fun hzero =>
    (map_ne_zero_iff f extend_rational_coefficients_injective).mpr ha (by rw [← hu,hzero,mul_zero])
  have hkfix : star k = k := by
    have h := congrArg τ hu
    rw [map_mul,hnorm,eisenstein_conjugation_extends_rational] at h
    have hC : τ (C k) = C (star k) := by simp [τ,eisensteinConjugation]
    rw [hC,← hu] at h
    exact C_injective σ p2m_FourCubes_MinimumPolynomialNorm_K (mul_right_cancel₀ hR h)
  refine ⟨k.re,?_,R,?_⟩
  · intro h
    apply hk.ne_zero
    rw [← rational_of_fixed_eisenstein_coefficient hkfix,h,map_zero]
  · exact ((congrArg (fun t : p2m_FourCubes_MinimumPolynomialNorm_K => C t * (R*τ R))
      (rational_of_fixed_eisenstein_coefficient hkfix)).trans hu).symm




end FourCubes.Minimum

end
