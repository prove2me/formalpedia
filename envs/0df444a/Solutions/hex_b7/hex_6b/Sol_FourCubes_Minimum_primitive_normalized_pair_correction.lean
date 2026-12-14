-- Prove2me | solution 1 for FourCubes.Minimum.primitive_normalized_pair_correction
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:38:59.198313+00:00
-- url     : https://prove2.me/submissions/6e81b10a-b28e-48f5-a195-d9ac39c073a6

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Theorems.hex_3c.hex_32.Thm_FourCubes_Minimum_bounded_single_prime_correction
import Theorems.hex_18.hex_63.Thm_FourCubes_Minimum_eisenstein_ramified_pair
import Theorems.hex_cc.hex_90.Thm_FourCubes_Minimum_primitive_pair_prime_divides_three

set_option autoImplicit false


section

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum




































/-- In particular the exponent in the pair-gcd correction lies in Fin 3. -/
private theorem pair_correction_exponent {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {lam d : R}
    (hbound : ¬ lam^3 ∣ d)
    (hsupport : ∀ q : R, Prime q → q ∣ d → Associated q lam) :
    ∃ k : Fin 3, ∃ u : Rˣ, d = lam^k.val * (u : R) := by
  obtain ⟨k, hk, u, h⟩ := bounded_single_prime_correction 2 hbound hsupport
  exact ⟨⟨k, by omega⟩, u, h⟩




/-- In the Eisenstein relation, a prime above 3 is associated to 1-ω
as soon as the latter is known to be prime. -/
private theorem eisenstein_prime_above_three {R : Type*} [CommRing R] [IsDomain R]
    {ω q : R} (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω)) (hq : Prime q)
    (hd : q ∣ (3 : R)) : Associated q (1-ω) := by
  have he : (1-ω)^2 = 3*(-ω) := by linear_combination hω
  have hsq : q ∣ (1-ω)^2 := he.symm ▸ dvd_mul_of_dvd_left hd _
  rw [pow_two] at hsq
  exact hq.associated_of_dvd hlam ((hq.dvd_mul.mp hsq).elim id id)

/-- Combine exclusion outside characteristic three with the exponent
bound at 1-ω. -/
private theorem eisenstein_pair_correction {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {ω d : R}
    (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω))
    (hbound : ¬ (1-ω)^3 ∣ d)
    (hsupport : ∀ q : R, Prime q → q ∣ d → q ∣ (3 : R)) :
    ∃ k : Fin 3, ∃ u : Rˣ, d = (1-ω)^k.val * (u : R) :=
  pair_correction_exponent hbound fun q hq hd =>
    eisenstein_prime_above_three hω hlam hq (hsupport q hq hd)






/-- The normalized selected factors x+y and z+w at a primitive hit
produce only the three ramified correction exponents. -/
theorem _root_.solution {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {ω g a c d x y z w : R}
    (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω))
    (hda : d ∣ a) (hdc : d ∣ c)
    (hleft : x+y = g*a) (hright : z+w = g*c)
    (hleftRest : c ∣ (x+ω*y)*(x+ω^2*y))
    (hrightRest : a ∣ (z+ω*w)*(z+ω^2*w))
    (hprim : ∀ q : R, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    ∃ k : Fin 3, ∃ u : Rˣ, d = (1-ω)^k.val * (u : R) := by
  apply eisenstein_pair_correction hω hlam
  · intro hd3
    have hA := hd3.trans hda
    have hC := hd3.trans hdc
    have hX : (1-ω)^3 ∣ x+y := hleft ▸ dvd_mul_of_dvd_right hA _
    have hZ : (1-ω)^3 ∣ z+w := hright ▸ dvd_mul_of_dvd_right hC _
    by_cases hy : (1-ω) ∣ y
    · by_cases hw : (1-ω) ∣ w
      · have hpow : (1-ω) ∣ (1-ω)^3 := ⟨(1-ω)^2, by ring⟩
        have hx : (1-ω) ∣ x := by simpa only [add_sub_cancel_right] using dvd_sub (hpow.trans hX) hy
        have hz : (1-ω) ∣ z := by simpa only [add_sub_cancel_right] using dvd_sub (hpow.trans hZ) hw
        exact hlam.not_dvd_one (hprim _ hx hy hz hw)
      · exact eisenstein_ramified_pair hω hlam hw hZ (hA.trans hrightRest)
    · exact eisenstein_ramified_pair hω hlam hy hX (hC.trans hleftRest)
  · intro q hq hqd
    exact primitive_pair_prime_divides_three hω hq (hqd.trans hda) (hqd.trans hdc)
      hleft hright hleftRest hrightRest hprim













































end FourCubes.Minimum

end
