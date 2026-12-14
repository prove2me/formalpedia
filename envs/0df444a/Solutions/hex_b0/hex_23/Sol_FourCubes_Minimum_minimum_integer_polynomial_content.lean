-- Prove2me | solution 1 for FourCubes.Minimum.minimum_integer_polynomial_content
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:00:58.835642+00:00
-- url     : https://prove2.me/submissions/e02749d3-8d27-4ddc-acb6-a2e256ab7a7d

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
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
import Mathlib.RingTheory.Localization.Integer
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
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Definitions.hex_30.hex_c7.Def_FourCubesMinimum_FourCubes_MinimumContent
import Theorems.hex_57.hex_4f.Thm_FourCubes_Minimum_mvPolynomial_fraction_common_divisor

set_option autoImplicit false


section

/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]





































end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}









private theorem cubeSum_scale [CommRing R] (d : R) (q : Quadruple R) :
    (q.scale d).cubeSum = d ^ 3 * q.cubeSum := by
  simp only [scale, cubeSum]
  ring





end Quadruple



section Formula

variable {R : Type*} [CommRing R]






























































end Formula








































end FourCubes

end

section


namespace FourCubes.Minimum

open MvPolynomial

private theorem rational_common_divisor_of_finset_gcd {σ ι : Type*}
    [NormalizedGCDMonoid (MvPolynomial σ ℤ)] (S : Finset ι)
    (v : ι → MvPolynomial σ ℤ) (p : MvPolynomial σ ℚ)
    (hp : ∀ i ∈ S, p ∣ map (algebraMap ℤ ℚ) (v i)) :
    p ∣ map (algebraMap ℤ ℚ) (S.gcd v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      rw [Finset.gcd_insert]
      exact mvPolynomial_fraction_common_divisor _ _ _
        (hp i (Finset.mem_insert_self _ _)) (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

/-- Extract integral polynomial content and retain the cubic identity
and rational relative primitivity of the residual tuple. -/
theorem _root_.solution {σ : Type*} (f : Quadruple (MvPolynomial σ ℤ))
    (hf : f.cubeSum = 0) :
    ∃ (D : MvPolynomial σ ℤ) (v : Quadruple (MvPolynomial σ ℤ)),
      f = v.scale D ∧ v.cubeSum = 0 ∧
      ∀ p : MvPolynomial σ ℚ,
        p ∣ map (algebraMap ℤ ℚ) v.x → p ∣ map (algebraMap ℤ ℚ) v.y →
        p ∣ map (algebraMap ℤ ℚ) v.z → p ∣ map (algebraMap ℤ ℚ) v.w → IsUnit p := by
  classical
  let R := MvPolynomial σ ℤ
  letI : StrongNormalizationMonoid R := UniqueFactorizationMonoid.normalizationMonoid
  letI : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let F : Fin 4 → R := ![f.x,f.y,f.z,f.w]
  let D := Finset.univ.gcd F
  obtain ⟨V,hF,hV⟩ := Finset.extract_gcd F Finset.univ_nonempty
  let v : Quadruple R := ⟨V 0,V 1,V 2,V 3⟩
  have hfac : f = v.scale D := by
    apply Quadruple.ext
    · exact hF 0 (Finset.mem_univ _)
    · exact hF 1 (Finset.mem_univ _)
    · exact hF 2 (Finset.mem_univ _)
    · exact hF 3 (Finset.mem_univ _)
  by_cases hD : D = 0
  · let u : Quadruple R := ⟨1,-1,0,0⟩
    refine ⟨0,u,?_,by simp only [u,Quadruple.cubeSum]; ring,?_⟩
    · rw [hfac,hD]
      apply Quadruple.ext <;> simp [Quadruple.scale]
    · intro p hp _ _ _
      exact isUnit_of_dvd_unit (by simpa [u] using hp) isUnit_one
  · refine ⟨D,v,hfac,?_,?_⟩
    · have he : f.cubeSum = D^3*v.cubeSum := by
        rw [hfac,Quadruple.cubeSum_scale]
      exact (mul_eq_zero.mp (he.symm.trans hf)).resolve_left (pow_ne_zero _ hD)
    · intro p hx hy hz hw
      have hp : ∀ i : Fin 4, p ∣ map (algebraMap ℤ ℚ) (V i) := by
        intro i
        fin_cases i
        exacts [hx,hy,hz,hw]
      have hd := rational_common_divisor_of_finset_gcd Finset.univ V p (fun i _ => hp i)
      rw [hV,map_one] at hd
      exact isUnit_of_dvd_unit hd isUnit_one



































end FourCubes.Minimum

end
