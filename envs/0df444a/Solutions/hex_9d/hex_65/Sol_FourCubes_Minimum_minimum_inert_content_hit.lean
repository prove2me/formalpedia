-- Prove2me | solution 1 for FourCubes.Minimum.minimum_inert_content_hit
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:53:50.428785+00:00
-- url     : https://prove2.me/submissions/065d7425-13d6-405e-a906-a37d0d55ae1d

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

set_option autoImplicit false


section

namespace FourCubes
namespace Quadruple

private theorem scale_scale {R : Type*} [CommRing R] (x : Quadruple R) (a b : R) :
    (x.scale b).scale a = x.scale (a*b) := by
  ext <;> simp only [scale, mul_assoc]





private theorem scale_injective {R : Type*} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0)
    {x y : Quadruple R} (h : x.scale a = y.scale a) : x=y :=
  Quadruple.ext
    (mul_left_cancel₀ ha (congrArg Quadruple.x h))
    (mul_left_cancel₀ ha (congrArg Quadruple.y h))
    (mul_left_cancel₀ ha (congrArg Quadruple.z h))
    (mul_left_cancel₀ ha (congrArg Quadruple.w h))





end Quadruple

namespace Recovery









end Recovery











end FourCubes

end

section


namespace FourCubes.Minimum

open MvPolynomial



























private theorem minimumLeftPairSum_scale {R : Type*} [CommRing R]
    (v : Quadruple R) (d : R) (j : Fin 3) :
    minimumLeftPairSum (v.scale d) j = d*minimumLeftPairSum v j := by
  fin_cases j <;> simp [minimumLeftPairSum,Quadruple.scale,mul_add]

private theorem minimumRightPairSum_scale {R : Type*} [CommRing R]
    (v : Quadruple R) (d : R) (j : Fin 3) :
    minimumRightPairSum (v.scale d) j = d*minimumRightPairSum v j := by
  fin_cases j <;> simp [minimumRightPairSum,Quadruple.scale,mul_add]

private theorem minimumTotalSum_scale {R : Type*} [CommRing R]
    (v : Quadruple R) (d : R) : minimumTotalSum (v.scale d) = d*minimumTotalSum v := by
  simp [minimumTotalSum,Quadruple.scale,mul_add]





/-- An admissible prime-scaled primitive hit forces the content to be
`p` up to sign and the residual tuple to be the primitive target up to
the same sign. The content polynomial is nonconstant. -/
theorem _root_.solution {σ : Type*} (f v : Quadruple (MvPolynomial σ ℤ))
    (D : MvPolynomial σ ℤ) (hfac : f = v.scale D)
    {p : ℕ} (hp : p.Prime) (hD : (D.coeff 0).natAbs < p)
    (t : σ → ℤ) (q : Quadruple ℤ)
    (hresidual : ∀ Q : Quadruple ℤ, (∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum Q j) →
      (∀ j, minimumRightPairSum Q j ≠ 0) → ¬ (p : ℤ) ∣ minimumTotalSum Q →
      v.map (eval t) ≠ Q.scale (p : ℤ))
    (hqL : ∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum q j)
    (hqR : ∀ j, minimumRightPairSum q j ≠ 0)
    (hqS : ¬ (p : ℤ) ∣ minimumTotalSum q)
    (hbez : ∃ a b c d : ℤ, a*q.x+b*q.y+c*q.z+d*q.w = 1)
    (hhit : f.map (eval t) = q.scale (p : ℤ)) :
    (∀ c : ℤ, D ≠ C c) ∧
      ((D.eval t = (p : ℤ) ∧ v.map (eval t) = q) ∨
      (D.eval t = -(p : ℤ) ∧ v.map (eval t) = q.scale (-1))) := by
  classical
  let d := D.eval t
  let V := v.map (eval t)
  have he : V.scale d = q.scale (p : ℤ) := by
    rw [← hhit,hfac]
    simp [d,V,Quadruple.map,Quadruple.scale]
  have hx : d ∣ (p : ℤ)*q.x := ⟨V.x,(congrArg Quadruple.x he).symm⟩
  have hy : d ∣ (p : ℤ)*q.y := ⟨V.y,(congrArg Quadruple.y he).symm⟩
  have hz : d ∣ (p : ℤ)*q.z := ⟨V.z,(congrArg Quadruple.z he).symm⟩
  have hw : d ∣ (p : ℤ)*q.w := ⟨V.w,(congrArg Quadruple.w he).symm⟩
  have hd : d ∣ (p : ℤ) := by
    obtain ⟨a,b,c,e,h⟩ := hbez
    have hs := Int.dvd_add (Int.dvd_add (Int.dvd_add (dvd_mul_of_dvd_right hx a)
      (dvd_mul_of_dvd_right hy b)) (dvd_mul_of_dvd_right hz c)) (dvd_mul_of_dvd_right hw e)
    have heq : (p : ℤ) = a*((p : ℤ)*q.x)+b*((p : ℤ)*q.y)+c*((p : ℤ)*q.z)+e*((p : ℤ)*q.w) := by
      linear_combination -(p : ℤ)*h
    rwa [heq]
  have hdabs : d.natAbs = p := by
    rcases (Nat.dvd_prime hp).mp (Int.dvd_natCast.mp hd) with hd1 | hdp
    · have hU := Int.isUnit_iff_natAbs_eq.mpr hd1
      have hd2 : d*d = 1 := by
        rcases Int.isUnit_iff.mp hU with h | h <;> rw [h] <;> decide
      have hsign : V = (q.scale d).scale (p : ℤ) := by
        have hs := congrArg (fun w : Quadruple ℤ => w.scale d) he
        simpa only [Quadruple.scale_scale,hd2,show V.scale 1 = V by
          apply Quadruple.ext <;> simp [Quadruple.scale],mul_comm d (p : ℤ)] using hs
      have hP := Nat.prime_iff_prime_int.mp hp
      have hUd : ¬ (p : ℤ) ∣ d := fun h => hP.not_unit (isUnit_of_dvd_unit h hU)
      have hL j : ¬ (p : ℤ) ∣ minimumLeftPairSum (q.scale d) j := by
        rw [minimumLeftPairSum_scale]
        exact fun h => hqL j ((hP.dvd_mul.mp h).resolve_left hUd)
      have hR j : minimumRightPairSum (q.scale d) j ≠ 0 := by
        rw [minimumRightPairSum_scale]
        exact mul_ne_zero hU.ne_zero (hqR j)
      have hS : ¬ (p : ℤ) ∣ minimumTotalSum (q.scale d) := by
        rw [minimumTotalSum_scale]
        exact fun h => hqS ((hP.dvd_mul.mp h).resolve_left hUd)
      exact (hresidual _ hL hR hS hsign).elim
    · exact hdp
  refine ⟨fun c hc => ?_,?_⟩
  · have hval : d = c := by
      change D.eval t = c
      rw [hc,eval_C]
    have hcoeff : D.coeff 0 = c := by rw [hc,coeff_C]; simp
    exact hD.ne (hcoeff.symm ▸ hval ▸ hdabs)
  · have hp₀ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    rcases Int.natAbs_eq_natAbs_iff.mp (show d.natAbs = (p : ℤ).natAbs by simpa using hdabs) with h | h
    · exact Or.inl ⟨h,Quadruple.scale_injective hp₀ (by simpa only [h] using he)⟩
    · refine Or.inr ⟨h,Quadruple.scale_injective hp₀ ?_⟩
      rw [Quadruple.scale_scale,mul_neg_one]
      have hs := congrArg (fun w : Quadruple ℤ => w.scale (-1)) he
      simpa only [Quadruple.scale_scale,h,neg_one_mul,neg_neg] using hs

end FourCubes.Minimum

end
