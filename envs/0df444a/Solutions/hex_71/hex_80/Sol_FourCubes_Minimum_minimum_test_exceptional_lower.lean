-- Prove2me | solution 1 for FourCubes.Minimum.minimum_test_exceptional_lower
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:37:20.476067+00:00
-- url     : https://prove2.me/submissions/e7109d14-7e6d-4975-82bc-e4f194252185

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
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Theorems.hex_0c.hex_61.Thm_FourCubes_Minimum_minimum_row_double_dvd

set_option autoImplicit false


section

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial



























private theorem minimumTestH_mul_L : minimumTestH.scale (minimumTestL p2m_FourCubes_MinimumTestFamily_E) = cubic minimumTestV := by
  apply Quadruple.ext
  · exact (minimumTestL_dvd_cubic 0).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 1).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 2).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 3).choose_spec.symm











section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)













private theorem minimumSelectPair_scale {R : Type*} [CommRing R] (ω s : R) (r : MinimumGcdRow)
    (Q : Quadruple R) :
    minimumSelectPair ω r (Q.scale s) =
      (s*(minimumSelectPair ω r Q).1, s*(minimumSelectPair ω r Q).2) := by
  have h (i : Fin 4) : ![(Q.scale s).x, (Q.scale s).y, (Q.scale s).z, (Q.scale s).w] i =
      s * ![Q.x, Q.y, Q.z, Q.w] i := by fin_cases i <;> rfl
  simp only [minimumSelectPair, h]
  apply Prod.ext <;> dsimp only <;> ring









end ShiftedCoordinates

section ExceptionalPencils











end ExceptionalPencils

/-- At the designated double point the exceptional variable divides
both row polynomials after clearing L. -/
theorem _root_.solution (r : Fin 11) (i : Fin 6)
    (hi : (minimumGcdRow r).doublePoint = some i) :
    let q := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) (minimumGcdRow r) minimumTestH
    X (.inl i) ∣ q.1 ∧ X (.inl i) ∣ q.2 := by
  let A := MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E
  let e : A := X (.inl i)
  let m : A := ∏ l ∈ Finset.univ.erase i, X (.inl l)
  let s : A := m * X (.inr (.inl i))
  let b := integralMinimumBasePoint i
  let I : Ideal A := Ideal.span {e}
  let f : A →+* A ⧸ I := Ideal.Quotient.mk I
  have he : f e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hV := minimumTestV_mod_e (S := A ⧸ I) i f he
  have split (u a : A) (h : f u = f s * f a) : ∃ w, u = s*a + e*w := by
    have hq : f (u-s*a) = 0 := by rw [map_sub, map_mul, h, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    exact ⟨w, by linear_combination hw⟩
  obtain ⟨w₁, h₁⟩ := split minimumTestV.a (C b.a) (congrArg Triple.a hV)
  obtain ⟨w₂, h₂⟩ := split minimumTestV.b (C b.b) (congrArg Triple.b hV)
  obtain ⟨w₃, h₃⟩ := split minimumTestV.c (C b.c) (congrArg Triple.c hV)
  have hp : Prime e := X_prime
  have h₂unit : ¬ e ∣ (2 : A) := by
    intro h
    have hd := map_dvd (eval (fun _ : TestVariable => (0 : p2m_FourCubes_MinimumTestFamily_E))) h
    have hd' : (0 : p2m_FourCubes_MinimumTestFamily_E) ∣ 2 := by simpa only [e, eval_X, map_ofNat] using hd
    exact (show (2 : p2m_FourCubes_MinimumTestFamily_E) ≠ 0 by decide) (zero_dvd_iff.mp hd')
  have hc : IsRelPrime (e^2) (2 : A) := (hp.irreducible.isRelPrime_iff_not_dvd.mpr h₂unit).pow_left
  have hg := minimum_row_double_dvd (C : p2m_FourCubes_MinimumTestFamily_E →+* A) r i hi ⟨w₁,w₂,w₃⟩ s e hc
  have hv : minimumTestV = ⟨s*C b.a+e*w₁, s*C b.b+e*w₂, s*C b.c+e*w₃⟩ := by
    rw [← h₁, ← h₂, ← h₃]
  change e^2 ∣ (minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) (minimumGcdRow r)
      (cubic ⟨s*C b.a+e*w₁, s*C b.b+e*w₂, s*C b.c+e*w₃⟩)).1 ∧
    e^2 ∣ (minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) (minimumGcdRow r)
      (cubic ⟨s*C b.a+e*w₁, s*C b.b+e*w₂, s*C b.c+e*w₃⟩)).2 at hg
  rw [← hv, ← minimumTestH_mul_L, minimumSelectPair_scale] at hg
  have hL : minimumTestL p2m_FourCubes_MinimumTestFamily_E = e*m := by
    change (∏ l : Fin 6, (X (.inl l) : A)) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hem : ¬ e ∣ m := by
    intro h
    obtain ⟨j, hj, hjd⟩ := (hp.dvd_finsetProd_iff (fun j : Fin 6 => X (.inl j))).mp h
    exact Finset.ne_of_mem_erase hj (Sum.inl.inj (X_dvd_X.mp hjd)).symm
  have lower {q : A} (hq : e^2 ∣ minimumTestL p2m_FourCubes_MinimumTestFamily_E*q) : e ∣ q := by
    rw [hL, pow_two, mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at hq
    exact (hp.dvd_mul.mp hq).resolve_left hem
  exact ⟨lower hg.1, lower hg.2⟩



section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)















































































end CoefficientField

section OrdinaryCoordinates































































































end OrdinaryCoordinates

end FourCubes.Minimum

end
