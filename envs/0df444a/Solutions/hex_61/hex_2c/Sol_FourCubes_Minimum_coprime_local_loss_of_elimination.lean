-- Prove2me | solution 1 for FourCubes.Minimum.coprime_local_loss_of_elimination
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:56:29.696978+00:00
-- url     : https://prove2.me/submissions/2745c1cb-903f-442c-9dc2-f864d5c46e73

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.ScaleRoots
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity
import Definitions.hex_04.hex_04.Def_FourCubesMinimum_FourCubes_MinimumCoprimeSieve
import Theorems.hex_15.hex_13.Thm_IntegerBoxSieve_card_mul_le_of_elimination

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial

















/-- A uniform elimination certificate at sufficiently large primes
suffices for the local loss estimate. The finitely many small primes
are absorbed into the constant. -/
theorem _root_.solution
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (B D : ℕ)
    (hcert : ∀ (p : ℕ) [Fact p.Prime], B < p →
      ∃ (e : (TestVariable → ZMod p) ≃ ((Fin 14 → ZMod p) × ZMod p))
        (E : MvPolynomial (Fin 14) (ZMod p))
        (A : Polynomial (MvPolynomial (Fin 14) (ZMod p))),
        E ≠ 0 ∧ (∀ u : Fin 14 → ZMod p, A.leadingCoeff.eval u ≠ 0) ∧
        E.totalDegree * A.natDegree ≤ D ∧
        ∀ x, (∀ j, (map (Int.castRingHom (ZMod p)) (H j)).eval x = 0) →
          E.eval (e x).1 = 0 ∧ (A.map (eval (e x).1)).eval (e x).2 = 0) :
    CoprimeLocalLossBound H := by
  classical
  refine ⟨(D : ℚ) + (B : ℚ)^2,by positivity,?_⟩
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  rw [coprimeLocalProportion,dif_pos hp]
  by_cases hB : B < p
  · obtain ⟨e,E,A,hE,hA,hD,hvanish⟩ := hcert p hB
    let bad := (Finset.univ : Finset (TestVariable → ZMod p)).filter fun x =>
      ∀ j, (map (Int.castRingHom (ZMod p)) (H j)).eval x = 0
    have hbad : ∀ z ∈ bad.map e.toEmbedding,
        E.eval z.1 = 0 ∧ (A.map (eval z.1)).eval z.2 = 0 := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
      exact hvanish x (Finset.mem_filter.mp hx).2
    have hc := IntegerBoxSieve.card_mul_le_of_elimination E hE A hA _ hbad
    rw [Finset.card_map,ZMod.card] at hc
    have hc' : bad.card * p ≤ D * p^14 := hc.trans (Nat.mul_le_mul_right _ hD)
    have htotal : (goodResidues H p).card + bad.card = p^15 := by
      simpa only [goodResidues,bad,not_exists,not_not,Finset.card_univ,Fintype.card_fun,
        ZMod.card,show Fintype.card TestVariable = 15 by decide] using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun x : TestVariable → ZMod p => ∃ j, (map (Int.castRingHom (ZMod p)) (H j)).eval x ≠ 0))
    have htotalQ : (↑(goodResidues H p).card : ℚ) + bad.card = (p : ℚ)^15 := by
      exact_mod_cast htotal
    have hpow := pow_ne_zero 15 hpQ.ne'
    have hloss : 1 - (↑(goodResidues H p).card : ℚ)/(p : ℚ)^15 = bad.card/(p : ℚ)^15 := by
      field_simp
      linarith
    rw [hloss]
    have hconst : (D : ℚ) ≤ (D : ℚ) + (B : ℚ)^2 := le_add_of_nonneg_right (sq_nonneg _)
    refine le_trans ?_ (div_le_div_of_nonneg_right hconst (sq_nonneg (p : ℚ)))
    apply (div_le_div_iff₀ (pow_pos hpQ _) (pow_pos hpQ _)).mpr
    have hcQ : (bad.card : ℚ) * (p : ℚ) ≤ (D : ℚ) * (p : ℚ)^14 := by exact_mod_cast hc'
    calc
      (bad.card : ℚ) * (p : ℚ)^2 = ((bad.card : ℚ) * p) * p := by ring
      _ ≤ ((D : ℚ) * (p : ℚ)^14) * p := mul_le_mul_of_nonneg_right hcQ hpQ.le
      _ = (D : ℚ) * (p : ℚ)^15 := by ring
  · have hpB : (p : ℚ) ≤ B := by exact_mod_cast Nat.le_of_not_gt hB
    have hsq : (p : ℚ)^2 ≤ (D : ℚ) + (B : ℚ)^2 := by
      exact (pow_le_pow_left₀ hpQ.le hpB _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have h₁ : (1 : ℚ) ≤ ((D : ℚ) + (B : ℚ)^2)/(p : ℚ)^2 :=
      (le_div_iff₀ (pow_pos hpQ _)).mpr (by simpa only [one_mul] using hsq)
    exact (sub_le_self _ (by positivity)).trans h₁







end FourCubes.Minimum

end
