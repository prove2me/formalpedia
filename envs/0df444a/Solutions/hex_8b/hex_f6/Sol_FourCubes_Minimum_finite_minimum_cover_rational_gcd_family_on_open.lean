-- Prove2me | solution 1 for FourCubes.Minimum.finite_minimum_cover_rational_gcd_family_on_open
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:06:05.177594+00:00
-- url     : https://prove2.me/submissions/9fd8d28d-114c-48f4-a243-49e2eb45ed5a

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
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Theorems.hex_39.hex_ab.Thm_FourCubes_Minimum_finite_minimum_cover_rational_gcd_family

set_option autoImplicit false


section

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial







































section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)











private theorem minimumSelectPair_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : R) (r : MinimumGcdRow) (Q : Quadruple R) :
    (f (minimumSelectPair ω r Q).1, f (minimumSelectPair ω r Q).2) =
      minimumSelectPair (f ω) r (Q.map f) := by
  have h (i : Fin 4) : f (![Q.x, Q.y, Q.z, Q.w] i) =
      ![(Q.map f).x, (Q.map f).y, (Q.map f).z, (Q.map f).w] i := by fin_cases i <;> rfl
  simp only [minimumSelectPair, map_add, map_mul, h, pairRoot, map_pow]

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





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)















































































end CoefficientField

section OrdinaryCoordinates































































































end OrdinaryCoordinates

end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial





















































/-- For an arbitrary cubic map, the nonzero test rows exclude any
identically zero row of the covering map. -/
theorem _root_.solution {σ : Type*}
    (q : Quadruple (MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_E)) (hq : q.cubeSum = 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → p2m_FourCubes_MinimumCoverGcd_E),
        MinimumTestPrimitive (minimumTestH.map (eval s)) →
        (∀ r : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow r)
          (minimumTestH.map (eval s))).1 ≠ 0) →
        (q.map (eval fun i => (t i : p2m_FourCubes_MinimumCoverGcd_E)) = minimumTestH.map (eval s) ∨
          q.map (eval fun i => (t i : p2m_FourCubes_MinimumCoverGcd_E)) = (minimumTestH.map (eval s)).scale (-1)) →
        ∃ P ∈ family, ∀ r k, (P r k).eval (fun i => (t i : ℚ)) =
          rationalCoordinate k (fromIntegral ((minimumSelectedGcd minimumTestH r).eval s)) := by
  classical
  by_cases hrows : ∀ r : Fin 11,
      let p := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E)) (minimumGcdRow r) q
      p.1 ≠ 0 ∨ p.2 ≠ 0
  · obtain ⟨family, hf⟩ := finite_minimum_cover_rational_gcd_family q hq hrows
    exact ⟨family, fun t s hs _ hh => hf t s hs hh⟩
  · refine ⟨∅, fun t s _ hopen hh => ?_⟩
    obtain ⟨r, hr⟩ := not_forall.mp hrows
    let ev := eval (fun i => (t i : p2m_FourCubes_MinimumCoverGcd_E))
    have hz : (minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E)) (minimumGcdRow r) q).1 = 0 :=
      not_ne_iff.mp fun h => hr (Or.inl h)
    have he : ev (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E)) = QuadraticAlgebra.omega := eval_C _
    have heval := congrArg Prod.fst (minimumSelectPair_map ev (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E))
      (minimumGcdRow r) q)
    dsimp only at heval
    rw [hz, map_zero, he] at heval
    exfalso
    rcases hh with h | h
    · exact hopen r (h ▸ heval.symm)
    · rw [h, minimumSelectPair_scale] at heval
      exact hopen r (by simpa using heval.symm)

end FourCubes.Minimum

end
