-- Prove2me | solution 1 for FourCubes.Minimum.minimum_polynomial_zero_box_density
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:55:27.761341+00:00
-- url     : https://prove2.me/submissions/c1f9721c-6604-410b-9cd7-52d4af03af5c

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
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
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
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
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

set_option autoImplicit false


section


namespace FourCubes.Minimum

open MvPolynomial



private theorem minimum_integer_box_card (N : ℕ) : (minimumIntegerBox N).card = (2*N+1)^15 := by
  classical
  have h : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2*N+1 := by
    rw [Int.card_Icc]
    omega
  simp [minimumIntegerBox, h, Fintype.card_sum]















/-- A nonzero polynomial cuts out a set of zero box density, by the
Mathlib Schwartz–Zippel bound. -/
theorem _root_.solution {D : MinimumOrdinaryPolynomial} (hD : D ≠ 0) :
    MinimumZeroBoxDensity (fun s => D.eval (fun i => (s i : ℚ)) = 0) := by
  classical
  let e : TestVariable ≃ Fin (Fintype.card TestVariable) := Fintype.equivFin _
  let P := rename e D
  have hP : P ≠ 0 := fun h => hD ((rename_injective e e.injective) (h.trans (map_zero _).symm))
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt ((P.totalDegree : ℚ) / ε)
  refine ⟨N₀,fun N hN => ?_⟩
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let J := I.map ⟨(Int.cast : ℤ → ℚ), Int.cast_injective⟩
  have hJ : J.card = 2*N+1 := by
    rw [Finset.card_map]
    change (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = _
    rw [Int.card_Icc]
    omega
  have hcount : minimumBoxCount (fun s => D.eval (fun i => (s i : ℚ)) = 0) N ≤
      ((Fintype.piFinset fun _ : Fin (Fintype.card TestVariable) => J).filter
        (fun x => P.eval x = 0)).card := by
    unfold minimumBoxCount
    apply Finset.card_le_card_of_injOn (fun s j => (s (e.symm j) : ℚ))
    · intro s hs
      simp only [Finset.mem_coe,Finset.mem_filter] at hs
      obtain ⟨hbox,hzero⟩ := hs
      rw [Finset.mem_coe]
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,?_⟩
      · exact Finset.mem_map.mpr ⟨s (e.symm j), Fintype.mem_piFinset.mp hbox _, rfl⟩
      · simpa [P,eval_rename,Function.comp_def] using hzero
    · intro s _ t _ hst
      funext i
      have h := congrFun hst (e i)
      exact Int.cast_injective (α := ℚ) (by simpa using h)
  have hbound := schwartz_zippel_totalDegree hP J
  have hcard : (0 : ℚ) < (J.card : ℚ)^Fintype.card TestVariable := by rw [hJ]; positivity
  have hJpos : (0 : ℚ) < J.card := by rw [hJ]; positivity
  have hboundQ : (((Fintype.piFinset fun _ : Fin (Fintype.card TestVariable) => J).filter
        (fun x => P.eval x = 0)).card : ℚ) / (J.card : ℚ)^Fintype.card TestVariable ≤
      (P.totalDegree : ℚ) / J.card := by exact_mod_cast hbound
  have hsize : (P.totalDegree : ℚ) / J.card ≤ ε := by
    rw [div_le_iff₀ hJpos, mul_comm, ← div_le_iff₀ hε, hJ]
    exact hN₀.le.trans (by exact_mod_cast (show N₀ ≤ 2*N+1 by omega))
  have hbox : (J.card : ℚ)^Fintype.card TestVariable = (minimumIntegerBox N).card := by
    rw [minimum_integer_box_card,hJ]
    norm_num [Fintype.card_sum]
  calc
    _ ≤ (((Fintype.piFinset fun _ : Fin (Fintype.card TestVariable) => J).filter
        (fun x => P.eval x = 0)).card : ℚ) := by exact_mod_cast hcount
    _ ≤ ε * (minimumIntegerBox N).card := by
      rw [← hbox]
      exact (div_le_iff₀ hcard).mp (hboundQ.trans hsize)


























end FourCubes.Minimum

end
