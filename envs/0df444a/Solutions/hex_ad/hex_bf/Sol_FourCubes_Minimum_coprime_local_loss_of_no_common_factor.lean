-- Prove2me | solution 1 for FourCubes.Minimum.coprime_local_loss_of_no_common_factor
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:01:54.811796+00:00
-- url     : https://prove2.me/submissions/9ed37df6-c567-438e-8a85-90bc4d5ffc4c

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
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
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
import Mathlib.RingTheory.Localization.Ideal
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
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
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
import Definitions.hex_b1.hex_40.Def_FourCubesMinimum_FourCubes_MinimumCoprimeCertificate
import Theorems.hex_61.hex_2c.Thm_FourCubes_Minimum_coprime_local_loss_of_elimination
import Theorems.hex_5e.hex_76.Thm_IntegerBoxSieve_EliminationCertificate_eval_eliminant_of_common_zero
import Theorems.hex_91.hex_f0.Thm_IntegerBoxSieve_exists_eliminationCertificate
import Theorems.hex_51.hex_2d.Thm_IntegerBoxSieve_shearedPolynomial_map

set_option autoImplicit false


section



namespace IntegerBoxSieve

open MvPolynomial



@[simp] private theorem shearEquiv_X_zero {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    shearEquiv c (X 0) = X 0 := by simp [shearEquiv]

@[simp] private theorem shearEquiv_X_succ {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (i : Fin n) :
    shearEquiv c (X i.succ) = X i.succ + C (c i) * X 0 := by simp [shearEquiv]









/-- Evaluating the sheared univariate polynomial is evaluation at the
corresponding point in the original coordinates. -/
private theorem shearedPolynomial_eval {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin n → R) (f : MvPolynomial (Fin (n+1)) R) (u : Fin n → R) (t : R) :
    ((shearedPolynomial c f).map (eval u)).eval t =
      f.eval (Fin.cases t (fun i => u i + c i*t)) := by
  let φ := (Polynomial.evalRingHom t).comp
    ((Polynomial.mapRingHom (eval u)).comp (shearedPolynomial c).toRingHom)
  have he : φ = eval (Fin.cases t (fun i => u i + c i*t)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ,shearedPolynomial,shearEquiv,finSuccEquiv_apply]
    · intro i
      cases i using Fin.cases <;> simp [φ,shearedPolynomial,finSuccEquiv_X_zero,finSuccEquiv_X_succ,
        finSuccEquiv_apply R n (C (c _))]
  exact RingHom.congr_fun he f





end IntegerBoxSieve

end

section


namespace FourCubes.Minimum

open MvPolynomial IntegerBoxSieve



private theorem map_test_rename {R : Type*} [CommRing R] (g : ℤ →+* R)
    (P : MvPolynomial TestVariable ℤ) :
    map g (rename testVariableEquiv P) = rename testVariableEquiv (map g P) :=
  map_rename g testVariableEquiv P

private theorem certificate_for_test_polynomials
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (hzero : H 0 ≠ 0)
    (hcoprime : ∀ d : MinimumOrdinaryPolynomial,
      (∀ j, d ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit d) :
    Nonempty (EliminationCertificate (fun j => rename testVariableEquiv (H j)) 0) := by
  let e := renameEquiv ℚ testVariableEquiv
  apply exists_eliminationCertificate
  · exact (map_ne_zero_iff _ (rename_injective _ testVariableEquiv.injective)).mpr hzero
  · intro d h
    have hdiv (j : Fin 4) : e.symm d ∣ map (algebraMap ℤ ℚ) (H j) := by
      have hj := h j
      rw [map_test_rename] at hj
      have he := map_dvd e.symm hj
      change e.symm d ∣ e.symm (e (map (algebraMap ℤ ℚ) (H j))) at he
      simpa only [AlgEquiv.symm_apply_apply] using he
    simpa only [AlgEquiv.apply_symm_apply] using (hcoprime _ hdiv).map e

private theorem intCast_ne_zero_of_natAbs_lt {p : ℕ} {a : ℤ} (ha : a ≠ 0)
    (hp : a.natAbs < p) : (a : ZMod p) ≠ 0 := by
  intro hz
  exact (not_le_of_gt hp) (by simpa only [Int.natAbs_natCast] using
    Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz) ha)

/-- The local bad proportion is bounded by `C / p²` for every prime
when the four coordinates have no common nonconstant rational factor. -/
theorem _root_.solution
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (hzero : H 0 ≠ 0)
    (hcoprime : ∀ d : MinimumOrdinaryPolynomial,
      (∀ j, d ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit d) :
    CoprimeLocalLossBound H := by
  classical
  obtain ⟨C₀⟩ := certificate_for_test_polynomials H hzero hcoprime
  let E := C₀.eliminant
  let A := shearedPolynomial C₀.direction (rename testVariableEquiv (H 0))
  obtain ⟨m,hm⟩ := exists_coeff_ne_zero C₀.eliminant_ne
  let B := max (E.coeff m).natAbs C₀.leadingConstant.natAbs
  refine coprime_local_loss_of_elimination H B (E.totalDegree * A.natDegree) ?_
  intro p _ hp
  let g := Int.castRingHom (ZMod p)
  let c : Fin 14 → ZMod p := fun i => g (C₀.direction i)
  let e := (Equiv.arrowCongr testVariableEquiv (Equiv.refl (ZMod p))).trans (shearAssignment c)
  have he : map g E ≠ 0 := by
    intro he
    have hz := congrArg (fun q : MvPolynomial (Fin 14) (ZMod p) => q.coeff m) he
    rw [coeff_map,MvPolynomial.coeff_zero] at hz
    exact (intCast_ne_zero_of_natAbs_lt hm ((le_max_left _ _).trans_lt hp)) hz
  have ha : g C₀.leadingConstant ≠ 0 :=
    intCast_ne_zero_of_natAbs_lt C₀.leadingConstant_ne ((le_max_right _ _).trans_lt hp)
  have hl : A.leadingCoeff = C C₀.leadingConstant := C₀.leadingCoeff_eq
  have hmapl : (map g) A.leadingCoeff ≠ 0 := by rw [hl,map_C]; exact C_ne_zero.mpr ha
  have hleading : (A.map (map g)).leadingCoeff = C (g C₀.leadingConstant) := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hmapl,hl,map_C]
  have hEdeg : (map g E).totalDegree ≤ E.totalDegree :=
    Finset.sup_mono (support_map_subset g E)
  refine ⟨e,map g E,A.map (map g),he,fun u => ?_,
    Nat.mul_le_mul hEdeg Polynomial.natDegree_map_le,?_⟩
  · simpa only [hleading,eval_C] using ha
  · intro x hx
    have hpnt : Fin.cases (e x).2 (fun i => (e x).1 i + c i*(e x).2) =
        x ∘ testVariableEquiv.symm := (shearAssignment c).left_inv (x ∘ testVariableEquiv.symm)
    have hroot (j : Fin 4) :
        (map g (rename testVariableEquiv (H j))).eval
          (Fin.cases (e x).2 (fun i => (e x).1 i + c i*(e x).2)) = 0 := by
      rw [hpnt,map_test_rename,eval_rename]
      simpa [Function.comp_def] using hx j
    refine ⟨C₀.eval_eliminant_of_common_zero g (e x).1 (e x).2 hroot,?_⟩
    rw [show A = shearedPolynomial C₀.direction (rename testVariableEquiv (H 0)) from rfl,
      shearedPolynomial_map,shearedPolynomial_eval]
    exact hroot 0







end FourCubes.Minimum

end
