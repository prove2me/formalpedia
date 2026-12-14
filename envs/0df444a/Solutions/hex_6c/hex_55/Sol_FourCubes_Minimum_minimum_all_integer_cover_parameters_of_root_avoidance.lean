-- Prove2me | solution 1 for FourCubes.Minimum.minimum_all_integer_cover_parameters_of_root_avoidance
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:13:56.690324+00:00
-- url     : https://prove2.me/submissions/9945114b-23a6-4a91-9f0d-1e9c6c3856e8

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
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
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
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
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.ScaleRoots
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
import Definitions.hex_39.hex_41.Def_FourCubesMinimum_FourCubes_MinimumPairSumContent
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_30.hex_c7.Def_FourCubesMinimum_FourCubes_MinimumContent
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity
import Definitions.hex_04.hex_04.Def_FourCubesMinimum_FourCubes_MinimumCoprimeSieve
import Definitions.hex_d6.hex_28.Def_FourCubesMinimum_FourCubes_MinimumHilbertNormalization
import Definitions.hex_b1.hex_40.Def_FourCubesMinimum_FourCubes_MinimumCoprimeCertificate
import Definitions.hex_86.hex_48.Def_FourCubesMinimum_FourCubes_MinimumRootAvoidance
import Definitions.hex_f8.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumPrimitiveCover
import Definitions.hex_e4.hex_7b.Def_FourCubesMinimum_FourCubes_MinimumIntegerCover
import Theorems.hex_60.hex_63.Thm_FourCubes_Minimum_exists_inert_prime_gt
import Theorems.hex_07.hex_07.Thm_FourCubes_Minimum_finite_minimum_integer_cover_rational_table_on_open
import Theorems.hex_9d.hex_65.Thm_FourCubes_Minimum_minimum_inert_content_hit
import Theorems.hex_b0.hex_23.Thm_FourCubes_Minimum_minimum_integer_polynomial_content
import Theorems.hex_d5.hex_94.Thm_FourCubes_Minimum_minimum_ordinary_inert_base_sums
import Theorems.hex_e6.hex_3f.Thm_FourCubes_Minimum_minimum_prime_primitive_bezout
import Theorems.hex_2c.hex_02.Thm_FourCubes_Minimum_minimum_primitive_input_avoids_table_maps_of_root_avoidance
import Theorems.hex_72.hex_c0.Thm_FourCubes_Minimum_minimum_residual_inert_bound
import Theorems.hex_61.hex_2d.Thm_FourCubes_Minimum_minimum_table_principal_open
import Theorems.hex_34.hex_7a.Thm_FourCubes_Minimum_minimum_test_ordinary_conjugation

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



private theorem cubeSum_map [CommRing R] [CommRing S] (f : R →+* S) (q : Quadruple R) :
    (q.map f).cubeSum = f q.cubeSum := by
  simp [map, cubeSum]

end Quadruple



section Formula

variable {R : Type*} [CommRing R]


































private theorem cubic_cubeSum (v : Triple R) : (cubic v).cubeSum = 0 := by
  simp only [cubic, Quadruple.cubeSum]
  ring



























end Formula








































end FourCubes

end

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

private theorem minimumTestH_cubeSum : minimumTestH.cubeSum = 0 := by
  have h : (minimumTestL p2m_FourCubes_MinimumTestFamily_E)^3 * minimumTestH.cubeSum = 0 := by
    rw [← Quadruple.cubeSum_scale, minimumTestH_mul_L, cubic_cubeSum]
  have hL : minimumTestL p2m_FourCubes_MinimumTestFamily_E ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero _)
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hL)









section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)























end ShiftedCoordinates

section ExceptionalPencils











end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)















































































end CoefficientField

section OrdinaryCoordinates



























































private theorem minimum_test_ordinary_coefficients :
    minimumTestHOrdinary.map (map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E)) = minimumTestH.map ordinarySub := by
  let q := minimumTestH.map ordinarySub
  have h : q.map coefficientConj = q := minimum_test_ordinary_conjugation
  apply Quadruple.ext
  · exact map_integralCoefficients q.x (congrArg Quadruple.x h)
  · exact map_integralCoefficients q.y (congrArg Quadruple.y h)
  · exact map_integralCoefficients q.z (congrArg Quadruple.z h)
  · exact map_integralCoefficients q.w (congrArg Quadruple.w h)

private theorem minimum_test_ordinary_cubeSum : minimumTestHOrdinary.cubeSum = 0 := by
  apply (map_injective (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) (Int.cast_injective (α := p2m_FourCubes_MinimumTestFamily_E)))
  rw [← Quadruple.cubeSum_map, minimum_test_ordinary_coefficients, Quadruple.cubeSum_map,
    minimumTestH_cubeSum, map_zero, map_zero]

































end OrdinaryCoordinates

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial














private theorem minimum_ordinary_test_primitive (s : TestVariable → ℤ)
    (h : minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval s)) :
    let H := minimumTestHOrdinary.map (eval s)
    minimumPrimePrimitive ![H.x,H.y,H.z,H.w] := by
  let H := minimumTestHOrdinary.map (eval s)
  have he : (![H.x,H.y,H.z,H.w] : Fin 4 → ℤ) =
      fun j => (minimumOrdinaryTestCoordinate j).eval s := by
    funext j
    fin_cases j <;> rfl
  change minimumPrimePrimitive ![H.x,H.y,H.z,H.w]
  rwa [he]





end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial





/-- A finite polynomial cover of all integer solutions has a map with at
least eleven parameters, given the two upstream density theorems. -/
theorem _root_.solution
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℤ))
    (hf : ∀ b, (f b).cubeSum = 0)
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 →
      ∃ (b : ι) (t : Fin (n b) → ℤ), (f b).map (eval t) = q) :
    ∃ b : ι, 11 ≤ n b := by
  classical
  by_contra! hn
  letI := Fintype.ofFinite ι
  choose D v hfac hcube hprimitive using fun b => minimum_integer_polynomial_content (f b) (hf b)
  choose bound hbound using fun b => minimum_residual_inert_bound (v b) (hcube b) (hprimitive b)
  let shapeBound (b : ι) := max (bound b) ((D b).coeff 0).natAbs
  obtain ⟨p,hp,hp3,hpbound⟩ := exists_inert_prime_gt (max 19 (Finset.univ.sup shapeBound))
  have hp19 : 19 < p := (le_max_left _ _).trans_lt hpbound
  have hpShape (b : ι) : shapeBound b < p :=
    ((Finset.le_sup (s := Finset.univ) (f := shapeBound) (Finset.mem_univ b)).trans
      (le_max_right _ _)).trans_lt hpbound
  choose family hfamily using fun b => finite_minimum_integer_cover_rational_table_on_open (v b) (hcube b)
  let K := { b : ι // ∀ c : ℤ, D b ≠ C c }
  let I := Σ b : K, ↥(family b.val) × Bool
  let a (j : I) (i : Fin 11 × Bool) := j.2.1.val i.1 i.2
  let Q (j : I) := map (algebraMap ℤ ℚ) (D j.1.val) - C (minimumSignedPrime p j.2.2 : ℚ)
  let J (j : I) := Ideal.span {Q j}
  have hQ (j : I) : Q j ≠ 0 := by
    intro h
    apply j.1.property (minimumSignedPrime p j.2.2)
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ))
    rw [map_C]
    exact sub_eq_zero.mp h
  obtain ⟨E,hE,hopen⟩ := minimum_table_principal_open
  obtain ⟨s,hres,hs,he,hno⟩ := minimum_primitive_input_avoids_table_maps_of_root_avoidance hRoots
    (fun j : I => n j.1.val) a J
    (fun j => Or.inr ⟨Nat.le_of_lt_succ (hn j.1.val),Q j,Ideal.subset_span (Set.mem_singleton _),hQ j⟩)
    p hp.ne_zero E hE
  let q := minimumTestHOrdinary.map (eval s)
  have hq : q.cubeSum = 0 := by
    dsimp only [q]
    rw [Quadruple.cubeSum_map,minimum_test_ordinary_cubeSum,map_zero]
  have hprim : minimumPrimePrimitive ![q.x,q.y,q.z,q.w] := minimum_ordinary_test_primitive s hs
  have hscaled : (q.scale (p : ℤ)).cubeSum = 0 := by rw [Quadruple.cubeSum_scale,hq,mul_zero]
  obtain ⟨b,t,ht⟩ := hcover _ hscaled
  obtain ⟨hL,hR,hS⟩ := minimum_ordinary_inert_base_sums p hp19 s hres
  obtain ⟨hc,hval⟩ := minimum_inert_content_hit (f b) (v b) (D b) (hfac b) hp
    ((le_max_right _ _).trans_lt (hpShape b)) t q
    (hbound b p hp hp3 ((le_max_left _ _).trans_lt (hpShape b)) t)
    hL hR hS (minimum_prime_primitive_bezout q hprim) ht
  obtain ⟨G,hG,hvalue⟩ := hfamily b t s hprim (hopen s he) (hval.imp And.right And.right)
  obtain ⟨k,hk⟩ : ∃ k, (D b).eval t = minimumSignedPrime p k := by
    rcases hval with hp | hp
    · exact ⟨false,hp.1⟩
    · exact ⟨true,hp.1⟩
  let j : I := ⟨⟨b,hc⟩,⟨G,hG⟩,k⟩
  have hJ : J j ≤ RingHom.ker (eval fun i => (t i : ℚ)) := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    apply RingHom.mem_ker.mpr
    change (eval fun i => (t i : ℚ)) (map (algebraMap ℤ ℚ) (D b) - C (minimumSignedPrime p k : ℚ)) = 0
    rw [map_sub,eval_C,eval_map]
    change eval₂ (algebraMap ℤ ℚ) ((algebraMap ℤ ℚ) ∘ t) (D b) - _ = 0
    rw [← eval₂_comp,hk]
    exact sub_self _
  exact hno j t hJ (fun i => hvalue i.1 i.2)



end FourCubes.Minimum

end
