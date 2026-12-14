-- Prove2me | solution 1 for FourCubes.Minimum.integral_pole_residue_of_finite_extension
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:00:04.78409+00:00
-- url     : https://prove2.me/submissions/809851a6-b5e1-4ee8-8ed0-d7e52c2df7b9

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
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
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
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
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Theorems.hex_7e.hex_f6.Thm_FourCubes_Minimum_pole_residue_of_integral_generator
import Theorems.hex_e6.hex_eb.Thm_FourCubes_Minimum_scaled_inverse_of_rational_representation

set_option autoImplicit false


section


namespace FourCubes.Minimum

open Polynomial

private theorem int_polynomial_representation {K : Type*} [Field K] [Algebra ℚ K]
    (α : K) (p : ℚ[X]) :
    ∃ (d : ℤ) (P : ℤ[X]), d ≠ 0 ∧ aeval α P = (d : K) * aeval α p := by
  let M := nonZeroDivisors ℤ
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec M p
  refine ⟨d, IsLocalization.integerNormalization M p, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
  change (IsLocalization.integerNormalization M p).map (algebraMap ℤ ℚ) = (d : ℤ) • p at he
  have hh := congrArg (aeval α : ℚ[X] →ₐ[ℚ] K) he
  have hmap (P : ℤ[X]) : aeval α (P.map (algebraMap ℤ ℚ)) = aeval α P := by
    rw [aeval_def, aeval_def, eval₂_map, IsScalarTower.algebraMap_eq ℤ ℚ K]
  rw [hmap, map_zsmul, zsmul_eq_mul] at hh
  exact hh

private theorem integral_primitive_element {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] :
    ∃ α : K, IsIntegral ℤ α ∧ IntermediateField.adjoin ℚ {α} = ⊤ := by
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element ℚ K
  have hβint : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  let g := minpoly ℚ β
  let M := nonZeroDivisors ℤ
  let P := IsLocalization.integerNormalization M g
  obtain ⟨d, hd, hmap⟩ := IsLocalization.integerNormalization_spec M g
  change P.map (algebraMap ℤ ℚ) = (d : ℤ) • g at hmap
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hPne : P ≠ 0 := by
    intro hp
    have hprod : (d : ℤ) • g = 0 := by rw [← hmap, hp, Polynomial.map_zero]
    exact (smul_ne_zero hd0 (minpoly.ne_zero hβint)) hprod
  have hzero : aeval β P = 0 := by
    have h := congrArg (aeval β : ℚ[X] →ₐ[ℚ] K) hmap
    have he : aeval β (P.map (algebraMap ℤ ℚ)) = aeval β P := by
      rw [aeval_def, aeval_def, eval₂_map, IsScalarTower.algebraMap_eq ℤ ℚ K]
    rw [he, map_zsmul, show aeval β g = 0 from minpoly.aeval ℚ β, smul_zero] at h
    exact h
  let α : K := (P.leadingCoeff : K) * β
  refine ⟨α, ?_, ?_⟩
  · simpa [α, zsmul_eq_mul] using isIntegral_leadingCoeff_smul P β hzero
  · let L := IntermediateField.adjoin ℚ ({α} : Set K)
    have hα : α ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    let c : ℚ := P.leadingCoeff
    have hc0 : c ≠ 0 := by
      exact Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hPne)
    have hc : algebraMap ℚ K c ∈ L := L.algebraMap_mem c
    have hcne : algebraMap ℚ K c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hc0
    have he : α / algebraMap ℚ K c = β := by
      apply (div_eq_iff hcne).mpr
      simp [α, c, mul_comm]
    have hmem : β ∈ L := he ▸ L.div_mem hα hc
    have hle := (IntermediateField.adjoin_le_iff (F := ℚ)).mpr (Set.singleton_subset_iff.mpr hmem)
    exact le_antisymm le_top (hβ ▸ hle)



private theorem map_clearedSubstitution {σ K : Type*} [CommRing K]
    (f : ℤ[X] →+* K) (d : ℤ) (A : σ → ℤ[X]) (x : σ → K)
    (hx : ∀ i, f (A i) = f (C d) * x i) (P : MvPolynomial σ ℤ) :
    f (clearedSubstitution d A P) =
      f (C d) ^ P.totalDegree * P.eval₂ (f.comp C) x := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  simp only [clearedSubstitution, map_sum, map_mul, map_prod, map_pow, RingHom.comp_apply, hx]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd := MvPolynomial.le_totalDegree hm
  change f (C (P.coeff m)) * (f (C d) ^ m.sum (fun _ e => e) *
    ∏ i ∈ m.support, x i ^ m i) * f (C d) ^ (P.totalDegree - m.sum (fun _ e => e)) = _
  have hpow : f (C d) ^ m.sum (fun _ e => e) *
      f (C d) ^ (P.totalDegree - m.sum (fun _ e => e)) = f (C d) ^ P.totalDegree := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  linear_combination (f (C (P.coeff m)) * ∏ i ∈ m.support, x i ^ m i) * hpow

private theorem rational_representation_of_primitive {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (α : K) (hα : IntermediateField.adjoin ℚ {α} = ⊤) (x : K) :
    ∃ P : ℚ[X], aeval α P = x := by
  have hx : x ∈ IntermediateField.adjoin ℚ ({α} : Set K) := by rw [hα]; exact trivial
  rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_toSubalgebra,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  exact hx

private theorem integral_coordinate_numerators {σ K : Type*} [Fintype σ] [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (α : K) (hα : IntermediateField.adjoin ℚ {α} = ⊤) (x : σ → K) :
    ∃ (d : ℤ) (A : σ → ℤ[X]), d ≠ 0 ∧ ∀ i, aeval α (A i) = (d : K) * x i := by
  classical
  choose P hP using fun i => rational_representation_of_primitive α hα (x i)
  choose c N hc hN using fun i => int_polynomial_representation α (P i)
  let d := ∏ i, c i
  let A (i : σ) := C (∏ j ∈ Finset.univ.erase i, c j) * N i
  refine ⟨d,A,Finset.prod_ne_zero_iff.mpr (fun i _ => hc i), fun i => ?_⟩
  simp only [A, map_mul, aeval_C, algebraMap_int_eq, hN, hP, ← mul_assoc]
  change ((↑(∏ j ∈ Finset.univ.erase i, c j) : K) * ↑(c i))*x i = (d : K)*x i
  rw [← Int.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

/-- An algebraic zero of an integral denominator, with two prescribed
nonzero evaluations, yields the same conditions modulo a fresh prime. -/
theorem _root_.solution {σ K : Type*} [Fintype σ] [Field K]
    [Algebra ℚ K] [FiniteDimensional ℚ K]
    (den num target : MvPolynomial σ ℤ) (x : σ → K) (m : ℤ) (hm : m ≠ 0)
    (hd : MvPolynomial.aeval x den = 0) (hn : MvPolynomial.aeval x num ≠ 0)
    (ht : MvPolynomial.aeval x target ≠ 0) :
    ∃ (p : ℕ) (r : σ → ℤ), p.Prime ∧ ¬ (p : ℤ) ∣ m ∧
      (p : ℤ) ∣ den.eval r ∧ ¬ (p : ℤ) ∣ num.eval r ∧ ¬ (p : ℤ) ∣ target.eval r := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  obtain ⟨α,hα,hprim⟩ := integral_primitive_element (K := K)
  obtain ⟨d,A,hd0,hA⟩ := integral_coordinate_numerators α hprim x
  let Q := clearedSubstitution d A
  have hval (P : MvPolynomial σ ℤ) :
      aeval α (Q P) = (d : K) ^ P.totalDegree * MvPolynomial.aeval x P := by
    have he (z : ℤ) : aeval α (C z) = (z : K) := by simp
    have hf : ((aeval α : ℤ[X] →ₐ[ℤ] K).toRingHom).comp C = Int.castRingHom K := by
      apply RingHom.ext
      exact he
    let f := (aeval α : ℤ[X] →ₐ[ℤ] K).toRingHom
    have hfd : f (C d) = (d : K) := he d
    have hfe := map_clearedSubstitution f d A x (fun i => hfd.symm ▸ hA i) P
    rw [show f.comp C = Int.castRingHom K from hf, hfd] at hfe
    simpa only [f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def,
      algebraMap_int_eq] using hfe
  have hfne (P : MvPolynomial σ ℤ) (hp : MvPolynomial.aeval x P ≠ 0) : aeval α (Q P) ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hd0)) hp
  have rep (P : MvPolynomial σ ℤ) (hp : MvPolynomial.aeval x P ≠ 0) :
      ∃ (I : ℤ[X]) (c : ℤ), c ≠ 0 ∧ aeval α (Q P) * aeval α I = (c : K) := by
    obtain ⟨u,hu⟩ := rational_representation_of_primitive α hprim (aeval α (Q P))⁻¹
    exact scaled_inverse_of_rational_representation α _ u (by rw [hu, mul_inv_cancel₀ (hfne P hp)])
  obtain ⟨I,c,hc,hI⟩ := rep num hn
  obtain ⟨J,e,he,hJ⟩ := rep target ht
  let M := m*d*c*e
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hm hd0) hc) he
  have hcM : c ∣ M := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have heM : e ∣ M := dvd_mul_left _ _
  obtain ⟨s,p,hp,havoid,hden,hnum,htarget⟩ := pole_residue_of_integral_generator α hα
    (Q den) (Q num) (Q target) I J M c e hM hcM heM (by rw [hval, hd, mul_zero]) hI hJ
  letI : Fact p.Prime := ⟨hp⟩
  let f : ℤ[X] →+* ZMod p := (Int.castRingHom (ZMod p)).comp (evalRingHom s)
  have hf (z : ℤ[X]) : f z = (↑(z.eval s) : ZMod p) := rfl
  have hpd : ¬ (p : ℤ) ∣ d := fun h => havoid (dvd_trans h
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _))
  have hdne : f (C d) ≠ 0 := by
    rw [hf, eval_C]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hpd
  let r (i : σ) : ℤ := ((f (A i)) / f (C d)).val
  have hr (i : σ) : (r i : ZMod p) = (f (A i)) / f (C d) := by
    simp only [r, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hreduce (P : MvPolynomial σ ℤ) :
      (p : ℤ) ∣ (Q P).eval s ↔ (p : ℤ) ∣ P.eval r := by
    have evalQ := map_clearedSubstitution f d A (fun i => (r i : ZMod p)) (fun i => by
      change f (A i) = f (C d) * (r i : ZMod p)
      rw [hr, mul_comm (f (C d)), div_mul_cancel₀ _ hdne]) P
    have hmod : f.comp C = Int.castRingHom (ZMod p) := by
      apply RingHom.ext
      intro a
      rw [RingHom.comp_apply, hf, eval_C]
      rfl
    have hrEval : P.eval₂ (Int.castRingHom (ZMod p)) (fun i => (r i : ZMod p)) =
        (P.eval r : ZMod p) := by
      exact (MvPolynomial.eval₂_comp (Int.castRingHom (ZMod p)) r P).symm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← hf, evalQ, hmod, hrEval, mul_eq_zero, or_iff_right (pow_ne_zero _ hdne)]
  exact ⟨p,r,hp,fun h => havoid (dvd_trans h (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)),
    (hreduce den).mp hden, mt (hreduce num).mpr hnum, mt (hreduce target).mpr htarget⟩









end FourCubes.Minimum

end
