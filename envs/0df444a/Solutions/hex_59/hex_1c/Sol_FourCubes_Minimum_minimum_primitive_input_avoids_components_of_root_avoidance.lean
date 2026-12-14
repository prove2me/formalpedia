-- Prove2me | solution 1 for FourCubes.Minimum.minimum_primitive_input_avoids_components_of_root_avoidance
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:11:17.90321+00:00
-- url     : https://prove2.me/submissions/d8de5a5d-5d6f-4903-9698-42dd95a70323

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
import Mathlib.RingTheory.Polynomial.IntegralNormalization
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
import Definitions.hex_d6.hex_28.Def_FourCubesMinimum_FourCubes_MinimumHilbertNormalization
import Definitions.hex_b1.hex_40.Def_FourCubesMinimum_FourCubes_MinimumCoprimeCertificate
import Definitions.hex_86.hex_48.Def_FourCubesMinimum_FourCubes_MinimumRootAvoidance
import Theorems.hex_3a.hex_75.Thm_FourCubes_Minimum_fractionRing_finite_of_trdeg_le
import Theorems.hex_13.hex_30.Thm_FourCubes_Minimum_minimum_branch_component_trdeg_le
import Theorems.hex_c9.hex_00.Thm_FourCubes_Minimum_minimum_degree_one_branch_pole
import Theorems.hex_b8.hex_34.Thm_FourCubes_Minimum_minimum_high_degree_branch_test_obstruction
import Theorems.hex_eb.hex_1f.Thm_FourCubes_Minimum_minimum_nondominant_branch_obstruction
import Theorems.hex_7d.hex_ca.Thm_FourCubes_Minimum_minimum_ordinary_progression_no_common_factor
import Theorems.hex_48.hex_b9.Thm_FourCubes_Minimum_minimum_ordinary_test_no_fixed_prime
import Theorems.hex_65.hex_a4.Thm_FourCubes_Minimum_minimum_test_ordinary_no_rational_common_factor
import Theorems.hex_31.hex_b9.Thm_FourCubes_Minimum_pole_progression_of_nonpolynomial_branches

set_option autoImplicit false


section

namespace FourCubes.Minimum

open Algebra Cardinal MvPolynomial

private theorem trdeg_fraction_ring {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R] :
    trdeg K (FractionRing R) = trdeg K R := by
  letI : Algebra.IsAlgebraic R (FractionRing R) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  have h := trdeg_add_eq K R (A := FractionRing R)
  rw [trdeg_eq_zero (R := R) (A := FractionRing R),add_zero] at h
  exact h.symm

private theorem minimum_rational_table_trdeg : trdeg ℚ minimumRationalTableField = 9 := by
  rw [← minimum_rational_table_nine_variables.trdeg_eq, trdeg_fraction_ring,
    MvPolynomial.trdeg_of_isDomain]
  simp







end FourCubes.Minimum
end

section

namespace FourCubes.Minimum

open MvPolynomial

















/-- For the source dimensions used in the lower bound, a dominant
component gives a finite extension of the actual table field. -/
private theorem minimum_dominant_branch_embedding_finite {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0)) :
    letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
    FiniteDimensional minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P)) := by
  let i := minimumDominantBranchEmbedding a P hdom
  exact @fractionRing_finite_of_trdeg_le ℚ minimumRationalTableField (MinimumBranchCoordinateRing P)
    _ _ _ _ _ _ _ i.toRingHom.toAlgebra (IsScalarTower.of_algHom i)
    9 minimum_rational_table_trdeg (minimum_branch_component_trdeg_le P hsize)











end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial





private theorem minimum_ordinary_test_prime_avoids_a_coordinate (p : MvPolynomial TestVariable ℚ)
    (hp : Prime p) : ∃ j : Fin 4,
      ¬ p ∣ map (algebraMap ℤ ℚ) (minimumOrdinaryTestCoordinate j) := by
  by_contra! h
  apply hp.not_unit
  exact minimum_test_ordinary_no_rational_common_factor p (h 0) (h 1) (h 2) (h 3)



private theorem affinePolynomialSubstitution_eval {σ R : Type*} [CommRing R] (r s : σ → R) (M : R)
    (P : MvPolynomial σ R) :
    (affinePolynomialSubstitution r M P).eval s = P.eval (fun i => r i + M*s i) := by
  have h : (eval s).comp (affinePolynomialSubstitution r M) = eval (fun i => r i + M*s i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [affinePolynomialSubstitution]
    · intro i
      simp [affinePolynomialSubstitution]
  exact DFunLike.congr_fun h P







/-- Specialize the pole progression to the actual test family. This
gives both polynomial and local primitivity hypotheses on that progression. -/
private theorem minimum_test_pole_progression {ι : Type*} (branches : Finset ι)
    (inverse : ι → FractionRing (MvPolynomial TestVariable ℚ))
    (N : ℕ) (hN : N ≠ 0)
    (hpole : ∀ b ∈ branches, inverse b ∉ Set.range
      (algebraMap (MvPolynomial TestVariable ℚ) (FractionRing (MvPolynomial TestVariable ℚ)))) :
    ∃ (num den : ι → MvPolynomial TestVariable ℤ) (M : ℕ) (r : TestVariable → ℤ),
      M ≠ 0 ∧ N ∣ M ∧ (∀ i, r i ≡ minimumOrdinaryBaseInput i [ZMOD (N : ℤ)]) ∧
      (∀ b ∈ branches, den b ≠ 0 ∧
        algebraMap _ _ (map (algebraMap ℤ ℚ) (num b)) /
          algebraMap _ _ (map (algebraMap ℤ ℚ) (den b)) = inverse b) ∧
      (∀ p : MvPolynomial TestVariable ℚ,
        (∀ j, p ∣ map (algebraMap ℤ ℚ)
          (affinePolynomialSubstitution r (M : ℤ) (minimumOrdinaryTestCoordinate j))) →
        IsUnit p) ∧
      (∀ p : ℕ, p.Prime → ∃ t : TestVariable → ℤ, ∃ j,
        ¬ (p : ℤ) ∣ (affinePolynomialSubstitution r (M : ℤ) (minimumOrdinaryTestCoordinate j)).eval t) ∧
      ∀ (t : TestVariable → ℤ) b, b ∈ branches →
        ¬ ∃ u : ℤ, (num b).eval (fun i => r i + (M : ℤ)*t i) =
          (den b).eval (fun i => r i + (M : ℤ)*t i)*u := by
  obtain ⟨num,den,M,r,hM,hNM,hr,hfrac,hlocal,hexclude⟩ :=
    pole_progression_of_nonpolynomial_branches branches minimumOrdinaryTestCoordinate
      inverse minimumOrdinaryBaseInput N hN minimum_ordinary_test_no_fixed_prime
      minimum_ordinary_test_prime_avoids_a_coordinate hpole
  refine ⟨num,den,M,r,hM,hNM,hr,hfrac,minimum_ordinary_progression_no_common_factor r M
    (Int.natCast_ne_zero.mpr hM),?_,hexclude⟩
  simpa only [affinePolynomialSubstitution_eval] using hlocal

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial




/-- A finite family of small components can be simultaneously avoided at a
primitive test value, inside any prescribed base congruence class and
outside any prescribed proper polynomial zero set. -/
theorem _root_.solution
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} (B : Finset ι) (n : ι → ℕ)
    (a : (b : ι) → Fin 11 × Bool → MvPolynomial (Fin (n b)) ℚ)
    (P : (b : ι) → Ideal (MvPolynomial (Fin (n b)) ℚ))
    (hprime : ∀ b ∈ B, (P b).IsPrime)
    (hbase : ∀ b ∈ B, minimumTableIdeal ≤ Ideal.comap (aeval (a b)).toRingHom (P b))
    (hsize : ∀ b ∈ B, n b ≤ 9 ∨ (n b ≤ 10 ∧ ∃ Q ∈ P b, Q ≠ 0))
    (N : ℕ) (hN : N ≠ 0) (D : MinimumOrdinaryPolynomial) (hD : D ≠ 0) :
    ∃ s : TestVariable → ℤ,
      (∀ i, s i ≡ minimumOrdinaryBaseInput i [ZMOD (N : ℤ)]) ∧
      minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval s) ∧
      D.eval (fun j => (s j : ℚ)) ≠ 0 ∧ ∀ b ∈ B, ¬ minimumComponentHit (a b) (P b) s := by
  classical
  let Pole (b : ι) : Prop :=
    ∃ f : MinimumOrdinaryFunctionField,
      f ∉ Set.range (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField) ∧
      ∃ E : MinimumOrdinaryPolynomial, E ≠ 0 ∧
        ∀ (A B : MvPolynomial TestVariable ℤ), B ≠ 0 →
          algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
              (map (algebraMap ℤ ℚ) A) /
            algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
              (map (algebraMap ℤ ℚ) B) = f →
          ∀ s, E.eval (fun j => (s j : ℚ)) ≠ 0 → minimumComponentHit (a b) (P b) s →
            ∃ u : ℤ, A.eval s = B.eval s*u
  let Closed (b : ι) : Prop :=
    ∃ E : MinimumOrdinaryPolynomial, E ≠ 0 ∧
      ∀ s, minimumComponentHit (a b) (P b) s → E.eval (fun i => (s i : ℚ)) = 0
  let Root (b : ι) : Prop :=
    ∃ (Q : Polynomial MinimumOrdinaryPolynomial) (E : MinimumOrdinaryPolynomial),
      Irreducible (Q.map (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)) ∧
      1 < Q.natDegree ∧ E ≠ 0 ∧ ∀ s, minimumComponentHit (a b) (P b) s →
        E.eval (fun i => (s i : ℚ)) = 0 ∨ ∃ z : ℚ, (Q.map (eval (fun i => (s i : ℚ)))).eval z = 0
  have hsplit (b : ι) (hb : b ∈ B) : Pole b ∨ Closed b ∨ Root b := by
    letI := hprime b hb
    have hsmall := hsize b hb
    by_cases hd : Ideal.comap (aeval (a b)).toRingHom (P b) = minimumTableIdeal
    · letI := (minimumDominantBranchEmbedding (a b) (P b) hd).toRingHom.toAlgebra
      letI := minimum_dominant_branch_embedding_finite (a b) (P b) hd hsmall
      let d := Module.finrank minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing (P b)))
      have hpos : 0 < d := Module.finrank_pos
      by_cases hdeg : d = 1
      · exact Or.inl (minimum_degree_one_branch_pole (a b) (P b) hd (by rcases hsmall with h | h <;> omega) hdeg)
      · obtain ⟨Q,E,hQ,hdegree,hE,hroot⟩ := minimum_high_degree_branch_test_obstruction
          (a b) (P b) hd hsmall (show 1 < d by omega)
        refine Or.inr (Or.inr ⟨Q,E,hQ,hdegree,hE,fun s h => ?_⟩)
        by_cases hz : E.eval (fun i => (s i : ℚ)) = 0
        · exact Or.inl hz
        · obtain ⟨t,ht,hhit⟩ := h
          exact Or.inr (hroot _ _ ht hhit hz)
    · obtain ⟨E,hE,hex⟩ := minimum_nondominant_branch_obstruction (a b) (P b)
        (lt_of_le_of_ne (hbase b hb) (Ne.symm hd))
      exact Or.inr (Or.inl ⟨E,hE,fun s ⟨t,ht,hh⟩ => hex (fun i => (t i : ℚ)) s ht hh⟩)
  let C := B.filter Pole
  let L := B.filter (fun b => ¬ Pole b ∧ Closed b)
  let U := B.filter (fun b => ¬ Pole b ∧ ¬ Closed b)
  have hp (b : ι) (h : b ∈ C) : Pole b := (Finset.mem_filter.mp h).2
  have hl (b : ι) (h : b ∈ L) : Closed b := (Finset.mem_filter.mp h).2.2
  have hu (b : ι) (h : b ∈ U) : Root b := by
    obtain ⟨hb,hnp,hnl⟩ := Finset.mem_filter.mp h
    exact ((hsplit b hb).resolve_left hnp).resolve_left hnl
  choose f hf Ec hEc heq using hp
  choose El hEl hClosed using hl
  choose q Eq hq hdeg hEq hRoot using hu
  let poles (b : ι) : MinimumOrdinaryFunctionField := if h : b ∈ C then f b h else 0
  have hpol (b : ι) (hb : b ∈ C) :
      poles b ∉ Set.range (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField) := by
    simpa only [poles,dif_pos hb] using hf b hb
  obtain ⟨num,den,M,r,hM,hNM,hr,hfrac,_,hlocal,hexclude⟩ :=
    minimum_test_pole_progression C poles N hN hpol
  let ep (b : ι) : MinimumOrdinaryPolynomial :=
    if hc : b ∈ C then Ec b hc else if hl : b ∈ L then El b hl else if hu : b ∈ U then Eq b hu else 1
  let Q (b : ι) : Polynomial MinimumOrdinaryPolynomial := if h : b ∈ U then q b h else 0
  have hep (b : ι) : ep b ≠ 0 := by
    unfold ep
    split_ifs with hc hl hu
    exacts [hEc b hc,hEl b hl,hEq b hu,one_ne_zero]
  have hq' (x) (hx : x ∈ U.image Q) :
      Irreducible (x.map (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)) ∧
        1 < x.natDegree := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    simpa only [Q,dif_pos hb] using And.intro (hq b hb) (hdeg b hb)
  let E := D * ∏ b ∈ B, ep b
  have hE : E ≠ 0 := mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr fun b _ => hep b)
  have hloc : ∀ p : ℕ, p.Prime → ∃ t : TestVariable → ℤ, ∃ j,
      ¬ (p : ℤ) ∣ (minimumOrdinaryTestCoordinate j).eval (fun i => r i + (M : ℤ)*t i) := by
    simpa only [affinePolynomialSubstitution_eval] using hlocal
  obtain ⟨s,hs,hsprim,hsE,hroots⟩ := hRoots (U.image Q) hq' r M hM hloc E hE
  have hnone : eval (fun i => (s i : ℚ)) D ≠ 0 ∧
      ∀ b ∈ B, eval (fun i => (s i : ℚ)) (ep b) ≠ 0 := by
    simpa only [E,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] using hsE
  have hres (i : TestVariable) : s i ≡ minimumOrdinaryBaseInput i [ZMOD (N : ℤ)] :=
    ((hs i).of_dvd (Int.natCast_dvd_natCast.mpr hNM)).trans (hr i)
  refine ⟨s,hres,hsprim,hnone.1,fun b hb hhit => ?_⟩
  have hepb := hnone.2 b hb
  by_cases hbc : b ∈ C
  · have hex : (Ec b hbc).eval (fun i => (s i : ℚ)) ≠ 0 := by
      simpa only [ep,dif_pos hbc] using hepb
    have hshift (i : TestVariable) : ∃ t : ℤ, s i = r i + (M : ℤ)*t :=
      Int.modEq_iff_add_fac.mp (hs i).symm
    choose t ht using hshift
    have hs' : (fun i => r i + (M : ℤ)*t i) = s := (funext ht).symm
    have hmiss := hexclude t b hbc
    rw [hs'] at hmiss
    exact hmiss (heq b hbc _ _ (hfrac b hbc).1
      (by simpa only [poles,dif_pos hbc] using (hfrac b hbc).2) s hex hhit)
  · by_cases hbl : b ∈ L
    · have hne : (El b hbl).eval (fun i => (s i : ℚ)) ≠ 0 := by
        simpa only [ep,dif_neg hbc,dif_pos hbl] using hepb
      exact hne (hClosed b hbl s hhit)
    · have hbu : b ∈ U := by
        have hnp : ¬ Pole b := fun h => hbc (Finset.mem_filter.mpr ⟨hb,h⟩)
        have hnl : ¬ Closed b := fun h => hbl (Finset.mem_filter.mpr ⟨hb,hnp,h⟩)
        exact Finset.mem_filter.mpr ⟨hb,hnp,hnl⟩
      rcases hRoot b hbu s hhit with hz | ⟨z,hz⟩
      · have hne : (Eq b hbu).eval (fun i => (s i : ℚ)) ≠ 0 := by
          simpa only [ep,dif_neg hbc,dif_neg hbl,dif_pos hbu] using hepb
        exact hne hz
      · have hnr := hroots (Q b) (Finset.mem_image_of_mem Q hbu) z
        simp only [Q,dif_pos hbu] at hnr
        exact hnr hz








end FourCubes.Minimum

end
