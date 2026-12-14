-- Prove2me | solution 1 for FourCubes.Minimum.minimum_primitive_integer_valued_cover_parameters_of_root_avoidance
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:14:53.387483+00:00
-- url     : https://prove2.me/submissions/48d0a2f7-112f-4aba-b5fd-8e77dff7b8e7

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
import Definitions.hex_f7.hex_d8.Def_FourCubesMinimum_FourCubes_MinimumCoverVariants
import Theorems.hex_a4.hex_91.Thm_FourCubes_Minimum_minimum_integer_valued_quadruple_residue
import Theorems.hex_e6.hex_3f.Thm_FourCubes_Minimum_minimum_prime_primitive_bezout
import Theorems.hex_85.hex_70.Thm_FourCubes_Minimum_minimum_primitive_integer_cover_parameters_of_root_avoidance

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













private theorem cubeSum_map [CommRing R] [CommRing S] (f : R →+* S) (q : Quadruple R) :
    (q.map f).cubeSum = f q.cubeSum := by
  simp [map, cubeSum]

end Quadruple



section Formula

variable {R : Type*} [CommRing R]






























































end Formula








































end FourCubes

end

section

/-!
# The exact content of the auxiliary cubic

Here "content" means the positive gcd of the coordinates at an integer point.
The identities and gcd computations are in the ordinary integers.
-/

namespace FourCubes





private theorem igcd_nonneg (a b : ℤ) : 0 ≤ igcd a b := Int.natCast_nonneg _

private theorem igcd_left (a b : ℤ) : igcd a b ∣ a := Int.gcd_dvd_left a b

private theorem igcd_right (a b : ℤ) : igcd a b ∣ b := Int.gcd_dvd_right a b

private theorem dvd_igcd {d a b : ℤ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ igcd a b :=
  Int.dvd_coe_gcd ha hb

private theorem dvd_igcd_iff {d a b : ℤ} : d ∣ igcd a b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun h => ⟨h.trans (igcd_left a b), h.trans (igcd_right a b)⟩,
    fun h => dvd_igcd h.1 h.2⟩


















namespace Quadruple



private theorem dvd_content_iff {d : ℤ} {q : Quadruple ℤ} :
    d ∣ q.content ↔ d ∣ q.x ∧ d ∣ q.y ∧ d ∣ q.z ∧ d ∣ q.w := by
  simp only [content, dvd_igcd_iff, and_assoc]

private theorem content_nonneg (q : Quadruple ℤ) : 0 ≤ q.content := igcd_nonneg _ _





end Quadruple

namespace Recovery







































end Recovery
end FourCubes

end

section

namespace FourCubes.Minimum

open MvPolynomial









private theorem minimum_eval_cast_quadruple {σ R : Type*} [CommRing R] (f : Quadruple (MvPolynomial σ ℤ))
    (t : σ → ℤ) :
    (f.map (map (Int.castRingHom R))).map (eval fun i => (t i : R)) =
      (f.map (eval t)).map (Int.castRingHom R) := by
  have h (G : MvPolynomial σ ℤ) : (map (Int.castRingHom R) G).eval (fun i => (t i : R)) =
      (Int.castRingHom R) (G.eval t) := by
    rw [eval_map]
    exact (eval₂_comp (Int.castRingHom R) t G).symm
  apply Quadruple.ext <;> exact h _










end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial



private theorem minimum_permute_quadruple_map {R S : Type*} (f : R → S)
    (π : Equiv.Perm (Fin 4)) (q : Quadruple R) :
    (minimumPermuteQuadruple π q).map f = minimumPermuteQuadruple π (q.map f) := by
  have h (i : Fin 4) : f ((![q.x,q.y,q.z,q.w] : Fin 4 → R) i) =
      (![f q.x,f q.y,f q.z,f q.w] : Fin 4 → S) i := by
    fin_cases i <;> rfl
  apply Quadruple.ext <;> exact h _

private theorem minimum_permute_quadruple_cubeSum {R : Type*} [CommRing R]
    (π : Equiv.Perm (Fin 4)) (q : Quadruple R) :
    (minimumPermuteQuadruple π q).cubeSum = q.cubeSum := by
  let x : Fin 4 → R := ![q.x,q.y,q.z,q.w]
  have hs := Equiv.sum_comp π (fun i => (x i)^3)
  simpa [x, minimumPermuteQuadruple, Quadruple.cubeSum, Fin.sum_univ_four, add_assoc] using hs

private theorem minimum_prime_primitive_iff_content_one (q : Quadruple ℤ) :
    minimumPrimePrimitive ![q.x,q.y,q.z,q.w] ↔ q.content = 1 := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,hab⟩ := minimum_prime_primitive_bezout q h
    obtain ⟨hx,hy,hz,hw⟩ := Quadruple.dvd_content_iff.mp (dvd_refl q.content)
    have hdiv := Int.dvd_add (Int.dvd_add (Int.dvd_add (dvd_mul_of_dvd_right hx a)
      (dvd_mul_of_dvd_right hy b)) (dvd_mul_of_dvd_right hz c)) (dvd_mul_of_dvd_right hw d)
    exact Int.dvd_antisymm q.content_nonneg (by decide) (hab ▸ hdiv) (one_dvd _)
  · intro h p hp
    by_contra! hdiv
    have hd : (p : ℤ) ∣ q.content := Quadruple.dvd_content_iff.mpr ⟨hdiv 0,hdiv 1,hdiv 2,hdiv 3⟩
    rw [h] at hd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((1 : ℕ) : ℤ) from hd))


/-- Over the rationals, a cubic identity on all integer inputs is a
polynomial identity. This matches the pointwise cover condition in v1.1. -/
private theorem minimum_rational_cubeSum_identity {σ : Type*}
    (f : Quadruple (MvPolynomial σ ℚ))
    (hf : ∀ t : σ → ℤ, (f.map (eval fun i => (t i : ℚ))).cubeSum = 0) :
    f.cubeSum = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℚ))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective)
  intro s hs
  simp only [Set.mem_pi,Set.mem_univ,true_implies,Set.mem_range] at hs
  choose t ht using hs
  rw [← show (fun i => (t i : ℚ)) = s from funext ht,map_zero,← Quadruple.cubeSum_map]
  exact hf t

private theorem minimum_integer_cubeSum_identity {σ : Type*}
    (f : Quadruple (MvPolynomial σ ℤ))
    (hf : ∀ t : σ → ℤ, (f.map (eval t)).cubeSum = 0) :
    f.cubeSum = 0 := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  rw [map_zero,← Quadruple.cubeSum_map]
  apply minimum_rational_cubeSum_identity
  intro t
  rw [minimum_eval_cast_quadruple,Quadruple.cubeSum_map,hf,map_zero]

/-- The primitive lower bound also holds for covers up to permutation. -/
private theorem minimum_primitive_permuted_integer_cover_parameters_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℤ))
    (hf : ∀ (b : ι) (t : Fin (n b) → ℤ), ((f b).map (eval t)).cubeSum = 0)
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 → q.content = 1 →
      ∃ (b : ι) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        minimumPermuteQuadruple π ((f b).map (eval t)) = q) :
    ∃ b : ι, 10 ≤ n b := by
  obtain ⟨b,hb⟩ := minimum_primitive_integer_cover_parameters_of_root_avoidance hRoots
    (fun b : ι × Equiv.Perm (Fin 4) => n b.1) (fun b => minimumPermuteQuadruple b.2 (f b.1))
    (fun b => (minimum_permute_quadruple_cubeSum _ _).trans (minimum_integer_cubeSum_identity (f b.1) (hf b.1))) (by
      intro q hq hprim
      obtain ⟨b,t,π,hh⟩ := hcover q hq ((minimum_prime_primitive_iff_content_one q).mp hprim)
      exact ⟨(b,π),t,Or.inl ((minimum_permute_quadruple_map _ _ _).trans hh)⟩)
  exact ⟨b.1,hb⟩







end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial









private theorem minimum_cast_quadruple_injective :
    Function.Injective (Quadruple.map (Int.castRingHom ℚ)) := by
  intro q v h
  exact Quadruple.ext
    (Int.cast_injective (congrArg Quadruple.x h))
    (Int.cast_injective (congrArg Quadruple.y h))
    (Int.cast_injective (congrArg Quadruple.z h))
    (Int.cast_injective (congrArg Quadruple.w h))

/-- The primitive lower bound for integer-valued rational polynomial
covers, with permutation of the output allowed. -/
theorem _root_.solution
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℚ))
    (hf : ∀ (b : ι) (t : Fin (n b) → ℤ), ((f b).map (eval fun i => (t i : ℚ))).cubeSum = 0)
    (hvalues : ∀ (b : ι) (t : Fin (n b) → ℤ), ∃ v : Quadruple ℤ,
      (f b).map (eval fun i => (t i : ℚ)) = v.map (Int.castRingHom ℚ))
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 → q.content = 1 →
      ∃ (b : ι) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        minimumPermuteQuadruple π ((f b).map (eval fun i => (t i : ℚ))) =
          q.map (Int.castRingHom ℚ)) :
    ∃ b : ι, 10 ≤ n b := by
  classical
  choose M G hG hres using fun b => minimum_integer_valued_quadruple_residue (f b)
    (minimum_rational_cubeSum_identity (f b) (hf b)) (hvalues b)
  let I := Σ b : ι, Fin (n b) → Fin (M b)
  obtain ⟨b,hb⟩ := minimum_primitive_permuted_integer_cover_parameters_of_root_avoidance hRoots
    (fun b : I => n b.1) (fun b => G b.1 b.2) (fun b t => by rw [Quadruple.cubeSum_map,hG,map_zero]) (by
      intro q hq hp
      obtain ⟨b,t,π,hh⟩ := hcover q hq hp
      obtain ⟨r,u,hr⟩ := hres b t
      refine ⟨⟨b,r⟩,u,π,minimum_cast_quadruple_injective ?_⟩
      rw [minimum_permute_quadruple_map,hr,hh])
  exact ⟨b.1,hb⟩







end FourCubes.Minimum

end
