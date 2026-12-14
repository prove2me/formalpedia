-- Prove2me | solution 1 for FourCubes.Minimum.minimum_integer_valued_quadruple_residue
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:59:16.088355+00:00
-- url     : https://prove2.me/submissions/9cb8e7e7-9655-4355-9300-7e3a8a4d5e53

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
import Theorems.hex_3a.hex_d9.Thm_FourCubes_Minimum_minimum_integer_valued_polynomial_residue
import Theorems.hex_27.hex_9e.Thm_FourCubes_Minimum_mvPolynomial_clear_denominator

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

namespace FourCubes.Minimum

open MvPolynomial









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









end FourCubes.Minimum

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





/-- A common denominator suffices for all four coordinates. -/
private theorem minimum_quadruple_common_denominator {σ : Type*} (q : Quadruple (MvPolynomial σ ℚ)) :
    ∃ (M : ℕ) (G : Quadruple (MvPolynomial σ ℤ)), M ≠ 0 ∧
      G.map (map (Int.castRingHom ℚ)) = q.scale (C (M : ℚ)) := by
  let c : Fin 4 → MvPolynomial σ ℚ := ![q.x,q.y,q.z,q.w]
  choose d hd g hg using fun i => mvPolynomial_clear_denominator (R := ℤ) (c i)
  let D : ℤ := ∏ i, d i
  let M := D.natAbs
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hM : M ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have hdiv (i : Fin 4) : d i ∣ (M : ℤ) :=
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i)).trans Int.dvd_natAbs_self
  choose k hk using hdiv
  let G (i : Fin 4) := C (k i)*g i
  have hG (i : Fin 4) : map (Int.castRingHom ℚ) (G i) = C (M : ℚ)*c i := by
    change map (Int.castRingHom ℚ) (C (k i)*g i) = _
    rw [map_mul,map_C,show map (Int.castRingHom ℚ) (g i) = _ from hg i, ← mul_assoc, ← C_mul]
    congr 2
    change (k i : ℚ)*(d i : ℚ) = (M : ℚ)
    exact_mod_cast (mul_comm (k i) (d i)).trans (hk i).symm
  exact ⟨M,⟨G 0,G 1,G 2,G 3⟩,hM,Quadruple.ext (hG 0) (hG 1) (hG 2) (hG 3)⟩

/-- Each residue class of an integer-valued rational polynomial formula
has an integral polynomial formula with the same parameter count. -/
theorem _root_.solution {σ : Type*}
    (q : Quadruple (MvPolynomial σ ℚ)) (hcube : q.cubeSum = 0)
    (hvalues : ∀ t : σ → ℤ, ∃ v : Quadruple ℤ,
      q.map (eval fun i => (t i : ℚ)) = v.map (Int.castRingHom ℚ)) :
    ∃ (M : ℕ) (G : (σ → Fin M) → Quadruple (MvPolynomial σ ℤ)),
      (∀ r, (G r).cubeSum = 0) ∧
      ∀ t : σ → ℤ, ∃ (r : σ → Fin M) (u : σ → ℤ),
        ((G r).map (eval u)).map (Int.castRingHom ℚ) = q.map (eval fun i => (t i : ℚ)) := by
  obtain ⟨M,g,hM,hg⟩ := minimum_quadruple_common_denominator q
  let rZ (r : σ → Fin M) (i : σ) : ℤ := (r i : ℕ)
  let α (r : σ → Fin M) := affinePolynomialSubstitution (fun i => ((r i : ℕ) : ℚ)) (M : ℚ)
  have hG (r : σ → Fin M) : ∃ G : Quadruple (MvPolynomial σ ℤ),
      G.map (map (Int.castRingHom ℚ)) = q.map (α r) := by
    obtain ⟨v,hv⟩ := hvalues (rZ r)
    obtain ⟨x,hx⟩ := minimum_integer_valued_polynomial_residue q.x M hM g.x
      (congrArg Quadruple.x hg) (rZ r) v.x (congrArg Quadruple.x hv)
    obtain ⟨y,hy⟩ := minimum_integer_valued_polynomial_residue q.y M hM g.y
      (congrArg Quadruple.y hg) (rZ r) v.y (congrArg Quadruple.y hv)
    obtain ⟨z,hz⟩ := minimum_integer_valued_polynomial_residue q.z M hM g.z
      (congrArg Quadruple.z hg) (rZ r) v.z (congrArg Quadruple.z hv)
    obtain ⟨w,hw⟩ := minimum_integer_valued_polynomial_residue q.w M hM g.w
      (congrArg Quadruple.w hg) (rZ r) v.w (congrArg Quadruple.w hv)
    exact ⟨⟨x,y,z,w⟩,Quadruple.ext hx hy hz hw⟩
  choose G hG using hG
  refine ⟨M,G,fun r => ?_,fun t => ?_⟩
  · apply MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    rw [map_zero,← Quadruple.cubeSum_map,hG,Quadruple.cubeSum_map,hcube,map_zero]
  · have hM₀ : 0 < (M : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hM
    let r (i : σ) : Fin M := ⟨(t i % (M : ℤ)).toNat, (Int.toNat_lt
      (Int.emod_nonneg _ hM₀.ne.symm)).mpr (Int.emod_lt_of_pos _ hM₀)⟩
    let u (i : σ) : ℤ := t i / (M : ℤ)
    have htu (i : σ) : (r i : ℕ) + (M : ℤ)*u i = t i := by
      change ((t i % (M : ℤ)).toNat : ℤ) + (M : ℤ)*(t i / (M : ℤ)) = t i
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM₀.ne.symm),Int.emod_add_mul_ediv]
    have htuQ : (fun i => ((r i : ℕ) : ℚ) + (M : ℚ)*(u i : ℚ)) = fun i => (t i : ℚ) := by
      funext i
      exact_mod_cast htu i
    refine ⟨r,u,?_⟩
    rw [← minimum_eval_cast_quadruple,hG]
    apply Quadruple.ext <;> simp only [Quadruple.map,α,affinePolynomialSubstitution_eval,htuQ]











end FourCubes.Minimum

end
