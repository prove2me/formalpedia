-- Prove2me | solution 1 for FourCubes.Minimum.minimum_primitive_root_avoidance_of_primes
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:11:07.761159+00:00
-- url     : https://prove2.me/submissions/4aded1e4-4590-43a6-bac1-d7aaa38fb304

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
import Theorems.hex_1b.hex_12.Thm_FourCubes_Minimum_coprime_large_prime_tail_of_no_common_factor
import Theorems.hex_ad.hex_bf.Thm_FourCubes_Minimum_coprime_local_loss_of_no_common_factor
import Theorems.hex_de.hex_df.Thm_FourCubes_Minimum_minimumTestH_base_value
import Theorems.hex_7d.hex_ca.Thm_FourCubes_Minimum_minimum_ordinary_progression_no_common_factor
import Theorems.hex_48.hex_b9.Thm_FourCubes_Minimum_minimum_ordinary_test_no_fixed_prime
import Theorems.hex_57.hex_e1.Thm_FourCubes_Minimum_minimum_polynomial_zero_box_density
import Theorems.hex_d1.hex_6d.Thm_FourCubes_Minimum_minimum_positive_coprime_density_of_sieve
import Theorems.hex_34.hex_7a.Thm_FourCubes_Minimum_minimum_test_ordinary_conjugation
import Theorems.hex_ff.hex_f3.Thm_FourCubes_Minimum_normalize_hilbert_polynomial
import Theorems.hex_53.hex_24.Thm_FourCubes_Minimum_progression_avoids_of_fresh_residues

set_option autoImplicit false


section

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial







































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





private theorem minimum_ordinary_eval_substitution (s : TestVariable → ℤ) (p : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) :
    eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E)) (ordinarySub p) = eval (minimumOrdinaryTestInput s) p := by
  have h : (eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E))).comp ordinarySub = eval (minimumOrdinaryTestInput s) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, minimumOrdinarySubstitution, eval₂Hom_C, eval_C]
    · intro i
      simp only [RingHom.comp_apply, eval_X, minimumOrdinaryTestInput]
  exact DFunLike.congr_fun h p

/-- Evaluation of the ordinary integral polynomials agrees with the
Eisenstein test family at the prescribed conjugate inputs. -/
private theorem minimum_test_ordinary_eval (s : TestVariable → ℤ) :
    (minimumTestHOrdinary.map (eval s)).map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) =
      minimumTestH.map (eval (minimumOrdinaryTestInput s)) := by
  have he (p : MvPolynomial TestVariable ℤ) :
      (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) (eval s p) = eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E)) (map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) p) :=
    (eval₂_comp (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) s p).trans (eval_map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) _ _).symm
  have hf := congrArg (Quadruple.map (eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E)))) minimum_test_ordinary_coefficients
  simp only [Quadruple.map, minimum_ordinary_eval_substitution] at hf
  apply Quadruple.ext
  · simpa only [Quadruple.map, he] using congrArg Quadruple.x hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.y hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.z hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.w hf



private theorem minimum_ordinary_base_input :
    minimumOrdinaryTestInput minimumOrdinaryBaseInput = minimumTestBaseInput := by
  funext i
  rcases i with i | (i | k)
  · fin_cases i <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution, ordinaryPair,
      minimumOrdinaryBaseInput, minimumTestBaseInput, ordinaryRealSlot, ordinaryImaginarySlot]
  · fin_cases i <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution, ordinaryPair,
      minimumOrdinaryBaseInput, minimumTestBaseInput, ordinaryRealSlot, ordinaryImaginarySlot]
  · fin_cases k <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution,
      minimumOrdinaryBaseInput, minimumTestBaseInput]

private theorem minimum_test_ordinary_base_value :
    minimumTestHOrdinary.map (eval minimumOrdinaryBaseInput) = ⟨3,-6,5,4⟩ := by
  have h := minimum_test_ordinary_eval minimumOrdinaryBaseInput
  rw [minimum_ordinary_base_input, minimumTestH_base_value] at h
  apply Quadruple.ext
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.x h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat] using congrArg Quadruple.y h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.z h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.w h)





















end OrdinaryCoordinates

end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial

private theorem eval_modEq_of_point_modEq {σ : Type*} (P : MvPolynomial σ ℤ)
    (n : ℕ) {a b : σ → ℤ} (h : ∀ i, a i ≡ b i [ZMOD (n : ℤ)]) :
    P.eval a ≡ P.eval b [ZMOD (n : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  let f := Int.castRingHom (ZMod n)
  have he (u : σ → ℤ) : ((P.eval u : ℤ) : ZMod n) =
      P.eval₂ f (fun i => (u i : ZMod n)) := by
    exact MvPolynomial.eval₂_comp (Int.castRingHom (ZMod n)) u P
  have hp : (fun i => (a i : ZMod n)) = fun i => (b i : ZMod n) :=
    funext (fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i))
  rw [he, he, hp]









end FourCubes.Minimum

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

private theorem affinePolynomialSubstitution_map {σ R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (r : σ → R) (M : R) (P : MvPolynomial σ R) :
    map f (affinePolynomialSubstitution r M P) = affinePolynomialSubstitution (f ∘ r) (f M) (map f P) := by
  have h : (map f).comp (affinePolynomialSubstitution r M) =
      (affinePolynomialSubstitution (f ∘ r) (f M)).comp (map f) := by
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



private theorem minimum_integer_box_card (N : ℕ) : (minimumIntegerBox N).card = (2*N+1)^15 := by
  classical
  have h : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2*N+1 := by
    rw [Int.card_Icc]
    omega
  simp [minimumIntegerBox, h, Fintype.card_sum]







private theorem minimum_zero_box_density_mono {S T : (TestVariable → ℤ) → Prop}
    (hT : MinimumZeroBoxDensity T) (hST : ∀ s, S s → T s) :
    MinimumZeroBoxDensity S := by
  classical
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := hT ε hε
  refine ⟨N₀,fun N hN => le_trans ?_ (hN₀ N hN)⟩
  exact_mod_cast Finset.card_le_card
    (show (minimumIntegerBox N).filter S ⊆ (minimumIntegerBox N).filter T from
      fun s hs => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,hST s (Finset.mem_filter.mp hs).2⟩)





private theorem minimum_positive_box_density_avoids {S T : (TestVariable → ℤ) → Prop}
    (hS : MinimumPositiveBoxDensity S) (hT : MinimumZeroBoxDensity T) :
    ∃ s, S s ∧ ¬T s := by
  classical
  by_contra! h
  obtain ⟨δ,hδ,N₁,h₁⟩ := hS
  obtain ⟨N₂,h₂⟩ := (minimum_zero_box_density_mono hT h) (δ/2) (by positivity)
  let N := max N₁ N₂
  have hcard : (0 : ℚ) < (minimumIntegerBox N).card := by
    rw [minimum_integer_box_card]
    positivity
  have hlt : (δ/2) * ((minimumIntegerBox N).card : ℚ) < δ * (minimumIntegerBox N).card :=
    mul_lt_mul_of_pos_right (by linarith) hcard
  exact hlt.not_ge ((h₁ N (le_max_left _ _)).trans (h₂ N (le_max_right _ _)))












private theorem minimum_polynomial_zero_density_on_progression {D : MinimumOrdinaryPolynomial}
    (hD : D ≠ 0) (r : TestVariable → ℤ) (M : ℤ) (hM : M ≠ 0) :
    MinimumZeroBoxDensity (fun s => D.eval (fun j => ((r j + M*s j : ℤ) : ℚ)) = 0) := by
  let e := affinePolynomialEquiv (fun j => (r j : ℚ)) (M : ℚ) (Int.cast_ne_zero.mpr hM)
  have he : e D ≠ 0 := (map_ne_zero_iff e e.injective).mpr hD
  apply minimum_zero_box_density_mono (minimum_polynomial_zero_box_density he)
  intro s hs
  change (affinePolynomialSubstitution (fun j => (r j : ℚ)) (M : ℚ) D).eval
    (fun j => (s j : ℚ)) = 0
  simpa only [Int.cast_add,Int.cast_mul,affinePolynomialSubstitution_eval] using hs








private theorem minimum_ordinary_progression_coordinate_ne_zero (r : TestVariable → ℤ) (M : ℤ)
    (hM : M ≠ 0) (i : Fin 4) :
    affinePolynomialSubstitution r M (minimumOrdinaryTestCoordinate i) ≠ 0 := by
  let f := algebraMap ℤ ℚ
  let e := affinePolynomialEquiv (fun j => (r j : ℚ)) (M : ℚ) (Int.cast_ne_zero.mpr hM)
  have hbase : (minimumOrdinaryTestCoordinate i).eval minimumOrdinaryBaseInput =
      (![3,-6,5,4] : Fin 4 → ℤ) i := by
    have h := minimum_test_ordinary_base_value
    fin_cases i
    · exact congrArg Quadruple.x h
    · exact congrArg Quadruple.y h
    · exact congrArg Quadruple.z h
    · exact congrArg Quadruple.w h
  have hcoord : minimumOrdinaryTestCoordinate i ≠ 0 := by
    intro h
    rw [h,map_zero] at hbase
    have hn : ∀ j : Fin 4, (![3,-6,5,4] : Fin 4 → ℤ) j ≠ 0 := by decide
    exact hn i hbase.symm
  have hmap := MvPolynomial.map_injective (σ := TestVariable) f (Int.cast_injective (α := ℚ))
  intro h
  have he := congrArg (map f) h
  rw [affinePolynomialSubstitution_map,map_zero] at he
  exact hcoord (hmap (show map f (minimumOrdinaryTestCoordinate i) = map f 0 from
    (e.injective (show e (map f (minimumOrdinaryTestCoordinate i)) = e 0 from
      he.trans (map_zero e).symm)).trans (map_zero _).symm))

/-- After fixing pole congruences, primitive test values still avoid every
set of zero relative density in the progression. -/
private theorem minimum_primitive_progression_avoids (hCoprime : MinimumCoprimeValueDensity)
    (r : TestVariable → ℤ) (M : ℤ) (hM : M ≠ 0)
    (hlocal : ∀ p : ℕ, p.Prime → ∃ s : TestVariable → ℤ, ∃ j,
      ¬ (p : ℤ) ∣ (affinePolynomialSubstitution r M (minimumOrdinaryTestCoordinate j)).eval s)
    {Bad : (TestVariable → ℤ) → Prop} (hBad : MinimumZeroBoxDensity Bad) :
    ∃ s : TestVariable → ℤ,
      minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval (fun i => r i + M*s i)) ∧
      ¬ Bad s := by
  have hpos := hCoprime _ (minimum_ordinary_progression_coordinate_ne_zero r M hM)
    (minimum_ordinary_progression_no_common_factor r M hM) hlocal
  simpa only [affinePolynomialSubstitution_eval] using minimum_positive_box_density_avoids hpos hBad




end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial























/-- The two sieve estimates imply the density input in the sharp
parameter count. The estimates need only be proved for nonzero tuples
without a common nonconstant rational polynomial divisor. -/
private theorem minimum_coprime_value_density_of_sieve
    (hest : ∀ H : Fin 4 → MvPolynomial TestVariable ℤ,
      (∀ j, H j ≠ 0) →
      (∀ p : MinimumOrdinaryPolynomial,
        (∀ j, p ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit p) →
      CoprimeLocalLossBound H ∧ CoprimeLargePrimeTail H) :
    MinimumCoprimeValueDensity := by
  intro H hH hcoprime hlocal
  obtain ⟨hloss,htail⟩ := hest H hH hcoprime
  exact minimum_positive_coprime_density_of_sieve H hlocal hloss htail

end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial IntegerBoxSieve















/-- The coprime-value input of the minimum-parameter proof, derived
from integral elimination and the centered-box sieve. -/
private theorem minimum_coprime_value_density : MinimumCoprimeValueDensity := by
  apply minimum_coprime_value_density_of_sieve
  intro H hzero hcoprime
  exact ⟨coprime_local_loss_of_no_common_factor H (hzero 0) hcoprime,
    coprime_large_prime_tail_of_no_common_factor H (hzero 0) hcoprime⟩

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial







/-- Fresh prime conditions can replace the Hilbert zero-density count.
The coprime-value theorem is applied on one common progression. -/
theorem _root_.solution (hHilbert : MinimumHilbertPrimeAvoidance) :
    MinimumPrimitiveRootAvoidance := by
  intro B hB r M hM hl E hE
  let G := minimumOrdinaryTestCoordinate 0
  have hG : G ≠ 0 := by
    intro h
    have hval : G.eval minimumOrdinaryBaseInput = 3 := congrArg Quadruple.x minimum_test_ordinary_base_value
    rw [h,map_zero] at hval
    norm_num at hval
  let Bad (Q : Polynomial MinimumOrdinaryPolynomial) (s : TestVariable → ℤ) :=
    ∃ z : ℚ, (Q.map (eval (fun i => (s i : ℚ)))).eval z = 0
  have h₀ : ∀ p : ℕ, p.Prime → p ∣ M → ∃ j, ¬ (p : ℤ) ∣ (minimumOrdinaryTestCoordinate j).eval r := by
    intro p hp hpM
    obtain ⟨t,j,h⟩ := hl p hp
    refine ⟨j,fun hd => h ?_⟩
    have hpoint (i : TestVariable) : r i + (M : ℤ)*t i ≡ r i [ZMOD (M : ℤ)] :=
      (Int.modEq_iff_add_fac.mpr ⟨t i,rfl⟩).symm
    have he := eval_modEq_of_point_modEq (minimumOrdinaryTestCoordinate j) p (fun i =>
      (hpoint i).of_dvd (Int.natCast_dvd_natCast.mpr hpM))
    exact Int.modEq_zero_iff_dvd.mp (he.trans hd.modEq_zero_int)
  have hfresh (Q : Polynomial MinimumOrdinaryPolynomial) (hQ : Q ∈ B) (N : ℕ) (hN : N ≠ 0) :
      ∃ (p : ℕ) (a : TestVariable → ℤ) (j : Fin 4),
        p.Prime ∧ ¬ p ∣ N ∧ ¬ (p : ℤ) ∣ (minimumOrdinaryTestCoordinate j).eval a ∧
        ∀ (s : TestVariable → ℤ), (∀ i, s i ≡ a i [ZMOD (p : ℤ)]) → ¬ Bad Q s := by
    obtain ⟨hmon,hirr,hdegree,hroot⟩ := normalize_hilbert_polynomial Q (hB Q hQ).1 (hB Q hQ).2
    obtain ⟨p,a,hp,hpn,hpG,ha⟩ := hHilbert Q.integralNormalization hmon hirr
      (hdegree.symm ▸ (hB Q hQ).2) G hG N hN
    refine ⟨p,a,0,hp,hpn,hpG,fun s hs => ?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨w,hw⟩ := hroot _ _ hz
    exact ha s hs w hw
  obtain ⟨N,a,hN,hMN,ha,hl',havoid⟩ := progression_avoids_of_fresh_residues B
    minimumOrdinaryTestCoordinate Bad minimumOrdinaryBaseInput r M hM
    minimum_ordinary_test_no_fixed_prime h₀ hfresh
  have hN' : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hN
  have hloc : ∀ p : ℕ, p.Prime → ∃ t : TestVariable → ℤ, ∃ j, ¬ (p : ℤ) ∣
      (affinePolynomialSubstitution a (N : ℤ) (minimumOrdinaryTestCoordinate j)).eval t := by
    simpa only [affinePolynomialSubstitution_eval] using hl'
  obtain ⟨t,ht,hEt⟩ := minimum_primitive_progression_avoids minimum_coprime_value_density
    a N hN' hloc (minimum_polynomial_zero_density_on_progression hE a N hN')
  let s (i : TestVariable) := a i + (N : ℤ)*t i
  refine ⟨s,fun i => ?_,ht,hEt,fun Q hQ z hz => havoid t Q hQ ⟨z,hz⟩⟩
  have hsa : s i ≡ a i [ZMOD (N : ℤ)] := (Int.modEq_iff_add_fac.mpr ⟨t i,rfl⟩).symm
  exact (hsa.of_dvd (Int.natCast_dvd_natCast.mpr hMN)).trans (ha i)

end FourCubes.Minimum

end
