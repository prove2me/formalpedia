-- Prove2me | solution 1 for FourCubes.Minimum.minimum_finite_prime_sieve_bound
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:00:52.907312+00:00
-- url     : https://prove2.me/submissions/ea38f2fa-39f7-4a65-a878-dfc4adea0730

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
import Theorems.hex_88.hex_f9.Thm_IntegerBoxSieve_residueProjection_bijective
import Theorems.hex_ea.hex_5a.Thm_IntegerBoxSieve_residue_classes_positive_proportion

set_option autoImplicit false


section



namespace IntegerBoxSieve



private theorem mem_box {σ : Type*} [Fintype σ] {s : σ → ℤ} {N : ℕ} :
    s ∈ box σ N ↔ ∀ i, -(N : ℤ) ≤ s i ∧ s i ≤ (N : ℤ) := by
  classical
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]





















private theorem mem_jointResidues {σ ι : Type*} [Fintype σ]
    (P : Finset ι) (m : ι → ℕ) [NeZero (∏ p ∈ P, m p)]
    (A : (p : P) → Finset (σ → ZMod (m p))) (s : σ → ZMod (∏ p ∈ P, m p)) :
    s ∈ jointResidues P m A ↔ ∀ p, (fun j => residueProjection P m (s j) p) ∈ A p := by
  classical
  simp [jointResidues]

/-- The number of allowed residues for a finite sieve is the product of
the allowed local residue counts. -/
private theorem card_jointResidues {σ ι : Type*} [Fintype σ]
    (P : Finset ι) (m : ι → ℕ) [NeZero (∏ p ∈ P, m p)]
    (hm : ∀ p ∈ P, m p ≠ 0)
    (hc : Set.Pairwise (↑P : Set ι) fun p q => (m p).Coprime (m q))
    (A : (p : P) → Finset (σ → ZMod (m p))) :
    (jointResidues P m A).card = ∏ p : P, (A p).card := by
  classical
  let e := Equiv.ofBijective (residueProjection P m) (residueProjection_bijective P m hm hc)
  let f : (σ → ZMod (∏ p ∈ P, m p)) ≃ ((p : P) → (σ → ZMod (m p))) :=
    (Equiv.piCongrRight fun _ => e).trans (Equiv.piComm (fun (_ : σ) (p : P) => ZMod (m p)))
  rw [← Fintype.card_piFinset]
  exact Finset.card_bijective f f.bijective fun s => by
    rw [mem_jointResidues,Fintype.mem_piFinset]
    rfl

private theorem reduce_mem_jointResidues {σ ι : Type*} [Fintype σ]
    (P : Finset ι) (m : ι → ℕ) [NeZero (∏ p ∈ P, m p)]
    (A : (p : P) → Finset (σ → ZMod (m p))) (s : σ → ℤ) :
    reduce (∏ p ∈ P, m p) s ∈ jointResidues P m A ↔ ∀ p, reduce (m p) s ∈ A p := by
  rw [mem_jointResidues]
  simp only [residueProjection,reduce,map_intCast]
  rfl

end IntegerBoxSieve

end

section

namespace FourCubes.Minimum

open MvPolynomial





private theorem mem_goodResidues_reduce
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (p : ℕ) [NeZero p] (s : TestVariable → ℤ) :
    IntegerBoxSieve.reduce p s ∈ goodResidues H p ↔ ∃ j, ¬ (p : ℤ) ∣ (H j).eval s := by
  classical
  have he (j : Fin 4) : (map (Int.castRingHom (ZMod p)) (H j)).eval (IntegerBoxSieve.reduce p s) =
      ((H j).eval s : ZMod p) :=
    (eval_map _ _ _).trans (eval₂_comp (Int.castRingHom (ZMod p)) s (H j)).symm
  simp only [goodResidues,Finset.mem_filter,Finset.mem_univ,true_and,he]
  exact exists_congr (fun j => not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd ((H j).eval s) p))



set_option maxHeartbeats 900000 in
/-- A finite prime sieve gives a box count bounded below by the product of
the local proportions, times the fixed factor `2⁻¹⁵`. -/
theorem _root_.solution
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (N : ℕ) (hN : ∏ p ∈ P, p ≤ N) :
    ((∏ p ∈ P, coprimeLocalProportion H p) / 2^15) * (minimumIntegerBox N).card ≤
      (minimumBoxCount (fun s => ∀ p ∈ P, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s) N : ℚ) := by
  classical
  let M := ∏ p ∈ P, p
  letI : NeZero M := ⟨Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero⟩
  letI (p : P) : NeZero p.val := ⟨(hp p p.property).ne_zero⟩
  let A (p : P) := goodResidues H p
  letI : NeZero (∏ p ∈ P, id p) := ⟨Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero⟩
  let J : Finset (TestVariable → ZMod M) := IntegerBoxSieve.jointResidues P id A
  have hP : Set.Pairwise (↑P : Set ℕ) fun p q => p.Coprime q := by
    intro p hp₁ q hq hne
    exact (Nat.coprime_primes (hp p hp₁) (hp q hq)).mpr hne
  have hcard : J.card = ∏ p : P, (A p).card :=
    IntegerBoxSieve.card_jointResidues P id (fun p h => (hp p h).ne_zero) hP A
  have hbox : Fintype.card TestVariable = 15 := by decide
  have hprop : (J.card : ℚ) / (M : ℚ)^15 = ∏ p ∈ P, coprimeLocalProportion H p := by
    have hM : (M : ℚ)^15 = ∏ p : P, (p.val : ℚ)^15 := by
      simp only [M,Nat.cast_prod,Finset.prod_coe_sort,Finset.prod_pow]
    calc
      _ = ∏ p : P, ((A p).card : ℚ)/(p.val : ℚ)^15 := by
        rw [hcard,hM,Nat.cast_prod,Finset.prod_div_distrib]
      _ = ∏ p : P, coprimeLocalProportion H p := by
        apply Finset.prod_congr rfl
        intro p _
        rw [coprimeLocalProportion,dif_pos (hp p p.property)]
      _ = _ := Finset.prod_coe_sort P _
  have hpred : (fun s => IntegerBoxSieve.reduce M s ∈ J) =
      (fun s => ∀ p ∈ P, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s) := by
    funext s
    apply propext
    change IntegerBoxSieve.reduce (∏ p ∈ P, id p) s ∈ IntegerBoxSieve.jointResidues P id A ↔ _
    rw [IntegerBoxSieve.reduce_mem_jointResidues P id A s]
    constructor
    · intro h p hp'
      letI : NeZero p := ⟨(hp p hp').ne_zero⟩
      exact (mem_goodResidues_reduce H p s).mp (h ⟨p,hp'⟩)
    · intro h p
      exact (mem_goodResidues_reduce H p s).mpr (h p p.property)
  have hcount := IntegerBoxSieve.residue_classes_positive_proportion M J N hN
  rw [hbox,hpred] at hcount
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_comm (2 ^ 15 : ℚ),← div_div,hprop] at hcount
  have hboxes : IntegerBoxSieve.box TestVariable N = minimumIntegerBox N := by
    ext s
    rw [IntegerBoxSieve.mem_box]
    simp only [minimumIntegerBox,Fintype.mem_piFinset,Finset.mem_Icc]
  simpa only [IntegerBoxSieve.boxCount,minimumBoxCount,hboxes] using hcount















end FourCubes.Minimum

end
