-- Prove2me | solution 1 for FourCubes.Minimum.count_moderate_primes_le
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:56:33.074554+00:00
-- url     : https://prove2.me/submissions/98a2f6e9-ba11-4c07-b5e7-2d9539979f04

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
import Theorems.hex_37.hex_7c.Thm_FourCubes_Minimum_coprime_local_loss_eq_bad_proportion
import Theorems.hex_b8.hex_fa.Thm_IntegerBoxSieve_boxCount_le_card_mul_div_add_one_pow
import Theorems.hex_c5.hex_55.Thm_IntegerBoxSieve_sum_inv_sq_le_of_lt

set_option autoImplicit false


section



namespace IntegerBoxSieve



private theorem mem_box {σ : Type*} [Fintype σ] {s : σ → ℤ} {N : ℕ} :
    s ∈ box σ N ↔ ∀ i, -(N : ℤ) ≤ s i ∧ s i ≤ (N : ℤ) := by
  classical
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]



























end IntegerBoxSieve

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










































end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial IntegerBoxSieve

set_option maxHeartbeats 900000 in
private theorem count_divisible_at_medium_prime
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (N p : ℕ) (hp : p.Prime) (hN : p ≤ 2*N+1) :
    (minimumBoxCount (fun s => ∀ j, (p : ℤ) ∣ (H j).eval s) N : ℚ) ≤
      (2^15 * (1 - coprimeLocalProportion H p)) * (minimumIntegerBox N).card := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let A := coprimeBadResidues H p
  have hpred : (fun s => IntegerBoxSieve.reduce p s ∈ A) =
      (fun s => ∀ j, (p : ℤ) ∣ (H j).eval s) := by
    funext s
    apply propext
    have he (j : Fin 4) : (map (Int.castRingHom (ZMod p)) (H j)).eval (IntegerBoxSieve.reduce p s) =
        ((H j).eval s : ZMod p) :=
      (eval_map _ _ _).trans (eval₂_comp (Int.castRingHom (ZMod p)) s (H j)).symm
    simp only [A,coprimeBadResidues,Finset.mem_filter,Finset.mem_univ,true_and,he,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hboxes : IntegerBoxSieve.box TestVariable N = minimumIntegerBox N := by
    ext s
    rw [IntegerBoxSieve.mem_box]
    simp only [minimumIntegerBox,Fintype.mem_piFinset,Finset.mem_Icc]
  have hc := IntegerBoxSieve.boxCount_le_card_mul_div_add_one_pow p A N
  rw [hpred,show Fintype.card TestVariable = 15 by decide] at hc
  simp only [IntegerBoxSieve.boxCount, hboxes] at hc
  let L := 2*N+1
  let q := (2*N)/p+1
  have hq : q*p ≤ 2*L := by
    have hd := Nat.div_mul_le_self (2*N) p
    calc
      q*p = (2*N/p)*p+p := by simp [q,Nat.add_mul]
      _ ≤ 2*N+(2*N+1) := Nat.add_le_add hd hN
      _ ≤ 2*L := by dsimp only [L]; omega
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hqQ : (q : ℚ) ≤ 2*(L : ℚ)/(p : ℚ) := (le_div_iff₀ hpQ).mpr (by exact_mod_cast hq)
  rw [coprime_local_loss_eq_bad_proportion H p, minimum_integer_box_card]
  calc
    _ ≤ (A.card : ℚ)*(q : ℚ)^15 := by
      unfold minimumBoxCount
      exact_mod_cast (show _ ≤ A.card*q^15 from hc)
    _ ≤ (A.card : ℚ)*(2*(L : ℚ)/(p : ℚ))^15 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqQ _) (by positivity)
    _ = _ := by simp only [A,L,Nat.cast_pow]; field_simp

/-- The primes above the fixed threshold and at most the side length of
the box contribute a proportion at most a constant times `1/M`. -/
theorem _root_.solution
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (C : ℚ) (hC : 0 ≤ C)
    (hloc : ∀ p : ℕ, p.Prime → 1 - coprimeLocalProportion H p ≤ C/(p : ℚ)^2)
    (M N : ℕ) (hM : 0 < M) :
    (minimumBoxCount (fun s => ∃ p : ℕ, M < p ∧ p ≤ 2*N+1 ∧ p.Prime ∧
      ∀ j, (p : ℤ) ∣ (H j).eval s) N : ℚ) ≤
      (2^15*C/M) * (minimumIntegerBox N).card := by
  classical
  let P := (Finset.range (2*N+2)).filter fun p => M < p ∧ p.Prime
  let Bad (p : ℕ) (s : TestVariable → ℤ) := ∀ j, (p : ℤ) ∣ (H j).eval s
  let S (p : ℕ) := @Finset.filter _ (Bad p) (Classical.decPred _) (minimumIntegerBox N)
  have hc : minimumBoxCount (fun s => ∃ p : ℕ, M < p ∧ p ≤ 2*N+1 ∧ p.Prime ∧ Bad p s) N ≤
      ∑ p ∈ P, minimumBoxCount (Bad p) N := by
    unfold minimumBoxCount
    refine (Finset.card_le_card (t := P.biUnion S) ?_).trans (Finset.card_biUnion_le)
    intro s hs
    simp only [Finset.mem_filter] at hs
    obtain ⟨hs,p,hmp,hpn,hp,hd⟩ := hs
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hmp,hp⟩,by simp only [S,Finset.mem_filter]; exact ⟨hs,hd⟩⟩
  have hsum := IntegerBoxSieve.sum_inv_sq_le_of_lt M hM P
    (fun p hp => (Finset.mem_filter.mp hp).2.1)
  change (minimumBoxCount (fun s => ∃ p : ℕ, M < p ∧ p ≤ 2*N+1 ∧ p.Prime ∧ Bad p s) N : ℚ) ≤ _
  calc
    _ ≤ ∑ p ∈ P, (minimumBoxCount (Bad p) N : ℚ) := by exact_mod_cast hc
    _ ≤ ∑ p ∈ P, (2^15*C/(p : ℚ)^2) * (minimumIntegerBox N).card := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hr,_,hprime⟩ := Finset.mem_filter.mp hp
      have hpn : p ≤ 2*N+1 := by have := Finset.mem_range.mp hr; omega
      refine (count_divisible_at_medium_prime H N p hprime hpn).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hloc p hprime) (by positivity)) (by positivity)
    _ = (2^15*C) * (∑ p ∈ P, 1/(p : ℚ)^2) * (minimumIntegerBox N).card := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      simp only [div_eq_mul_inv,one_mul,mul_assoc]
    _ ≤ _ := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (show (0 : ℚ) ≤ 2^15*C by positivity))
        (show (0 : ℚ) ≤ (minimumIntegerBox N).card by positivity)

end FourCubes.Minimum

end
