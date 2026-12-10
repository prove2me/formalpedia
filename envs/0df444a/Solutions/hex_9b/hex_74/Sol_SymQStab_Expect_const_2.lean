-- Prove2me | solution 2 for SymQStab.Expect.const
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T06:01:26.163308+00:00
-- url     : https://prove2.me/submissions/77f8ad93-eb8e-4424-a7b3-5441072a26d6

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    ∀ (N : ℕ) (c : ℝ),
      expect (fun _ : Fin N → Bool => c) = c := by
  intro N c
  unfold expect
  first
  | -- route A: never let Finset.sum_const produce an nsmul on ℝ
    have hcard : Fintype.card (Fin N → Bool) = 2 ^ N := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hsum : (∑ x : (Fin N → Bool), (1 : ℝ)) = ((2 ^ N : ℕ) : ℝ) := by
      calc
        (∑ x : (Fin N → Bool), (1 : ℝ)) = ((∑ x : (Fin N → Bool), (1 : ℕ)) : ℝ) := by
          rw [Nat.cast_sum, Nat.cast_ofNat]
        _ = ((Fintype.card (Fin N → Bool) : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
          simp
        _ = ((2 ^ N : ℕ) : ℝ) := by rw [hcard]
    have hmain : (∑ x : (Fin N → Bool), c) = ((2 ^ N : ℕ) : ℝ) * c := by
      calc
        (∑ x : (Fin N → Bool), c) = ∑ x : (Fin N → Bool), ((1 : ℝ) * c) := by
          simp only [mul_one]
        _ = (∑ x : (Fin N → Bool), (1 : ℝ)) * c := Finset.sum_mul
        _ = ((2 ^ N : ℕ) : ℝ) * c := by rw [hsum]
    rw [hmain]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_left₀ c (pow_ne_zero _ two_ne_zero)
  | -- route B: convert the nsmul through the cast-smul bridge
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    first
    | exact mul_div_cancel_left₀ c (pow_ne_zero _ two_ne_zero)
    | simp
