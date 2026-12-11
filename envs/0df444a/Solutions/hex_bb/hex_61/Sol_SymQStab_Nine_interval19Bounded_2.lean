-- Prove2me | solution 2 for SymQStab.Nine.interval19Bounded
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:24:31.660928+00:00
-- url     : https://prove2.me/submissions/6d0f6623-8032-47a3-801e-0f3d8aca909e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_5c.hex_18.Thm_SymQStab_Nine_q9Bounded
import Theorems.hex_4e.hex_31.Thm_SymQStab_Nine_f9Bridge
import Theorems.hex_29.hex_67.Thm_SymQStab_Nine_intervalLift
import Theorems.hex_39.hex_f0.Thm_SymQStab_Nine_sqConvex
import Theorems.hex_f7.hex_32.Thm_SymQStab_Nine_intervalBoundedLift

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    Q9Interval19Bounded := by
  intro N f ρ q hbal hbdd hρ hq1 hq9
  have hsq9_bool : ∀ (N' : ℕ) (g : (Fin N' → Bool) → ℝ) (r : ℝ),
      IsBalanced g → IsBoolean g → |r| ≤ 1 →
        expect (fun x => Sq 9 (noiseOp r g x)) ≤ Sq 9 |r| := by
    intro N' g r hg_bal hg_bool hr
    have hg_bdd : IsBounded g := fun x => by
      rcases hg_bool x with h | h <;> simp [h]
    have hf9 := SymQStab.Nine.q9Bounded N' g r hg_bal hg_bdd hr
    have hlhs : 256 * expect (fun x => Sq 9 (noiseOp r g x)) - 1 =
        expect (fun x => F9 (noiseOp r g x)) := by
      unfold expect
      have hsum : ∑ x, F9 (noiseOp r g x) = ∑ x, (256 * Sq 9 (noiseOp r g x) - 1) :=
        Finset.sum_congr rfl fun x _ => (SymQStab.Nine.f9Bridge _).symm
      rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h2N : (2 : ℝ) ^ N' ≠ 0 := by positivity
      push_cast; field_simp
    have hrhs : 256 * Sq 9 |r| - 1 = F9 |r| := SymQStab.Nine.f9Bridge |r|
    linarith
  have hq_bool : ∀ (N' : ℕ) (g : (Fin N' → Bool) → ℝ) (r : ℝ),
      IsBalanced g → IsBoolean g → |r| ≤ 1 →
        expect (fun x => Sq q (noiseOp r g x)) ≤ Sq q |r| := by
    intro N' g r hg_bal hg_bool hr
    exact SymQStab.Nine.intervalLift hsq9_bool N' g r q hg_bal hg_bool hr hq1 hq9
  exact SymQStab.Nine.intervalBoundedLift q hq1 (SymQStab.Nine.sqConvex q hq1) hq_bool N f ρ hbal hbdd hρ
