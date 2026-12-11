-- Prove2me | solution 2 for SymQStab.Nine.booleanWeak
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:58:33.285807+00:00
-- url     : https://prove2.me/submissions/c1956a4f-fbaf-4bef-ab29-e180ebcc9602
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_13.hex_ab.Thm_SymQStab_Nine_endpointBoundaries
import Theorems.hex_13.hex_0d.Thm_SymQStab_Nine_dictatorValue
import Theorems.hex_4e.hex_31.Thm_SymQStab_Nine_f9Bridge
import Theorems.hex_d1.hex_03.Thm_SymQStab_Nine_absRhoSymmetry
import Theorems.hex_f6.hex_ed.Thm_SymQStab_Nine_booleanStrict

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma expect_F9_abs_rho {N : ℕ} (f : (Fin N → Bool) → ℝ) (ρ : ℝ) :
    expect (fun x => F9 (noiseOp ρ f x)) = expect (fun x => F9 (noiseOp |ρ| f x)) := by
  have hsq := SymQStab.Nine.absRhoSymmetry N f ρ
  have bridge : ∀ (r : ℝ),
      expect (fun x => F9 (noiseOp r f x)) = 256 * expect (fun x => Sq 9 (noiseOp r f x)) - 1 := by
    intro r
    unfold expect
    have hsum : ∑ x, F9 (noiseOp r f x) = ∑ x, (256 * Sq 9 (noiseOp r f x) - 1) :=
      Finset.sum_congr rfl fun x _ => (SymQStab.Nine.f9Bridge _).symm
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast
    field_simp
  rw [bridge ρ, bridge |ρ|, hsq]

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ| := by
  intro N f ρ hbal hbool hρ
  have hbdd : IsBounded f := fun x => by
    rcases hbool x with h | h <;> simp [h]
  rw [expect_F9_abs_rho]
  rcases eq_or_lt_of_le (abs_nonneg ρ) with h0 | hpos
  · rw [← h0]
    exact (SymQStab.Nine.endpointBoundaries.1 N f hbal hbdd).le
  · rcases eq_or_lt_of_le hρ with h1 | hlt1
    · rw [h1]
      exact SymQStab.Nine.endpointBoundaries.2 N f hbal hbdd
    · by_cases hdict : IsDictator f
      · have hd := SymQStab.Nine.dictatorValue N f |ρ| hdict
        rw [abs_abs] at hd
        exact hd.le
      · exact (SymQStab.Nine.booleanStrict N f |ρ| hbal hbool hdict hpos hlt1).le
