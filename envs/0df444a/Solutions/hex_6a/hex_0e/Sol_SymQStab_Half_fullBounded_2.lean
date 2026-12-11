-- Prove2me | solution 2 for SymQStab.Half.fullBounded
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:18:49.142424+00:00
-- url     : https://prove2.me/submissions/79c26a4b-5876-4eca-9c34-a51fbaa59288
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_65.hex_b8.Thm_SymQStab_Half_regime1
import Theorems.hex_ca.hex_fa.Thm_SymQStab_Half_regime2
import Theorems.hex_43.hex_d7.Thm_SymQStab_Half_regime3
import Theorems.hex_9e.hex_91.Thm_SymQStab_Half_highRhoBounded

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma nine_tenths_le_R_old : (9 / 10 : ℝ) ≤ R_old := by
  unfold R_old
  refine Real.le_sqrt_of_sq_le ?_
  norm_num

private lemma twenty_seven_fiftieths_le_R_old : (27 / 50 : ℝ) ≤ R_old :=
  le_trans (by norm_num) nine_tenths_le_R_old

theorem solution :
    HalfFullBounded := by
  intro N f ρ hbal hbdd hρ
  rcases le_or_gt |ρ| (1 / 4) with h1 | h1
  · exact SymQStab.Half.regime1 N f ρ hbal hbdd h1
  · rcases le_or_gt |ρ| (27 / 50) with h2 | h2
    · have hreg3_sub : ∀ (N' : ℕ) (f' : (Fin N' → Bool) → ℝ) (ρ' : ℝ),
          IsBalanced f' → IsBounded f' → 13 / 25 ≤ |ρ'| → |ρ'| ≤ 27 / 50 →
            0 ≤ deficit ρ' f' := by
        intro N' f' ρ' hb' hbd' hlo' hhi'
        exact SymQStab.Half.regime3 N' f' ρ' hb' hbd' hlo' (le_trans hhi' twenty_seven_fiftieths_le_R_old)
      exact SymQStab.Half.regime2 hreg3_sub N f ρ hbal hbdd (le_of_lt h1) h2
    · rcases le_or_gt |ρ| (9 / 10) with h3 | h3
      · have hlo : (13 / 25 : ℝ) ≤ |ρ| := le_trans (by norm_num) (le_of_lt h2)
        have hhi : |ρ| ≤ R_old := le_trans h3 nine_tenths_le_R_old
        exact SymQStab.Half.regime3 N f ρ hbal hbdd hlo hhi
      · exact SymQStab.Half.highRhoBounded N f ρ hbal hbdd (le_of_lt h3) hρ
