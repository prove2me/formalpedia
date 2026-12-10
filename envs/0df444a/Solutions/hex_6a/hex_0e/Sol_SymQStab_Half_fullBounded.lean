-- Prove2me | solution 1 for SymQStab.Half.fullBounded
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T00:53:32.334077+00:00
-- url     : https://prove2.me/submissions/ba1f75ca-81b6-4449-9657-cf9194f1d63c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_65.hex_b8.Thm_SymQStab_Half_regime1
import Theorems.hex_09.hex_97.Thm_SymQStab_Half_lowMidBounded
import Theorems.hex_9e.hex_91.Thm_SymQStab_Half_highRhoBounded

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

/--
The half-order inequality on the whole correlation range $[-1, 1]$ is the union of three
correlation bands: the low band $|
ho| \le 1/4$, the moderate-to-high band $|
ho| \le R_*$,
and the high band $9/10 \le |
ho| \le 1$. The three bands cover $[-1,1]$ because
$R_* \ge 9/10$.
-/

theorem solution :
    HalfFullBounded  := by
  intro N f ρ hbal hbdd habs
  by_cases h1 : |ρ| ≤ 1 / 4
  · exact SymQStab.Half.regime1 N f ρ hbal hbdd h1
  · by_cases h2 : |ρ| ≤ R_old
    · exact SymQStab.Half.lowMidBounded N f ρ hbal hbdd h2
    · have h9 : 9 / 10 ≤ |ρ| := by
        have hR : (9 / 10 : ℝ) ≤ R_old := by
          have hsq : (9 / 10 : ℝ) ^ 2 ≤ 1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 := by norm_num
          unfold R_old
          have hA : 0 ≤ 1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 := by
            have := Real.sqrt_nonneg (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2)
            linarith
          have hsqA := Real.sq_sqrt hA
          have hn := Real.sqrt_nonneg (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2)
          nlinarith
        linarith
      exact SymQStab.Half.highRhoBounded N f ρ hbal hbdd h9 habs
