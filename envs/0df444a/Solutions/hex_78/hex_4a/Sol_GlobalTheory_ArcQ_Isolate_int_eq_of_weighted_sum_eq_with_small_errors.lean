-- Prove2me | solution 1 for GlobalTheory.ArcQ.Isolate.int_eq_of_weighted_sum_eq_with_small_errors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:45:34.435186+00:00
-- url     : https://prove2.me/submissions/6ec0237e-f806-46da-84f8-8440b285a689

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BetaPf
import Definitions.hex_bc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntEqOfWeightedSumEqWithSmallErrors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.Isolate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ArcQ.Isolate
theorem _root_.solution (M R A B : ℝ) (i j : ℤ) (hi : (0 : ℝ) ≤ i) (hj : (0 : ℝ) ≤ j) (hM : 0 ≤ M)
    (hR : M * (2 * j + 1) < R) (hA : |A| ≤ M * i) (hB : |B| ≤ M * j) (h : R * i + A = R * j + B) : i = j := by
  by_contra hij
  have hR0 : 0 ≤ R := le_trans (by positivity) hR.le
  have hdiff : R * ((i : ℝ) - j) = B - A := by linarith
  have habs : |R * ((i : ℝ) - j)| ≤ M * (i + j) := by
    rw [hdiff]
    calc |B - A| ≤ |B| + |A| := abs_sub _ _
      _ ≤ M * j + M * i := add_le_add hB hA
      _ = M * (i + j) := by ring
  have hne : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have : (i - j : ℤ) ≠ 0 := sub_ne_zero.mpr hij
    have h := Int.one_le_abs this
    exact_mod_cast h
  have hkey : (i : ℝ) + j ≤ (2 * j + 1) * |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ j - i by linarith)
        (show (0 : ℝ) ≤ 2 * j + 1 by linarith)]
    · have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ i - j by linarith)
        (show (0 : ℝ) ≤ 2 * j by linarith)]
  rw [abs_mul, abs_of_nonneg hR0] at habs
  have : R * |(i : ℝ) - j| ≤ M * ((2 * j + 1) * |(i : ℝ) - j|) :=
    le_trans habs (mul_le_mul_of_nonneg_left hkey hM)
  nlinarith [abs_nonneg ((i : ℝ) - j)]
end GlobalTheory.ArcQ.Isolate
