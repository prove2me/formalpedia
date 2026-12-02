-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.threshold_ge_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:29:33.753962+00:00
-- url     : https://prove2.me/submissions/60ef76b6-34a2-4ad3-beb1-fa1fd4e78aac

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SupRatioLeOfPhaseZero
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_9c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelD
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E} {DF : ℕ} {P : Par X DF}
  {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (P : Par X DF) {c : ℕ} (hc : c ≤ DF) :
    4 * c * (7 + Real.log (P.q * c)) + dstar (E := E) P.m + 1 ≤ t0 (E := E) P.q P.R0 := by
  have hC5 := P.C5
  have hq1 : (1 : ℝ) ≤ P.q := by exact_mod_cast P.hq
  have hDF1 : (1 : ℝ) ≤ DF := by exact_mod_cast P.hDF
  have hcDF : (c : ℝ) ≤ DF := by exact_mod_cast hc
  have hlogDF : 0 ≤ Real.log ((P.q : ℝ) * DF) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 hDF1)
  have key : 4 * (c : ℝ) * (7 + Real.log (P.q * c)) ≤ 4 * (DF : ℝ) * (7 + Real.log (P.q * DF)) := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have hc0 : (c : ℝ) = 0 := by exact_mod_cast h0
      rw [hc0, mul_zero, zero_mul]
      exact mul_nonneg (by positivity) (by linarith)
    · have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast h0
      have hlog : Real.log (P.q * c) ≤ Real.log (P.q * DF) :=
        Real.log_le_log (mul_pos (by linarith) (by linarith)) (mul_le_mul_of_nonneg_left hcDF (by linarith))
      have hlogc : 0 ≤ Real.log ((P.q : ℝ) * c) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 hc1)
      nlinarith [mul_le_mul_of_nonneg_right hcDF (by linarith : (0 : ℝ) ≤ 7 + Real.log (P.q * c)),
        mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ DF)]
  linarith
end ReciprocityTheory.ChartRestriction.G.I2
