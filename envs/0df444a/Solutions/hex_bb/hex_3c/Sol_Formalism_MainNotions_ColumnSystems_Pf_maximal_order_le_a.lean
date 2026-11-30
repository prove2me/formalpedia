-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.maximal_order_le_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:49:00.467246+00:00
-- url     : https://prove2.me/submissions/fb172d51-1686-4118-9181-f15b208ae76c

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ} {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (St : Std C0 Cde CE1 CE2 1 X) : localOrderCap C0 X ≤ (X.a : ℝ) := by
  have hp5 : (5 : ℝ) ≤ X.p := by exact_mod_cast St.p5
  have hp0 : (0 : ℝ) < X.p := by linarith
  have hb := St.bpos
  have hk0 : 0 < X.k := by linarith [St.k5]
  have hLa0 : 0 ≤ X.La C0 := by linarith [St.La1]
  have ha0 : (0 : ℝ) ≤ (X.a : ℝ) := Nat.cast_nonneg _
  have hbp : X.b' ≤ (X.a : ℝ) / X.p := by
    have := St.pab
    rw [lt_div_iff₀ hb] at this
    rw [le_div_iff₀ hp0]
    linarith
  have hLak : X.La C0 / X.k ≤ 1 / 4 := by
    rw [div_le_iff₀ hk0]
    have a1 := St.LaN
    have a2 := mul_le_mul_of_nonneg_right St.N2 hLa0
    linarith
  have hp25 : (25 : ℝ) ≤ (X.p : ℝ) ^ 2 := by nlinarith
  have b1 : (X.a : ℝ) / (X.p : ℝ) ^ 2 ≤ (X.a : ℝ) / 25 := div_le_div_of_nonneg_left ha0 (by norm_num) hp25
  have b0 : (X.a : ℝ) / X.p ≤ (X.a : ℝ) / 5 := div_le_div_of_nonneg_left ha0 (by norm_num) hp5
  have b2 : 3 * X.b' / X.p ≤ 3 * (X.a : ℝ) / 25 := by
    have c0 : X.b' ≤ (X.a : ℝ) / 5 := hbp.trans b0
    have c1 : 3 * X.b' / X.p ≤ 3 * X.b' / 5 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hp5
    linarith
  have b3 : 4 / (X.p : ℝ) ^ 2 ≤ 4 / 25 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp25
  have b4 : (X.La C0 / X.k + 4 / (X.p : ℝ) ^ 2) * (4 * (X.a : ℝ) / X.p) ≤ (1 / 4 + 4 / 25) * (4 * ((X.a : ℝ) / 5)) := by
    have c1 : 4 * (X.a : ℝ) / X.p = 4 * ((X.a : ℝ) / X.p) := by ring
    rw [c1]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have b5 : 2 * X.La C0 * X.b' / X.k ≤ 2 * (1 / 4) * ((X.a : ℝ) / 5) := by
    have c1 : 2 * X.La C0 * X.b' / X.k = 2 * (X.La C0 / X.k) * X.b' := by ring
    rw [c1]
    exact mul_le_mul (by linarith) (hbp.trans b0) hb.le (by norm_num)
  unfold localOrderCap
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
