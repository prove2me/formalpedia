-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Ai_add_mul_le_A0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:41:12.981373+00:00
-- url     : https://prove2.me/submissions/a8b33cf0-a389-4df3-82af-42f28956a5bf

import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_30.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_AiAddMulLeA0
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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {Ai A0 de ε k p N1 La s : ℝ} (hAi : 0 ≤ Ai) (hA : Ai * (1 + de) < A0) (hde : 40 * ε ≤ de)
    (hde6 : de < 1 / 6) (hε : ε = N1 * La / k) (hk : 5 ≤ k) (hkA : k ≤ A0) (hp : k ^ 2 ≤ p) (hLa : 1 ≤ La)
    (hN1 : 1 ≤ N1) (_hs0 : 0 ≤ s) (hs : s ≤ N1) :
    Ai + s * (2 * (Ai + k) / p + 2 * La * A0 / k) ≤ A0 := by
  have hk0 : 0 < k := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hA0 : 0 < A0 := by linarith
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hde0 : 0 ≤ de := by linarith
  have hAiA : Ai ≤ A0 := by nlinarith

  have h1 : A0 * de < (A0 - Ai) * (1 + de) := by nlinarith
  have h2 : (A0 - Ai) * (1 + de) ≤ (A0 - Ai) * (7 / 6) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : A0 * (40 * ε) ≤ A0 * de := mul_le_mul_of_nonneg_left hde hA0.le
  have h4 : 34 * (ε * A0) ≤ A0 - Ai := by nlinarith

  have c1 : 2 * (Ai + k) / p ≤ 4 * A0 / k ^ 2 := by
    rw [div_le_div_iff₀ hp0 (by positivity)]
    have : 2 * (Ai + k) ≤ 4 * A0 := by linarith
    calc 2 * (Ai + k) * k ^ 2 ≤ 4 * A0 * k ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ 4 * A0 * p := mul_le_mul_of_nonneg_left hp (by positivity)
  have c2 : 4 * A0 / k ^ 2 ≤ La * A0 / k := by
    rw [div_le_div_iff₀ (by positivity) hk0]
    have : 4 * A0 * k ≤ La * A0 * k * k := by
      have : 4 * A0 ≤ La * A0 * k := by nlinarith [mul_le_mul hLa hk (by norm_num) (by linarith)]
      nlinarith
    nlinarith
  have c3 : 2 * (Ai + k) / p + 2 * La * A0 / k ≤ 3 * (La * A0 / k) := by
    have : 2 * La * A0 / k = 2 * (La * A0 / k) := by ring
    linarith
  have c30 : 0 ≤ La * A0 / k := by positivity
  have c4 : s * (2 * (Ai + k) / p + 2 * La * A0 / k) ≤ N1 * (3 * (La * A0 / k)) :=
    mul_le_mul hs c3 (by positivity) (by linarith)
  have c5 : N1 * (3 * (La * A0 / k)) = 3 * (ε * A0) := by rw [hε]; ring
  have c6 : 0 ≤ ε * A0 := by positivity
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
