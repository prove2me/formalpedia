-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.rband
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:20:17.306154+00:00
-- url     : https://prove2.me/submissions/b10a60ec-29a5-4818-b3e7-33605b9dbc69

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (ar a' b' de de' k x : ℝ) (hb : 0 < b') (hk : 0 < k) (hka : k ≤ ar) (ha : ar ≤ a') (ha1 : a' ≤ ar + 1)
    (hde0 : 0 ≤ de') (hde6 : de' < 1 / 6) (hde : de' + 1 / k ≤ de)
    (h : a' / b' * (1 - 2 * de') ≤ x ∧ x ≤ a' / b' * (1 + 2 * de')) :
    ar / b' * (1 - 2 * de) ≤ x ∧ x ≤ ar / b' * (1 + 2 * de) := by
  have har : 0 < ar := lt_of_lt_of_le hk hka
  have hk1 : 0 < 1 / k := by positivity
  have hab : ar / b' ≤ a' / b' := div_le_div_of_nonneg_right ha hb.le
  have hab0 : 0 ≤ ar / b' := by positivity
  constructor
  · refine le_trans ?_ h.1
    calc ar / b' * (1 - 2 * de) ≤ ar / b' * (1 - 2 * de') := mul_le_mul_of_nonneg_left (by linarith) hab0
      _ ≤ a' / b' * (1 - 2 * de') := mul_le_mul_of_nonneg_right hab (by linarith)
  · refine le_trans h.2 ?_
    have h1 : a' * (1 + 2 * de') ≤ ar * (1 + 2 * de) := by
      have a1 : a' * (1 + 2 * de') ≤ (ar + 1) * (1 + 2 * de') := mul_le_mul_of_nonneg_right ha1 (by linarith)
      have a2 : ar * (1 + 2 * de' + 2 * (1 / k)) ≤ ar * (1 + 2 * de) := mul_le_mul_of_nonneg_left (by linarith) har.le
      have a3 : 1 ≤ ar * (1 / k) := by
        rw [mul_one_div, le_div_iff₀ hk]
        linarith
      nlinarith
    calc a' / b' * (1 + 2 * de') = a' * (1 + 2 * de') / b' := by ring
      _ ≤ ar * (1 + 2 * de) / b' := div_le_div_of_nonneg_right h1 hb.le
      _ = _ := by ring
end Formalism.MainNotions.flipOneThree.Pf
