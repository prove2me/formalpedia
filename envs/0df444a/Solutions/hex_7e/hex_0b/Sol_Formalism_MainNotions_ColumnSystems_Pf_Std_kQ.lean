-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.kQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:43:54.150338+00:00
-- url     : https://prove2.me/submissions/1698a0fb-cd94-45af-820d-2a361472e6dc

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5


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
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace Std
theorem _root_.solution (hH : 1 ≤ H) (h : Std C0 Cde CE1 CE2 H X) : X.k ^ 3 * X.Q ≤ X.b' := by
  have hk : 0 < X.k := by linarith [h.k5]
  have hQ1 := h.Q1
  have hQ0 : 0 < X.Q := by linarith
  have hQ4 : X.Q ≤ X.Q ^ 4 := by
    calc X.Q = X.Q ^ 1 := (pow_one _).symm
      _ ≤ X.Q ^ 4 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hHNY : 1 ≤ H * X.N * X.Y :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH (by linarith [h.N2])) h.Y1
  have a1 : X.k ^ 3 * X.Q ≤ X.k ^ 3 * X.Q ^ 4 := mul_le_mul_of_nonneg_left hQ4 (by positivity)
  have a2 : X.k ^ 3 * X.Q ^ 4 * 1 ≤ X.k ^ 3 * X.Q ^ 4 * (H * X.N * X.Y) :=
    mul_le_mul_of_nonneg_left hHNY (by positivity)
  have a3 := h.Hb
  nlinarith
end Std
end Formalism.MainNotions.ColumnSystems.Pf
