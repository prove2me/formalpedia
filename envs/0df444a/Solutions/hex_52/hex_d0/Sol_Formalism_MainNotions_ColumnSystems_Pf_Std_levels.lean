-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:11:25.894169+00:00
-- url     : https://prove2.me/submissions/84e364ec-d7c7-4e08-a203-022f7846050d

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Theorems.hex_98.hex_a7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_p1
import Theorems.hex_c3.hex_5e.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_pos_lt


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
theorem _root_.solution (h : Std C0 Cde CE1 CE2 H X) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) :
    (0 : ℝ) < ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) ∧
    (0 : ℝ) < (X.p : ℝ) ^ ((segDists X.TT j).get i) ∧
    ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) * (X.p : ℝ) ^ ((segDists X.TT j).get i) =
      ((X.p ^ segG X.TT j : ℕ) : ℝ) ∧
    ((X.p ^ segG X.TT j : ℕ) : ℝ) ≤ X.Q ∧
    ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) ≤ ((X.p ^ segG X.TT j : ℕ) : ℝ) := by
  obtain ⟨_, hdG⟩ := dist_pos_lt X.TT j i
  have hp1 := h.p1
  have hp0 : (0 : ℝ) < X.p := by linarith
  refine ⟨by push_cast; positivity, by positivity, ?_, ?_, ?_⟩
  · push_cast
    rw [← pow_add]
    congr 1
    omega
  · push_cast
    exact pow_le_pow_right₀ hp1 (h.segB j).1
  · push_cast
    exact pow_le_pow_right₀ hp1 (Nat.sub_le _ _)
end Std
end Formalism.MainNotions.ColumnSystems.Pf
