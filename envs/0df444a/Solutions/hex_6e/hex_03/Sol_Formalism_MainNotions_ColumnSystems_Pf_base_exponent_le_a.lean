-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.base_exponent_le_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:51:57.246779+00:00
-- url     : https://prove2.me/submissions/50746a57-405f-4d1e-a17c-093e2ca7ca02

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB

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
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (p : ℕ) (hp : 0 < p) (S : SegData s) (hE : 0 ≤ S.E0) :
    (S.A0 p : ℝ) ≤ (S.a : ℝ) / (p : ℝ) ^ S.G := by
  unfold SegData.A0 SegData.Qj
  push_cast
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq : (0 : ℝ) < (p : ℝ) ^ S.G := pow_pos hp' _
  refine (Int.floor_le _).trans ?_
  gcongr
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
