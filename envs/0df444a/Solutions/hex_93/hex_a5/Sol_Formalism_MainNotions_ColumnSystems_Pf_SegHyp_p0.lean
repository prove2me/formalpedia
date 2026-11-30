-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.SegHyp.p0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:48:00.564157+00:00
-- url     : https://prove2.me/submissions/c1ff776a-d295-418c-b4dd-96bb90f5fbda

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
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace SegHyp
theorem _root_.solution (H : SegHyp p S b' de be aS Q) : (5 : ℝ) ≤ (p : ℝ) := by
  exact_mod_cast H.p5
end SegHyp
end Formalism.MainNotions.ColumnSystems.Pf
