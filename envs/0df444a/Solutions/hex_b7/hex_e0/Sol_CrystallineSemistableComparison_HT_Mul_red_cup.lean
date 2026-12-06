-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Mul.red_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:46:44.938785+00:00
-- url     : https://prove2.me/submissions/dea9c992-71d7-44a0-b7d8-3bd5b69c8988

import Mathlib
import Definitions.hex_ee.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInJAlt
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Theorems.hex_46.hex_2c.Thm_CrystallineSemistableComparison_HT_Mul_le_cup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.Mul
open Pb
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
namespace CrystallineSemistableComparison.HT.Mul
theorem _root_.solution (c : b.R) {r r' s i j : ℕ} (h : r + r' = s) (z : HG Q r i) (z' : HG Q r' j) :
    redG' Q c s (i + j) (cupG Q h z z') = (okm Q c h).pair.cup rfl (redG' Q c r i z) (redG' Q c r' j z') :=
  le_cup (grOkQ Q h) (okm Q c h) _ _ _ _ _ _ rfl z z'
end CrystallineSemistableComparison.HT.Mul
