-- Prove2me | solution 1 for LevelStatements.Lv.blockSplit_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:37:34.872573+00:00
-- url     : https://prove2.me/submissions/7436c31f-5aa5-4e79-8566-605ce18afaea

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_4d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries
variable {O : Type} [CommRing O]
namespace LevelStatements.Lv
theorem _root_.solution (m : ℕ) : powerSeriesBlockSplit m (0 : ℕ → O) = 0 := by
  funext i
  ext j
  simp [powerSeriesBlockSplit]
end LevelStatements.Lv
