-- Prove2me | solution 1 for GlobalTheory.DepthRadii.radius_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:42:59.348774+00:00
-- url     : https://prove2.me/submissions/9e7193ab-bbb4-4621-9514-1bc25b647ed1

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_42.hex_16.Thm_GlobalTheory_DepthRadii_radius_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthRadii
namespace GlobalTheory.DepthRadii
theorem _root_.solution {p : ℕ} (hp : 3 ≤ p) (k : ℤ) : 0 ≤ radius p k := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  exact le_trans (div_nonneg zero_le_one hden.le) (radius_ge hp k)
end GlobalTheory.DepthRadii
