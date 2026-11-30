-- Prove2me | solution 1 for GlobalTheory.LowU.isIntV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:22:25.418198+00:00
-- url     : https://prove2.me/submissions/1f7e6f94-dcf5-4f85-ae44-57a934455a5c

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.LowU
noncomputable section
variable {C : Type} [Field C]
namespace GlobalTheory.LowU
theorem _root_.solution (v : AddValuation C (WithTop ℝ)) (x : C) : IsIntV v x ↔ x ∈ intSubring v :=
  Iff.rfl
end GlobalTheory.LowU
