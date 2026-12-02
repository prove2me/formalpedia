-- Prove2me | solution 1 for GlobalTheory.InterpC.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:17:57.73667+00:00
-- url     : https://prove2.me/submissions/7ac6f928-ada0-41b6-8816-accd31f29206

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_c3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_StrictMargin
import Theorems.hex_9a.hex_91.Thm_GlobalTheory_InterpC_strict_margin
import Theorems.hex_79.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_interpC_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InterpC
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.InterpC
theorem _root_.solution : PoinStatement (E := E) → KronHolPsiStatement (E := E) → InterpCStatement (E := E) :=
  fun hP hK => interpC_of hP hK strict_margin
end GlobalTheory.InterpC
