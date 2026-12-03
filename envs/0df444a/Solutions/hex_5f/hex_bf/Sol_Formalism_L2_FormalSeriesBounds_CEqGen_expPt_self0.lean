-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.CEqGen.expPt_self0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T04:41:53.332181+00:00
-- url     : https://prove2.me/submissions/13c322d1-2d6b-448a-88e0-8b9096c32e62

import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
import Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
import Theorems.hex_20.hex_04.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_linW_const
import Theorems.hex_91.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_FBChart_self_chart_exp_constantCoeff
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum RowTiePCEqDer ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace Formalism.L2.FormalSeriesBounds.CEqGen
theorem _root_.solution (q : Fin 2 × (Fin 2 × Fin dd)) :
    MvPowerSeries.constantCoeff ((Y.rawSelf p).expPt q.1 q.2) = 0 :=
  constantCoeff_subst_zero (linW_const (Y.rawSelf p) q.1) (Y.self_chart_exp_constantCoeff p q.2)
end Formalism.L2.FormalSeriesBounds.CEqGen
