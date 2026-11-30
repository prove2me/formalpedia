-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ThetaInt.mp_addOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:12:12.747794+00:00
-- url     : https://prove2.me/submissions/50342cfe-e53f-4da1-8178-1dc33d0737fd

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Theorems.hex_86.hex_35.Thm_GlobalTheory_PlaceInt_ThetaInt_toK_ev
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ThetaInt
variable {V : Type} [CommRing V] {d : ℕ} (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K]
omit [Algebra ℚ K]
namespace GlobalTheory.PlaceInt.ThetaInt
theorem _root_.solution {n : ℕ} (G : FGLaw V d) (a b : Pt V n d) (ha : GP a) (hb : GP b) :
    mp K (addOf G.F a b) = addOf (G.mapF (algebraMap V K)) (mp K a) (mp K b) := by
  funext i
  show FB.toK K (ev ![a, b] (G.F i)) = ev ![mp K a, mp K b] (FB.toK K (G.F i))
  rw [toK_ev K ![a, b] (pair_points_zero_constant ha hb)]
  congr 1
  funext j
  fin_cases j <;> rfl
end GlobalTheory.PlaceInt.ThetaInt
