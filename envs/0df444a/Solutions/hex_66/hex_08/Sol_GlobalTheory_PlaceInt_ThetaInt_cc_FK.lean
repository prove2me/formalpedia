-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ThetaInt.cc_FK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:02:39.436458+00:00
-- url     : https://prove2.me/submissions/db467e16-a240-453d-9e14-94c74832577a

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const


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
variable {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {h : PS K 2 d}
omit [Algebra ℚ K]
namespace GlobalTheory.PlaceInt.ThetaInt
theorem _root_.solution (i : Fin d) : constantCoeff (B.FK K i) = 0 := by
  show constantCoeff (MvPowerSeries.map (algebraMap V K) (B.G.F i)) = 0
  rw [MvPowerSeries.constantCoeff_map, B.G.const i, map_zero]
end GlobalTheory.PlaceInt.ThetaInt
