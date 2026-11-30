-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ThetaInt.ev_hL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:26:34.581601+00:00
-- url     : https://prove2.me/submissions/86281c55-1a32-4b64-9536-813ab72a597c

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Theorems.hex_f4.hex_00.Thm_GlobalTheory_PlaceInt_ThetaInt_constantCoeff_baseChange_eq_zero
import Theorems.hex_23.hex_cc.Thm_GlobalTheory_PlaceInt_ThetaInt_mp_comp1
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_8a.hex_b0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_ev__a7884319006c
import Theorems.hex_62.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_comp1
import Theorems.hex_f3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_pt
import Theorems.hex_17.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_eval_pair_points
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant
import Theorems.hex_5e.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_single_point_zero_constant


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
theorem _root_.solution (h : PS K 2 d) (w : O) {n : ℕ} (a : Pt V n d) (ha : GP a) :
    ev ![mp K a] (B.hL K h w) = ev ![mp K a, mp K (comp1 (B.A.act w) a)] h := by
  have hA : GP (mp K a) := constantCoeff_baseChange_eq_zero K ha
  have hK : GP (B.actK K w) := constantCoeff_baseChange_eq_zero K (B.A.const w)
  have g0 : GP (pt K (n := 1) d 0) := gp_pt 0
  have e : mp K (comp1 (B.A.act w) a) = comp1 (B.actK K w) (mp K a) := mp_comp1 K (B.A.act w) a ha
  rw [e, FB.hL, gt_ev_ev' _ _ (single_point_zero_constant hA) (pair_points_zero_constant g0 (gp_comp1 _ _ hK g0)), eval_pair_points,
    evP_comp1 _ (single_point_zero_constant hA) _ _ g0, evP_pt _ (single_point_zero_constant hA)]
  rfl
end GlobalTheory.PlaceInt.ThetaInt
