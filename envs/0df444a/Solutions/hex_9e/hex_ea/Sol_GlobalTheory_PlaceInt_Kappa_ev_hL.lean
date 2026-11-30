-- Prove2me | solution 1 for GlobalTheory.PlaceInt.Kappa.ev_hL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:43:57.196358+00:00
-- url     : https://prove2.me/submissions/d47f5600-ac98-410f-be0e-99c68399d24c

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Theorems.hex_08.hex_29.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_baseChange_eq_zero
import Theorems.hex_87.hex_42.Thm_GlobalTheory_PlaceInt_Kappa_mp_comp1
import Theorems.hex_95.hex_a2.Thm_GlobalTheory_PlaceInt_Kappa_germEv_germEv_two_points
import Theorems.hex_1f.hex_19.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_actK_eq_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_comp1
import Theorems.hex_f3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_pt
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.Kappa
variable {V : Type} [CommRing V] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O)
  (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] (hi : Function.Injective (algebraMap V K)) (h : PS K 2 d)
variable {B K h}
variable (B)
variable {B}
namespace GlobalTheory.PlaceInt.Kappa
theorem _root_.solution (w0 : O) {n : ℕ} {y : Pt V n d} (hy : GP y) :
    ev ![mp K y] (B.hL K h w0) = ev ![mp K y, mp K (comp1 (B.A.act w0) y)] h := by
  have hA := single_point_zero_constant (constantCoeff_baseChange_eq_zero K hy)
  have p0 : GP (pt K (n := 1) d 0) := gp_pt 0
  rw [FB.hL, germEv_germEv_two_points K _ hA p0 (gp_comp1 _ _ (constantCoeff_actK_eq_zero B K w0) p0), evP_comp1 _ hA _ _ p0, evP_pt _ hA,
    mp_comp1 K _ hy]
  rfl
end GlobalTheory.PlaceInt.Kappa
