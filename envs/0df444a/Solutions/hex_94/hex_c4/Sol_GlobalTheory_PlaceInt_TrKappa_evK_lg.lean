-- Prove2me | solution 1 for GlobalTheory.PlaceInt.TrKappa.evK_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:20:10.276305+00:00
-- url     : https://prove2.me/submissions/5fd46e58-457e-4fd0-b70d-94fb5d7b32e9

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSymmetricTranslationUnitsEqKappaRatio
import Theorems.hex_08.hex_29.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_baseChange_eq_zero
import Theorems.hex_39.hex_ed.Thm_GlobalTheory_PlaceInt_Kappa_evV_eq_ev
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_PlaceInt_Kappa_toK_ev
import Theorems.hex_8a.hex_b0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_ev__a7884319006c
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.MatAct GlobalTheory.PlaceInt.Kappa
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.TrKappa
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] {B : FB V d O}
  (K : Type) [Field K] [Algebra ℚ K] [Algebra V K]
variable {K}
namespace GlobalTheory.PlaceInt.TrKappa
theorem _root_.solution (H : PS K 1 d) {k m : ℕ} (a : Fin k → SP B m) (ha : ∀ j, GP (a j).val) {x : SP B k} (hx : GP x.val) :
    evK K a ha (lg H x) = lg H (sL a x) := by
  have ha' : ∀ j, GP (mp K (a j).val) := fun j => constantCoeff_baseChange_eq_zero K (ha j)
  change ev (fun j => mp K (a j).val) (ev ![mp K x.val] H) = ev _ H
  rw [gt_ev_ev' _ _ ha' (single_point_zero_constant (constantCoeff_baseChange_eq_zero K hx))]
  congr 1
  funext j i
  fin_cases j
  change ev (fun j => mp K (a j).val) (FB.toK K (x.val i)) = FB.toK K (evV (fun j => (a j).val) (x.val i))
  rw [evV_eq_ev _ ha, toK_ev K _ ha]
end GlobalTheory.PlaceInt.TrKappa
