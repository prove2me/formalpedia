-- Prove2me | solution 1 for GlobalTheory.PlaceInt.TrKappa.cc_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:23.035155+00:00
-- url     : https://prove2.me/submissions/78524a6c-8ccf-45bb-913f-0be578b8fc5b

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSymmetricTranslationUnitsEqKappaRatio
import Theorems.hex_08.hex_29.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_baseChange_eq_zero
import Theorems.hex_55.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev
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
theorem _root_.solution {H : PS K 1 d} (hH : MvPowerSeries.constantCoeff H = 0) {m : ℕ} {x : SP B m} (hx : GP x.val) :
    MvPowerSeries.constantCoeff (lg H x) = 0 := gt_const_ev _ (single_point_zero_constant (constantCoeff_baseChange_eq_zero K hx)) _ hH
end GlobalTheory.PlaceInt.TrKappa
