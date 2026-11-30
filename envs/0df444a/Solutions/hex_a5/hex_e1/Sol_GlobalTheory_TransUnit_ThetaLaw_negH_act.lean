-- Prove2me | solution 1 for GlobalTheory.TransUnit.ThetaLaw.negH_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:17:02.096764+00:00
-- url     : https://prove2.me/submissions/39e9f123-331c-4206-9d3f-046b334e1072

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Definitions.hex_0e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartials
import Theorems.hex_0c.hex_f1.Thm_GlobalTheory_TransUnit_ThetaLaw_negH_val
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_PlaceInt_ThetaInt_ev_hL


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
open GlobalTheory.TransUnit
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.ThetaInt
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.ThetaLaw
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {n : ℕ}
variable (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K] {h : PS K 2 d}
namespace GlobalTheory.TransUnit.ThetaLaw
theorem _root_.solution (hh : B.IsCanonGauge K h) (w : O) (a : zeroPts B n) :
    ((negH B K hh a (act0 B w a)).toAdd : PS K n d) = -ev ![mp K a.1.1] (B.hL K h w) := by
  rw [negH_val, ev_hL (K := K) (B := B) h w a.1.1 a.2]
  rw [show (act0 B w a).1.1 = comp1 (B.A.act w) a.1.1 from smallPointsRingAction_coe_eq_comp B w a.1 a.2]
end GlobalTheory.TransUnit.ThetaLaw
