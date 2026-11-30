-- Prove2me | solution 1 for GlobalTheory.TransUnit.IotaLaw.constantCoeff_inv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:13:57.521241+00:00
-- url     : https://prove2.me/submissions/9987ed5d-3d30-40da-9c19-aad71612d545

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Definitions.hex_77.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalIotaSeriesEqQuadraticInversionPartials
import Theorems.hex_e1.hex_75.Thm_GlobalTheory_TransUnit_IotaLaw_constantCoeff_act_eq_zero
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_TransUnit_Sm_act_val
import Theorems.hex_c0.hex_ac.Thm_GlobalTheory_TransUnit_Sm_inv_val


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
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.IotaLaw
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] {B : FB V d O} {n : ℕ}
namespace GlobalTheory.TransUnit.IotaLaw
theorem _root_.solution (x : Sm B n) (hx : GP x.1) : GP (x⁻¹).1 := by
  rw [Sm.inv_val, ← Sm.act_val]
  exact constantCoeff_act_eq_zero (-1) x hx
end GlobalTheory.TransUnit.IotaLaw
