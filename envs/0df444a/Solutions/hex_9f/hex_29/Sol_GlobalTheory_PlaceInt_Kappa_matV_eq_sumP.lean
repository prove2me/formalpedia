-- Prove2me | solution 1 for GlobalTheory.PlaceInt.Kappa.matV_eq_sumP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:19:45.979376+00:00
-- url     : https://prove2.me/submissions/533c5b64-4df4-49b8-a61a-8c4586077cf1

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Theorems.hex_2e.hex_cf.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_act_eq_zero
import Theorems.hex_bb.hex_28.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_ofFn_eq_zero
import Theorems.hex_39.hex_ed.Thm_GlobalTheory_PlaceInt_Kappa_evV_eq_ev
import Theorems.hex_1a.hex_0c.Thm_GlobalTheory_PlaceInt_Kappa_foldr_addV
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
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
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
  [CharZero V] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O)
namespace GlobalTheory.PlaceInt.Kappa
theorem _root_.solution {n m : ℕ} (mu : Matrix (Fin n) (Fin n) O) (x : Fin n → Pt V m d) (hx : ∀ j, GP (x j))
    (i : Fin n) : matV B mu x i = sumP B fun j => comp1 (B.A.act (mu i j)) (x j) := by
  have e : (fun j => compV (B.A.act (mu i j)) (x j)) = fun j => comp1 (B.A.act (mu i j)) (x j) := by
    funext j c
    exact evV_eq_ev _ (single_point_zero_constant (hx j)) _
  rw [matV, e, sumP]
  exact foldr_addV B _ (constantCoeff_ofFn_eq_zero fun j => gp_comp1 _ _ (constantCoeff_act_eq_zero B _) (hx j))
end GlobalTheory.PlaceInt.Kappa
