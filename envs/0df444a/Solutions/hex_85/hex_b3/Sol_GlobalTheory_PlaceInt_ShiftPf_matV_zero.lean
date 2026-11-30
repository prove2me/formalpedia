-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShiftPf.matV_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:00:37.697402+00:00
-- url     : https://prove2.me/submissions/42274df3-2d01-497c-8121-706962af08a7

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Theorems.hex_2f.hex_ea.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_zero
import Theorems.hex_11.hex_84.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_matV
import Theorems.hex_c4.hex_03.Thm_GlobalTheory_T_formalModuleMatrixApplyPoints_action_laws
import Theorems.hex_cb.hex_4d.Thm_GlobalTheory_T_maximal_ideal_formal_points_form_module
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
namespace GlobalTheory.PlaceInt.ShiftPf
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
variable {d : ℕ} {O : Type} [CommRing O] [StarRing O]
private lemma eq_zero_of_addV_self_eq (B : FB V d O) {n : ℕ} {z : Pt V n d} (hz : Sm1 z)
    (h : addV B.G.F z z = z) : z = 0 := by
  have Tz := GlobalTheory.T.maximal_ideal_formal_points_form_module V d O B n z z z hz hz hz
  have hw : Sm1 (compV (B.A.act (-1)) z) := (Tz.2.2.2.2.2.2.2 (-1) 0).1
  have T := GlobalTheory.T.maximal_ideal_formal_points_form_module V d O B n z z (compV (B.A.act (-1)) z) hz hz hw
  calc z = addV B.G.F z 0 := T.2.2.2.1.symm
    _ = addV B.G.F z (addV B.G.F z (compV (B.A.act (-1)) z)) := by rw [Tz.2.2.2.2.1]
    _ = addV B.G.F (addV B.G.F z z) (compV (B.A.act (-1)) z) := T.2.2.1.symm
    _ = addV B.G.F z (compV (B.A.act (-1)) z) := by rw [h]
    _ = 0 := Tz.2.2.2.2.1
end GlobalTheory.PlaceInt.ShiftPf
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ShiftPf
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
variable {d : ℕ} {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.PlaceInt.ShiftPf
theorem _root_.solution (B : FB V d O) {n m : ℕ} (p : Matrix (Fin n) (Fin n) O) :
    matV B p (0 : Fin n → Pt V m d) = 0 := by
  have h0 : Sm (0 : Fin n → Pt V m d) := fun _ => sm_zero
  have e3 : matV B p (fun b => addV B.G.F ((0 : Fin n → Pt V m d) b) ((0 : Fin n → Pt V m d) b))
      = fun b => addV B.G.F (matV B p 0 b) (matV B p 0 b) :=
    (GlobalTheory.T.formalModuleMatrixApplyPoints_action_laws V d O B n m p p 0 0 (fun b i => h0 b i) (fun b i => h0 b i)).2.2.1
  have hz : (fun b => addV B.G.F ((0 : Fin n → Pt V m d) b) ((0 : Fin n → Pt V m d) b)) = 0 := by
    funext b
    exact (GlobalTheory.T.maximal_ideal_formal_points_form_module V d O B m 0 0 0 sm_zero sm_zero sm_zero).2.2.2.1
  rw [hz] at e3
  funext b
  exact eq_zero_of_addV_self_eq B (sm_matV B p h0 b) (congrFun e3 b).symm
end GlobalTheory.PlaceInt.ShiftPf
