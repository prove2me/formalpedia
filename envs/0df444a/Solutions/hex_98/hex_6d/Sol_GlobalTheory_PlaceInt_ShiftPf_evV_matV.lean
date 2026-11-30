-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShiftPf.evV_matV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:13.590892+00:00
-- url     : https://prove2.me/submissions/ca528ec9-5da4-4940-a36c-59c18bade67f

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Theorems.hex_55.hex_58.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_comp
import Theorems.hex_60.hex_39.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_evV
import Theorems.hex_c4.hex_03.Thm_GlobalTheory_T_formalModuleMatrixApplyPoints_action_laws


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
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ShiftPf
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
variable {d : ℕ} {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.PlaceInt.ShiftPf
theorem _root_.solution (B : FB V d O) {n m k : ℕ} (p : Matrix (Fin n) (Fin n) O) {x : Fin n → Pt V m d} (hx : Sm x)
    {a : Fin m → Pt V k d} (ha : Sm a) :
    (fun b i => evV a (matV B p x b i)) = matV B p (fun b i => evV a (x b i)) := by
  have e1 := (GlobalTheory.T.formalModuleMatrixApplyPoints_action_laws V d O B n m p p x x (fun b i => hx b i) (fun b i => hx b i)).2.2.2.2.1
  have hx' : Sm (fun b i => evV a (x b i)) := fun b => sm_evV ha (hx b)
  have e2 := (GlobalTheory.T.formalModuleMatrixApplyPoints_action_laws V d O B n k p p (fun b i => evV a (x b i)) (fun b i => evV a (x b i))
    (fun b i => hx' b i) (fun b i => hx' b i)).2.2.2.2.1
  funext b i
  rw [← e1 b i, evV_comp hx ha, e2 b i]
end GlobalTheory.PlaceInt.ShiftPf
