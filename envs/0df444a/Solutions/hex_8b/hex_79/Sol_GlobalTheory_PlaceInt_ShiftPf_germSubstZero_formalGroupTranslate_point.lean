-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShiftPf.germSubstZero_formalGroupTranslate_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:00:37.52684+00:00
-- url     : https://prove2.me/submissions/f5e5dabd-6106-4401-b9e8-d8a14e0a61ef

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Theorems.hex_bc.hex_be.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_pt
import Theorems.hex_c8.hex_17.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_cpt
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_pt
import Theorems.hex_2f.hex_ea.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_zero
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_cpt
import Theorems.hex_61.hex_b3.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_addV
import Theorems.hex_5e.hex_10.Thm_GlobalTheory_PlaceInt_ShiftPf_zero_addV
import Theorems.hex_49.hex_75.Thm_GlobalTheory_PlaceInt_FormalPts_zero_addV
import Theorems.hex_f2.hex_62.Thm_GlobalTheory_PlaceInt_MatAct_sm_pt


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
theorem _root_.solution (B : FB V d O) {n : ℕ} {α : Fin n → Fin d → V} (hα : ∀ b, Small (α b)) :
    (fun b i => evV (0 : Fin n → Pt V 0 d) (addV B.G.F (pt V d b) (cpt (α b)) i)) = fun b => cpt (α b) := by
  have h0 : Sm (0 : Fin n → Pt V 0 d) := fun _ => sm_zero
  funext b
  rw [evV_addV B.G.F h0 (sm_pt b) (sm_cpt (hα b)), evV_pt h0 b, evV_cpt h0 (α b)]
  exact zero_addV B (sm_cpt (hα b))
end GlobalTheory.PlaceInt.ShiftPf
