-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShiftPf.evV_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:20:45.054773+00:00
-- url     : https://prove2.me/submissions/747cd131-5802-4e1a-9b4d-faca9b2ba2c5

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_pt
import Theorems.hex_f2.hex_62.Thm_GlobalTheory_PlaceInt_MatAct_sm_pt
import Theorems.hex_78.hex_a6.Thm_GlobalTheory_T_mvPowerSeriesSubstConstTerms_local_algHom_spec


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
theorem _root_.solution {n : ℕ} (f : PS V n d) : evV (fun b => pt V d b) f = f := by
  have h0 : ∀ p : Fin n × Fin d, MvPowerSeries.constantCoeff ((pt V d p.1 : Pt V n d) p.2) = 0 :=
    fun p => MvPowerSeries.constantCoeff_X _
  have e := (GlobalTheory.T.mvPowerSeriesSubstConstTerms_local_algHom_spec V (Fin n × Fin d) (Fin n × Fin d) (Fin 0) (fun p => (pt V d p.1 : Pt V n d) p.2)
    (fun p => sm_pt p.1 p.2)).2.2.1 h0 f
  have hX : (fun p : Fin n × Fin d => (pt V d p.1 : Pt V n d) p.2) = MvPowerSeries.X := funext fun p => rfl
  show evC (fun p : Fin n × Fin d => (pt V d p.1 : Pt V n d) p.2) f = f
  rw [e, hX, MvPowerSeries.subst_self, id_eq]
end GlobalTheory.PlaceInt.ShiftPf
