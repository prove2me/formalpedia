-- Prove2me | solution 1 for GlobalTheory.GenFan.genFanSt_of_toroidalCharts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:42:30.07959+00:00
-- url     : https://prove2.me/submissions/34b07c87-1dd4-41d6-8b44-3d8f522974b3

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_9b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtOfToricChartStatement
import Definitions.hex_f3.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtInteriorPointStatement
import Definitions.hex_2c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsGlobalConditionsStatement
import Definitions.hex_81.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsPolarizedModelStatement
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFanOfToroidalCharts
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_c1.Thm_GlobalTheory_GenFan_exists_of_id
import Theorems.hex_0e.hex_96.Thm_GlobalTheory_GenFan_hasCones_iff
import Theorems.hex_b8.hex_03.Thm_GlobalTheory_MumfordChart_HasChartOf_exists_isToricChart
import Theorems.hex_a4.hex_02.Thm_GlobalTheory_T_coneAt_interior_point
import Theorems.hex_e8.hex_e7.Thm_GlobalTheory_T_coneAt_of_toric_chart
import Theorems.hex_94.hex_bc.Thm_GlobalTheory_T_toric_charts_global_conditions
import Theorems.hex_17.hex_00.Thm_GlobalTheory_T_toric_charts_polarized_model
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.GenFan
namespace GlobalTheory.GenFan
theorem _root_.solution (hP : GlobalTheory.Published.ToroidalChartsForFan) : GenFanSt := by
  intro E _ _ _ H D hr φ h₁ h₂ l Xo c
  obtain ⟨Y, BD, d, k, hd, -, hsm, hsnc, hsupp, hch, ha⟩ := hP E H D hr φ h₁ h₂ l Xo c
  refine ⟨Y, BD, d, k, hd, ⟨hsm, hsnc, fun x hx => ?_⟩, (hasCones_iff _ _).2 fun z => ?_,
    GlobalTheory.T.toric_charts_global_conditions φ h₁ h₂ Y BD d hsm hsnc hsupp hch, ha (GlobalTheory.T.toric_charts_polarized_model φ Y BD d hr hsm hsnc hsupp hch)⟩
  · obtain ⟨k, _, m, e, ξ, t, P, γ, -, -, hx', htc, -⟩ := (hch x hx).exists_isToricChart
    exact ⟨k, _, m, e, ξ, t, P, γ, hx', htc⟩
  · rcases exists_of_id Y z with ⟨x, hx, rfl⟩ | ⟨w, rfl⟩
    · exact GlobalTheory.T.coneAt_of_toric_chart φ Y BD d x (hch x hx)
    · exact GlobalTheory.T.coneAt_interior_point φ Y w
end GlobalTheory.GenFan
