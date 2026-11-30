-- Prove2me | solution 1 for PositivityTheory.Xgn.SmallPotentialLimit.defect_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:07:08.479498+00:00
-- url     : https://prove2.me/submissions/c0171ae9-b85d-434c-af57-00dd32eaf8e2

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Theorems.hex_03.hex_89.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_continuousAt_of_smoothOn
import Theorems.hex_5c.hex_21.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_isClosed_bdry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SmallPotentialLimit
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
variable {e : ℕ} {σ : Type} (S : AnSys e σ)
namespace PositivityTheory.Xgn.SmallPotentialLimit
theorem _root_.solution (a : σ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ S.t₀) :
    ContinuousOn (fun y => S.ph a y - S.phT a t y) (bdry S.s)ᶜ := by
  have hcl : IsClosed (bdry S.s) := LeviFormBoundaryTopology.isClosed_bdry S.sec
  intro y hy
  exact ((LeviFormBoundaryTopology.continuousAt_of_smoothOn S.A hcl.isOpen_compl (S.sing a).2.1 hy).sub
    (LeviFormBoundaryTopology.continuousAt_of_smoothOn S.A isOpen_univ ((S.reg a).2.2 t h0 h1).1
      (Set.mem_univ y))).continuousWithinAt
end PositivityTheory.Xgn.SmallPotentialLimit
