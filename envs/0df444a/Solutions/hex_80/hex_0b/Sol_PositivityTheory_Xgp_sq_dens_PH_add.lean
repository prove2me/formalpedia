-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.PH.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:59:22.263129+00:00
-- url     : https://prove2.me/submissions/ee46e814-8677-47b4-adeb-0f94ae9f5405

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_dens
open scoped ComplexOrder ContDiff
open PositivityTheory.Xgp.sq_dens.PH
variable {D : ℕ} {z : Fin D → ℂ}
namespace PositivityTheory.Xgp.sq_dens.PH
theorem _root_.solution {f g f' g' : (Fin D → ℂ) → ℝ} (h1 : PH z f g) (h2 : PH z f' g') :
    PH z (fun w => f w + f' w) (fun w => g w + g' w) := by
  obtain ⟨H1, hH1, e1⟩ := h1
  obtain ⟨H2, hH2, e2⟩ := h2
  refine ⟨fun w => H1 w + H2 w, hH1.add hH2, (e1.and e2).mono fun w hw => ?_⟩
  dsimp only
  rw [hw.1, hw.2, Complex.add_re]
  ring
end PositivityTheory.Xgp.sq_dens.PH
