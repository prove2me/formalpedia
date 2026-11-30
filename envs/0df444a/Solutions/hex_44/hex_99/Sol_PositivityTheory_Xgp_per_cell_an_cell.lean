-- Prove2me | solution 1 for PositivityTheory.Xgp.per_cell.an_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:12:35.33709+00:00
-- url     : https://prove2.me/submissions/56f3769a-3396-4872-aca0-dc00ed8c2c30

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Theorems.hex_48.hex_79.Thm_PositivityTheory_Xgp_per_cell_an_pow
import Theorems.hex_4f.hex_8d.Thm_ReciprocityTheory_AnForm_P_cellMat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_cell
variable {N : ℕ}
namespace PositivityTheory.Xgp.per_cell
theorem _root_.solution (a b : Fin N) (z : Pairs N → ℂ) : AnalyticAt ℂ (fun z => cellMat N z a b) z := by
  simp only [cellMat_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.fun_mul (an_pow k a b z)
end PositivityTheory.Xgp.per_cell
