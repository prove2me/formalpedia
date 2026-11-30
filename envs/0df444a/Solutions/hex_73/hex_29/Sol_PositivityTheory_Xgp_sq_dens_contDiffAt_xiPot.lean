-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.contDiffAt_xiPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:04:21.664353+00:00
-- url     : https://prove2.me/submissions/c8a8cc64-f2b7-4fa1-aa1b-a7ccafb469ae

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
import Theorems.hex_80.hex_0b.Thm_PositivityTheory_Xgp_sq_dens_PH_add
import Theorems.hex_16.hex_f7.Thm_PositivityTheory_Xgp_sq_dens_PH_sub
import Theorems.hex_5b.hex_85.Thm_PositivityTheory_Xgp_sq_dens_PH_comp
import Theorems.hex_32.hex_3c.Thm_PositivityTheory_Xgp_sq_dens_herm2_line_expand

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
namespace PositivityTheory.Xgp.sq_dens
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → Matrix (Fin 2) (Fin 2) ℂ}
    {b : E → ℂ} {x : E} (hF : ∀ p q, ContDiffAt ℝ 2 (fun y => F y p q) x) (hb : ContDiffAt ℝ 2 b x)
    (hpos : (F x).PosDef) : ContDiffAt ℝ 2 (fun y => xiPot (F y) (b y)) x := by
  have e : (fun y => xiPot (F y) (b y)) = fun y =>
      -Real.log (F y 0 0 + F y 0 1 * b y + (starRingEnd ℂ) (b y) * F y 1 0 + (starRingEnd ℂ) (b y) * F y 1 1 * b y).re
        + (1 / 2) * Real.log (F y 0 0 * F y 1 1 - F y 0 1 * F y 1 0).re := by
    funext y
    rw [xiPot, herm2_line_expand, Matrix.det_fin_two]
  have hpos1 : 0 < (herm2 (F x) ![1, b x] ![1, b x]).re := by
    have hne : (![1, b x] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
    exact (Complex.lt_def.mp (hpos.dotProduct_mulVec_pos hne)).1
  have hpos2 : 0 < (F x).det.re := (Complex.lt_def.mp hpos.det_pos).1
  rw [herm2_line_expand] at hpos1
  rw [Matrix.det_fin_two] at hpos2
  rw [e]
  have hc : ContDiffAt ℝ 2 (fun y => (starRingEnd ℂ) (b y)) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x hb
  have hS := (((hF 0 0).add ((hF 0 1).mul hb)).add (hc.mul (hF 1 0))).add ((hc.mul (hF 1 1)).mul hb)
  have hD := ((hF 0 0).mul (hF 1 1)).sub ((hF 0 1).mul (hF 1 0))
  have hSr : ContDiffAt ℝ 2 (fun y => (F y 0 0 + F y 0 1 * b y + (starRingEnd ℂ) (b y) * F y 1 0 +
      (starRingEnd ℂ) (b y) * F y 1 1 * b y).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x hS
  have hDr : ContDiffAt ℝ 2 (fun y => (F y 0 0 * F y 1 1 - F y 0 1 * F y 1 0).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x hD
  exact (hSr.log hpos1.ne').neg.add (contDiffAt_const.mul (hDr.log hpos2.ne'))
end PositivityTheory.Xgp.sq_dens
