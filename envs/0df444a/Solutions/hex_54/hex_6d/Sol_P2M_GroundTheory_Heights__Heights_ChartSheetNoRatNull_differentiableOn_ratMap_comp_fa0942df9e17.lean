-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiableOn_ratMap_comp_fa0942df9e17
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:20:57.492775+00:00
-- url     : https://prove2.me/submissions/248b7ddc-c7b4-4699-9ea5-07907d04fea7

import Mathlib
import Definitions.hex_70.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSheetNoRatNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_be.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSheetNoRatNull
import Theorems.hex_59.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiable_eval_a99561e500fa
import Theorems.hex_01.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_IsDegZeroSmooth_mul_ac2f2d59f4e1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
theorem _root_.solution {U : Set (Fin d → ℂ)} {s : (Fin d → ℂ) → Fin n → ℂ}
    (p : Fin d → MvPolynomial (Fin n) ℂ) (q : MvPolynomial (Fin n) ℂ) (hsd : DifferentiableOn ℂ s U) :
    DifferentiableOn ℂ (fun w => RatChart.ratMap p q (s w)) (U ∩ s ⁻¹' {x | eval x q ≠ 0}) := by
  rw [differentiableOn_pi]
  intro r
  have hs' := hsd.mono (Set.inter_subset_left (t := s ⁻¹' {x | eval x q ≠ 0}))
  have hnum : DifferentiableOn ℂ (fun w => eval (s w) (p r)) (U ∩ s ⁻¹' {x | eval x q ≠ 0}) :=
    (differentiable_eval (p r)).comp_differentiableOn hs'
  have hden : DifferentiableOn ℂ (fun w => eval (s w) q) (U ∩ s ⁻¹' {x | eval x q ≠ 0}) :=
    (differentiable_eval q).comp_differentiableOn hs'
  show DifferentiableOn ℂ (fun w => eval (s w) (p r) / eval (s w) q) _
  simp only [div_eq_mul_inv]
  exact hnum.mul (hden.inv fun w hw => hw.2)
end GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
