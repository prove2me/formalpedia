-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.oc_grad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:39.561656+00:00
-- url     : https://prove2.me/submissions/4a532bae-5178-4cac-801a-de89edb44c3c

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_a1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalPshRegularizationLogBoundStatement
import Definitions.hex_58.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalRegularizationGradientBoundStatement
import Definitions.hex_51.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MollifyConvergesC2Rate
import Definitions.hex_77.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {D : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {r C₅ Q a b : ℝ} (hr : 1 ≤ r) (hC₅ : 0 ≤ C₅) (hQ : 0 ≤ Q) (ha : a ≤ Q)
    (hb : b ≤ C₅ * r ^ C₅ * Real.exp (r / 2)) :
    a + b ≤ (C₅ + Q) * r ^ (C₅ + Q) * Real.exp (r / 2) := by
  have h1 : r ^ C₅ ≤ r ^ (C₅ + Q) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have h2 : 1 ≤ r ^ (C₅ + Q) := Real.one_le_rpow hr (by linarith)
  have h3 : 1 ≤ Real.exp (r / 2) := Real.one_le_exp (by linarith)
  have h4 : 1 ≤ r ^ (C₅ + Q) * Real.exp (r / 2) := by nlinarith
  have h5 : C₅ * r ^ C₅ * Real.exp (r / 2) ≤ C₅ * (r ^ (C₅ + Q) * Real.exp (r / 2)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) hC₅
  nlinarith
end GlobalTheory.CompanionTheory.Ar.Giv
