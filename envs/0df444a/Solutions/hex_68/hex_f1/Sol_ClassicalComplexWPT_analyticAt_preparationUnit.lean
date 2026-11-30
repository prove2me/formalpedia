-- Prove2me | solution 1 for ClassicalComplexWPT.analyticAt_preparationUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:14:02.435904+00:00
-- url     : https://prove2.me/submissions/891bb54b-9d31-4dd1-8b12-5a626cb254d1

import Definitions.hex_32.hex_d2.Def_ClassicalComplexWPT_PreparationSequences
import Definitions.hex_11.hex_b2.Def_ClassicalComplexWPT_WeightedEvaluation
import Definitions.hex_a3.hex_20.Def_ClassicalComplexWPT_L1PolynomialEvaluation
import Definitions.hex_d4.hex_0a.Def_ClassicalComplexWPT_WeightedGermEvaluation
import Definitions.hex_f7.hex_9c.Def_ClassicalComplexWPT_PublicExistence
import Theorems.hex_53.hex_59.Thm_ClassicalComplexWPT_analyticAt_preparationQuotientEval
import Theorems.hex_c8.hex_c9.Thm_ClassicalComplexWPT_preparationQuotientEval_zero

set_option autoImplicit true
open Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
open ClassicalComplexWPT
namespace ClassicalComplexWPT
theorem _root_.solution {n : ℕ}
    (p : FormalMultilinearSeries ℂ (Ambient n) ℂ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ)
    (hq : AnalyticAt ℂ (normalizedPreparationQuotient p r hr d) 0)
    (hq0 : normalizedPreparationQuotient p r hr d 0 0 = 1) :
    AnalyticAt ℂ (preparationUnit p r hr d) 0 := by
  have hQ := analyticAt_preparationQuotientEval p r hr d hq
  have hQ0 : preparationQuotientEval p r hr d 0 ≠ 0 := by
    rw [preparationQuotientEval_zero, hq0]
    exact one_ne_zero
  exact analyticAt_const.mul (hQ.inv hQ0)
end ClassicalComplexWPT
