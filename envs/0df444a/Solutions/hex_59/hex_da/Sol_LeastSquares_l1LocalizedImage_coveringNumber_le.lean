-- Prove2me | solution 1 for LeastSquares.l1LocalizedImage_coveringNumber_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:23:32.479968+00:00
-- url     : https://prove2.me/submissions/0a009c12-43a8-43bc-8b7d-fd72067c13a1

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
import Theorems.hex_48.hex_b3.Thm_LeastSquares_l1BallImage_coveringNumber_le
import Theorems.hex_29.hex_65.Thm_LeastSquares_l1LocalizedImage_subset_l1BallImage
import Theorems.hex_1e.hex_85.Thm_coveringNumber_mono_set


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    {R δ ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hcol : columnNormBound x) (hn : 0 < n) :
    coveringNumber ε (l1LocalizedImage x R δ) ≤ (2 * d + 1) ^ ⌈R ^ 2 / ε ^ 2⌉₊ := by
  calc coveringNumber ε (l1LocalizedImage x R δ)
      ≤ coveringNumber ε (l1BallImage x R) :=
        coveringNumber_mono_set (l1LocalizedImage_subset_l1BallImage x R δ)
    _ ≤ (2 * d + 1) ^ ⌈R ^ 2 / ε ^ 2⌉₊ :=
        l1BallImage_coveringNumber_le hR hε x hcol hn
end LeastSquares
