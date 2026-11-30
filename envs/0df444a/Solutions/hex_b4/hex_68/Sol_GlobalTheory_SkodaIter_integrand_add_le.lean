-- Prove2me | solution 1 for GlobalTheory.SkodaIter.integrand_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:17:49.098639+00:00
-- url     : https://prove2.me/submissions/9f1d8bd8-81ef-4530-9d4b-7daa6c89f169

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_e8.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfD
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_7f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IntegrandAemeasurable
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.SkodaIter
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace GlobalTheory.SkodaIter
theorem _root_.solution (s : Fin n → V n → ℂ) (ph : V n → ℝ) (t : ℝ) (G G' : V n → ℂ) (z : V n) :
    integrand s ph t (fun y => G y + G' y) z ≤
      2 * integrand s ph t G z + 2 * integrand s ph t G' z := by
  simp only [integrand]
  have hA : 0 ≤ (∑ k, ‖s k z‖ ^ 2) ^ (-t) := Real.rpow_nonneg (by positivity) _
  have hE : 0 < Real.exp (-ph z) := Real.exp_pos _
  have hAE : 0 ≤ (∑ k, ‖s k z‖ ^ 2) ^ (-t) * Real.exp (-ph z) := mul_nonneg hA hE.le
  have hn : ‖G z + G' z‖ ^ 2 ≤ 2 * ‖G z‖ ^ 2 + 2 * ‖G' z‖ ^ 2 := by
    have := norm_add_le (G z) (G' z)
    nlinarith [norm_nonneg (G z), norm_nonneg (G' z), norm_nonneg (G z + G' z), sq_nonneg (‖G z‖ - ‖G' z‖)]
  have ha : 0 ≤ ‖G z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-t) * Real.exp (-ph z) := by
    rw [mul_assoc]; exact mul_nonneg (sq_nonneg _) hAE
  have hb : 0 ≤ ‖G' z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-t) * Real.exp (-ph z) := by
    rw [mul_assoc]; exact mul_nonneg (sq_nonneg _) hAE
  calc ENNReal.ofReal (‖G z + G' z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-t) * Real.exp (-ph z))
      ≤ ENNReal.ofReal (2 * (‖G z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-t) * Real.exp (-ph z)) +
          2 * (‖G' z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-t) * Real.exp (-ph z))) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_right hn hAE]
    _ = ENNReal.ofReal (2 * (‖G z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-t) * Real.exp (-ph z))) +
          ENNReal.ofReal (2 * (‖G' z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-t) * Real.exp (-ph z))) :=
        ENNReal.ofReal_add (mul_nonneg zero_le_two ha) (mul_nonneg zero_le_two hb)
    _ = 2 * ENNReal.ofReal (‖G z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-t) * Real.exp (-ph z)) +
          2 * ENNReal.ofReal (‖G' z‖ ^ 2 * (∑ k, ‖s k z‖ ^ 2) ^ (-t) * Real.exp (-ph z)) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two]
        simp
end GlobalTheory.SkodaIter
