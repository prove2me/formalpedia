-- Prove2me | solution 1 for BernoulliLSI.twoPointEntropyCoord_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:16:42.849134+00:00
-- url     : https://prove2.me/submissions/0deaee3e-b5d2-4dfc-bd19-fe4470e67db9

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Theorems.hex_84.hex_8b.Thm_BernoulliLSI_phi_convex_avg

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} (j : Fin n) (h : (Fin n → Bool) → ℝ)
    (ε : Fin n → Bool) :
    0 ≤ twoPointEntropyCoord j h ε := by
  unfold twoPointEntropyCoord
  set a := (h ε)^2
  set b := (h (flipCoord j ε))^2
  have ha_nn : 0 ≤ a := sq_nonneg _
  have hb_nn : 0 ≤ b := sq_nonneg _
  -- By Jensen: (a+b)/2 * log((a+b)/2) ≤ (a log a + b log b)/2
  have hconv := phi_convex_avg a b ha_nn hb_nn
  linarith
end BernoulliLSI
