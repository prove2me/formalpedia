-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA.pb_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:10:18.971559+00:00
-- url     : https://prove2.me/submissions/e74d198a-c43d-4451-bf64-0ab872dd751c

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
theorem _root_.solution (a A B Y : ℝ) (ha : 0 ≤ a) (hA : 1 ≤ A) (hB : 1 ≤ B) (hY : 0 < Y) (hYB : Y ≤ B * A)
    (hAB : A ≤ B) : A ^ (-a) * B ^ (-a) ≤ Y ^ (-(a / 4)) * B ^ (-(a / 2)) := by
  have hB0 : 0 ≤ B := by linarith
  have hA1 : A ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
  have hBpos : 0 ≤ B ^ (-a) := Real.rpow_nonneg hB0 _
  have hYBB : Y ≤ B ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith
  have h2 : B ^ (-(a / 2)) ≤ Y ^ (-(a / 4)) := by
    have := Real.rpow_le_rpow_of_nonpos hY hYBB (show -(a / 4) ≤ 0 by linarith)
    rwa [← Real.rpow_mul hB0, show (2 : ℝ) * -(a / 4) = -(a / 2) by ring] at this
  have h3 : B ^ (-a) = B ^ (-(a / 2)) * B ^ (-(a / 2)) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have hBh : 0 ≤ B ^ (-(a / 2)) := Real.rpow_nonneg hB0 _
  calc A ^ (-a) * B ^ (-a) ≤ 1 * B ^ (-a) := mul_le_mul_of_nonneg_right hA1 hBpos
    _ = B ^ (-(a / 2)) * B ^ (-(a / 2)) := by rw [one_mul, h3]
    _ ≤ Y ^ (-(a / 4)) * B ^ (-(a / 2)) := mul_le_mul_of_nonneg_right h2 hBh
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
