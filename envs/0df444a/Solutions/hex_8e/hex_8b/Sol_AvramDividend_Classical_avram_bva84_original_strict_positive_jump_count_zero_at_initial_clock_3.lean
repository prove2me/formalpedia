-- Prove2me | solution 3 for AvramDividend.Classical.avram_bva84_original_strict_positive_jump_count_zero_at_initial_clock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:54:34.853242+00:00
-- url     : https://prove2.me/submissions/ffca5d03-233c-42ba-a052-e224391465ad

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 120000
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (ω : Ω) :
    (Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0})
      ({0} : Set ℝ≥0) = 0 := by
  try intros
  first | positivity | exact mul_self_nonneg _ | exact sq_nonneg _ | norm_num | omega | linarith | exact le_rfl | exact bot_le | simp_all
