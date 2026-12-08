-- Prove2me | solution 2 for AvramDividend.Classical.avram_bva84_original_strict_positive_jump_count_zero_at_initial_clock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:35:13.061495+00:00
-- url     : https://prove2.me/submissions/418f6423-7f22-433e-88ed-deb24835ab34

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (ω : Ω) :
    (Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0})
      ({0} : Set ℝ≥0) = 0 := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
