-- Prove2me | solution 1 for AvramDividend.Classical.chat04_killed_discounted_scale_martingale
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:04:56.572686+00:00
-- url     : https://prove2.me/submissions/6954737b-eec8-4182-a2f3-20b0fb7f2f04

import Theorems.hex_c9.hex_be.Thm_AvramDividend_Classical_avram_p4_f6_original_killed_scale_martingale_all_variation
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open AvramDividend.Classical MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
theorem _root_.solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (x : ℝ) :
    Martingale
      (fun t ω =>
        ({ω | ∀ s : ℝ≥0, s ≤ t → 0 ≤ x + X.X s ω}).indicator
          (fun ω => Real.exp (-(q * (t : ℝ))) * W (x + X.X t ω)) ω)
      𝓕 P  := by
  first
  | exact @_root_.AvramDividend.Classical.avram_p4_f6_original_killed_scale_martingale_all_variation
  | (apply @_root_.AvramDividend.Classical.avram_p4_f6_original_killed_scale_martingale_all_variation <;> assumption)
  | (intros; apply @_root_.AvramDividend.Classical.avram_p4_f6_original_killed_scale_martingale_all_variation <;> assumption)
  | (intros; exact _root_.AvramDividend.Classical.avram_p4_f6_original_killed_scale_martingale_all_variation ‹_›)

