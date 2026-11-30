-- Prove2me | solution 1 for QEC.Locality.unitSeparated_card_in_rectangle_le_six_mul_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T17:42:23.356204+00:00
-- url     : https://prove2.me/submissions/0a275266-d081-4419-82b5-40be3f5ac5e7

import Definitions.hex_6c.hex_6f.Def_QEC_Locality_OptimalTradeoff_Interaction
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_d6.hex_ef.Def_QEC_Locality_OptimalTradeoff_PackingTiling
import Theorems.hex_b9.hex_0a.Thm_QEC_Locality_packing_card_div_two_le_expanded_area
import Theorems.hex_e1.hex_50.Thm_QEC_Locality_expanded_area_le_three_mul_area

set_option autoImplicit false
open MeasureTheory Set Metric
noncomputable section
open scoped ENNReal
open QEC QEC.Locality
attribute [local instance] QEC.Locality.instClassicalDecidable
namespace QEC.Locality
theorem _root_.solution
    {i : Type*} [DecidableEq i]
    (embedding : QEC.Locality.UnitSeparatedEmbedding2D i) (s : Finset i)
    (lower upper : ℝ × ℝ)
    (hwidth : 1 ≤ upper.1 - lower.1) (hheight : 1 ≤ upper.2 - lower.2)
    (hmem : ∀ p ∈ s, embedding.point p ∈ rectangle lower upper) :
    (s.card : ℝ) ≤ 6 * ((upper.1 - lower.1) * (upper.2 - lower.2)) := by
  have hpack := packing_card_div_two_le_expanded_area embedding s lower upper
    (by linarith) (by linarith) hmem
  have harea := expanded_area_le_three_mul_area hwidth hheight
  nlinarith
end QEC.Locality
