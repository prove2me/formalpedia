-- Prove2me | solution 1 for HumanAIComp.Bound.retained_cdf_le
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T16:46:26.753791+00:00
-- url     : https://prove2.me/submissions/d1f9c950-0b7a-4d38-a98a-6fc056c5c51d

import Mathlib
import Definitions.hex_59.hex_69.Def_HumanAIComp_Bound_MakarovBound
open MeasureTheory ProbabilityTheory Set Filter HumanAIComp.Bound
open scoped Topology ENNReal

private theorem gap_le (δ : ℝ) (a b : Measure ℝ) (x : ℝ) :
    cdf a x - cdf b (x+δ) ≤ makarovBound δ a b := by
  apply le_ciSup (f := fun x : ℝ => cdf a x - cdf b (x+δ)) _ x
  exact ⟨1,by rintro _ ⟨t,rfl⟩; linarith [cdf_le_one a t,cdf_nonneg b (t+δ)]⟩


theorem solution (μa μb : Measure ℝ) [IsProbabilityMeasure μa] [IsProbabilityMeasure μb]
    (δ : ℝ) (hδ : 0 ≤ δ) (hε : makarovBound δ μa μb < 1) :
    ∀ t : ℝ, max (cdf μa t - makarovBound δ μa μb) 0 ≤
      min (cdf μb (t + δ)) (1 - makarovBound δ μa μb) := by
  intro t; apply max_le <;> apply le_min
  · linarith [gap_le δ μa μb t]
  · linarith [cdf_le_one μa t]
  · exact cdf_nonneg μb _
  · linarith
