-- Prove2me | solution 1 for HumanAIComp.Bound.sup_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T05:48:21.584959+00:00
-- url     : https://prove2.me/submissions/34904406-f809-42e0-b37e-ff06e8e5f0df

import Mathlib
import Definitions.hex_59.hex_50.Def_MongeKantorovichYao_Defs
import Definitions.hex_59.hex_69.Def_HumanAIComp_Bound_MakarovBound

open MeasureTheory ProbabilityTheory Filter Topology

theorem solution (μa μb : Measure ℝ) [IsProbabilityMeasure μa] [IsProbabilityMeasure μb]
    (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ HumanAIComp.Bound.makarovBound δ μa μb := by
  unfold HumanAIComp.Bound.makarovBound
  have hbdd : BddAbove (Set.range fun t : ℝ => cdf μa t - cdf μb (t + δ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := cdf_le_one μa t
    have h2 := cdf_nonneg μb (t + δ)
    simp only
    linarith
  have hshift : Tendsto (fun t : ℝ => t + δ) atBot atBot :=
    tendsto_atBot_add_const_right _ δ tendsto_id
  have hlim : Tendsto (fun t : ℝ => cdf μa t - cdf μb (t + δ)) atBot (𝓝 0) := by
    have := (tendsto_cdf_atBot μa).sub ((tendsto_cdf_atBot μb).comp hshift)
    simpa using this
  exact le_of_tendsto' hlim fun t => le_ciSup hbdd t
