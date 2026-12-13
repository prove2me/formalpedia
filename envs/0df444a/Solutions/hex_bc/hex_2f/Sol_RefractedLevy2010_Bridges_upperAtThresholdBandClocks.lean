-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperAtThresholdBandClocks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:01:43.762097+00:00
-- url     : https://prove2.me/submissions/bddedbb7-a12e-42a2-a0a6-309f2715e92f

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_02.hex_46.Thm_RefractedLevy2010_Bridges_refractedBeforeThreshold
import Theorems.hex_a7.hex_18.Thm_RefractedLevy2010_Bridges_upperAtRefractionThreshold

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

private theorem lowerLt {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) (s : ℝ≥0∞) :
    lower U c ω < s ↔ ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < s ∧ U t ω < c := by
  simp only [lower,iInf_lt_iff]
  exact ⟨fun ⟨t,h,ht⟩ => ⟨t,h.1,ht,h.2⟩, fun ⟨t,h,ht,h'⟩ => ⟨t,⟨h,h'⟩,ht⟩⟩

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ a x : ℝ) (hδ : 0 ≤ δ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ a x U) :
    let Y := baseProcess X x
    ∀ᵐ ω ∂P, upper U a ω = upper Y a ω ∧
      min (lower U 0 ω) (upper U a ω) = min (lower Y 0 ω) (upper Y a ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ upper U a ω → U t ω = Y t ω := by
  let Y := baseProcess X x
  filter_upwards [Bridges.refractedBeforeThreshold X δ a x U hU,
    Bridges.upperAtRefractionThreshold X δ a x hδ U hU] with ω hpre hup
  refine ⟨hup,?_,hpre⟩
  let T := upper U a ω
  rw [← hup]
  have H (s : ℝ≥0∞) (hs : s ≤ T) :
      lower U 0 ω < s ↔ lower Y 0 ω < s := by
    rw [lowerLt,lowerLt]
    constructor
    · rintro ⟨t,ht,hT,hl⟩
      refine ⟨t,ht,hT,?_⟩
      simpa only [Y,baseProcess,← hpre t (hT.le.trans hs)] using hl
    · rintro ⟨t,ht,hT,hl⟩
      refine ⟨t,ht,hT,?_⟩
      simpa only [Y,baseProcess,hpre t (hT.le.trans hs)] using hl
  apply le_antisymm
  · refine le_of_not_gt fun h => ?_
    have h1 : lower Y 0 ω < min (lower U 0 ω) T :=
      (min_lt_iff.mp h).resolve_right (min_le_right _ _).not_gt
    exact (min_le_left _ _).not_gt ((H _ (min_le_right _ _)).mpr h1)
  · refine le_of_not_gt fun h => ?_
    have h1 : lower U 0 ω < min (lower Y 0 ω) T :=
      (min_lt_iff.mp h).resolve_right (min_le_right _ _).not_gt
    exact (min_le_left _ _).not_gt ((H _ (min_le_right _ _)).mp h1)
