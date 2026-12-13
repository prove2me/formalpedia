-- Prove2me | solution 1 for RefractedLevy2010.Bridges.passageComparisonUntilLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:59:35.81571+00:00
-- url     : https://prove2.me/submissions/3483ef55-5c5d-48bb-a786-101c40462aec

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} (U V : ℝ≥0 → Ω → ℝ) (ω : Ω) (a b : ℝ)
    (hUV : ∀ t, V t ω ≤ U t ω)
    (hagree : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ lower U b ω → U t ω = V t ω) :
    lower U b ω = lower V b ω ∧
      (upper U a ω < lower U b ω ↔ upper V a ω < lower V b ω) ∧
      (upper U a ω < lower U b ω → upper U a ω = upper V a ω) := by
  have hLV : lower V b ω ≤ lower U b ω := by
    apply le_iInf₂
    intro t ht
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht.1,(hUV t).trans_lt ht.2⟩)
  have hLE : lower U b ω = lower V b ω := by
    refine le_antisymm ?_ hLV
    apply le_iInf₂
    intro t ht
    by_contra! hn
    have he : U t ω = V t ω := hagree t hn.le
    have hr : lower U b ω ≤ (t : ℝ≥0∞) :=
      (iInf_le _ t).trans (iInf_le _ ⟨ht.1,he ▸ ht.2⟩)
    exact hn.not_ge hr
  have hUVU : upper U a ω ≤ upper V a ω := by
    apply le_iInf₂
    intro t ht
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht.1,ht.2.trans_le (hUV t)⟩)
  have hVUU (h : upper U a ω < lower U b ω) : upper V a ω ≤ upper U a ω := by
    by_contra! h'
    have hc : upper U a ω < min (lower U b ω) (upper V a ω) := lt_min h h'
    obtain ⟨t,ht⟩ := iInf_lt_iff.mp hc
    obtain ⟨hs,hs'⟩ := iInf_lt_iff.mp ht
    have he : U t ω = V t ω := hagree t (hs'.le.trans (min_le_left _ _))
    have hr : upper V a ω ≤ (t : ℝ≥0∞) :=
      (iInf_le _ t).trans (iInf_le _ ⟨hs.1,he ▸ hs.2⟩)
    exact (hs'.trans_le (min_le_right _ _)).not_ge hr
  refine ⟨hLE,?_,fun h => le_antisymm hUVU (hVUU h)⟩
  constructor
  · intro h
    exact (hVUU h).trans_lt (h.trans_le hLE.le)
  · intro h
    exact hUVU.trans_lt (h.trans_le hLE.ge)
