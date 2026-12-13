-- Prove2me | solution 1 for RefractedLevy2010.Bridges.shiftedNegativePath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:44:36.872339+00:00
-- url     : https://prove2.me/submissions/efb9c15f-8f49-42e2-b86f-9a877eb0a812

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (s : ℝ≥0) (ω : Ω) :
    let z (t : ℝ≥0) := X.X (s+t) ω-X.X s ω
    z 0 = 0 ∧ (∀ t, ContinuousWithinAt z (Ici t) t) ∧
      (∀ t > 0, ∃ l, Tendsto z (𝓝[<] t) (𝓝 l)) ∧
      ∀ t l, 0 < t → Tendsto z (𝓝[<] t) (𝓝 l) → z t ≤ l := by
  dsimp only
  refine ⟨by simp,?_,?_,?_⟩
  · intro t
    have H := (X.rightCont ω (s+t)).comp (f := fun v : ℝ≥0 => s+v)
      (continuous_const.add continuous_id).continuousAt.continuousWithinAt
      (fun _ h => add_le_add_right h s)
    exact H.sub continuousWithinAt_const
  · intro t ht
    obtain ⟨l,hl⟩ := X.leftLim ω (s+t) (lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) (lt_add_of_pos_right s ht))
    have H : Tendsto (fun v : ℝ≥0 => s+v) (𝓝[<] t) (𝓝[<] (s+t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.add continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with v hv
      exact add_lt_add_right hv s
    exact ⟨l-X.X s ω,(hl.comp H).sub_const _⟩
  · intro t l ht hl
    have hst : 0 < s+t := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) (lt_add_of_pos_right s ht)
    obtain ⟨v,hv⟩ := X.leftLim ω (s+t) hst
    have H : Tendsto (fun u : ℝ≥0 => s+u) (𝓝[<] t) (𝓝[<] (s+t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.add continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with u hu
      exact add_lt_add_right hu s
    haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    have he := tendsto_nhds_unique hl ((hv.comp H).sub_const (X.X s ω))
    rw [he]
    exact sub_le_sub_right (X.noPosJumps ω (s+t) v hst hv) _
