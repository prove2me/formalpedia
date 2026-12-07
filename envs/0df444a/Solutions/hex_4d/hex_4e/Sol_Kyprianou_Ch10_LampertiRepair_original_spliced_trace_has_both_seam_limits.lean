-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_spliced_trace_has_both_seam_limits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:23:05.939342+00:00
-- url     : https://prove2.me/submissions/ab698758-9fd0-4db0-a551-8e6cd18bea69

import Theorems.hex_76.hex_7d.Thm_Kyprianou_Ch10_LampertiRepair_whole_stopped_law_transfers_left_seam
import Theorems.hex_a5.hex_81.Thm_Kyprianou_Ch10_LampertiRepair_spliced_live_cadlag_and_restoration
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (R : Measure D)
    (F : Ω → ℝ≥0 → ℝ × ℝ) (G : D → ℝ≥0 → ℝ × ℝ)
    (hF : AEMeasurable F P) (hG : AEMeasurable G R) (hLaw : P.map F = R.map G)
    (bad cem : (ℝ≥0 → ℝ × ℝ) → ℝ≥0∞) (hb : Measurable bad) (hc : Measurable cem)
    (seam : (ℝ≥0 → ℝ × ℝ) → ℝ) (hm : Measurable seam)
    (u : Ω → ℝ≥0∞) (Z : Ω → Bool) (f g : Ω → ℝ≥0 → ℝ)
    (hGeom : ∀ᵐ w ∂P,
      bad (F w) = u w ∧
      (Z w = false → cem (F w) = u w) ∧ u w ≤ cem (F w) ∧
      (Z w = true → u w ≠ ⊤ → 0 < u w ∧ u w < cem (F w)) ∧
      0 < cem (F w) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < cem (F w) →
        (F w t).1 = if Z w = true ∧ u w ≤ (t : ℝ≥0∞) then g w (t-(u w).toNNReal) else f w t)
    (hLocal : ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < u w → ContinuousWithinAt (f w) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (g w) (Ici t) t) ∧ (g w 0 = 0) ∧
      ∃ (lf lg : ℝ≥0 → ℝ),
        (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < u w →
          Tendsto (f w) (𝓝[<] t) (𝓝 (lf t)) ∧ lf t ≤ f w t) ∧
        ∀ t : ℝ≥0, 0 < t → Tendsto (g w) (𝓝[<] t) (𝓝 (lg t)) ∧ lg t ≤ g w t)
    (hRefOrder : ∀ w : D, bad (G w) ≤ cem (G w))
    (hReferenceRight : ∀ᵐ w ∂R, ∀ t : ℝ≥0, (t : ℝ≥0∞) < cem (G w) →
      ContinuousWithinAt (fun s => (G w s).1) (Ici t) t)
    (hReferenceZero : ∀ᵐ w ∂R, 0 < bad (G w) → bad (G w) < cem (G w) →
      Tendsto (fun s => (G w s).1) (𝓝[<] (bad (G w)).toNNReal) (𝓝 0))
    (hReferenceCem : ∀ᵐ w ∂R, 0 < cem (G w) → cem (G w) ≠ ⊤ →
      Tendsto (fun s => (G w s).1) (𝓝[<] (cem (G w)).toNNReal) (𝓝 (seam (G w)))) :
    ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < cem (F w) → ContinuousWithinAt (fun s => (F w s).1) (Ici t) t) ∧
      (∃ ℓ : ℝ≥0 → ℝ, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < cem (F w) →
        Tendsto (fun s => (F w s).1) (𝓝[<] t) (𝓝 (ℓ t)) ∧ ℓ t ≤ (F w t).1) ∧
      (cem (F w) ≠ ⊤ →
        Tendsto (fun s => (F w s).1) (𝓝[<] (cem (F w)).toNNReal) (𝓝 (seam (F w)))) := by
  let E := ℝ≥0 → ℝ × ℝ
  let B₀ : Set E := {p | 0 < bad p ∧ bad p < cem p}
  have hB₀ : MeasurableSet B₀ := (measurableSet_lt measurable_const hb).inter (measurableSet_lt hb hc)
  let Bc : Set E := {p | 0 < cem p ∧ cem p ≠ ⊤}
  have hBc : MeasurableSet Bc := (measurableSet_lt measurable_const hc).inter (hc (measurableSet_singleton ⊤)).compl
  have posBelow (l : ℝ≥0∞) (t : ℝ≥0) (ht : t < l.toNNReal) : (t : ℝ≥0∞) < l := by
    by_cases h : l = ⊤
    · simp [h]
    · exact (ENNReal.coe_lt_coe.mpr ht).trans_eq (ENNReal.coe_toNNReal h)
  have hR₀ : ∀ᵐ w ∂R, ∀ t < (bad (G w)).toNNReal, ContinuousWithinAt (fun r => (G w r).1) (Ici t) t := by
    filter_upwards [hReferenceRight] with w hw t ht
    -- Only the live, uncensored strict-zero cut needs this right-continuity.
    -- The comparison model also supplies its full path's right continuity away from the cemetery.
    exact hw t ((posBelow _ _ ht).trans_le (by exact hRefOrder w))
  have hF₀ : ∀ᵐ w ∂P, ∀ t < (bad (F w)).toNNReal, ContinuousWithinAt (fun r => (F w r).1) (Ici t) t := by
    filter_upwards [hGeom,hLocal] with w hw hl t ht
    have hu : (t : ℝ≥0∞) < u w := by rw [← hw.1]; exact posBelow _ _ ht
    have he (r : ℝ≥0) (hr : (r : ℝ≥0∞) < u w) : (F w r).1 = f w r := by
      exact (hw.2.2.2.2.2 r (hr.trans_le hw.2.2.1)).trans
        (if_neg (fun H => hr.not_ge H.2))
    have hN : ∀ᶠ r : ℝ≥0 in 𝓝[≥] t, (r : ℝ≥0∞) < u w :=
      nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hu))
    change Tendsto (fun r => (F w r).1) (𝓝[≥] t) (𝓝 ((F w t).1))
    rw [he t hu]
    exact (hl.1 t hu).tendsto.congr' (hN.mono fun r hr => (he r hr).symm)
  have hZero := Kyprianou.Ch10.LampertiRepair.whole_stopped_law_transfers_left_seam P R F G hF hG hLaw
    (fun p => (bad p).toNNReal) (fun _ => 0) hb.ennreal_toNNReal measurable_const B₀ hB₀
    (hReferenceZero.mono fun _ hw h => hw h.1 h.2) hR₀ hF₀
  have hLive : ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < cem (F w) → ContinuousWithinAt (fun r => (F w r).1) (Ici t) t) ∧
      ∃ ℓ : ℝ≥0 → ℝ, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < cem (F w) →
        Tendsto (fun r => (F w r).1) (𝓝[<] t) (𝓝 (ℓ t)) ∧ ℓ t ≤ (F w t).1 := by
    filter_upwards [hGeom,hLocal,hZero] with w hw hl hz
    obtain ⟨hlv,hcg,_,hu,hp,hww⟩ := hw
    obtain ⟨hfr,hgr,hg0,lf,lg,hfl,hgl⟩ := hl
    have hFall (hzt : Z w = true) (hfin : u w ≠ ⊤) :
        Tendsto (f w) (𝓝[<] (u w).toNNReal) (𝓝 0) := by
      have hh := hu hzt hfin
      have H := hz (show F w ∈ B₀ from ⟨hlv.symm ▸ hh.1,hlv.symm ▸ hh.2⟩)
      rw [hlv] at H
      have hn : ∀ᶠ t : ℝ≥0 in 𝓝[<] (u w).toNNReal, t ∈ Iio (u w).toNNReal := self_mem_nhdsWithin
      apply H.congr'
      filter_upwards [hn] with t ht
      have htu := posBelow (u w) t ht
      exact (hww t (htu.trans hh.2)).trans (if_neg fun h => htu.not_ge h.2)
    exact Kyprianou.Ch10.LampertiRepair.spliced_live_cadlag_and_restoration (f w) (g w) lf lg (fun t => (F w t).1)
      (u w) (cem (F w)) (Z w) hcg hfr hfl hFall hgr hgl hg0 hww
  have hRightC (a : (ℝ≥0 → ℝ × ℝ) → ℝ≥0∞) (W : Ω → ℝ≥0 → ℝ × ℝ)
      (hw : ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a (W w) →
        ContinuousWithinAt (fun s => (W w s).1) (Ici t) t) :
      ∀ᵐ w ∂P, ∀ t < (a (W w)).toNNReal, ContinuousWithinAt (fun s => (W w s).1) (Ici t) t :=
    hw.mono fun _ h t ht => h t (posBelow _ _ ht)
  have hCG := hReferenceRight.mono (fun _ h t ht => h t (posBelow _ _ ht))
  have hCem := Kyprianou.Ch10.LampertiRepair.whole_stopped_law_transfers_left_seam P R F G hF hG hLaw
    (fun p => (cem p).toNNReal) seam hc.ennreal_toNNReal hm Bc hBc
    (hReferenceCem.mono fun _ hw h => hw h.1 h.2) hCG
    (hRightC cem F (hLive.mono fun _ h => h.1))
  filter_upwards [hLive,hCem,hGeom] with w hw he hgw
  exact ⟨hw.1,hw.2,fun hf => he ⟨hgw.2.2.2.2.1,hf⟩⟩
