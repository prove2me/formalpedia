-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strictUpperClockMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:57:20.854843+00:00
-- url     : https://prove2.me/submissions/bdf40e5b-ead5-4079-873c-85dc838113ff

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (hMeas : ∀ s, Measurable (X s))
    (hRC : ∀ ω s, ContinuousWithinAt (fun u => X u ω) (Ici s) s) (a : ℝ) :
    Measurable (tauPlus X a) := by
  classical
  let v : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hv : DenseRange v := TopologicalSpace.denseRange_denseSeq _
  let f (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    if 0 < v n ∧ a < X (v n) ω then (v n : ℝ≥0∞) else ⊤
  have hf (n : ℕ) : Measurable (f n) := by
    by_cases hp : 0 < v n
    · simpa only [f, hp, true_and] using Measurable.ite
        (measurableSet_lt measurable_const (hMeas (v n)))
        (measurable_const (a := (v n : ℝ≥0∞))) (measurable_const (a := (⊤ : ℝ≥0∞)))
    · simp [f, hp]
  have he : (tauPlus X a : Ω → ℝ≥0∞) = fun ω => ⨅ n, f n ω := by
    funext ω
    unfold tauPlus
    refine le_antisymm (le_iInf fun n => ?_) (le_sInf ?_)
    · by_cases hn : 0 < v n ∧ a < X (v n) ω
      · rw [show f n ω = (v n : ℝ≥0∞) by simp [f, hn]]
        exact sInf_le ⟨v n, hn.1, rfl, hn.2⟩
      · rw [show f n ω = (⊤ : ℝ≥0∞) by simp [f, hn]]
        exact le_top
    · rintro _ ⟨u, hu, rfl, hxa⟩
      by_contra! hn
      obtain ⟨z, huz, hz⟩ := exists_between (lt_of_not_ge hn)
      obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hz)
      have hus : u < s := WithTop.coe_lt_coe.mp huz
      have hRight : {r | a < X r ω} ∈ 𝓝[>] u :=
        ((hRC ω u).mono Ioi_subset_Ici_self).tendsto (Ioi_mem_nhds hxa)
      obtain ⟨b, ⟨hub, hbs⟩, hb⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hus).1 hRight
      obtain ⟨n, hw⟩ := hv.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hub)
      have hcross : 0 < v n ∧ a < X (v n) ω := ⟨hu.trans hw.1, hb hw⟩
      have hsmall : (v n : ℝ≥0∞) < (s : ℝ≥0∞) :=
        WithTop.coe_lt_coe.mpr (hw.2.trans_le hbs)
      have hlarge : (⨅ n, f n ω) ≤ (v n : ℝ≥0∞) := by
        have hh : f n ω = (v n : ℝ≥0∞) := if_pos hcross
        exact (iInf_le (fun k => f k ω) n).trans_eq hh
      exact (not_lt_of_ge hlarge) (hsmall.trans hz)
  rw [he]
  exact Measurable.iInf hf
