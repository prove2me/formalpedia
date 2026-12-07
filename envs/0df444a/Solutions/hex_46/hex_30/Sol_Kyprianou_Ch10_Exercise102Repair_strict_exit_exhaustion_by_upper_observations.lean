-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.strict_exit_exhaustion_by_upper_observations
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:18:09.348482+00:00
-- url     : https://prove2.me/submissions/949c3c10-1779-4e19-8ad8-d89044e2aae8

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

theorem solution
    {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (z : ℝ) (L : Ω → ℝ≥0∞)
    (s : ℕ → Ω → ℝ≥0)
    (hanti : ∀ w, Antitone (fun n => s n w))
    (hGt : ∀ n w, L w ≠ ⊤ → L w < (s n w : ℝ≥0∞))
    (hLim : ∀ w, L w ≠ ⊤ → Tendsto (fun n => s n w) atTop (nhds (L w).toNNReal)) :
    let U : Ω → ℝ≥0∞ := fun w =>
      sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ z < Z t.toNNReal w}
    let A : ℕ → Set Ω := fun n =>
      {w | L w ≠ ⊤ ∧ (s n w : ℝ≥0∞) ≤ U w ∧ Z (s n w) w ≤ z}
    Monotone A ∧ ⋃ n, A n = {w | L w < U w} := by
  dsimp only
  constructor
  · intro j k hjk w hw
    obtain ⟨hl,hu,hz⟩ := hw
    have hsk : s k w ≤ s j w := hanti w hjk
    refine ⟨hl,(ENNReal.coe_le_coe.mpr hsk).trans hu,?_⟩
    rcases lt_or_eq_of_le hsk with hlt | he
    · by_contra! h
      have hpos : 0 < (s k w : ℝ≥0∞) := zero_le.trans_lt (hGt k w hl)
      have hmm : sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ z < Z t.toNNReal w} ≤ (s k w : ℝ≥0∞) :=
        sInf_le ⟨ENNReal.coe_ne_top,hpos,by simpa using h⟩
      exact (ENNReal.coe_lt_coe.mpr hlt).not_ge (hu.trans hmm)
    · simpa only [he] using hz
  · ext w
    constructor
    · intro hw
      obtain ⟨k,hl,hu,_⟩ := mem_iUnion.mp hw
      exact (hGt k w hl).trans_le hu
    · intro hw
      have hL : L w ≠ ⊤ := ne_top_of_lt hw
      have ht : Tendsto (fun n => (s n w : ℝ≥0∞)) atTop (nhds (L w)) := by
        have H := ENNReal.continuous_coe.continuousAt.tendsto.comp (hLim w hL)
        change Tendsto (fun n => (s n w : ℝ≥0∞)) atTop
          (nhds ((L w).toNNReal : ℝ≥0∞)) at H
        rwa [ENNReal.coe_toNNReal hL] at H
      obtain ⟨k,hk⟩ := (ht.eventually_lt_const hw).exists
      refine mem_iUnion.mpr ⟨k,hL,hk.le,?_⟩
      by_contra! h
      have hpos : 0 < (s k w : ℝ≥0∞) := zero_le.trans_lt (hGt k w hL)
      exact hk.not_ge (sInf_le ⟨ENNReal.coe_ne_top,hpos,by simpa using h⟩)
