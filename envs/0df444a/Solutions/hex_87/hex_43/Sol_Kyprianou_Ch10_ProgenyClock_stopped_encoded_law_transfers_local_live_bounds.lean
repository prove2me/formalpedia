-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.stopped_encoded_law_transfers_local_live_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:52:06.900524+00:00
-- url     : https://prove2.me/submissions/9fbb6a9a-1de3-42f6-bc00-287b1a17e7ae

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (R : Measure D)
    (F : Ω → ℝ≥0 → ℝ × ℝ) (G : D → ℝ≥0 → ℝ × ℝ)
    (hF : AEMeasurable F P) (hG : AEMeasurable G R)
    (hMap : P.map F = R.map G)
    (hBound : ∀ᵐ w ∂R, ∀ n : ℕ, ∃ M : ℕ, ∀ t : ℝ≥0,
      t ≤ (n : ℝ≥0) → (G w t).2 = 0 → (G w t).1 ≤ (M : ℝ))
    (hVisible : ∀ᵐ w ∂P, ∀ (m : ℕ) (t : ℝ≥0) (a : ℝ≥0∞),
      (F w t).2 = 0 → (m : ℝ) < (F w t).1 → (t : ℝ≥0∞) < a →
        ∃ q : ℚ, (Real.toNNReal (q : ℝ) : ℝ≥0∞) < a ∧
          (F w (Real.toNNReal (q : ℝ))).2 = 0 ∧
          (m : ℝ) < (F w (Real.toNNReal (q : ℝ))).1) :
    ∀ᵐ w ∂P, ∀ b : ℝ≥0, ∃ M : ℕ, ∀ t : ℝ≥0, t ≤ b →
      (F w t).1 ≤ (M : ℝ) ∨ (F w t).2 ≠ 0 := by
  let r (q : ℚ) : ℝ≥0 := Real.toNNReal (q : ℝ)
  let A (p : ℝ≥0 → ℝ × ℝ) := ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ,
    r q ≤ (n : ℝ≥0) → (p (r q)).2 = 0 → (p (r q)).1 ≤ (m : ℝ)
  have hA : MeasurableSet {p | A p} := by
    rw [show {p | A p} = (⋂ n : ℕ, ⋃ m : ℕ, ⋂ q : ℚ,
      {p : ℝ≥0 → ℝ × ℝ | r q ≤ (n : ℝ≥0) → (p (r q)).2 = 0 → (p (r q)).1 ≤ (m : ℝ)}) from by
      ext p; simp [A]]
    apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iUnion
    intro m
    apply MeasurableSet.iInter
    intro q
    by_cases h : r q ≤ (n : ℝ≥0)
    · rw [show {p : ℝ≥0 → ℝ × ℝ | r q ≤ (n : ℝ≥0) →
          (p (r q)).2 = 0 → (p (r q)).1 ≤ (m : ℝ)} =
          {p | (p (r q)).2 = 0}ᶜ ∪ {p | (p (r q)).1 ≤ (m : ℝ)} from by
          ext p; simp [h,imp_iff_not_or]]
      exact ((measurable_snd.comp (measurable_pi_apply (r q)))
        (measurableSet_singleton (0 : ℝ))).compl.union
        (measurableSet_le (measurable_fst.comp (measurable_pi_apply (r q))) measurable_const)
    · simp [h]
  have hGR : ∀ᵐ w ∂R, A (G w) := hBound.mono fun w h n => by
    obtain ⟨m,hm⟩ := h n
    exact ⟨m,fun q => hm (r q)⟩
  have hPF : ∀ᵐ w ∂P, A (F w) := by
    apply ae_of_ae_map hF
    rw [hMap]
    exact (ae_map_iff hG hA).mpr hGR
  filter_upwards [hPF,hVisible] with w hW hVis
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt b
  obtain ⟨m,hm⟩ := hW n
  refine ⟨m,fun t ht => ?_⟩
  by_contra! h
  have htn : (t : ℝ≥0∞) < ((n : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr (ht.trans_lt hn)
  obtain ⟨q,hq,hq₀,hq₁⟩ := hVis m t ((n : ℝ≥0) : ℝ≥0∞) h.2 h.1 htn
  exact hq₁.not_ge (hm q (ENNReal.coe_lt_coe.mp hq).le hq₀)

