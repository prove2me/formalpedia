-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.read_clock_from_count_path
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:23:40.036848+00:00
-- url     : https://prove2.me/submissions/f055280f-f2a0-4927-addc-1a3cb1aa7f56

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution :
    ∃ D : (ℝ≥0 → ℕ) → ℕ → ℝ≥0, Measurable D ∧
      ∀ (c : ℝ≥0 → ℕ) (u : ℕ → ℝ≥0),
        (∀ n t, u n ≤ t ↔ n < c t) → D c = u := by
  let Q (n : ℕ) (q : ℚ) (c : ℝ≥0 → ℕ) : ℝ≥0∞ :=
    if n < c (Real.toNNReal q) then (Real.toNNReal q : ℝ≥0∞) else ⊤
  let D (c : ℝ≥0 → ℕ) (n : ℕ) := (⨅ q : ℚ, Q n q c).toNNReal
  have hm (n : ℕ) (q : ℚ) : Measurable (Q n q) :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply (Real.toNNReal q)))
      measurable_const measurable_const
  have hD : Measurable D := measurable_pi_lambda _ fun n =>
    (Measurable.iInf (hm n)).ennreal_toNNReal
  refine ⟨D,hD,?_⟩
  intro c u hu
  funext n
  suffices H : (⨅ q : ℚ, Q n q c) = (u n : ℝ≥0∞) by
    simp [D,H]
  apply le_antisymm
  · by_contra! h
    obtain ⟨q,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    have Hq : n < c (Real.toNNReal q) := (hu n _).1 (ENNReal.coe_lt_coe.mp h₁).le
    have hh := iInf_le (fun q : ℚ => Q n q c) q
    rw [show Q n q c = Real.toNNReal q from if_pos Hq] at hh
    exact (not_lt_of_ge hh) h₂
  · refine le_iInf fun q => ?_
    dsimp [Q]
    split
    · rename_i h
      exact ENNReal.coe_le_coe.mpr ((hu n _).2 h)
    · exact le_top
