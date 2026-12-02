-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftMapMeasurableV2
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:59:54.998209+00:00
-- url     : https://prove2.me/submissions/d0d09345-7456-4bae-a9b0-0700530bfb59

import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Order.WithBot
import Mathlib.Tactic.NormNum
set_option autoImplicit false
open MeasureTheory

theorem solution : ¬ (∀ (s : NNReal) [MeasurableSpace (NNReal × WithTop NNReal)],
    Measurable (fun a : NNReal × WithTop NNReal => (a.1 - s, a.2))) := by
  classical
  intro h
  let b : NNReal × WithTop NNReal → Prop := fun a => a.1 = 0
  let m : MeasurableSpace (NNReal × WithTop NNReal) := MeasurableSpace.comap b ⊤
  letI : MeasurableSpace (NNReal × WithTop NNReal) := m
  have hs : MeasurableSet {a : NNReal × WithTop NNReal | a.1 = 0} := by
    change ∃ t : Set Prop, MeasurableSet[(⊤ : MeasurableSpace Prop)] t ∧
      b ⁻¹' t = {a : NNReal × WithTop NNReal | a.1 = 0}
    refine ⟨{p | p}, trivial, ?_⟩
    rfl
  have ht := (h 1) hs
  rcases (MeasurableSpace.measurableSet_comap.mp ht) with ⟨t, _, heq⟩
  have h1 : ((1, 0) : NNReal × WithTop NNReal) ∈ b ⁻¹' t := by
    rw [heq]
    change (1 : NNReal) - 1 = 0
    exact tsub_self 1
  have h2 : ((2, 0) : NNReal × WithTop NNReal) ∈ b ⁻¹' t := by
    have hb : b ((2, 0) : NNReal × WithTop NNReal) = b ((1, 0) : NNReal × WithTop NNReal) := by
      norm_num [b]
    change b ((2, 0) : NNReal × WithTop NNReal) ∈ t
    rw [hb]
    exact h1
  rw [heq] at h2
  change (2 : NNReal) - 1 = 0 at h2
  have hle : (2 : NNReal) ≤ 1 := tsub_eq_zero_iff_le.mp h2
  norm_num at hle
