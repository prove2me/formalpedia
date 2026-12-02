-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T16:30:39.60262+00:00
-- url     : https://prove2.me/submissions/08312a2c-98b4-4ddb-934c-d981992f9386

import Mathlib
set_option autoImplicit false
open Set MeasureTheory

theorem solution (E : Type) [MeasurableSpace E] (s : NNReal) :
    Measurable (fun a : NNReal × E => (a.1 - s, a.2)) ∧
    (∀ a : NNReal × E, s ≤ a.1 → (a.1 - s) + s = a.1) ∧
    (∀ a : NNReal × E, s < a.1 → 0 < a.1 - s) ∧
    (∀ a : NNReal × E, s ≤ a.1 → 0 ≤ a.1 - s ∧ a.1 - s ≤ a.1) := by
  have hsub : Measurable (fun r : NNReal => r - s) := by
    exact measurable_sub_const s
  have hcomp_fst : Measurable (fun a : NNReal × E => a.1) := by
    exact measurable_fst
  have hfst_sub : Measurable (fun a : NNReal × E => a.1 - s) := by
    exact hsub.comp hcomp_fst
  have hsnd : Measurable (fun a : NNReal × E => a.2) := by
    exact measurable_snd
  have hmeas : Measurable (fun a : NNReal × E => (a.1 - s, a.2)) := by
    exact hfst_sub.prodMk hsnd
  have hrestore : ∀ a : NNReal × E, s ≤ a.1 → (a.1 - s) + s = a.1 := by
    intro a ha
    have hle : s ≤ a.1 := ha
    have hcan : (a.1 - s) + s = a.1 := tsub_add_cancel_of_le hle
    calc (a.1 - s) + s = (a.1 - s) + s := rfl
      _ = a.1 := hcan
  have hpos : ∀ a : NNReal × E, s < a.1 → 0 < a.1 - s := by
    intro a ha
    have hlt : s < a.1 := ha
    have hle : s ≤ a.1 := le_of_lt hlt
    have hgt : 0 < a.1 - s := tsub_pos_of_lt hlt
    have hnn : 0 ≤ a.1 - s := bot_le
    exact lt_of_le_of_ne hnn (Ne.symm (ne_of_gt hgt))
  have hbnd : ∀ a : NNReal × E, s ≤ a.1 → 0 ≤ a.1 - s ∧ a.1 - s ≤ a.1 := by
    intro a ha
    have hle : s ≤ a.1 := ha
    have hnn : 0 ≤ a.1 - s := bot_le
    have hup : a.1 - s ≤ a.1 := tsub_le_self
    have hle2 : s ≤ a.1 := hle
    exact ⟨hnn, hup⟩
  exact ⟨hmeas, hrestore, hpos, hbnd⟩
