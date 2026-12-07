-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.minimum_of_bounded_extended_stops_is_finite_stopping_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:53:12.502398+00:00
-- url     : https://prove2.me/submissions/f5c28d30-ced0-4ce3-a446-168c0d6e8c0c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration Time m) (a b : Ω → Mass)
    (ha : IsStoppingTime F a) (hb : IsStoppingTime F b)
    (B : Time) (hB : ∀ w, b w ≤ (B : Mass)) :
    IsStoppingTime F (fun w => ((min (a w) (b w)).toNNReal : WithTop Time)) := by
  intro t
  have H (w : Ω) : min (a w) (b w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top ((min_le_right _ _).trans (hB w))
  have hs : {w | ((min (a w) (b w)).toNNReal : WithTop Time) ≤ t} =
      {w | a w ≤ (t : Mass)} ∪ {w | b w ≤ (t : Mass)} := by
    ext w
    have h := ENNReal.coe_toNNReal (H w)
    simp only [mem_setOf_eq, mem_union, WithTop.coe_le_coe]
    calc
      _ ↔ ((min (a w) (b w)).toNNReal : Mass) ≤ (t : Mass) := ENNReal.coe_le_coe.symm
      _ ↔ _ := by rw [h, min_le_iff]
  rw [hs]
  exact (ha t).union (hb t)
