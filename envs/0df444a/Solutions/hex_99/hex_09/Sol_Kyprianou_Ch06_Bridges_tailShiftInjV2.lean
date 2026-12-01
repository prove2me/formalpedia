-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftInjV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:13:46.064915+00:00
-- url     : https://prove2.me/submissions/9e43a808-11e5-49f8-a892-bf1d76148eef

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_3e.hex_fe.Thm_Kyprianou_Ch06_Bridges_shiftSubAddV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s : NNReal) (a b : NNReal × Kyprianou.Ch06.ExcursionMarkV2)
    (ha : s < a.1) (hb : s < b.1)
    (h : (a.1 - s, a.2) = (b.1 - s, b.2)) : a = b := by
  have hle1 : s ≤ a.1 := le_of_lt ha
  have hle2 : s ≤ b.1 := le_of_lt hb
  have h12 : a.1 - s = b.1 - s ∧ a.2 = b.2 := (Prod.mk.injEq _ _ _ _).mp h
  have h1 : a.1 - s = b.1 - s := h12.1
  have h2 : a.2 = b.2 := h12.2
  have ha1 : (a.1 - s) + s = a.1 :=
    Kyprianou.Ch06.Bridges.shiftSubAddV2 s a.1 hle1
  have hb1 : (b.1 - s) + s = b.1 :=
    Kyprianou.Ch06.Bridges.shiftSubAddV2 s b.1 hle2
  have hab : a.1 = b.1 := by
    calc a.1 = (a.1 - s) + s := ha1.symm
      _ = (b.1 - s) + s := by rw [h1]
      _ = b.1 := hb1
  calc a = (a.1, a.2) := by simp
    _ = (b.1, b.2) := by rw [hab, h2]
    _ = b := by simp
