-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftPairInjV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:48:10.781161+00:00
-- url     : https://prove2.me/submissions/cca67f87-758e-4022-a8a7-e83039a91dbb

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_cb.hex_52.Thm_Kyprianou_Ch06_Bridges_shiftInjOfSubEqV2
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
  have hab : a.1 = b.1 :=
    Kyprianou.Ch06.Bridges.shiftInjOfSubEqV2 s a.1 b.1 hle1 hle2 h12.1
  calc a = (a.1, a.2) := by simp
    _ = (b.1, b.2) := by rw [hab, h12.2]
    _ = b := by simp
