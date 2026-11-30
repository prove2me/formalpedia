-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45RightDenseGridsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:36:41.473116+00:00
-- url     : https://prove2.me/submissions/bbc97853-a4cb-403b-9081-ab8232ac9624

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
import Theorems.hex_52.hex_06.Thm_Kyprianou_Ch04_exercise45CutoffRightDenseV1
import Theorems.hex_59.hex_10.Thm_Kyprianou_Ch04_exercise45TimeRightDenseV1
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Enumerate rational values, clip to the cutoff interval and compact physical time horizon, and use rational density from the right. -/
theorem solution
    (b : ℝ) (hb : 0 < b) (T : NNReal) :
    ∃ (r : ℕ → ℝ) (s : ℕ → NNReal),
      (∀ i, 0 < r i ∧ r i < b) ∧ (∀ j, s j ≤ T) ∧
      (∀ a : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε →
        ∃ i, a ≤ r i ∧ dist (r i) a < ε) ∧
      (∀ t ≤ T, ∀ ε : ℝ, 0 < ε →
        ∃ j, t ≤ s j ∧ dist (s j) t < ε) := by
  obtain ⟨r,hr,hd⟩ := Kyprianou.Ch04.exercise45CutoffRightDenseV1 b hb
  obtain ⟨s,hs,ht⟩ := Kyprianou.Ch04.exercise45TimeRightDenseV1 T
  exact ⟨r,s,hr,hs,hd,ht⟩
