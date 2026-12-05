-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strictUpperClockAfterRestartV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:48:04.635802+00:00
-- url     : https://prove2.me/submissions/4c6f0d75-a697-4b33-b50a-b403989754d2

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Data.ENNReal.Operations

open Set Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (f g : ℝ≥0 → ℝ) (a : ℝ) (r : ℝ≥0)
    (hMatch : ∀ t : ℝ≥0, f (r+t) = g t) :
    let u : ℝ≥0∞ := tauPlus (fun t (_ : Unit) => f t) a ()
    let v : ℝ≥0∞ := tauPlus (fun t (_ : Unit) => g t) a ()
    u ≤ (r : ℝ≥0∞) + v ∧
      ((∀ t : ℝ≥0, t ≤ r → f t ≤ a) → (r : ℝ≥0∞) + v ≤ u) := by
  let A : Set ℝ≥0∞ := {z | ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) = z ∧ a < f s}
  let B : Set ℝ≥0∞ := {z | ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) = z ∧ a < g s}
  change sInf A ≤ (r : ℝ≥0∞) + sInf B ∧
    ((∀ t : ℝ≥0, t ≤ r → f t ≤ a) → (r : ℝ≥0∞) + sInf B ≤ sInf A)
  constructor
  · rw [ENNReal.add_sInf]
    apply le_iInf₂
    rintro _ ⟨t, ht, rfl, hgt⟩
    rw [← ENNReal.coe_add]
    exact sInf_le ⟨r+t, add_pos_of_nonneg_of_pos (zero_le : 0 ≤ r) ht, rfl, hMatch t ▸ hgt⟩
  · intro hNo
    apply le_sInf
    rintro _ ⟨s, hs, rfl, hfs⟩
    have hrs : r < s := lt_of_not_ge (fun h => (not_lt_of_ge (hNo s h)) hfs)
    let t : ℝ≥0 := s-r
    have ht : 0 < t := tsub_pos_iff_lt.mpr hrs
    have hst : r+t = s := add_tsub_cancel_of_le hrs.le
    have hgt : a < g t := by rw [← hMatch t, hst]; exact hfs
    have htB : (t : ℝ≥0∞) ∈ B := ⟨t, ht, rfl, hgt⟩
    calc
      _ ≤ (r : ℝ≥0∞) + (t : ℝ≥0∞) :=
        add_le_add le_rfl (sInf_le htB)
      _ = (s : ℝ≥0∞) := by rw [← ENNReal.coe_add, hst]
