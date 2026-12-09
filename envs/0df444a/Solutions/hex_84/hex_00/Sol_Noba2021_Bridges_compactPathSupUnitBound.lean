-- Prove2me | solution 1 for Noba2021.Bridges.compactPathSupUnitBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:30:32.529899+00:00
-- url     : https://prove2.me/submissions/f5be4da6-03c3-4b24-abd7-c6902ff37e0a

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory Set
open scoped NNReal BigOperators
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (A : ℕ → ℝ) (h0 : Y 0 = 0)
    (hA : ∀ n : ℕ, ∀ t : ℝ≥0, (n : ℝ≥0) ≤ t → t ≤ (n+1 : ℝ≥0) →
      |Y t - Y n| ≤ A n) (n : ℕ) (T : ℝ≥0) (hT : T ≤ (n+1 : ℝ≥0)) :
    BddAbove ((fun t => |Y t|) '' Icc 0 T) ∧
    0 ≤ LevyExtrema.SBA.runSup (fun t => |Y t|) T ∧
      LevyExtrema.SBA.runSup (fun t => |Y t|) T ≤ ∑ j ∈ Finset.range (n+1), A j := by
  have hn : ∀ j, 0 ≤ A j := by
    intro j
    have hh := hA j (j : ℝ≥0) le_rfl (by exact le_add_of_nonneg_right (by positivity))
    simpa using hh
  have hb (m : ℕ) : ∀ t : ℝ≥0, t ≤ (m+1 : ℝ≥0) →
      |Y t| ≤ ∑ j ∈ Finset.range (m+1), A j := by
    induction m with
    | zero =>
      intro t ht
      simpa [h0] using hA 0 t (by simp) (by simpa using ht)
    | succ k ih =>
      intro t ht
      rw [Finset.sum_range_succ]
      by_cases hc : t ≤ (k+1 : ℝ≥0)
      · exact (ih t hc).trans (le_add_of_nonneg_right (hn (k+1)))
      · have hk : (k.succ : ℝ≥0) ≤ t := by simpa [Nat.cast_succ] using (le_of_not_ge hc)
        have hkt : |Y t - Y k.succ| ≤ A k.succ := hA k.succ t hk ht
        have hYk := ih (k.succ : ℝ≥0) (by simp [Nat.cast_succ])
        calc
          |Y t| = |(Y t - Y k.succ) + Y k.succ| := by rw [sub_add_cancel]
          _ ≤ |Y t - Y k.succ| + |Y k.succ| := abs_add_le _ _
          _ ≤ _ := by linarith
  let S := (fun t : ℝ≥0 => |Y t|) '' Icc 0 T
  have hS : ∀ z ∈ S, z ≤ ∑ j ∈ Finset.range (n+1), A j := by
    rintro z ⟨t,ht,rfl⟩
    exact hb n t (ht.2.trans hT)
  have hmem : (0 : ℝ) ∈ S := ⟨0,⟨le_rfl,bot_le⟩,by simp [h0]⟩
  have hd : BddAbove S := ⟨_,hS⟩
  change BddAbove S ∧ 0 ≤ sSup S ∧ sSup S ≤ _
  exact ⟨hd, le_csSup hd hmem, csSup_le ⟨0,hmem⟩ hS⟩
