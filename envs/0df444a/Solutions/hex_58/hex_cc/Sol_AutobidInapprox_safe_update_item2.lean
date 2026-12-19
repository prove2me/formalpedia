-- Prove2me | solution 1 for AutobidInapprox.safe_update_item2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:41:21.176216+00:00
-- url     : https://prove2.me/submissions/633e2fc3-2f55-4fd9-bfd1-f59c0f5f4c5d

import Mathlib
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical ENNReal
open AutobidInapprox

theorem solution (M ms c : ℝ) (ψ : ℝ≥0∞ → ℝ) (hψ : IsSafeUpdate M ms c ψ)
    (T : ℕ) (r : ℕ → ℝ≥0∞) (m : ℕ → ℝ) (h1 : ms ≤ m 1)
    (hupd : ∀ t, 1 ≤ t → t < T → m (t + 1) = ψ (r t)) :
    (∀ q, ms ≤ ψ q ∧ ψ q ≤ M) ∧ ∀ t ∈ Finset.Icc 1 T, ms ≤ m t := by
  obtain ⟨hmono, hrange, hlow, -⟩ := hψ
  have hbound : ∀ q, ms ≤ ψ q ∧ ψ q ≤ M := by
    intro q
    refine ⟨?_, (hrange q).2⟩
    have h0 : ψ 0 = ms := hlow 0 (by norm_num)
    rw [← h0]; exact hmono (zero_le (a := q))
  refine ⟨hbound, fun t ht => ?_⟩
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.1 ht
  rcases Nat.lt_or_ge 1 t with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [hupd k (by omega) (by omega)]
    exact (hbound _).1
  · have : t = 1 := by omega
    rw [this]; exact h1
