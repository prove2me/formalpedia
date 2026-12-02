-- Prove2me | solution 1 for RobustQueueRatio.SPStability.chenS_column_segment
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:56:52.683032+00:00
-- url     : https://prove2.me/submissions/4a5e9c56-1f95-4700-8834-88d80f0efd8d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_fe.hex_67.Thm_RobustQueueRatio_SPStability_chenS_lift
import Theorems.hex_81.hex_70.Thm_RobustQueueRatio_SPStability_chenS_iff_workload
import Theorems.hex_21.hex_bb.Thm_RobustQueueRatio_SPStability_chenS_common_cert

open Matrix RobustQueueRatio.SPStability

theorem solution {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (p : Fin J → ℝ)
    (hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit (t • B₁ + (1 - t) • B₂).det ∧ IsCompletelyS (t • B₁ + (1 - t) • B₂)⁻¹)
    (hc₁ : IsChenS B₁⁻¹ (B₁⁻¹ *ᵥ p)) (hc₂ : IsChenS B₂⁻¹ (B₂⁻¹ *ᵥ p))
    (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    IsChenS (lam • B₁ + (1 - lam) • B₂)⁻¹ ((lam • B₁ + (1 - lam) • B₂)⁻¹ *ᵥ p) := by
  obtain ⟨h, hpos, κ₁, κ₂, hκ₁, hκ₂, hw₁, hw₂⟩ :=
    chenS_common_cert B₁ B₂ k hcol p hB hc₁ hc₂
  obtain ⟨hunit, hcs⟩ := hB lam hlam₀ hlam₁
  have hlift := chenS_lift B₁ B₂ k hcol p hB h κ₁ κ₂ hw₁ hw₂ lam hlam₀ hlam₁
  refine (chenS_iff_workload _ p hunit).mpr ⟨hcs, _, ?_, hlift⟩
  intro j
  by_cases hj : j = k
  · subst hj
    rw [Function.update_self]
    rcases eq_or_lt_of_le hlam₀ with h0 | h0
    · rw [← h0]; linarith
    · nlinarith
  · rw [Function.update_of_ne hj]; exact hpos j
