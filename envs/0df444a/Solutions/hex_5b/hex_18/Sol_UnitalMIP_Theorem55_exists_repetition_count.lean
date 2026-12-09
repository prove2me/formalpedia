-- Prove2me | solution 1 for UnitalMIP.Theorem55.exists_repetition_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-09T21:21:40.017231+00:00
-- url     : https://prove2.me/submissions/f2736984-2041-4d81-b2b2-dbe5a9cd0966

import Mathlib

open Filter
open scoped Topology


/-- The real-analysis parameter selection used in the proof of Dong--Jiang--Qin--Yao--Zhou,
Theorem 5.5: any positive power of `r` eventually dominates `Real.log r`. -/
theorem solution (C S γ δ : ℝ) (hC : 0 < C) (hS : 0 < S)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ r : ℕ, 2 ≤ r ∧
      C * S * Real.log r / (γ ^ 17 * (r : ℝ) ^ (1 / 4 : ℝ)) ≤ δ := by
  have hpow : (0 : ℝ) < 1 / 4 := by norm_num
  have hlim : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    exact (isLittleO_log_rpow_atTop hpow).tendsto_div_nhds_zero
  have hnat : Tendsto (fun r : ℕ => Real.log r / (r : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    hlim.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ r : ℕ in atTop, Real.log r / (r : ℝ) ^ (1 / 4 : ℝ) <
      δ * γ ^ 17 / (C * S) := by
    exact hnat.eventually (gt_mem_nhds (div_pos (mul_pos hδ (pow_pos hγ 17)) (mul_pos hC hS)))
  obtain ⟨r, hr2, hr⟩ : ∃ r : ℕ, 2 ≤ r ∧
      Real.log r / (r : ℝ) ^ (1 / 4 : ℝ) < δ * γ ^ 17 / (C * S) := by
    have hev2 : ∀ᶠ r : ℕ in atTop, 2 ≤ r := eventually_atTop.2 ⟨2, fun _ h => h⟩
    obtain ⟨r, hr, hr2⟩ := (hev.and hev2).exists
    exact ⟨r, hr2, hr⟩
  refine ⟨r, hr2, ?_⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hr2)
  have hp : 0 < (r : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hrpos _
  have hg : 0 < γ ^ 17 := pow_pos hγ 17
  have hCS : 0 < C * S := mul_pos hC hS
  rw [div_le_iff₀ (mul_pos hg hp)]
  rw [lt_div_iff₀ hCS] at hr
  have hr' := mul_lt_mul_of_pos_right hr hp
  have heq : (Real.log r / (r : ℝ) ^ (1 / 4 : ℝ) * (C * S)) *
      (r : ℝ) ^ (1 / 4 : ℝ) = C * S * Real.log r := by
    field_simp
  rw [heq] at hr'
  exact hr'.le.trans_eq (by ring)

#print axioms solution
