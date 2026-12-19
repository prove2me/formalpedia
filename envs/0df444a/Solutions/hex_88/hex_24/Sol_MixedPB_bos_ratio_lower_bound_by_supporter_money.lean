-- Prove2me | solution 1 for MixedPB.bos_ratio_lower_bound_by_supporter_money
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:06:46.95507+00:00
-- url     : https://prove2.me/submissions/cc08def7-8faf-43e9-b7d9-0b16db19a746

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB Finset

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (b : Fin n → ℝ) (p : P) (α ρ : ℝ) (h : BOSAffordable I b p α ρ) :
    0 < ∑ i ∈ supporters I p, b i ∧
    α ≤ min 1 ((∑ i ∈ supporters I p, b i) / I.cost p) ∧
    1 / ((supporters I p).card * min 1 ((∑ i ∈ supporters I p, b i) / I.cost p)) ≤ ρ / α := by
  obtain ⟨hα0, hα1, hρ, heq⟩ := h
  have hc := I.cost_pos p
  set M := ∑ i ∈ supporters I p, b i with hM
  set N : ℝ := ((supporters I p).card : ℝ) with hN
  -- α c ≤ M
  have h1 : α * I.cost p ≤ M := by
    rw [heq]; exact sum_le_sum fun i _ => min_le_left _ _
  -- α c ≤ N α ρ c
  have h2 : α * I.cost p ≤ N * (α * ρ * I.cost p) := by
    rw [heq, hN, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => min_le_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) h1
  have hαM : α ≤ M / I.cost p := by rw [le_div_iff₀ hc]; exact h1
  have hαmin : α ≤ min 1 (M / I.cost p) := le_min hα1 hαM
  refine ⟨hMpos, hαmin, ?_⟩
  -- from h2: 1 ≤ N ρ
  have hNρ : 1 ≤ N * ρ := by
    have : α * I.cost p * 1 ≤ α * I.cost p * (N * ρ) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hN0 : 0 < N := by
    by_contra hle; push Not at hle
    have : N * ρ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hρ
    linarith
  have hmpos : 0 < min 1 (M / I.cost p) := lt_min one_pos (div_pos hMpos hc)
  rw [div_le_div_iff₀ (mul_pos hN0 hmpos) hα0, one_mul]
  calc α ≤ α * (N * ρ) := by nlinarith
    _ = ρ * (N * α) := by ring
    _ ≤ ρ * (N * min 1 (M / I.cost p)) := by
        apply mul_le_mul_of_nonneg_left _ hρ
        exact mul_le_mul_of_nonneg_left hαmin hN0.le
