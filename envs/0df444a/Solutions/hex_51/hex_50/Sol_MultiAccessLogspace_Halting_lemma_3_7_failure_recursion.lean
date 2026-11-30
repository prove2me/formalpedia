-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_3_7_failure_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:56:28.408799+00:00
-- url     : https://prove2.me/submissions/39ca56e9-b4d7-4c52-8f52-4ea359fd57ab

import Mathlib

theorem solution (δ : ℝ) (hδ : 0 ≤ δ) (b d : ℕ) (hb : 2 ≤ b) (hd : 1 ≤ d) :
    δ * (b - 1) + b * (δ * ∑ i ∈ Finset.Icc 1 (d - 1), (b : ℝ) ^ i) ≤
        δ * ∑ i ∈ Finset.Icc 1 d, (b : ℝ) ^ i ∧
      δ * ∑ i ∈ Finset.Icc 1 d, (b : ℝ) ^ i ≤ 2 * δ * (b : ℝ) ^ d := by
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hgeom : ∀ e : ℕ, ∑ i ∈ Finset.Icc 1 e, (b : ℝ) ^ i ≤ 2 * (b : ℝ) ^ e - 1 := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
      have : (1 : ℝ) ≤ (b : ℝ) ^ e := one_le_pow₀ (by linarith)
      nlinarith
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · -- b * Σ_{1..e} b^i = Σ_{2..e+1} b^i, so LHS = δ(b - 1) + δ Σ_{2..e+1} ≤ δ Σ_{1..e+1}
    have hshift : (b : ℝ) * ∑ i ∈ Finset.Icc 1 e, (b : ℝ) ^ i + b = ∑ i ∈ Finset.Icc 1 (e + 1), (b : ℝ) ^ i := by
      induction e with
      | zero => simp
      | succ e ih =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, add_right_comm, ih (by omega),
          Finset.sum_Icc_succ_top (show 1 ≤ e + 1 + 1 by omega), pow_succ (b : ℝ) (e + 1)]
        ring
    rw [← hshift]
    nlinarith
  · have := hgeom (e + 1)
    nlinarith [pow_pos (show (0:ℝ) < b by linarith) (e + 1)]
