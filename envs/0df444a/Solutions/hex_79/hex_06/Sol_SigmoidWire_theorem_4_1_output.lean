-- Prove2me | solution 1 for SigmoidWire.theorem_4_1_output
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:51:08.565256+00:00
-- url     : https://prove2.me/submissions/e2629b27-721c-4aff-b579-4fef1fa934d2

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace SigmoidWire

/-- **Proof of Theorem 4.1, the output gate.**

J. Li, D. Reichman, R. Williams, T. Wu, *New Gate, Weight and Wire Complexity Bounds for Sigmoid
Neural Networks*, STOC 2027 submission (manuscript sha256 2d6ef7af…), proof of Theorem 4.1,
pp.18–19 (PDF pp.20–21): "F(m) = F(0) + Σ_{k=1}^n c_k I[m ≥ k] with c_k := F(k) − F(k − 1) ∈ {−1, 0, 1}";
with `L(x) := F(0) + Σ_k c_k V_k(x)` and `Σ_k |c_k| ≤ n`, `|L(x) − F(|x|)| ≤ n · 1/(10n) = 1/10`; and
the output `C(x) := Sigmoid(4(L(x) − 1/2))` satisfies: if `f(x) = 1` then `L(x) ≥ 9/10` and
`C(x) ≥ Sigmoid(8/5) > 3/4`; if `f(x) = 0` then `L(x) ≤ 1/10` and `C(x) ≤ Sigmoid(−8/5) < 1/2`.

**Formalization Note.** The statement is the real-number core of the output-gate step: `F` is any
map `ℕ → {0,1}` (only its values on `{0, …, n}` matter), `m = |x| ≤ n`, and `V_1, …, V_n` are any
reals with `|V_k − I[m ≥ k]| ≤ 1/(10n)` (the conclusion of the middle-layer step). `F(m) = 1` is
`F m = true`; `I[m ≥ k]` is `if k ≤ m then 1 else 0`. -/
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) (F : ℕ → Bool) (m : ℕ) (hmn : m ≤ n)
    (V : ℕ → ℝ)
    (hV : ∀ k ∈ Finset.Icc 1 n, |V k - (if k ≤ m then 1 else 0)| ≤ 1 / (10 * (n : ℝ))) :
    let b : ℕ → ℝ := fun j => if F j then 1 else 0
    let c : ℕ → ℝ := fun k => b k - b (k - 1)
    let L : ℝ := b 0 + ∑ k ∈ Finset.Icc 1 n, c k * V k
    b m = b 0 + ∑ k ∈ Finset.Icc 1 n, c k * (if k ≤ m then 1 else 0) ∧
    (∀ k ∈ Finset.Icc 1 n, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧
    ∑ k ∈ Finset.Icc 1 n, |c k| ≤ n ∧
    |L - b m| ≤ 1 / 10 ∧
    (F m = true → 9 / 10 ≤ L ∧ Real.sigmoid (8 / 5) ≤ Real.sigmoid (4 * (L - 1 / 2)) ∧
      3 / 4 < Real.sigmoid (8 / 5)) ∧
    (F m = false → L ≤ 1 / 10 ∧ Real.sigmoid (4 * (L - 1 / 2)) ≤ Real.sigmoid (-(8 / 5)) ∧
      Real.sigmoid (-(8 / 5)) < 1 / 2)  := by
  intro b c L
  have hb01 : ∀ j, b j = 0 ∨ b j = 1 := by
    intro j; simp only [b]; split_ifs <;> simp
  have hc : ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1 := by
    intro k
    have h1 := hb01 k
    have h2 := hb01 (k - 1)
    simp only [c]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hcabs : ∀ k, |c k| ≤ 1 := by
    intro k; rcases hc k with h | h | h <;> rw [h] <;> norm_num
  have htel : ∀ m, ∑ k ∈ Finset.Icc 1 m, c k = b m - b 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp only [c, Nat.add_sub_cancel]
      ring
  have hsum1 : ∀ m, m ≤ n → ∑ k ∈ Finset.Icc 1 n, c k * (if k ≤ m then (1 : ℝ) else 0) = b m - b 0 := by
    intro m hm
    rw [← htel m]
    have : ∑ k ∈ Finset.Icc 1 n, c k * (if k ≤ m then (1 : ℝ) else 0) = ∑ k ∈ (Finset.Icc 1 n).filter (· ≤ m), c k := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun k _ => by split_ifs <;> simp)
    rw [this]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hcard : ∑ k ∈ Finset.Icc 1 n, |c k| ≤ n := by
    calc ∑ k ∈ Finset.Icc 1 n, |c k| ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum (fun k _ => hcabs k)
      _ = n := by simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hLb : |L - b m| ≤ 1 / 10 := by
    have e : L - b m = ∑ k ∈ Finset.Icc 1 n, c k * (V k - (if k ≤ m then (1 : ℝ) else 0)) := by
      have h := hsum1 m hmn
      simp only [L, mul_sub, Finset.sum_sub_distrib]
      rw [h]; ring
    rw [e]
    calc |∑ k ∈ Finset.Icc 1 n, c k * (V k - (if k ≤ m then (1 : ℝ) else 0))|
        ≤ ∑ k ∈ Finset.Icc 1 n, |c k * (V k - (if k ≤ m then (1 : ℝ) else 0))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, |c k| * (1 / (10 * (n : ℝ))) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hV k hk) (abs_nonneg _)
      _ = (∑ k ∈ Finset.Icc 1 n, |c k|) * (1 / (10 * (n : ℝ))) := by rw [Finset.sum_mul]
      _ ≤ n * (1 / (10 * (n : ℝ))) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / 10 := by field_simp
  have hexp : (3 : ℝ) < Real.exp (8 / 5) := by
    have h1 : (1.8 : ℝ) ≤ Real.exp (4 / 5) := by
      have := Real.add_one_le_exp (4 / 5 : ℝ)
      nlinarith [Real.add_one_le_exp (4 / 5 : ℝ), Real.exp_pos (4 / 5 : ℝ), sq_nonneg (4 / 5 : ℝ)]
    have h2 : Real.exp (8 / 5) = Real.exp (4 / 5) * Real.exp (4 / 5) := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith
  refine ⟨?_, fun k _ => hc k, hcard, hLb, ?_, ?_⟩
  · have := hsum1 m hmn
    linarith
  · intro hF
    have hbm : b m = 1 := by simp [b, hF]
    have := (abs_le.1 hLb).1
    refine ⟨by linarith, Real.sigmoid_le (by linarith), ?_⟩
    have h3 : Real.exp (-(8 / 5)) < 1 / 3 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hexp
    rw [Real.sigmoid_def, ← one_div, lt_div_iff₀ (by positivity)]
    linarith
  · intro hF
    have hbm : b m = 0 := by simp [b, hF]
    have := (abs_le.1 hLb).2
    refine ⟨by linarith, Real.sigmoid_le (by linarith), ?_⟩
    rw [Real.sigmoid_def, ← one_div, div_lt_iff₀ (by positivity), neg_neg]
    linarith


end SigmoidWire

