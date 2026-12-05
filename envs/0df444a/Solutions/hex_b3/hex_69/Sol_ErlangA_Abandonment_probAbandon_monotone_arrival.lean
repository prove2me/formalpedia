-- Prove2me | solution 1 for ErlangA.Abandonment.probAbandon_monotone_arrival
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:46:51.122085+00:00
-- url     : https://prove2.me/submissions/6e05dd8c-62c1-48f4-9982-58f5d571b8d3

import Mathlib
import Definitions.hex_7c.hex_86.Def_ErlangA_Abandonment_Model
open Filter Topology

open Filter Topology ErlangA.Abandonment

private lemma dep_pos {N : ℕ} (hN : 1 ≤ N) {μ θ : ℝ} (hm : 0 < μ) (ht : 0 < θ) (k : ℕ) :
    0 < deathRate N μ θ (k+1) := by
  have h : 0 < min (k+1) N := lt_min (by omega) (by omega)
  unfold deathRate
  positivity

private lemma wt_tail {N k : ℕ} {l μ θ : ℝ} (hk : N ≤ k) :
    weight N l μ θ k = (∏ j ∈ Finset.Icc (N+1) k, l / ((N : ℝ)*μ + ((j-N : ℕ) : ℝ)*θ)) *
      ((l/μ)^N / (N.factorial : ℝ)) := by
  rcases hk.eq_or_lt with h | h
  · subst k
    simp [weight, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self N)]
  · simp [weight, not_le.mpr h]

private lemma wt_step {N : ℕ} {l μ θ : ℝ} (hm : 0 < μ) (k : ℕ) :
    weight N l μ θ (k+1) = (l / deathRate N μ θ (k+1)) * weight N l μ θ k := by
  by_cases hk : k+1 ≤ N
  · have hk' : k ≤ N := by omega
    simp only [weight, if_pos hk, if_pos hk', deathRate, min_eq_left hk,
      Nat.sub_eq_zero_of_le hk, Nat.cast_zero, zero_mul, add_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm.ne', hf, hkpos] <;> ring
  · have h : N ≤ k := by omega
    rw [wt_tail (by omega : N ≤ k+1), wt_tail h, Finset.prod_Icc_succ_top (by omega : N+1 ≤ k+1)]
    simp only [deathRate, min_eq_right (by omega : N ≤ k+1)]
    ring

private lemma wt_pos {N : ℕ} (hN : 1 ≤ N) {l μ θ : ℝ}
    (hl : 0 < l) (hm : 0 < μ) (ht : 0 < θ) (k : ℕ) : 0 < weight N l μ θ k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [wt_step hm k]
    exact mul_pos (div_pos hl (dep_pos hN hm ht k)) ih

private lemma wt_sum {N : ℕ} (hN : 1 ≤ N) {l μ θ : ℝ} (hl : 0 < l) (hm : 0 < μ) (ht : 0 < θ) :
    Summable (weight N l μ θ) := by
  obtain ⟨m, hm'⟩ := exists_nat_gt (2*l/θ)
  apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
  apply eventually_atTop.2
  refine ⟨N+m, ?_⟩
  intro k hk
  have hcast : (m : ℝ) ≤ ((k+1-N : ℕ) : ℝ) := by exact_mod_cast (show m ≤ k+1-N by omega)
  have hbound : 2*l ≤ deathRate N μ θ (k+1) := by
    have hmθ := (div_lt_iff₀ ht).mp hm'
    unfold deathRate
    nlinarith [mul_nonneg (Nat.cast_nonneg (min (k+1) N) : (0:ℝ) ≤ _) hm.le,
      mul_le_mul_of_nonneg_right hcast ht.le]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (wt_pos hN hl hm ht (k+1)),
    abs_of_pos (wt_pos hN hl hm ht k), wt_step hm k]
  apply mul_le_mul_of_nonneg_right _ (wt_pos hN hl hm ht k).le
  apply (div_le_iff₀ (dep_pos hN hm ht k)).2
  linarith

private lemma finite_comparison (a b g : ℕ → ℝ) (hg : Monotone g)
    (hab : ∀ i j, i ≤ j → a j * b i ≤ b j * a i) (n : ℕ) :
    (∑ i ∈ Finset.range n, a i * g i) * (∑ i ∈ Finset.range n, b i) ≤
      (∑ i ∈ Finset.range n, b i * g i) * (∑ i ∈ Finset.range n, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (∑ i ∈ Finset.range n, ((a i * g i) * b n + b i * (a n * g n))) ≤
        ∑ i ∈ Finset.range n, ((b i * g i) * a n + a i * (b n * g n)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin := (Finset.mem_range.mp hi).le
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hab i n hin)) (sub_nonneg.mpr (hg hin))]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hp
    simp only [Finset.sum_range_succ]
    linarith only [ih, hp]

theorem solution (N : ℕ) (hN : 1 ≤ N) (μ θ : ℝ)
    (hμ : 0 < μ) (hθ : 0 < θ) :
    MonotoneOn (fun lam : ℝ => probAbandon N lam μ θ) (Set.Ioi 0) := by
  let C := (N : ℝ) * μ
  have hC : 0 < C := mul_pos (by exact_mod_cast (show 0 < N by omega)) hμ
  let x (k : ℕ) := ((k+1-N : ℕ) : ℝ) * θ
  have hx (k : ℕ) : 0 ≤ x k := mul_nonneg (Nat.cast_nonneg _) hθ.le
  let g (k : ℕ) := x k / (C + x k)
  have hd (k : ℕ) : 0 < C + x k := add_pos_of_pos_of_nonneg hC (hx k)
  have hg : Monotone g := by
    intro i j hij
    have hcast : ((i+1-N : ℕ) : ℝ) ≤ ((j+1-N : ℕ) : ℝ) := by
      exact_mod_cast (show i+1-N ≤ j+1-N by omega)
    have hle : x i ≤ x j := mul_le_mul_of_nonneg_right hcast hθ.le
    apply (div_le_div_iff₀ (hd i) (hd j)).2
    nlinarith only [mul_le_mul_of_nonneg_left hle hC.le]
  let w (l : ℝ) := weight N l μ θ
  let Z (l : ℝ) := ∑' k, w l k
  let p (l : ℝ) := stationaryDist N l μ θ
  have hw {l : ℝ} (hl : 0 < l) (k : ℕ) : 0 < w l k := wt_pos hN hl hμ hθ k
  have hs {l : ℝ} (hl : 0 < l) : Summable (w l) := wt_sum hN hl hμ hθ
  have hZ {l : ℝ} (hl : 0 < l) : 0 < Z l :=
    (hs hl).tsum_pos (fun k => (hw hl k).le) 0 (hw hl 0)
  have mass {l : ℝ} (hl : 0 < l) : HasSum (p l) 1 := by
    simpa only [div_self (hZ hl).ne'] using
      (show HasSum (p l) (Z l / Z l) from (hs hl).hasSum.div_const (Z l))
  have avg {l : ℝ} (hl : 0 < l) : HasSum (fun k => p l k * g k) (probAbandon N l μ θ) := by
    have hp (k : ℕ) : 0 ≤ p l k := (div_pos (hw hl k) (hZ hl)).le
    have hsum : Summable (fun k => p l k * g k) := by
      apply Summable.of_nonneg_of_le _ _ (mass hl).summable
      · intro k
        exact mul_nonneg (hp k) (div_nonneg (hx k) (hd k).le)
      · intro k
        apply mul_le_of_le_one_right (hp k)
        apply (div_le_one (hd k)).2
        linarith only [hC]
    let f (k : ℕ) := p l k * g k
    have ht := (summable_nat_add_iff (f := f) N).2 hsum
    have e : (∑' n, f (n+N)) = probAbandon N l μ θ := by
      unfold probAbandon
      apply tsum_congr
      intro n
      have hn : n+N+1-N = n+1 := by omega
      simp only [f, p, g, x, C, hn, Nat.cast_succ]
      rw [Nat.add_comm n N]
    have hz : ∑ i ∈ Finset.range N, f i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simp [f, g, x, show i+1-N = 0 by omega]
    simpa only [e, hz, add_zero] using (hasSum_nat_add_iff (f := f) N).mp ht.hasSum
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  let r := b/a
  have hr : 1 ≤ r := (one_le_div ha).2 hab
  have form (k : ℕ) : w b k = r^k * w a k := by
    induction k with
    | zero => simp [w, weight]
    | succ k ih =>
      change weight N b μ θ (k+1) = r^(k+1) * weight N a μ θ (k+1)
      rw [wt_step (l := b) hμ k, wt_step (l := a) hμ k, pow_succ]
      change b / deathRate N μ θ (k+1) * w b k = r^k * r * (a / deathRate N μ θ (k+1) * w a k)
      rw [ih]
      dsimp only [r]
      field_simp [ha.ne', (dep_pos hN hμ hθ k).ne'] <;> ring
  have cross (i j : ℕ) (hij : i ≤ j) : p a j * p b i ≤ p b j * p a i := by
    change w a j / Z a * (w b i / Z b) ≤ w b j / Z b * (w a i / Z a)
    simp only [div_mul_div_comm]
    rw [mul_comm (Z b) (Z a)]
    apply div_le_div_of_nonneg_right _ (mul_pos (hZ ha) (hZ hb)).le
    rw [form i, form j]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hij)
      (mul_nonneg (hw ha i).le (hw ha j).le)]
  have hlim := le_of_tendsto_of_tendsto'
    ((avg ha).tendsto_sum_nat.mul (mass hb).tendsto_sum_nat)
    ((avg hb).tendsto_sum_nat.mul (mass ha).tendsto_sum_nat)
    (finite_comparison (p a) (p b) g hg cross)
  simpa only [mul_one] using hlim
