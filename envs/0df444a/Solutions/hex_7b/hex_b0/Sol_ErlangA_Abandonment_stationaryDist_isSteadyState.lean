-- Prove2me | solution 1 for ErlangA.Abandonment.stationaryDist_isSteadyState
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:16:06.810533+00:00
-- url     : https://prove2.me/submissions/95c5ed83-dd9a-4c3b-bfa2-a2bcb2255c2f

import Mathlib
import Definitions.hex_06.hex_c5.Def_QueueingFundamentals_BirthDeath_Balance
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

theorem solution (N : ℕ) (hN : 1 ≤ N) (lam μ θ : ℝ)
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) :
    QueueingFundamentals.BirthDeath.IsSteadyState (fun _ => lam) (deathRate N μ θ)
        (stationaryDist N lam μ θ) ∧
      ∀ p : ℕ → ℝ, QueueingFundamentals.BirthDeath.IsSteadyState (fun _ => lam)
          (deathRate N μ θ) p → p = stationaryDist N lam μ θ := by
  let w := weight N lam μ θ
  let Z := ∑' k, w k
  let d := deathRate N μ θ
  let π := stationaryDist N lam μ θ
  have hw : Summable w := wt_sum hN hlam hμ hθ
  have hwpos (k : ℕ) : 0 < w k := wt_pos hN hlam hμ hθ k
  have hZ : 0 < Z := hw.tsum_pos (fun k => (hwpos k).le) 0 (hwpos 0)
  have hd (k : ℕ) : 0 < d (k+1) := dep_pos hN hμ hθ k
  have hs (k : ℕ) : d (k+1) * π (k+1) = lam * π k := by
    change d (k+1) * (weight N lam μ θ (k+1) / Z) = lam * (weight N lam μ θ k / Z)
    rw [wt_step hμ k]
    change d (k+1) * (lam / d (k+1) * w k / Z) = lam * (w k / Z)
    field_simp [(hd k).ne', hZ.ne']
  constructor
  · refine ⟨fun k => (div_pos (hwpos k) hZ).le, ?_, ?_, (hs 0).symm⟩
    · simpa only [div_self hZ.ne'] using (show HasSum π (Z/Z) from hw.hasSum.div_const Z)
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp only [Nat.succ_sub_one]
      change (lam + d (k+1)) * π (k+1) = lam * π k + d (k+1+1) * π (k+1+1)
      rw [hs (k+1), add_mul, hs k, add_comm]
  · intro p hp
    have hb (k : ℕ) : d (k+1) * p (k+1) = lam * p k := by
      induction k with
      | zero => exact hp.2.2.2.symm
      | succ k ih =>
        have eqn := hp.2.2.1 (k+1) (by omega)
        change (lam + d (k+1)) * p (k+1) = lam * p k + d (k+1+1) * p (k+1+1) at eqn
        change d (k+1+1) * p (k+1+1) = lam * p (k+1)
        linarith only [eqn, ih]
    have form (k : ℕ) : p k = p 0 * w k := by
      induction k with
      | zero => simp [w, weight]
      | succ k ih =>
        change p (k+1) = p 0 * weight N lam μ θ (k+1)
        rw [wt_step hμ k]
        change p (k+1) = p 0 * (lam / d (k+1) * w k)
        have e := hb k
        rw [ih] at e
        field_simp [(hd k).ne'] <;> linarith only [e]
    have hp' : HasSum p (p 0 * Z) := by
      simpa only [← form] using hw.hasSum.mul_left (p 0)
    have he : p 0 * Z = 1 := hp'.unique hp.2.1
    funext k
    change p k = w k / Z
    apply (eq_div_iff hZ.ne').2
    rw [form k]
    linear_combination w k * he
