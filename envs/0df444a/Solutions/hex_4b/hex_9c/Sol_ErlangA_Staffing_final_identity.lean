-- Prove2me | solution 1 for ErlangA.Staffing.final_identity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:03:28.022371+00:00
-- url     : https://prove2.me/submissions/b2239d2f-d616-4b20-9978-c7bacd59ce2c

import Mathlib
import Definitions.hex_44.hex_02.Def_KellyStochasticNetworks_Erlang
import Definitions.hex_21.hex_94.Def_DimCallCenters_Rationalized_delayFn
import Definitions.hex_48.hex_7a.Def_ErlangA_Staffing_Model
open Filter Topology DimCallCenters.Rationalized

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

open ErlangA.Staffing

private lemma finiteQueueIdentities (N : ℕ) (lam μ θ : ℝ) (hN : 1 ≤ N) (hl : 0 < lam) (hm : 0 < μ) (ht : 0 < θ) :
    let W := probWait N lam μ θ
    let B := probBlock N lam μ
    let y := stationaryDist N lam μ θ N
    0 < W ∧ W < 1 ∧ 0 < B ∧ 0 < y ∧ B * (1-W) = y * (1-B) ∧
      probAbandon N lam μ θ = W - ((N : ℝ)*μ/lam) * (W-y) := by
  let π := stationaryDist N lam μ θ
  let w := weight N lam μ θ
  let Z := ∑' k, w k
  let a (k : ℕ) := (lam/μ)^k / (k.factorial : ℝ)
  let C := ∑ k ∈ Finset.range N, a k
  let W := probWait N lam μ θ
  have hw : Summable w := wt_sum hN hl hm ht
  have hwpos (k : ℕ) : 0 < w k := wt_pos hN hl hm ht k
  have hZ : 0 < Z := hw.tsum_pos (fun k => (hwpos k).le) 0 (hwpos 0)
  have hp (k : ℕ) : 0 < π k := div_pos (hwpos k) hZ
  have hs : HasSum π 1 := by
    have h : HasSum π (Z/Z) := hw.hasSum.div_const Z
    rwa [div_self hZ.ne'] at h
  let tail (n : ℕ) := π (N+n)
  have htail : Summable tail := by
    simpa only [tail, Nat.add_comm] using (summable_nat_add_iff (f := π) N).2 hs.summable
  have htailW : HasSum tail W := by
    change HasSum tail (∑' n, tail n)
    exact htail.hasSum
  have hW : 0 < W := htail.tsum_pos (fun n => (hp _).le) 0 (hp _)
  have hC : 0 < C := by
    apply Finset.sum_pos (fun j _ => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
    dsimp [a]; positivity
  have ha : 0 < a N := by dsimp [a]; positivity
  have low (k : ℕ) (hk : k ≤ N) : π k = a k / Z := by simp [π, stationaryDist, weight, hk, a, Z, w]
  have hprefix : ∑ j ∈ Finset.range N, π j = C / Z := by
    rw [show C / Z = ∑ j ∈ Finset.range N, a j/Z by simp only [C, Finset.sum_div]]
    exact Finset.sum_congr rfl fun j hj => low j (Nat.le_of_lt (Finset.mem_range.mp hj))
  have hwhole := (hasSum_nat_add_iff (f := π) N).mp (show HasSum (fun n => π (n+N)) W by simpa only [tail, Nat.add_comm] using htailW)
  have hnorm := hs.unique hwhole
  rw [hprefix] at hnorm
  have hrem : 1-W = C/Z := by linarith
  have hB : probBlock N lam μ = a N / (C+a N) := by simp [probBlock, KellyStochasticNetworks.erlang, Finset.sum_range_succ, a, C]
  have hy : π N = a N / Z := low N le_rfl
  have hBpos := div_pos ha (add_pos hC ha)
  have hpositive : 0 < probBlock N lam μ := by rw [hB]; exact hBpos
  refine ⟨hW, by linarith [div_pos hC hZ], hpositive, hp N, ?_, ?_⟩
  · change probBlock N lam μ * (1-W) = π N * (1-probBlock N lam μ)
    rw [hrem, hB, hy]
    field_simp [(add_pos hC ha).ne', hZ.ne'] <;> ring
  · have hshift : HasSum (fun n => tail (n+1)) (W-π N) := by
      apply (hasSum_nat_add_iff (f := tail) 1).2
      simpa [tail] using htailW
    have comb := htailW.sub (hshift.mul_left ((N:ℝ)*μ/lam))
    change (∑' n : ℕ, π (N+n) * (((n:ℝ)+1)*θ / ((N:ℝ)*μ + ((n:ℝ)+1)*θ))) = W - ((N:ℝ)*μ/lam) * (W-π N)
    rw [← comb.tsum_eq]
    apply tsum_congr
    intro n
    have hr : deathRate N μ θ (N+n+1) = (N:ℝ)*μ + ((n:ℝ)+1)*θ := by
      simp [deathRate, min_eq_right (by omega : N ≤ N+n+1), show N+n+1-N = n+1 by omega]
    have step : π (N+n+1) = (lam / ((N:ℝ)*μ + ((n:ℝ)+1)*θ)) * π (N+n) := by
      change weight N lam μ θ (N+n+1) / Z = lam / ((N:ℝ)*μ + ((n:ℝ)+1)*θ) * (weight N lam μ θ (N+n) / Z)
      rw [wt_step hm (N+n), hr]; ring
    change _ = π (N+n) - ((N:ℝ)*μ/lam) * π (N+(n+1))
    rw [← Nat.add_assoc, step]
    have hd : 0 < (N:ℝ)*μ + ((n:ℝ)+1)*θ := by positivity
    field_simp [hl.ne', hd.ne'] <;> ring

private lemma palmAlgebra (B W y l s : ℝ) (hB : 0 < B) (hW : 0 < W)
    (hy : 0 < y) (hl : 0 < l) (hs : 0 < s) (h : B * (1-W) = y * (1-B)) :
    W - (s/l) * (W-y) = (1 - 1 / (l/s) + (B / (l/s)) / (B/y - 1 + B)) * W := by
  have hd : B/y - 1 + B = B*W/y := by
    field_simp [hy.ne'] <;> nlinarith only [h]
  rw [hd]
  field_simp [hB.ne', hW.ne', hy.ne', hl.ne', hs.ne'] <;> ring

theorem solution (N : ℕ) (lam μ θ : ℝ) (hN : 1 ≤ N) (hlam : 0 < lam) (hμ : 0 < μ)
    (hθ : 0 < θ) :
    ErlangA.Abandonment.probAbandon N lam μ θ =
      (1 - 1 / (lam / ((N : ℝ) * μ)) +
        (probBlock N lam μ / (lam / ((N : ℝ) * μ))) /
          ((1 - probBlock N lam μ) / (1 - probWait N lam μ θ) - 1 + probBlock N lam μ)) *
        probWait N lam μ θ := by
  obtain ⟨hW, hWlt, hB, hy, hmass, hAb⟩ := finiteQueueIdentities N lam μ θ hN hlam hμ hθ
  let B := probBlock N lam μ
  let W := probWait N lam μ θ
  let y := stationaryDist N lam μ θ N
  have hr : (1-B)/(1-W) = B/y := by
    apply (div_eq_div_iff (sub_pos.mpr hWlt).ne' hy.ne').2
    change (1-B)*y = B*(1-W)
    exact (mul_comm (1-B) y).trans hmass.symm
  have hs : 0 < (N : ℝ) * μ := mul_pos (by exact_mod_cast (show 0 < N by omega)) hμ
  change probAbandon N lam μ θ = (1 - 1/(lam/((N:ℝ)*μ)) + (B/(lam/((N:ℝ)*μ))) / ((1-B)/(1-W)-1+B))*W
  rw [hr]
  exact hAb.trans (palmAlgebra _ _ _ _ _ hB hW hy hlam hs hmass)
