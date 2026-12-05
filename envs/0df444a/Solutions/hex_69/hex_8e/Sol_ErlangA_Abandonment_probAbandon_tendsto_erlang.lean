-- Prove2me | solution 1 for ErlangA.Abandonment.probAbandon_tendsto_erlang
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:11:32.783885+00:00
-- url     : https://prove2.me/submissions/06f8986b-d627-406f-a7e1-8be8f5871463

import Mathlib
import Definitions.hex_44.hex_02.Def_KellyStochasticNetworks_Erlang
import Definitions.hex_7c.hex_86.Def_ErlangA_Abandonment_Model
open Filter Topology
noncomputable section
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

theorem solution (N : ℕ) (hN : 1 ≤ N) (lam μ : ℝ) (hlam : 0 < lam) (hμ : 0 < μ) :
    Tendsto (fun θ : ℝ => probAbandon N lam μ θ) atTop
      (𝓝 (KellyStochasticNetworks.erlang (lam / μ) N)) := by
  let a (k : ℕ) := (lam / μ)^k / (k.factorial : ℝ)
  let w (θ : ℝ) := weight N lam μ θ
  let v (k : ℕ) := if k ≤ N then a k else 0
  let Z := ∑ k ∈ Finset.range (N+1), a k
  have hv : ∑' k, v k = Z := by
    rw [tsum_eq_sum (s := Finset.range (N+1)) (fun k hk => if_neg (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk : ¬ k ≤ N))]
    exact Finset.sum_congr rfl fun k hk => if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hZ : 0 < Z := by
    apply Finset.sum_pos (fun k _ => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
    dsimp [a]; positivity
  have hbound {θ : ℝ} (hθ : 1 ≤ θ) (k : ℕ) : w θ k ≤ w 1 k := by
    induction k with
    | zero => simp [w,weight]
    | succ k ih =>
      change weight N lam μ θ (k+1) ≤ weight N lam μ 1 (k+1)
      rw [wt_step hμ k, wt_step hμ k]
      apply mul_le_mul _ ih (wt_pos hN hlam hμ (by linarith : 0 < θ) k).le (div_nonneg hlam.le (dep_pos hN hμ one_pos k).le)
      apply div_le_div_of_nonneg_left hlam.le (dep_pos hN hμ one_pos k)
      dsimp [deathRate]; gcongr
  have hd (c : ℝ) (hc : 0 < c) : Tendsto (fun θ : ℝ => (N:ℝ)*μ + c*θ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hc)
  have hwlim (k : ℕ) : Tendsto (fun θ : ℝ => w θ k) atTop (𝓝 (v k)) := by
    induction k with
    | zero => simp [w,weight,v,a,tendsto_const_nhds]
    | succ k ih =>
      by_cases hk : k+1 ≤ N
      · simpa [w,weight,v,a,hk] using (tendsto_const_nhds (x := a (k+1)) (f := (atTop : Filter ℝ)))
      · have hp : 0 < ((k+1-N : ℕ) : ℝ) := by exact_mod_cast (show 0 < k+1-N by omega)
        have hrat : Tendsto (fun θ : ℝ => lam / deathRate N μ θ (k+1)) atTop (𝓝 0) := by
          simpa only [deathRate,min_eq_right (by omega : N ≤ k+1)] using (tendsto_const_nhds.div_atTop (hd _ hp) : Tendsto (fun θ : ℝ => lam / _) atTop (𝓝 0))
        simpa only [w,wt_step hμ k,v,if_neg hk,zero_mul] using hrat.mul ih
  have hs := wt_sum hN hlam hμ (θ := 1) one_pos
  have hden : Tendsto (fun θ => ∑' k, w θ k) atTop (𝓝 Z) := by
    rw [← hv]
    apply tendsto_tsum_of_dominated_convergence hs hwlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with θ hθ k
    rw [Real.norm_eq_abs,abs_of_pos (wt_pos hN hlam hμ (by linarith : 0 < θ) k)]; exact hbound hθ k
  let q (θ : ℝ) (n : ℕ) := ((n:ℝ)+1)*θ / ((N:ℝ)*μ+((n:ℝ)+1)*θ)
  have hq (n : ℕ) : Tendsto (fun θ => q θ n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds.div_atTop (hd ((n:ℝ)+1) (by positivity)) : Tendsto (fun θ : ℝ => (N:ℝ)*μ / _) atTop (𝓝 0))
    have h' : Tendsto (fun θ : ℝ => 1 - (N:ℝ)*μ/((N:ℝ)*μ+((n:ℝ)+1)*θ)) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub h
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with θ ht
    dsimp [q]; field_simp [show (N:ℝ)*μ+((n:ℝ)+1)*θ ≠ 0 by positivity] <;> ring
  have hnum : Tendsto (fun θ => ∑' n, w θ (N+n)*q θ n) atTop (𝓝 (∑' n, v (N+n))) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun n => w 1 (N+n))
    · simpa only [w,Nat.add_comm] using (summable_nat_add_iff (f := w 1) N).2 hs
    · intro n; simpa only [mul_one] using (hwlim (N+n)).mul (hq n)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with θ ht n
      have ht' : 0 < θ := by linarith
      have hpos := wt_pos hN hlam hμ ht' (N+n)
      have hqpos : 0 ≤ q θ n := by dsimp [q]; positivity
      have hqle : q θ n ≤ 1 := by dsimp [q]; apply (div_le_one (by positivity)).2; linarith [mul_nonneg (Nat.cast_nonneg N) hμ.le]
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpos.le hqpos)]
      exact (mul_le_of_le_one_right hpos.le hqle).trans (hbound ht _)
  have hsingle : ∑' n, v (N+n) = a N := by
    rw [tsum_eq_single 0 (fun n hn => if_neg (by omega : ¬ N+n ≤ N))]; simp [v]
  rw [hsingle] at hnum
  have hratio := hnum.div hden hZ.ne'
  apply hratio.congr'
  filter_upwards with θ
  unfold probAbandon stationaryDist
  simp only [Pi.div_apply]
  rw [← tsum_div_const]
  apply tsum_congr; intro n; dsimp [w,q]; ring
