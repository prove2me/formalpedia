-- Prove2me | solution 1 for LL_Decomp1528c.theta_ge_09_large
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T03:16:54.183823+00:00
-- url     : https://prove2.me/submissions/541280a5-bdaf-46f4-8c56-a6398ca11a7d

import Mathlib

open Real Finset Chebyshev

namespace Sol_LL_Decomp1528c_th09

open ArithmeticFunction
open scoped Nat

noncomputable section

/-- `T m = ∑_{d ≤ m} Λ(d) ⌊m/d⌋ = log m!` -/
def T (m : ℕ) : ℝ := ∑ d ∈ Ioc 0 m, vonMangoldt d * ((m / d : ℕ) : ℝ)

lemma prod_Ioc_eq_factorial (m : ℕ) : ∏ k ∈ Ioc 0 m, k = m ! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Ioc_succ_top (by omega), ih, Nat.factorial_succ]; ring

lemma log_factorial_eq (m : ℕ) : Real.log (m ! : ℝ) = T m := by
  have h1 : (m ! : ℝ) = ∏ k ∈ Ioc 0 m, (k : ℝ) := by
    rw [← Nat.cast_prod, prod_Ioc_eq_factorial]
  rw [h1, Real.log_prod (fun k hk => by
    simp only [mem_Ioc] at hk; exact_mod_cast (by omega : k ≠ 0))]
  rw [Finset.sum_congr rfl (fun k _ => (vonMangoldt_sum (n := k)).symm)]
  unfold T
  rw [Finset.sum_comm' (t' := Ioc 0 m) (s' := fun d => (Ioc 0 m).filter (fun k => d ∣ k))]
  · apply sum_congr rfl
    intro d _
    rw [sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]; ring
  · intro k d
    simp only [mem_Ioc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨hk0, hkm⟩, hdk, -⟩
      exact ⟨⟨⟨hk0, hkm⟩, hdk⟩, Nat.pos_of_dvd_of_pos hdk hk0,
        le_trans (Nat.le_of_dvd hk0 hdk) hkm⟩
    · rintro ⟨⟨⟨hk0, hkm⟩, hdk⟩, -, -⟩
      exact ⟨⟨hk0, hkm⟩, hdk, by omega⟩

lemma T_ext (n : ℕ) {k : ℕ} (hk : 0 < k) :
    T (n / k) = ∑ d ∈ Ioc 0 n, vonMangoldt d * ((n / d / k : ℕ) : ℝ) := by
  unfold T
  have e : ∀ d : ℕ, n / k / d = n / d / k := fun d => by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  simp only [e]
  apply sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self n k))
  intro d hd hnd
  simp only [mem_Ioc, not_and, not_le] at hd hnd
  have hlt : n / k < d := hnd hd.1
  have : n / d / k = 0 := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul hk] at hlt
    exact hlt
  simp [this]

lemma cfun_le (k : ℕ) : k + k / 30 ≤ 1 + (k / 2 + k / 3 + k / 5) := by omega

lemma F_le_psi (n : ℕ) : T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30) ≤ ψ n := by
  rw [T_ext n (by norm_num : 0 < 2), T_ext n (by norm_num : 0 < 3), T_ext n (by norm_num : 0 < 5),
    T_ext n (by norm_num : 0 < 30)]
  unfold T
  rw [Chebyshev.psi, Nat.floor_natCast]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro d _
  have hΛ : 0 ≤ vonMangoldt d := vonMangoldt_nonneg
  have hc : ((n / d : ℕ) : ℝ) - ((n / d / 2 : ℕ) : ℝ) - ((n / d / 3 : ℕ) : ℝ) - ((n / d / 5 : ℕ) : ℝ)
      + ((n / d / 30 : ℕ) : ℝ) ≤ 1 := by
    have h' : ((n / d + n / d / 30 : ℕ) : ℝ) ≤ ((1 + (n / d / 2 + n / d / 3 + n / d / 5) : ℕ) : ℝ) := by
      exact_mod_cast cfun_le (n / d)
    push_cast at h'
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hc hΛ]

/-! ### Stirling-type bounds -/

lemma log_fact_upper {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m ! : ℝ) ≤ m * Real.log m - m + Real.log m / 2 + 1 := by
  have h1 : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [hj]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  rw [Stirling.stirlingSeq_one] at h1
  unfold Stirling.stirlingSeq at h1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < √(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  rw [div_le_iff₀ hpos] at h1
  have e : Real.exp 1 / √2 * (√(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) =
      Real.exp 1 * √(m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
    rw [Real.sqrt_mul (by norm_num)]
    have : (0 : ℝ) < √2 := by positivity
    field_simp
  rw [e] at h1
  have hl := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_sqrt hm0.le, Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_exp] at hl
  linarith

lemma log_fact_lower {m : ℕ} (hm : 1 ≤ m) : m * Real.log m - m ≤ Real.log (m ! : ℝ) := by
  have := Stirling.le_log_factorial_stirling (n := m) (by omega)
  have h1 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

lemma g_mono {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) : s * Real.log s - s ≤ t * Real.log t - t := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < t / s by positivity)
  rw [Real.log_div ht0.ne' hs0.ne', inv_div] at h
  have hls : 0 ≤ Real.log s := Real.log_nonneg hs
  have h2 : t * (1 - s / t) ≤ t * (Real.log t - Real.log s) := mul_le_mul_of_nonneg_left h ht0.le
  have e : t * (1 - s / t) = t - s := by field_simp
  rw [e] at h2
  nlinarith [mul_nonneg (sub_nonneg.2 hst) hls]

lemma g_step {t : ℝ} (ht : 2 ≤ t) :
    t * Real.log t - t - Real.log t ≤ (t - 1) * Real.log (t - 1) - (t - 1) := by
  have ht1 : 0 < t - 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < t / (t - 1) by positivity)
  rw [Real.log_div (by linarith) ht1.ne'] at h
  have e : t / (t - 1) - 1 = 1 / (t - 1) := by field_simp; ring
  rw [e] at h
  have h2 : (t - 1) * (Real.log t - Real.log (t - 1)) ≤ (t - 1) * (1 / (t - 1)) :=
    mul_le_mul_of_nonneg_left h ht1.le
  rw [mul_one_div_cancel ht1.ne'] at h2
  nlinarith

/-! ### Lower bound for the Chebyshev combination -/

def K : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

lemma upper_k {n k : ℕ} (hk : 0 < k) (hnk : 1 ≤ n / k) :
    T (n / k) ≤ ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (n : ℝ) / k + Real.log n / 2 + 1 := by
  rw [← log_factorial_eq]
  have h1 := log_fact_upper hnk
  have hm1 : (1 : ℝ) ≤ ((n / k : ℕ) : ℝ) := by exact_mod_cast hnk
  have hmle : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
  have hg := g_mono hm1 hmle
  have hn : ((n / k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n k
  have hlog : Real.log ((n / k : ℕ) : ℝ) ≤ Real.log n := Real.log_le_log (by linarith) hn
  linarith

lemma F_lower {n : ℕ} (hn : 60 ≤ n) :
    K * n - 5 / 2 * Real.log n - 3 ≤ T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu2 := upper_k (n := n) (k := 2) (by norm_num) (by omega)
  have hu3 := upper_k (n := n) (k := 3) (by norm_num) (by omega)
  have hu5 := upper_k (n := n) (k := 5) (by norm_num) (by omega)
  have hTn : (n : ℝ) * Real.log n - n ≤ T n := by
    rw [← log_factorial_eq]; exact log_fact_lower (by omega)
  -- the n/30 term
  have h30 : ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30 - Real.log ((n : ℝ) / 30) ≤
      T (n / 30) := by
    rw [← log_factorial_eq]
    have hm : 2 ≤ n / 30 := by omega
    have hl := log_fact_lower (m := n / 30) (by omega)
    have hlow : (n : ℝ) / 30 - 1 ≤ ((n / 30 : ℕ) : ℝ) := by
      have h := Nat.lt_div_mul_add (a := n) (b := 30) (by norm_num)
      have h' : (n : ℝ) < ((n / 30 : ℕ) : ℝ) * 30 + 30 := by exact_mod_cast h
      linarith
    have ht : (2 : ℝ) ≤ (n : ℝ) / 30 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 60 ≤ n)
    have hs := g_step ht
    have hg := g_mono (by linarith) hlow
    linarith
  have l2 : Real.log ((n : ℝ) / 2) = Real.log n - Real.log 2 := Real.log_div hn0.ne' (by norm_num)
  have l3 : Real.log ((n : ℝ) / 3) = Real.log n - Real.log 3 := Real.log_div hn0.ne' (by norm_num)
  have l5 : Real.log ((n : ℝ) / 5) = Real.log n - Real.log 5 := Real.log_div hn0.ne' (by norm_num)
  have l30 : Real.log ((n : ℝ) / 30) = Real.log n - (Real.log 2 + Real.log 3 + Real.log 5) := by
    rw [Real.log_div hn0.ne' (by norm_num)]
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  simp only [Nat.cast_ofNat] at hu2 hu3 hu5
  rw [l2] at hu2; rw [l3] at hu3; rw [l5] at hu5; rw [l30] at h30
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have key : K * n = (n : ℝ) * Real.log n - n
      - (((n : ℝ) / 2) * (Real.log n - Real.log 2) - (n : ℝ) / 2)
      - (((n : ℝ) / 3) * (Real.log n - Real.log 3) - (n : ℝ) / 3)
      - (((n : ℝ) / 5) * (Real.log n - Real.log 5) - (n : ℝ) / 5)
      + (((n : ℝ) / 30) * (Real.log n - (Real.log 2 + Real.log 3 + Real.log 5)) - (n : ℝ) / 30) := by
    unfold K; ring
  nlinarith

/-! ### Numerical constants -/

lemma exp_small_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n) :
    Real.exp x ≤ (∑ i ∈ range n, x ^ i / (i ! : ℝ)) + x ^ n * ((n.succ : ℝ) / ((n ! : ℝ) * n)) := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) hn
  rw [abs_le, abs_of_nonneg hx0] at h
  linarith [h.2]

lemma log3_ge : (1.098 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have e : (1.098 : ℝ) = 1 + 49 / 500 := by norm_num
  rw [e, Real.exp_add]
  have h1 := Real.exp_one_lt_d9
  have h2 := exp_small_le (x := (49 / 500 : ℝ)) (by norm_num) (by norm_num) 4 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have hp := Real.exp_pos (49 / 500)
  nlinarith [mul_le_mul h1.le h2 hp.le (by norm_num)]

lemma log5_ge : (1.605 : ℝ) ≤ Real.log 5 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have e : (1.605 : ℝ) = 1 + 121 / 200 := by norm_num
  rw [e, Real.exp_add]
  have h1 := Real.exp_one_lt_d9
  have h2 := exp_small_le (x := (121 / 200 : ℝ)) (by norm_num) (by norm_num) 6 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have hp := Real.exp_pos (121 / 200)
  nlinarith [mul_le_mul h1.le h2 hp.le (by norm_num)]

lemma K_ge : (0.92 : ℝ) ≤ K := by
  unfold K
  have h2 := Real.log_two_gt_d9
  have h3 := log3_ge
  have h5 := log5_ge
  linarith

/-! ### Main theorem -/

theorem theta_ge_09_large {x : ℝ} (hx : 10 ^ 8 ≤ x) : 0.9 * x ≤ θ x := by
  have hx0 : 0 ≤ x := by linarith
  set n := ⌊x⌋₊ with hn_def
  have hn : 10 ^ 8 ≤ n := by
    rw [hn_def]; apply Nat.le_floor; push_cast; linarith
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  rw [Chebyshev.theta_eq_theta_coe_floor]
  rw [← hn_def]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpt := Chebyshev.psi_sub_theta_le (x := (n : ℝ)) hn1
  have hF := F_le_psi n
  have hFl := F_lower (n := n) (by omega)
  have hK := K_ge
  have hn8 : (10 : ℝ) ^ 8 ≤ n := by exact_mod_cast hn
  set u := √(n : ℝ) with hu_def
  have hu2 : u ^ 2 = n := Real.sq_sqrt (by positivity)
  have hu : (10000 : ℝ) ≤ u := by
    rw [hu_def, show (10000 : ℝ) = √((10 : ℝ) ^ 8) by
      rw [show (10 : ℝ) ^ 8 = (10000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hn8
  have hupos : 0 < u := by linarith
  have hlogn : Real.log n = 2 * Real.log u := by
    rw [← hu2, Real.log_pow]; push_cast; ring
  have hL4 : Real.log (10000 : ℝ) ≤ 9.705 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 10000) (by norm_num : (10000 : ℝ) ≤ 2 ^ 14)
    have e : Real.log ((2 : ℝ) ^ 14) = 14 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [e] at h
    have h2 := Real.log_two_lt_d9
    norm_num at h h2 ⊢
    linarith
  have hlogu : Real.log u ≤ 8.705 + u / 10000 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < u / 10000 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    linarith
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  rw [hlogn] at hFl hpt
  have hm1 : u * Real.log u ≤ u * (8.705 + u / 10000) := mul_le_mul_of_nonneg_left hlogu hupos.le
  have hKn : 0.92 * (n : ℝ) ≤ K * n := mul_le_mul_of_nonneg_right hK (by positivity)
  have hq : 10000 * u ≤ u ^ 2 := by nlinarith
  have hm2 : u * (8.705 + u / 10000) = 8.705 * u + u ^ 2 / 10000 := by ring
  linarith

end

end Sol_LL_Decomp1528c_th09

theorem solution {x : ℝ} (hx : 10 ^ 8 ≤ x) : 0.9 * x ≤ θ x := Sol_LL_Decomp1528c_th09.theta_ge_09_large hx
