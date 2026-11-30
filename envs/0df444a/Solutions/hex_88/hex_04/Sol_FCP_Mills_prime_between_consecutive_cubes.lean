-- Prove2me | solution 1 for FCP.Mills.prime_between_consecutive_cubes
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:17:23.625195+00:00
-- url     : https://prove2.me/submissions/62b53eae-5145-4fd1-9170-d7f73e653400

import Mathlib
import Definitions.hex_23.hex_b5.Def_LindelofHypothesis_GrowthAndZeroCounts
import Definitions.hex_9b.hex_26.Def_FCP_Mills
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_33.hex_6b.Thm_BroughanRH_schoenfeldPsi

open Filter Asymptotics in
theorem solution :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ p : ℕ, p.Prime ∧ N ^ 3 < p ∧ p + 1 < (N + 1) ^ 3 := by
  -- from |ψ(z) - z| < √z log² z / (8π): psi over (N³, N³+3N²] gains 3N², errors are o(N²)
  have hlog : (fun t : ℝ => Real.log t) =o[atTop] fun t => t ^ (1 / 8 : ℝ) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hev := (hlog.bound (show (0:ℝ) < 1 / 4 by norm_num)).and (eventually_ge_atTop (10 : ℝ))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hev
  refine ⟨max 10 ⌈t₀⌉₊, fun N hN => ?_⟩
  have hN10 : 10 ≤ N := (le_max_left _ _).trans hN
  by_contra hno
  push Not at hno
  have hNR : (10 : ℝ) ≤ N := by exact_mod_cast hN10
  have hlogN : Real.log N ≤ 1 / 4 * (N : ℝ) ^ (1 / 8 : ℝ) := by
    have := (ht₀ N ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN))).1
    rwa [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (by positivity)] at this
  set x : ℕ := N ^ 3
  set y : ℕ := N ^ 3 + 3 * N ^ 2 with hy
  have hth : Chebyshev.theta (y : ℝ) = Chebyshev.theta (x : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
    symm
    apply Finset.sum_subset
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans (by omega)⟩, hp.2⟩
    · intro p hp hp'
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp hp'
      have hpy := hp.1.2
      have hxp : x < p := by by_contra hc; exact hp' ⟨⟨Nat.zero_le _, by omega⟩, hp.2⟩
      have := hno p hp.2 hxp
      have e : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
      omega
  -- every z in [N³, 2N³] has √z ≤ 2 N^{3/2}, log z ≤ 4 log N ≤ N^{1/8}
  have E : ∀ z : ℝ, (N : ℝ) ^ 3 ≤ z → z ≤ 2 * (N : ℝ) ^ 3 →
      √z * Real.log z ^ 2 ≤ 2 * (N : ℝ) ^ (7 / 4 : ℝ) ∧ √z * Real.log z ≤ 2 * (N : ℝ) ^ (7 / 4 : ℝ) := by
    intro z h1 h2
    have hN0 : (0 : ℝ) < N := by linarith
    have hz1 : 1 ≤ z := le_trans (one_le_pow₀ (by linarith)) h1
    have hl0 : 0 ≤ Real.log z := Real.log_nonneg hz1
    have hl : Real.log z ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      have : Real.log z ≤ Real.log ((N : ℝ) ^ 4) := Real.log_le_log (by linarith) (by nlinarith [pow_pos hN0 3])
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hs : √z ≤ 2 * (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul hN0.le]
      norm_num
      nlinarith [pow_pos hN0 3]
    have h18 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have key : (N : ℝ) ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (N : ℝ) ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]; norm_num
    have hsq : √z * Real.log z ^ 2 ≤ 2 * (N : ℝ) ^ (7 / 4 : ℝ) := by
      rw [← key, ← mul_assoc]
      exact mul_le_mul hs (pow_le_pow_left₀ hl0 hl 2) (by positivity) (by positivity)
    refine ⟨hsq, ?_⟩
    rw [← key, ← mul_assoc]
    exact mul_le_mul hs (hl.trans (by nlinarith)) hl0 (by positivity)
  have hN0 : (0 : ℝ) < N := by linarith
  have hx3 : (x : ℝ) = (N : ℝ) ^ 3 := by simp [x]
  have hy3 : (y : ℝ) = (N : ℝ) ^ 3 + 3 * (N : ℝ) ^ 2 := by rw [hy]; push_cast; ring
  have hN3 : (1000 : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hNR 3]
  have hN2 : 10 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith [pow_pos hN0 2]
  have hyx : (N : ℝ) ^ 3 ≤ y := by rw [hy3]; nlinarith [pow_pos hN0 2]
  have hy2 : (y : ℝ) ≤ 2 * (N : ℝ) ^ 3 := by rw [hy3]; linarith [pow_pos hN0 2]
  have hpi := Real.pi_gt_three
  have hP : (0 : ℝ) < (N : ℝ) ^ (7 / 4 : ℝ) := by positivity
  have S : ∀ z : ℝ, (N : ℝ) ^ 3 ≤ z → z ≤ 2 * (N : ℝ) ^ 3 →
      |Chebyshev.psi z - z| < (N : ℝ) ^ (7 / 4 : ℝ) / 8 := by
    intro z h1 h2
    refine (BroughanRH.schoenfeldPsi z (by norm_num; linarith)).trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    have := (E z h1 h2).1
    nlinarith
  have hA := abs_lt.1 (S x (by rw [hx3]) (by rw [hx3]; linarith))
  have hB := abs_lt.1 (S y hyx hy2)
  have h1 := (abs_le.1 (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (show (1:ℝ) ≤ y by linarith))).2
  have h2 := (E y hyx hy2).2
  have h3 := Chebyshev.theta_le_psi (x : ℝ)
  -- 3N² ≤ N^{7/4}/4 + 4 N^{7/4}; refine the constants using N^{1/4} ≥ ...
  have h74 : (N : ℝ) ^ (7 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_add hN0]; norm_num
  have h14 : (1.5 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (1.5 : ℝ) = ((1.5 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  have : 3 * (N : ℝ) ^ 2 < 4.25 * (N : ℝ) ^ (7 / 4 : ℝ) + 1 := by
    nlinarith [hA.1, hA.2, hB.1, hB.2]
  nlinarith
