-- Prove2me | solution 1 for TaoFivePrimes.exp_sum_estimate_large_q
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T18:54:28.011392+00:00
-- url     : https://prove2.me/submissions/97efb0f4-b21f-4678-a59d-e8eb81691c9e

import Mathlib
import Definitions.hex_30.hex_ef.Def_TaoFivePrimes_SmoothedExpSum
import Definitions.hex_48.hex_e5.Def_TaoFivePrimes_RepresentationCount
import Theorems.hex_a6.hex_60.Thm_TaoFivePrimes_minor_arc_bound_theorem51
import Theorems.hex_1a.hex_d7.Thm_TaoFivePrimes_smoothedExpSum_modulus_change

open TaoFivePrimes

theorem solution (x α β : ℝ) (a : ℤ) (q q₀ : ℕ)
    (hx : (10 : ℝ) ^ 20 ≤ x)
    (hq : 100 ≤ q) (hqx : (q : ℝ) ≤ x / 100)
    (haq : Nat.Coprime a.natAbs q)
    (hα : 4 * α = (a : ℝ) / q + β)
    (hβ : |β| ≤ 1 / (q : ℝ) ^ 2)
    (hq₀ : ∀ p ∈ q₀.primeFactors, (p : ℝ) ≤ Real.sqrt x)
    (hlarge : x ^ (2 / 3 : ℝ) ≤ (q : ℝ)) :
    ‖smoothedExpSum eta0 q₀ x α‖ ≤
      3.12 * (x / (x / q)) * Real.log (2 * x) * (Real.log q + 8)
        + 1.19 * (x / Real.sqrt (x / q)) * Real.log (x / q) * (Real.log (x / q) + 2.3) := by
  have hx_pos : 0 < x := by positivity
  have hq_pos : (0 : ℝ) < q := by positivity
  have hxq_ge : (100 : ℝ) ≤ x / (q : ℝ) := by
    rw [le_div_iff₀ hq_pos]
    linarith
  have hxq_pos : 0 < x / (q : ℝ) := by positivity
  have hx2q3 : x ^ 2 ≤ (q : ℝ) ^ 3 := by
    have hpow : (x ^ (2 / 3 : ℝ)) ^ 3 ≤ (q : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hlarge 3
    have heq : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    linarith
  have hlog_q_pos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlog_xq_pos : 0 < Real.log (x / (q : ℝ)) :=
    Real.log_pos (by linarith)
  have hlog_x_pos : 0 < Real.log x :=
    Real.log_pos (by linarith)
  have hlog_2x_pos : 0 < Real.log (2 * x) :=
    Real.log_pos (by linarith)
  have hlog_x_le_2x : Real.log x ≤ Real.log (2 * x) :=
    Real.log_le_log hx_pos (by linarith)
  have hdiv_cancel : x / (x / (q : ℝ)) = (q : ℝ) := by
    field_simp
  -- Split on q₀ = 0 vs 0 < q₀
  by_cases hq0_zero : q₀ = 0
  · subst hq0_zero
    have hsum0 : smoothedExpSum eta0 0 x α = 0 := by
      unfold smoothedExpSum
      have hterm0 : ∀ n : ℕ,
          (if Nat.Coprime n 0 then
            (ArithmeticFunction.vonMangoldt n : ℂ) * expCircle (α * n) *
              (eta0 ((n : ℝ) / x) : ℂ)
          else 0) = 0 := by
        intro n
        split_ifs with hn
        · have hn1 : n = 1 := by
            simp at hn
            exact hn
          subst hn1
          simp
        · rfl
      simp_rw [hterm0, tsum_zero]
    rw [hsum0, norm_zero]
    positivity
  · have hq0_pos : 0 < q₀ := Nat.pos_of_ne_zero hq0_zero
    -- Basic bounds on eta0
    have heta0_abs : ∀ t : ℝ, |eta0 t| ≤ 4 * Real.log 2 := by
      intro t
      unfold eta0
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      split_ifs with ht
      · have hmax_nn : 0 ≤ max (0 : ℝ) (Real.log 2 - |Real.log (2 * t)|) := le_max_left _ _
        have hmax_le : max (0 : ℝ) (Real.log 2 - |Real.log (2 * t)|) ≤ Real.log 2 := by
          apply max_le hlog2_nn
          linarith [abs_nonneg (Real.log (2 * t))]
        rw [abs_of_nonneg (by positivity)]
        linarith
      · rw [abs_zero]
        positivity
    have heta0_supp : ∀ t : ℝ, 1 < t → eta0 t = 0 := by
      intro t ht
      unfold eta0
      have ht0 : 0 < t := by linarith
      rw [if_pos ht0]
      have h2t : (2 : ℝ) < 2 * t := by linarith
      have hlog_lt : Real.log 2 < Real.log (2 * t) := Real.log_lt_log (by norm_num) h2t
      have habs : Real.log 2 < |Real.log (2 * t)| := lt_of_lt_of_le hlog_lt (le_abs_self _)
      have hsub : Real.log 2 - |Real.log (2 * t)| ≤ 0 := by linarith
      rw [max_eq_left hsub, mul_zero]
    -- Modulus change q₀ -> 1 and 2 -> 1
    have hmc_q0 := TaoFivePrimes.smoothedExpSum_modulus_change eta0 (4 * Real.log 2) q₀ x α
      hq0_pos (by linarith) heta0_abs heta0_supp
    have hmc_2 := TaoFivePrimes.smoothedExpSum_modulus_change eta0 (4 * Real.log 2) 2 x α
      (by norm_num) (by linarith) heta0_abs heta0_supp
    have hcard_q0 : (q₀.primeFactors.card : ℝ) ≤ Real.sqrt x := by
      have hsub : q₀.primeFactors ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ := by
        intro p hp
        rw [Finset.mem_Icc]
        refine ⟨Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp), ?_⟩
        exact Nat.le_floor (hq₀ p hp)
      have hcard_le : q₀.primeFactors.card ≤ ⌊Real.sqrt x⌋₊ := by
        simpa using (Finset.card_le_card hsub)
      have hcardR : (q₀.primeFactors.card : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ) := by exact_mod_cast hcard_le
      exact hcardR.trans (Nat.floor_le (Real.sqrt_nonneg x))
    have hcard_2 : ((2 : ℕ).primeFactors.card : ℝ) = 1 := by
      have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
      rw [hpf, Finset.card_singleton]
      norm_num
    have hsqrt_x_ge1 : 1 ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlog2_lt : Real.log 2 < 7 / 10 := by
      linarith [Real.log_two_lt_d9]
    have hq0_to_2 : ‖smoothedExpSum eta0 q₀ x α‖ ≤
        ‖smoothedExpSum eta0 2 x α‖ + 6 * Real.sqrt x * Real.log x := by
      have htri1 : ‖smoothedExpSum eta0 q₀ x α‖ ≤
          ‖smoothedExpSum eta0 1 x α‖ + ‖smoothedExpSum eta0 q₀ x α - smoothedExpSum eta0 1 x α‖ := by
        have := norm_add_le (smoothedExpSum eta0 1 x α)
          (smoothedExpSum eta0 q₀ x α - smoothedExpSum eta0 1 x α)
        simpa [add_sub_cancel] using this
      have htri2 : ‖smoothedExpSum eta0 1 x α‖ ≤
          ‖smoothedExpSum eta0 2 x α‖ + ‖smoothedExpSum eta0 2 x α - smoothedExpSum eta0 1 x α‖ := by
        have htri := norm_add_le (smoothedExpSum eta0 2 x α)
          (smoothedExpSum eta0 1 x α - smoothedExpSum eta0 2 x α)
        rw [add_sub_cancel, norm_sub_rev] at htri
        exact htri
      have hdiff_sum : (q₀.primeFactors.card : ℝ) * (4 * Real.log 2) * Real.log x +
          ((2 : ℕ).primeFactors.card : ℝ) * (4 * Real.log 2) * Real.log x ≤
          6 * Real.sqrt x * Real.log x := by
        have hc : (q₀.primeFactors.card : ℝ) + ((2 : ℕ).primeFactors.card : ℝ) ≤ 2 * Real.sqrt x := by
          linarith
        have h4 : 4 * Real.log 2 ≤ 3 := by linarith
        have hmul1 : ((q₀.primeFactors.card : ℝ) + ((2 : ℕ).primeFactors.card : ℝ)) * (4 * Real.log 2) ≤
            (2 * Real.sqrt x) * 3 := by
          exact mul_le_mul hc h4 (by positivity) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 hlog_x_pos.le
        linarith
      linarith
    -- Apply minor_arc_bound_theorem51 with U = q^2 / x, V = x / q
    let U : ℝ := (q : ℝ) ^ 2 / x
    let V : ℝ := x / (q : ℝ)
    have hx4q6 : x ^ 4 ≤ ((q : ℝ) ^ 3) ^ 2 := by
      simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) hx2q3 2
    have hU_ge : (10 ^ 6 : ℝ) ≤ U := by
      dsimp [U]
      by_contra hlt
      push Not at hlt
      have hposU : 0 < (q : ℝ) ^ 2 / x := by positivity
      have hpow3 : ((q : ℝ) ^ 2 / x) ^ 3 < ((10 ^ 6 : ℝ)) ^ 3 :=
        pow_lt_pow_left₀ hlt hposU.le (by norm_num)
      have hge_x : x ≤ ((q : ℝ) ^ 2 / x) ^ 3 := by
        have hid : ((q : ℝ) ^ 2 / x) ^ 3 = ((q : ℝ) ^ 3) ^ 2 / x ^ 3 := by ring
        rw [hid, le_div_iff₀ (by positivity)]
        calc x * x ^ 3 = x ^ 4 := by ring
          _ ≤ ((q : ℝ) ^ 3) ^ 2 := hx4q6
      have h1020 : ((10 ^ 6 : ℝ)) ^ 3 < (10 : ℝ) ^ 20 := by norm_num
      linarith
    have hU1 : 1 < U := by linarith
    have hU40 : 40 ≤ U := by linarith
    have hV1 : 1 < V := by dsimp [V]; linarith
    have hV40 : 40 ≤ V := by dsimp [V]; linarith
    have hUx : U < x := by
      dsimp [U]
      rw [div_lt_iff₀ hx_pos]
      have hsq : (q : ℝ) ^ 2 ≤ (x / 100) ^ 2 := pow_le_pow_left₀ hq_pos.le hqx 2
      have hstep : (x / 100) ^ 2 < x * x := by
        have hxx : 0 < x * x := mul_pos hx_pos hx_pos
        linarith [show (x / 100) ^ 2 = (x * x) / 10000 by ring]
      exact hsq.trans_lt hstep
    have hVx : V < x := by
      dsimp [V]
      rw [div_lt_iff₀ hq_pos]
      exact lt_mul_of_one_lt_right hx_pos (by exact_mod_cast (by omega : 1 < q))
    have hUV_eq : U * V = (q : ℝ) := by
      dsimp [U, V]
      field_simp
    have hUV : U * V ≤ x / 4 := by
      rw [hUV_eq]
      linarith
    have hUV2_eq : U * V ^ 2 = x := by
      dsimp [U, V]
      field_simp
    have hUV2 : x ≤ U * V ^ 2 := by rw [hUV2_eq]
    have hm51 := TaoFivePrimes.minor_arc_bound_theorem51 x α β a q (by omega) haq hα hβ
      U V hU1 hV1 hUx hVx hUV hUV2 hU40 hV40
    -- Log and ratio simplifications
    have hsqrt_ratio : Real.sqrt x / (q : ℝ) ≤ 1 / 1000 := by
      by_contra hlt
      push Not at hlt
      have hpow6 : (1 / 1000 : ℝ) ^ 6 < (Real.sqrt x / (q : ℝ)) ^ 6 :=
        pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
      have hid : (Real.sqrt x / (q : ℝ)) ^ 6 = x ^ 3 / ((q : ℝ) ^ 3) ^ 2 := by
        have hs : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx_pos.le
        calc (Real.sqrt x / (q : ℝ)) ^ 6
            = ((Real.sqrt x) ^ 2) ^ 3 / ((q : ℝ) ^ 3) ^ 2 := by ring
          _ = x ^ 3 / ((q : ℝ) ^ 3) ^ 2 := by rw [hs]
      have hle_inv : x ^ 3 / ((q : ℝ) ^ 3) ^ 2 ≤ (1 / 1000 : ℝ) ^ 6 := by
        have h1 : x ^ 3 / ((q : ℝ) ^ 3) ^ 2 ≤ x ^ 3 / x ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hx4q6
        have h2 : x ^ 3 / x ^ 4 = 1 / x := by field_simp
        have h3 : 1 / x ≤ 1 / (10 : ℝ) ^ 20 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hx
        have h4 : (1 / (10 : ℝ) ^ 20) ≤ (1 / 1000 : ℝ) ^ 6 := by norm_num
        exact h1.trans (h2 ▸ h3.trans h4)
      rw [hid] at hpow6
      exact absurd (hpow6.trans_le hle_inv) (lt_irrefl _)
    have hV_le_U : V ≤ U := by
      dsimp [U, V]
      rw [div_le_div_iff₀ hq_pos hx_pos]
      calc x * x = x ^ 2 := by ring
        _ ≤ (q : ℝ) ^ 3 := hx2q3
        _ = (q : ℝ) ^ 2 * (q : ℝ) := by ring
    have hsqrtV_le_U : Real.sqrt V ≤ Real.sqrt U := Real.sqrt_le_sqrt hV_le_U
    have hdiv_sqrtU : x / Real.sqrt U ≤ x / Real.sqrt V :=
      div_le_div_of_nonneg_left hx_pos.le (Real.sqrt_pos.mpr (by linarith)) hsqrtV_le_U
    have hdiv_sqrtq : x / Real.sqrt (q : ℝ) ≤ (1 / 1000 : ℝ) * (x / Real.sqrt V) := by
      have hsqV : Real.sqrt V = Real.sqrt x / Real.sqrt (q : ℝ) := by
        dsimp [V]
        exact Real.sqrt_div hx_pos.le (q : ℝ)
      have hrew1 : x / Real.sqrt (q : ℝ) = (Real.sqrt x / (q : ℝ)) * (x / Real.sqrt V) := by
        rw [hsqV]
        have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
        have hsqq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
        calc x / Real.sqrt (q : ℝ)
            = x * Real.sqrt (q : ℝ) / (Real.sqrt (q : ℝ) ^ 2) := by
              field_simp
          _ = x * Real.sqrt (q : ℝ) / (q : ℝ) := by
              rw [Real.sq_sqrt hq_pos.le]
          _ = (Real.sqrt x / (q : ℝ)) * (x / (Real.sqrt x / Real.sqrt (q : ℝ))) := by
              field_simp
      rw [hrew1]
      exact mul_le_mul_of_nonneg_right hsqrt_ratio (by positivity)
    have hsqrt_x_le_q : Real.sqrt x ≤ (1 / 1000 : ℝ) * (q : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsqrt_ratio hq_pos.le
      have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
      field_simp at this ⊢
      linarith
    -- Logs in Theorem 5.1 RHS
    have hlog6_lt : Real.log (2 * U * V / (q : ℝ) + 4) ≤ 2 := by
      have harg : 2 * U * V / (q : ℝ) + 4 = 6 := by
        calc 2 * U * V / (q : ℝ) + 4
            = 2 * (U * V) / (q : ℝ) + 4 := by ring
          _ = 2 * (q : ℝ) / (q : ℝ) + 4 := by rw [hUV_eq]
          _ = 6 := by field_simp; ring
      rw [harg]
      have h6lt : (6 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have h2 : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
          pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
        have heq : (Real.exp 1) ^ 2 = Real.exp 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [heq] at h2
        linarith [show (6 : ℝ) < (2.7182818283 : ℝ) ^ 2 by norm_num]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h6lt
    have hlog_VxU : Real.log (V * x / U) = 3 * Real.log V := by
      have harg : V * x / U = V ^ 3 := by
        dsimp [U, V]
        field_simp
      rw [harg, Real.log_pow]
      ring
    have hlog_xU : Real.log (x / U) = 2 * Real.log V := by
      have harg : x / U = V ^ 2 := by
        dsimp [U, V]
        field_simp
      rw [harg, Real.log_pow]
      ring
    have hlog_xUV : Real.log (x / (U * V)) = Real.log V := by
      rw [hUV_eq]
    have hlog_q_8 : (8 : ℝ) ≤ Real.log (q : ℝ) + 8 := by linarith
    -- Bucket 1: all terms bounded into 3.12 * q * log(2x) * (log q + 8)
    have hT1 : 0.5 * (x / (q : ℝ)) * Real.log x * Real.log (2 * U * V / (q : ℝ) + 4) ≤
        (1 / 10 ^ 6 : ℝ) * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) := by
      have harg_ge : 1 ≤ 2 * U * V / (q : ℝ) + 4 := by
        have : 0 ≤ 2 * U * V / (q : ℝ) := by positivity
        linarith only [this]
      have ha : Real.log x * Real.log (2 * U * V / (q : ℝ) + 4) ≤ Real.log (2 * x) * 2 :=
        mul_le_mul hlog_x_le_2x hlog6_lt (Real.log_nonneg harg_ge) hlog_2x_pos.le
      have h1 : 0.5 * (x / (q : ℝ)) * Real.log x * Real.log (2 * U * V / (q : ℝ) + 4) ≤
          (x / (q : ℝ)) * Real.log (2 * x) := by
        calc 0.5 * (x / (q : ℝ)) * Real.log x * Real.log (2 * U * V / (q : ℝ) + 4)
            = 0.5 * (x / (q : ℝ)) * (Real.log x * Real.log (2 * U * V / (q : ℝ) + 4)) := by ring
          _ ≤ 0.5 * (x / (q : ℝ)) * (Real.log (2 * x) * 2) :=
              mul_le_mul_of_nonneg_left ha (by positivity)
          _ = (x / (q : ℝ)) * Real.log (2 * x) := by ring
      have hxq_le_q : x / (q : ℝ) ≤ (q : ℝ) / 10 ^ 6 := by
        change V ≤ (q : ℝ) / 10 ^ 6
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 6)]
        calc V * 10 ^ 6 ≤ V * U := mul_le_mul_of_nonneg_left hU_ge (by positivity)
          _ = U * V := mul_comm _ _
          _ = (q : ℝ) := hUV_eq
      have h2 : (x / (q : ℝ)) * Real.log (2 * x) ≤
          ((q : ℝ) / 10 ^ 6) * Real.log (2 * x) :=
        mul_le_mul_of_nonneg_right hxq_le_q hlog_2x_pos.le
      have h1_le_q8 : (1 : ℝ) ≤ Real.log (q : ℝ) + 8 := by linarith only [hlog_q_pos]
      calc 0.5 * (x / (q : ℝ)) * Real.log x * Real.log (2 * U * V / (q : ℝ) + 4)
          ≤ (x / (q : ℝ)) * Real.log (2 * x) := h1
        _ ≤ ((q : ℝ) / 10 ^ 6) * Real.log (2 * x) := h2
        _ = ((q : ℝ) / 10 ^ 6) * Real.log (2 * x) * 1 := by ring
        _ ≤ ((q : ℝ) / 10 ^ 6) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) :=
            mul_le_mul_of_nonneg_left h1_le_q8 (by positivity)
        _ = (1 / 10 ^ 6 : ℝ) * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) := by ring
    have hT2 : 0.89 * (U * V + (5 / 2 : ℝ) * (q : ℝ)) * (8 + Real.log (q : ℝ)) * Real.log (2 * x) =
        3.115 * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) := by
      rw [hUV_eq]
      ring
    have hTmod : 6 * Real.sqrt x * Real.log x ≤
        (1 / 1000 : ℝ) * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) := by
      have h1 : 6 * Real.sqrt x * Real.log x ≤ 6 * ((1 / 1000 : ℝ) * (q : ℝ)) * Real.log (2 * x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_x_le_q (by norm_num)) hlog_x_le_2x
          hlog_x_pos.le (by positivity)
      have hbase : 0 ≤ (q : ℝ) * Real.log (2 * x) := by positivity
      have h2 : (6 / 1000 : ℝ) * ((q : ℝ) * Real.log (2 * x)) ≤
          (8 / 1000 : ℝ) * ((q : ℝ) * Real.log (2 * x)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hbase
      calc 6 * Real.sqrt x * Real.log x
          ≤ (6 / 1000 : ℝ) * ((q : ℝ) * Real.log (2 * x)) := by linarith only [h1]
        _ ≤ (8 / 1000 : ℝ) * ((q : ℝ) * Real.log (2 * x)) := h2
        _ = (1 / 1000 : ℝ) * (q : ℝ) * Real.log (2 * x) * 8 := by ring
        _ ≤ (1 / 1000 : ℝ) * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) :=
            mul_le_mul_of_nonneg_left hlog_q_8 (by positivity)
    -- Bucket 2: Type II & boundary terms bounded into 1.19 * (x / √V) * log V * (log V + 2.3)
    have hT3 : (0.1 * x / Real.sqrt (q : ℝ) + 0.39 * x / Real.sqrt (x / (q : ℝ))) *
          Real.log (x / (U * V)) * Real.log (V * x / U) ≤
        1.1703 * (x / Real.sqrt V) * (Real.log V) ^ 2 := by
      rw [hlog_xUV, hlog_VxU]
      have hsum : 0.1 * (x / Real.sqrt (q : ℝ)) + 0.39 * (x / Real.sqrt V) ≤
          0.3901 * (x / Real.sqrt V) := by
        linarith only [hdiv_sqrtq]
      have hlog_sq : 0 ≤ 3 * (Real.log V) ^ 2 := by positivity
      calc (0.1 * x / Real.sqrt (q : ℝ) + 0.39 * x / Real.sqrt (x / (q : ℝ))) *
            Real.log V * (3 * Real.log V)
          = (0.1 * (x / Real.sqrt (q : ℝ)) + 0.39 * (x / Real.sqrt V)) * (3 * (Real.log V) ^ 2) := by
            dsimp [V]; ring
        _ ≤ (0.3901 * (x / Real.sqrt V)) * (3 * (Real.log V) ^ 2) :=
            mul_le_mul_of_nonneg_right hsum hlog_sq
        _ = 1.1703 * (x / Real.sqrt V) * (Real.log V) ^ 2 := by ring
    have hT4 : (0.55 * x / Real.sqrt U + 0.78 * x / Real.sqrt V) * Real.log (x / U) ≤
        2.66 * (x / Real.sqrt V) * Real.log V := by
      rw [hlog_xU]
      have hsum : 0.55 * x / Real.sqrt U + 0.78 * x / Real.sqrt V ≤
          1.33 * (x / Real.sqrt V) := by
        have hrew : 0.55 * x / Real.sqrt U + 0.78 * x / Real.sqrt V =
            0.55 * (x / Real.sqrt U) + 0.78 * (x / Real.sqrt V) := by ring
        rw [hrew]
        linarith only [hdiv_sqrtU]
      have h2log_nn : 0 ≤ 2 * Real.log V := by positivity
      calc (0.55 * x / Real.sqrt U + 0.78 * x / Real.sqrt V) * (2 * Real.log V)
          ≤ (1.33 * (x / Real.sqrt V)) * (2 * Real.log V) :=
            mul_le_mul_of_nonneg_right hsum h2log_nn
        _ = 2.66 * (x / Real.sqrt V) * Real.log V := by ring
    have hB1 : (1 / 10 ^ 6 : ℝ) * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) +
        3.115 * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) +
        (1 / 1000 : ℝ) * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) ≤
        3.12 * (x / (x / (q : ℝ))) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) := by
      rw [hdiv_cancel]
      have hnn : 0 ≤ (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) := by positivity
      calc (1 / 10 ^ 6 : ℝ) * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) +
            3.115 * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) +
            (1 / 1000 : ℝ) * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8)
          = (1 / 10 ^ 6 + 3.115 + 1 / 1000 : ℝ) *
              ((q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8)) := by ring
        _ ≤ 3.12 * ((q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = 3.12 * (q : ℝ) * Real.log (2 * x) * (Real.log (q : ℝ) + 8) := by ring
    have hB2 : 1.1703 * (x / Real.sqrt V) * (Real.log V) ^ 2 +
        2.66 * (x / Real.sqrt V) * Real.log V ≤
        1.19 * (x / Real.sqrt V) * Real.log V * (Real.log V + 2.3) := by
      have h1 : 0 ≤ (x / Real.sqrt V) * (Real.log V) ^ 2 := by positivity
      have h2 : 0 ≤ (x / Real.sqrt V) * Real.log V := by positivity
      have ha : 1.1703 * ((x / Real.sqrt V) * (Real.log V) ^ 2) ≤
          1.19 * ((x / Real.sqrt V) * (Real.log V) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) h1
      have hb : 2.66 * ((x / Real.sqrt V) * Real.log V) ≤
          (1.19 * 2.3) * ((x / Real.sqrt V) * Real.log V) :=
        mul_le_mul_of_nonneg_right (by norm_num) h2
      linarith only [ha, hb]
    have hm51' : ‖smoothedExpSum eta0 2 x α‖ ≤
        0.5 * (x / (q : ℝ)) * Real.log x * Real.log (2 * U * V / (q : ℝ) + 4) +
        0.89 * (U * V + (5 / 2 : ℝ) * (q : ℝ)) * (8 + Real.log (q : ℝ)) * Real.log (2 * x) +
        (0.1 * x / Real.sqrt (q : ℝ) + 0.39 * x / Real.sqrt (x / (q : ℝ))) *
          Real.log (x / (U * V)) * Real.log (V * x / U) +
        (0.55 * x / Real.sqrt U + 0.78 * x / Real.sqrt V) * Real.log (x / U) :=
      hm51
    dsimp only [V] at hB2 hT3 hT4
    linarith only [hq0_to_2, hm51', hT1, hT2, hTmod, hT3, hT4, hB1, hB2]
