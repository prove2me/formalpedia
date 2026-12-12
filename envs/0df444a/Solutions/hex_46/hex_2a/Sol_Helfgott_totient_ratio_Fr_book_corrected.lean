-- Prove2me | solution 1 for Helfgott.totient_ratio_Fr_book_corrected
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T02:23:12.257228+00:00
-- url     : https://prove2.me/submissions/5a6e411a-fc4f-4c0c-ae31-6234cdf412db

import Mathlib
import Definitions.hex_b4.hex_3f.Def_TaoFivePrimes_totient_cert_tables
import Definitions.hex_43.hex_b1.Def_TaoFivePrimes_theta_cert_tables
import Theorems.hex_c4.hex_19.Thm_TaoFivePrimes_tao_totient_cert_nth_prime_eq
import Theorems.hex_ad.hex_9b.Thm_TaoFivePrimes_tao_totient_cert_ptab_mem
import Theorems.hex_88.hex_69.Thm_TaoFivePrimes_tao_totient_cert_primorial_nth
import Theorems.hex_b0.hex_58.Thm_TaoFivePrimes_tao_totient_cert_loglog_table
import Theorems.hex_26.hex_39.Thm_TaoFivePrimes_tao_totient_cert_h_check
import Theorems.hex_bf.hex_d7.Thm_TaoFivePrimes_theta_cert_clbZ_le_log
import Theorems.hex_6c.hex_9a.Thm_TaoFivePrimes_rosser_schoenfeld_totient_lemma14
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
open Finset Real
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

namespace TaoFivePrimes

lemma t3b_prod_ptab_Pnum (m : ℕ) (hm1 : 1 ≤ m) (hm65 : m ≤ 65) :
    (∏ i ∈ Finset.range m, ptab i) = Pnum m := by
  interval_cases m <;> decide

lemma t3b_prod_ptab_sub_1_Pden (m : ℕ) (hm1 : 1 ≤ m) (hm65 : m ≤ 65) :
    (∏ i ∈ Finset.range m, (ptab i - 1)) = Pden m := by
  interval_cases m <;> decide

lemma t3b_prod_Q_eq_Qpt (m : ℕ) (hm1 : 1 ≤ m) (hm65 : m ≤ 65) :
    (∏ i ∈ Finset.range m, (Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1))
      = (Qpt m : ℝ) := by
  have hcast : ∀ i ∈ Finset.range m, (Nat.nth Nat.Prime i : ℝ) = (ptab i : ℝ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [tao_totient_cert_nth_prime_eq i (by omega : i < 66)]
  rw [show (∏ i ∈ Finset.range m, (Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1))
        = ∏ i ∈ Finset.range m, (ptab i : ℝ) / ((ptab i : ℝ) - 1) by
      exact Finset.prod_congr rfl (fun i hi => by rw [hcast i hi])]
  have hsub : ∀ i ∈ Finset.range m, (ptab i : ℝ) - 1 = ((ptab i - 1 : ℕ) : ℝ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : 1 ≤ ptab i := by
      rw [← tao_totient_cert_nth_prime_eq i (by omega : i < 66)]
      exact (Nat.prime_nth_prime i).one_lt.le
    simpa using (Nat.cast_sub h1).symm
  rw [show (∏ i ∈ Finset.range m, (ptab i : ℝ) / ((ptab i : ℝ) - 1))
        = ∏ i ∈ Finset.range m, (ptab i : ℝ) / (((ptab i - 1 : ℕ) : ℝ)) by
      exact Finset.prod_congr rfl (fun i hi => by rw [hsub i hi])]
  rw [Finset.prod_div_distrib]
  rw [← Nat.cast_prod, ← Nat.cast_prod]
  rw [t3b_prod_ptab_Pnum m hm1 hm65, t3b_prod_ptab_sub_1_Pden m hm1 hm65]
  simp [Qpt]

lemma t3b_Snum_le_log (k : ℕ) (hk : k ≤ 65) :
    (Snum (k+1) : ℝ)/10^4 ≤ Real.log (primorial (Nat.nth Nat.Prime k) : ℝ) := by
  rw [tao_totient_cert_primorial_nth k]
  have hprod : (∏ i ∈ Finset.range (k+1), Nat.nth Nat.Prime i)
      = ∏ i ∈ Finset.range (k+1), ptab i :=
    Finset.prod_congr rfl (fun i hi => by
      rw [Finset.mem_range] at hi
      exact tao_totient_cert_nth_prime_eq i (by omega : i < 66))
  rw [hprod, Nat.cast_prod]
  rw [Real.log_prod (fun i hi => by
    rw [Finset.mem_range] at hi
    have hp : 0 < ptab i := by
      rw [← tao_totient_cert_nth_prime_eq i (by omega : i < 66)]
      exact (Nat.prime_nth_prime i).pos
    exact_mod_cast hp.ne')]
  simp only [Snum]
  rw [Nat.cast_sum]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 10^4)]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  exact theta_cert_clbZ_le_log (ptab i) (tao_totient_cert_ptab_mem i (by omega : i < 66))

/-- `log 2 ≤ 0.69314718056`（收敛级数部分和）。 -/
lemma t3b_log2_le : Real.log 2 ≤ (0.69314718056 : ℝ) := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
  have hx0 : (0 : ℝ) ≤ 0.69314718056 := by norm_num
  have hs := Real.sum_le_exp_of_nonneg hx0 14
  have hcalc : (2 : ℝ) ≤
      ∑ n ∈ Finset.range 14, (0.69314718056 : ℝ) ^ n / (Nat.factorial n : ℝ) := by
    norm_num [Finset.sum_range_succ]
  exact le_trans hcalc hs

/-- `log 1.25 ≤ 0.223143551315`（收敛级数部分和）。 -/
lemma t3b_log125_le : Real.log 1.25 ≤ (0.223143551315 : ℝ) := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
  have hx0 : (0 : ℝ) ≤ 0.223143551315 := by norm_num
  have hs := Real.sum_le_exp_of_nonneg hx0 10
  have hcalc : (1.25 : ℝ) ≤
      ∑ n ∈ Finset.range 10, (0.223143551315 : ℝ) ^ n / (Nat.factorial n : ℝ) := by
    norm_num [Finset.sum_range_succ]
  exact le_trans hcalc hs

/-- `log 10 ≤ 2.3025850931`，走 `log 10 = 3 log 2 + log 1.25`。 -/
lemma t3b_log10_le : Real.log 10 ≤ (2.3025850931 : ℝ) := by
  have h1 : Real.log 2 ≤ (0.69314718056 : ℝ) := t3b_log2_le
  have h2 : Real.log 1.25 ≤ (0.223143551315 : ℝ) := t3b_log125_le
  have heq : Real.log 10 = 3 * Real.log 2 + Real.log 1.25 := by
    have h : Real.log 10 = Real.log (8 * 1.25) := by
      rw [show (10 : ℝ) = 8 * 1.25 by norm_num]
    rw [h, Real.log_mul (by norm_num) (by norm_num)]
    rw [show Real.log (8 : ℝ) = 3 * Real.log 2 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      ring]
  rw [heq]
  have h3 : 3 * (0.69314718056 : ℝ) + 0.223143551315 = 2.302585092995 := by norm_num
  have h4 : (2.302585092995 : ℝ) ≤ 2.3025850931 := by norm_num
  linarith

lemma t3b_primorial_65 : primorial (Nat.nth Nat.Prime 65) = Pnum 66 := by
  rw [tao_totient_cert_primorial_nth 65]
  rw [show (∏ i ∈ Finset.range (65+1), Nat.nth Nat.Prime i)
      = ∏ i ∈ Finset.range (65+1), ptab i from
    Finset.prod_congr rfl (fun i hi => by
      rw [Finset.mem_range] at hi
      exact tao_totient_cert_nth_prime_eq i (by omega : i < 66))]
  decide

lemma t3b_exp294 : Real.exp 294 < (Pnum 66 : ℝ) := by
  have hlog : (294:ℝ) < Real.log (Pnum 66 : ℝ) := by
    have hSl := t3b_Snum_le_log 65 (by norm_num)
    rw [t3b_primorial_65] at hSl
    have hnum : (294:ℝ) < (Snum 66 : ℝ)/10^4 := by
      have h : 2940000 < Snum 66 := by decide
      have h' : (2940000:ℝ) < (Snum 66 : ℝ) := by exact_mod_cast h
      rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 10^4)]
      linarith
    linarith
  calc Real.exp 294 < Real.exp (Real.log (Pnum 66 : ℝ)) := Real.exp_lt_exp.mpr hlog
    _ = (Pnum 66 : ℝ) := Real.exp_log (by exact_mod_cast (by decide : 0 < Pnum 66))

/-- `178107237/10^8 ≤ exp(γ₀)`，γ₀ 为 34 位向下截断。这是唯一的新数值输入。 -/
lemma t3b_exp_g0_ge : (178107237 / 10 ^ 8 : ℝ) ≤
    Real.exp (0.5772156649015328606065120900824024 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ 0.5772156649015328606065120900824024 := by norm_num
  have hs := Real.sum_le_exp_of_nonneg hx0 12
  have hcalc : (178107237 / 10 ^ 8 : ℝ) ≤
      ∑ n ∈ Finset.range 12,
        (0.5772156649015328606065120900824024 : ℝ) ^ n / (Nat.factorial n : ℝ) := by
    norm_num [Finset.sum_range_succ]
  exact le_trans hcalc hs

lemma t3b_mono (A c s t : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hs : 3/2 ≤ s) (ht : 3/2 ≤ t) (hst : s ≤ t) (hAst : c ≤ A*(s*t)) :
    A*s + c/s ≤ A*t + c/t := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have h : A*t + c/t - (A*s + c/s) = (t - s) * (A*s*t - c) / (s*t) := by
    field_simp
    ring
  have h0 : 0 ≤ A*t + c/t - (A*s + c/s) := by
    rw [h]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

lemma t3b_amgm (A c t : ℝ) (hA : 0 < A) (hc : 0 < c) (ht : 0 < t) :
    2 * Real.sqrt (A*c) ≤ A*t + c/t := by
  have hsq : 4*(A*c) ≤ (A*t + c/t)^2 := by
    have h : (A*t + c/t)^2 = 4*(A*c) + (A*t - c/t)^2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (A*t - c/t)]
  calc 2 * Real.sqrt (A*c) = Real.sqrt (4*(A*c)) := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
        rw [show Real.sqrt (4:ℝ) = 2 by
          rw [show (4:ℝ) = 2^2 by norm_num]
          exact Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt ((A*t + c/t)^2) := Real.sqrt_le_sqrt hsq
    _ = A*t + c/t := Real.sqrt_sq (by positivity)

/-- **有限核验，γ₀ 版**：`3 ≤ n < e^294` 时 `n/φ(n) < e^{γ₀} log log n + 2.50637/log log n`。
直接改造平台 `finite_verification` 的数值链，把系数 `A = 178107237/10^8` 换成 `exp(γ₀)`。 -/
theorem finver_g0 (n : ℕ) (hn : 3 ≤ n)
    (hfin : (n : ℝ) < Real.exp 294) :
    (n : ℝ) / Nat.totient n <
      Real.exp (0.5772156649015328606065120900824024 : ℝ) * Real.log (Real.log (n : ℝ)) +
        2.50637 / Real.log (Real.log (n : ℝ)) := by
  have hex : ∃ j, n < primorial (Nat.nth Nat.Prime j) :=
    ⟨65, by
      rw [t3b_primorial_65]
      exact_mod_cast lt_trans hfin t3b_exp294⟩
  let m := Nat.find hex
  have hm : n < primorial (Nat.nth Nat.Prime m) := Nat.find_spec hex
  have hmin : ∀ j, j < m → ¬ n < primorial (Nat.nth Nat.Prime j) :=
    fun j hj => Nat.find_min hex hj
  have h1m : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0] at hm
    have hpr2 : primorial (Nat.nth Nat.Prime 0) = 2 := by
      rw [tao_totient_cert_nth_prime_eq 0 (by norm_num)]
      decide
    rw [hpr2] at hm
    omega
  have hm65 : m ≤ 65 := by
    by_contra h
    have h65 : 65 < m := by omega
    have hcon := hmin 65 h65
    rw [t3b_primorial_65] at hcon
    have hlt : n < Pnum 66 := by exact_mod_cast lt_trans hfin t3b_exp294
    omega
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hQ : (n : ℝ) / Nat.totient n ≤ (Qpt m : ℝ) := by
    have hexp_m : (n : ℝ) < Real.exp (Chebyshev.theta (Nat.nth Nat.Prime m)) := by
      have heq : Real.exp (Chebyshev.theta (Nat.nth Nat.Prime m))
          = ((primorial (Nat.nth Nat.Prime m) : ℕ) : ℝ) := by
        rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
        exact Real.exp_log (by exact_mod_cast (primorial_pos _))
      rw [heq]
      exact_mod_cast hm
    have h14 := rosser_schoenfeld_totient_lemma14 n m (by omega) h1m hexp_m
    rwa [t3b_prod_Q_eq_Qpt m h1m (by omega : m ≤ 65)] at h14
  set L : ℝ := Real.log (Real.log (n : ℝ)) with hL
  by_cases hm3 : m ≤ 3
  · have hQ' : (Qpt m : ℝ) ≤ 15/4 := by interval_cases m <;> norm_num [Qpt, Pnum, Pden]
    have hLpos : 0 < L := by
      rw [hL]
      apply Real.log_pos
      have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
      have hlog3 : Real.log 3 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) h3
      have h1 : (1:ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)]
        linarith [Real.exp_one_lt_d9]
      linarith
    have hlt : (15/4:ℝ) < 2 * Real.sqrt ((178107237/10^8)*(250637/10^5)) := by
      rw [show (2:ℝ) * Real.sqrt ((178107237/10^8)*(250637/10^5))
          = Real.sqrt (4*((178107237/10^8)*(250637/10^5))) by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
        rw [show Real.sqrt (4:ℝ) = 2 by
          rw [show (4:ℝ) = 2^2 by norm_num]
          exact Real.sqrt_sq (by norm_num)]]
      rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 15/4)]
      norm_num
    have h1 : (Qpt m : ℝ) < 2 * Real.sqrt ((178107237/10^8)*(250637/10^5)) :=
      lt_of_le_of_lt hQ' hlt
    have h2 : 2 * Real.sqrt ((178107237/10^8)*(250637/10^5))
        ≤ (178107237/10^8) * L + (250637/10^5)/L :=
      t3b_amgm (178107237/10^8) (250637/10^5) L (by norm_num) (by norm_num) hLpos
    have h3 : (178107237/10^8) * L + (250637/10^5)/L
        ≤ Real.exp (0.5772156649015328606065120900824024 : ℝ) * L + 2.50637/L := by
      have h1' : (178107237/10^8) * L ≤
          Real.exp (0.5772156649015328606065120900824024 : ℝ) * L :=
        mul_le_mul t3b_exp_g0_ge le_rfl (le_of_lt hLpos)
          (le_trans (by norm_num : (0:ℝ) ≤ 178107237/10^8) t3b_exp_g0_ge)
      have h2' : (250637/10^5)/L = 2.50637/L := by norm_num
      linarith
    exact lt_of_le_of_lt hQ (by linarith)
  · push_neg at hm3
    have hm4 : 4 ≤ m := by omega
    have hT2 := tao_totient_cert_loglog_table (m-1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.sub_add_cancel h1m] at hT2
    have hLlo : (rll m : ℝ) ≤ L := by
      have hp1 : primorial (Nat.nth Nat.Prime (m-1)) ≤ n := by
        have h := hmin (m-1) (by omega : m-1 < m)
        omega
      have hcast : ((primorial (Nat.nth Nat.Prime (m-1)) : ℕ) : ℝ) ≤ (n:ℝ) := by
        exact_mod_cast hp1
      have hlog1 : Real.log ((primorial (Nat.nth Nat.Prime (m-1)) : ℕ) : ℝ)
          ≤ Real.log (n:ℝ) :=
        Real.log_le_log (by exact_mod_cast (primorial_pos _)) hcast
      have hP2 : (1:ℝ) < ((primorial (Nat.nth Nat.Prime (m-1)) : ℕ) : ℝ) := by
        have hp2 : 2 ≤ Nat.nth Nat.Prime (m-1) := (Nat.prime_nth_prime (m-1)).two_le
        have hmono := primorial_mono hp2
        have hpr2 : primorial 2 = 2 := by decide
        have : 2 ≤ primorial (Nat.nth Nat.Prime (m-1)) := by omega
        exact_mod_cast (by omega : 1 < primorial (Nat.nth Nat.Prime (m-1)))
      have hlog2 : Real.log (Real.log ((primorial (Nat.nth Nat.Prime (m-1)) : ℕ) : ℝ))
          ≤ Real.log (Real.log (n:ℝ)) :=
        Real.log_le_log (Real.log_pos hP2) hlog1
      rw [hL]
      exact hT2.trans hlog2
    have hrllm : (3/2:ℝ) ≤ (rll m : ℝ) := by
      interval_cases m <;> norm_num [rll]
    have hck : (Qpt m : ℝ) <
        (rll m : ℝ) * (178107237/10^8) + (250637/10^5)/(rll m : ℝ) := by
      have h0 := tao_totient_cert_h_check m (Finset.mem_Icc.mpr ⟨hm4, hm65⟩)
      have h0R := (Rat.cast_lt (K := ℝ)).mpr h0
      push_cast at h0R
      exact h0R
    have hmono := t3b_mono (Real.exp (0.5772156649015328606065120900824024 : ℝ)) (2.50637)
      (rll m) L
      (Real.exp_pos _) (by norm_num) hrllm (le_trans hrllm hLlo) hLlo
      (by
        have hs : (3/2:ℝ) ≤ (rll m:ℝ) := hrllm
        have ht : (3/2:ℝ) ≤ L := le_trans hrllm hLlo
        have hst : (3/2:ℝ)*(3/2) ≤ (rll m:ℝ)*L :=
          mul_le_mul hs ht (by norm_num) (by linarith)
        have h1 : (178107237/10^8) * ((3/2)*(3/2)) ≤
            Real.exp (0.5772156649015328606065120900824024 : ℝ) * ((rll m)*L) :=
          mul_le_mul t3b_exp_g0_ge hst (by norm_num)
            (le_trans (by norm_num : (0:ℝ) ≤ 178107237/10^8) t3b_exp_g0_ge)
        have h2 : (2.50637:ℝ) ≤ (178107237/10^8) * ((3/2)*(3/2)) := by norm_num
        linarith)
    have hQlt : (Qpt m : ℝ) <
        Real.exp (0.5772156649015328606065120900824024 : ℝ) * L + 2.50637/L := by
      calc (Qpt m : ℝ) <
            (rll m : ℝ) * (178107237/10^8) + (250637/10^5)/(rll m : ℝ) := hck
        _ ≤ Real.exp (0.5772156649015328606065120900824024 : ℝ) * (rll m) + 2.50637/(rll m) := by
            have h1 : (rll m : ℝ) * (178107237/10^8)
                ≤ (rll m : ℝ) * Real.exp (0.5772156649015328606065120900824024 : ℝ) :=
              mul_le_mul_of_nonneg_left t3b_exp_g0_ge (by linarith [hrllm])
            have h2 : (250637/10^5)/(rll m : ℝ) = 2.50637/(rll m : ℝ) := by norm_num
            linarith
        _ ≤ Real.exp (0.5772156649015328606065120900824024 : ℝ) * L + 2.50637/L := hmono
    exact lt_of_le_of_lt hQ hQlt

end TaoFivePrimes

open TaoFivePrimes

/-- 修正版 F_book 形式（34 位 γ，带 `r ≤ 10^127` 上界），即 `Frbook` 展开式。 -/
theorem solution (q : ℕ) (r : ℝ) (hq : 1 ≤ q) (hr : 670 ≤ r)
    (hrT : r ≤ 10 ^ 127) (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q ≤ Helfgott.Frbook r := by
  rw [Helfgott.Frbook]
  let a : ℝ := Real.exp (0.5772156649015328606065120900824024 : ℝ)
  let c : ℝ := 2.50637
  let u : ℝ := Real.log (Real.log r)
  have ha : (7 / 4 : ℝ) ≤ a := by
    have hA : (178107237/10^8 : ℝ) ≤ a := by
      dsimp [a]; exact t3b_exp_g0_ge
    norm_num at hA ⊢; linarith
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have hr0 : 0 < r := by linarith
  have hlogr1 : (1 : ℝ) < Real.log r := by
    refine (Real.lt_log_iff_exp_lt hr0).2 ?_
    exact lt_trans Real.exp_one_lt_three (by linarith)
  have hu : 0 < u := by dsimp [u]; exact Real.log_pos hlogr1
  -- `log 30 > 17/5`，用于 `q ≥ 30` 时 `u ≥ 6/5`
  have hlog30 : (17 / 5 : ℝ) < Real.log (30 : ℝ) := by
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_three_gt_d9
    have h5 := Real.log_five_gt_d9
    have hmul : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (30 : ℝ) = 2 * (3 * 5) by norm_num]
      rw [Real.log_mul (by positivity : (2 : ℝ) ≠ 0) (by positivity : (3 : ℝ) * 5 ≠ 0)]
      rw [Real.log_mul (by positivity : (3 : ℝ) ≠ 0) (by positivity : (5 : ℝ) ≠ 0)]
      ring
    rw [hmul]; nlinarith
  have hexp15 : Real.exp (6 / 5 : ℝ) < (17 / 5 : ℝ) := by
    rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, Real.exp_add]
    have h15 : Real.exp (1 / 5 : ℝ) ≤ (5 / 4 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (show 0 < (5 / 4 : ℝ) by norm_num)
      norm_num at h
      exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 5 / 4)).1 (by simpa using h)
    calc Real.exp 1 * Real.exp (1 / 5 : ℝ) < 2.7182818286 * (5 / 4 : ℝ) := by
          exact mul_lt_mul Real.exp_one_lt_d9 h15 (Real.exp_pos _) (by norm_num)
      _ < 17 / 5 := by norm_num
  have hloglog30 : (6 / 5 : ℝ) < Real.log (Real.log (30 : ℝ)) := by
    exact (Real.lt_log_iff_exp_lt (by linarith : (0 : ℝ) < Real.log (30 : ℝ))).2
      (lt_trans hexp15 hlog30)
  by_cases hq29 : q ≤ 29
  · -- 小 q：`q/φ(q) ≤ 3`，且 `3 < a·u + c/u`（因 `4ac > 9`）
    have hnat : q ≤ 3 * Nat.totient q := by interval_cases q <;> decide
    have htotpos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have hle : (q : ℝ) / Nat.totient q ≤ 3 := by
      rw [div_le_iff₀ (by exact_mod_cast htotpos)]
      exact_mod_cast hnat
    have hgt : (3 : ℝ) < a * u + c / u := by
      have hquad : 0 < a * u ^ 2 + c - u * 3 := by
        have hs : 0 ≤ a * u ^ 2 - (7 / 4 : ℝ) * u ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg u)]
        dsimp [c]
        nlinarith [hs, sq_nonneg (u - 6 / 7)]
      have hmul : 0 < (a * u + c / u - 3) * u := by
        field_simp [hu.ne']
        exact hquad
      rcases (mul_pos_iff.mp hmul) with h | h
      · linarith
      · linarith
    change (q : ℝ) / Nat.totient q ≤ a * u + c / u
    exact le_of_lt (lt_of_le_of_lt hle hgt)
  · have hq30 : 30 ≤ q := by omega
    let v : ℝ := Real.log (Real.log q)
    have hqlog30 : (17 / 5 : ℝ) < Real.log (q : ℝ) := by
      have hmono : Real.log (30 : ℝ) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (by norm_num : (0 : ℝ) < 30) (by exact_mod_cast hq30)
      exact lt_of_lt_of_le hlog30 hmono
    have hv1 : (1 : ℝ) < Real.log (q : ℝ) := by linarith
    have hvpos : 0 < v := by dsimp [v]; exact Real.log_pos hv1
    have h30r : (30 : ℝ) ≤ r := by
      have h30q : (30 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq30
      exact le_trans h30q hqr
    have hule : (6 / 5 : ℝ) ≤ u := by
      have hmono1 : Real.log (30 : ℝ) ≤ Real.log r :=
        Real.log_le_log (by norm_num : (0 : ℝ) < 30) h30r
      have hmono2 : Real.log (Real.log (30 : ℝ)) ≤ u := by
        dsimp [u]
        exact Real.log_le_log (by linarith : (0 : ℝ) < Real.log (30 : ℝ)) hmono1
      exact le_trans (le_of_lt hloglog30) hmono2
    have hvge : (6 / 5 : ℝ) ≤ v := by
      have hmono := Real.log_le_log (by linarith : (0 : ℝ) < Real.log (30 : ℝ)) (by
        change Real.log (30 : ℝ) ≤ Real.log (q : ℝ)
        exact Real.log_le_log (by norm_num : (0 : ℝ) < 30) (by exact_mod_cast hq30))
      exact le_trans (le_of_lt hloglog30) hmono
    have hvu : v ≤ u := by
      change Real.log (Real.log (q : ℝ)) ≤ Real.log (Real.log r)
      apply Real.log_le_log (by linarith : (0 : ℝ) < Real.log (q : ℝ))
      exact Real.log_le_log (by positivity) hqr
    have hav : (7 / 4 : ℝ) * (6 / 5) ≤ a * v :=
      mul_le_mul ha hvge (by norm_num) (by linarith)
    have hauv : ((7 / 4 : ℝ) * (6 / 5)) * (6 / 5) ≤ a * v * u := by
      have := mul_le_mul hav hule (by norm_num) (by positivity)
      nlinarith
    have hcoef : c ≤ a * v * u := by
      dsimp [c]
      norm_num at hauv ⊢
      nlinarith
    have hmono_mul : (a * v + c / v) * (v * u) ≤ (a * u + c / u) * (v * u) := by
      field_simp [hu.ne', hvpos.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr hcoef)]
    have hmono : a * v + c / v ≤ a * u + c / u :=
      le_of_mul_le_mul_right hmono_mul (mul_pos hvpos hu)
    -- `q ≤ r ≤ 10^127 < e^294`，可用有限核验
    have hqfin : (q : ℝ) < Real.exp 294 := by
      have h1 : (q : ℝ) ≤ (10 : ℝ) ^ 127 := le_trans hqr hrT
      have h2 : (10 : ℝ) ^ 127 < Real.exp 294 := by
        rw [← Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 10 ^ 127)]
        rw [Real.log_pow]
        push_cast
        nlinarith [t3b_log10_le]
      linarith
    have hpt := finver_g0 q (by omega : 3 ≤ q) hqfin
    change (q : ℝ) / Nat.totient q ≤ a * u + c / u
    refine le_of_lt (lt_of_lt_of_le ?_ hmono)
    simpa [a, c, v] using hpt

#print axioms solution