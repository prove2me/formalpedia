-- Prove2me | solution 1 for ThreePrimes.exists_norm_LSeries_logPow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:24:09.364819+00:00
-- url     : https://prove2.me/submissions/0d9574e3-8362-4e1e-98e2-13bf317c1d22

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Definitions.hex_fc.hex_25.Def_TP_ThreePrimes_ZetaLogSeries
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow
import Theorems.hex_15.hex_5e.Thm_ElliottHalberstam_exists_pow_log_le_sqrt
import Theorems.hex_00.hex_32.Thm_ThreePrimes_norm_logPrim_le
import Theorems.hex_ca.hex_af.Thm_ThreePrimes_norm_logPrim_succ_sub_le

section
open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

theorem norm_logPowCpow (j : ℕ) (s : ℂ) {u : ℝ} (hu : 1 ≤ u) :
    ‖logPowCpow j s u‖ = Real.log u ^ j * u ^ (-s.re) := by
  have hu0 : 0 < u := by linarith
  rw [logPowCpow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hu), Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re]

theorem sqrt_div_sq_le {x : ℝ} (hx : 1 ≤ x) :
    √(x + 1) / (x + 1) ^ 2 ≤ 2 * (1 / √x - 1 / √(x + 1)) := by
  have hx0 : 0 < x := by linarith
  set a := √x with ha
  set b := √(x + 1) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 hx0
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx0.le
  have hb2 : b ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  rw [← hb2]
  have e1 : b / (b ^ 2) ^ 2 = 1 / b ^ 3 := by field_simp
  have e2 : 2 * (1 / a - 1 / b) = 2 * (b - a) / (a * b) := by field_simp
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (b - a) * (b + a) = 1 := by nlinarith
  have h2 : 1 ≤ 2 * (b - a) * b := by nlinarith [sq_nonneg (b - a)]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg b), mul_le_mul_of_nonneg_right hab hb0.le]

theorem sum_sqrt_div_sq_le (a M : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) :
    ∑ n ∈ Ico (a + 1) (M + 1), √(n : ℝ) / (n : ℝ) ^ 2 ≤ 2 * (1 / √(a : ℝ) - 1 / √(M : ℝ)) := by
  induction M, haM using Nat.le_induction with
  | base => simp
  | succ M haM ih =>
    rw [sum_Ico_succ_top (by omega)]
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast ha.trans haM
    have h := sqrt_div_sq_le hM
    push_cast
    linarith

section Main

variable {q : ℕ} [NeZero q]

end Main

end ElliottHalberstam
end

section
open Finset LSeries Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- `(log)^j f` in closed form. -/
theorem logMul_iterate_apply (f : ℕ → ℂ) (j n : ℕ) :
    logMul^[j] f n = ((Real.log n : ℝ) : ℂ) ^ j * f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', logMul, ih, Complex.natCast_log, pow_succ]; ring

end ElliottHalberstam
end

section
open Finset Filter Topology

namespace ThreePrimes

open ElliottHalberstam

theorem term_logPow_eq (j : ℕ) (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n = logPowCpow j s n := by
  rw [LSeries.term_def, if_neg hn, logPowCpow, Complex.ofReal_natCast, Complex.cpow_neg,
    div_eq_mul_inv]

theorem LSeriesSummable_logPow (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s := by
  have h : (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) = LSeries.logMul^[j] (1 : ℕ → ℂ) := by
    funext n; rw [logMul_iterate_apply]; simp
  rw [h]
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  rw [LSeries.absicssaOfAbsConv_logPowMul, LSeries.abscissaOfAbsConv_one]
  exact_mod_cast hs

end ThreePrimes
end

open Finset Filter Topology
open ThreePrimes
open ElliottHalberstam
set_option maxHeartbeats 1000000 in
theorem solution (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 1 < s.re → 1 ≤ |s.im| →
      ‖LSeries (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ C * (1 + Real.log ‖s‖) ^ (j + 1) := by
  obtain ⟨K, hK1, hK⟩ := exists_pow_log_le_sqrt j
  set A0 : ℝ := 4 * K ^ 2 * (j + 1) ^ 2 + 1 with hA0
  have hA01 : 1 ≤ A0 := by rw [hA0]; nlinarith [sq_nonneg (K * (j + 1))]
  set c0 : ℝ := Real.log (2 * A0) + 2 with hc0
  have hc01 : 1 ≤ c0 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * A0 by linarith); rw [hc0]; linarith
  set C : ℝ := c0 ^ j * (2 * c0) + (j + 1).factorial * (2 * c0) ^ j + 1 with hC
  refine ⟨C, by positivity, fun s hs hsim ↦ ?_⟩
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hsim
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hs1n : 1 ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero] at this; linarith
  set Λs : ℝ := 1 + Real.log ‖s‖ with hΛs
  have hΛs1 : 1 ≤ Λs := by have := Real.log_nonneg hsn; rw [hΛs]; linarith
  -- the cut-off
  set N : ℕ := ⌈(2 * K * (j + ‖s‖)) ^ 2⌉₊ with hN
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hNle : (2 * K * (j + ‖s‖)) ^ 2 ≤ N := Nat.le_ceil _
  have hNlt : (N : ℝ) < (2 * K * (j + ‖s‖)) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2K : 1 ≤ 2 * K * (j + ‖s‖) := by nlinarith
  have hN1' : (1 : ℝ) ≤ N := by nlinarith
  have hN1 : 1 ≤ N := by exact_mod_cast hN1'
  have hsqrtN : 2 * K * (j + ‖s‖) ≤ √(N : ℝ) := Real.le_sqrt_of_sq_le hNle
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  -- `log (N + 1) ≤ c0 Λs`
  have hNA : (N : ℝ) + 1 ≤ 2 * A0 * ‖s‖ ^ 2 := by
    have h1 : (j : ℝ) + ‖s‖ ≤ (j + 1) * ‖s‖ := by nlinarith
    have h2 : (2 * K * (j + ‖s‖)) ^ 2 ≤ 4 * K ^ 2 * (j + 1) ^ 2 * ‖s‖ ^ 2 := by
      have : 0 ≤ (j : ℝ) + ‖s‖ := by linarith
      calc (2 * K * (j + ‖s‖)) ^ 2 = 4 * K ^ 2 * ((j : ℝ) + ‖s‖) ^ 2 := by ring
        _ ≤ 4 * K ^ 2 * ((j + 1) * ‖s‖) ^ 2 := by gcongr
        _ = 4 * K ^ 2 * (j + 1) ^ 2 * ‖s‖ ^ 2 := by ring
    have h3 : (1 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
    rw [hA0]; nlinarith
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ c0 * Λs := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * A0 * ‖s‖ ^ 2) :=
      Real.log_le_log (by linarith) hNA
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have hl0 : 0 ≤ Real.log ‖s‖ := Real.log_nonneg hsn
    have : Real.log (2 * A0) + 2 * Real.log ‖s‖ ≤ c0 * Λs := by
      rw [hc0, hΛs]; nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * A0 by linarith)]
    push_cast at h1; linarith
  have hlogN : Real.log N ≤ c0 * Λs :=
    (Real.log_le_log (by linarith) (by linarith)).trans hlogN1
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1'
  -- the bound for the partial sums
  have hterm : ∀ n : ℕ, n ≠ 0 →
      LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n = logPowCpow j s n :=
    fun n hn ↦ term_logPow_eq j s hn
  set B : ℝ := Real.log N ^ j * (1 + Real.log N) +
    (j + 1).factorial * (1 + Real.log ((N : ℝ) + 1)) ^ j + 1 with hB
  set E : ℕ → ℝ := fun M ↦ (j + 1).factorial * (1 + Real.log M) ^ j * (M : ℝ) ^ (1 - s.re)
    with hE
  have hhead : ∑ n ∈ range (N + 1), ‖LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n‖
      ≤ Real.log N ^ j * (1 + Real.log N) := by
    rw [sum_range_succ', LSeries.term_zero, norm_zero, add_zero]
    calc ∑ i ∈ range N, ‖LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s (i + 1)‖
        ≤ ∑ i ∈ range N, Real.log N ^ j * ((i : ℝ) + 1)⁻¹ := by
          refine sum_le_sum fun i hi ↦ ?_
          have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by
            have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
          rw [hterm _ (Nat.succ_ne_zero i), norm_logPowCpow j s (by push_cast; linarith)]
          have hiN : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (mem_range.1 hi)
          push_cast at hiN ⊢
          have hl0 : 0 ≤ Real.log ((i : ℝ) + 1) := Real.log_nonneg hi1
          refine mul_le_mul (pow_le_pow_left₀ hl0 (Real.log_le_log (by linarith) hiN) j) ?_
            (by positivity) (by positivity)
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)
      _ = Real.log N ^ j * (harmonic N : ℝ) := by
          rw [← mul_sum]; congr 1; simp [harmonic]
      _ ≤ Real.log N ^ j * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
  have hpart : ∀ M, N + 1 ≤ M →
      ‖∑ n ∈ range M, LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n‖ ≤ B + E M := by
    intro M hM
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (N + 1)) hM]
    have h1 : ‖∑ n ∈ Ico 0 (N + 1), LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n‖
        ≤ Real.log N ^ j * (1 + Real.log N) := by
      rw [← range_eq_Ico]; exact (norm_sum_le _ _).trans hhead
    have hcongr : ∑ n ∈ Ico (N + 1) M, LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n
        = ∑ n ∈ Ico (N + 1) M, logPowCpow j s n :=
      sum_congr rfl fun n hn ↦ hterm n (by have := (mem_Ico.1 hn).1; omega)
    rw [hcongr]
    have e : ∑ n ∈ Ico (N + 1) M, logPowCpow j s n
        = logPrim s j M - logPrim s j (N + 1 : ℕ)
          - ∑ n ∈ Ico (N + 1) M, (logPrim s j ((n : ℝ) + 1) - logPrim s j n - logPowCpow j s n) := by
      have := sum_Ico_sub (fun n : ℕ ↦ logPrim s j n) hM
      simp only [Nat.cast_add, Nat.cast_one] at this
      rw [sum_sub_distrib, this]
      push_cast; ring
    rw [e]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have h2 : ‖logPrim s j M‖ ≤ E M := norm_logPrim_le hs.le hs1n j hM1
    have h3 : ‖logPrim s j (N + 1 : ℕ)‖ ≤ (j + 1).factorial * (1 + Real.log ((N : ℝ) + 1)) ^ j := by
      have h := norm_logPrim_le hs.le hs1n j (u := ((N + 1 : ℕ) : ℝ)) (by push_cast; linarith)
      have hp : ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by push_cast; linarith) (by linarith)
      push_cast at h hp ⊢
      have h0 : 0 ≤ ((j + 1).factorial : ℝ) * (1 + Real.log ((N : ℝ) + 1)) ^ j := by
        have : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
        positivity
      exact h.trans (by nlinarith)
    have h4 : ‖∑ n ∈ Ico (N + 1) M,
        (logPrim s j ((n : ℝ) + 1) - logPrim s j n - logPowCpow j s n)‖ ≤ 1 := by
      calc _ ≤ ∑ n ∈ Ico (N + 1) M, (j + ‖s‖) * (K * (√(n : ℝ) / (n : ℝ) ^ 2)) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
            have hn1 : 1 ≤ n := by have := (mem_Ico.1 hn).1; omega
            have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            refine (norm_logPrim_succ_sub_le hs.le hs1 j hn1).trans ?_
            have := hK n hn1'
            rw [mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right this (by positivity)
        _ = (j + ‖s‖) * K * ∑ n ∈ Ico (N + 1) M, √(n : ℝ) / (n : ℝ) ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun n _ ↦ ?_; ring
        _ ≤ (j + ‖s‖) * K * (2 / √(N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h5 : ∑ n ∈ Ico (N + 1) M, √(n : ℝ) / (n : ℝ) ^ 2 ≤
                ∑ n ∈ Ico (N + 1) (M + 1), √(n : ℝ) / (n : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (Nat.le_succ M))
                (fun _ _ _ ↦ by positivity)
            have := sum_sqrt_div_sq_le N M hN1 (by omega)
            have h6 : 0 ≤ 1 / √(M : ℝ) := by positivity
            rw [div_eq_mul_one_div]; linarith
        _ ≤ 1 := by
            rw [← mul_div_assoc, div_le_iff₀ hsN]; linarith
    calc _ ≤ ‖∑ n ∈ Ico 0 (N + 1), LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n‖ +
          (‖logPrim s j M‖ + ‖logPrim s j (N + 1 : ℕ)‖ + 1) := by
          refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
          refine (norm_sub_le _ _).trans ?_
          refine add_le_add ((norm_sub_le _ _)) h4
      _ ≤ Real.log N ^ j * (1 + Real.log N) +
          (E M + (j + 1).factorial * (1 + Real.log ((N : ℝ) + 1)) ^ j + 1) := by
          gcongr
      _ = B + E M := by rw [hB]; ring
  -- `E M → 0`
  have hEt : Tendsto E atTop (𝓝 0) := by
    set δ : ℝ := (s.re - 1) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop (y := s.re - 1) (by linarith)).comp
          tendsto_natCast_atTop_atTop
        refine this.congr fun M ↦ ?_
        simp only [Function.comp_apply, neg_sub]
      simpa [hE] using this
    obtain ⟨K', hK', hK'b⟩ := exists_polylog_le_rpow (B := (j : ℝ)) (δ := δ)
      (by exact_mod_cast hj) hδ0
    have hg : Tendsto (fun M : ℕ ↦ (j + 1).factorial * K' * (M : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop).const_mul
        ((j + 1).factorial * K')
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun M ↦ ?_) ?_ hg
    · simp only [hE]
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM; simp
        positivity
      · have : 0 ≤ Real.log M := Real.log_natCast_nonneg M
        positivity
    · filter_upwards [eventually_ge_atTop 1] with M hM
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have h1 := hK'b M hM1
      rw [Real.rpow_natCast] at h1
      have h2 : (1 + Real.log M) ^ j ≤ (2 + Real.log M) ^ j :=
        pow_le_pow_left₀ (by have := Real.log_nonneg hM1; linarith) (by linarith) j
      simp only [hE]
      have h3 : (M : ℝ) ^ δ * (M : ℝ) ^ (1 - s.re) = (M : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; rw [hδ]; ring
      have hp : 0 ≤ (M : ℝ) ^ (1 - s.re) := Real.rpow_nonneg (by linarith) _
      calc ((j + 1).factorial : ℝ) * (1 + Real.log M) ^ j * (M : ℝ) ^ (1 - s.re)
          ≤ (j + 1).factorial * (K' * (M : ℝ) ^ δ) * (M : ℝ) ^ (1 - s.re) := by
            gcongr; exact h2.trans h1
        _ = (j + 1).factorial * K' * ((M : ℝ) ^ δ * (M : ℝ) ^ (1 - s.re)) := by ring
        _ = (j + 1).factorial * K' * (M : ℝ) ^ (-δ) := by rw [h3]
  -- pass to the limit
  have hsum := (LSeriesSummable_logPow j hs).hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun M ↦ ‖∑ n ∈ range M,
      LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n‖ - E M) atTop
      (𝓝 (‖LSeries (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s‖ - 0)) :=
    hsum.norm.sub hEt
  have hLB : ‖LSeries (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ B := by
    have := le_of_tendsto (b := B) hlim (by
      filter_upwards [eventually_ge_atTop (N + 1)] with M hM
      have := hpart M hM; linarith)
    simpa using this
  refine hLB.trans ?_
  -- `B ≤ C Λs^{j+1}`
  have hΛpow : Λs ^ j ≤ Λs ^ (j + 1) := pow_le_pow_right₀ hΛs1 (by omega)
  have b1 : Real.log N ^ j * (1 + Real.log N) ≤ c0 ^ j * (2 * c0) * Λs ^ (j + 1) := by
    have h1 : Real.log N ^ j ≤ (c0 * Λs) ^ j := pow_le_pow_left₀ hlogN0 hlogN j
    have h2 : 1 + Real.log N ≤ 2 * c0 * Λs := by nlinarith
    calc Real.log N ^ j * (1 + Real.log N) ≤ (c0 * Λs) ^ j * (2 * c0 * Λs) :=
          mul_le_mul h1 h2 (by linarith) (by positivity)
      _ = c0 ^ j * (2 * c0) * Λs ^ (j + 1) := by ring_nf
  have b2 : ((j + 1).factorial : ℝ) * (1 + Real.log ((N : ℝ) + 1)) ^ j ≤
      (j + 1).factorial * (2 * c0) ^ j * Λs ^ (j + 1) := by
    have hl0 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    have h1 : (1 + Real.log ((N : ℝ) + 1)) ^ j ≤ (2 * c0 * Λs) ^ j :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) j
    calc ((j + 1).factorial : ℝ) * (1 + Real.log ((N : ℝ) + 1)) ^ j
        ≤ (j + 1).factorial * (2 * c0 * Λs) ^ j := by gcongr
      _ = (j + 1).factorial * (2 * c0) ^ j * Λs ^ j := by ring_nf
      _ ≤ (j + 1).factorial * (2 * c0) ^ j * Λs ^ (j + 1) := by gcongr
  have b3 : (1 : ℝ) ≤ Λs ^ (j + 1) := one_le_pow₀ hΛs1
  rw [hB, hC]
  nlinarith
