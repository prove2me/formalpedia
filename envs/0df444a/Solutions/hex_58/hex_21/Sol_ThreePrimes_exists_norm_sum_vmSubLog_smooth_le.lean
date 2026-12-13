-- Prove2me | solution 1 for ThreePrimes.exists_norm_sum_vmSubLog_smooth_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:28:34.342843+00:00
-- url     : https://prove2.me/submissions/0bbf5d4b-0588-4e8a-ac6e-0830dd326b25

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow
import Theorems.hex_92.hex_2a.Thm_ElliottHalberstam_norm_perronKernel_le
import Theorems.hex_f3.hex_11.Thm_ElliottHalberstam_norm_sum_smooth_le_of_LSeries_bound
import Theorems.hex_ea.hex_4a.Thm_ElliottHalberstam_LSeriesSummable_vmLog
import Theorems.hex_ee.hex_bd.Thm_ThreePrimes_exists_norm_LSeries_vmSubLog_le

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
open Finset MeasureTheory

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- `|c + 2πiξ| ≤ 8 (1 + |ξ|)` for `0 ≤ c ≤ 2`. -/
theorem norm_add_mul_I_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 2) (ξ : ℝ) :
    ‖(c : ℂ) + 2 * Real.pi * ξ * Complex.I‖ ≤ 8 * (1 + |ξ|) := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Complex.norm_ofNat, abs_of_pos Real.pi_pos, mul_one]
  have hπ := Real.pi_lt_four
  have := abs_nonneg ξ
  nlinarith

end ElliottHalberstam
end

section
open Finset Filter Topology

namespace ThreePrimes

open ElliottHalberstam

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

section
open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

open ElliottHalberstam

theorem one_char_apply (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton _)

theorem LSeriesSummable_vmLog_one (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s := by
  refine (LSeriesSummable_congr s fun {n} _ ↦ ?_).1 (LSeriesSummable_vmLog k (1 : DirichletCharacter ℂ 1) hs)
  rw [vmLog, one_char_apply, one_mul]

theorem LSeriesSummable_vmSubLog (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (vmSubLog k) s := by
  have h := (LSeriesSummable_vmLog_one k hs).sub (LSeriesSummable_logPow k hs)
  refine (LSeriesSummable_congr s fun {n} _ ↦ ?_).1 h
  simp only [Pi.sub_apply, vmSubLog]; ring

end ThreePrimes
end

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam
set_option maxHeartbeats 1000000 in
theorem solution (k : ℕ) :
    ∃ C > (0 : ℝ), ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmSubLog k n * ((1 - n / y : ℝ) : ℂ)‖
        ≤ C * y * (Real.log y ^ (7 / 8 : ℝ)) ^ (k + 1) := by
  obtain ⟨M, hM, hD⟩ := exists_norm_LSeries_vmSubLog_le k
  set η : ℝ := 1 / 2 with hη
  have hη0 : 0 < η := by norm_num
  obtain ⟨K₁, hK₁, hpoly⟩ := exists_polylog_le_rpow (B := ((3 * (k + 1) : ℕ) : ℝ)) (δ := η)
    (by exact_mod_cast (by omega : 0 < 3 * (k + 1))) hη0
  have hI : Integrable fun ξ : ℝ ↦ (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) :=
    integrable_one_add_norm (E := ℝ) (r := 3 / 2) (by simp; norm_num)
  set I₀ : ℝ := ∫ ξ : ℝ, (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) with hI₀
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun ξ ↦ by positivity
  set M₁ : ℝ := M * K₁ * (k + 9) with hM₁
  have hM₁0 : 0 < M₁ := by rw [hM₁]; positivity
  refine ⟨4 * Real.exp 1 * M₁ * I₀ + 1, by positivity, Real.exp 1, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := (Real.exp_pos _).trans_le hy
  set L : ℝ := Real.log y with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hy
    rwa [Real.log_exp] at this
  have hL0 : 0 < L := by linarith
  set c : ℝ := 1 + 1 / L with hc
  have hc1 : 1 < c := by rw [hc]; have : 0 < 1 / L := by positivity
                         linarith
  have hc2 : c ≤ 2 := by
    rw [hc]; have : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
    linarith
  set Lam : ℝ := (L ^ (7 / 8 : ℝ)) ^ (k + 1) with hLam
  have hLam0 : 0 < Lam := by rw [hLam]; positivity
  set s : ℝ → ℂ := fun ξ ↦ (c : ℂ) + 2 * Real.pi * ξ * Complex.I with hs
  have hsre : ∀ ξ, (s ξ).re = c := fun ξ ↦ by simp [hs]
  -- pointwise bound for the Dirichlet series
  have hpt : ∀ ξ : ℝ, ‖LSeries (vmSubLog k) (s ξ)‖ ≤ M₁ * Lam * (1 + |ξ|) ^ (1 / 2 : ℝ) := by
    intro ξ
    have hξ0 : 0 ≤ |ξ| := abs_nonneg ξ
    have hsn : ‖s ξ‖ ≤ 8 * (1 + |ξ|) := norm_add_mul_I_le (by linarith) hc2 ξ
    have h := hD (s ξ) (by rw [hsre]; exact hc1) (by rw [hsre]; exact hc2)
    rw [hsre] at h
    have hcL : (c - 1) ^ (-(3 / 4 : ℝ)) = L ^ (3 / 4 : ℝ) := by
      rw [hc, add_sub_cancel_left, one_div, Real.inv_rpow hL0.le, ← Real.rpow_neg hL0.le, neg_neg]
    rw [hcL] at h
    set T' : ℝ := 1 + Real.log ((k + 1 : ℕ) + ‖s ξ‖) with hT'
    set Z : ℝ := (k + 9) * (1 + |ξ|) with hZ
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hinner : ((k + 1 : ℕ) : ℝ) + ‖s ξ‖ ≤ Z := by
      have e : ((k : ℝ) + 9) * (1 + |ξ|) = k + 9 + k * |ξ| + 9 * |ξ| := by ring
      have := mul_nonneg hk0 hξ0
      rw [hZ]; push_cast; linarith
    have hinner1 : 1 ≤ ((k + 1 : ℕ) : ℝ) + ‖s ξ‖ := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have := norm_nonneg (s ξ)
      linarith
    have hZ1 : 1 ≤ Z := hinner1.trans hinner
    have hT'0 : 1 ≤ T' := by have := Real.log_nonneg hinner1; rw [hT']; linarith
    have hT'le : T' ≤ 2 + Real.log Z := by
      have := Real.log_le_log (by linarith) hinner
      rw [hT']; linarith
    have hT'pow : (T' ^ 3) ^ (k + 1) ≤ K₁ * Z ^ η := by
      have h1 := hpoly Z hZ1
      rw [Real.rpow_natCast] at h1
      calc (T' ^ 3) ^ (k + 1) = T' ^ (3 * (k + 1)) := (pow_mul _ _ _).symm
        _ ≤ (2 + Real.log Z) ^ (3 * (k + 1)) := pow_le_pow_left₀ (by linarith) hT'le _
        _ ≤ K₁ * Z ^ η := h1
    have hZη : Z ^ η ≤ (k + 9) * (1 + |ξ|) ^ (1 / 2 : ℝ) := by
      rw [hZ, hη, Real.mul_rpow (by linarith) (by linarith)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
      calc ((k : ℝ) + 9) ^ (1 / 2 : ℝ) ≤ ((k : ℝ) + 9) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = k + 9 := Real.rpow_one _
    have hLq : (L ^ (3 / 4 : ℝ)) ^ (k + 1) ≤ Lam := by
      rw [hLam]
      exact pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) _
    have hrp0 : 0 ≤ (1 + |ξ|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ‖LSeries (vmSubLog k) (s ξ)‖
        ≤ M * (T' ^ 3 * L ^ (3 / 4 : ℝ)) ^ (k + 1) := h
      _ = M * ((T' ^ 3) ^ (k + 1) * (L ^ (3 / 4 : ℝ)) ^ (k + 1)) := by rw [mul_pow]
      _ ≤ M * ((K₁ * ((k + 9) * (1 + |ξ|) ^ (1 / 2 : ℝ))) * Lam) := by
          refine mul_le_mul_of_nonneg_left ?_ hM.le
          refine mul_le_mul (hT'pow.trans (mul_le_mul_of_nonneg_left hZη hK₁.le)) hLq
            (by positivity) (by positivity)
      _ = M₁ * Lam * (1 + |ξ|) ^ (1 / 2 : ℝ) := by rw [hM₁]; ring
  -- apply the Perron bound
  set G : ℝ → ℝ := fun ξ ↦ 4 * M₁ * Lam * (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) with hG
  have hGint : Integrable G := hI.const_mul _
  have hbound : ∀ ξ : ℝ, ‖LSeries (vmSubLog k) ((c : ℂ) + 2 * Real.pi * ξ * Complex.I)‖
      * ‖perronKernel c ξ‖ ≤ G ξ := by
    intro ξ
    have h1 := hpt ξ
    have h2 := norm_perronKernel_le hc1.le ξ
    rw [Real.norm_eq_abs] at h2
    have hξ1 : 0 < 1 + |ξ| := by have := abs_nonneg ξ; linarith
    have hadd : (1 + |ξ|) ^ (1 / 2 : ℝ) * (1 + |ξ|) ^ (-(2 : ℝ)) = (1 + |ξ|) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hξ1]; norm_num
    calc _ ≤ (M₁ * Lam * (1 + |ξ|) ^ (1 / 2 : ℝ)) * (4 * (1 + |ξ|) ^ (-(2 : ℝ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 4 * M₁ * Lam * ((1 + |ξ|) ^ (1 / 2 : ℝ) * (1 + |ξ|) ^ (-(2 : ℝ))) := by ring
      _ = G ξ := by rw [hadd, hG]; simp only [Real.norm_eq_abs]
  have hperron := norm_sum_smooth_le_of_LSeries_bound hc1.le hy0
    (LSeriesSummable_vmSubLog k (by simpa using hc1)) hGint hbound
  have hintG : ∫ ξ, G ξ = 4 * M₁ * Lam * I₀ := by rw [hG, integral_const_mul]
  have hyc : y ^ c = y * Real.exp 1 := by
    rw [hc, Real.rpow_add hy0, Real.rpow_one, Real.rpow_def_of_pos hy0, ← hL,
      mul_one_div_cancel hL0.ne']
  rw [hintG, hyc] at hperron
  refine hperron.trans ?_
  have : 0 ≤ y * Lam := by positivity
  calc y * Real.exp 1 * (4 * M₁ * Lam * I₀) = (4 * Real.exp 1 * M₁ * I₀) * (y * Lam) := by ring
    _ ≤ (4 * Real.exp 1 * M₁ * I₀ + 1) * (y * Lam) :=
        mul_le_mul_of_nonneg_right (by linarith) this
    _ = (4 * Real.exp 1 * M₁ * I₀ + 1) * y * Lam := by ring
