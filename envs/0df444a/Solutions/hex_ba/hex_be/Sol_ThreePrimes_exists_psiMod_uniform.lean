-- Prove2me | solution 1 for ThreePrimes.exists_psiMod_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:23:53.936201+00:00
-- url     : https://prove2.me/submissions/de0ca39a-ce43-4800-9101-4af212e88609

import Mathlib
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Theorems.hex_d1.hex_3c.Thm_ThreePrimes_abs_psiMod_sub_le

section
open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

theorem psiMod_le_psi (x : ℝ) (q : ℕ) (b : ZMod q) : psiMod x q b ≤ Chebyshev.psi x := by
  rw [psiMod, Chebyshev.psi, ← sum_filter_add_sum_filter_not (Ioc 0 ⌊x⌋₊)
    (fun n : ℕ ↦ ((n : ℕ) : ZMod q) = b)]
  have : 0 ≤ ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ ¬ ((n : ℕ) : ZMod q) = b), Λ n :=
    sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  linarith

theorem psiMod_nonneg (x : ℝ) (q : ℕ) (b : ZMod q) : 0 ≤ psiMod x q b :=
  sum_nonneg fun _ _ ↦ vonMangoldt_nonneg

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → ∀ b : ℕ, Nat.Coprime b q →
      ∀ m ≤ N, |psiMod m q b - m / q.totient| ≤ C * N / Real.log N ^ A := by
  obtain ⟨C₀, hC₀, h₀⟩ := abs_psiMod_sub_le hPNT hA
  -- `8 √N ≤ N / (log N)^A` eventually
  have ho := isLittleO_log_rpow_rpow_atTop (r := A) (s := (1 / 2 : ℝ)) (by norm_num)
  have hb := ho.def (c := 1 / 8) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop.eventually hb).and (eventually_ge_atTop 9))
  refine ⟨2 ^ A * C₀ + 1, by positivity, N₁, fun N hN q hq b hb m hm ↦ ?_⟩
  obtain ⟨hlogN, hN9⟩ := hN₁ N hN
  have hN0 : (9 : ℝ) ≤ N := by exact_mod_cast hN9
  have hlog0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hLA : 0 < Real.log N ^ A := Real.rpow_pos_of_pos hlog0 A
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hsqrt : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at hlogN
  -- `8 √N ≤ N / (log N)^A`
  have hsmall : 8 * Real.sqrt N ≤ N / Real.log N ^ A := by
    rw [le_div_iff₀ hLA]
    have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    nlinarith
  have hbase : N / Real.log N ^ A ≤ (2 ^ A * C₀ + 1) * N / Real.log N ^ A := by
    rw [mul_div_assoc]
    have : 0 ≤ N / Real.log N ^ A := by positivity
    have h2 : 0 ≤ 2 ^ A * C₀ := by positivity
    nlinarith [mul_nonneg h2 this]
  by_cases hmN : (m : ℝ) ≤ Real.sqrt N
  · -- trivial bound
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have h1 : psiMod m q b ≤ 7 * m := by
      refine (psiMod_le_psi _ _ _).trans ((Chebyshev.psi_le_const_mul_self hm0).trans ?_)
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      nlinarith
    have h2 : (m : ℝ) / q.totient ≤ m := div_le_self hm0 hφ
    have h3 : |psiMod m q b - m / q.totient| ≤ 8 * Real.sqrt N := by
      rw [abs_le]
      have := psiMod_nonneg (m : ℝ) q b
      have : 0 ≤ (m : ℝ) / q.totient := by positivity
      constructor <;> linarith
    linarith
  · push Not at hmN
    have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hm
    have hs3 : (3 : ℝ) ≤ Real.sqrt N := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hN0
    have hm2 : (2 : ℝ) < m := by linarith
    have h := h₀ m hm2 q hq b hb
    have hlogm : Real.log N / 2 ≤ Real.log m := by
      have : Real.log (Real.sqrt N) = Real.log N / 2 := by
        rw [Real.log_sqrt (by linarith)]
      rw [← this]
      exact Real.log_le_log (by linarith) hmN.le
    have hlogm0 : 0 < Real.log N / 2 := by positivity
    have hpow : (Real.log N / 2) ^ A ≤ Real.log m ^ A :=
      Real.rpow_le_rpow hlogm0.le hlogm hA.le
    have hpow' : (Real.log N / 2) ^ A = Real.log N ^ A / 2 ^ A := by
      rw [Real.div_rpow hlog0.le (by norm_num)]
    have h2A : 0 < (2 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) A
    calc |psiMod m q b - m / q.totient| ≤ C₀ * m / Real.log m ^ A := h
      _ ≤ C₀ * N / (Real.log N ^ A / 2 ^ A) := by
          rw [← hpow']
          apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow
      _ = 2 ^ A * C₀ * N / Real.log N ^ A := by field_simp
      _ ≤ (2 ^ A * C₀ + 1) * N / Real.log N ^ A := by
          gcongr
          linarith
