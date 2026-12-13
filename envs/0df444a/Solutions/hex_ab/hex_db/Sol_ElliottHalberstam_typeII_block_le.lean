-- Prove2me | solution 1 for ElliottHalberstam.typeII_block_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:31:26.765047+00:00
-- url     : https://prove2.me/submissions/222b724a-2a63-4a3b-8adb-cc51aac37196

import Mathlib
import Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate
import Theorems.hex_a7.hex_dc.Thm_ElliottHalberstam_bilinear_largeSieve_block
import Theorems.hex_76.hex_0e.Thm_ElliottHalberstam_block_const_le

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

theorem high_vonMangoldt_mul_zeta_nonneg (V k : ℕ) :
    0 ≤ (high Λ V * (ζ : ArithmeticFunction ℝ)) k := by
  rw [coe_mul_zeta_apply]
  refine sum_nonneg fun e _ ↦ ?_
  rw [high_apply]
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

theorem high_vonMangoldt_mul_zeta_le (V k : ℕ) :
    (high Λ V * (ζ : ArithmeticFunction ℝ)) k ≤ Real.log k := by
  rw [coe_mul_zeta_apply, ← vonMangoldt_sum]
  refine sum_le_sum fun e _ ↦ ?_
  rw [high_apply]
  split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

theorem high_vonMangoldt_mul_zeta_eq_zero {V k : ℕ} (hk : k ≤ V) :
    (high Λ V * (ζ : ArithmeticFunction ℝ)) k = 0 := by
  rw [coe_mul_zeta_apply]
  refine sum_eq_zero fun e he ↦ ?_
  have : e ≤ V := (Nat.divisor_le he).trans hk
  simp [this]

end ElliottHalberstam
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

theorem typeIIBlockBound_nonneg (Q U V N : ℕ) : 0 ≤ typeIIBlockBound Q U V N := by
  have h1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have h2 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  unfold typeIIBlockBound
  positivity

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
open scoped Classical
theorem solution {Q : ℕ} (hQ : 1 ≤ Q) {U V M : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hM : U ≤ M) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ Ioc M (2 * M), (high (μ : ArithmeticFunction ℝ) U d : ℂ) * χ (d : ZMod q) *
            ∑ k ∈ Ioc 0 (N / d), ((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ) *
              χ (k : ZMod q)‖ ≤ typeIIBlockBound Q U V N := by
  have hM1 : 1 ≤ M := hU.trans hM
  have h := bilinear_largeSieve_block hQ hM1 N
    (fun d ↦ (high (μ : ArithmeticFunction ℝ) U d : ℂ))
    (fun k ↦ ((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ))
  refine h.trans ?_
  set n' : ℕ := N / M with hn'
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  rcases lt_or_ge n' V with hlt | hge
  · -- all the coefficients `c(k)`, `k ≤ N / M < V`, vanish
    have hz : ∑ k ∈ Ioc 0 n', ‖((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ)‖ ^ 2 = 0 :=
      sum_eq_zero fun k hk ↦ by
        rw [high_vonMangoldt_mul_zeta_eq_zero (by have := (mem_Ioc.1 hk).2; omega)]
        simp
    rw [hz, Real.sqrt_zero, mul_zero, mul_zero, mul_zero]
    exact typeIIBlockBound_nonneg Q U V N
  · have hn1 : 1 ≤ n' := hV.trans hge
    have hMn : M * n' ≤ N := Nat.mul_div_le N M
    have hNpos : 0 < N := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hMn
    -- the two sums of squares
    have hsA : ∑ d ∈ Ioc M (2 * M), ‖(high (μ : ArithmeticFunction ℝ) U d : ℂ)‖ ^ 2 ≤ M := by
      calc ∑ d ∈ Ioc M (2 * M), ‖(high (μ : ArithmeticFunction ℝ) U d : ℂ)‖ ^ 2
          ≤ ∑ _d ∈ Ioc M (2 * M), (1 : ℝ) := by
            refine sum_le_sum fun d _ ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, high_apply]
            split_ifs
            · norm_num
            · have h1 : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have h2 : ((μ : ArithmeticFunction ℝ) d) ^ 2 = |((μ d : ℤ) : ℝ)| ^ 2 := by
                rw [sq_abs]; simp
              rw [h2]
              exact pow_le_one₀ (abs_nonneg _) h1
        _ = M := by
            rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
            congr 1; omega
    have hsB : ∑ k ∈ Ioc 0 n', ‖((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ)‖ ^ 2 ≤
        n' * Real.log N ^ 2 := by
      calc ∑ k ∈ Ioc 0 n', ‖((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ)‖ ^ 2
          ≤ ∑ _k ∈ Ioc 0 n', Real.log N ^ 2 := by
            refine sum_le_sum fun k hk ↦ ?_
            have hk' := mem_Ioc.1 hk
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
            refine pow_le_pow_left₀ (high_vonMangoldt_mul_zeta_nonneg V k) ?_ 2
            refine (high_vonMangoldt_mul_zeta_le V k).trans ?_
            refine Real.log_le_log (by exact_mod_cast hk'.1) ?_
            have : k ≤ N := hk'.2.trans (Nat.div_le_self N M)
            exact_mod_cast this
        _ = n' * Real.log N ^ 2 := by
            rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
    have hrA : √(∑ d ∈ Ioc M (2 * M), ‖(high (μ : ArithmeticFunction ℝ) U d : ℂ)‖ ^ 2) ≤
        √(M : ℝ) := Real.sqrt_le_sqrt hsA
    have hrB : √(∑ k ∈ Ioc 0 n', ‖((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ)‖ ^ 2) ≤
        √(n' : ℝ) * Real.log N := by
      refine (Real.sqrt_le_sqrt hsB).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (Nat.cast_nonneg n'), Real.sqrt_sq hL0]
    -- the constants
    have hc1 : 4 * ((2 * M + 1 : ℕ) : ℝ) + 5 * (Q : ℝ) ^ 2 + 4 = 8 * (M : ℝ) + 5 * (Q : ℝ) ^ 2 + 8 := by
      push_cast; ring
    have hc2 : 4 * ((n' + 1 : ℕ) : ℝ) + 5 * (Q : ℝ) ^ 2 + 4 = 4 * (n' : ℝ) + 5 * (Q : ℝ) ^ 2 + 8 := by
      push_cast; ring
    have hlog : Real.log ((n' + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
      refine Real.log_le_log (by positivity) ?_
      have : n' ≤ N := Nat.div_le_self N M
      push_cast
      exact_mod_cast Nat.succ_le_succ this
    have hblock := block_const_le (m := (M : ℝ)) (n := (n' : ℝ)) (x := (N : ℝ)) (q := (Q : ℝ))
      (u := (U : ℝ)) (v := (V : ℝ)) (by exact_mod_cast hM1) (by exact_mod_cast hn1)
      (by exact_mod_cast hMn)
      (by exact_mod_cast (Nat.mul_le_mul_left M hge).trans hMn)
      (by exact_mod_cast (show n' * U ≤ N from
        (Nat.mul_le_mul_left n' hM).trans (by rw [mul_comm]; exact hMn)))
      (by exact_mod_cast hU) (by exact_mod_cast hV) (Nat.cast_nonneg Q)
    rw [hc1, hc2]
    unfold typeIIBlockBound
    have hlog0 : 0 ≤ Real.log ((n' + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hlogN : 0 ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
    calc √(8 * (M : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) * √(4 * (n' : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) *
          (√(∑ d ∈ Ioc M (2 * M), ‖(high (μ : ArithmeticFunction ℝ) U d : ℂ)‖ ^ 2) *
            √(∑ k ∈ Ioc 0 n', ‖((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ)‖ ^ 2))
        ≤ √(8 * (M : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) * √(4 * (n' : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) *
          (√(M : ℝ) * (√(n' : ℝ) * Real.log N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hrA hrB (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)) (by positivity)
      _ = Real.log N * (√(8 * (M : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) *
            √(4 * (n' : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) * (√(M : ℝ) * √(n' : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hblock hL0
