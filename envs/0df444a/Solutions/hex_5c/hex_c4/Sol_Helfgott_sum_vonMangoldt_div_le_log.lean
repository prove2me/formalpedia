-- Prove2me | solution 1 for Helfgott.sum_vonMangoldt_div_le_log
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T03:05:04.930689+00:00
-- url     : https://prove2.me/submissions/424a0db6-b3af-433d-ac59-8a31896e3c17

import Mathlib
import Definitions.hex_e7.hex_ea.Def_Helfgott_LambdaHelpers2
import Definitions.hex_bb.hex_e8.Def_V2T6_SmallMertens
import Theorems.hex_a7.hex_6d.Thm_Helfgott_sum_vonMangoldt_lt_book
open Finset
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

/-- psiN_le from the existing platform node (sum_vonMangoldt_lt_book). -/
lemma psiN_le_book (n : ℕ) : psiN n ≤ 1.03883 * (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [psiN]
  · unfold psiN
    have h := sum_vonMangoldt_lt_book (y := (n : ℝ)) (by exact_mod_cast hn)
    rw [Nat.floor_natCast] at h
    exact h.le

lemma mertens_small_plt (n : ℕ) (h1 : 1 ≤ n) (h : n ≤ 100) :
    ∑ m ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) / m ≤ Real.log n :=
  TernaryGoldbach.Prelim.Small.mertens_small' h1 h

theorem sum_vonMangoldt_div_le_log_large {N : ℕ} (hN : 30 ≤ N) :
    ∑ n ∈ Icc 1 N, (Λ n : ℝ) / n ≤ Real.log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hfl : ∑ n ∈ Icc 1 N, (Λ n : ℝ) * ((N / n : ℕ) : ℝ) = ∑ m ∈ Icc 1 N, Real.log m := by
    have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (Λ : ArithmeticFunction ℝ) N
    rw [ArithmeticFunction.vonMangoldt_mul_zeta] at h
    simpa [show Icc 1 N = Ioc 0 N from rfl] using h.symm
  set R := ∑ n ∈ Icc 1 N, (Λ n : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) with hR
  have hmain : (N : ℝ) * ∑ n ∈ Icc 1 N, (Λ n : ℝ) / n = ∑ m ∈ Icc 1 N, Real.log m + R := by
    rw [← hfl, hR, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.1 hn).1; omega)
    field_simp; ring
  -- bound `R`
  set M := N / 2 with hM
  have hMN : M < N := by omega
  have hM1 : 1 ≤ M := by omega
  have hsplit : Icc 1 N = Icc 1 M ∪ Ioc M N := by ext x; simp; omega
  have hdisj : Disjoint (Icc 1 M) (Ioc M N) := by
    rw [disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  rw [hsplit, sum_union hdisj] at hR
  have hR1 : ∑ n ∈ Icc 1 M, (Λ n : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) ≤ psiN M := by
    refine sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hfr : (N : ℝ) / n - ((N / n : ℕ) : ℝ) ≤ 1 := by
      have := Nat.lt_div_mul_add (a := N) (b := n) (by omega)
      rw [sub_le_iff_le_add, div_le_iff₀ hn0]
      have : (N : ℝ) < ((N / n : ℕ) : ℝ) * n + n := by exact_mod_cast this
      linarith
    have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    nlinarith
  have hR2 : ∑ n ∈ Ioc M N, (Λ n : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) =
      ∑ n ∈ Ioc M N, (Λ n : ℝ) * ((N : ℝ) / n - 1) := by
    refine sum_congr rfl fun n hn => ?_
    have h := mem_Ioc.1 hn
    have : N / n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]; simp
  rw [hR2] at hR
  have habel := abel_Ioc (fun n => (N : ℝ) / n - 1) M N hMN
  -- the boundary term at `N` vanishes, the interior terms are bounded via `ψ(n) ≤ 1.03883 n`
  have hint : ∑ n ∈ Ioo M N, psiN n * (((N : ℝ) / n - 1) - ((N : ℝ) / ((n + 1 : ℕ) : ℝ) - 1)) ≤
      1.03883 * N * (Real.log N - Real.log (M + 1 : ℕ)) := by
    have hpt : ∀ n ∈ Ioo M N, psiN n * (((N : ℝ) / n - 1) - ((N : ℝ) / ((n + 1 : ℕ) : ℝ) - 1)) ≤
        1.03883 * N * (1 / ((n + 1 : ℕ) : ℝ)) := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by have := (mem_Ioo.1 hn).1; omega)
      have e : ((N : ℝ) / n - 1) - ((N : ℝ) / ((n + 1 : ℕ) : ℝ) - 1) = N / (n * (n + 1)) := by
        push_cast; field_simp; ring
      rw [e]
      have hd : 0 ≤ (N : ℝ) / (n * (n + 1)) := by positivity
      calc psiN n * (N / (n * (n + 1))) ≤ (1.03883 * n) * (N / (n * (n + 1))) :=
            mul_le_mul_of_nonneg_right (psiN_le_book n) hd
        _ = 1.03883 * N * (1 / ((n + 1 : ℕ) : ℝ)) := by push_cast; field_simp
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hre : ∑ n ∈ Ioo M N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = ∑ j ∈ Ioc (M + 1) N, (1 : ℝ) / j := by
      rw [show Ioc (M + 1) N = (Ioo M N).map ⟨(· + 1), add_left_injective 1⟩ by
        ext x; simp; constructor
        · rintro ⟨h1, h2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; omega, sum_map]
      rfl
    rw [hre]
    exact sum_inv_le_log (by omega) (by omega)
  have hlog2 : Real.log N - Real.log (M + 1 : ℕ) ≤ Real.log 2 := by
    rw [← Real.log_div hN0.ne' (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    have : (N : ℝ) ≤ 2 * M + 1 := by exact_mod_cast (show N ≤ 2 * M + 1 by omega)
    push_cast; linarith
  have hl2 := Real.log_two_lt_d9
  have hpsiM := psiN_le_book M
  have hpsiM0 : 0 ≤ psiN M := sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
  have hw : (N : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 ≥ 1 - 2 / ((M + 1 : ℕ) : ℝ) := by
    have : (2 * M : ℝ) ≤ N := by exact_mod_cast (show 2 * M ≤ N by omega)
    have hM0 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    rw [ge_iff_le, ← sub_nonneg]
    have e : (N : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 - (1 - 2 / ((M + 1 : ℕ) : ℝ)) =
        ((N : ℝ) - 2 * M) / ((M + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
    rw [e]; exact div_nonneg (by linarith) hM0.le
  have hψw : psiN M * (2 / ((M + 1 : ℕ) : ℝ)) ≤ 2.08 := by
    have hM0 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hM0]
    push_cast; nlinarith
  have hwN : (N : ℝ) / N - 1 = 0 := by rw [div_self hN0.ne']; ring
  simp only [hwN, mul_zero, zero_sub] at habel
  -- assemble
  have hR' : R ≤ psiN M + (-(psiN M * ((N : ℝ) / ((M + 1 : ℕ) : ℝ) - 1)) +
      1.03883 * N * (Real.log N - Real.log (M + 1 : ℕ))) := by
    rw [hR]; push_cast at habel hint ⊢; linarith
  have hlogfac := sum_log_le N (by omega)
  have hlogN : Real.log N ≤ N / 16 + 4 * Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (x := (N : ℝ) / 16) (by positivity)
    rw [Real.log_div hN0.ne' (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at this
    push_cast at this; linarith
  have h30 : (30 : ℝ) ≤ N := by exact_mod_cast hN
  have hw' : psiN M * ((N : ℝ) / ((M + 1 : ℕ) : ℝ) - 1) ≥ psiN M * (1 - 2 / ((M + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hw hpsiM0
  have e2 : psiN M * (1 - 2 / ((M + 1 : ℕ) : ℝ)) = psiN M - psiN M * (2 / ((M + 1 : ℕ) : ℝ)) := by ring
  have hfin : ∑ m ∈ Icc 1 N, Real.log m + R ≤ N * Real.log N := by
    have h3 : 1.03883 * (N : ℝ) * (Real.log N - Real.log (M + 1 : ℕ)) ≤ 1.03883 * N * 0.6931472 := by
      have := mul_le_mul_of_nonneg_left (hlog2.trans hl2.le) (by positivity : (0 : ℝ) ≤ 1.03883 * N)
      linarith
    linarith only [hR', hlogfac, hlogN, hl2, h30, hw', e2, hψw, h3]
  rw [← hmain] at hfin
  exact le_of_mul_le_mul_left (by linarith) hN0

/-- **[H, (2.12)]** ([RS62, (3.23)]): `∑_{n ≤ x} Λ(n)/n ≤ log x` for `x ≥ 1`.
Proved from (2.15) (Chebyshev's identity `∑ Λ(n)⌊N/n⌋ = log N!` and summation by parts) and the
finite check `mertens_small`. -/
theorem sum_vonMangoldt_div_le_log {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℝ) / n ≤ Real.log x := by
  set N := ⌊x⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : Real.log N ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hN) (Nat.floor_le (by linarith))
  rcases le_or_gt 30 N with h | h
  · exact (sum_vonMangoldt_div_le_log_large h).trans hNx
  · exact (mertens_small_plt N hN (by omega)).trans hNx

end Helfgott

/-- Root re-export for the verification harness. -/
theorem solution {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤ Real.log x :=
  Helfgott.sum_vonMangoldt_div_le_log hx
