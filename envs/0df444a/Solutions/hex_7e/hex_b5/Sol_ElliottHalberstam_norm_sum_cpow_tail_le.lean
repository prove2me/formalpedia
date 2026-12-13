-- Prove2me | solution 1 for ElliottHalberstam.norm_sum_cpow_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:19:48.022474+00:00
-- url     : https://prove2.me/submissions/ee4a8a51-f3c3-456e-af8f-6f6992c84f1a

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds
import Theorems.hex_09.hex_28.Thm_ElliottHalberstam_norm_cpowPrim_succ_sub_le

section
open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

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

theorem norm_cpowPrim_le {s : ℂ} (hs : 1 ≤ s.re) {u : ℝ} (hu : 1 ≤ u) :
    ‖cpowPrim s u‖ ≤ 1 / ‖s - 1‖ := by
  rw [cpowPrim, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), ← norm_neg (1 - s),
    neg_sub]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  exact Real.rpow_le_one_of_one_le_of_nonpos hu (by simp; linarith)

end Main

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) {N M : ℕ} (hN : 1 ≤ N)
    (hNM : N + 1 ≤ M) :
    ‖∑ n ∈ Ico (N + 1) M, (n : ℂ) ^ (-s)‖ ≤ 2 / ‖s - 1‖ + ‖s‖ * (2 / √(N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have e : ∑ n ∈ Ico (N + 1) M, (n : ℂ) ^ (-s)
      = cpowPrim s M - cpowPrim s (N + 1 : ℕ)
        - ∑ n ∈ Ico (N + 1) M, (cpowPrim s ((n : ℝ) + 1) - cpowPrim s n - (n : ℂ) ^ (-s)) := by
    have := sum_Ico_sub (fun n : ℕ ↦ cpowPrim s n) hNM
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [sum_sub_distrib, this]
    push_cast; ring
  rw [e]
  have h1 := norm_cpowPrim_le hs hM1
  have h2 := norm_cpowPrim_le hs (u := ((N + 1 : ℕ) : ℝ)) (by push_cast; linarith)
  have h3 : ‖∑ n ∈ Ico (N + 1) M, (cpowPrim s ((n : ℝ) + 1) - cpowPrim s n - (n : ℂ) ^ (-s))‖
      ≤ ‖s‖ * (2 / √(N : ℝ)) := by
    calc _ ≤ ∑ n ∈ Ico (N + 1) M, ‖s‖ * (√(n : ℝ) / (n : ℝ) ^ 2) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
          have hn1 : 1 ≤ n := by have := (mem_Ico.1 hn).1; omega
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          refine (norm_cpowPrim_succ_sub_le hs hs1 hn1).trans ?_
          rw [div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact div_le_div_of_nonneg_right (Real.one_le_sqrt.2 hn1') (by positivity)
      _ = ‖s‖ * ∑ n ∈ Ico (N + 1) M, √(n : ℝ) / (n : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ ‖s‖ * ∑ n ∈ Ico (N + 1) (M + 1), √(n : ℝ) / (n : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (Nat.le_succ M))
            (fun _ _ _ ↦ by positivity)
      _ ≤ ‖s‖ * (2 / √(N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have := sum_sqrt_div_sq_le N M hN (by omega)
          have h2 : 0 ≤ 1 / √(M : ℝ) := by positivity
          rw [div_eq_mul_one_div]; linarith
  calc _ ≤ ‖cpowPrim s M‖ + ‖cpowPrim s (N + 1 : ℕ)‖ + _ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 1 / ‖s - 1‖ + 1 / ‖s - 1‖ + ‖s‖ * (2 / √(N : ℝ)) := add_le_add (add_le_add h1 h2) h3
    _ = 2 / ‖s - 1‖ + ‖s‖ * (2 / √(N : ℝ)) := by ring
