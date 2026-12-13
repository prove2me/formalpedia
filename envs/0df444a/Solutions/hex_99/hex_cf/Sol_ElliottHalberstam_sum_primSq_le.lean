-- Prove2me | solution 1 for ElliottHalberstam.sum_primSq_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:03:51.221892+00:00
-- url     : https://prove2.me/submissions/3eb5e8ed-1a11-4c5f-aba9-43d919ba788b

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam
import Theorems.hex_e3.hex_35.Thm_ElliottHalberstam_largeSieve_characters

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

open scoped Classical

theorem sum_Ioc_zero_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, f n = ∑ n ∈ range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Ioc_succ_top (Nat.zero_le N), ih, sum_range_succ]

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution (x : ℝ) (r : ℕ) :
    ∑ d ∈ Icc 1 r, (d : ℝ) / d.totient * primSq x d ≤
      (4 * ⌊x⌋₊ + 5 * (r : ℝ) ^ 2 + 4) * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [zero_lt_one, Icc_eq_empty_of_lt, sum_empty]
    positivity
  have h := largeSieve_characters hr 1 ⌊x⌋₊ (fun n ↦ (Λ (n + 1) : ℂ))
  have e1 : ∀ d, ∀ χ : DirichletCharacter ℂ d, psiChar x χ =
      ∑ n ∈ range ⌊x⌋₊, (Λ (n + 1) : ℂ) * χ (((1 : ℤ) + n : ℤ) : ZMod d) := by
    intro d χ
    rw [psiChar, sum_Ioc_zero_eq_sum_range]
    refine sum_congr rfl fun n _ ↦ ?_
    push_cast; ring_nf
  have e2 : ∑ n ∈ range ⌊x⌋₊, ‖(Λ (n + 1) : ℂ)‖ ^ 2 = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 := by
    rw [sum_Ioc_zero_eq_sum_range]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e2] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [primSq, e1]
