-- Prove2me | solution 1 for ElliottHalberstam.exceptionalResidues_card
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:25:38.927749+00:00
-- url     : https://prove2.me/submissions/a8c16bc6-d2cd-450d-bc71-f32062921737

import Mathlib
import Definitions.hex_02.hex_3e.Def_EH_ResidueMeanSquare

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 2 < x) (B : ℝ) (q : ℕ) [NeZero q] :
    ((exceptionalResidues x B q).card : ℝ) * (Real.log x ^ B) ^ 2 ≤ q.totient := by
  let S := exceptionalResidues x B q
  let e := fun a : (ZMod q)ˣ ↦ psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hr : 0 ≤ residueRMS x q := by rw [residueRMS, dif_neg (NeZero.ne q)]; positivity
  have he : ∑ a, e a ^ 2 = q.totient * residueRMS x q ^ 2 := by
    rw [residueRMS, dif_neg (NeZero.ne q)]
    change ∑ a, e a ^ 2 = (q.totient : ℝ) * √((∑ a, e a ^ 2) / (q.totient : ℝ)) ^ 2
    rw [Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) hp.le),
      mul_div_cancel₀ _ hp.ne']
  by_cases hs : S.Nonempty
  · have hb (a) (ha : a ∈ S) : (Real.log x ^ B * residueRMS x q) ^ 2 < e a ^ 2 := by
      have hh : Real.log x ^ B * residueRMS x q < |e a| := (mem_filter.mp ha).2
      have := pow_lt_pow_left₀ hh (by positivity) (by decide : (2 : ℕ) ≠ 0)
      rwa [sq_abs] at this
    have h : ∑ _a ∈ S, (Real.log x ^ B * residueRMS x q) ^ 2 <
        (q.totient : ℝ) * residueRMS x q ^ 2 := by
      rw [← he]
      exact lt_of_lt_of_le (sum_lt_sum_of_nonempty hs hb)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _)
    rw [sum_const, nsmul_eq_mul, mul_pow, ← mul_assoc] at h
    exact (lt_of_mul_lt_mul_right h (sq_nonneg _)).le
  · change (S.card : ℝ) * _ ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp
