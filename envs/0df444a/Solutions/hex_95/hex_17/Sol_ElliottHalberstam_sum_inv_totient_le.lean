-- Prove2me | solution 1 for ElliottHalberstam.sum_inv_totient_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:18:46.051269+00:00
-- url     : https://prove2.me/submissions/3c268c22-a1d2-4d79-9a86-5e82f9477039

import Mathlib
import Theorems.hex_9a.hex_30.Thm_ElliottHalberstam_le_totient_mul

open Finset
open ElliottHalberstam
theorem solution (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ ≤ ((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q) := by
  calc ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹
      ≤ ∑ q ∈ Icc 1 Q, ((Nat.log 2 Q : ℝ) + 1) * (q : ℝ)⁻¹ := by
        refine sum_le_sum fun q hq ↦ ?_
        rw [mem_Icc] at hq
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.1
        have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq.1
        have h := le_totient_mul q
        have hlog : Nat.log 2 q ≤ Nat.log 2 Q := Nat.log_mono_right hq.2
        have hR : (q : ℝ) ≤ (q.totient : ℝ) * ((Nat.log 2 Q : ℝ) + 1) := by
          have : q ≤ q.totient * (Nat.log 2 Q + 1) :=
            h.trans (Nat.mul_le_mul_left _ (by omega))
          exact_mod_cast this
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hφ hqpos]
        linarith
    _ = ((Nat.log 2 Q : ℝ) + 1) * (harmonic Q : ℝ) := by
        rw [← mul_sum, harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ ((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log Q) (by positivity)
