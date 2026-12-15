-- Prove2me | solution 1 for ElliottHalberstam.sum_abs_EPsi_sub_EPrimitive_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:27:59.941524+00:00
-- url     : https://prove2.me/submissions/e86ee2b6-df7c-4469-85f9-705eeb109816

import Mathlib
import Definitions.hex_3e.hex_d4.Def_EH_PrimitiveCancellation
import Theorems.hex_9c.hex_33.Thm_ElliottHalberstam_natLog_add_one_le
import Theorems.hex_76.hex_80.Thm_ElliottHalberstam_abs_EPsi_sub_EPrimitive_le

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    ∑ q ∈ Icc 1 Q, |EPsi x q - EPrimitive x q| ≤ 3 * Real.log x ^ 2 * Q := by
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, 3 * Real.log x * Real.log x := by
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨hpos, hle⟩ := mem_Icc.mp hq
      have : NeZero q := ⟨by omega⟩
      have hp : q.primeFactors.card ≤ Nat.log 2 q := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        calc 2 ^ #q.primeFactors ≤ ∏ p ∈ q.primeFactors, p :=
              pow_card_le_prod _ _ _ fun p h ↦ (Nat.prime_of_mem_primeFactors h).two_le
          _ ≤ q := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd q)
      have hd : (q.primeFactors.card : ℝ) ≤ 3 * Real.log x :=
        le_trans (Nat.cast_le.mpr (hp.trans (Nat.le_succ _)))
          (natLog_add_one_le hx ((Nat.cast_le.mpr hle).trans hQ))
      exact (abs_EPsi_sub_EPrimitive_le x).trans
        (mul_le_mul hd (Real.log_le_log (by positivity) (Nat.floor_le (by linarith)))
          (Real.log_natCast_nonneg _) ((Nat.cast_nonneg _).trans hd))
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc]; simp; ring
