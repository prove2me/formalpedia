-- Prove2me | solution 1 for ElliottHalberstam.sum_vonMangoldt_not_coprime_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:08:02.418431+00:00
-- url     : https://prove2.me/submissions/bafa8159-4196-4a8c-9040-1366b1b1f929

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam
import Theorems.hex_9c.hex_33.Thm_ElliottHalberstam_natLog_add_one_le
import Theorems.hex_2b.hex_1f.Thm_ElliottHalberstam_sum_vonMangoldt_not_coprime_le_card

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {x : ℝ} (hx : 2 < x) {q : ℕ} (hq : 1 ≤ q)
    (hqx : (q : ℝ) ≤ x) :
    ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n ≤ 3 * Real.log x ^ 2 := by
  have hp : q.primeFactors.card ≤ Nat.log 2 q := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    calc 2 ^ #q.primeFactors ≤ ∏ p ∈ q.primeFactors, p :=
          pow_card_le_prod _ _ _ fun p h ↦ (Nat.prime_of_mem_primeFactors h).two_le
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hd : (q.primeFactors.card : ℝ) ≤ 3 * Real.log x :=
    le_trans (Nat.cast_le.mpr (hp.trans (Nat.le_succ _))) (natLog_add_one_le hx hqx)
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hf) (Nat.floor_le (by linarith))
  refine (sum_vonMangoldt_not_coprime_le_card (by omega) ⌊x⌋₊).trans ?_
  calc (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≤ (3 * Real.log x) * Real.log x :=
        mul_le_mul hd hlog (Real.log_natCast_nonneg _) ((Nat.cast_nonneg _).trans hd)
    _ = 3 * Real.log x ^ 2 := by ring
