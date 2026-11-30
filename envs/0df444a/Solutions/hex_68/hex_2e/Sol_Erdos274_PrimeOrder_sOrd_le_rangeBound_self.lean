-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_le_rangeBound_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:00.998394+00:00
-- url     : https://prove2.me/submissions/4377f7ef-4515-4960-aa47-b7938a828e8e

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def
public import Theorems.hex_19.hex_fd.Thm_Erdos274_PrimeOrder_lt_pow_ordMod
public import Theorems.hex_45.hex_e0.Thm_Erdos274_PrimeOrder_two_le_ordMod
public import Theorems.hex_77.hex_d3.Thm_Erdos274_PrimeOrder_rangeBound_def

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {p : ℕ} (hp : p.Prime) : sOrd p ≤ rangeBound p p := by
  rw [sOrd_def, rangeBound_def]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have hqpr := Nat.prime_of_mem_primesBelow hq
  have hqp := Nat.lt_of_mem_primesBelow hq
  have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hqpr.pos
  have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqpr.one_lt.le
  have hpow : (0 : ℚ) < (q : ℚ) ^ ordMod p q := by positivity
  refine le_min ?_ ?_
  · have h2 : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ ordMod p q :=
      pow_le_pow_right₀ hq1 (two_le_ordMod hp hqpr hqp)
    rw [inv_le_inv₀ hpow (by positivity)]
    exact h2
  · have hn : (p + 1 : ℕ) ≤ q ^ ordMod p q := lt_pow_ordMod hp hqpr hqp
    have hge : (p : ℚ) + 1 ≤ (q : ℚ) ^ ordMod p q := by exact_mod_cast hn
    rw [inv_le_inv₀ hpow (by positivity)]
    exact hge
end Erdos274.PrimeOrder
