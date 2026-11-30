-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_le_rangeBound3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:11.931858+00:00
-- url     : https://prove2.me/submissions/84ba9157-c2e1-49ee-9c96-9cae0a756b41

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def
public import Theorems.hex_19.hex_fd.Thm_Erdos274_PrimeOrder_lt_pow_ordMod
public import Theorems.hex_97.hex_9b.Thm_Erdos274_PrimeOrder_primesBelow_mono
public import Theorems.hex_8a.hex_c8.Thm_Erdos274_PrimeOrder_three_le_ordMod
public import Theorems.hex_d1.hex_0b.Thm_Erdos274_PrimeOrder_rangeBound3_def

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {a b p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hap : a ≤ p)
    (hpb : p ≤ b) : sOrd p ≤ rangeBound3 a b := by
  have hcut : ((p : ℚ) + 1)⁻¹ ≤ ((a : ℚ) + 1)⁻¹ := by
    have hle : (a : ℚ) + 1 ≤ (p : ℚ) + 1 := by
      have : (a : ℚ) ≤ (p : ℚ) := by exact_mod_cast hap
      linarith
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact hle
  rw [sOrd_def, rangeBound3_def]
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (primesBelow_mono hpb)
      fun q _ _ ↦ le_min (by positivity) (by positivity))
  have hqpr := Nat.prime_of_mem_primesBelow hq
  have hqp := Nat.lt_of_mem_primesBelow hq
  have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqpr.one_lt.le
  have hpow : (0 : ℚ) < (q : ℚ) ^ ordMod p q := by positivity
  refine le_min ?_ (le_trans ?_ hcut)
  · have h3 : (q : ℚ) ^ 3 ≤ (q : ℚ) ^ ordMod p q :=
      pow_le_pow_right₀ hq1 (three_le_ordMod hp h5 hqpr hqp)
    rw [inv_le_inv₀ hpow (by positivity)]
    exact h3
  · have hn : (p + 1 : ℕ) ≤ q ^ ordMod p q := lt_pow_ordMod hp hqpr hqp
    have hge : (p : ℚ) + 1 ≤ (q : ℚ) ^ ordMod p q := by exact_mod_cast hn
    rw [inv_le_inv₀ hpow (by positivity)]
    exact hge
end Erdos274.PrimeOrder
