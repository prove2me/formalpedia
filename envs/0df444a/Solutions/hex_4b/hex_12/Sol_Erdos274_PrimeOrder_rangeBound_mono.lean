-- Prove2me | solution 1 for Erdos274.PrimeOrder.rangeBound_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:32.876271+00:00
-- url     : https://prove2.me/submissions/ddcae6eb-e664-4463-adc8-be62e26ac155

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_97.hex_9b.Thm_Erdos274_PrimeOrder_primesBelow_mono

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {a b p : ℕ} (hap : a ≤ p) (hpb : p ≤ b) :
    rangeBound p p ≤ rangeBound a b := by
  have hcut : ((p : ℚ) + 1)⁻¹ ≤ ((a : ℚ) + 1)⁻¹ := by
    have ha0 : (0 : ℚ) < (a : ℚ) + 1 := by positivity
    have hle : (a : ℚ) + 1 ≤ (p : ℚ) + 1 := by
      have : (a : ℚ) ≤ (p : ℚ) := by exact_mod_cast hap
      linarith
    rw [inv_le_inv₀ (lt_of_lt_of_le ha0 hle) ha0]
    exact hle
  calc rangeBound p p
      ≤ ∑ q ∈ p.primesBelow, min (((q : ℚ) ^ 2)⁻¹) (((a : ℚ) + 1)⁻¹) :=
        Finset.sum_le_sum fun q _ ↦ min_le_min le_rfl hcut
    _ ≤ rangeBound a b :=
        Finset.sum_le_sum_of_subset_of_nonneg (primesBelow_mono hpb)
          fun q _ _ ↦ le_min (by positivity) (by positivity)
end Erdos274.PrimeOrder
