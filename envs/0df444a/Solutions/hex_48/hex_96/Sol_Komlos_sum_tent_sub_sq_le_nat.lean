-- Prove2me | solution 1 for Komlos.sum_tent_sub_sq_le_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:37:29.029494+00:00
-- url     : https://prove2.me/submissions/b8800bd2-f48f-4807-91d6-19da997d70bf

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_73.hex_10.Thm_Komlos_sum_step_sq_le
public import Theorems.hex_07.hex_a9.Thm_Komlos_tent_sub_tent_eq_sum_step
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M k : ℕ) (s : Finset ℤ) :
    ∑ j ∈ s, (tent M j - tent M (j - k)) ^ 2 ≤ 2 * M * (k : ℝ) ^ 2 := by
  simp_rw [tent_sub_tent_eq_sum_step]
  calc ∑ j ∈ s, (∑ i ∈ range k, step M (j - i)) ^ 2
      ≤ ∑ j ∈ s, k * ∑ i ∈ range k, step M (j - i) ^ 2 := by
        gcongr with j
        simpa using sq_sum_le_card_mul_sum_sq (s := range k) (f := fun i ↦ step M (j - i))
    _ = k * ∑ i ∈ range k, ∑ j ∈ s, step M (j - i) ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ k * ∑ i ∈ range k, (2 * M : ℝ) := by
        gcongr with i
        simpa using sum_step_sq_le M (s.map (Equiv.subRight (i : ℤ)).toEmbedding)
    _ = 2 * M * (k : ℝ) ^ 2 := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring
end Komlos
