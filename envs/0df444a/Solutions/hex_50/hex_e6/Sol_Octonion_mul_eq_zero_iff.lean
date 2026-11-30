-- Prove2me | solution 1 for Octonion.mul_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:36:13.838177+00:00
-- url     : https://prove2.me/submissions/808bcf22-acbe-42fb-a1be-ba1f4317213d

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_dc.hex_0d.Thm_Octonion_norm_multiplicative
attribute [local ext] Octonion.ext
attribute [local simp] Octonion.zero_coords
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.neg_coords

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution (a b : Octonion) :
    mul a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro hab
    have h_norm : norm_sq a * norm_sq b = 0 := by
      rw [← norm_multiplicative]
      have : ∀ i, (mul a b).coords i = 0 := fun i => by
        have := congr_arg (·.coords i) hab; simpa using this
      simp only [norm_sq, this, Fin.sum_univ_eight]; norm_num
    rcases mul_eq_zero.mp h_norm with ha | hb
    · left; ext i
      have h_le : (a.coords i) ^ 2 ≤ norm_sq a :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have : (a.coords i) ^ 2 = 0 := by linarith [sq_nonneg (a.coords i)]
      simpa [sq_eq_zero_iff] using this
    · right; ext i
      have h_le : (b.coords i) ^ 2 ≤ norm_sq b :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have : (b.coords i) ^ 2 = 0 := by linarith [sq_nonneg (b.coords i)]
      simpa [sq_eq_zero_iff] using this
  · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;> simp [mul]
end Octonion
