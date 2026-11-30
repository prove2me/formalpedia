-- Prove2me | solution 1 for PeterfalviProblem.Paley.eq_or_of_sub_inv_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:44:41.412853+00:00
-- url     : https://prove2.me/submissions/cb683fa0-3558-4a1d-bbaa-f9f7e00058da

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
namespace PeterfalviProblem.Paley
theorem _root_.solution {u w : Fˣ}
    (h : ((u : F) - (u : F)⁻¹) ^ 2 = ((w : F) - (w : F)⁻¹) ^ 2) :
    u = w ∨ u = -w ∨ u = w⁻¹ ∨ u = -w⁻¹ := by
  have hu0 : (u : F) ≠ 0 := u.ne_zero
  have hw0 : (w : F) ≠ 0 := w.ne_zero
  -- clear denominators: `((u² - 1) w)² = ((w² - 1) u)²`
  have e1 : ((u : F) - (u : F)⁻¹) * (u : F) = (u : F) ^ 2 - 1 := by field_simp
  have e2 : ((w : F) - (w : F)⁻¹) * (w : F) = (w : F) ^ 2 - 1 := by field_simp
  have hpoly : (((u : F) ^ 2 - 1) * (w : F)) ^ 2 = (((w : F) ^ 2 - 1) * (u : F)) ^ 2 := by
    calc (((u : F) ^ 2 - 1) * (w : F)) ^ 2
        = (((u : F) - (u : F)⁻¹) * ((u : F) * (w : F))) ^ 2 := by rw [← e1]; ring
      _ = (((w : F) - (w : F)⁻¹) * ((u : F) * (w : F))) ^ 2 := by rw [mul_pow, mul_pow, h]; ring
      _ = (((w : F) ^ 2 - 1) * (u : F)) ^ 2 := by rw [← e2]; ring
  -- `((u - w)(uw + 1)) · ((u + w)(uw - 1)) = 0`
  have hfac : (((u : F) - (w : F)) * ((u : F) * (w : F) + 1)) *
      (((u : F) + (w : F)) * ((u : F) * (w : F) - 1)) = 0 := by linear_combination hpoly
  rcases mul_eq_zero.mp hfac with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl (Units.ext (by linear_combination h2))
    · -- `u w = -1`, i.e. `u = -w⁻¹`
      refine Or.inr (Or.inr (Or.inr (Units.ext ?_)))
      have huw : (u : F) * (w : F) = -1 := by linear_combination h2
      simp only [Units.val_neg, Units.val_inv_eq_inv_val]
      calc (u : F) = (u : F) * (w : F) * (w : F)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one]
        _ = -(w : F)⁻¹ := by rw [huw]; ring
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · refine Or.inr (Or.inl (Units.ext ?_))
      push_cast
      linear_combination h2
    · -- `u w = 1`, i.e. `u = w⁻¹`
      refine Or.inr (Or.inr (Or.inl (Units.ext ?_)))
      have huw : (u : F) * (w : F) = 1 := by linear_combination h2
      simp only [Units.val_inv_eq_inv_val]
      calc (u : F) = (u : F) * (w : F) * (w : F)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one]
        _ = (w : F)⁻¹ := by rw [huw, one_mul]
end PeterfalviProblem.Paley
