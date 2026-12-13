-- Prove2me | solution 1 for ElliottHalberstam.norm_gaussSum_sq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:15:23.813047+00:00
-- url     : https://prove2.me/submissions/8ea8b4ec-64a0-4626-b4c2-d868bc2a164e

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters
import Theorems.hex_5f.hex_d1.Thm_ElliottHalberstam_parseval_zmod

section
open Finset

namespace ElliottHalberstam

section zmod

variable {q : ℕ} [NeZero q]

theorem sum_stdAddChar_mul_char {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (k : ZMod q) :
    ∑ j : ZMod q, ZMod.stdAddChar (-(j * k)) * χ j =
      χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar := by
  have h := hχ.fourierTransform_eq_inv_mul_gaussSum k
  rw [ZMod.dft_apply] at h
  simpa only [smul_eq_mul] using h

end zmod

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = q := by
  have h1 := parseval_zmod (fun j ↦ χ j)
  simp_rw [sum_stdAddChar_mul_char hχ, norm_mul, mul_pow] at h1
  have h2 : ∑ k : ZMod q, ‖χ⁻¹ (-k)‖ ^ 2 = ∑ j : ZMod q, ‖χ j‖ ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod q)) fun k ↦ ‖χ⁻¹ (-k)‖ ^ 2]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [Equiv.neg_apply, neg_neg]
    rw [← MulChar.star_apply', norm_star]
  have hP : 0 < ∑ j : ZMod q, ‖χ j‖ ^ 2 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (fun j _ ↦ sq_nonneg ‖χ j‖) (mem_univ 1))
    simp
  rw [← sum_mul, h2] at h1
  have h3 : (∑ j : ZMod q, ‖χ j‖ ^ 2) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 =
      (∑ j : ZMod q, ‖χ j‖ ^ 2) * q := by rw [h1]; ring
  exact mul_left_cancel₀ hP.ne' h3
