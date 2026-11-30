-- Prove2me | solution 1 for SZ.floor_witXi_sqrtThree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T03:04:05.69486+00:00
-- url     : https://prove2.me/submissions/cfec1e6d-0b70-4d61-bd13-093a438e5f7e

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Definitions.hex_49.hex_5a.Def_SZ_CoverGame
import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
import Theorems.hex_60.hex_ed.Thm_SZ_isDigits_digitY
import Theorems.hex_4d.hex_be.Thm_SZ_coupling
import Theorems.hex_bb.hex_7b.Thm_SZ_exists_digitB_eq_two
import Theorems.hex_06.hex_31.Thm_SZ_floor_add_digitReal_mul_pow


set_option autoImplicit false
open SZ
namespace SZ
theorem _root_.solution : ⌊witXi * Real.sqrt 3⌋ = 2 := by
  obtain ⟨i₀, hi₀, hz⟩ := exists_digitB_eq_two 0
  have hsmall : digitY i₀ ≤ ((3 : ℕ) : ℤ) - 2 := by simp [digitY, hz]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hval : witXi * Real.sqrt 3
      = (((2 : ℤ) : ℝ) + digitReal 3 digitY) * ((3 : ℕ) : ℝ) ^ 0 := by
    rw [witXi, show (4 + witX) / 3 = Real.sqrt 3 * (2 + witY) / 3 by rw [coupling], witY]
    push_cast
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  rw [hval, floor_add_digitReal_mul_pow isDigits_digitY 2 0 hi₀ hsmall]
  simp
end SZ
