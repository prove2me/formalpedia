-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_3_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:13:49.809617+00:00
-- url     : https://prove2.me/submissions/f6ce6f92-6f18-4d2c-935e-ee0a261b429b

import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Theorems.hex_90.hex_a8.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_a
import Definitions.hex_a3.hex_f3.Def_RNotes_P2M_PartI_cubic_cf_H_r2
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_3_2_b`

Title: Cubic reciprocity b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.3.2, p. 98, eq. (3.3.25).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

set_option maxHeartbeats 1000000

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
set_option maxHeartbeats 1000000
theorem solution (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (h : α * β = 1) :
    (ch03CubicConverges ((ch03SignedRoot (-(Real.exp ((-Real.pi) * α)))) : ℂ)) ∧
    (ch03CubicConverges ((ch03SignedRoot (-(Real.exp ((-Real.pi) * β)))) : ℂ)) ∧
    ((1 - 2 * ch03CubicReal (-Real.exp (-Real.pi * α))) * (1 - 2 * ch03CubicReal (-Real.exp (-Real.pi * β))) = 3) := by
  have hconvα : ch03CubicConverges ((ch03SignedRoot (-(Real.exp ((-Real.pi) * α)))) : ℂ) := by
    have hroot : ch03SignedRoot (-(Real.exp ((-Real.pi) * α))) = -Real.exp (-Real.pi * α / 3) := by
      have h := (signed_root_exp (c := Real.pi * α) (by positivity)).2
      convert h using 2 <;> ring
    rw [hroot]
    have hnorm : ‖((-Real.exp (-Real.pi * α / 3) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    exact (entry_3_3_1_a _ hnorm).1
  have hconvβ : ch03CubicConverges ((ch03SignedRoot (-(Real.exp ((-Real.pi) * β)))) : ℂ) := by
    have hroot : ch03SignedRoot (-(Real.exp ((-Real.pi) * β))) = -Real.exp (-Real.pi * β / 3) := by
      have h := (signed_root_exp (c := Real.pi * β) (by positivity)).2
      convert h using 2 <;> ring
    rw [hroot]
    have hnorm : ‖((-Real.exp (-Real.pi * β / 3) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    exact (entry_3_3_1_a _ hnorm).1
  have hmain : (1 - 2 * ch03CubicReal (-Real.exp (-Real.pi * α))) * (1 - 2 * ch03CubicReal (-Real.exp (-Real.pi * β))) = 3 := by
    set x : ℝ := Real.exp (-Real.pi * α / 3) with hxdef
    set y : ℝ := Real.exp (-Real.pi * β / 3) with hydef
    have hx0 : 0 < x := by rw [hxdef]; positivity
    have hx1 : x < 1 := by
      rw [hxdef, Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    have hy0 : 0 < y := by rw [hydef]; positivity
    have hy1 : y < 1 := by
      rw [hydef, Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    have hbridgeα : 1 - 2 * ch03CubicReal (-Real.exp (-Real.pi * α)) = phiR x / phiR (x^9) := by
      have hroot : ch03SignedRoot (-Real.exp (-Real.pi * α)) = -x := by
        rw [hxdef]
        have h := (signed_root_exp (c := Real.pi * α) (by positivity)).2
        convert h using 2 <;> ring
      unfold ch03CubicReal
      rw [hroot]
      have h := theta_bridge_real hx0 hx1
      simpa using h
    have hbridgeβ : 1 - 2 * ch03CubicReal (-Real.exp (-Real.pi * β)) = phiR y / phiR (y^9) := by
      have hroot : ch03SignedRoot (-Real.exp (-Real.pi * β)) = -y := by
        rw [hydef]
        have h := (signed_root_exp (c := Real.pi * β) (by positivity)).2
        convert h using 2 <;> ring
      unfold ch03CubicReal
      rw [hroot]
      have h := theta_bridge_real hy0 hy1
      simpa using h
    rw [hbridgeα, hbridgeβ]
    have hxpow : x^9 = Real.exp (-3 * Real.pi / β) := by
      rw [hxdef]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hα.ne', hβ.ne']
      linear_combination -9 * h
    have hypow : y^9 = Real.exp (-3 * Real.pi / α) := by
      rw [hydef]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hα.ne', hβ.ne']
      linear_combination -9 * h
    have hxinv' : phiR x = (α/3)^(-1/2 : ℝ) * phiR (Real.exp (-3 * Real.pi / α)) := by
      rw [hxdef]
      have h := phiR_inversion (z := α/3) (by positivity)
      convert h using 2 <;> ring
    have hyinv' : phiR y = (β/3)^(-1/2 : ℝ) * phiR (Real.exp (-3 * Real.pi / β)) := by
      rw [hydef]
      have h := phiR_inversion (z := β/3) (by positivity)
      convert h using 2 <;> ring
    rw [hxinv', hyinv', hxpow, hypow]
    have hX : phiR (Real.exp (-3 * Real.pi / α)) ≠ 0 := by
      apply (phiR_summable_pos (by positivity) ?_).2.ne'
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hα
    have hY : phiR (Real.exp (-3 * Real.pi / β)) ≠ 0 := by
      apply (phiR_summable_pos (by positivity) ?_).2.ne'
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hβ
    have key : (α/3)^(-1/2 : ℝ) * (β/3)^(-1/2 : ℝ) = 3 := by
      rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm, h]
      rw [show (1:ℝ) / (3 * 3) = (3:ℝ)^(-2 : ℝ) by
            rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num]
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)]
      rw [show ((-2:ℝ) * (-1/2)) = 1 by norm_num, Real.rpow_one]
    calc _ = ((α/3)^(-1/2 : ℝ) * (β/3)^(-1/2 : ℝ)) *
              ((phiR (Real.exp (-3 * Real.pi / α)) / phiR (Real.exp (-3 * Real.pi / α))) *
               (phiR (Real.exp (-3 * Real.pi / β)) / phiR (Real.exp (-3 * Real.pi / β)))) := by
          ring
      _ = 3 := by rw [key, div_self hX, div_self hY]; norm_num
  exact ⟨hconvα, hconvβ, hmain⟩
