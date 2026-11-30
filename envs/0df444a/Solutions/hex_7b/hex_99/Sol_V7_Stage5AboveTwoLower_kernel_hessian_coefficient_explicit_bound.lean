-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.kernel_hessian_coefficient_explicit_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:37.164124+00:00
-- url     : https://prove2.me/submissions/76ac56f1-ec49-4794-9e41-b5bfcc39724e

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Theorems.hex_c3.hex_29.Thm_V7_Stage5AboveTwoLower_kernel_hessian_coefficient_lt_five_mul_r0

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    4 * kernelTheta p d * (kernelR0 p d - 1) ≤
      (if p ≤ 3 * Real.log d then 5 * p
       else 15 * Real.exp (2 / 3) * Real.log d) := by
  have hcoeff := kernel_hessian_coefficient_lt_five_mul_r0 hp hd
  by_cases hregime : p ≤ 3 * Real.log d
  · rw [if_pos hregime]
    rw [kernelR0, min_eq_left hregime] at hcoeff
    rw [kernelR0, min_eq_left hregime]
    exact hcoeff.le
  · rw [if_neg hregime]
    have hr0 : kernelR0 p d = 3 * Real.log d := by
      rw [kernelR0, min_eq_right (le_of_not_ge hregime)]
    rw [hr0] at hcoeff
    rw [hr0]
    have hlog : 0 ≤ Real.log d := by
      exact Real.log_nonneg (by exact_mod_cast hd.trans' (by decide : 1 ≤ 2))
    have hexp : 1 ≤ Real.exp (2 / 3 : ℝ) := Real.one_le_exp (by norm_num)
    have hscaled := mul_le_mul_of_nonneg_right hexp hlog
    nlinarith
end V7.Stage5AboveTwoLower
