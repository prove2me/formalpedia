-- Prove2me | solution 1 for BN.fKernel_convexOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:59:05.205522+00:00
-- url     : https://prove2.me/submissions/9785e70f-8a61-4db3-ac7a-1e60d5ca89dd

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Theorems.hex_bf.hex_9d.Thm_BN_fKernel_eq_sq
import Theorems.hex_d0.hex_00.Thm_BN_fKernel_eq_linear

set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution {x : ℝ} (hx : 0 ≤ x) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fKernel x) := by
  refine convexOn_of_slope_mono_adjacent (convex_Ici 0) ?_
  intro a b c ha hc hab hbc
  have ha0 : 0 ≤ a := mem_Ici.mp ha
  have hab0 : 0 < b - a := sub_pos.mpr hab
  have hbc0 : 0 < c - b := sub_pos.mpr hbc
  rw [div_le_div_iff₀ hab0 hbc0]
  rcases le_or_gt c x with hcx | hxc
  · have hax : a ≤ x := hab.le.trans (hbc.le.trans hcx)
    have hbx : b ≤ x := hbc.le.trans hcx
    rw [fKernel_eq_sq hax, fKernel_eq_sq hbx, fKernel_eq_sq hcx]
    have hL : (b ^ 2 - a ^ 2) * (c - b) = (b - a) * (c - b) * (a + b) := by ring
    have hR : (c ^ 2 - b ^ 2) * (b - a) = (b - a) * (c - b) * (b + c) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hab0.le hbc0.le)
  · rcases le_or_gt x a with hxa | hax
    · have hxb : x ≤ b := hxa.trans hab.le
      have hxc' : x ≤ c := hxa.trans (hab.le.trans hbc.le)
      rw [fKernel_eq_linear hxa, fKernel_eq_linear hxb, fKernel_eq_linear hxc']
      ring_nf
      nlinarith
    · rcases le_or_gt b x with hbx | hxb
      · have hax' : a ≤ x := hax.le
        rw [fKernel_eq_sq hax', fKernel_eq_sq hbx, fKernel_eq_linear hxc.le]
        have hL : (b ^ 2 - a ^ 2) * (c - b) = (b - a) * (a + b) * (c - b) := by ring
        rw [hL]
        have hcancel : (a + b) * (c - b) ≤ 2 * x * c - x ^ 2 - b ^ 2 := by
          have hneg : a + b - 2 * x ≤ 0 := by nlinarith
          have hcmp : (a + b - 2 * x) * c ≤ (a + b - 2 * x) * x :=
            mul_le_mul_of_nonpos_left hxc.le hneg
          nlinarith [sq_nonneg (x - a), sq_nonneg (x - b), hcmp]
        have h1 : (b - a) * (a + b) * (c - b) =
            (b - a) * ((a + b) * (c - b)) := by ring
        have h2 : (2 * x * c - x ^ 2 - b ^ 2) * (b - a) =
            (b - a) * (2 * x * c - x ^ 2 - b ^ 2) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hcancel hab0.le
      · have hax' : a ≤ x := hax.le
        have hxc' : x ≤ c := hxb.le.trans hbc.le
        rw [fKernel_eq_sq hax', fKernel_eq_linear hxb.le, fKernel_eq_linear hxc']
        nlinarith [sq_nonneg (x - a)]
end BN
