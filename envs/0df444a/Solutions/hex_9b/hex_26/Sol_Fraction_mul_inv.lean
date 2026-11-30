-- Prove2me | solution 1 for Fraction.mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:33.793142+00:00
-- url     : https://prove2.me/submissions/925a038c-078e-486a-b309-369070d75a3f

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe

set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction
namespace Fraction
theorem _root_.solution {i n : ℕ} (i_pos : 0 < i) (hi_n : i ≤ n) :
    (Fraction (lt_of_lt_of_le i_pos hi_n) hi_n) * (ofPos i_pos) = (ofPos (lt_of_lt_of_le i_pos hi_n)) := by
  apply Subtype.coe_inj.mp
  simp
  calc (i : ℝ)/n * (↑i)⁻¹
    _ = (i * (↑i)⁻¹)/↑n  := div_mul_eq_mul_div (i : ℝ) n i⁻¹
    _ = 1/n              := by rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt i_pos))]
    _ = (↑n)⁻¹           := one_div (n : ℝ)
end Fraction
