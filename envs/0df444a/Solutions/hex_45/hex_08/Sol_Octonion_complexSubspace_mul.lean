-- Prove2me | solution 1 for Octonion.complexSubspace_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:34:04.409446+00:00
-- url     : https://prove2.me/submissions/53b89aa5-fbbb-4c65-a2bd-2f236a5dd21b

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_5e.hex_11.Thm_P2M_Octonion_mul_one__9fa469e80662
import Theorems.hex_e6.hex_c8.Thm_P2M_Octonion_one_mul__be3dd2153474
import Theorems.hex_d8.hex_a3.Thm_P2M_Octonion_mul_add__effb73c1c396
import Theorems.hex_f6.hex_91.Thm_P2M_Octonion_add_mul__980d15427667
import Theorems.hex_b2.hex_79.Thm_Octonion_smul_mul
import Theorems.hex_ea.hex_d7.Thm_P2M_Octonion_mul_smul__e13f1e4f48d6
import Theorems.hex_da.hex_d6.Thm_Octonion_mul_unit_imag_sq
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
theorem _root_.solution (J : ComplexStructure) (a b : Octonion)
    (ha : a ∈ complexSubspace J) (hb : b ∈ complexSubspace J) :
    mul a b ∈ complexSubspace J := by
  obtain ⟨r₁, s₁, rfl⟩ := ha
  obtain ⟨r₂, s₂, rfl⟩ := hb
  simp only [mul_add', add_mul', smul_mul, mul_smul', mul_one', one_mul', mul_unit_imag_sq J]
  exact ⟨r₁ * r₂ - s₁ * s₂, r₁ * s₂ + s₁ * r₂, by
    ext i; simp only [add_coords, smul_coords, neg_coords, one]; ring⟩
end Octonion
