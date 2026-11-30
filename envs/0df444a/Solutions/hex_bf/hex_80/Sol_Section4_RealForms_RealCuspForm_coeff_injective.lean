-- Prove2me | solution 1 for Section4.RealForms.RealCuspForm.coeff_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:49:06.003915+00:00
-- url     : https://prove2.me/submissions/fa9e4b71-82e8-47d7-808e-47138af921af

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.QExpansion
import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Theorems.hex_61.hex_eb.Thm_Section4_RealForms_RealCuspForm_coe_toRealModularForm
import Theorems.hex_bb.hex_31.Thm_Section4_RealForms_RealCuspForm_coeff_toRealModularForm
import Theorems.hex_75.hex_54.Thm_Section4_RealForms_RealCuspForm_ext
attribute [local simp] Section4.RealForms.RealCuspForm.coe_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_toRealModularForm

set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
variable (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ) (h : ℝ)
open Section4.RealForms.RealCuspForm
variable {k : ℤ}
namespace Section4.RealForms.RealCuspForm
theorem _root_.solution : Function.Injective (fun f : RealCuspForm k ↦ coeff f) := by
  intro f g h
  exact ext fun n ↦ congrFun h n
end Section4.RealForms.RealCuspForm
