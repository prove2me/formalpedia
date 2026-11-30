-- Prove2me | solution 1 for Section4.RealForms.RealCuspForm.ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:52.037492+00:00
-- url     : https://prove2.me/submissions/66d4b0e3-b2e4-4aa6-9114-d393aa96b529

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.QExpansion
import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Theorems.hex_61.hex_eb.Thm_Section4_RealForms_RealCuspForm_coe_toRealModularForm
import Theorems.hex_bb.hex_31.Thm_Section4_RealForms_RealCuspForm_coeff_toRealModularForm
import Theorems.hex_0d.hex_6c.Thm_Section4_RealForms_RealCuspForm_toRealModularForm_injective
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
theorem _root_.solution {f g : RealCuspForm k} (hfg : ∀ n, coeff f n = coeff g n) : f = g := by
  apply toRealModularForm_injective
  apply RealModularForm.ext
  intro n
  simpa using hfg n
end Section4.RealForms.RealCuspForm
