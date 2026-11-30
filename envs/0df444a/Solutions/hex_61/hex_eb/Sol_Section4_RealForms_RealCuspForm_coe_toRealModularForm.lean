-- Prove2me | solution 1 for Section4.RealForms.RealCuspForm.coe_toRealModularForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:02.123647+00:00
-- url     : https://prove2.me/submissions/cbd5cfe8-e066-4e8e-8c71-c1e28c2fb363

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.QExpansion
import Definitions.hex_c1.hex_c8.Def_Section4_RealForms

set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
variable (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ) (h : ℝ)
open Section4.RealForms.RealCuspForm
variable {k : ℤ}
namespace Section4.RealForms.RealCuspForm
theorem _root_.solution (f : RealCuspForm k) :
    (toRealModularForm f : ModularForm 𝒮ℒ k) =
      CuspForm.toModularFormₗ (f : CuspForm 𝒮ℒ k) :=
  rfl
end Section4.RealForms.RealCuspForm
