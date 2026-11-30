-- Prove2me | solution 1 for Section4.RealForms.RealModularForm.coeff_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:52.902744+00:00
-- url     : https://prove2.me/submissions/25523005-b290-4459-8224-97f796f67a7e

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
open Section4.RealForms.RealModularForm
variable {k : ℤ}
namespace Section4.RealForms.RealModularForm
theorem _root_.solution : Function.Injective (fun f : RealModularForm k ↦ coeff f) := by
  intro f g h
  exact ext fun n ↦ congrFun h n
end Section4.RealForms.RealModularForm
