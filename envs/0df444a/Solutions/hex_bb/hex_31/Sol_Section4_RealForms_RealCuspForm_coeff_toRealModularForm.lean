-- Prove2me | solution 1 for Section4.RealForms.RealCuspForm.coeff_toRealModularForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:03.564652+00:00
-- url     : https://prove2.me/submissions/ce3e05fa-aa60-4534-b73e-58a43013bfa8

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
theorem _root_.solution (f : RealCuspForm k) (n : ℕ) :
    RealModularForm.coeff (toRealModularForm f) n = coeff f n :=
  rfl
end Section4.RealForms.RealCuspForm
