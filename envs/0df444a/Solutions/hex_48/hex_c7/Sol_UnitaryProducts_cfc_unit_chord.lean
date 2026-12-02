-- Prove2me | solution 1 for UnitaryProducts.cfc_unit_chord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:05.257003+00:00
-- url     : https://prove2.me/submissions/875cb430-c57d-4584-bad9-44f4ae29aa80

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts
theorem _root_.solution {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    [IsStarNormal V] (t : ℝ) :
    cfc (fun z : ℂ ↦ 1 + t • (z - 1)) V = 1 + t • (V - 1) := by
  rw [cfc_const_add (p := IsStarNormal) 1 (fun z : ℂ ↦ t • (z - 1)) V (by fun_prop) inferInstance,
    cfc_smul t (fun z : ℂ ↦ z - 1) V (by fun_prop),
    cfc_sub (fun z : ℂ ↦ z) (fun _ ↦ 1) V,
    cfc_id' ℂ V, cfc_const (p := IsStarNormal) 1 V]
  simp only [map_one]
end UnitaryProducts
