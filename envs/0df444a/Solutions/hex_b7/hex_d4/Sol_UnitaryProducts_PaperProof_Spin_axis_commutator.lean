-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.axis_commutator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:26:55.330668+00:00
-- url     : https://prove2.me/submissions/7fa36cff-9842-4b09-92fa-b0984e960e52

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_dd.hex_4f.Def_UnitaryProducts_PaperProof_SpinProse
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Real Matrix
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (a b : ℝ) :
    axis a * axis b - axis b * axis a = (2 * I * Real.sin (b - a) : ℂ) • Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axis, X, Y, Z, Real.sin_sub] <;> ring
end UnitaryProducts.PaperProof.Spin
