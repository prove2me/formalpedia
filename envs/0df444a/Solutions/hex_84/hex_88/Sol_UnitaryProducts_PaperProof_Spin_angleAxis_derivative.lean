-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.angleAxis_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:27:54.647433+00:00
-- url     : https://prove2.me/submissions/1b344a33-1638-41f7-8a73-79d1eae87d80

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {α : ℝ → ℝ} {a : ℝ}
    (hα : HasDerivAt α a 0) (hzero : α 0 = 0) :
    HasDerivAt (fun ε ↦ angleAxis (α ε)) ((-a) • Z) 0 := by
  have hc : HasDerivAt (fun ε ↦ Real.cos (α ε)) 0 0 := by
    simpa only [hzero, Real.sin_zero, neg_zero, zero_mul] using hα.cos
  have hs : HasDerivAt (fun ε ↦ Real.sin (α ε)) a 0 := by
    simpa only [hzero, Real.cos_zero, one_mul] using hα.sin
  refine (((hc.smul_const X).sub (hs.smul_const Z)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ by simp [angleAxis, xz, sub_eq_add_neg, neg_smul])).congr_deriv ?_
  simp [neg_smul]
end UnitaryProducts.PaperProof.Spin
