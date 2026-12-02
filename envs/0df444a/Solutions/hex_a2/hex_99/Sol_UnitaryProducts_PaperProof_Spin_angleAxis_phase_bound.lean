-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.angleAxis_phase_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:29:20.270498+00:00
-- url     : https://prove2.me/submissions/90296b5a-f592-4d9d-a124-7ad6fba67f9c

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_4a.hex_cf.Thm_UnitaryProducts_PaperProof_Spin_angleAxis_rotation
public import Theorems.hex_58.hex_77.Thm_UnitaryProducts_PaperProof_Spin_angleAxis_norm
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
theorem _root_.solution (α r t : ℝ) :
    ‖evol (angleAxis α) r - evol (angleAxis α) t‖ ≤ 2 * |r - t| := by
  rw [angleAxis_rotation, angleAxis_rotation]
  have he : (Real.cos r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (I * Real.sin r : ℂ) • angleAxis α -
      ((Real.cos t : ℂ) • 1 - (I * Real.sin t : ℂ) • angleAxis α) =
      ((Real.cos r - Real.cos t : ℝ) : ℂ) • 1 -
        (I * ((Real.sin r - Real.sin t : ℝ) : ℂ)) • angleAxis α := by
    push_cast
    simp only [sub_smul, mul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖((Real.cos r - Real.cos t : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ +
        ‖(I * ((Real.sin r - Real.sin t : ℝ) : ℂ)) • angleAxis α‖ := norm_sub_le _ _
    _ = |Real.cos r - Real.cos t| + |Real.sin r - Real.sin t| := by
      simp only [norm_smul, norm_one, mul_one, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, one_mul, angleAxis_norm]
    _ ≤ 2 * |r - t| := by linarith [Real.abs_cos_sub_cos_le r t, Real.abs_sin_sub_sin_le r t]
end UnitaryProducts.PaperProof.Spin
