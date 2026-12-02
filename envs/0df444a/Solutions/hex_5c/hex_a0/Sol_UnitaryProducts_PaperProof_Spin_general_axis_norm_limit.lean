-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.general_axis_norm_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:30:07.312763+00:00
-- url     : https://prove2.me/submissions/720ffff3-fff5-40a3-bff0-572afece737c

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_84.hex_88.Thm_UnitaryProducts_PaperProof_Spin_angleAxis_derivative
public import Theorems.hex_97.hex_04.Thm_UnitaryProducts_PaperProof_Spin_stepAngle_derivative
public import Theorems.hex_2e.hex_6a.Thm_UnitaryProducts_PaperProof_Spin_scaled_curve_limit
public import Theorems.hex_89.hex_c5.Thm_UnitaryProducts_PaperProof_Spin_norm_Z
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
set_option maxHeartbeats 1000000
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) (θ : ℝ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) * ‖angleAxis (stepAngle ω (θ / (2 * T))) -
      angleAxis (Real.arctan (θ / (ω * T)))‖) atTop
      (𝓝 (|θ| * (1 / (2 * Real.sin (ω / 2)) - 1 / ω))) := by
  have hs : 0 < Real.sin (ω / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  let a := 1 / (2 * Real.sin (ω / 2)) - 1 / ω
  have ha : 0 ≤ a := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    linarith [Real.sin_le (by positivity : 0 ≤ ω / 2)]
  let f := fun ε : ℝ ↦ angleAxis (stepAngle ω (ε / 2)) -
    angleAxis (Real.arctan (ε / ω))
  have hd1 : HasDerivAt (fun ε : ℝ ↦ stepAngle ω (ε / 2))
      (1 / (2 * Real.sin (ω / 2))) 0 :=
    (((stepAngle_derivative ω).comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)
      (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  have hd2 : HasDerivAt (fun ε : ℝ ↦ Real.arctan (ε / ω)) (1 / ω) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const ω).arctan
  have hd : HasDerivAt f ((-a) • Z) 0 := by
    refine (((angleAxis_derivative hd1 (by simp [stepAngle])).sub
      (angleAxis_derivative hd2 (by simp))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [← sub_smul]
    congr 1
    dsimp [a]
    ring
  have hf0 : f 0 = 0 := by simp [f, stepAngle]
  have hh := (scaled_curve_limit hd θ).norm
  simp only [hf0, sub_zero, norm_smul, Real.norm_eq_abs, norm_Z, mul_one,
    abs_neg, abs_of_nonneg ha, Nat.abs_cast] at hh
  convert hh using 1
  funext T
  dsimp [f]
  rw [show θ / (2 * (T : ℝ)) = θ / T / 2 by ring,
    show θ / (ω * (T : ℝ)) = θ / T / ω by ring]
end UnitaryProducts.PaperProof.Spin
