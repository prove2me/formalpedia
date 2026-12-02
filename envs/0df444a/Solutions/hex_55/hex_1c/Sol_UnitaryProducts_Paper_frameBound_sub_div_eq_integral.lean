-- Prove2me | solution 1 for UnitaryProducts.Paper.frameBound_sub_div_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:34:31.330856+00:00
-- url     : https://prove2.me/submissions/0fb48908-ff93-4dbc-9af5-d4627bc1bdf1

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5c.hex_91.Def_UnitaryProducts_Walks_SharpComparison
public import Theorems.hex_93.hex_53.Thm_UnitaryProducts_Corrector_frameBound_zero
public import Theorems.hex_ab.hex_46.Thm_UnitaryProducts_Corrector_frameLip_nonneg
public import Theorems.hex_2a.hex_23.Thm_UnitaryProducts_Corrector_frameLip_zero
public import Theorems.hex_ee.hex_45.Thm_UnitaryProducts_Corrector_hasDerivAt_frameBound
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts
namespace UnitaryProducts.Paper
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (frameBound w - 1/12)/w = ∫ t in (0:ℝ)..1, frameLip (t*w) := by
  rcases eq_or_lt_of_le hw0 with h | h
  · -- At `w = 0` both sides are `0`: `x / 0 = 0`, and `𝒩'(0) = 0`.
    subst h
    simp only [div_zero, mul_zero, frameLip_zero, intervalIntegral.integral_zero]
  · have hw' : w ≠ 0 := h.ne'
    rw [intervalIntegral.integral_comp_mul_right frameLip hw', zero_mul, one_mul, smul_eq_mul]
    have hder : ∀ x ∈ uIcc (0:ℝ) w, HasDerivAt frameBound (frameLip x) x := by
      intro x hx
      rw [uIcc_of_le hw0] at hx
      exact hasDerivAt_frameBound (by rw [abs_of_nonneg hx.1]; linarith [hx.2])
    have hint : IntervalIntegrable frameLip volume 0 w := by
      refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := frameBound)
        (fun x hx ↦ (hder x hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [min_eq_left hw0, max_eq_right hw0] at hx
        exact hder x (by rw [uIcc_of_le hw0]; exact Ioo_subset_Icc_self hx)
      · rw [min_eq_left hw0, max_eq_right hw0] at hx
        exact frameLip_nonneg hx.1.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, frameBound_zero]
    field_simp
end UnitaryProducts.Paper
