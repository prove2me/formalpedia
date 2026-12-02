-- Prove2me | solution 1 for UnitaryProducts.Prose.chord_arctan_antiderivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:44.461993+00:00
-- url     : https://prove2.me/submissions/2027b37c-1266-4621-be47-4751c80eedf2

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {w : ℝ} (hw0 : 0 < w) (hw : w < 2 * π) (v : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦ Real.arctan (v * Real.tan (w / 4)) /
        (Real.sin (w / 4) * Real.cos (w / 4)))
      (1 / (Real.cos (w / 4) ^ 2 + Real.sin (w / 4) ^ 2 * v ^ 2)) v := by
  have hc : 0 < Real.cos (w / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hs : 0 < Real.sin (w / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have h := ((Real.hasDerivAt_arctan (v * Real.tan (w / 4))).comp v
    ((hasDerivAt_id v).mul_const (Real.tan (w / 4)))).div_const
      (Real.sin (w / 4) * Real.cos (w / 4))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [id_eq, one_mul]
  rw [Real.tan_eq_sin_div_cos]
  field_simp
end UnitaryProducts.Prose
