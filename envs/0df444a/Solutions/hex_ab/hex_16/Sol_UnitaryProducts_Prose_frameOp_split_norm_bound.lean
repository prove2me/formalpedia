-- Prove2me | solution 1 for UnitaryProducts.Prose.frameOp_split_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:31:51.940227+00:00
-- url     : https://prove2.me/submissions/41e4b4ea-828c-4272-862b-228573f587ad

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Theorems.hex_ab.hex_46.Thm_UnitaryProducts_Corrector_frameLip_nonneg
public import Theorems.hex_01.hex_35.Thm_UnitaryProducts_Corrector_norm_positiveFrameSeries_sub_le
public import Theorems.hex_2b.hex_c4.Thm_UnitaryProducts_adL_apply
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_f4.hex_1a.Thm_UnitaryProducts_norm_adL_apply_le
public import Theorems.hex_fb.hex_e5.Thm_UnitaryProducts_norm_frameOp_le
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution [NeZero d] {Ω Ω' D D' : 𝕄} {c c' w : ℝ}
    (hw : w < 2 * Real.pi) (hwidth : ‖Ω - (c : ℂ) • 1‖ ≤ w / 2)
    (hwidth' : ‖Ω' - (c' : ℂ) • 1‖ ≤ w / 2) :
    ‖frameOp Ω' (D' - D)‖ +
      ‖(positiveFrameSeries (adL Ω') - positiveFrameSeries (adL Ω)) D‖ ≤
      frameBound w * ‖D' - D‖ + 2 * frameLip w * ‖Ω' - Ω‖ * ‖D‖ := by
  have ha : ‖adL Ω‖ ≤ w := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith [(norm_nonneg _).trans hwidth])
    intro E
    exact (norm_adL_apply_le Ω E (c : ℂ)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg E))
  have ha' : ‖adL Ω'‖ ≤ w := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith [(norm_nonneg _).trans hwidth'])
    intro E
    exact (norm_adL_apply_le Ω' E (c' : ℂ)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg E))
  have hd : ‖adL Ω' - adL Ω‖ ≤ 2 * ‖Ω' - Ω‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro E
    have he : (adL Ω' - adL Ω) E = adL (Ω' - Ω) E := by
      simp only [ContinuousLinearMap.sub_apply, adL_apply, sub_mul, mul_sub]
      abel
    rw [he]
    simpa only [zero_smul, sub_zero] using norm_adL_apply_le (Ω' - Ω) E 0
  have hL : ‖positiveFrameSeries (adL Ω') - positiveFrameSeries (adL Ω)‖ ≤
      frameLip w * (2 * ‖Ω' - Ω‖) :=
    (norm_positiveFrameSeries_sub_le (a := adL Ω') (b := adL Ω) ha' ha hw).trans
      (mul_le_mul_of_nonneg_left hd
        (frameLip_nonneg (by linarith [(norm_nonneg _).trans hwidth])))
  apply add_le_add (norm_frameOp_le hw hwidth')
  calc
    _ ≤ ‖positiveFrameSeries (adL Ω') - positiveFrameSeries (adL Ω)‖ * ‖D‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (frameLip w * (2 * ‖Ω' - Ω‖)) * ‖D‖ :=
      mul_le_mul_of_nonneg_right hL (norm_nonneg D)
    _ = _ := by ring
end UnitaryProducts.Prose
