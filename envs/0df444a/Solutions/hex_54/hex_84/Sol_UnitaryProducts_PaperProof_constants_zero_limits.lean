-- Prove2me | solution 1 for UnitaryProducts.PaperProof.constants_zero_limits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:40.999177+00:00
-- url     : https://prove2.me/submissions/c5dd7c6e-8aa8-4947-8007-2035368da0c6

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Theorems.hex_eb.hex_29.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameMult
public import Theorems.hex_41.hex_44.Thm_UnitaryProducts_Separation_analyticAt_frameMult_zero
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    Tendsto cellConstant (𝓝 (0 : ℝ)) (𝓝 (1 / 24)) ∧
    Tendsto (fun w : ℝ ↦ if w = 0 then 1 else (w / 2) / Real.sin (w / 2))
      (𝓝 0) (𝓝 1) := by
  have hframe := UnitaryProducts.Separation.analyticAt_frameMult_zero.continuousAt
  have hhalf : ContinuousAt (fun w : ℝ ↦ w / 2) 0 :=
    continuousAt_id.div_const 2
  have hframe_half : ContinuousAt (fun w : ℝ ↦ frameMult (w / 2)) 0 :=
    hframe.comp_of_eq hhalf (by simp)
  have hcell : ContinuousAt (fun w : ℝ ↦ frameMult w - frameMult (w / 2) / 2) 0 :=
    hframe.sub (hframe_half.div_const 2)
  have hcell_eq : cellConstant =ᶠ[𝓝 (0 : ℝ)]
      (fun w ↦ frameMult w - frameMult (w / 2) / 2) := by
    filter_upwards [eventually_abs_sub_lt (0 : ℝ) (by positivity : 0 < 2 * π)] with w hw
    exact cellConstant_eq_frameMult (by simpa only [sub_zero] using hw)
  have hsinc : ContinuousAt (fun w : ℝ ↦ Real.sinc (w / 2)) 0 :=
    Real.continuous_sinc.continuousAt.comp (by simpa only [zero_div] using hhalf)
  have hsinc_ne : Real.sinc ((0 : ℝ) / 2) ≠ 0 := by simp
  have hkappa := (hsinc.inv₀ hsinc_ne).tendsto
  refine ⟨?_, ?_⟩
  · have h0 : cellConstant 0 = 1 / 24 := by simp [cellConstant]
    rw [← h0]
    exact (hcell.congr_of_eventuallyEq hcell_eq).tendsto
  · have hkappa_eq (w : ℝ) : (Real.sinc (w / 2))⁻¹ =
        if w = 0 then 1 else (w / 2) / Real.sin (w / 2) := by
      by_cases hw : w = 0
      · simp [hw]
      · rw [if_neg hw, Real.sinc_of_ne_zero (div_ne_zero hw (by norm_num)), inv_div]
    have hkappa_fun : (fun w ↦ Real.sinc (w / 2))⁻¹ =
        (fun w ↦ if w = 0 then 1 else (w / 2) / Real.sin (w / 2)) := by
      ext w
      exact hkappa_eq w
    rw [hkappa_fun] at hkappa
    simpa using hkappa
end UnitaryProducts.PaperProof
