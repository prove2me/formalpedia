-- Prove2me | solution 1 for UnitaryProducts.Paper.regulated_corrected_product_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:35:10.351567+00:00
-- url     : https://prove2.me/submissions/74bca4f8-74c7-414e-b9a9-19e4c10de5ef

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Theorems.hex_06.hex_3d.Thm_P2M_UnitaryProducts_Prose_regulated_map__0a570e291027
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_3e.hex_a7.Thm_UnitaryProducts_Prose_regulated_sub
public import Theorems.hex_83.hex_0b.Thm_UnitaryProducts_Prose_regulated_mul

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {a b : ℝ} {K G U V Y Yd : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hUc : ContinuousOn U (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hYc : ContinuousOn Y (Icc a b)) (hYdr : IsRegulated Yd a b) :
    IsRegulated (fun t ↦ star (U t) * (Yd t + I • (K t * Y t - Y t * G t)) * V t) a b := by
  have hYr := Prose.regulated_of_continuousOn hYc
  have hc := Prose.regulated_sub (Prose.regulated_mul hKr hYr) (Prose.regulated_mul hYr hGr)
  exact Prose.regulated_mul (Prose.regulated_mul (Prose.regulated_of_continuousOn hUc.star)
    (Prose.regulated_map₂ hYdr (Prose.regulated_map₂ hc hc (fun p ↦ I • p.1)
      (continuous_fst.const_smul I)) (fun p ↦ p.1 + p.2) (continuous_fst.add continuous_snd)))
    (Prose.regulated_of_continuousOn hVc)
end UnitaryProducts.Paper
