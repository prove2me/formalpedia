-- Prove2me | solution 1 for UnitaryProducts.Paper.hasDerivAt_corrected_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:34:59.080007+00:00
-- url     : https://prove2.me/submissions/0a324550-a863-4580-8726-d733d89fb2dc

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
public import Theorems.hex_20.hex_7e.Thm_UnitaryProducts_Paper_hasDerivAt_evolution_adjoint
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
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {U V Y : ℝ → 𝕄} {K G Yd : 𝕄} {t : ℝ}
    (hK : K.IsHermitian) (hU : HasDerivAt U (-I • (K * U t)) t)
    (hV : HasDerivAt V (-I • (G * V t)) t) (hY : HasDerivAt Y Yd t) :
    HasDerivAt (fun s ↦ star (U s) * Y s * V s)
      (star (U t) * (Yd + I • (K * Y t - Y t * G)) * V t) t := by
  refine (((hasDerivAt_evolution_adjoint hK hU).mul hY).mul hV).congr_deriv ?_
  simp [mul_add, add_mul, mul_assoc, sub_eq_add_neg, add_comm, add_assoc]
end UnitaryProducts.Paper
