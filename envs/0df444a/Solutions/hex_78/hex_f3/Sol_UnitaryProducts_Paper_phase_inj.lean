-- Prove2me | solution 1 for UnitaryProducts.Paper.phase_inj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:27:08.018722+00:00
-- url     : https://prove2.me/submissions/62e4ceec-2576-4e1c-9837-92ac01bde9e5

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_47.hex_1f.Def_UnitaryProducts_Walks_TrackedBands
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Theorems.hex_46.hex_73.Thm_UnitaryProducts_argBranch_exp_mul_I
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {α x y : ℝ}
    (hx : x ∈ Ioo α (α + 2 * π)) (hy : y ∈ Ioo α (α + 2 * π))
    (he : Complex.exp (-I * (x : ℂ)) = Complex.exp (-I * (y : ℂ))) : x=y := by
  have hx' : |(-x)-(-(α+π))|<π := abs_lt.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hy' : |(-y)-(-(α+π))|<π := abs_lt.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have he' : Complex.exp (((-x:ℝ) : ℂ)*I)=Complex.exp (((-y:ℝ) : ℂ)*I) := by
    convert he using 1 <;> congr 1 <;> push_cast <;> ring
  have hb := congrArg (UnitaryProducts.argBranch (-(α+π))) he'
  rw [UnitaryProducts.argBranch_exp_mul_I hx',UnitaryProducts.argBranch_exp_mul_I hy'] at hb
  simpa only [Complex.ofReal_neg,neg_neg,Complex.ofReal_inj] using hb
end UnitaryProducts.Paper
