-- Prove2me | solution 1 for UnitaryProducts.Dressed.frameExtension_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:44.759168+00:00
-- url     : https://prove2.me/submissions/cefde48e-a405-4cb9-90ca-1edb6951c555

module
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Dressed
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Dressed
theorem _root_.solution (h D Ybar : 𝕄) : frameExtension h D Ybar 0 = Ybar := by
  simp only [frameExtension, cellPrimitive, intervalIntegral.integral_same, add_zero,
    neg_zero, evol_zero, one_mul, mul_one]
end UnitaryProducts.Dressed
