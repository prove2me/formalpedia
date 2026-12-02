-- Prove2me | solution 1 for UnitaryProducts.Paper.periodicCorrector_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:51.48629+00:00
-- url     : https://prove2.me/submissions/e77de096-8114-4672-9721-3eec6b0d9a8b

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution (Ω : 𝕄) (hΩ : Ω.IsHermitian) (t : ℝ) :
    (periodicCorrectorData Ω hΩ (0 : 𝕄)).2.2 t = 0 := by
  simp only [periodicCorrectorData, exponentialOperators, Dressed.frameExtension,
    Dressed.cellPrimitive, mul_zero, zero_mul, smul_zero, intervalIntegral.integral_zero,
    add_zero, Matrix.zero_apply]
  change _ * (_ * (0 : 𝕄) * _) * _ = 0
  simp only [mul_zero, zero_mul]
end UnitaryProducts.Paper
