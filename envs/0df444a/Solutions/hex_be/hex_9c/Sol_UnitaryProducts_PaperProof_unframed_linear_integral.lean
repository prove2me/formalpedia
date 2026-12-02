-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unframed_linear_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:48:08.127941+00:00
-- url     : https://prove2.me/submissions/6438f4e0-021d-40bd-89c5-74a58e7bf354

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_81.hex_e8.Def_UnitaryProducts_PaperProof_CellEquations

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (D : 𝕄) :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2), τ • D) = 0 := by
  rw [intervalIntegral.integral_smul_const, integral_id]
  norm_num
end UnitaryProducts.PaperProof
