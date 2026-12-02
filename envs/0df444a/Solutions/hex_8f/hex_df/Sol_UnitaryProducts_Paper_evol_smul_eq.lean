-- Prove2me | solution 1 for UnitaryProducts.Paper.evol_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:53:09.015669+00:00
-- url     : https://prove2.me/submissions/32dc062f-8a6a-4194-8ea1-a7627d0f4272

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution (X : 𝕄) (T u : ℝ) :
    UnitaryProducts.evol (T • X) u = UnitaryProducts.evol X (T * u) := by
  unfold UnitaryProducts.evol
  congr 1; rw [smul_comm (-I) T X, smul_smul, mul_comm]
end UnitaryProducts.Paper
