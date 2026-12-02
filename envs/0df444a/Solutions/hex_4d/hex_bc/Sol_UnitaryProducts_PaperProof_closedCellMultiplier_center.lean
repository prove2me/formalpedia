-- Prove2me | solution 1 for UnitaryProducts.PaperProof.closedCellMultiplier_center
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:59:00.369037+00:00
-- url     : https://prove2.me/submissions/ae370f37-9db9-4681-ae4f-43a06549c98a

module
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Theorems.hex_1f.hex_c8.Thm_UnitaryProducts_PaperProof_cell_center_value
public import Theorems.hex_eb.hex_29.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameMult
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    closedCellMultiplier 0 x = -((frameMult x - frameMult (x / 2) / 2 : ℝ) : ℂ) := by
  simpa only [mul_one, cellConstant_eq_frameMult hx] using
    cell_center_value x 1
end UnitaryProducts.PaperProof
