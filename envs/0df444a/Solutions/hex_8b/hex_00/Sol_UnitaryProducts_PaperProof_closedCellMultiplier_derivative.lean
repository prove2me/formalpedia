-- Prove2me | solution 1 for UnitaryProducts.PaperProof.closedCellMultiplier_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:55:56.927086+00:00
-- url     : https://prove2.me/submissions/a45f27ce-7cbd-4848-93ed-d0471b8ba22c

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Theorems.hex_62.hex_cd.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_eq_solution
public import Theorems.hex_4e.hex_ca.Thm_UnitaryProducts_Paper_corrector_entry_solutions
public import Theorems.hex_20.hex_25.Thm_UnitaryProducts_Paper_periodic_corrector_zero_limit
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
theorem _root_.solution (x τ : ℝ) :
    HasDerivAt (fun t ↦ closedCellMultiplier t x)
      ((τ : ℂ) - I * x * closedCellMultiplier τ x) τ := by
  by_cases hx : x = 0
  · subst x
    simpa [closedCellMultiplier] using
      (periodic_corrector_zero_limit (1 : ℂ)).2.1 τ
  · simp_rw [closedCellMultiplier_eq_solution hx]
    simpa only [mul_one] using (corrector_entry_solutions hx (1 : ℂ)).1
      (-1 / (2 * x * Real.sin (x / 2))) τ
end UnitaryProducts.PaperProof
