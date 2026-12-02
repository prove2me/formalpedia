-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cellConstant_positive_power_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:31:37.431404+00:00
-- url     : https://prove2.me/submissions/4652c310-1ebe-49f8-8e80-db222deae03a

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Theorems.hex_0f.hex_e1.Thm_UnitaryProducts_PaperProof_cellConstant_eq_partialFractions
public import Theorems.hex_33.hex_aa.Thm_UnitaryProducts_Corrector_centerCoeff_nonneg
public import Theorems.hex_90.hex_2a.Thm_UnitaryProducts_Corrector_centerCoeff_power_eq_partialFractions
public import Theorems.hex_6d.hex_5a.Thm_UnitaryProducts_Corrector_summable_centerCoeff_power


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
    (∀ n, 0 ≤ centerCoeff n) ∧ Summable (fun n ↦ centerCoeff n * x ^ n) ∧
      cellConstant x = ∑' n, centerCoeff n * x ^ n := by
  refine ⟨centerCoeff_nonneg, summable_centerCoeff_power hx, ?_⟩
  rw [cellConstant_eq_partialFractions hx, centerCoeff_power_eq_partialFractions hx]
  apply tsum_congr
  intro m
  congr 2
  ring
end UnitaryProducts.PaperProof
