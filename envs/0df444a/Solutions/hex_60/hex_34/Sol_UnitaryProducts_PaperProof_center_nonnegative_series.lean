-- Prove2me | solution 1 for UnitaryProducts.PaperProof.center_nonnegative_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:23:55.243187+00:00
-- url     : https://prove2.me/submissions/c8c4eaac-cf1e-413f-b2b6-b72893c2d981

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_33.hex_aa.Thm_UnitaryProducts_Corrector_centerCoeff_nonneg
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
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution : NonnegativeSeries centerCoeff :=
  ⟨centerCoeff_nonneg, fun r hr0 hr ↦
    summable_centerCoeff_power (by rwa [abs_of_nonneg hr0])⟩
end UnitaryProducts.PaperProof
