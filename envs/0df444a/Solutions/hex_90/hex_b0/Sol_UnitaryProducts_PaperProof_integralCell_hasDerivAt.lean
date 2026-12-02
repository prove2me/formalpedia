-- Prove2me | solution 1 for UnitaryProducts.PaperProof.integralCell_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:31:34.667185+00:00
-- url     : https://prove2.me/submissions/efe940bb-cb6b-4a8f-a7fb-8f1891045537

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_0e.hex_2e.Thm_UnitaryProducts_PaperProof_centeredCorrection_hasDerivAt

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
theorem _root_.solution (Ω D : 𝕄) (t : ℝ) :
    HasDerivAt (integralCell Ω D)
      (t • D - I • (Ω * integralCell Ω D t - integralCell Ω D t * Ω)) t :=
  by
    unfold integralCell
    exact centeredCorrection_hasDerivAt Ω D (integralCellCenter Ω D) t
end UnitaryProducts.PaperProof
