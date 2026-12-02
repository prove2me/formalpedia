-- Prove2me | solution 1 for UnitaryProducts.PaperProof.integralCell_norm_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:39.591985+00:00
-- url     : https://prove2.me/submissions/928086f9-1258-4692-81e1-5e72b532a1f2

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_90.hex_b0.Thm_UnitaryProducts_PaperProof_integralCell_hasDerivAt
public import Theorems.hex_4d.hex_1d.Thm_UnitaryProducts_PaperProof_cell_integrating_factor
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary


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
theorem _root_.solution {Ω : 𝕄} (hΩ : Ω.IsHermitian)
    (D : 𝕄) (τ : ℝ) :
    ‖integralCell Ω D τ‖ = ‖integralCell Ω D 0 +
      ∫ s in (0 : ℝ)..τ, s • (evol Ω (-s) * D * evol Ω s)‖ := by
  rw [cell_integrating_factor Ω D (integralCell_hasDerivAt Ω D) τ,
    CStarRing.norm_mul_mem_unitary _ (evol_mem_unitary hΩ _),
    CStarRing.norm_mem_unitary_mul _ (evol_mem_unitary hΩ _)]
end UnitaryProducts.PaperProof
