-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_integral_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:27.188125+00:00
-- url     : https://prove2.me/submissions/7e411a47-19bf-48b6-8a6c-97b50fe48558

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_05.hex_af.Thm_UnitaryProducts_PaperProof_integralCell_zero
public import Theorems.hex_0e.hex_2e.Thm_UnitaryProducts_PaperProof_centeredCorrection_hasDerivAt
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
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
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (Ω D : 𝕄) :
    let Z : ℝ → 𝕄 := fun τ ↦ evol Ω τ * (integralCell Ω D 0 +
      ∫ s in (0 : ℝ)..τ, s • (evol Ω (-s) * D * evol Ω s)) * evol Ω (-τ)
    (∀ τ, integralCell Ω D τ = Z τ) ∧ Z 0 = integralCell Ω D 0 ∧
      ∀ τ, HasDerivAt Z (τ • D - I • (Ω * Z τ - Z τ * Ω)) τ := by
  intro Z
  have heq : Z = centeredCorrection Ω D (integralCellCenter Ω D) := by
    funext τ
    simp only [Z, integralCell_zero, centeredCorrection]
  refine ⟨fun τ ↦ ?_, ?_, ?_⟩
  · rw [heq]
    rfl
  · simp only [Z, intervalIntegral.integral_same, add_zero, neg_zero, evol_zero,
      one_mul, mul_one]
  · rw [heq]
    exact centeredCorrection_hasDerivAt Ω D (integralCellCenter Ω D)
end UnitaryProducts.PaperProof
