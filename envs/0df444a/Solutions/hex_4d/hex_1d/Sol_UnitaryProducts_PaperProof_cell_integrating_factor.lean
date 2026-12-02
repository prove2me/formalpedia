-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_integrating_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:59:40.743156+00:00
-- url     : https://prove2.me/submissions/18c875e0-e83e-492f-a78d-5bc1ed4855ad

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_ff.hex_73.Thm_UnitaryProducts_PaperProof_cell_conjugated_hasDerivAt
public import Theorems.hex_c2.hex_5b.Thm_UnitaryProducts_continuous_evol
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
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
theorem _root_.solution (Ω D : 𝕄) {Y : ℝ → 𝕄}
    (hY : ∀ t, HasDerivAt Y (t • D - I • (Ω * Y t - Y t * Ω)) t) (τ : ℝ) :
    Y τ = evol Ω τ * (Y 0 + ∫ σ in (0 : ℝ)..τ,
      σ • (evol Ω (-σ) * D * evol Ω σ)) * evol Ω (-τ) := by
  have hc : Continuous (fun σ : ℝ ↦ σ • (evol Ω (-σ) * D * evol Ω σ)) := by
    exact continuous_id.smul
      ((((continuous_evol Ω).comp continuous_neg).mul continuous_const).mul (continuous_evol Ω))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ cell_conjugated_hasDerivAt Ω D (hY t)) (hc.intervalIntegrable 0 τ)
  simp only [neg_zero, evol_zero, one_mul, mul_one] at hFTC
  have heq : Y 0 + (∫ σ in (0 : ℝ)..τ,
      σ • (evol Ω (-σ) * D * evol Ω σ)) = evol Ω (-τ) * Y τ * evol Ω τ := by
    rw [hFTC]
    abel
  have hi : evol Ω τ * evol Ω (-τ) = 1 := by
    rw [← evol_add, add_neg_cancel, evol_zero]
  rw [heq]
  simp only [← mul_assoc, hi, one_mul]
  rw [mul_assoc, hi, mul_one]
end UnitaryProducts.PaperProof
