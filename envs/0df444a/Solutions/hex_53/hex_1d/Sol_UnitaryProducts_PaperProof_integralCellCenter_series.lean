-- Prove2me | solution 1 for UnitaryProducts.PaperProof.integralCellCenter_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:57.451167+00:00
-- url     : https://prove2.me/submissions/1db76918-d736-4d24-b66f-b5af4f53ffd4

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_60.hex_34.Thm_UnitaryProducts_PaperProof_center_nonnegative_series
public import Theorems.hex_c3.hex_ff.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_norm
public import Theorems.hex_e7.hex_90.Thm_UnitaryProducts_PaperProof_commutatorSeries_eq_tsum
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
theorem _root_.solution [NeZero d] {Ω : 𝕄} (D : 𝕄)
    (ha : ‖adL Ω‖ < 2 * π) :
    Summable (fun n : ℕ ↦ (centerCoeff n : ℂ) • (adL Ω ^ n) D) ∧
    integralCellCenter Ω D = -∑' n : ℕ, (centerCoeff n : ℂ) • (adL Ω ^ n) D := by
  have hs := (center_nonnegative_series.summable_norm
    (A := 𝕄 →L[ℂ] 𝕄) (a := adL Ω) le_rfl ha).of_norm
  refine ⟨?_, ?_⟩
  · simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] using
      (ContinuousLinearMap.apply ℂ 𝕄 D).summable hs
  · rw [integralCellCenter, commutatorSeries_eq_tsum center_nonnegative_series Ω D ha]
end UnitaryProducts.PaperProof
