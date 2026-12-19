-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.announcementEve_trace
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:00.943734+00:00
-- url     : https://prove2.me/submissions/a090f1d2-29a7-4c6a-a402-430ef667c80b

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_f2.hex_54.Thm_CVQKD_Parallel_Reconciliation_sum_gaussianCellMass

noncomputable section

section
/-! The finite public reference is constructed from its actual Gaussian cell
masses and arbitrary separable Eve fibers. Full joint integrability, both
positive Fubini interchanges, and normalization are derived here. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap

variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/

set_option linter.unusedSectionVars false in
private theorem announcementEve_integrable (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) (c : C) :
    Integrable (fun l => gaussianCellMass n announce (s l) c • σ l) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    ((measurable_gaussianCellMass_comp n ha hs c).aestronglyMeasurable.smul hσ)
  filter_upwards [hs0, hσ0, hσ1] with l hl h0 h1
  change ‖gaussianCellMass n announce (s l) c • σ l‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianCellMass_nonneg n announce hl c),
    show ‖σ l‖ = realTrace (σ l) from h0.traceNorm_eq, h1, mul_one]
  exact gaussianCellMass_le_one n ha hl c
end CVQKD.Parallel.Reconciliation
end

/-! The finite public reference is constructed from its actual Gaussian cell
masses and arbitrary separable Eve fibers. Full joint integrability, both
positive Fubini interchanges, and normalization are derived here. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    (∑ c, realTrace (announcementEveReference n announce s σ μ c)) = 1 := by
  have hi (c : C) := announcementEve_integrable n ha hs hs0 hσ hσ0 hσ1 c
  have hp (c : C) : ∀ᵐ l ∂μ, Positive (gaussianCellMass n announce (s l) c • σ l) := by
    filter_upwards [hs0, hσ0] with l hl h0
    exact h0.smul (gaussianCellMass_nonneg n announce hl c)
  calc
    _ = ∑ c, ∫ l, realTrace (gaussianCellMass n announce (s l) c • σ l) ∂μ := by
      apply Finset.sum_congr rfl
      intro c _
      exact densityIntegral_trace (hi c) (hp c)
    _ = ∫ l, ∑ c, realTrace (gaussianCellMass n announce (s l) c • σ l) ∂μ :=
      (integral_finsetSum _ (fun c _ => traceCLM.integrable_comp (hi c))).symm
    _ = ∫ _l : L, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs0, hσ1] with l hl h1
      simp only [map_smul, h1, smul_eq_mul, mul_one]
      exact sum_gaussianCellMass n ha hl
    _ = 1 := by simp
