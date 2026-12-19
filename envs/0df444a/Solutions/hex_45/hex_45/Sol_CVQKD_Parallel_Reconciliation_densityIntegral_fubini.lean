-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.densityIntegral_fubini
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:17.344582+00:00
-- url     : https://prove2.me/submissions/9fe69981-caf5-4367-9fcb-e83be5f01876

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Theorems.hex_3f.hex_a0.Thm_CVQKD_Parallel_Reconciliation_densityIntegral_fiber_integrable

noncomputable section

/-! Actual positive trace-class integration for the reconciliation interface.
The norm is the existing Hermitian trace norm. No completeness of the
infinite-dimensional trace-class type and no finite Eve dimension are assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution [SFinite μ] [SFinite ν]
    {f : X × Y → HermitianTC E} (hf : Integrable f (μ.prod ν))
    (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) :
    densityIntegral (fun x => densityIntegral (fun y => f (x,y)) ν) μ =
      densityIntegral f (μ.prod ν) := by
  have hpp := Measure.ae_ae_of_ae_prod hp
  have hfi := densityIntegral_fiber_integrable hf hp
  have hfp : ∀ᵐ x ∂μ, Positive (densityIntegral (fun y => f (x,y)) ν) := by
    filter_upwards [hf.prod_right_ae, hpp] with x hx hpx
    exact densityIntegral_positive hx hpx
  apply operator_injective
  rw [densityIntegral_operator hfi hfp, densityIntegral_operator hf hp]
  change (∫ x, operator (densityIntegral (fun y => f (x,y)) ν) ∂μ) = _
  calc
    _ = ∫ x, ∫ y, operator (f (x,y)) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.prod_right_ae, hpp] with x hx hpx
      exact densityIntegral_operator hx hpx
    _ = _ := (integral_prod _ (ambient_integrable hf)).symm
