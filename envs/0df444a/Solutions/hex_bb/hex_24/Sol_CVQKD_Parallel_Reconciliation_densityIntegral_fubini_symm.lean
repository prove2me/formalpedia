-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.densityIntegral_fubini_symm
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:18.326601+00:00
-- url     : https://prove2.me/submissions/56a4df28-70a6-42c1-a3fa-0d6ac560481c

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
    densityIntegral (fun y => densityIntegral (fun x => f (x,y)) μ) ν =
      densityIntegral f (μ.prod ν) := by
  have hps := measurePreserving_swap.quasiMeasurePreserving.ae hp
  have hpp := Measure.ae_ae_of_ae_prod hps
  have hfi : Integrable (fun y => densityIntegral (fun x => f (x,y)) μ) ν :=
    densityIntegral_fiber_integrable hf.swap hps
  have hfp : ∀ᵐ y ∂ν, Positive (densityIntegral (fun x => f (x,y)) μ) := by
    filter_upwards [hf.prod_left_ae, hpp] with y hy hpy
    exact densityIntegral_positive hy hpy
  apply operator_injective
  rw [densityIntegral_operator hfi hfp, densityIntegral_operator hf hp]
  change (∫ y, operator (densityIntegral (fun x => f (x,y)) μ) ∂ν) = _
  calc
    _ = ∫ y, ∫ x, operator (f (x,y)) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hf.prod_left_ae, hpp] with y hy hpy
      exact densityIntegral_operator hy hpy
    _ = _ := (integral_prod_symm _ (ambient_integrable hf)).symm
