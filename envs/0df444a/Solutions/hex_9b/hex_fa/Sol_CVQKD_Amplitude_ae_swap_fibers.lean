-- Prove2me | solution 1 for CVQKD.Amplitude.ae_swap_fibers
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:09.550356+00:00
-- url     : https://prove2.me/submissions/dbcef255-1e01-4b46-ae8e-1ad897a17c81

import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference

noncomputable section

/-! Full-copy positive marginal integration for coherent lifting. All
integrals in the noncomplete trace-class subtype use the established positive
density integral; ambient operator representatives justify product order. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open scoped ComplexOrder
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry ContinuousLinearMap
variable {P X Y H : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure P} {ν : Measure X} {κ : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
variable [SFinite μ] [SFinite ν] [SFinite κ]

theorem solution {Q : P × Y → Prop} (h : ∀ᵐ z ∂μ.prod κ, Q z) :
    ∀ᵐ y ∂κ, ∀ᵐ p ∂μ, Q (p,y) :=
  ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae h)
