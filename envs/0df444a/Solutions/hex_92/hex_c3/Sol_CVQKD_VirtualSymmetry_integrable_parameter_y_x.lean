-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.integrable_parameter_y_x
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:50.154891+00:00
-- url     : https://prove2.me/submissions/8c691aa4-aa27-407e-9b62-fc71242f4cda

import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference

noncomputable section

/-! Finite-copy integrals and compressed component certificates. Compression
is applied after the unchanged full coherent input and after full component
witnesses; every average below is a genuine finite-dimensional integral. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace Filter
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne
variable {P X Y V I : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure P} {ν : Measure X} {κ : Measure Y}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Fintype I] [DecidableEq I]
variable [SFinite μ] [SFinite ν] [SFinite κ]
omit [NormedSpace ℝ V] [CompleteSpace V]

theorem solution {f : P × (X × Y) → V}
    (hf : Integrable f (μ.prod (ν.prod κ))) :
    Integrable (fun q : (P × Y) × X => f (q.1.1, (q.2, q.1.2)))
      ((μ.prod κ).prod ν) := by
  have hp := ((MeasurePreserving.id μ).prod
    (measurePreserving_swap (μ := κ) (ν := ν))).comp (measurePreserving_prodAssoc μ κ ν)
  exact hp.integrable_comp_of_integrable hf
