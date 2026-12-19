-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.softDensity_integrable
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:07.884417+00:00
-- url     : https://prove2.me/submissions/c9f32c9d-e6f6-404b-a22e-9217ef708147

import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_82.hex_b7.Def_CVQKD_Parallel_Reconciliation_PrehashLeakage
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Actual dimension-eight soft announcements applied to a full continuous
XYE witness. The finite honest extension retains the entire original record
until later decoder/acceptance selection. The reference is the explicit
mixture of the literal finite Gaussian cell masses. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
set_option linter.unusedSectionVars false

theorem solution (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {w : Records n → HermitianTC E} (hw : Integrable w (recordMeasure n))
    (z : RawTargets n) (c : Announcement n q) :
    Integrable (softDensity n hn q w z c) (recordMeasure n) := by
  have hc : MeasurableSet {xy : Records n | announce n hn q z xy.2 = c} :=
    (measurableSet_singleton c).preimage ((measurable_announce n hn q z).comp measurable_snd)
  convert! (hw.smul (((2 : ℝ) ^ (2 * n))⁻¹)).indicator hc using 1
  funext xy
  by_cases hxy : announce n hn q z xy.2 = c <;> simp [softDensity, hxy]
