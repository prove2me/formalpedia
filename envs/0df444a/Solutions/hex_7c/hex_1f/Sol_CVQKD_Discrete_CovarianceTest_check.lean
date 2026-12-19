-- Prove2me | solution 1 for CVQKD.Discrete.CovarianceTest.check
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:40:12.784+00:00
-- url     : https://prove2.me/submissions/0e985496-33f5-476a-ae73-b06a6143e2a0

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_5f.hex_b1.Def_CVQKD_Discrete_Projection_Criterion
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Theorems.hex_6b.hex_06.Thm_CVQKD_Discrete_joint_filter_cost

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

theorem solution {n : ℕ} {η R δ : ℝ} {G : Set ParameterMatrix}
    (h : CovarianceTest n η R δ G) : FilterTest n η R δ G := by
  intro Λ hΛ hG hn hp hR
  obtain ⟨x,hx,hx',he⟩ := h Λ hΛ hG
  obtain ⟨hr,hr',ht⟩ := geometricRatio_spec (conditionalRatio_nonneg Λ hp)
    (conditionalRatio_lt_one Λ hp) hx
  exact (joint_filter_cost hp hn _ hR hx.le hx' hr hr' ht).trans (ENNReal.ofReal_le_ofReal he)
