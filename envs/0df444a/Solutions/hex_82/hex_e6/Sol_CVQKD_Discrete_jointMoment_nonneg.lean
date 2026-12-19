-- Prove2me | solution 1 for CVQKD.Discrete.jointMoment_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:58.091637+00:00
-- url     : https://prove2.me/submissions/f207b143-2088-4e64-ac62-e9772abf15ca

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Theorems.hex_86.hex_2e.Thm_CVQKD_Discrete_marginal_power_sum
import Theorems.hex_d4.hex_02.Thm_CVQKD_Discrete_warm_facts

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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ

theorem solution {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1) :
    0 ≤ jointMoment Λ x r := by
  have hm := (marginal_power_sum hΛ 1 (sub_pos.mpr hx)).nonneg
    (fun i => Real.rpow_nonneg (finiteUnconditionalWeight_nonneg 1 Λ hΛ i) _)
  have h := (sub_pos.mpr (conditionalRatio_lt_one Λ hΛ)).le
  have hp := sub_nonneg.mpr hr'
  have hw := zero_le_one.trans (warm_facts hΛ hx).2.2.1
  unfold jointMoment
  positivity
