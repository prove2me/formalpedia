-- Prove2me | solution 1 for CVQKD.Discrete.oneCost_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:36:55.072495+00:00
-- url     : https://prove2.me/submissions/bdb06096-f75c-4e6b-8f2e-5eec4bed869f

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_03.hex_b4.Def_CVQKD_Discrete_Covariance_Weight
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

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

theorem solution (x : ℝ) (y : Outcome 1) (k : ℕ × ℕ) (j : ℕ) :
    0 ≤ oneCost Λ x y k j :=
  columnMoment_nonneg zero_lt_one x _ _ _ _ (unconditionalWeight_nonneg Λ hΛ k)
    (thermalWeight_nonneg (conditionalRatio_nonneg Λ hΛ) (conditionalRatio_lt_one Λ hΛ) j)
