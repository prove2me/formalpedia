-- Prove2me | solution 1 for CVQKD.Discrete.window_facts
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:57.333917+00:00
-- url     : https://prove2.me/submissions/ec7dc08e-a38e-4d2d-8ccd-a56e7d34ef9b

import Definitions.hex_65.hex_34.Def_CVQKD_Discrete_Covariance_Determinant
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_43.hex_f0.Def_CVQKD_Discrete_Covariance_Laplace
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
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
    0 < windowA Λ x r ∧ 0 < residualPrecision (windowA Λ x r)
      (windowB Λ x r) (windowZ Λ x r) ∧
    windowDet Λ x r = warmC Λ x * (1+(r⁻¹-1)*warmResidual Λ x) := by
  obtain ⟨ha,hc,hw,hd,he⟩ := warm_facts hΛ hx
  have hs : 0 ≤ r⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hr).mpr hr')
  have hp := lt_of_lt_of_le zero_lt_one hw
  have hj : windowDet Λ x r = warmC Λ x * (1+(r⁻¹-1)*warmResidual Λ x) := by
    unfold windowDet windowA windowB windowZ
    rw [added_precision,hd,he]; ring
  have ha' : 0 < windowA Λ x r := add_pos_of_pos_of_nonneg ha hs
  refine ⟨ha',?_,hj⟩
  have hy : 0 < windowDet Λ x r := by rw [hj]; positivity
  unfold windowDet at hy
  rw [residualPrecision, sub_pos,div_lt_iff₀ ha']
  nlinarith only [hy]
