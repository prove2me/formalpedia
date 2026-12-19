-- Prove2me | solution 1 for CVQKD.Discrete.coldDrop_eq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:45.263704+00:00
-- url     : https://prove2.me/submissions/61ea4c3d-e139-44f8-b89c-ad9b2402c5b7

import Definitions.hex_a2.hex_4a.Def_CVQKD_Discrete_Correction_Correction
import Definitions.hex_47.hex_61.Def_CVQKD_Discrete_Correction_Slope
import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security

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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

theorem solution {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x) :
    let r := geometricRatio t x
    coldDrop t x = t*(1-r)/((1-t)*(1-t*r)) := by
  intro r
  have hp := sub_pos.mpr ht'
  have hg : 0 < 1-t*r := by
    unfold r
    rw [← conditional_product ht hx]
    exact sub_pos.mpr (Real.rpow_lt_one ht ht' (by positivity))
  rw [coldDrop,conditional_product ht hx]
  change t/(1-t) - t*r/(1-t*r) = _
  field_simp
  ring
