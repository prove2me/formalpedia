-- Prove2me | solution 1 for CVQKD.Discrete.coldDrop_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:40:14.854538+00:00
-- url     : https://prove2.me/submissions/2583ea95-91ef-4ec4-b5b2-b314abff6cee

import Definitions.hex_69.hex_15.Def_CVQKD_Discrete_Correction_Compare
import Definitions.hex_a2.hex_4a.Def_CVQKD_Discrete_Correction_Correction
import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security
import Theorems.hex_4d.hex_f8.Thm_CVQKD_Discrete_coldDrop_eq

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

theorem solution {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x) :
    0 ≤ coldDrop t x := by
  obtain ⟨_,hr,_⟩ := geometricRatio_spec ht ht' hx
  have hg := sub_pos.mpr (Real.rpow_lt_one ht ht' (by positivity : 0 < 1+x))
  rw [conditional_product ht hx] at hg
  rw [coldDrop_eq ht ht' hx]
  exact div_nonneg (mul_nonneg ht (sub_nonneg.mpr hr))
    (mul_nonneg (sub_nonneg.mpr ht'.le) hg.le)
