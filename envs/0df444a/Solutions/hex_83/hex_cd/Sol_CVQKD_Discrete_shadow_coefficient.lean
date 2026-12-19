-- Prove2me | solution 1 for CVQKD.Discrete.shadow_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:33:49.801248+00:00
-- url     : https://prove2.me/submissions/05987f94-6524-42b4-aad1-053c637c6492

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_21.hex_1d.Def_CVQKD_Discrete_Covariance_Slice
import Definitions.hex_03.hex_b4.Def_CVQKD_Discrete_Covariance_Weight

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

theorem solution {r t p x : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ht' : t < 1)
    (hp : 0 ≤ p) (h : t^x ≤ r) (j : ℕ) (u : ℝ) :
    (thermalWeight t j / (1*p))^x * (u^2 / p) ≤
      ((1-t)^x / r * p^(-x) / p) * (r*r^j*u^2) := by
  have hh : (t^j)^x ≤ r^j := by
    rw [← Real.rpow_natCast_mul ht, mul_comm,Real.rpow_mul ht,Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg ht x) h j
  rw [one_mul,Real.div_rpow (thermalWeight_nonneg ht ht' j) hp,thermalWeight,
    Real.mul_rpow (sub_nonneg.mpr ht'.le) (pow_nonneg ht j)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (Real.rpow_nonneg (sub_nonneg.mpr ht'.le) _)) (Real.rpow_nonneg hp _))
        (div_nonneg (sq_nonneg _) hp)) ?_
  rw [Real.rpow_neg hp]
  exact le_of_eq (by field_simp [hr.ne'])
