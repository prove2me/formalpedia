-- Prove2me | solution 1 for CVQKD.Discrete.optical_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:35:21.237481+00:00
-- url     : https://prove2.me/submissions/a2c142d6-62f8-43d8-954e-e4d3eddb30b4

import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_31.hex_0b.Def_CVQKD_Discrete_Covariance_Warm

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

theorem solution (a b : ℝ) (w z y : ℂ) :
    (squeezedThermalKernel a b w (z,conj y) (z,conj y)).re =
      squeezedThermalCoeffC a b w *
        Real.exp (opticalExponent (1-squeezedThermalCoeffA a b w)
          (1-squeezedThermalCoeffB a b w) (squeezedThermalCoeffZ a b w) z y) := by
  let c := squeezedThermalCoeffZ a b w
  have hn (t : ℂ) : conj t * t = (‖t‖:ℂ)^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have hc : (2:ℂ) * ↑(conj z * (c*y)).re =
      c * conj z * y + conj c * z * conj y := by
    have he := Complex.add_conj (conj z * (c*y))
    push_cast at he
    rw [← he]
    simp only [map_mul,starRingEnd_self_apply]
    ring
  have he : squeezedThermalKernel a b w (z,conj y) (z,conj y) =
      ↑(squeezedThermalCoeffC a b w *
        Real.exp (opticalExponent (1-squeezedThermalCoeffA a b w)
          (1-squeezedThermalCoeffB a b w) c z y)) := by
    rw [squeezedThermalKernel,opticalExponent,Complex.ofReal_mul,Complex.ofReal_exp]
    congr 2
    simp only [starRingEnd_self_apply,RCLike.norm_conj]
    push_cast
    rw [hc,← hn,← hn]
    dsimp only [c]
    ring
  rw [he,Complex.ofReal_re]
