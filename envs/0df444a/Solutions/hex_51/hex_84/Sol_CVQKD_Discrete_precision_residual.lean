-- Prove2me | solution 1 for CVQKD.Discrete.precision_residual
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:36:31.898455+00:00
-- url     : https://prove2.me/submissions/c1288acc-933f-48c0-a77d-f06e13d24e21

import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_65.hex_34.Def_CVQKD_Discrete_Covariance_Determinant
import Definitions.hex_43.hex_f0.Def_CVQKD_Discrete_Covariance_Laplace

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

theorem solution {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) {w : ℂ} (hw : ‖w‖ < 1) (d : ℂ) :
    (1-squeezedThermalCoeffB a b w) + (1-squeezedThermalCoeffA a b w)*‖d‖^2 -
      2*(conj d*squeezedThermalCoeffZ a b w).re =
    squeezedThermalCoeffC a b w * residualVariance a b w d := by
  have hg := squeezedThermalGap_pos ha ha' hb hb' hw
  have hu : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have ha0 := sub_pos.mpr ha'
  have hb0 := sub_pos.mpr hb'
  unfold squeezedThermalCoeffA squeezedThermalCoeffB squeezedThermalCoeffZ
    squeezedThermalCoeffC residualVariance
  rw [(transverse_norm w d).1,(transverse_norm w d).2,← mul_div_assoc,← mul_assoc,
    Complex.div_ofReal_re,mul_comm (conj d*w) (↑(1-a*b) : ℂ),Complex.re_ofReal_mul]
  field_simp
  unfold squeezedThermalGap
  ring
