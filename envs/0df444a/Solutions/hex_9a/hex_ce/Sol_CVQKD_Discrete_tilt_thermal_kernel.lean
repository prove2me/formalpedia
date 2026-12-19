-- Prove2me | solution 1 for CVQKD.Discrete.tilt_thermal_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:32:19.43558+00:00
-- url     : https://prove2.me/submissions/39e4bd1b-11ff-48e7-8231-1bc9a629305c

import Definitions.hex_2a.hex_2f.Def_CVQKD_Components_OneModeDisplacedThermal
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_18.hex_18.Def_CVQKD_Discrete_Covariance_Tilt
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Theorems.hex_c5.hex_83.Thm_CVQKD_Components_displacedThermalOperator_kernel
import Theorems.hex_5a.hex_e1.Thm_CVQKD_Discrete_bargmann_tilt_coherent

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

theorem solution {r : ℝ} (h : 0 < r) (h1 : r < 1) (m z t : ℂ) :
    bargmann z ((1-r : ℂ) • tiltEffect r⁻¹ (tiltCenter r m) (tiltOffset r m)
      (oneModeCoherent t)) =
      bargmann z ((r:ℂ) • operator (displacedThermalOperator r m) (oneModeCoherent t)) := by
  rw [map_smul,map_smul,bargmann_tilt_coherent (tilt_valid h h1.le m),bargmann_coherent,
    bargmann_apply,displacedThermalOperator_kernel h.le h1,displacedThermalKernel]
  simp only [smul_eq_mul,tiltCenter,tiltOffset,Complex.ofReal_exp,map_mul,Complex.conj_ofReal,
    starRingEnd_self_apply,RCLike.norm_conj]
  push_cast
  have hr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  rw [div_inv_eq_mul, div_inv_eq_mul]
  have hs : conj m * m = ((‖m‖^2 : ℝ):ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_pow] at hs
  rw [show ∀ a b c : ℂ, a * b * c = b * (a * c) from fun _ _ _ => by ring,
      ← Complex.exp_add]
  conv_rhs => rhs; rw [mul_left_comm, ← Complex.exp_add]
  rw [mul_left_comm]
  congr 3
  rw [← hs]
  field_simp
  ring
