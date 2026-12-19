-- Prove2me | solution 1 for CVQKD.Discrete.optical_laplace
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:35:42.678427+00:00
-- url     : https://prove2.me/submissions/2932bbbf-c008-4147-ada8-9bf934d0442b

import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_43.hex_f0.Def_CVQKD_Discrete_Covariance_Laplace
import Definitions.hex_da.hex_1e.Def_CVQKD_Discrete_Covariance_Summation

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

theorem solution {A B D : ℝ} (hA : 0 < A) (Z : ℂ) (hD : 0 ≤ D)
    (hB : 0 < residualPrecision A B Z) (y : ℂ) :
    (∫⁻ z : ℂ, ENNReal.ofReal (D * Real.exp (opticalExponent A B Z z y))) =
      ENNReal.ofReal (D * Real.pi^2 / (A*B-‖Z‖^2) *
        scalarGaussianDensity (residualPrecision A B Z)⁻¹ y) := by
  let c := D * Real.exp (-B * ‖y‖^2)
  let f := fun z : ℂ => Real.exp (-A*‖z‖^2 + 2*(conj z * (Z*y)).re)
  have he (z : ℂ) : D * Real.exp (opticalExponent A B Z z y) = c * f z := by
    unfold c f opticalExponent
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  have hi := (integrable_realGaussian hA (Z*y)).const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun _ => by dsimp [c]; positivity)), integral_const_mul,
    integral_realGaussian hA, scalarGaussianDensity]
  congr 1
  unfold c
  rw [mul_mul_mul_comm,mul_comm (Real.exp _),← Real.exp_add,norm_mul,mul_pow]
  have hx : -‖y‖^2 / (residualPrecision A B Z)⁻¹ =
      ‖Z‖^2 * ‖y‖^2 / A + -B * ‖y‖^2 := by
    unfold residualPrecision
    rw [div_inv_eq_mul]
    ring
  rw [hx,← mul_assoc]
  have hd : A * B - ‖Z‖^2 = A * residualPrecision A B Z := by
    unfold residualPrecision
    field_simp
  rw [hd]
  field_simp
