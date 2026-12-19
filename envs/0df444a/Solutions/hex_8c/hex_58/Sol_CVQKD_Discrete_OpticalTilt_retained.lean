-- Prove2me | solution 1 for CVQKD.Discrete.OpticalTilt.retained
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:47:44.202488+00:00
-- url     : https://prove2.me/submissions/2f8fbf69-2feb-4ecd-98f3-9d937ec5d342

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_06.hex_15.Def_CVQKD_Discrete_Protocol_TiltGeometry
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_e2.hex_6e.Def_CVQKD_Discrete_Protocol_Transform
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_58.hex_83.Thm_CVQKD_Discrete_OpticalTilt_D_pos
import Theorems.hex_23.hex_54.Thm_CVQKD_Discrete_OpticalTilt_image

noncomputable section

section
/-! An exact identity of retained vectors for the affine change of variables.
The common phase is kept until after superposition. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ} (T : OpticalTilt)

private theorem OpticalTilt.weight_prefactor {X : ParameterMatrix} (hX : X ∈ matrixBall) (n : ℕ) :
    T.weight n X * (coherentPrefactor n (T.F X) : ℂ) =
      (↑(T.u*T.v) : ℂ)^n * (coherentPrefactor n X : ℂ) := by
  have hr := normalizingDeterminant_pos_of_mem hX
  have hr' := normalizingDeterminant_pos_of_mem (T.image hX)
  have hd := T.D_pos hX
  have hu := T.hu
  have hv := T.hv
  have hj := T.J_pos
  have he : (Real.sqrt (T.D X))⁻¹ * Real.sqrt (normalizingDeterminant (T.F X)) =
      T.u*T.v * Real.sqrt (normalizingDeterminant X) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, inv_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hr'.le, mul_pow _ (Real.sqrt _),
      Real.sq_sqrt hr.le, show (T.u*T.v)^2 = 1 / T.J from (eq_div_iff hj.ne').mpr T.J_relation]
    unfold OpticalTilt.D
    field_simp
  unfold OpticalTilt.weight coherentPrefactor
  rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow, he, mul_pow]

private theorem OpticalTilt.coupling (X : ParameterMatrix) (z : Records n) (β : Amplitudes (ABModes n)) :
    opticalCoupling n (T.F X) (fullAmplitude n (recordAmplitude n z.1 z.2) β) =
      opticalCoupling n X (fullAmplitude n
        (recordAmplitude n (T.rescale z).1 (T.rescale z).2) β) +
      ↑T.s * ↑T.a * inner ℂ (T.rescale z).1 (T.rescale z).2 := by
  rw [opticalCoupling_full_record, opticalCoupling_full_record, PiLp.inner_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [OpticalTilt.rescale, OpticalTilt.F, shifted, bank, corner, Matrix.mul_diagonal,
    Matrix.diagonal_mul, RCLike.inner_apply, Complex.real_smul]
  ring

private theorem OpticalTilt.amplitude (z : Records n) (β : Amplitudes (ABModes n))
    {X : ParameterMatrix} (hX : X ∈ matrixBall) :
    T.multiplier z * opticalGaussianAmplitude n X (fullAmplitude n
      (recordAmplitude n (T.rescale z).1 (T.rescale z).2) β) =
    T.weight n X * opticalGaussianAmplitude n (T.F X)
      (fullAmplitude n (recordAmplitude n z.1 z.2) β) := by
  unfold opticalGaussianAmplitude OpticalTilt.multiplier OpticalTilt.phase
  rw [T.gaussian z β, T.coupling X z β, Real.exp_add,
    Complex.ofReal_mul (Real.exp _) (Real.exp _), Complex.exp_add,
    Complex.exp_add, ← Complex.ofReal_exp]
  have hw := T.weight_prefactor hX n
  linear_combination - (Real.exp (-T.s * (T.h * ‖(T.rescale z).1‖^2 + ‖(T.rescale z).2‖^2) / 2) : ℂ) *
    (Real.exp (-‖fullAmplitude n (recordAmplitude n (T.rescale z).1 (T.rescale z).2) β‖ ^ 2 / 2) : ℂ) *
    Complex.exp (opticalCoupling n X (fullAmplitude n
      (recordAmplitude n (T.rescale z).1 (T.rescale z).2) β)) *
    Complex.exp (↑T.s * ↑T.a * inner ℂ (T.rescale z).1 (T.rescale z).2) * hw
end CVQKD.Discrete
end

/-! An exact identity of retained vectors for the affine change of variables.
The common phase is kept until after superposition. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} (T : OpticalTilt)
open CVQKD.Discrete.OpticalTilt

theorem solution (hn : 0 < n) (z : Records n)
    {X : ParameterMatrix} (hX : X ∈ matrixBall) :
    T.multiplier z • retainedVector n X (T.rescale z) =
      T.weight n X • retainedVector n (T.F X) z := by
  apply eq_of_optical_inner_eq
  intro β
  rw [inner_smul_right, inner_smul_right, retainedVector_opticalKernel n hn X hX,
    retainedVector_opticalKernel n hn (T.F X) (T.image hX)]
  exact T.amplitude z β hX
