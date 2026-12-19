-- Prove2me | solution 1 for CVQKD.Discrete.OpticalTilt.bad_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:54:03.436999+00:00
-- url     : https://prove2.me/submissions/2712814f-cd6c-4900-a187-1455de509ac5

import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_58.hex_83.Thm_CVQKD_Discrete_OpticalTilt_D_pos
import Theorems.hex_0a.hex_3c.Thm_CVQKD_Discrete_OpticalTilt_integrable_image
import Theorems.hex_ec.hex_00.Thm_CVQKD_Discrete_OpticalTilt_jacobian
import Theorems.hex_7d.hex_ea.Thm_CVQKD_Discrete_OpticalTilt_push
import Theorems.hex_77.hex_ff.Thm_CVQKD_Discrete_OpticalTilt_transform_superposition
import Theorems.hex_90.hex_35.Thm_CVQKD_Discrete_ambient_bessel
import Theorems.hex_a5.hex_b3.Thm_CVQKD_Discrete_score_weight
import Theorems.hex_7f.hex_50.Thm_CVQKD_Discrete_transported_synthesis

noncomputable section

section
/-! The full physical bad-score estimate for any measurable part of
the compact coherent resolution. The coefficient norm remains local. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ} (T : OpticalTilt)

open CVQKD.TraceClass

private theorem OpticalTilt.weight_identity (n : ℕ) {X : ParameterMatrix} (hX : X ∈ matrixBall) :
    ‖T.weight n X‖ ^ 2 * T.D X ^ n = 1 := by
  have hd := T.D_pos hX
  unfold OpticalTilt.weight
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,← pow_mul, Nat.mul_comm, pow_mul,
    inv_pow,Real.sq_sqrt hd.le,← mul_pow,inv_mul_cancel₀ hd.ne',one_pow]
end CVQKD.Discrete
end

/-! The full physical bad-score estimate for any measurable part of
the compact coherent resolution. The coefficient norm remains local. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} (T : OpticalTilt)
open CVQKD.TraceClass
open CVQKD.Discrete.OpticalTilt

theorem solution (hn : 4 ≤ n) {S : Set ParameterMatrix}
    (hS : MeasurableSet S) (hin : S ⊆ matrixBall)
    (b : ParameterMatrix → ℂ) (hb : IntegrableOn b S (manuscriptMeasure n))
    (h2 : IntegrableOn (fun X => ‖b X‖ ^ 2) S (manuscriptMeasure n))
    (P u : ℝ) (hbad : S ⊆ T.bad n P u) :
    twoModeForm T.s T.h T.a (physicalEveEquiv n
      (∫ X in S, b X • normalizedCoherent n X ∂manuscriptMeasure n)) ≤
      Real.exp (-(P+u)) * ∫ X in S, ‖b X‖^2 ∂manuscriptMeasure n := by
  have ha : ∀ᵐ X ∂(manuscriptMeasure n).restrict S, X ∈ matrixBall :=
    (ae_restrict_mem hS).mono (fun _ hx => hin hx)
  have hn0 : 0 < n := by omega
  rw [T.transform_superposition hn0 ha hb, ← integral_const_mul]
  apply transported_synthesis T.F T.j T.continuous.measurable T.j_measurable (T.push hn hS hin)
    (normalizedCoherent n) (ambient_bessel hn) (fun X => b X * T.weight n X)
    (T.integrable_image hn0 ha hb) _ (Integrable.const_mul h2 _)
  filter_upwards [ae_restrict_mem hS] with X hX
  have hx := hin hX
  have hw : ‖T.weight n X‖^2 ≤ Real.exp (-(P+u)) * (T.j X : ℝ) := by
    apply score_weight (n-4) (T.D_pos hx) _ (T.jacobian hx)
    · rw [Real.exp_neg, ← div_eq_inv_mul]
      exact (one_le_div (Real.exp_pos _)).mpr (hbad hX)
    · rw [Nat.sub_add_cancel hn]
      exact T.weight_identity n hx
  refine ⟨by positivity, ?_⟩
  rw [norm_mul, mul_pow]
  exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (by ring)
