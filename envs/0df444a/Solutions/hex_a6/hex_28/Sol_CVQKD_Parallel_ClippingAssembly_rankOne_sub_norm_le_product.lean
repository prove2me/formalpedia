-- Prove2me | solution 1 for CVQKD.Parallel.ClippingAssembly.rankOne_sub_norm_le_product
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:32.407374+00:00
-- url     : https://prove2.me/submissions/4857f233-3287-4b9e-a12b-9c0d22d41497

import Definitions.hex_b6.hex_b3.Def_CVQKD_Parallel_ClippingAssembly_Gentle
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity

noncomputable section

section
/-! Homogeneous rank-one disturbance in the genuine, unhalved Hermitian
trace norm. The Hilbert space is arbitrary and complete. No bound on the
norm of the input vector, finite-dimensional reduction, or commutation of
independent filters is assumed. -/

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace NormedSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The sharp product bound follows by normalizing two auxiliary vectors;
this does not normalize the density or impose a local mass bound. -/
private theorem vectorCross_norm_le (a b : H) :
    ‖vectorCross a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  let B := vectorCrossBilin (H := H)
  change ‖B a b‖ ≤ _
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hu := vectorCross_norm_le_square (normalize a) (normalize b)
  rw [norm_normalize ha, norm_normalize hb] at hu
  have heq : B a b = ‖a‖ • ‖b‖ • B (normalize a) (normalize b) := by
    conv_lhs => rw [← norm_smul_normalize a, ← norm_smul_normalize b]
    simp only [map_smul, LinearMap.smul_apply]
    exact smul_comm _ _ _
  rw [heq, norm_smul, norm_smul, norm_norm, norm_norm]
  have h := mul_le_mul_of_nonneg_left hu (mul_nonneg (norm_nonneg a) (norm_nonneg b))
  dsimp [B] at *
  nlinarith
end CVQKD.Parallel.ClippingAssembly
end

/-! Homogeneous rank-one disturbance in the genuine, unhalved Hermitian
trace norm. The Hilbert space is arbitrary and complete. No bound on the
norm of the input vector, finite-dimensional reduction, or commutation of
independent filters is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace NormedSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution (v w : H) :
    ‖rankOneHermitian v - rankOneHermitian w‖ ≤ ‖v - w‖ * ‖v + w‖ := by
  have heq : rankOneHermitian v - rankOneHermitian w =
      (1 / 2 : ℝ) • vectorCross (v - w) (v + w) := by
    apply operator_injective
    ext x
    simp only [map_sub, map_smul, rankOneHermitian_operator, vectorCross_operator,
      sub_apply, add_apply, smul_apply, rankOne_apply, inner_add_left]
    module
  rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := vectorCross_norm_le (v - w) (v + w)
  nlinarith
