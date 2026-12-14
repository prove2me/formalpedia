-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P07.delta_jointConvex
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:14:04.520196+00:00
-- url     : https://prove2.me/submissions/9e1b1b6f-e756-4f96-9f71-75caa5c7423b

import Definitions.hex_a9.hex_94.Def_QAlgorithms_Papers_Independent_Intakenext100_P07

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P07
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma trace_test_le (M E : paperMat I) (hE : IsEffect E) :
    ‖(M * E).trace‖ ≤ positiveNorm M := by
  unfold positiveNorm
  refine le_csSup ?_ ⟨E, hE, rfl⟩
  have hc : Continuous (fun F : paperMat I => ‖(M * F).trace‖) :=
    (continuous_const.mul continuous_id).matrix_trace.norm
  refine ((isCompact_closedBall (0 : paperMat I) 1).bddAbove_image hc.continuousOn).mono ?_
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨F, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg F hF.1.nonneg).mpr (Matrix.le_iff.mpr hF.2)

theorem solution [Nonempty I] (r s t u : paperMat I) (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    paperDelta (paperMix a r s) (paperMix a t u) ≤ a*paperDelta r t+(1-a)*paperDelta s u := by
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  have hzero : IsEffect (0 : paperMat I) :=
    ⟨Matrix.PosSemidef.zero, by rw [sub_zero]; exact Matrix.PosSemidef.one⟩
  unfold paperDelta
  unfold positiveNorm
  refine csSup_le ⟨_, 0, hzero, rfl⟩ ?_
  rintro _ ⟨E, hE, rfl⟩
  rw [paperMix, paperMix, add_sub_add_comm, ← smul_sub, ← smul_sub,
    Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha.1, Real.norm_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (trace_test_le (r - t) E hE) ha.1)
    (mul_le_mul_of_nonneg_left (trace_test_le (s - u) E hE) hb)

end
