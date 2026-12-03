-- Prove2me | solution 1 for HKOT23.BHH.permutation_weighted_frame_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:16.449722+00:00
-- url     : https://prove2.me/submissions/d7a848f8-33dc-4852-8f7b-d72bc4f29814

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_87.hex_52.Def_HKOT23Verified_HKOT23CanonicalHaarBasis
import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Definitions.hex_9f.hex_03.Def_HKOT23Verified_HKOT23WeightedFrameNorm
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_3e.hex_a6.Thm_HKOT23_BHH_permutationChainFrame_gram
import Theorems.hex_14.hex_61.Thm_HKOT23_BHH_permutation_gram_operator_bound
import Theorems.hex_b6.hex_7f.Thm_HKOT23_BHH_weightedFrame_norm_le
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH





theorem rectangularMatrixMap_mul {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    rectangularMatrixMap (A*B)=rectangularMatrixMap A ∘L rectangularMatrixMap B := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  exact congrFun (Matrix.mulVec_mulVec x.ofLp A B).symm i

theorem rectangularMatrixMap_adjoint {I J : Type*} [Fintype I] [Fintype J]
    (B : Matrix I J ℂ) : (rectangularMatrixMap B).adjoint=rectangularMatrixMap B.conjTranspose := by
  classical
  unfold rectangularMatrixMap
  rw [← LinearMap.adjoint_toContinuousLinearMap,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

theorem rectangularMatrixMap_square {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) : rectangularMatrixMap B=(Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) B := rfl







end HKOT23.BHH

end
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH











/-- A Gram error eps bounds the squared synthesis norm by 1+eps. -/
theorem synthesis_norm_sq_le_of_gram_error {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J]
    (B : Matrix I J ℂ) (eps : ℝ) (hGram : ‖B.conjTranspose*B-1‖ ≤ eps) :
    ‖rectangularMatrixMap B‖^2 ≤ 1+eps := by
  have hn := ContinuousLinearMap.norm_adjoint_comp_self (rectangularMatrixMap B)
  rw [rectangularMatrixMap_adjoint,← rectangularMatrixMap_mul,rectangularMatrixMap_square,
    Matrix.l2_opNorm_toEuclideanCLM] at hn
  rw [pow_two,← hn]
  calc
    _ = ‖(B.conjTranspose*B-1)+1‖ := by congr 1; abel
    _ ≤ ‖B.conjTranspose*B-1‖+‖(1:Matrix J J ℂ)‖ := norm_add_le _ _
    _ ≤ eps+1 := by
      simpa only [norm_one] using add_le_add hGram (le_refl ‖(1:Matrix J J ℂ)‖)
    _ = 1+eps := add_comm _ _

/-- Weighted-frame estimate with the same prefactor used in BHH16
(75). Its hypotheses are a Gram error and actual block norm bounds. -/
theorem weightedFrame_norm_of_gram_error {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nonempty J]
    (B : Matrix I J ℂ) (Y : J → Matrix K K ℂ)
    (eps C : ℝ) (hGram : ‖B.conjTranspose*B-1‖ ≤ eps)
    (hC : 0 ≤ C) (hY : ∀ j,‖Y j‖ ≤ C) :
    ‖weightedFrameMatrix B Y‖ ≤ (1+eps)*C :=
  (weightedFrame_norm_le B Y C hC hY).trans
    (mul_le_mul_of_nonneg_right (synthesis_norm_sq_le_of_gram_error B eps hGram) hC)

end HKOT23.BHH

end
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {d : ℕ} (hd : 0 < d)
    (r n : ℕ) (hr : (r:ℝ)^2 ≤ (d:ℝ)^n)
    {K : Type*} [Fintype K] [DecidableEq K]
    (Y : Equiv.Perm (Fin r) → Matrix K K ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hY : ∀ π,‖Y π‖ ≤ C) :
    ‖HKOT23.BHH.weightedFrameMatrix (HKOT23.BHH.permutationChainFrameMatrix d r n) Y‖ ≤
      (1+(r:ℝ)^2/(d:ℝ)^n)*C := by
  classical
  have hh : (r:ℝ)^2 ≤ ((d^n:ℕ):ℝ) := by simpa only [Nat.cast_pow] using hr
  have hGram : ‖(HKOT23.BHH.permutationChainFrameMatrix d r n).conjTranspose*
      HKOT23.BHH.permutationChainFrameMatrix d r n-1‖ ≤ (r:ℝ)^2/(d:ℝ)^n := by
    rw [HKOT23.BHH.permutationChainFrame_gram hd]
    simpa only [Nat.cast_pow] using
      HKOT23.BHH.permutation_gram_operator_bound (pow_pos hd n) (HKOT23.BHH.canonicalHaarBasis (d^n)) r hh
  exact HKOT23.BHH.weightedFrame_norm_of_gram_error _ Y _ C hGram hC hY
