-- Prove2me | solution 1 for HKOT23.BHH.tensorBlockGround_frame_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:27:09.572651+00:00
-- url     : https://prove2.me/submissions/abd77e95-b739-4275-a49c-fe3907ffbb52

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_e1.hex_6d.Def_HKOT23Verified_HKOT23GroundChainCoordinates
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_e4.hex_97.Def_HKOT23Verified_HKOT23TensorFrameTransport
import Definitions.hex_74.hex_ff.Def_HKOT23Verified_HKOT23TensorGroundFrameBound
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8a.hex_38.Thm_HKOT23_BHH_actual_ground_chain_frame_approximation
import Theorems.hex_34.hex_e1.Thm_HKOT23_BHH_wordTensorJoin_frame
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.BHH.groundWordTensorNorm
attribute [local instance] HKOT23.BHH.groundWordTensorInner
attribute [local instance] HKOT23.BHH.groundWordTensorComplete
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH
open InnerProductSpace

theorem isometry_conj_norm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) : ‖e.conjStarAlgEquiv A‖=‖A‖ :=
  NonUnitalStarAlgHom.norm_map e.conjStarAlgEquiv e.conjStarAlgEquiv.injective A



theorem isometry_pullback_error {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (X : E →L[ℂ] E) (P : F →L[ℂ] F) (eps : ℝ)
    (h : ‖e.conjStarAlgEquiv X-P‖ ≤ eps) :
    ‖X-e.conjStarAlgEquiv.symm P‖ ≤ eps := by
  calc
    _ = ‖e.conjStarAlgEquiv (X-e.conjStarAlgEquiv.symm P)‖ :=
      (isometry_conj_norm e _).symm
    _ = ‖e.conjStarAlgEquiv X-P‖ := by rw [map_sub,e.conjStarAlgEquiv.apply_symm_apply]
    _ ≤ eps := h













end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator

namespace HKOT23.BHH
open InnerProductSpace









theorem permutationChainFrame_CLM (d r n : ℕ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)) (permutationChainFrame d r n)=
      ∑ π,rankOne ℂ (tensorVector (permutationVector d r π) n)
        (tensorVector (permutationVector d r π) n) := by
  classical
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun _ ℂ).toBasis.ext
  intro y
  ext x
  simp [EuclideanSpace.basisFun_apply,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_single,
    permutationChainFrame,permutationChainFrameMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
    rankOne_apply,EuclideanSpace.inner_single_right,smul_eq_mul,mul_comm]







end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace
attribute [local instance] HKOT23.BHH.groundWordTensorNorm
attribute [local instance] HKOT23.BHH.groundWordTensorInner
attribute [local instance] HKOT23.BHH.groundWordTensorComplete

theorem solution (n m : ℕ) (h : 2 ≤ n+m) (k : ℕ)
    (hk : ((k+1:ℕ):ℝ)^2 ≤ (2:ℝ)^(n+m)) :
    ‖(∑ π,TensorProduct.mapL
      (rankOne ℂ (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) n)
        (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) n))
      (rankOne ℂ (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) m)
        (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) m)))-HKOT23.BHH.tensorBlockGround n m h k‖ ≤
      ((k+1:ℕ):ℝ)^2/(2:ℝ)^(n+m) := by
  let e := HKOT23.BHH.wordTensorJoin (I := ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2))) n m
  change ‖_-e.conjStarAlgEquiv.symm
    ((Matrix.toEuclideanCLM (𝕜 := ℂ))
      (section5_reindex_hom (HKOT23.BHH.momentChainEquiv 2 k (n+m)) (HKOT23.BHH.localGroundProjection h k)))‖ ≤ _
  apply HKOT23.BHH.isometry_pullback_error e
  change ‖(HKOT23.BHH.wordTensorJoin n m).conjStarAlgEquiv
    (∑ π,TensorProduct.mapL
      (rankOne ℂ (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) n)
        (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) n))
      (rankOne ℂ (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) m)
        (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) m)))-
      (Matrix.toEuclideanCLM (𝕜 := ℂ))
        (section5_reindex_hom (HKOT23.BHH.momentChainEquiv 2 k (n+m)) (HKOT23.BHH.localGroundProjection h k))‖ ≤ _
  rw [HKOT23.BHH.wordTensorJoin_frame,← HKOT23.BHH.permutationChainFrame_CLM,← map_sub,
    Matrix.l2_opNorm_toEuclideanCLM]
  exact HKOT23.BHH.actual_ground_chain_frame_approximation h k hk
