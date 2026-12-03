-- Prove2me | solution 1 for HKOT23.BHH.unconditional_split_projection_mixing
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:15:04.582039+00:00
-- url     : https://prove2.me/submissions/8099f617-4482-4f78-8986-884e9250e8fa

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Definitions.hex_87.hex_52.Def_HKOT23Verified_HKOT23CanonicalHaarBasis
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
import Definitions.hex_c6.hex_ed.Def_HKOT23Verified_HKOT23SplitGroundProjections
import Definitions.hex_07.hex_f6.Def_HKOT23Verified_HKOT23SplitProjectionErrors
import Definitions.hex_fb.hex_74.Def_HKOT23Verified_HKOT23SplitWordIsometry
import Definitions.hex_9b.hex_3e.Def_HKOT23Verified_HKOT23UnconditionalSplitMixing
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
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
import Theorems.hex_ce.hex_ab.Thm_HKOT23_BHH_euclidean_frame_support_eq_spanProjection
import Theorems.hex_a8.hex_38.Thm_HKOT23_BHH_frameSpanProjection_conj
import Theorems.hex_58.hex_18.Thm_HKOT23_BHH_frameSpanProjection_isStarProjection
import Theorems.hex_82.hex_7e.Thm_HKOT23_BHH_frame_operator_support_bound
import Theorems.hex_3e.hex_a6.Thm_HKOT23_BHH_permutationChainFrame_gram
import Theorems.hex_14.hex_61.Thm_HKOT23_BHH_permutation_gram_operator_bound
import Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
import Theorems.hex_a3.hex_51.Thm_HKOT23_BHH_safe_split_projection_mixing
import Theorems.hex_73.hex_b3.Thm_HKOT23_BHH_splitPrefixProjection_nested
import Theorems.hex_af.hex_2a.Thm_HKOT23_BHH_wordTensorJoin_tensorVector
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.BHH.unconditionalSplitNorm
attribute [local instance] HKOT23.BHH.unconditionalSplitInner
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis)















/-- BHH16 (55), on the actual tensor-product coefficient space. The
projection is onto the span of the permutation tensor vectors; identifying
this span with the local Hamiltonian ground space is a separate result. -/
theorem permutation_chain_frame_projection_bound {d : ℕ} (hd : 0 < d)
    (r n : ℕ) (H : HaarBasis (d^n)) (hr : (r:ℝ)^2 ≤ (d:ℝ)^n) :
    ‖permutationChainFrame d r n-permutationChainSpanProjection d r n‖ ≤
      (r:ℝ)^2/(d:ℝ)^n := by
  have hGram : ‖(permutationChainFrameMatrix d r n).conjTranspose*
      permutationChainFrameMatrix d r n-1‖ ≤ (r:ℝ)^2/(d:ℝ)^n := by
    rw [permutationChainFrame_gram hd]
    have hh : (r:ℝ)^2 ≤ ((d^n:ℕ):ℝ) := by simpa only [Nat.cast_pow] using hr
    simpa only [Nat.cast_pow] using permutation_gram_operator_bound (pow_pos hd n) H r hh
  exact frame_operator_support_bound (permutationChainFrameMatrix d r n)
    ((r:ℝ)^2/(d:ℝ)^n) (by positivity) hGram

end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23.BHH

theorem safeMixingWindow_moment_margin {r : ℕ} (hr : 0 < r) :
    2*r^2 ≤ 2^safeMixingWindow r := by
  have hp := (safeMixingWindow_bounds hr).2.2
  have h23 : r^2 ≤ r^3 := pow_le_pow_right' (by omega : 1 ≤ r) (by omega)
  nlinarith





end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator

namespace HKOT23.BHH
open InnerProductSpace







noncomputable local instance euclideanTensorComplete (I K : Type*) [Fintype I] [Fintype K] :
    CompleteSpace (EuclideanSpace ℂ I ⊗[ℂ] EuclideanSpace ℂ K) :=
  FiniteDimensional.complete ℂ _



















end HKOT23.BHH

end
section
set_option autoImplicit false
open scoped TensorProduct

namespace HKOT23.BHH

section TensorSums
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem mapL_sum_left {J : Type*} (s : Finset J)
    (A : J → E →L[ℂ] E) (B : F →L[ℂ] F) :
    TensorProduct.mapL (∑ j ∈ s,A j) B=∑ j ∈ s,TensorProduct.mapL (A j) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.sum_insert hj,TensorProduct.mapL_add_left,ih]

theorem mapL_sum_right {J : Type*} (s : Finset J)
    (A : E →L[ℂ] E) (B : J → F →L[ℂ] F) :
    TensorProduct.mapL A (∑ j ∈ s,B j)=∑ j ∈ s,TensorProduct.mapL A (B j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.sum_insert hj,TensorProduct.mapL_add_right,ih]

theorem mapL_sub_right (A : E →L[ℂ] E) (B C : F →L[ℂ] F) :
    TensorProduct.mapL A (B-C)=TensorProduct.mapL A B-TensorProduct.mapL A C := by
  have hh := TensorProduct.mapL_add_right A (B-C) C
  rw [sub_add_cancel] at hh
  exact eq_sub_of_add_eq hh.symm

end TensorSums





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
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator

namespace HKOT23.BHH





theorem permutationChainSpanProjection_CLM (d r n : ℕ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)) (permutationChainSpanProjection d r n)=
      frameSpanProjection (fun π => tensorVector (permutationVector d r π) n) :=
  euclidean_frame_support_eq_spanProjection _

/-- The source quasi-orthogonality estimate stated directly for Hilbert
space frame projections. Its projection is onto the actual frame span. -/
theorem chain_frameSpanProjection_error (r n : ℕ)
    (h : (r:ℝ)^2 ≤ (2:ℝ)^n) :
    ‖(∑ π,InnerProductSpace.rankOne ℂ (tensorVector (permutationVector 2 r π) n)
      (tensorVector (permutationVector 2 r π) n))-
      frameSpanProjection (fun π => tensorVector (permutationVector 2 r π) n)‖ ≤
        (r:ℝ)^2/(2:ℝ)^n := by
  rw [← permutationChainFrame_CLM,← permutationChainSpanProjection_CLM,
    ← map_sub,Matrix.l2_opNorm_toEuclideanCLM]
  exact permutation_chain_frame_projection_bound (by decide : 0 < 2) r n
    (canonicalHaarBasis (2^n)) h

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH



theorem tensor_mapL_isStarProjection {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [CompleteSpace (E ⊗[ℂ] F)]
    (P : E →L[ℂ] E) (Q : F →L[ℂ] F)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    IsStarProjection (TensorProduct.mapL P Q) := by
  apply isStarProjection_iff'.mpr
  refine ⟨?_,?_⟩
  · rw [← TensorProduct.mapL_mul,hP.isIdempotentElem.eq,hQ.isIdempotentElem.eq]
  · change (TensorProduct.mapL P Q).adjoint=TensorProduct.mapL P Q
    rw [TensorProduct.adjoint_mapL,hP.isSelfAdjoint.adjoint_eq,hQ.isSelfAdjoint.adjoint_eq]

theorem tensor_mapL_error_left {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P X : E →L[ℂ] E) (eps : ℝ) (heps : 0 ≤ eps) (h : ‖P-X‖ ≤ eps) :
    ‖TensorProduct.mapL P (1:F →L[ℂ] F)-TensorProduct.mapL X 1‖ ≤ eps := by
  have he : TensorProduct.mapL (P-X) (1:F →L[ℂ] F)=
      TensorProduct.mapL P 1-TensorProduct.mapL X 1 := by
    have hh := TensorProduct.mapL_add_left (P-X) X (1:F →L[ℂ] F)
    rw [sub_add_cancel] at hh
    exact eq_sub_of_add_eq hh.symm
  rw [← he]
  calc
    _ ≤ ‖P-X‖*‖(1:F →L[ℂ] F)‖ := TensorProduct.norm_mapL_le _ _
    _ ≤ eps*1 := mul_le_mul h (ContinuousLinearMap.norm_id_le) (norm_nonneg _) heps
    _ = eps := mul_one _

end HKOT23.BHH

end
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

theorem isometry_conj_projection {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) (hA : IsStarProjection A) :
    IsStarProjection (e.conjStarAlgEquiv A) := hA.map e.conjStarAlgEquiv



theorem isometry_conj_rankOne {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (v w : E) :
    e.conjStarAlgEquiv (rankOne ℂ v w)=rankOne ℂ (e v) (e w) := by
  ext x
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,rankOne_apply,map_smul]
  have hi : inner ℂ w (e.symm x)=inner ℂ (e w) x := by
    simpa only [e.apply_symm_apply] using (e.inner_map_map w (e.symm x)).symm
  rw [hi]

theorem tensor_mapL_rankOne {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (v w : E) (x y : F) :
    TensorProduct.mapL (rankOne ℂ v w) (rankOne ℂ x y)=
      rankOne ℂ (v ⊗ₜ[ℂ] x) (w ⊗ₜ[ℂ] y) := by
  apply ContinuousLinearMap.coe_injective
  apply TensorProduct.ext'
  intro a b
  change TensorProduct.mapL (rankOne ℂ v w) (rankOne ℂ x y) (a ⊗ₜ[ℂ] b)=
    rankOne ℂ (v ⊗ₜ[ℂ] x) (w ⊗ₜ[ℂ] y) (a ⊗ₜ[ℂ] b)
  simp only [TensorProduct.mapL_tmul,rankOne_apply,TensorProduct.inner_tmul,
    TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,mul_comm]









end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH
open InnerProductSpace

theorem isometry_conj_norm_sub {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (A B : E →L[ℂ] E) :
    ‖e.conjStarAlgEquiv A-e.conjStarAlgEquiv B‖=‖A-B‖ := by
  rw [← map_sub,isometry_conj_norm]

theorem isometry_conj_sum {E F J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype J]
    (e : E ≃ₗᵢ[ℂ] F) (A : J → E →L[ℂ] E) :
    e.conjStarAlgEquiv (∑ j,A j)=∑ j,e.conjStarAlgEquiv (A j) := map_sum _ _ _

/-- Transport the proved chain quasi-orthogonality estimate through any
explicitly supplied unitary word-coordinate map. -/
theorem frame_error_of_word_isometry {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (r n : ℕ) (u : Equiv.Perm (Fin r) → E)
    (e : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → ((Fin r → Fin 2) × (Fin r → Fin 2))))
    (hu : ∀ j,e (u j)=tensorVector (permutationVector 2 r j) n)
    (h : (r:ℝ)^2 ≤ (2:ℝ)^n) :
    ‖(∑ j,rankOne ℂ (u j) (u j))-frameSpanProjection u‖ ≤ (r:ℝ)^2/(2:ℝ)^n := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  rw [← isometry_conj_norm e,map_sub,map_sum,frameSpanProjection_conj]
  simp only [isometry_conj_rankOne,hu]
  exact chain_frameSpanProjection_error r n h

theorem tensor_mapL_error_right {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P X : F →L[ℂ] F) (eps : ℝ) (heps : 0 ≤ eps) (h : ‖P-X‖ ≤ eps) :
    ‖TensorProduct.mapL (1:E →L[ℂ] E) P-TensorProduct.mapL 1 X‖ ≤ eps := by
  rw [← mapL_sub_right]
  calc
    _ ≤ ‖(1:E →L[ℂ] E)‖*‖P-X‖ := TensorProduct.norm_mapL_le _ _
    _ ≤ 1*eps := mul_le_mul ContinuousLinearMap.norm_id_le h (norm_nonneg _) (by norm_num)
    _ = eps := one_mul _

theorem assoc_conj_tensorMap {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [CompleteSpace (E ⊗[ℂ] F)] [CompleteSpace (F ⊗[ℂ] G)]
    [CompleteSpace ((E ⊗[ℂ] F) ⊗[ℂ] G)] [CompleteSpace (E ⊗[ℂ] (F ⊗[ℂ] G))]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) (C : G →L[ℂ] G) :
    (TensorProduct.assocIsometry ℂ E F G).conjStarAlgEquiv
      (TensorProduct.mapL (TensorProduct.mapL A B) C)=TensorProduct.mapL A (TensorProduct.mapL B C) := by
  apply ContinuousLinearMap.coe_injective
  apply TensorProduct.ext_threefold'
  intro x y z
  change (TensorProduct.assocIsometry ℂ E F G)
    (TensorProduct.mapL (TensorProduct.mapL A B) C
      ((TensorProduct.assocIsometry ℂ E F G).symm (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))))=
    TensorProduct.mapL A (TensorProduct.mapL B C) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))
  simp only [TensorProduct.assocIsometry_symm_apply,TensorProduct.assoc_symm_tmul,
    TensorProduct.mapL_tmul,TensorProduct.assocIsometry_apply,TensorProduct.assoc_tmul]

theorem assoc_conj_prefix_frame {E F G J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [CompleteSpace (E ⊗[ℂ] F)] [CompleteSpace (F ⊗[ℂ] G)]
    [CompleteSpace ((E ⊗[ℂ] F) ⊗[ℂ] G)] [CompleteSpace (E ⊗[ℂ] (F ⊗[ℂ] G))]
    [Fintype J] (a : J → E) (b : J → F) :
    (TensorProduct.assocIsometry ℂ E F G).conjStarAlgEquiv
      (TensorProduct.mapL (∑ j,rankOne ℂ (a j ⊗ₜ[ℂ] b j) (a j ⊗ₜ[ℂ] b j)) (1:G →L[ℂ] G))=
      ∑ j,TensorProduct.mapL (rankOne ℂ (a j) (a j))
        (TensorProduct.mapL (rankOne ℂ (b j) (b j)) (1:G →L[ℂ] G)) := by
  simp only [mapL_sum_left,isometry_conj_sum,← tensor_mapL_rankOne,assoc_conj_tensorMap]

theorem prefix_frame_error_of_pair_error {E F G J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [CompleteSpace (E ⊗[ℂ] F)] [CompleteSpace (F ⊗[ℂ] G)]
    [CompleteSpace ((E ⊗[ℂ] F) ⊗[ℂ] G)] [CompleteSpace (E ⊗[ℂ] (F ⊗[ℂ] G))]
    [Fintype J] (a : J → E) (b : J → F) (P : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F))
    (eps : ℝ) (heps : 0 ≤ eps)
    (h : ‖(∑ j,rankOne ℂ (a j ⊗ₜ[ℂ] b j) (a j ⊗ₜ[ℂ] b j))-P‖ ≤ eps) :
    ‖(∑ j,TensorProduct.mapL (rankOne ℂ (a j) (a j))
      (TensorProduct.mapL (rankOne ℂ (b j) (b j)) (1:G →L[ℂ] G)))-
      (TensorProduct.assocIsometry ℂ E F G).conjStarAlgEquiv (TensorProduct.mapL P 1)‖ ≤ eps := by
  let e := TensorProduct.assocIsometry ℂ E F G
  have hh := tensor_mapL_error_left (F := G) _ _ eps heps h
  rw [← isometry_conj_norm_sub e,assoc_conj_prefix_frame] at hh
  exact hh

end HKOT23.BHH

end
section
attribute [local instance] HKOT23.BHH.splitGroundNorm
attribute [local instance] HKOT23.BHH.splitGroundInner
attribute [local instance] HKOT23.BHH.splitGroundComplete
attribute [local instance] HKOT23.BHH.splitGroundLeftNorm
attribute [local instance] HKOT23.BHH.splitGroundLeftInner
attribute [local instance] HKOT23.BHH.splitGroundLeftComplete
attribute [local instance] HKOT23.BHH.euclideanTensorComplete
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH























theorem splitLocalProjection_isStarProjection {I J : Type*} [Fintype I]
    (v : J → EuclideanSpace ℂ I) (n ell : ℕ) : IsStarProjection (splitLocalProjection v n ell) :=
  tensor_mapL_isStarProjection _ _ (.one _) (frameSpanProjection_isStarProjection _)

theorem splitPrefixProjection_isStarProjection {I J : Type*} [Fintype I]
    (v : J → EuclideanSpace ℂ I) (n ell : ℕ) : IsStarProjection (splitPrefixProjection v n ell) := by
  dsimp only [splitPrefixProjection]
  apply isometry_conj_projection
  exact tensor_mapL_isStarProjection _ _ (frameSpanProjection_isStarProjection _) (.one _)

theorem splitGlobalProjection_isStarProjection {I J : Type*} [Fintype I]
    (v : J → EuclideanSpace ℂ I) (n ell : ℕ) : IsStarProjection (splitGlobalProjection v n ell) :=
  frameSpanProjection_isStarProjection _





end HKOT23.BHH

end

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH



theorem singletonWordIsometry_tensorVector {I : Type*} [Fintype I]
    (v : EuclideanSpace ℂ I) : singletonWordIsometry I v=tensorVector v 1 := by
  ext x
  simp [singletonWordIsometry,LinearIsometryEquiv.piLpCongrLeft_apply,tensorVector,
    Equiv.piCongrLeft',Equiv.funUnique]







theorem suffixWordJoin_tensorVector {I : Type*} [Fintype I] [DecidableEq I]
    (v : EuclideanSpace ℂ I) (ell : ℕ) :
    suffixWordJoin I ell (tensorVector v ell ⊗ₜ[ℂ] v)=tensorVector v (ell+1) := by
  change wordTensorJoin ell 1
    (tensorVector v ell ⊗ₜ[ℂ] singletonWordIsometry I v)=_
  rw [singletonWordIsometry_tensorVector,wordTensorJoin_tensorVector]



theorem splitWordJoin_tensorVector {I : Type*} [Fintype I] [DecidableEq I]
    (v : EuclideanSpace ℂ I) (n ell : ℕ) :
    splitWordJoin I n ell (tensorVector v n ⊗ₜ[ℂ] (tensorVector v ell ⊗ₜ[ℂ] v))=
      tensorVector v (n+(ell+1)) := by
  change wordTensorJoin n (ell+1)
    (tensorVector v n ⊗ₜ[ℂ] suffixWordJoin I ell (tensorVector v ell ⊗ₜ[ℂ] v))=_
  rw [suffixWordJoin_tensorVector,wordTensorJoin_tensorVector]

end HKOT23.BHH

end
section
attribute [local instance] HKOT23.BHH.splitErrorNorm
attribute [local instance] HKOT23.BHH.splitErrorInner
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH
open InnerProductSpace





noncomputable local instance splitErrorComplete (I : Type*) [Fintype I] (n ell : ℕ) :
    CompleteSpace (SplitChainSpace I n ell) := FiniteDimensional.complete ℂ _

noncomputable local instance splitErrorPairComplete (I K : Type*) [Fintype I] [Fintype K] :
    CompleteSpace (EuclideanSpace ℂ I ⊗[ℂ] EuclideanSpace ℂ K) := FiniteDimensional.complete ℂ _

noncomputable local instance splitErrorLeftComplete (I : Type*) [Fintype I] (n ell : ℕ) :
    CompleteSpace ((EuclideanSpace ℂ (Fin n → I) ⊗[ℂ] EuclideanSpace ℂ (Fin ell → I)) ⊗[ℂ]
      EuclideanSpace ℂ I) :=
  (TensorProduct.assocIsometry ℂ (EuclideanSpace ℂ (Fin n → I))
    (EuclideanSpace ℂ (Fin ell → I)) (EuclideanSpace ℂ I)).toIsometryEquiv.completeSpace_iff.mpr
      (splitErrorComplete I n ell)



theorem splitGlobalProjection_frame_error (r n ell : ℕ)
    (h : (r:ℝ)^2 ≤ (2:ℝ)^(n+(ell+1))) :
    ‖splitGlobalFrame (permutationVector 2 r) n ell-
      splitGlobalProjection (permutationVector 2 r) n ell‖ ≤ (r:ℝ)^2/(2:ℝ)^(n+(ell+1)) := by
  have hh := frame_error_of_word_isometry r (n+(ell+1))
    (fun j => tensorVector (permutationVector 2 r j) n ⊗ₜ[ℂ]
      (tensorVector (permutationVector 2 r j) ell ⊗ₜ[ℂ] permutationVector 2 r j))
    (splitWordJoin _ n ell) (fun j => splitWordJoin_tensorVector _ n ell) h
  simpa only [splitGlobalFrame,splitGlobalProjection,← tensor_mapL_rankOne] using hh

theorem splitLocalProjection_frame_error (r n ell : ℕ)
    (h : (r:ℝ)^2 ≤ (2:ℝ)^(ell+1)) :
    ‖splitLocalFrame (permutationVector 2 r) n ell-
      splitLocalProjection (permutationVector 2 r) n ell‖ ≤ (r:ℝ)^2/(2:ℝ)^(ell+1) := by
  have hh := frame_error_of_word_isometry r (ell+1)
    (fun j => tensorVector (permutationVector 2 r j) ell ⊗ₜ[ℂ] permutationVector 2 r j)
    (suffixWordJoin _ ell) (fun j => suffixWordJoin_tensorVector _ ell) h
  have he := tensor_mapL_error_right
    (E := EuclideanSpace ℂ (Fin n → ((Fin r → Fin 2) × (Fin r → Fin 2))))
    _ _ _ (by positivity) hh
  simpa only [splitLocalFrame,splitLocalProjection,← tensor_mapL_rankOne,
    mapL_sum_right] using he

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem splitPrefixProjection_frame_error (r n ell : ℕ)
    (h : (r:ℝ)^2 ≤ (2:ℝ)^(n+ell)) :
    ‖splitPrefixFrame (permutationVector 2 r) n ell-
      splitPrefixProjection (permutationVector 2 r) n ell‖ ≤ (r:ℝ)^2/(2:ℝ)^(n+ell) := by
  let I := ((Fin r → Fin 2) × (Fin r → Fin 2))
  have hh := frame_error_of_word_isometry r (n+ell)
    (fun j => tensorVector (permutationVector 2 r j) n ⊗ₜ[ℂ] tensorVector (permutationVector 2 r j) ell)
    (wordTensorJoin n ell) (fun j => wordTensorJoin_tensorVector _ n ell) h
  exact prefix_frame_error_of_pair_error (G := EuclideanSpace ℂ I)
    (fun j => tensorVector (permutationVector 2 r j) n)
    (fun j => tensorVector (permutationVector 2 r j) ell)
    (frameSpanProjection (fun j => tensorVector (permutationVector 2 r j) n ⊗ₜ[ℂ]
      tensorVector (permutationVector 2 r j) ell))
    ((r:ℝ)^2/(2:ℝ)^(n+ell)) (by positivity) hh

end HKOT23.BHH

end

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH





noncomputable local instance unconditionalSplitComplete (I : Type*) [Fintype I] (n ell : ℕ) :
    CompleteSpace (SplitChainSpace I n ell) := FiniteDimensional.complete ℂ _





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
attribute [local instance] HKOT23.BHH.unconditionalSplitNorm
attribute [local instance] HKOT23.BHH.unconditionalSplitInner
attribute [local instance] HKOT23.BHH.unconditionalSplitComplete

theorem solution {r : ℕ} (hr : 0 < r)
    (n : ℕ) (hn : HKOT23.BHH.safeMixingWindow r-1 ≤ n) :
    ‖HKOT23.BHH.splitLocalProjection (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)*
      (HKOT23.BHH.splitPrefixProjection (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)-
        HKOT23.BHH.splitGlobalProjection (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r))‖ ≤
      1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow r)) := by
  have hmargin := HKOT23.BHH.safeMixingWindow_moment_margin hr
  have h0 : (r:ℝ)^2 ≤ (2:ℝ)^HKOT23.BHH.safeMixingWindow r := by
    have h : r^2 ≤ 2^HKOT23.BHH.safeMixingWindow r := by omega
    exact_mod_cast h
  have hpow (m : ℕ) (hm : HKOT23.BHH.safeMixingWindow r ≤ m) :
      (2:ℝ)^HKOT23.BHH.safeMixingWindow r ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm
  have hsmall (m : ℕ) (hm : HKOT23.BHH.safeMixingWindow r ≤ m) :
      (r:ℝ)^2/(2:ℝ)^m ≤ (r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (hpow m hm)
  apply HKOT23.BHH.safe_split_projection_mixing hr n hn
    _ _ _ (HKOT23.BHH.splitLocalProjection_isStarProjection _ _ _)
    (HKOT23.BHH.splitPrefixProjection_isStarProjection _ _ _) (HKOT23.BHH.splitGlobalProjection_isStarProjection _ _ _)
    (HKOT23.BHH.splitPrefixProjection_nested _ _ _)
  · rw [norm_sub_rev]
    exact (HKOT23.BHH.splitLocalProjection_frame_error r n _ (h0.trans (hpow _ (by omega)))).trans
      (hsmall _ (by omega))
  · rw [norm_sub_rev]
    exact (HKOT23.BHH.splitPrefixProjection_frame_error r n _ (h0.trans (hpow _ (by omega)))).trans
      (hsmall _ (by omega))
  · rw [norm_sub_rev]
    exact (HKOT23.BHH.splitGlobalProjection_frame_error r n _ (h0.trans (hpow _ (by omega)))).trans
      (hsmall _ (by omega))
