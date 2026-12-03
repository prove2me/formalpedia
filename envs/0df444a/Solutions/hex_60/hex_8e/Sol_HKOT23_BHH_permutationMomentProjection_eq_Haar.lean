-- Prove2me | solution 1 for HKOT23.BHH.permutationMomentProjection_eq_Haar
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:18:07.060906+00:00
-- url     : https://prove2.me/submissions/41d1aa7e-34b7-4c74-bcb3-37291ebe153b

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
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
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_3b.hex_d5.Thm_HKOT23_BHH_canonicalHaarMomentMatrix_range_permutationSpan
import Theorems.hex_4d.hex_b4.Thm_HKOT23_BHH_hermitian_projection_eq_of_range_eq
import Theorems.hex_29.hex_99.Thm_HKOT23_BHH_spectralSupport_factorization
import Theorems.hex_97.hex_44.Thm_HKOT23_BHH_spectralSupport_mul
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)



theorem permutationMomentVector_eq (d k : ℕ) (π : Equiv.Perm (Fin (k+1))) :
    permutationMomentVector d k π=
      (((Real.sqrt ((d:ℝ)^(k+1)))⁻¹:ℝ):ℂ) •
        momentVectorization d k (permutationOp d (k+1) π) := by
  ext x
  rfl















end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH





theorem spectralSupport_range {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    LinearMap.range (spectralSupport A hA).mulVecLin=LinearMap.range A.mulVecLin := by
  obtain ⟨R,hR⟩ := spectralSupport_factorization A hA
  apply le_antisymm
  · rintro x ⟨v,rfl⟩
    refine ⟨R.mulVec v,?_⟩
    change A.mulVec (R.mulVec v)=(spectralSupport A hA).mulVec v
    rw [Matrix.mulVec_mulVec,hR]
  · rintro x ⟨v,rfl⟩
    refine ⟨A.mulVec v,?_⟩
    change (spectralSupport A hA).mulVec (A.mulVec v)=A.mulVec v
    rw [Matrix.mulVec_mulVec,spectralSupport_mul]

theorem frame_operator_range {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (B : Matrix I J ℂ) :
    LinearMap.range (B*B.conjTranspose).mulVecLin=LinearMap.range B.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro x ⟨v,rfl⟩
    refine ⟨B.conjTranspose.mulVec v,?_⟩
    exact Matrix.mulVec_mulVec v B B.conjTranspose
  · exact Matrix.rank_self_mul_conjTranspose B

/-- The support projection used in the frame bound is exactly the
orthogonal projection onto the span of the frame columns, as required by
BHH16 (55), not an unrelated spectral subspace. -/
theorem frame_support_range {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (B : Matrix I J ℂ) :
    LinearMap.range (spectralSupport (B*B.conjTranspose)
      (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian).mulVecLin=
        Submodule.span ℂ (Set.range B.col) := by
  rw [spectralSupport_range,frame_operator_range,Matrix.range_mulVecLin]

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace HKOT23.BHH



theorem permutationMomentProjection_range {d : ℕ} (hd : 0 < d) (k : ℕ) :
    LinearMap.range (permutationMomentProjection d k).mulVecLin=permutationMomentSpan d k := by
  classical
  rw [show LinearMap.range (permutationMomentProjection d k).mulVecLin=
      Submodule.span ℂ (Set.range (fun π : Equiv.Perm (Fin (k+1)) =>
        (permutationMomentVector d k π).ofLp)) from
      frame_support_range (permutationMomentFrameMatrix d k)]
  let c : ℂ := (((Real.sqrt ((d:ℝ)^(k+1)))⁻¹:ℝ):ℂ)
  have hc : c ≠ 0 := by
    have hdR : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    apply Complex.ofReal_ne_zero.mpr
    exact ne_of_gt (by positivity)
  have he (π : Equiv.Perm (Fin (k+1))) :
      (permutationMomentVector d k π).ofLp=
        c • (momentVectorization d k (IncoherentPurity.Adaptive.permutationOp d (k+1) π)).ofLp := by
    exact congrArg WithLp.ofLp (permutationMomentVector_eq d k π)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨π,rfl⟩
    change (permutationMomentVector d k π).ofLp ∈ permutationMomentSpan d k
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨π,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨π,rfl⟩
    have hh := Submodule.smul_mem
      (Submodule.span ℂ (Set.range (fun π : Equiv.Perm (Fin (k+1)) =>
        (permutationMomentVector d k π).ofLp))) c⁻¹ (Submodule.subset_span ⟨π,rfl⟩)
    change c⁻¹ • (permutationMomentVector d k π).ofLp ∈
      Submodule.span ℂ (Set.range (fun π : Equiv.Perm (Fin (k+1)) =>
        (permutationMomentVector d k π).ofLp)) at hh
    rw [he π,smul_smul,inv_mul_cancel₀ hc,one_smul] at hh
    exact hh







end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem spectralSupport_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) : (spectralSupport A hA).PosSemidef := by
  classical
  have hd : (Matrix.diagonal (fun i => if hA.eigenvalues i=0 then (0:ℂ) else 1)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    split_ifs <;> norm_num
  simpa only [spectralSupport,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same hA.eigenvectorUnitary.val

theorem spectralSupport_idempotent {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    spectralSupport A hA*spectralSupport A hA=spectralSupport A hA := by
  classical
  let D := Matrix.diagonal (fun i => if hA.eigenvalues i=0 then (0:ℂ) else 1)
  have hd : D*D=D := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  let F := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  exact (F.map_mul' D D).symm.trans (congrArg F hd)



end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23















theorem unitaryMomentMap_integrable (d k : ℕ)
    (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [MeasureTheory.IsFiniteMeasure μ] : MeasureTheory.Integrable (unitaryMomentMap d k) μ :=
  (unitaryMomentMap_continuous d k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)



end HKOT23

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23





namespace BHH

theorem canonicalHaarMoment_selfAdjoint (d k : ℕ) :
    IsSelfAdjoint (averagedMoment d k (QAlgorithms.Schur.unitaryHaar d)) := by
  let R := EuclideanSpace ℂ (MomentIndex d k) →L[ℂ] EuclideanSpace ℂ (MomentIndex d k)
  letI : Measure.IsInvInvariant (QAlgorithms.Schur.unitaryHaar d) := canonicalHaar_invInvariant d
  change star (∫ U, unitaryMomentMap d k U ∂QAlgorithms.Schur.unitaryHaar d)=_
  have he := (starL ℝ : R ≃L[ℝ] R).integral_comp_comm
    (μ := QAlgorithms.Schur.unitaryHaar d) (unitaryMomentMap d k)
  change (∫ U, star (unitaryMomentMap d k U) ∂QAlgorithms.Schur.unitaryHaar d)=
    star (∫ U,unitaryMomentMap d k U ∂QAlgorithms.Schur.unitaryHaar d) at he
  rw [← he]
  simp_rw [← unitaryMomentMap_inv]
  exact integral_inv_eq_self _ _

theorem canonicalHaarMoment_idempotent (d k : ℕ) :
    averagedMoment d k (QAlgorithms.Schur.unitaryHaar d)*
      averagedMoment d k (QAlgorithms.Schur.unitaryHaar d)=
        averagedMoment d k (QAlgorithms.Schur.unitaryHaar d) := by
  letI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar d) := canonicalHaar_probability d
  letI : Measure.IsMulLeftInvariant (QAlgorithms.Schur.unitaryHaar d) := canonicalHaar_leftInvariant d
  letI : CompleteSpace (EuclideanSpace ℂ (MomentIndex d k)) :=
    inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : MomentIndex d k => ℂ)))
  letI : CompleteSpace (EuclideanSpace ℂ (MomentIndex d k) →L[ℂ] EuclideanSpace ℂ (MomentIndex d k)) :=
    ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℂ)
  exact haar_representation_idempotent (QAlgorithms.Schur.unitaryHaar d) (unitaryMomentHom d k)
    (unitaryMomentMap_integrable d k _)



theorem canonicalHaarMomentMatrix_isHermitian (d k : ℕ) :
    (canonicalHaarMomentMatrix d k).IsHermitian := by
  let F := (Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ)).symm
  change star (F (averagedMoment d k (QAlgorithms.Schur.unitaryHaar d)))=_
  exact (F.map_star' (averagedMoment d k (QAlgorithms.Schur.unitaryHaar d))).symm.trans
    (congrArg F (canonicalHaarMoment_selfAdjoint d k).star_eq)

theorem canonicalHaarMomentMatrix_idempotent (d k : ℕ) :
    canonicalHaarMomentMatrix d k*canonicalHaarMomentMatrix d k=canonicalHaarMomentMatrix d k := by
  let F := (Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ)).symm
  change F (averagedMoment d k (QAlgorithms.Schur.unitaryHaar d))*
    F (averagedMoment d k (QAlgorithms.Schur.unitaryHaar d))=_
  exact (F.map_mul' _ _).symm.trans (congrArg F (canonicalHaarMoment_idempotent d k))



end BHH
end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {d : ℕ} (hd : 0 < d) (k : ℕ) :
    HKOT23.BHH.permutationMomentProjection d k=HKOT23.BHH.canonicalHaarMomentMatrix d k := by
  apply HKOT23.BHH.hermitian_projection_eq_of_range_eq
  · exact (HKOT23.BHH.spectralSupport_posSemidef _ _).isHermitian
  · exact HKOT23.BHH.canonicalHaarMomentMatrix_isHermitian d k
  · exact HKOT23.BHH.spectralSupport_idempotent _ _
  · exact HKOT23.BHH.canonicalHaarMomentMatrix_idempotent d k
  · rw [HKOT23.BHH.permutationMomentProjection_range hd,HKOT23.BHH.canonicalHaarMomentMatrix_range_permutationSpan]
