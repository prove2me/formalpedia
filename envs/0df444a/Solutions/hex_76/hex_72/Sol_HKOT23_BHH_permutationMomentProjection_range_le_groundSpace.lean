-- Prove2me | solution 1 for HKOT23.BHH.permutationMomentProjection_range_le_groundSpace
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:30.868362+00:00
-- url     : https://prove2.me/submissions/4a8b08c5-6d8f-4c1b-91ce-b4d39e3ee460

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_c0.hex_12.Thm_HKOT23_BHH_localMomentHamiltonian_vectorization_kernel_iff
import Theorems.hex_13.hex_66.Thm_HKOT23_BHH_permutation_tensorPower_commute
import Theorems.hex_29.hex_99.Thm_HKOT23_BHH_spectralSupport_factorization
import Theorems.hex_97.hex_44.Thm_HKOT23_BHH_spectralSupport_mul
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)







/-- Every permutation moment vector lies in the actual local Hamiltonian
ground space. The reverse inclusion requires the remaining universality
and Schur--Weyl argument. -/
theorem permutationMomentSpan_le_groundSpace {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    permutationMomentSpan (2^b) k ≤
      LinearMap.ker (localMomentHamiltonian hb k).mulVecLin := by
  apply Submodule.span_le.mpr
  rintro v ⟨π,rfl⟩
  change (localMomentHamiltonian hb k).mulVec
    (momentVectorization (2^b) k (permutationOp (2^b) (k+1) π)).ofLp=0
  rw [localMomentHamiltonian_vectorization_kernel_iff]
  intro edge U
  exact (permutation_tensorPower_commute (localEmbeddedUnitary hb edge U).val (k+1) π).symm

end HKOT23.BHH

end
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

theorem solution {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    LinearMap.range (HKOT23.BHH.permutationMomentProjection (2^b) k).mulVecLin ≤
      LinearMap.ker (HKOT23.BHH.localMomentHamiltonian hb k).mulVecLin := by
  rw [show LinearMap.range (HKOT23.BHH.permutationMomentProjection (2^b) k).mulVecLin=
      Submodule.span ℂ (Set.range (fun π : Equiv.Perm (Fin (k+1)) =>
        (HKOT23.BHH.permutationMomentVector (2^b) k π).ofLp)) from
      HKOT23.BHH.frame_support_range (HKOT23.BHH.permutationMomentFrameMatrix (2^b) k)]
  apply Submodule.span_le.mpr
  rintro v ⟨π,rfl⟩
  have hv : (HKOT23.BHH.momentVectorization (2^b) k (permutationOp (2^b) (k+1) π)).ofLp ∈
      LinearMap.ker (HKOT23.BHH.localMomentHamiltonian hb k).mulVecLin :=
    HKOT23.BHH.permutationMomentSpan_le_groundSpace hb k (Submodule.subset_span ⟨π,rfl⟩)
  have hs := (LinearMap.ker (HKOT23.BHH.localMomentHamiltonian hb k).mulVecLin).smul_mem
    ((((Real.sqrt (((2^b:ℕ):ℝ)^(k+1)))⁻¹:ℝ):ℂ)) hv
  have he := congrArg WithLp.ofLp (HKOT23.BHH.permutationMomentVector_eq (2^b) k π)
  simp only [WithLp.ofLp_smul] at he
  exact Eq.mpr (congrArg (fun v : HKOT23.MomentIndex (2^b) k → ℂ =>
    v ∈ LinearMap.ker (HKOT23.BHH.localMomentHamiltonian hb k).mulVecLin) he) hs
