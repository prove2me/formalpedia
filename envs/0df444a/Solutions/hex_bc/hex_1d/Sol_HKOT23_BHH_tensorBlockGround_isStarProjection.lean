-- Prove2me | solution 1 for HKOT23.BHH.tensorBlockGround_isStarProjection
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:12.205376+00:00
-- url     : https://prove2.me/submissions/c0561d54-c3e1-40fa-a796-a170b4080566

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_e1.hex_6d.Def_HKOT23Verified_HKOT23GroundChainCoordinates
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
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
import Theorems.hex_5b.hex_44.Thm_HKOT23_BHH_spectralComplement_range
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.BHH.groundWordTensorNorm
attribute [local instance] HKOT23.BHH.groundWordTensorInner
attribute [local instance] HKOT23.BHH.groundWordTensorComplete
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
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace HKOT23.BHH





theorem localGroundProjection_properties {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (localGroundProjection hb k).IsHermitian ∧
      localGroundProjection hb k*localGroundProjection hb k=localGroundProjection hb k ∧
      LinearMap.range (localGroundProjection hb k).mulVecLin=
        LinearMap.ker (localMomentHamiltonian hb k).mulVecLin := by
  have hH := (localMomentHamiltonian_posSemidef hb k).isHermitian
  refine ⟨Matrix.isHermitian_one.sub (spectralSupport_posSemidef _ _).isHermitian,?_,
    spectralComplement_range _ hH⟩
  dsimp only [localGroundProjection]
  simp only [mul_sub,sub_mul,one_mul,mul_one,spectralSupport_idempotent,sub_self,sub_zero]





end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH
open InnerProductSpace



theorem isometry_conj_projection {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) (hA : IsStarProjection A) :
    IsStarProjection (e.conjStarAlgEquiv A) := hA.map e.conjStarAlgEquiv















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
theorem solution (n m : ℕ) (h : 2 ≤ n+m) (k : ℕ) :
    IsStarProjection (HKOT23.BHH.tensorBlockGround n m h k) := by
  have hp := HKOT23.BHH.localGroundProjection_properties h k
  have hs : IsStarProjection (HKOT23.BHH.localGroundProjection h k) :=
    isStarProjection_iff'.mpr ⟨hp.2.1,by simpa only [Matrix.star_eq_conjTranspose] using hp.1.eq⟩
  change IsStarProjection ((HKOT23.BHH.wordTensorJoin (I := ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2))) n m).symm.conjStarAlgEquiv
    ((Matrix.toEuclideanCLM (𝕜 := ℂ))
      (section5_reindex_hom (HKOT23.BHH.momentChainEquiv 2 k (n+m)) (HKOT23.BHH.localGroundProjection h k))))
  apply HKOT23.BHH.isometry_conj_projection
  exact (hs.map (section5_reindex_hom (HKOT23.BHH.momentChainEquiv 2 k (n+m)))).map
    (Matrix.toEuclideanCLM (𝕜 := ℂ))
