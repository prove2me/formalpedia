-- Prove2me | solution 1 for HKOT23.BHH.actual_chain_ground_with_spanProjection
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:24:26.940974+00:00
-- url     : https://prove2.me/submissions/431f1bca-4cc7-4c83-b580-46bf89be1e55

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_dd.hex_7c.Def_HKOT23Verified_HKOT23PhysicalMomentCoordinates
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
import Theorems.hex_ce.hex_ab.Thm_HKOT23_BHH_euclidean_frame_support_eq_spanProjection
import Theorems.hex_a8.hex_38.Thm_HKOT23_BHH_frameSpanProjection_conj
import Theorems.hex_ee.hex_1b.Thm_HKOT23_BHH_localGroundProjection_eq_Haar
import Theorems.hex_60.hex_8e.Thm_HKOT23_BHH_permutationMomentProjection_eq_Haar
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)







theorem permutationOp_chain_entry (d r n : ℕ)
    (e : Fin (d^n) ≃ (Fin n → Fin d)) (π : Equiv.Perm (Fin r))
    (x : Fin n → ((Fin r → Fin d) × (Fin r → Fin d))) :
    permutationOp (d^n) r π (chainWordPairEquiv d r n e x).1
      (chainWordPairEquiv d r n e x).2=
        ∏ j,permutationOp d r π (x j).1 (x j).2 := by
  classical
  have he : (chainWordPairEquiv d r n e x).1=
      (chainWordPairEquiv d r n e x).2 ∘ π.symm ↔
      ∀ j,(x j).1=(x j).2 ∘ π.symm := by
    constructor
    · intro h j
      funext a
      have ha := congrArg (fun f => e (f a) j) h
      simpa [chainWordPairEquiv,Function.comp_def] using ha
    · intro h
      funext a
      change e.symm (fun j => (x j).1 a)=e.symm (fun j => (x j).2 (π.symm a))
      exact congrArg e.symm (funext (fun j => congrFun (h j) a))
  simp only [permutationOp,Fintype.prod_boole,he]
  split_ifs <;> rfl

theorem permutationVector_chain_entry {d : ℕ} (hd : 0 < d) (r n : ℕ)
    (e : Fin (d^n) ≃ (Fin n → Fin d)) (π : Equiv.Perm (Fin r))
    (x : Fin n → ((Fin r → Fin d) × (Fin r → Fin d))) :
    (permutationVector (d^n) r π).ofLp (chainWordPairEquiv d r n e x)=
      (tensorVector (permutationVector d r π) n).ofLp x := by
  have hs : Real.sqrt (((d^n:ℕ):ℝ)^r)=(Real.sqrt ((d:ℝ)^r))^n := by
    rw [Nat.cast_pow,← pow_mul, Nat.mul_comm n r,pow_mul]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [pow_right_comm (Real.sqrt ((d:ℝ)^r)) n 2,Real.sq_sqrt (by positivity)]
  simp only [permutationVector,tensorVector,WithLp.ofLp_smul,WithLp.ofLp_toLp,
    Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const]
  simp only [Finset.card_univ,Fintype.card_fin,hs,← inv_pow,Complex.ofReal_pow]
  rw [permutationOp_chain_entry]



end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix TensorProduct

namespace HKOT23.BHH

theorem reindexCLM_conjugate {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (A : Matrix I I ℂ) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).conjStarAlgEquiv
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)) A)=
      (Matrix.toEuclideanCLM (𝕜 := ℂ)) (section5_reindex_hom e A) := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun J ℂ).toBasis.ext
  intro j
  ext i
  simp [EuclideanSpace.basisFun_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm,EuclideanSpace.piLpCongrLeft_single,
    Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_single,LinearIsometryEquiv.piLpCongrLeft_apply,
    section5_reindex_hom,Equiv.piCongrLeft']



end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open QAlgorithms

namespace HKOT23.BHH











theorem permutationMomentVector_chain_with {d : ℕ} (hd : 0 < d) (k b : ℕ)
    (e : Fin (d^b) ≃ (Fin b → Fin d)) (π : Equiv.Perm (Fin (k+1)))
    (x : HKOT23.MomentIndex (d^b) k) :
    (permutationMomentVector (d^b) k π).ofLp x=
      (tensorVector (permutationVector d (k+1) π) b).ofLp (momentChainEquivWith d k b e x) := by
  have h := permutationVector_chain_entry hd (k+1) b e π (momentChainEquivWith d k b e x)
  simpa only [permutationMomentVector,WithLp.ofLp_toLp,momentChainEquivWith,
    Equiv.trans_apply,Equiv.apply_symm_apply] using h





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (e : Fin (2^b) ≃ (Fin b → Fin 2)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ))
      (section5_reindex_hom (HKOT23.BHH.momentChainEquivWith 2 k b e) (HKOT23.BHH.localGroundProjection hb k))=
      HKOT23.BHH.frameSpanProjection (fun π => HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) b) := by
  rw [HKOT23.BHH.localGroundProjection_eq_Haar,← HKOT23.BHH.permutationMomentProjection_eq_Haar (Nat.two_pow_pos b),
    ← HKOT23.BHH.reindexCLM_conjugate]
  have he : (Matrix.toEuclideanCLM (𝕜 := ℂ)) (HKOT23.BHH.permutationMomentProjection (2^b) k)=
      HKOT23.BHH.frameSpanProjection (fun π => HKOT23.BHH.permutationMomentVector (2^b) k π) :=
    HKOT23.BHH.euclidean_frame_support_eq_spanProjection _
  rw [he,HKOT23.BHH.frameSpanProjection_conj]
  congr 1
  funext π
  ext x
  change (HKOT23.BHH.permutationMomentVector (2^b) k π).ofLp ((HKOT23.BHH.momentChainEquivWith 2 k b e).symm x)=_
  rw [HKOT23.BHH.permutationMomentVector_chain_with (by decide : 0 < 2),Equiv.apply_symm_apply]
