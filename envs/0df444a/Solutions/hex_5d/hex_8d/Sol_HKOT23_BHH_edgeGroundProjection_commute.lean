-- Prove2me | solution 1 for HKOT23.BHH.edgeGroundProjection_commute
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:48.592032+00:00
-- url     : https://prove2.me/submissions/c8bd7e29-f03a-4dca-8e21-b4047b654a33

import Definitions.hex_dc.hex_cb.Def_HKOT23Verified_HKOT23AmbientGroundSpaces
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false

namespace HKOT23.BHH

variable {J E : Type*} [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]



theorem mem_edgeGroundSpace (P : J → E →L[ℂ] E) (s : Finset J) (x : E) :
    x ∈ edgeGroundSpace P s ↔ ∀ j ∈ s,P j x=x := by
  simp only [edgeGroundSpace,Submodule.mem_iInf,LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,sub_eq_zero]





theorem edgeGroundProjection_isStarProjection (P : J → E →L[ℂ] E) (s : Finset J) :
    IsStarProjection (edgeGroundProjection P s) := isStarProjection_starProjection







/-- A self-adjoint operator preserving a subspace commutes with its
orthogonal projection. This supplies locality from commutation of the
underlying interactions, rather than assuming locality of ground spaces. -/
theorem selfAdjoint_commutes_starProjection (A : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (W : Submodule ℂ E)
    (hW : ∀ x ∈ W,A x ∈ W) : A*W.starProjection=W.starProjection*A := by
  ext x
  symm
  apply W.eq_starProjection_of_mem_of_inner_eq_zero (hW _ (W.starProjection_apply_mem x))
  intro y hy
  have hyA := hW y hy
  have hsym := hA.isSymmetric (x-W.starProjection x) y
  have hz := W.starProjection_inner_eq_zero x (A y) hyA
  change inner ℂ (A x-A (W.starProjection x)) y=0
  rw [← map_sub]
  exact hsym.trans hz

theorem operator_commutes_edgeGroundProjection (P : J → E →L[ℂ] E)
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (s : Finset J)
    (hcomm : ∀ j ∈ s,A*P j=P j*A) :
    A*edgeGroundProjection P s=edgeGroundProjection P s*A := by
  apply selfAdjoint_commutes_starProjection A hA
  intro x hx
  rw [mem_edgeGroundSpace] at hx ⊢
  intro j hj
  have he := congrArg (fun T : E →L[ℂ] E => T x) (hcomm j hj)
  change A (P j x)=P j (A x) at he
  rw [← he,hx j hj]



end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
variable {J E : Type*} [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem solution (P : J → E →L[ℂ] E)
    (hP : ∀ j,IsSelfAdjoint (P j)) (s t : Finset J)
    (hcomm : ∀ i ∈ s,∀ j ∈ t,P i*P j=P j*P i) :
    HKOT23.BHH.edgeGroundProjection P s*HKOT23.BHH.edgeGroundProjection P t=
      HKOT23.BHH.edgeGroundProjection P t*HKOT23.BHH.edgeGroundProjection P s := by
  apply HKOT23.BHH.operator_commutes_edgeGroundProjection P _
    (HKOT23.BHH.edgeGroundProjection_isStarProjection P s).isSelfAdjoint t
  intro j hj
  exact (HKOT23.BHH.operator_commutes_edgeGroundProjection P (P j) (hP j) s
    (fun i hi => (hcomm i hi j hj).symm)).symm
