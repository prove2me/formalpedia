-- Prove2me | solution 1 for HKOT23.BHH.hermitian_projection_eq_of_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:46.184163+00:00
-- url     : https://prove2.me/submissions/af689b14-8620-48d1-b599-a7bc7a61134a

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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (P Q : Matrix I I ℂ) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPP : P*P=P) (hQQ : Q*Q=Q)
    (hr : LinearMap.range P.mulVecLin=LinearMap.range Q.mulVecLin) : P=Q := by
  have hmul (A B : Matrix I I ℂ) (hBB : B*B=B)
      (hle : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) : B*A=A := by
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨y,hy⟩ := hle (show A.mulVec x ∈ LinearMap.range A.mulVecLin from ⟨x,rfl⟩)
    change (B*A)*ᵥx=A*ᵥx
    rw [← Matrix.mulVec_mulVec,← hy]
    change B*ᵥ(B*ᵥy)=B*ᵥy
    rw [Matrix.mulVec_mulVec,hBB]
  have hQP : Q*P=P := hmul P Q hQQ hr.le
  have hPQ : P*Q=Q := hmul Q P hPP hr.symm.le
  have hh := congrArg star hQP
  simp only [star_mul,Matrix.star_eq_conjTranspose,hP.eq,hQ.eq] at hh
  exact hh.symm.trans hPQ
