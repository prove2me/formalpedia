-- Prove2me | solution 1 for HKOT23.BHH.spectralComplement_range
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:02.411956+00:00
-- url     : https://prove2.me/submissions/d11881aa-5e1f-42d1-8961-7cf745a858f6

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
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
import Theorems.hex_29.hex_99.Thm_HKOT23_BHH_spectralSupport_factorization
import Theorems.hex_97.hex_44.Thm_HKOT23_BHH_spectralSupport_mul
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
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





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    LinearMap.range (1-HKOT23.BHH.spectralSupport A hA).mulVecLin=LinearMap.ker A.mulVecLin := by
  have hS := (HKOT23.BHH.spectralSupport_posSemidef A hA).isHermitian
  have hAS : A*HKOT23.BHH.spectralSupport A hA=A := by
    have h := congrArg star (HKOT23.BHH.spectralSupport_mul A hA)
    simpa only [star_mul,Matrix.star_eq_conjTranspose,hA.eq,hS.eq] using h
  have hAQ : A*(1-HKOT23.BHH.spectralSupport A hA)=0 := by
    rw [mul_sub,mul_one,hAS,sub_self]
  obtain ⟨R,hR⟩ := HKOT23.BHH.spectralSupport_factorization A hA
  have hRA : star R*A=HKOT23.BHH.spectralSupport A hA := by
    have h := congrArg star hR
    simpa only [star_mul,Matrix.star_eq_conjTranspose,hA.eq,hS.eq] using h
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    change A*ᵥ((1-HKOT23.BHH.spectralSupport A hA)*ᵥy)=0
    rw [Matrix.mulVec_mulVec,hAQ,Matrix.zero_mulVec]
  · intro x hx
    change A*ᵥx=0 at hx
    have hsx : HKOT23.BHH.spectralSupport A hA*ᵥx=0 := by
      rw [← hRA,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
    refine ⟨x,?_⟩
    change (1-HKOT23.BHH.spectralSupport A hA)*ᵥx=x
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,hsx,sub_zero]
