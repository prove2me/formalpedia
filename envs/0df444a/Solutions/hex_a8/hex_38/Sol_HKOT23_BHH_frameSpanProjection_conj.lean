-- Prove2me | solution 1 for HKOT23.BHH.frameSpanProjection_conj
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:50.767148+00:00
-- url     : https://prove2.me/submissions/35776af5-bef1-43f5-b3a1-700674b1ee93

import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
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
import Theorems.hex_58.hex_18.Thm_HKOT23_BHH_frameSpanProjection_isStarProjection
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator

namespace HKOT23.BHH

theorem isometry_conj_range {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    (e.conjStarAlgEquiv A).range=A.range.map e.toLinearEquiv.toLinearMap := by
  ext x
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨A (e.symm y),⟨e.symm y,rfl⟩,hy⟩
  · rintro ⟨y,⟨z,hz⟩,hy⟩
    refine ⟨e z,?_⟩
    change e (A (e.symm (e z)))=x
    rw [e.symm_apply_apply]
    exact (congrArg e hz).trans hy







end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace HKOT23.BHH

theorem projection_eq_of_range_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (P Q : E →L[ℂ] E) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : P.range=Q.range) : P=Q := by
  obtain ⟨_,hp⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  obtain ⟨_,hq⟩ := isStarProjection_iff_eq_starProjection_range.mp hQ
  rw [hp,hq]
  congr 1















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
theorem solution {E F J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (v : J → E) :
    e.conjStarAlgEquiv (HKOT23.BHH.frameSpanProjection v)=HKOT23.BHH.frameSpanProjection (fun j => e (v j)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  letI : CompleteSpace F := FiniteDimensional.complete ℂ F
  apply HKOT23.BHH.projection_eq_of_range_eq
  · exact HKOT23.BHH.isometry_conj_projection e _ (HKOT23.BHH.frameSpanProjection_isStarProjection v)
  · exact HKOT23.BHH.frameSpanProjection_isStarProjection _
  · rw [HKOT23.BHH.isometry_conj_range]
    simp only [HKOT23.BHH.frameSpanProjection,Submodule.range_starProjection,Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨v j,⟨j,rfl⟩,rfl⟩
