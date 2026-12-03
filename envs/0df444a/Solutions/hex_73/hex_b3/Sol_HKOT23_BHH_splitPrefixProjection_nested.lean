-- Prove2me | solution 1 for HKOT23.BHH.splitPrefixProjection_nested
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:22.001551+00:00
-- url     : https://prove2.me/submissions/c32d4f1f-6892-4edf-b2fa-ed400d58ddf4

import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
import Definitions.hex_c6.hex_ed.Def_HKOT23Verified_HKOT23SplitGroundProjections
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
import Theorems.hex_34.hex_01.Thm_HKOT23_BHH_projection_mul_of_fixes_frame
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.BHH.splitGroundNorm
attribute [local instance] HKOT23.BHH.splitGroundInner
attribute [local instance] HKOT23.BHH.splitGroundComplete
attribute [local instance] HKOT23.BHH.splitGroundLeftNorm
attribute [local instance] HKOT23.BHH.splitGroundLeftInner
attribute [local instance] HKOT23.BHH.splitGroundLeftComplete
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace HKOT23.BHH













theorem frameSpanProjection_fixes {E J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (v : J → E) (j : J) : frameSpanProjection v (v j)=v j :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨j,rfl⟩)



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
attribute [local instance] HKOT23.BHH.splitGroundNorm
attribute [local instance] HKOT23.BHH.splitGroundInner
attribute [local instance] HKOT23.BHH.splitGroundComplete
attribute [local instance] HKOT23.BHH.splitGroundLeftNorm
attribute [local instance] HKOT23.BHH.splitGroundLeftInner
attribute [local instance] HKOT23.BHH.splitGroundLeftComplete
theorem solution {I J : Type*} [Fintype I]
    (v : J → EuclideanSpace ℂ I) (n ell : ℕ) :
    HKOT23.BHH.splitPrefixProjection v n ell*HKOT23.BHH.splitGlobalProjection v n ell=HKOT23.BHH.splitGlobalProjection v n ell := by
  apply HKOT23.BHH.projection_mul_of_fixes_frame
  intro j
  change (TensorProduct.assocIsometry ℂ (EuclideanSpace ℂ (Fin n → I))
    (EuclideanSpace ℂ (Fin ell → I)) (EuclideanSpace ℂ I)).conjStarAlgEquiv
    (TensorProduct.mapL
      (HKOT23.BHH.frameSpanProjection (fun j => HKOT23.BHH.tensorVector (v j) n ⊗ₜ[ℂ] HKOT23.BHH.tensorVector (v j) ell)) 1)
      (HKOT23.BHH.tensorVector (v j) n ⊗ₜ[ℂ] (HKOT23.BHH.tensorVector (v j) ell ⊗ₜ[ℂ] v j))=_
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,TensorProduct.assocIsometry_symm_apply,
    TensorProduct.assoc_symm_tmul,TensorProduct.mapL_tmul,HKOT23.BHH.frameSpanProjection_fixes,
    ContinuousLinearMap.one_apply,TensorProduct.assocIsometry_apply,TensorProduct.assoc_tmul]
