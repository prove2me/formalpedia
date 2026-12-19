-- Prove2me | solution 1 for PositivityTheory.TfC.CuspProjectionOrthogonality.tensorEquiv_symm_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:45:40.355884+00:00
-- url     : https://prove2.me/submissions/b33be675-5333-415d-aad1-a6efd813402e

import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_12.hex_51.Def_Development_WeilBound_CuspidalAdmissibility_OccLocSpan
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.CuspProjectionOrthogonality
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
  (P : CuspidalAutomorphicRepresentation K n) (D : AdelicDecomposition P.toModule)
variable {P}
namespace PositivityTheory.TfC.CuspProjectionOrthogonality
theorem _root_.solution (h : AdelicGLn.FiniteAdelicGL K n)
    (t : RestrictedTensor.restrictedTensor D.finite.ξ) :
    D.finite.equiv.toLinearEquiv.symm (AdelicGLn.adelicTensorRep D.finite.π D.finite.ξ D.finite.mem_fixedVectors h t) =
      D.toDecomposition.π₂ h (D.finite.equiv.toLinearEquiv.symm t) :=
  LinearMap.congr_fun (D.finite.equiv.symm.toIntertwiningMap.isIntertwining' h) t
end PositivityTheory.TfC.CuspProjectionOrthogonality
