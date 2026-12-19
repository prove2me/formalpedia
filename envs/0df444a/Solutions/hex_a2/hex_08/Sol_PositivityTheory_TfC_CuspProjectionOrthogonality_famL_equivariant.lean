-- Prove2me | solution 1 for PositivityTheory.TfC.CuspProjectionOrthogonality.famL_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:53:02.611077+00:00
-- url     : https://prove2.me/submissions/986fcd9c-a446-4647-bea5-3da3cdb3ccb8

import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_12.hex_51.Def_Development_WeilBound_CuspidalAdmissibility_OccLocSpan
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Theorems.hex_34.hex_1d.Thm_PositivityTheory_TfC_CuspProjectionOrthogonality_coe_famL
import Theorems.hex_f5.hex_84.Thm_GroundTheory_Automorphic_RestrictedTensor_tensorRep_mulSingle_tprod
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
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (x : ∀ v, D.finite.W v)
    (hx : RestrictedTensor.IsRestricted D.finite.ξ x) (g : GL (Fin n) (w.adicCompletion K))
    (y : D.finite.W w) :
    famL D w x hx (D.finite.π w g y) =
      AdelicGLn.adelicTensorRep D.finite.π D.finite.ξ D.finite.mem_fixedVectors
        (AdelicGLn.localEmbedding w g) (famL D w x hx y) := by
  classical
  apply Subtype.ext
  have hr : AdelicGLn.toRestricted K n (AdelicGLn.localEmbedding w g) =
      RestrictedProduct.mulSingle (fun v => GLnLocal.integralGL (v.adicCompletion K) n) w g :=
    (AdelicGLn.finiteRestrictedEquiv K n).apply_symm_apply _
  change _ = RestrictedTensor.tensorRep _ D.finite.π (AdelicGLn.toRestricted K n (AdelicGLn.localEmbedding w g))
    (famL D w x hx y : PiTensorProduct ℂ D.finite.W)
  calc (famL D w x hx (D.finite.π w g y) : PiTensorProduct ℂ D.finite.W)
      = PiTensorProduct.tprod ℂ (Function.update x w (D.finite.π w g y)) := coe_famL D w x hx _
    _ = PiTensorProduct.tprod ℂ (Function.update (Function.update x w y) w
          (D.finite.π w g (Function.update x w y w))) := by
        rw [Function.update_idem, Function.update_self]
    _ = RestrictedTensor.tensorRep (fun v => GLnLocal.integralGL (v.adicCompletion K) n) D.finite.π
          (RestrictedProduct.mulSingle (fun v => GLnLocal.integralGL (v.adicCompletion K) n) w g)
          (PiTensorProduct.tprod ℂ (Function.update x w y)) := by
        rw [RestrictedTensor.tensorRep_mulSingle_tprod]
    _ = _ := congrArg₂ (fun z t => RestrictedTensor.tensorRep
          (fun v => GLnLocal.integralGL (v.adicCompletion K) n) D.finite.π z t) hr.symm (coe_famL D w x hx y).symm
end PositivityTheory.TfC.CuspProjectionOrthogonality
