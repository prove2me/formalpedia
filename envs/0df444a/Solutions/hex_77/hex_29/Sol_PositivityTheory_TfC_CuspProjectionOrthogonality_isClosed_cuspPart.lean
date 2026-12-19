-- Prove2me | solution 1 for PositivityTheory.TfC.CuspProjectionOrthogonality.isClosed_cuspPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:43:46.572323+00:00
-- url     : https://prove2.me/submissions/d045d7fc-1b20-46ff-b42a-1e4c7268b147

import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_12.hex_51.Def_Development_WeilBound_CuspidalAdmissibility_OccLocSpan
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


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
namespace PositivityTheory.TfC.CuspProjectionOrthogonality
theorem _root_.solution (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)))
    (hcl : IsClosed (V : Set (Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)))) :
    IsClosed ((cuspPart μ V : Submodule ℂ (CuspL2 μ)) : Set (CuspL2 μ)) :=
  hcl.preimage (toLp μ).continuous
end PositivityTheory.TfC.CuspProjectionOrthogonality
