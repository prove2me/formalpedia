-- Prove2me | solution 1 for PositivityTheory.TfC.OccursIff.pairL_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T02:05:01.925097+00:00
-- url     : https://prove2.me/submissions/acabea71-d066-47da-b864-581989f7c8b7

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_3e.hex_3f.Def_Development_WeilBound_CuspidalAdmissibility_OccPair
import Definitions.hex_8a.hex_bc.Def_Development_WeilBound_CuspidalAdmissibility_OccTrace
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Definitions.hex_78.hex_54.Def_Development_WeilBound_CuspidalAdmissibility_OccursIff
import Theorems.hex_ff.hex_0d.Thm_PositivityTheory_TfC_OccursIff_pairL_apply
import Theorems.hex_76.hex_e7.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_pairL_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.OccursIff
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.TfC.OccursIff
theorem _root_.solution {G G' X Y H : Type} [Group G] [Group G'] [TopologicalSpace G'] [AddCommGroup X]
    [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : UnitaryRep G' H) (h : G → G') (σ : Representation ℂ G X) (π : Representation ℂ G Y)
    (f' : X →ₗ[ℂ] H) (f : Y →ₗ[ℂ] H) (hf' : ∀ g x, f' (σ g x) = R (h g) (f' x))
    (hf : ∀ g y, f (π g y) = R (h g) (f y)) (g : G) (x : X) (y : Y) :
    pairL f' f (σ g x) (π g y) = pairL f' f x y := by
  rw [pairL_apply, pairL_apply, hf, hf']
  exact UnitaryRep.inner_map_map _ _ _ _
end PositivityTheory.TfC.OccursIff
