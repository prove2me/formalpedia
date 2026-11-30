-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_CuspMean_iff_fam_920f76b656a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:44:06.312832+00:00
-- url     : https://prove2.me/submissions/3895f35d-f051-49b5-8209-0a8f884c153c

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
attribute [instance] CuspFamily.fintype CuspFamily.commRing CuspFamily.addCommGroup CuspFamily.module
variable [DecidableEq Ψ] {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
omit [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace CuspMean
theorem _root_.solution (Cu : ℝ) (X : ComponentSetting D O Lt) (hXo : D.Xo.Nonempty) :
    CuspMean Cu X ↔ CuspMeanFam Cu (ComponentFamilySetting.componentFamilySetting_ofSetting X hXo) := Iff.rfl
end CuspMean
end GroundTheory.Heights₂.Heights.NineStatements
