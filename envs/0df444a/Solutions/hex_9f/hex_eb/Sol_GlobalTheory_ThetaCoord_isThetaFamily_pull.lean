-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.isThetaFamily_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:25.54956+00:00
-- url     : https://prove2.me/submissions/719b7099-5e86-4ad4-a8f8-1cabe39086f2

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Theorems.hex_55.hex_8b.Thm_GlobalTheory_ThetaCoord_exists_symLift_act_pull
import Theorems.hex_07.hex_78.Thm_GlobalTheory_VVRank_exists_twist_pull
import Theorems.hex_79.hex_06.Thm_GlobalTheory_VVRank_mulT_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution {P : PolAV S} {N m : ℕ} {I : Type} {x : I → (T ⟶ P.A)} {th t}
    (H : IsThetaFamily P N m x th t) (h : T' ⟶ T) :
    IsThetaFamily P N m (fun i => h ≫ x i) (pullS P.A 1 h th) (fun i => pullS P.A N h (t i)) := by
  obtain ⟨s₁, α, U, hα, hs, hU, ht⟩ := H
  obtain ⟨α', hα', k₁⟩ := exists_twist_pull P.A (ψ := mulT P.A T m) (hm := lift_snd _ _) (b := 1)
    P.isLB hα h (ψ' := mulT P.A T' m) (lift_snd _ _) (mulT_comm P.A h m)
  choose U' hU' k₃ using fun a => exists_symLift_act_pull P.isLB h (hU a)
  exact ⟨_, α', U', hα', k₁ _ _ hs, hU', fun i => k₃ i _ _ (ht i)⟩
end GlobalTheory.ThetaCoord
