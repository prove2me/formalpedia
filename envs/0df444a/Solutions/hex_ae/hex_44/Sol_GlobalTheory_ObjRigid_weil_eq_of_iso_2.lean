-- Prove2me | solution 2 for GlobalTheory.ObjRigid.weil_eq_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:48:19.535602+00:00
-- url     : https://prove2.me/submissions/83f73597-aafc-4300-a51f-0d3018e5d44b

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Theorems.hex_26.hex_38.Thm_GlobalTheory_WeilCube_germ_eq_of_unitRes
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_52.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_H1_commIsOf_move
import Theorems.hex_56.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_H1_commIsOf_unique
import Theorems.hex_4d.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_theta_move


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open GlobalTheory.ObjRigid
namespace GlobalTheory.ObjRigid
theorem _root_.solution {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : LB A.left} (hL : L.IsLB)
    (θ : A ≅ A) [IsMonHom θ.hom] (w : LB.Iso L (L.pull θ.hom.left)) (hw : w.IsGen) {T : Over S}
    [Subsingleton T.left] (k : ℤ) (x y : T ⟶ A) (c c₀ : Γ(T.left, ⊤)ˣ) (h : Out.WeilIs A L k x y c)
    (h₀ : Out.WeilIs A L k (x ≫ θ.hom) (y ≫ θ.hom) c₀) : c = c₀ := by
  refine unit_ext fun p _ => ?_
  obtain ⟨V, hpV, ⟨θx₀, θy₀, hx₀, hy₀⟩, hall₀⟩ := h₀ p
  obtain ⟨V', hpV', -, hall⟩ := h p
  obtain rfl : V = V' := by
    ext q
    rw [Subsingleton.elim q p]
    exact ⟨fun _ => hpV', fun _ => hpV⟩
  have hp := isGrpPullback_of_iso θ
  have hτ : 𝟙 _ ≫ (Out.overRes (T := T) V).hom = (Out.overRes (T := T) V).hom ≫ 𝟙 S := by
    rw [Category.id_comp, Category.comp_id]
  have mvx : 𝟙 _ ≫ θx₀.pt.left = (Out.overResι V ≫ x).left ≫ θ.hom.left := by
    rw [hx₀, Category.id_comp, ← Over.comp_left, Category.assoc]
  have mvy : 𝟙 _ ≫ θy₀.pt.left = (Out.overResι V ≫ y).left ≫ θ.hom.left := by
    rw [hy₀, Category.id_comp, ← Over.comp_left, Category.assoc]
  obtain ⟨θx, hθx, mx⟩ := exists_theta_move hp (𝟙 _) hτ hL hL w hw k _ θx₀ mvx
  obtain ⟨θy, hθy, my⟩ := exists_theta_move hp (𝟙 _) hτ hL hL w hw k _ θy₀ mvy
  have hm := commIsOf_move hp (𝟙 _) hτ hL hL w k θx₀ θy₀ θx θy (by rw [hθx]; exact mvx) (by rw [hθy]; exact mvy)
    mx my (Out.unitRes V c₀) (Out.unitRes V c₀) (fun Z r z => by rw [Category.comp_id]) (hall₀ θx₀ θy₀ hx₀ hy₀)
  exact WeilCube.germ_eq_of_unitRes hpV (commIsOf_unique hL θx θy _ _ (hall θx θy hθx hθy) hm)
end GlobalTheory.ObjRigid
