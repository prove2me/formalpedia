-- Prove2me | solution 2 for GlobalTheory.FibreUnif.weil_eq_of_grpPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:48:35.344146+00:00
-- url     : https://prove2.me/submissions/88db7c57-3b87-41c5-a151-e804a6d54c3f

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Theorems.hex_26.hex_38.Thm_GlobalTheory_WeilCube_germ_eq_of_unitRes
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.FibreUnif
namespace GlobalTheory.FibreUnif
theorem _root_.solution {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A] [IsCommMonObj A]
    {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ) {L₀ : LB G.left} {L : LB A.left}
    (hL₀ : L₀.IsLB) (hL : L.IsLB) (w : LB.Iso L (L₀.pull φ)) (hw : w.IsGen) {Z : Scheme.{0}} [Subsingleton Z]
    {t : Z ⟶ S} {t' : Z ⟶ S'} (ht : t = t' ≫ f) (k : ℤ) (x y : Over.mk t' ⟶ A) (x₀ y₀ : Over.mk t ⟶ G)
    (ex : x₀.left = x.left ≫ φ) (ey : y₀.left = y.left ≫ φ) (c c₀ : Γ(Z, ⊤)ˣ)
    (h : Out.WeilIs A L k x y c) (h₀ : Out.WeilIs G L₀ k x₀ y₀ c₀) : c = c₀ := by
  refine unit_ext fun p _ => ?_
  obtain ⟨V, hpV, ⟨θx₀, θy₀, hx₀, hy₀⟩, hall₀⟩ := h₀ p
  obtain ⟨V', hpV', -, hall⟩ := h p
  obtain rfl : V = V' := by
    ext q
    rw [Subsingleton.elim (α := Z) q p]
    exact ⟨fun _ => hpV', fun _ => hpV⟩
  have hτ : 𝟙 _ ≫ (Out.overRes (T := Over.mk t) V).hom = (Out.overRes (T := Over.mk t') V).hom ≫ f := by
    rw [Category.id_comp, ht]; exact (Category.assoc _ _ _).symm
  have mvx : 𝟙 _ ≫ θx₀.pt.left = (Out.overResι (T := Over.mk t') V ≫ x).left ≫ φ := by
    rw [hx₀, Category.id_comp, Over.comp_left, Over.comp_left, Category.assoc, ex]; rfl
  have mvy : 𝟙 _ ≫ θy₀.pt.left = (Out.overResι (T := Over.mk t') V ≫ y).left ≫ φ := by
    rw [hy₀, Category.id_comp, Over.comp_left, Over.comp_left, Category.assoc, ey]; rfl
  obtain ⟨θx, hθx, mx⟩ := exists_theta_move (T := Out.overRes (T := Over.mk t') V) (T₀ := Out.overRes (T := Over.mk t) V)
    hp (𝟙 _) hτ hL₀ hL w hw k _ θx₀ mvx
  obtain ⟨θy, hθy, my⟩ := exists_theta_move (T := Out.overRes (T := Over.mk t') V) (T₀ := Out.overRes (T := Over.mk t) V)
    hp (𝟙 _) hτ hL₀ hL w hw k _ θy₀ mvy
  have hm := commIsOf_move (T := Out.overRes (T := Over.mk t') V) (T₀ := Out.overRes (T := Over.mk t) V)
    hp (𝟙 _) hτ hL₀ hL w k θx₀ θy₀ θx θy (by rw [hθx]; exact mvx) (by rw [hθy]; exact mvy)
    mx my (Out.unitRes (T := Over.mk t) V c₀) (Out.unitRes (T := Over.mk t') V c₀)
    (fun Z r z => by rw [Category.comp_id]; rfl) (hall₀ θx₀ θy₀ hx₀ hy₀)
  exact WeilCube.germ_eq_of_unitRes (T := Over.mk t') hpV (commIsOf_unique hL θx θy _ _ (hall θx θy hθx hθy) hm)
end GlobalTheory.FibreUnif
