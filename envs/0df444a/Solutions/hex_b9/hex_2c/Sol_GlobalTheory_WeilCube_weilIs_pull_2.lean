-- Prove2me | solution 2 for GlobalTheory.WeilCube.weilIs_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:48:12.682053+00:00
-- url     : https://prove2.me/submissions/1a1cc7e3-6790-48c4-8208-2fa139c26c61

import Mathlib
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Theorems.hex_47.hex_7f.Thm_GlobalTheory_WeilCube_exists_isRatio
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_f3.Thm_GlobalTheory_WeilCube_commIsOf_of_isRatio
import Theorems.hex_26.hex_38.Thm_GlobalTheory_WeilCube_germ_eq_of_unitRes
import Theorems.hex_f7.hex_6b.Thm_GlobalTheory_WeilCube_weilIs_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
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
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open GlobalTheory.WeilCube
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {Lr : RigLB A} (c : CubicalStr A Lr)
include c
namespace GlobalTheory.WeilCube
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {S₀ : Scheme.{0}} {G : Over S₀} [GrpObj G]
    {L₀ : LB G.left} (hL₀ : L₀.IsLB) {f : S ⟶ S₀} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
    (w : LB.Iso Lr.L (L₀.pull φ)) (hw : w.IsGen) {k : ℕ} {T : Over S} {T₀ : Over S₀} (τ : T.left ⟶ T₀.left)
    (hτ : τ ≫ T₀.hom = T.hom ≫ f) {x y : T ⟶ A} (hx : x ^ k = 1) (hy : y ^ k = 1) {x₀ y₀ : T₀ ⟶ G}
    (ex : τ ≫ x₀.left = x.left ≫ φ) (ey : τ ≫ y₀.left = y.left ≫ φ) {e₀ : Γ(T₀.left, ⊤)ˣ}
    (H : WeilIs G L₀ k x₀ y₀ e₀) : WeilIs A Lr.L k x y (Units.map τ.appTop.hom.toMonoidHom e₀) := by
  obtain ⟨e, he⟩ := exists_isRatio c k x y hx hy
  refine (weilIs_iff c hG hA hx hy he _).2 (unit_ext fun p _ => ?_)
  obtain ⟨V₀, hpV, ⟨θx₀, θy₀, h₁, h₂⟩, hall⟩ := H (τ p)
  let V : T.left.Opens := τ ⁻¹ᵁ V₀
  have hι : (τ ∣_ V₀) ≫ V₀.ι = V.ι ≫ τ := morphismRestrict_ι τ V₀
  have hτ' : (τ ∣_ V₀) ≫ (overRes V₀).hom = (overRes V).hom ≫ f := by
    show (τ ∣_ V₀) ≫ V₀.ι ≫ T₀.hom = (V.ι ≫ T.hom) ≫ f
    rw [← Category.assoc, hι, Category.assoc, hτ, Category.assoc]
  have mv : ∀ {x : T ⟶ A} {x₀ : T₀ ⟶ G}, τ ≫ x₀.left = x.left ≫ φ →
      (τ ∣_ V₀) ≫ (overResι V₀ ≫ x₀).left = (overResι V ≫ x).left ≫ φ := fun {x x₀} ex => by
    show (τ ∣_ V₀) ≫ V₀.ι ≫ x₀.left = (V.ι ≫ x.left) ≫ φ
    rw [← Category.assoc, hι, Category.assoc, ex, Category.assoc]
  have mvx := mv ex
  have mvy := mv ey
  rw [← h₁] at mvx
  rw [← h₂] at mvy
  obtain ⟨θx, hθx, mx⟩ := exists_theta_move (T := overRes V) (T₀ := overRes V₀) hp (τ ∣_ V₀) hτ' hL₀ Lr.isLB w hw k _
    θx₀ mvx
  obtain ⟨θy, hθy, my⟩ := exists_theta_move (T := overRes V) (T₀ := overRes V₀) hp (τ ∣_ V₀) hτ' hL₀ Lr.isLB w hw k _
    θy₀ mvy
  have hm := commIsOf_move (T := overRes V) (T₀ := overRes V₀) hp (τ ∣_ V₀) hτ' hL₀ Lr.isLB w k θx₀ θy₀ θx θy
    (by rw [hθx]; exact mvx) (by rw [hθy]; exact mvy) mx my (unitRes V₀ e₀)
    (unitRes V (Units.map τ.appTop.hom.toMonoidHom e₀)) (fun Z r z => by
      refine (gm_pull (r ≫ (τ ∣_ V₀)) V₀.ι z ⊤ trivial e₀).trans (Eq.trans ?_
        ((gm_pull r V.ι z ⊤ trivial _).trans (gm_pull (r ≫ V.ι) τ z ⊤ trivial e₀)).symm)
      rw [Category.assoc, Category.assoc]
      exact congrArg (fun q => gm (r ≫ q) z ⊤ e₀) hι) (hall θx₀ θy₀ h₁ h₂)
  have rp : ∀ (a : T ⟶ A), a ^ k = 1 → (overResι V ≫ a) ^ k = 1 := fun a ha => by
    rw [← MonObj.comp_pow, ha, MonObj.comp_one]
  exact germ_eq_of_unitRes (V := V) hpV (commIsOf_unique Lr.isLB θx θy _ _ hm
    (commIsOf_of_isRatio c hG hA θx θy (hθx ▸ rp x hx) (hθy ▸ rp y hy) (by
      rw [hθx, hθy]; exact he.comp c (overResι V))))
end GlobalTheory.WeilCube
