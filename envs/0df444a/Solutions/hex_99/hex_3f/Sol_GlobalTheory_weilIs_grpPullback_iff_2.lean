-- Prove2me | solution 2 for GlobalTheory.weilIs_grpPullback_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:50:10.039531+00:00
-- url     : https://prove2.me/submissions/6d86f880-380b-4cc9-9efe-5fe834efcaea

import Mathlib
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Theorems.hex_47.hex_7f.Thm_GlobalTheory_WeilCube_exists_isRatio
import Theorems.hex_f7.hex_6b.Thm_GlobalTheory_WeilCube_weilIs_iff
import Theorems.hex_b9.hex_2c.Thm_GlobalTheory_WeilCube_weilIs_pull
import Theorems.hex_8e.hex_73.Thm_GlobalTheory_PolAV_exists_cubical
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open WeilCube
namespace GlobalTheory
theorem _root_.solution (hG : GlobalFnsSt) (hC : CubeSt) {S S' : Scheme.{0}} [IsLocallyNoetherian S]
    [IsLocallyNoetherian S'] (P : PolAV S) (P' : PolAV S') {f : S' ⟶ S} {φ : P'.A.left ⟶ P.A.left}
    (hp : IsGrpPullback P'.A P.A f φ) (w : LB.Iso P'.L (P.L.pull φ)) (hw : w.IsGen) {Z : Scheme.{0}} {t : Z ⟶ S}
    {t' : Z ⟶ S'} (ht : t = t' ≫ f) (k : ℕ) (x y : Over.mk t' ⟶ P'.A) (hx : x ^ k = 1) (hy : y ^ k = 1)
    (x₀ y₀ : Over.mk t ⟶ P.A) (ex : x₀.left = x.left ≫ φ) (ey : y₀.left = y.left ≫ φ) (e : Γ(Z, ⊤)ˣ) :
    WeilIs P.A P.L k x₀ y₀ e ↔ WeilIs P'.A P'.L k x y e := by
  subst ht
  obtain ⟨r, hr, ⟨c⟩⟩ := PolAV_exists_cubical hC P
  obtain ⟨r', hr', ⟨c'⟩⟩ := PolAV_exists_cubical hC P'
  have tor : ∀ (x : Over.mk t' ⟶ P'.A) (x₀ : Over.mk (t' ≫ f) ⟶ P.A), x ^ k = 1 → x₀.left = x.left ≫ φ →
      x₀ ^ k = 1 := fun x x₀ hx ex => by
    have e₁ : x₀ = pushHom hp (Over.mk t') x := Over.OverMorphism.ext ex
    rw [e₁]
    exact (map_pow (pushHom hp (Over.mk t')) x k).symm.trans ((congrArg _ hx).trans (map_one _))
  have pull : ∀ e : Γ(Z, ⊤)ˣ, WeilIs P.A P.L k x₀ y₀ e → WeilIs P'.A P'.L k x y e := fun e H => by
    have := weilIs_pull c' hG P'.isAb P.isLB hp w hw (T := Over.mk t') (T₀ := Over.mk (t' ≫ f)) (𝟙 Z)
      (Category.id_comp _) hx hy ((Category.id_comp _).trans ex) ((Category.id_comp _).trans ey) H
    exact this
  refine ⟨pull e, fun H => ?_⟩
  obtain ⟨e₀, he₀⟩ := exists_isRatio c k x₀ y₀ (tor x x₀ hx ex) (tor y y₀ hy ey)
  obtain ⟨e', he'⟩ := exists_isRatio c' k x y hx hy
  have H₀ := (weilIs_iff c hG P.isAb (tor x x₀ hx ex) (tor y y₀ hy ey) he₀ e₀).2 rfl
  exact (weilIs_iff c hG P.isAb (tor x x₀ hx ex) (tor y y₀ hy ey) he₀ e).2
    (((weilIs_iff c' hG P'.isAb hx hy he' e).1 H).trans ((weilIs_iff c' hG P'.isAb hx hy he' e₀).1 (pull e₀ H₀)).symm)
end GlobalTheory
