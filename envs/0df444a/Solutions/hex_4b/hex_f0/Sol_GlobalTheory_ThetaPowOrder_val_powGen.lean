-- Prove2me | solution 1 for GlobalTheory.ThetaPowOrder.val_powGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:00:34.204356+00:00
-- url     : https://prove2.me/submissions/0af34c67-9f97-4614-aea9-5a331e9c5a42

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaPowOrder
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
private theorem mem_wchart_of_good {X Y : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X))
    {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) {J : (Z ⟶ X) → L.ι} (hJ : Good L z J) :
    r z ∈ L.wchart φ (fun k => J (r ≫ φ k)) := by
  unfold LB.wchart
  simp only [TopologicalSpace.Opens.mem_mk, Set.mem_iInter, Set.mem_preimage]
  intro k
  simpa using hJ (r ≫ φ k)
private theorem germ_presheaf_map_eq_germ {X : Scheme.{0}} {U V : X.Opens} (i : U ⟶ V) (x : X) (hx : x ∈ U) (s : Γ(X, V)) :
    (X.presheaf.germ U x hx).hom ((X.presheaf.map i.op).hom s) = (X.presheaf.germ V x (i.le hx)).hom s :=
  TopCat.Presheaf.germ_res_apply _ i x hx s
private theorem germ_app_eq_stalkMap_germ {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) (x : X) (hx : f x ∈ U) (y : Γ(Y, U)) :
    (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom ((f.app U).hom y) =
      (f.stalkMap x).hom ((Y.presheaf.germ U (f x) hx).hom y) :=
  (Scheme.Hom.germ_stalkMap_apply f U x hx y).symm
private theorem mem_wchart_of_good_of_index_eq {X Y : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X))
    {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) {J : (Z ⟶ X) → L.ι} (hJ : Good L z J) (c : K → L.ι)
    (hc : ∀ k, J (r ≫ φ k) = c k) : r z ∈ L.wchart φ c := by
  have hm := mem_wchart_of_good L φ r z hJ
  have hfun : (fun k => J (r ≫ φ k)) = c := funext hc
  rw [hfun] at hm
  exact hm
private theorem val_thetaGrp_eq_of_index_eq {L : LB A.left} {k : ℤ} {T : Over S} (θ : ThetaGrp A L k T) {Z : Scheme.{0}}
    (p : Z ⟶ (T ⊗ A).left) (z : Z) (J : (Z ⟶ A.left) → L.ι) (c : Fin 2 → L.ι)
    (hc : (fun b => J (p ≫ ![(snd T A).left, (translPt A θ.pt).left] b)) = c) :
    val (L := L) θ.φ p z J = gm p z (L.wchart ![(snd T A).left, (translPt A θ.pt).left] c) (θ.φ.s c) := by
  subst hc
  rfl
private theorem germ_app_presheaf_map_app_eq_germ_comp_app {X Y Z : Scheme.{0}} (r : Z ⟶ Y) (f : Y ⟶ X) (z : Z) (U : X.Opens) (V V' : Y.Opens)
    (h1 : V ≤ V') (h2 : V' ≤ f ⁻¹ᵁ U) (hz : r z ∈ V) (hz' : (r ≫ f) z ∈ U) (x : Γ(X, U)) :
    (Z.presheaf.germ (r ⁻¹ᵁ V) z hz).hom ((r.app V).hom ((Y.presheaf.map (homOfLE h1).op).hom
        ((Y.presheaf.map (homOfLE h2).op).hom ((f.app U).hom x)))) =
      (Z.presheaf.germ ((r ≫ f) ⁻¹ᵁ U) z hz').hom (((r ≫ f).app U).hom x) := by
  rw [germ_app_eq_stalkMap_germ r V z hz, germ_presheaf_map_eq_germ, germ_presheaf_map_eq_germ, Scheme.Hom.comp_app]
  exact (germ_app_eq_stalkMap_germ r (f ⁻¹ᵁ U) z _ _).symm
variable {A}
end GlobalTheory.ThetaPowOrder
namespace GlobalTheory
end GlobalTheory
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaPowOrder
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable {A}
namespace GlobalTheory.ThetaPowOrder
theorem _root_.solution {L : LB A.left} {k : ℤ} {T : Over S} (θ : ThetaGrp A L k T) (n : ℕ)
    {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z) {J : (Z ⟶ A.left) → L.ι} (hJ : Good L z J) :
    val (Out.powGen A L k θ n) r z J =
      ∏ i ∈ Finset.range n, val (L := L) θ.φ (r ≫ (translT A (θ.pt ^ i)).left) z J := by
  rw [← Fin.prod_univ_eq_prod_range]
  have hmem := mem_wchart_of_good L (powφ A θ.pt n) r z hJ
  have hfac : ∀ i : Fin n, val (L := L) θ.φ (r ≫ (translT A (θ.pt ^ (i : ℕ))).left) z J =
      gm (r ≫ (translT A (θ.pt ^ (i : ℕ))).left) z
        (L.wchart ![(snd T A).left, (translPt A θ.pt).left] (fun b => J (r ≫ powφ A θ.pt n (i, b))))
        (θ.φ.s (fun b => J (r ≫ powφ A θ.pt n (i, b)))) := by
    intro i
    apply val_thetaGrp_eq_of_index_eq
    funext b
    rw [Category.assoc]
    rfl
  have hmi : ∀ i : Fin n, (r ≫ (translT A (θ.pt ^ (i : ℕ))).left) z ∈
      L.wchart ![(snd T A).left, (translPt A θ.pt).left] (fun b => J (r ≫ powφ A θ.pt n (i, b))) := by
    intro i
    apply mem_wchart_of_good_of_index_eq L _ _ z hJ
    intro b
    rw [Category.assoc]
    rfl
  simp only [hfac]
  unfold val Out.powGen LB.pullGen gm
  simp only [hmem, hmi, ↓reduceDIte]
  erw [map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  apply Units.ext
  exact germ_app_presheaf_map_app_eq_germ_comp_app r _ z _ _ _ _ _ _ _ _
end GlobalTheory.ThetaPowOrder
