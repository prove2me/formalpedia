-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.adv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:24:27.421337+00:00
-- url     : https://prove2.me/submissions/c78598cf-c82f-4097-ac73-6a85ec4cd7ac

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Theorems.hex_ab.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_tup_0
import Theorems.hex_14.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_tup_1
import Theorems.hex_a6.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_tup_2
import Theorems.hex_f4.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ratio_pow
import Theorems.hex_8b.hex_66.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub__c68c22e70306
import Theorems.hex_01.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cubG_isGen
import Theorems.hex_10.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cubG
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ad.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_ros
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) (hp : Function.Surjective (powObj A 3).hom.appTop.hom)
  {O : Type} [CommRing O] [StarRing O] (o : OAct O A) {K : Type} [Fintype K] {φ : O → K → ((A ⊗ A).left ⟶ A.left)} {ε : K → ℤ}
  (w : ∀ a, LB.Gen (LB.LinComb L.L (φ a) ε)) (hw : ∀ a, (w a).IsGen)
  (hW : ∀ a {T : Over S} (x y : T ⟶ A) (U : Type) [CommGroup U] (h : (T.left ⟶ A.left) → U),
    ∏ i, h ((lift x y).left ≫ φ a i) ^ ε i = h (x * (y ≫ o.act (star a))).left * (h x.left)⁻¹ *
      (h (y ≫ o.act (star a)).left)⁻¹ * ((h ((x ≫ o.act a) * y).left)⁻¹ * h (x ≫ o.act a).left * h y.left))
  {T : Over S} {z : T.left} {J : (T.left ⟶ A.left) → L.L.ι} (hJ : Good L.L z J)
  (h1 : ∀ a, val₂ (w a) z J (1 : T ⟶ A) 1 = 1)
include c hp hw hW hJ h1


namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (a b : O) (x x' y : T ⟶ A) :
    val₂ (w (a + b)) z J x y * cubV c z J (x ≫ o.act a) (x ≫ o.act b) y =
      val₂ (w a) z J x y * val₂ (w b) z J x y * cubV c z J x (y ≫ o.act (star a)) (y ≫ o.act (star b)) := by
  have := fun a => o.hom a
  have C : IsCub (cubV c z J) := isCub_cubV c hJ
  have key := ratio_pow hp L.isLB (fun U _ h => (prod_sum₂ (K := (K ⊕ K)) (K' := thK.{0}) (U := U) _ (prod_sum₂ (K := K) (K' := K) (U := U) _ (hW a (powPr A (0 : Fin 3)) (powPr A (2 : Fin 3)) U h) (hW b (powPr A (0 : Fin 3)) (powPr A (2 : Fin 3)) U h)) (prod_cubφ (powPr A (0 : Fin 3)) ((powPr A (2 : Fin 3)) ≫ o.act (star a)) ((powPr A (2 : Fin 3)) ≫ o.act (star b)) h)).trans (Eq.trans (by
      simp only [star_add, o.add, MonObj.comp_mul, _root_.mul_assoc]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel) (prod_sum₂ (K := K) (K' := thK.{0}) (U := U) _ (hW (a + b) (powPr A (0 : Fin 3)) (powPr A (2 : Fin 3)) U h) (prod_cubφ ((powPr A (0 : Fin 3)) ≫ o.act a) ((powPr A (0 : Fin 3)) ≫ o.act b) (powPr A (2 : Fin 3)) h)).symm))
    (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ (hw (a + b)) (lift (powPr A (0 : Fin 3)) (powPr A (2 : Fin 3))).left) (cubG_isGen c ((powPr A (0 : Fin 3)) ≫ o.act a) ((powPr A (0 : Fin 3)) ≫ o.act b) (powPr A (2 : Fin 3))))
    (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ (hw a) (lift (powPr A (0 : Fin 3)) (powPr A (2 : Fin 3))).left) (pullGen_isGen _ _ _ _ (hw b) (lift (powPr A (0 : Fin 3)) (powPr A (2 : Fin 3))).left)) (cubG_isGen c (powPr A (0 : Fin 3)) ((powPr A (2 : Fin 3)) ≫ o.act (star a)) ((powPr A (2 : Fin 3)) ≫ o.act (star b)))) x x' y hJ
  simp only [val_mul hJ, val_ros _ _ hJ, val_cubG c _ hJ, MonObj.comp_mul, ← Category.assoc, tup_0, tup_1, tup_2,
    MonObj.one_comp, _root_.mul_one, h1, C.face] at key
  exact key
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
