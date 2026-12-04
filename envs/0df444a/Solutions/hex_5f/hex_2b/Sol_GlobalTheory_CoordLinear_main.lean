-- Prove2me | solution 1 for GlobalTheory.CoordLinear.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:32.557584+00:00
-- url     : https://prove2.me/submissions/ab0fdea2-dd26-4dd2-84b9-75347015ddaa

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_e0.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_MemFinsetInf
import Definitions.hex_b3.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ESecStruct
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_75.hex_44.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfLevels
import Theorems.hex_b5.hex_79.Thm_GlobalTheory_CoordLinear_val_eq_of_levels
import Theorems.hex_51.hex_5c.Thm_GlobalTheory_CoordLinear_prod_gtT
import Theorems.hex_37.hex_cc.Thm_GlobalTheory_CoordLinear_level_ext
import Theorems.hex_83.hex_62.Thm_GlobalTheory_hom_ext_of_isHausdorff
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_7c.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_fstG_act
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_fa.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pG_act
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_23.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_tLin_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CoordLinear
open Geo.Tor
namespace GlobalTheory.CoordLinear
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (I : Ideal R), AdmBase R I → I ≠ ⊤ → ∀ (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G) (O : Type) [CommRing O] [StarRing O] [Module O D.toPre.X] (ιD : D.OAct O) (ιA : A.OAct O) (ιG : RingAct G O), U.OLinear O ιD ιA ιG → ∀ (a : O) (x : (𝟙_ (Over (Spec (CommRingCat.of R)))) ⟶ G) (gp gp' : GtPt D.toPre (𝟙_ (Over (Spec (CommRingCat.of R))))), (∀ e : ℕ, ∃ xe : Over.mk (thick R I e) ⟶ (Over.map (thick R I e)).obj (thickObj R I e G), xe ≫ fstG I e G = toUnit _ ≫ x ∧ xe ≫ (U.gt e).pG = toUnit _ ≫ gp.b ∧ ∀ χ, LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ ((U.gt e).t χ) xe.left) (LB.pullGen D.toPre.P.L _ _ (gp.s χ) (toUnit (Over.mk (thick R I e))).left)) → (∀ e : ℕ, ∃ xe : Over.mk (thick R I e) ⟶ (Over.map (thick R I e)).obj (thickObj R I e G), xe ≫ fstG I e G = toUnit _ ≫ (x ≫ ιG.act a) ∧ xe ≫ (U.gt e).pG = toUnit _ ≫ gp'.b ∧ ∀ χ, LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ ((U.gt e).t χ) xe.left) (LB.pullGen D.toPre.P.L _ _ (gp'.s χ) (toUnit (Over.mk (thick R I e))).left)) → ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] (g g' : GtPtF D.toPre F), GtPt.IsPullF F (toUnit (TF (R := R) F)).left gp g → GtPt.IsPullF F (toUnit (TF (R := R) F)).left gp' g' → Geo.Tor.GtAct ιD a g g' := by
  intro hG R _ _ _ I hI _ D A G _ _ U O _ _ _ ιD ιA ιG hlin a x gp gp' h h' F _ _ g g' hg hg'
  have : IsAdicComplete I R := hI.2.2.2
  choose xe hx hb hs using h
  choose xe' hx' hb' hs' using h'
  have hxe : ∀ e, (xe' e).left = (xe e).left ≫ ((Over.pullback (thick R I e)).map (ιG.act a)).left := fun e =>
    level_ext I e ((congrArg (·.left) (hx' e)).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (fun q => (xe e).left ≫ q) (DVR.fstG_act I e (ιG.act a))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (fun q => q.left ≫ (ιG.act a).left) (hx e)).trans
          (Category.assoc _ _ _)))))))
  have hB : gp'.b = gp.b ≫ ιD.onB.act a := by
    ext1
    refine GlobalTheory.hom_ext_of_isHausdorff I fun e => ?_
    refine (congrArg (·.left) (hb' e)).symm.trans ?_
    refine (congrArg (fun q => q ≫ (U.gt e).pG.left) (hxe e)).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (fun q => (xe e).left ≫ q) (DVR.pG_act U hlin e a)).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (fun q => q.left ≫ (ιD.onB.act a).left) (hb e)).trans (Category.assoc _ _ _)
  have hgb : g.b = toUnit _ ≫ gp.b := Over.OverMorphism.ext hg.1
  have hgb' : g'.b = toUnit _ ≫ gp'.b := Over.OverMorphism.ext hg'.1
  refine ⟨by rw [hgb, hgb', hB, Category.assoc], fun u hu hu₀ χ => corr_of_val D.toPre.P.isLB fun y J hJ => ?_⟩
  have E : ∀ (T : Over (Spec (CommRingCat.of R))) (b : T ⟶ D.toPre.P.A), b = toUnit T ≫ gp.b →
      (lift (toUnit T ≫ D.toPre.c χ) b).left = (toUnit T).left ≫ (lift (DVR.cP D.toPre _ χ) gp.b).left := by
    rintro T b rfl
    rw [← Over.comp_left, comp_lift, DVR.cP, ← Category.assoc, comp_toUnit]
  have key := val_eq_of_levels I D.toPre.P.isLB (K := Fin 4 ⊕ Fin 6) (K' := Fin 4)
    (u := LB.mulGen D.toPre.P.L _ _ _ _ (gp.s (star a • χ))
      (LB.pullGen D.toPre.P.L _ _ u (lift (DVR.cP D.toPre _ χ) gp.b).left)) (u' := gp'.s χ)
    (fun V _ h => by
      refine (DVR.prod_sum₂ (K := Fin 4) (K' := Fin 6) (U := V) _ (prod_gtT gp.b (star a • χ) h)
        (prod_ros _ _ (DVR.cP D.toPre _ χ) gp.b h)).trans (Eq.trans ?_ (prod_gtT gp'.b χ h).symm)
      have hc : DVR.cP D.toPre (𝟙_ _) (star a • χ) = DVR.cP D.toPre _ χ ≫ ιD.onB.act (star a) := by
        rw [DVR.cP, ιD.c_lin, ← Category.assoc]; rfl
      rw [hc, hB]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel)
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (gp.isGen _) (DVR.pullGen_isGen _ _ _ _ hu _)) (gp'.isGen χ)
    (fun e z J hJ => by
      have H := val_corr hJ (TLinPf.tLin_of hG R I O D A G U ιD ιA ιG hlin e a u hu hu₀ χ) (xe e).left
      have H₁ := val_corr hJ (hs e (star a • χ)) (𝟙 _)
      have H₂ := val_corr hJ (hs' e χ) (𝟙 _)
      rw [val_pull hJ, val_pull hJ, Category.id_comp, Category.id_comp] at H₁ H₂
      rw [val_mul hJ, val_pull hJ, val_pull hJ, ← hxe, H₁, H₂] at H
      refine (val_mul hJ _ _ _).trans (Eq.trans (congrArg _ ((val_pull hJ _ _ _).trans ?_)) H)
      have E' : xe e ≫ lift (toUnit _ ≫ D.toPre.c χ) (U.gt e).pG = lift (toUnit _ ≫ D.toPre.c χ) (xe e ≫ (U.gt e).pG) := by
        rw [comp_lift, ← Category.assoc, comp_toUnit]
      exact congrArg (fun q => val u q z J) ((congrArg (·.left) E').trans (E _ _ (hb e))).symm)
    _ (toUnit (TF (R := R) F)).left y J hJ
  have H₁ := val_corr hJ (hg.2 (star a • χ)) (𝟙 _)
  have H₂ := val_corr hJ (hg'.2 χ) (𝟙 _)
  rw [val_pull hJ, Category.id_comp] at H₁ H₂
  refine (val_mul hJ _ _ _).trans (Eq.trans ?_ (((val_mul hJ _ _ _).symm.trans key).trans H₂.symm))
  refine congrArg₂ (· * ·) H₁ ((val_pull hJ _ _ _).trans (Eq.trans ?_ (val_pull hJ _ _ _).symm))
  exact congrArg (fun q => val u q y J) ((Category.id_comp _).trans (E _ _ hgb))
end GlobalTheory.CoordLinear
