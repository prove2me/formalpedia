-- Prove2me | solution 1 for GlobalTheory.ChartPush.ad_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:09:56.064279+00:00
-- url     : https://prove2.me/submissions/63c7919a-cddc-4605-b176-2ecab724b50e

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Theorems.hex_83.hex_d9.Thm_GlobalTheory_ChartPush_exists_down_om
import Theorems.hex_7a.hex_b9.Thm_GlobalTheory_ChartPush_lam_one_left
import Theorems.hex_54.hex_38.Thm_GlobalTheory_ChartPush_lam_one_right
import Theorems.hex_cf.hex_19.Thm_GlobalTheory_ChartPush_prod_lam
import Theorems.hex_5e.hex_d0.Thm_P2M_GlobalTheory_ChartPush_c__push_863c38f6fba1
import Theorems.hex_3b.hex_db.Thm_GlobalTheory_ChartPush_act_push
import Theorems.hex_4a.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_eta_one
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5b.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_comp
import Theorems.hex_52.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_snd
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
variable {Z : Scheme.{0}} {z : Z} {J : (Z ⟶ t.G.left) → t.PP.L.ι} {J' : (Z ⟶ t'.G.left) → t'.PP.L.ι}
  (hJ : Good t.PP.L z J) (hJ' : Good t'.PP.L z J')
include hJ hJ'
namespace GlobalTheory.ChartPush
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme t'.G) (hw : w.IsGen) {c : 𝓞 E} {wL : AdT t c} {wL' : AdT t' c}
    (hL : wL.IsGen) (hL' : wL'.IsGen)
    (hn : ∀ (r : Z ⟶ (𝟙_ (Over X)).left), val wL (r ≫ (GermB.zz t).left) z J = 1)
    {Y : Scheme.{0}} {g : Y ⟶ X} {g' : Y ⟶ X'} {a' b' : Over.mk g' ⟶ t'.G} {a b : Over.mk g ⟶ t.G}
    (ha : a'.left ≫ ν.φ = a.left) (hb : b'.left ≫ ν.φ = b.left) (r : Z ⟶ Y)
    (hn' : val wL' (r ≫ (lift (1 : Over.mk g' ⟶ t'.G) (1 : Over.mk g' ⟶ t'.G)).left) z J' = 1) :
    val wL (r ≫ (lift a b).left) z J =
      lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) a' (b' ≫ t'.act.act (H.bar c)) *
      (lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) (a' ≫ t'.act.act c) b')⁻¹ *
      val wL' (r ≫ (lift a' b').left) z J' := by
  have gp := ν.cart
  let Φ₂ : (t'.G ⊗ t'.G).left ⟶ (t.G ⊗ t.G).left :=
    (lift (pushPt gp.1.w (fst t'.G t'.G)) (pushPt gp.1.w (snd t'.G t'.G))).left
  have f₁ : (fst t'.G t'.G).left ≫ ν.φ = Φ₂ ≫ (fst t.G t.G).left :=
    (congrArg (fun q => q.left) (lift_fst (pushPt gp.1.w (fst t'.G t'.G)) (pushPt gp.1.w (snd t'.G t'.G)))).symm
  have f₂ : (snd t'.G t'.G).left ≫ ν.φ = Φ₂ ≫ (snd t.G t.G).left :=
    (congrArg (fun q => q.left) (lift_snd (pushPt gp.1.w (fst t'.G t'.G)) (pushPt gp.1.w (snd t'.G t'.G)))).symm
  have cmp : ∀ {a' b' : Over.mk g' ⟶ t'.G} {a b : Over.mk g ⟶ t.G}, a'.left ≫ ν.φ = a.left → b'.left ≫ ν.φ = b.left →
      (lift a' b').left ≫ Φ₂ = (lift a b).left := fun {a' b' a b} hx hy => by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f₁.symm).trans ?_)
      rw [← Category.assoc, ← Over.comp_left, lift_fst, hx]
      exact (congrArg (fun q => q.left) (lift_fst a b)).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f₂.symm).trans ?_)
      rw [← Category.assoc, ← Over.comp_left, lift_snd, hy]
      exact (congrArg (fun q => q.left) (lift_snd a b)).symm
  obtain ⟨u, hu, vu⟩ := exists_down_om hw t.PP.isLB t'.PP.isLB
    (φ' := Sum.elim (cφG t' ![fst t'.G t'.G, snd t'.G t'.G ≫ t'.act.act (H.bar c)])
        (cφG t' ![fst t'.G t'.G ≫ t'.act.act c, snd t'.G t'.G])) Φ₂ (by
      rintro (I | I)
      · exact cφ_push ν Φ₂ f₁ (act_push ν Φ₂ f₂ _) I
      · exact cφ_push ν Φ₂ (act_push ν Φ₂ f₁ _) f₂ I) wL hL
  have vu' : ∀ {a' b' : Over.mk g' ⟶ t'.G} {a b : Over.mk g ⟶ t.G}, a'.left ≫ ν.φ = a.left → b'.left ≫ ν.φ = b.left →
      val wL (r ≫ (lift a b).left) z J =
      lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) a' (b' ≫ t'.act.act (H.bar c)) *
      (lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) (a' ≫ t'.act.act c) b')⁻¹ *
      val u (r ≫ (lift a' b').left) z J' := fun {a' b' a b} hx hy => by
    have e := vu _ (r ≫ (lift a' b').left) z J J' hJ hJ'
    rw [Category.assoc r, cmp hx hy] at e
    refine e.trans (congrArg₂ (· * ·) ?_ rfl)
    have p₁ := prod_lam (lift a' b') (fst t'.G t'.G) (snd t'.G t'.G ≫ t'.act.act (H.bar c)) (fun q => om w z J J' (r ≫ q))
    have p₂ := prod_lam (lift a' b') (fst t'.G t'.G ≫ t'.act.act c) (snd t'.G t'.G) (fun q => om w z J J' (r ≫ q))
    rw [lift_fst, lift_snd_assoc] at p₁
    rw [lift_fst_assoc, lift_snd] at p₂
    refine DVR.prod_sum₂ _ (Eq.trans (Finset.prod_congr rfl fun I _ => ?_) p₁)
      (Eq.trans (Finset.prod_congr rfl fun I _ => ?_) (DVR.prod_neg _ _ p₂))
    · rw [Category.assoc r]; rfl
    · rw [Category.assoc r]; rfl
  have gg : g' ≫ ρ = g := by
    have h₁ : a'.left ≫ t'.G.hom = g' := Over.w a'
    have h₂ : a.left ≫ t.G.hom = g := Over.w a
    rw [← h₁, ← h₂, ← ha, Category.assoc, Category.assoc, gp.1.w]
  have o : (1 : Over.mk g' ⟶ t'.G).left ≫ ν.φ = (1 : Over.mk g ⟶ t.G).left := by
    subst gg
    exact congrArg (fun q => q.left) (map_one (pushHom gp (Over.mk g')))
  have u₀ := vu' o o
  have z₀ : (lift (1 : Over.mk g ⟶ t.G) (1 : Over.mk g ⟶ t.G)).left = g ≫ (GermB.zz t).left := by
    have : lift (1 : Over.mk g ⟶ t.G) (1 : Over.mk g ⟶ t.G) = toUnit _ ≫ GermB.zz t := by
      rw [GermB.zz, comp_lift]; rfl
    rw [this]; rfl
  rw [lam_one_left, lam_one_right, inv_one, _root_.mul_one, _root_.one_mul, z₀, ← Category.assoc] at u₀
  have u₁ := u₀.symm.trans (hn _)
  let n : t'.G ⊗ t'.G ⟶ t'.G ⊗ t'.G := lift 1 1
  have sj : Function.Surjective ((snd t'.G t'.G).left ≫ t'.G.hom).appTop.hom := surj_comp (surj_snd hG hA _) (hG _ _ hA).2
  have nn : (GermB.zz t').left ≫ n.left = (GermB.zz t').left := by
    rw [← Over.comp_left, comp_lift, MonObj.comp_one, GermB.zz, GermB.eta_one]
  have key := gen_unique' t'.PP.isLB (fun _ _ _ => rfl)
    ((snd t'.G t'.G).left ≫ t'.G.hom) (GermB.zz t').left (by rw [Over.w]; exact Over.w (GermB.zz t')) sj
    (DVR.mulGen_isGen _ _ _ _ _ _ _ hu (DVR.pullGen_isGen _ _ _ _ hL' n.left))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ hL' (DVR.pullGen_isGen _ _ _ _ hu n.left)) (fun y I hI => by
      rw [val_mul hI, val_mul hI, val_pull hI, val_pull hI, nn, mul_comm]) _ (r ≫ (lift a' b').left) z J' hJ'
  have n₁ : (r ≫ (lift a' b').left) ≫ n.left = r ≫ (lift (1 : Over.mk g' ⟶ t'.G) (1 : Over.mk g' ⟶ t'.G)).left := by
    rw [Category.assoc, ← Over.comp_left, comp_lift, MonObj.comp_one]
  rw [val_mul hJ', val_mul hJ', val_pull hJ', val_pull hJ', n₁, hn', u₁, _root_.mul_one, _root_.mul_one] at key
  rw [vu' ha hb, key]
end GlobalTheory.ChartPush
