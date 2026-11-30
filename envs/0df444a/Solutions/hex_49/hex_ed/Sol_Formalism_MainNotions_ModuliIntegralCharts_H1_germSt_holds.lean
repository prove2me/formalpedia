-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.germSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:30:59.630471+00:00
-- url     : https://prove2.me/submissions/db000103-d9b6-4b45-bd7f-406e94b284c7

import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_9f.hex_11.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDVal
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Theorems.hex_c4.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_genPowG_isGen
import Theorems.hex_d0.hex_2d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_val_genPowG
import Theorems.hex_b5.hex_b7.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_formEq_eL
import Theorems.hex_f3.hex_89.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_val_eL_trunc
import Theorems.hex_9c.hex_c1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_ptSec_trunc
import Theorems.hex_6f.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_exists_ps_of_jets
import Theorems.hex_12.hex_b1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_exists_pullSec
import Theorems.hex_ac.hex_b5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_exists_value
import Theorems.hex_3e.hex_19.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_pullSec_stalk
import Theorems.hex_a7.hex_ad.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_value_stalk
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_99.hex_cb.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_to__injective_2d1b9ff55e5a
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
attribute [local instance] Over.cartesianMonoidalCategory
open GermD
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution : GermSt := by
  intro E _ _ _ H X0 t S _ x0 d F act κ _ tg uvec x ph1 ph2 sy ad e wP hch hfr hpr htr k Fs
  have hL := t.PP.isLB
  have heL : ∀ m, (eLG t x0 d x act e wP m).IsGen := fun m =>
    ReciprocityTheory.ChartRestriction.G.DVR.mulGen_isGen t.PP.L _ _ _ _ _ _ (ReciprocityTheory.ChartRestriction.G.DVR.pullGen_isGen t.PP.L _ _ _ hpr.1 _)
      (ReciprocityTheory.ChartRestriction.G.DVR.pullGen_isGen t.PP.L _ _ _ (hfr.gen m) _)
  have hτ : ∀ m, ∃ τ : LB.Gen (LB.LinComb t.PP.L (Y := (jOG x0 d m 1).left) (K := Fin 1) (fun _ => (x m).left)
      fun _ => (k : ℤ)), τ.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ (jOG x0 d m 1).left) (z : Z)
        (J : (Z ⟶ t.G.left) → t.PP.L.ι), Good t.PP.L z J →
          val τ r z J = val (genPowG t _ _ (eLG t x0 d x act e wP m) k) r z J := by
    intro m
    refine exists_gen hL ?_ _ (genPowG_isGen t _ _ _ (heL m) k)
    intro U _ hU
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_one, Category.comp_id, _root_.mul_one,
      formEq_eL hch m]
    rw [_root_.mul_assoc, ← Finset.prod_mul_distrib]
    simp only [← zpow_add, _root_.mul_neg, neg_add_cancel, zpow_zero, Finset.prod_const_one, _root_.mul_one]
  choose τ hτg hτv using hτ
  have hcorr : ∀ m, LB.Gen.Corr t.PP.L _ _ _ _ (τ m) (genPowG t _ _ (eLG t x0 d x act e wP m) k) :=
    fun m => corr_of_val hL fun y J hJ => hτv m _ (𝟙 _) y J hJ
  choose F' hF' using fun m =>
    exists_pullSec t.G t.PP.L (k : ℤ) (jBaseG x0 d m 1 ▷ t.G) (whiskerRight_snd _ _) Fs
  choose v hv using fun m => exists_value t.G t.PP.L hL (k : ℤ) (F' m) (x m) (τ m) (hτg m)
  have hvc : ∀ m, v m = (ρT x0 d m).left.appTop.hom (v (m + 1)) := by
    intro m
    refine fn_ext (V := ⊤) fun y _ => ?_
    obtain ⟨i, hi⟩ := exists_chart hL ((x m).left y)
    have hρx : (ρT x0 d m).left ≫ (x (m + 1)).left = (x m).left := by
      rw [← Over.comp_left, hch.trunc m]
    have hm : (𝟙 _ : (jOG x0 d m 1).left ⟶ _) y ∈ LB.wchart t.PP.L (fun _ : Fin 1 => (x m).left) (fun _ => i) :=
      Set.mem_iInter.2 fun _ => hi
    have app_eq : ∀ {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C), f ≫ g = h → ∀ a, g (f a) = h a :=
      fun f g h e a => congrArg (fun q => q a) e
    have hps0 : (𝟙 _ ≫ (ptSecT t.G (x m)).left) ≫ (snd (jOG x0 d m 1) t.G).left = (x m).left := by
      rw [Category.id_comp, ← Over.comp_left, ptSecT, lift_snd]
    have hps1 : ((ρT x0 d m).left ≫ (ptSecT t.G (x (m + 1))).left) ≫ (snd (jOG x0 d (m + 1) 1) t.G).left =
        (x m).left := by
      rw [Category.assoc, ← Over.comp_left, ptSecT, lift_snd, hρx]
    have hm1 : (ρT x0 d m).left y ∈ LB.wchart t.PP.L (fun _ : Fin 1 => (x (m + 1)).left) (fun _ => i) := by
      refine Set.mem_iInter.2 fun _ => ?_
      show (x (m + 1)).left ((ρT x0 d m).left y) ∈ (t.PP.L.U i : Set t.G.left)
      rw [app_eq _ _ _ hρx]
      exact hi
    have mem0 : (𝟙 _ ≫ (ptSecT t.G (x m)).left) y ∈ (LPow t.G t.PP.L (k : ℤ) (jOG x0 d m 1)).U (fun _ => i) := by
      refine Set.mem_iInter.2 fun _ => ?_
      show (snd (jOG x0 d m 1) t.G).left ((𝟙 _ ≫ (ptSecT t.G (x m)).left) y) ∈ (t.PP.L.U i : Set t.G.left)
      rw [app_eq _ _ _ hps0]
      exact hi
    have mem1 : ((ρT x0 d m).left ≫ (ptSecT t.G (x (m + 1))).left) y ∈
        (LPow t.G t.PP.L (k : ℤ) (jOG x0 d (m + 1) 1)).U (fun _ => i) := by
      refine Set.mem_iInter.2 fun _ => ?_
      show (snd (jOG x0 d (m + 1) 1) t.G).left (((ρT x0 d m).left ≫ (ptSecT t.G (x (m + 1))).left) y) ∈
        (t.PP.L.U i : Set t.G.left)
      rw [app_eq _ _ _ hps1]
      exact hi
    have e0 := value_stalk t.G t.PP.L hL (k : ℤ) (hv m) (𝟙 _) y (fun _ => i) hm
    have e1 := value_stalk t.G t.PP.L hL (k : ℤ) (hv (m + 1)) (ρT x0 d m).left y (fun _ => i) hm1
    have l0 := pullSec_stalk t.G t.PP.L (k : ℤ) (hF' m) (𝟙 _ ≫ (ptSecT t.G (x m)).left) y (fun _ => i) mem0
    have l1 := pullSec_stalk t.G t.PP.L (k : ℤ) (hF' (m + 1)) ((ρT x0 d m).left ≫ (ptSecT t.G (x (m + 1))).left) y
      (fun _ => i) mem1
    have hmor : (𝟙 _ ≫ (ptSecT t.G (x m)).left) ≫ (jBaseG x0 d m 1 ▷ t.G).left =
        ((ρT x0 d m).left ≫ (ptSecT t.G (x (m + 1))).left) ≫ (jBaseG x0 d (m + 1) 1 ▷ t.G).left := by
      rw [Category.id_comp, ptSec_trunc hch m, Category.assoc]
    obtain ⟨J, hJ, hJi⟩ := exists_good t.PP.L hL y (fun _ : Fin 1 => (x m).left) (fun _ => i) (fun _ _ _ => rfl)
      (fun _ => hi)
    have hunit : gm (𝟙 _) y (LB.wchart t.PP.L (fun _ : Fin 1 => (x m).left) (fun _ => i)) ((τ m).s (fun _ => i)) =
        gm (ρT x0 d m).left y (LB.wchart t.PP.L (fun _ : Fin 1 => (x (m + 1)).left) (fun _ => i))
          ((τ (m + 1)).s (fun _ => i)) :=
      (val_of (τ m) (𝟙 _) y J (fun _ => i) (fun _ => by rw [Category.id_comp]; exact hJi 0)).symm.trans
        ((hτv m _ (𝟙 _) y J hJ).trans ((val_genPowG t _ _ _ k _ y J).trans
          ((congrArg (· ^ k) (val_eL_trunc hch e wP htr m y J hJ)).symm.trans
            ((val_genPowG t _ _ _ k _ y J).symm.trans ((hτv (m + 1) _ _ y J hJ).symm.trans
              (val_of (τ (m + 1)) _ y J (fun _ => i) (fun _ => by rw [hρx]; exact hJi 0)))))))
    have hmain := e0.symm.trans (l0.trans ((congrArg (fun r => gs r y _ (Fs.f (fun _ => i))) hmor).trans
      (l1.symm.trans e1)))
    have h2 := (Units.mul_left_inj (gm (𝟙 _) y _ ((τ m).s (fun _ => i)))).1
      (hmain.trans (congrArg (fun u => gs (ρT x0 d m).left y ⊤ (v (m + 1)) * (u : (_ : Type)ˣ).val) hunit.symm))
    have h3 := gs_pull (𝟙 _) (ρT x0 d m).left y ⊤ (by trivial) (v (m + 1))
    rw [Category.id_comp] at h3
    exact h2.trans h3.symm
  choose a ha using fun m => (⟨_, congrArg (fun f => CommRingCat.Hom.hom f (v m))
    (Iso.hom_inv_id (Scheme.ΓSpecIso (CommRingCat.of (Jet S (Fin 1 × Fin d) m))))⟩ :
      ∃ b, toΓ (Jet S (Fin 1 × Fin d) m) b = v m)
  have hac : ∀ m, (jetTrunc : Jet S (Fin 1 × Fin d) (m + 1) →ₐ[S] _) (a (m + 1)) = a m := by
    intro m
    apply toΓ_injective
    rw [ha m, hvc m, ← ha (m + 1)]
    exact congrArg (fun f => CommRingCat.Hom.hom f (a (m + 1)))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ((jetTrunc : Jet S (Fin 1 × Fin d) (m + 1) →ₐ[S] _) :
        Jet S (Fin 1 × Fin d) (m + 1) →+* Jet S (Fin 1 × Fin d) m)))
  obtain ⟨f, hf⟩ := exists_ps_of_jets a hac
  refine ⟨f, fun m => ⟨F' m, τ m, hF' m, hcorr m, ?_⟩⟩
  rw [hf m, ha m]
  exact hv m
end Formalism.MainNotions.ModuliIntegralCharts.H1
