-- Prove2me | solution 1 for WeilConjectures.Etale.RScri.toPush_paste
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:42.29074+00:00
-- url     : https://prove2.me/submissions/2cbd26f9-412a-47f5-9e56-84c948b82a63

import Mathlib
import Theorems.hex_88.hex_22.Thm_WeilConjectures_Etale_CohPb_pbExt_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RScri.toPush_paste`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
namespace WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

section
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)

theorem pushComp_hom_app (H : SmallEtaleAbelianSheaf X) (V : (SmallEtaleSite Z)ᵒᵖ) :
    ((smallEtalePushforwardComp f g).hom.app H).hom.app V =
      H.obj.map ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) f g).hom.app
        V.unop).op := rfl

end

variable {X X' X'' Y Y' Y'' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''}
  {g₂ : X' ⟶ X} {g₂' : Y' ⟶ Y} {g₁ : X'' ⟶ X'} {g₁' : Y'' ⟶ Y'}
  (h₂ : IsPullback g₂' f' f g₂) (h₁ : IsPullback g₁' f'' f' g₁)

set_option linter.unusedSimpArgs false in

theorem bcTauLeft_paste {V : Scheme.{0}} (v : V ⟶ X) :
    bcTauLeft (h₁.paste_horiz h₂) v =
      pullback.lift (pullback.fst _ f'' ≫ (pullback.congrHom rfl rfl).hom ≫
          (pullbackLeftPullbackSndIso v g₂ g₁).inv) (pullback.snd _ f'') (by simp [pullback.condition]) ≫
        bcTauLeft h₁ (pullback.snd v g₂) ≫
        pullback.lift (pullback.fst _ g₁' ≫ bcTauLeft h₂ v) (pullback.snd _ g₁')
          (by rw [Category.assoc, bcTauLeft_snd, pullback.condition]) ≫
        (pullbackLeftPullbackSndIso (pullback.snd v f) g₂' g₁').hom ≫ (pullback.congrHom rfl rfl).hom := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [bcTauLeft, Category.assoc, Category.id_comp, pullback.congrHom_hom,
        pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
        pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
        pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
        pullbackLeftPullbackSndIso_inv_fst,
        pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app]
    · simp only [bcTauLeft, Category.assoc, Category.id_comp, pullback.congrHom_hom,
        pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
        pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
        pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
        pullbackLeftPullbackSndIso_inv_fst,
        pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app]
  · simp only [bcTauLeft, Category.assoc, Category.id_comp, pullback.congrHom_hom,
        pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
        pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
        pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
        pullbackLeftPullbackSndIso_inv_fst,
        pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale.RScri

open WeilConjectures.Etale.CohPb

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y X' Y' X'' Y'' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''}
  {g₂ : X' ⟶ X} {g₂' : Y' ⟶ Y} {g₁ : X'' ⟶ X'} {g₁' : Y'' ⟶ Y'}
  (h₂ : IsPullback g₂' f' f g₂) (h₁ : IsPullback g₁' f'' f' g₁)

section Abs
variable {C : Type*} [Category C] [Abelian C] [HasExt C]

theorem ext_shape2 {A B D E F : C} {q : ℕ} (a : A ⟶ B) (b : B ⟶ D) (P : Abelian.Ext D E q) (i : E ⟶ F) :
    (Abelian.Ext.mk₀ a).comp ((Abelian.Ext.mk₀ b).comp (P.comp (Abelian.Ext.mk₀ i) (add_zero q)) (zero_add q))
        (zero_add q) =
      (Abelian.Ext.mk₀ (a ≫ b)).comp (P.comp (Abelian.Ext.mk₀ i) (add_zero q)) (zero_add q) := by
  rw [← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]

theorem ext_shape3 {A B B' D E F : C} {q : ℕ} (a : A ⟶ B) (b : B ⟶ B') (c : B' ⟶ D) (P : Abelian.Ext D E q)
    (i : E ⟶ F) :
    (Abelian.Ext.mk₀ a).comp (((Abelian.Ext.mk₀ b).comp ((Abelian.Ext.mk₀ c).comp P (zero_add q)) (zero_add q)).comp
        (Abelian.Ext.mk₀ i) (add_zero q)) (zero_add q) =
      (Abelian.Ext.mk₀ (a ≫ b ≫ c)).comp (P.comp (Abelian.Ext.mk₀ i) (add_zero q)) (zero_add q) := by
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
    ← Abelian.Ext.comp_assoc_of_second_deg_zero, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀, Category.assoc]

end Abs

set_option maxHeartbeats 300000 in

theorem siteS (V : SmallEtaleSite X) :
    (bcTau (h₁.paste_horiz h₂)).app V ≫ (bcComp g₁' g₂').hom.app ((smallEtaleBaseChange f).obj V) =
      (smallEtaleBaseChange f'').map ((bcComp g₁ g₂).hom.app V) ≫ (bcTau h₁).app ((smallEtaleBaseChange g₂).obj V) ≫
        (smallEtaleBaseChange g₁').map ((bcTau h₂).app V) := by
  apply MorphismProperty.Over.Hom.ext
  change bcTauLeft (h₁.paste_horiz h₂) V.hom ≫ _ = _
  rw [bcTauLeft_paste h₂ h₁ V.hom]
  change _ ≫ ((MorphismProperty.Over.pullbackComp g₁' g₂').hom.app ((smallEtaleBaseChange f).obj V)).left = _
  rw [MorphismProperty.Over.pullbackComp_hom_app_left]
  simp only [Category.assoc, pullback.congrHom_hom, Category.id_comp, Iso.trans_hom, Iso.symm_hom,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Functor.id_obj, pullback.map_id]
  erw [Iso.hom_inv_id, Category.comp_id]
  rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  erw [MorphismProperty.Over.pullback_map_left, MorphismProperty.Over.pullback_map_left]
  refine congrArg (· ≫ _) ?_
  apply pullback.hom_ext
  · erw [pullback.lift_fst, pullback.lift_fst]
    refine congrArg (pullback.fst _ _ ≫ ·) ?_
    change _ = ((MorphismProperty.Over.pullbackComp g₁ g₂).hom.app V).left
    rw [MorphismProperty.Over.pullbackComp_hom_app_left]
    simp
  · erw [pullback.lift_snd, pullback.lift_snd]
    rfl

theorem relHBC_eq_pbExt {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
    (h : IsPullback g' f' f g) (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (V : SmallEtaleSite X)
    (x : Abelian.Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V)) G q) :
    relHBaseChange h q G V x =
      (Abelian.Ext.mk₀ ((freeSheafFunctor _).map ((bcTau h).app V))).comp
        (pbExt g' q G ((smallEtaleBaseChange f).obj V) x) (zero_add q) := by
  rw [relHBaseChange_apply, pbExt_apply, bcFree, ← Abelian.Ext.mk₀_comp_mk₀,
    Abelian.Ext.comp_assoc_of_second_deg_zero]

theorem relHBaseChange_paste (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (V : SmallEtaleSite X)
    (x : Abelian.Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V)) G q) :
    relHBaseChange (h₁.paste_horiz h₂) q G V x =
      (Abelian.Ext.mk₀ ((freeSheafFunctor _).map ((smallEtaleBaseChange f'').map ((bcComp g₁ g₂).hom.app V)))).comp
        ((relHBaseChange h₁ q ((smallEtalePullback g₂').obj G) ((smallEtaleBaseChange g₂).obj V)
          (relHBaseChange h₂ q G V x)).comp
          (Abelian.Ext.mk₀ ((smallEtalePullbackComp g₁' g₂').inv.app G)) (add_zero q)) (zero_add q) := by
  rw [relHBC_eq_pbExt, relHBC_eq_pbExt, relHBC_eq_pbExt, pbExt_naturality, pbExt_comp, ext_shape2, ext_shape3,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, siteS h₂ h₁ V]
  rfl

theorem toPush_toHDI {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
    (h : IsPullback g' f' f g) (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (V : X.Etale)
    (x : Abelian.Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V)) G q) :
    (higherDirectImageToPush h q G).hom.app (Opposite.op V) ((toHigherDirectImage f q G).app (Opposite.op V) x) =
      (toHigherDirectImage f' q ((smallEtalePullback g').obj G)).app
        (Opposite.op ((smallEtaleBaseChange g).obj V)) (relHBaseChange h q G V x) := by
  have e := ((sheafificationAdjunction (smallEtaleSiteTopology X) Ab.{1}).homEquiv
    (relHPre f q G) ((smallEtalePushforward g).obj
      ((higherDirectImage f' q).obj ((smallEtalePullback g').obj G)))).apply_symm_apply
    (relHBaseChangePre h q G ≫ Functor.whiskerLeft (smallEtaleBaseChange g).op
      (toSheafify (smallEtaleSiteTopology X') (relHPre f' q ((smallEtalePullback g').obj G))))
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op V)) x

/-- The maps to pushed-forward direct images compose along pasted squares -/
theorem _root_.solution (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    higherDirectImageToPush (h₁.paste_horiz h₂) q G =
      higherDirectImageToPush h₂ q G ≫
        (smallEtalePushforward g₂).map (higherDirectImageToPush h₁ q ((smallEtalePullback g₂').obj G) ≫
          (smallEtalePushforward g₁).map ((higherDirectImage f'' q).map ((smallEtalePullbackComp g₁' g₂').inv.app G))) ≫
        (smallEtalePushforwardComp g₁ g₂).hom.app _ := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (Sheaf.cond _)
  ext ⟨V⟩ x
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
  change (higherDirectImageToPush (h₁.paste_horiz h₂) q G).hom.app (Opposite.op V)
      ((toHigherDirectImage f q G).app (Opposite.op V) x) =
    ((smallEtalePushforwardComp g₁ g₂).hom.app _).hom.app (Opposite.op V)
      ((higherDirectImage f'' q).map ((smallEtalePullbackComp g₁' g₂').inv.app G) |>.hom.app
        (Opposite.op ((smallEtaleBaseChange g₁).obj ((smallEtaleBaseChange g₂).obj V)))
        ((higherDirectImageToPush h₁ q ((smallEtalePullback g₂').obj G)).hom.app
          (Opposite.op ((smallEtaleBaseChange g₂).obj V))
          ((higherDirectImageToPush h₂ q G).hom.app (Opposite.op V)
            ((toHigherDirectImage f q G).app (Opposite.op V) x))))
  rw [toPush_toHDI, toPush_toHDI, toPush_toHDI]
  have nat1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_naturality (smallEtaleSiteTopology X'')
      ((relH (smallEtaleSiteTopology Y'') (smallEtaleBaseChange f'') q).map
        ((smallEtalePullbackComp g₁' g₂').inv.app G)))
    (Opposite.op ((smallEtaleBaseChange g₁).obj ((smallEtaleBaseChange g₂).obj V))))
    (relHBaseChange h₁ q ((smallEtalePullback g₂').obj G) ((smallEtaleBaseChange g₂).obj V)
      (relHBaseChange h₂ q G V x))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at nat1
  erw [← nat1]
  have nat2 := ConcreteCategory.congr_hom
    ((toSheafify (smallEtaleSiteTopology X'') (relHPre f'' q ((smallEtalePullback (g₁' ≫ g₂')).obj G))).naturality
      ((bcComp g₁ g₂).hom.app V).op)
    ((relH (smallEtaleSiteTopology Y'') (smallEtaleBaseChange f'') q).map
        ((smallEtalePullbackComp g₁' g₂').inv.app G) |>.app _
      (relHBaseChange h₁ q ((smallEtalePullback g₂').obj G) ((smallEtaleBaseChange g₂).obj V)
        (relHBaseChange h₂ q G V x)))
  simp only [ConcreteCategory.comp_apply] at nat2
  erw [pushComp_hom_app, ← nat2, relHBaseChange_paste h₂ h₁ q G V x]
  rfl

section AbsAdj
variable {C D E : Type*}
  [Category C]
  [Category D]
  [Category E]

end AbsAdj

end WeilConjectures.Etale.RScri
end

end
