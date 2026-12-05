-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.isPullback_descStageAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T15:01:29.808664+00:00
-- url     : https://prove2.me/submissions/b7ff3fb4-2365-49ec-8050-3b75314d0169

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_1f.hex_3e.Def_WeilConjectures_Etale_ProEtaleLimitMorphisms
import Definitions.hex_46.hex_c1.Def_WeilConjectures_Etale_ProLimitStageMaps
import Definitions.hex_04.hex_30.Def_WeilConjectures_Etale_PullbackLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.isPullback_descStageAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)

variable {k j : I} {a : k ⟶ j} {V' : (E.obj k).left.Etale} {V : (E.obj j).left.Etale}
  (d : DescHom a V' V)

section Gen

variable (l : Over k) (l' : Over j) (t : l.left ⟶ l'.left) (ht : t ≫ l'.hom = l.hom ≫ a)

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  [CompactSpace V.left] [QuasiSeparatedSpace V.left]
  [CompactSpace V'.left] [QuasiSeparatedSpace V'.left]
  (F : (Y.Etale)ᵒᵖ ⥤ Ab.{u + 1})

end Gen

section At

variable (l' : Over j) (b' : l'.left ⟶ k) (h : b' ≫ a = l'.hom)

variable {l'₁ l'₂ : Over j} (g : l'₁ ⟶ l'₂) (b'₂ : l'₂.left ⟶ k) (h₂ : b'₂ ≫ a = l'₂.hom)

include h₂ in

/-- Transition squares between stage maps of descended morphisms are cartesian -/
theorem _root_.solution :
    IsPullback ((stageD k V').map (Over.homMk g.left rfl : Over.mk (g.left ≫ b'₂) ⟶ Over.mk b'₂))
      (descStageAt d l'₁ (g.left ≫ b'₂) (at_cond_trans g b'₂ h₂)).left
      (descStageAt d l'₂ b'₂ h₂).left ((stageD j V).map g) := by
  have h' := at_cond_trans g b'₂ h₂
  have e₁ := descStageAt_left_snd d l'₁ (g.left ≫ b'₂) h'
  have e₀ := descStageAt_left_snd d l'₂ b'₂ h₂
  have hsq : (stageD k V').map (Over.homMk g.left rfl : Over.mk (g.left ≫ b'₂) ⟶ Over.mk b'₂) ≫
        (descStageAt d l'₂ b'₂ h₂).left =
      (descStageAt d l'₁ (g.left ≫ b'₂) h').left ≫ (stageD j V).map g := by
    apply pullback.hom_ext
    · rw [Category.assoc, descStageGen_left_fst, Category.assoc, pbDiagram_map_fst,
        descStageGen_left_fst, ← Category.assoc, pbDiagram_map_fst]
    · refine (Category.assoc _ _ _).trans ?_
      refine ((congrArg (_ ≫ ·) e₀).trans (pbDiagram_map_snd V'.hom (EdOver k)
        (fun m ↦ (Ed E).map m.hom) (EdOver_w k)
        (Over.homMk g.left rfl : Over.mk (g.left ≫ b'₂) ⟶ Over.mk b'₂))).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (pbDiagram_map_snd V.hom (EdOver j)
        (fun m ↦ (Ed E).map m.hom) (EdOver_w j) g).symm)
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ _) e₁.symm
  refine IsPullback.of_bot (v₂₁ := pullback.snd V.hom ((Ed E).map l'₁.hom))
    (v₂₂ := pullback.snd V.hom ((Ed E).map l'₂.hom)) (h₃₁ := (Ed E).map g.left) ?_ hsq
    (isPullback_stage_map j V g)
  have t := isPullback_stage_map k V'
    (Over.homMk g.left rfl : Over.mk (g.left ≫ b'₂) ⟶ Over.mk b'₂)
  rw [← e₁, ← e₀] at t
  exact t

end At

end WeilConjectures.Etale.ProLim
end

end
