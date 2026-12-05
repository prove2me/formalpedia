-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.pair_compat_stage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:15.956308+00:00
-- url     : https://prove2.me/submissions/b997f474-add6-42fb-a96c-e2d1f8f7b182

import Mathlib
import Definitions.hex_bd.hex_79.Def_WeilConjectures_Etale_ProLimitGlue
import Theorems.hex_8d.hex_43.Thm_WeilConjectures_Etale_ProLim_isPullback_descStageAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.pair_compat_stage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}}
  {I : Type u}
  [SmallCategory I]
  [IsCofiltered I]
  {E : I ⥤ Y.Etale}

section Pair

variable {i : I} {V : (E.obj i).left.Etale} {kα kβ : I} {aα : kα ⟶ i} {aβ : kβ ⟶ i}
  {Vα : (E.obj kα).left.Etale} {Vβ : (E.obj kβ).left.Etale}
  (dα : DescHom aα Vα V) (dβ : DescHom aβ Vβ V) (l₁ : Over i)
  (bα : l₁.left ⟶ kα) (hα : bα ≫ aα = l₁.hom) (bβ : l₁.left ⟶ kβ) (hβ : bβ ≫ aβ = l₁.hom)

section Compat

variable (r : Over l₁.left) (f : r ⟶ Over.mk (𝟙 l₁.left)) {l₂ : Over i} (v : l₂ ⟶ l₁)
  (cr : l₂.left ⟶ r.left) (hcr : cr ≫ r.hom = v.left)

include hcr in

/-- Compatible stage maps factor through the fibre product of descended stages -/
theorem _root_.solution {Z : Y.Etale}
    (z₁ : Z ⟶ stageObj kα Vα (Over.mk (v.left ≫ bα)))
    (z₂ : Z ⟶ stageObj kβ Vβ (Over.mk (v.left ≫ bβ)))
    (hz : z₁ ≫ descStageAt dα l₂ (v.left ≫ bα) (at_cond_trans v bα hα) =
      z₂ ≫ descStageAt dβ l₂ (v.left ≫ bβ) (at_cond_trans v bβ hβ)) :
    ∃ ζ : Z ⟶ stageObj l₁.left (pairW dα dβ l₁ bα hα bβ hβ) r,
      ζ ≫ stageHom _ _ f ≫ pairDα dα dβ l₁ bα hα bβ hβ = z₁ ≫ transα l₁ bα v ∧
      ζ ≫ stageHom _ _ f ≫ pairDβ dα dβ l₁ bα hα bβ hβ = z₂ ≫ transβ l₁ bβ v := by

  set σα := (descStageAt dα l₁ bα hα).left
  set σβ := (descStageAt dβ l₁ bβ hβ).left
  have hz' : z₁.left ≫ (descStageAt dα l₂ (v.left ≫ bα) (at_cond_trans v bα hα)).left =
      z₂.left ≫ (descStageAt dβ l₂ (v.left ≫ bβ) (at_cond_trans v bβ hβ)).left :=
    congrArg (fun φ ↦ φ.left) hz
  have wα := (isPullback_descStageAt dα v bα hα).w
  have wβ := (isPullback_descStageAt dβ v bβ hβ).w
  have key1 : (z₁.left ≫ (transα l₁ bα v).left) ≫ σα = (z₂.left ≫ (transβ l₁ bβ v).left) ≫ σβ := by
    rw [Category.assoc, Category.assoc]
    refine ((congrArg (z₁.left ≫ ·) wα).trans ?_).trans (congrArg (z₂.left ≫ ·) wβ).symm
    rw [← Category.assoc, ← Category.assoc, hz']
  let lift1 : Z.left ⟶ pairS dα dβ l₁ bα hα bβ hβ := pullback.lift _ _ key1

  have sndα : (transα l₁ bα v).left ≫ pullback.snd Vα.hom ((Ed E).map (Over.mk bα).hom) =
      pullback.snd Vα.hom ((Ed E).map (Over.mk (v.left ≫ bα)).hom) ≫ (Ed E).map v.left :=
    pbDiagram_map_snd Vα.hom (EdOver kα) (fun m ↦ (Ed E).map m.hom) (EdOver_w kα)
      (Over.homMk v.left rfl : Over.mk (v.left ≫ bα) ⟶ Over.mk bα)
  have sndβ : (transβ l₁ bβ v).left ≫ pullback.snd Vβ.hom ((Ed E).map (Over.mk bβ).hom) =
      pullback.snd Vβ.hom ((Ed E).map (Over.mk (v.left ≫ bβ)).hom) ≫ (Ed E).map v.left :=
    pbDiagram_map_snd Vβ.hom (EdOver kβ) (fun m ↦ (Ed E).map m.hom) (EdOver_w kβ)
      (Over.homMk v.left rfl : Over.mk (v.left ≫ bβ) ⟶ Over.mk bβ)
  have hsnd : z₁.left ≫ pullback.snd Vα.hom ((Ed E).map (Over.mk (v.left ≫ bα)).hom) =
      z₂.left ≫ pullback.snd Vβ.hom ((Ed E).map (Over.mk (v.left ≫ bβ)).hom) := by
    rw [← descStageAt_left_snd dα l₂ (v.left ≫ bα) (at_cond_trans v bα hα),
      ← descStageAt_left_snd dβ l₂ (v.left ≫ bβ) (at_cond_trans v bβ hβ), ← Category.assoc,
      hz', Category.assoc]
  have hcomp : (Ed E).map cr ≫ (Ed E).map r.hom = (Ed E).map v.left := by
    rw [← Functor.map_comp, hcr]
  have key2 : lift1 ≫ (pairW dα dβ l₁ bα hα bβ hβ).hom =
      (z₁.left ≫ pullback.snd Vα.hom ((Ed E).map (Over.mk (v.left ≫ bα)).hom) ≫ (Ed E).map cr) ≫
        (Ed E).map r.hom := by
    change lift1 ≫ pullback.fst _ _ ≫ _ = _
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, sndα, Category.assoc, Category.assoc,
      hcomp]
  let ζl : Z.left ⟶ (stageD l₁.left (pairW dα dβ l₁ bα hα bβ hβ)).obj r := pullback.lift _ _ key2
  have ζl_fst : ζl ≫ pullback.fst _ _ = lift1 := pullback.lift_fst _ _ _
  have ζl_snd : ζl ≫ pullback.snd _ _ =
      z₁.left ≫ pullback.snd Vα.hom ((Ed E).map (Over.mk (v.left ≫ bα)).hom) ≫ (Ed E).map cr :=
    pullback.lift_snd _ _ _
  have hw : ζl ≫ (stageObj l₁.left (pairW dα dβ l₁ bα hα bβ hβ) r).hom = Z.hom := by
    change ζl ≫ pullback.snd _ _ ≫ (E.obj r.left).hom = _
    rw [← Category.assoc, ζl_snd, Category.assoc, Category.assoc]
    have e1 : (Ed E).map cr ≫ (E.obj r.left).hom = (E.obj l₂.left).hom :=
      MorphismProperty.Over.w (E.map cr)
    rw [e1]
    exact MorphismProperty.Over.w z₁
  let ζ : Z ⟶ stageObj l₁.left (pairW dα dβ l₁ bα hα bβ hβ) r :=
    MorphismProperty.Over.homMk ζl hw trivial
  have hf : f.left = r.hom := (Over.w f).symm.trans (Category.comp_id _) |>.symm

  have mf_fst : (stageD l₁.left (pairW dα dβ l₁ bα hα bβ hβ)).map f ≫ pullback.fst _ _ =
      pullback.fst _ _ := pbDiagram_map_fst _ _ _ _ f
  have mf_snd : (stageD l₁.left (pairW dα dβ l₁ bα hα bβ hβ)).map f ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (Ed E).map f.left := pbDiagram_map_snd _ _ _ _ f
  have hc' : cr ≫ f.left ≫ 𝟙 (Over.mk (𝟙 l₁.left)).left = v.left := by
    rw [hf]; simp [hcr]
  refine ⟨ζ, ?_, ?_⟩
  · apply MorphismProperty.Over.Hom.ext
    change ζl ≫ (stageD _ _).map f ≫ (pairDα dα dβ l₁ bα hα bβ hβ).left = z₁.left ≫ (transα l₁ bα v).left
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, descStageGen_left_fst, ← Category.assoc ((stageD _ _).map f),
        mf_fst, ← Category.assoc, ζl_fst]
      change lift1 ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
      rw [← Category.assoc, pullback.lift_fst, Category.assoc]
    · rw [Category.assoc, Category.assoc, descStageGen_left_snd, ← Category.assoc ((stageD _ _).map f),
        mf_snd]
      refine ((congrArg (ζl ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans ?_
      rw [ζl_snd, Category.assoc z₁.left (transα l₁ bα v).left, sndα]
      simp only [Category.assoc]
      rw [← Functor.map_comp, ← Functor.map_comp, hc']
  · apply MorphismProperty.Over.Hom.ext
    change ζl ≫ (stageD _ _).map f ≫ (pairDβ dα dβ l₁ bα hα bβ hβ).left = z₂.left ≫ (transβ l₁ bβ v).left
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, descStageGen_left_fst, ← Category.assoc ((stageD _ _).map f),
        mf_fst, ← Category.assoc, ζl_fst]
      change lift1 ≫ pullback.snd _ _ ≫ pullback.fst _ _ = _
      rw [← Category.assoc, pullback.lift_snd, Category.assoc]
    · rw [Category.assoc, Category.assoc, descStageGen_left_snd, ← Category.assoc ((stageD _ _).map f),
        mf_snd]
      refine ((congrArg (ζl ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans ?_
      rw [ζl_snd, Category.assoc z₂.left (transβ l₁ bβ v).left, sndβ, ← Category.assoc z₂.left,
        ← hsnd]
      simp only [Category.assoc]
      rw [← Functor.map_comp, ← Functor.map_comp, hc']

end Compat

end Pair

section Glue

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left]
  [∀ i, QuasiSeparatedSpace (E.obj i).left]

variable {ι : Type u}
  [Finite ι]
  {i : I}
  {V : (E.obj i).left.Etale}
  [CompactSpace V.left]
  [QuasiSeparatedSpace V.left]
  {k : ι → I}
  {a : ∀ α, k α ⟶ i}
  {V' : ∀ α, (E.obj (k α)).left.Etale}
  [∀ α, CompactSpace (V' α).left]
  [∀ α, QuasiSeparatedSpace (V' α).left]

end Glue

end WeilConjectures.Etale.ProLim
end

end
