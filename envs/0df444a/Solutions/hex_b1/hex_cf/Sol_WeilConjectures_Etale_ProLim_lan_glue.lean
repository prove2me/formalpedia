-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.lan_glue
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:53.376688+00:00
-- url     : https://prove2.me/submissions/4562cdb9-99e5-4339-8c46-521c8aa4a967

import Mathlib
import Definitions.hex_5f.hex_ca.Def_WeilConjectures_Etale_ProLimitCoverHeavy
import Theorems.hex_71.hex_58.Thm_WeilConjectures_Etale_ProLim_exists_common_stage
import Theorems.hex_e5.hex_dd.Thm_WeilConjectures_Etale_ProLim_exists_stage_surjective
import Theorems.hex_7f.hex_61.Thm_WeilConjectures_Etale_ProLim_pair_compat_stage

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.lan_glue`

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

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)}

section Pair

variable {i : I}
  {V : (E.obj i).left.Etale}
  {kα kβ : I}
  (l₁ : Over i)
  (bα : l₁.left ⟶ kα)
  (bβ : l₁.left ⟶ kβ)

section Compat

variable (r : Over l₁.left) (f : r ⟶ Over.mk (𝟙 l₁.left)) {l₂ : Over i} (v : l₂ ⟶ l₁)
  (cr : l₂.left ⟶ r.left) (hcr : cr ≫ r.hom = v.left)

end Compat

end Pair

section Glue

variable (hc : IsLimit c) (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

variable (F : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})
  {ι : Type u} [Finite ι] {i : I} {V : (E.obj i).left.Etale} [CompactSpace V.left]
  [QuasiSeparatedSpace V.left] {k : ι → I} {a : ∀ α, k α ⟶ i}
  {V' : ∀ α, (E.obj (k α)).left.Etale} [∀ α, CompactSpace (V' α).left]
  [∀ α, QuasiSeparatedSpace (V' α).left] (d : ∀ α, DescHom (a α) (V' α) V)

include hc hp in

/-- Gluing sections of the left Kan extension along a finite descended cover -/
theorem _root_.solution (hsurj : ∀ x, ∃ α, x ∈ Set.range (descLim (c := c) (d α)).left)
    (t : ∀ α, ToType ((lanP p F).obj (op (limObj (c := c) (k α) (V' α)))))
    (hcomp : ∀ (m : I) (W : (E.obj m).left.Etale) [CompactSpace W.left]
      [QuasiSeparatedSpace W.left] (α β : ι) (bα : m ⟶ k α) (bβ : m ⟶ k β)
      (eα : DescHom bα W (V' α)) (eβ : DescHom bβ W (V' β)),
      descLim (c := c) ((d α).comp eα) = descLim (c := c) ((d β).comp eβ) →
        (lanP p F).map (descLim (c := c) eα).op (t α) =
          (lanP p F).map (descLim (c := c) eβ).op (t β)) :
    ∃ s : ToType ((lanP p F).obj (op (limObj (c := c) i V))),
      ∀ α, (lanP p F).map (descLim (c := c) (d α)).op s = t α := by
  have hmap {A B C : Y.Etale} (f : A ⟶ B) (g : B ⟶ C) (x : ToType (F.obj.obj (op C))) :
      F.obj.map (f ≫ g).op x = F.obj.map f.op (F.obj.map g.op x) := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

  choose L τ hτ using fun α ↦ Concrete.colimit_exists_rep (stageF p hp (k α) (V' α) F.obj)
    ((lanObjIso hc p hp (k α) (V' α) F.obj).hom (t α))
  obtain ⟨m, b, b', hb'⟩ := exists_common_stage (fun α ↦ (L α).unop.left)
    (fun α ↦ (L α).unop.hom ≫ a α) (Over.mk (𝟙 i))
  let l₀ : Over i := Over.mk (b ≫ (Over.mk (𝟙 i)).hom)
  have h₀ (α : ι) : (b' α ≫ (L α).unop.hom) ≫ a α = l₀.hom := by
    rw [Category.assoc]; exact hb' α
  obtain ⟨l₁, g, hsurj₁⟩ := exists_stage_surjective hc d (l₀ := l₀)
    (fun α ↦ b' α ≫ (L α).unop.hom) h₀ hsurj
  let b₁ (α : ι) : l₁.left ⟶ k α := g.left ≫ b' α ≫ (L α).unop.hom
  have h₁ (α : ι) : b₁ α ≫ a α = l₁.hom := at_cond_trans g _ (h₀ α)
  let u₁ (α : ι) : Over.mk (b₁ α) ⟶ (L α).unop :=
    Over.homMk (g.left ≫ b' α) (by simp [b₁])
  let τ₁ (α : ι) := F.obj.map (stageHom (k α) (V' α) (u₁ α)).op (τ α)
  have ht₁ (α : ι) : (lanObjIso hc p hp (k α) (V' α) F.obj).hom (t α) =
      colimit.ι (stageF p hp (k α) (V' α) F.obj) (op (Over.mk (b₁ α))) (τ₁ α) := by
    rw [← hτ α, ← colimit.w (stageF p hp (k α) (V' α) F.obj) (u₁ α).op]
    rfl

  have hpair (q : ι × ι) : ∃ (r : Over l₁.left) (f : r ⟶ Over.mk (𝟙 l₁.left)),
      F.obj.map (stageHom _ (pairW (d q.1) (d q.2) l₁ (b₁ q.1) (h₁ q.1) (b₁ q.2) (h₁ q.2)) f).op
        (F.obj.map (pairDα (d q.1) (d q.2) l₁ (b₁ q.1) (h₁ q.1) (b₁ q.2) (h₁ q.2)).op (τ₁ q.1)) =
      F.obj.map (stageHom _ (pairW (d q.1) (d q.2) l₁ (b₁ q.1) (h₁ q.1) (b₁ q.2) (h₁ q.2)) f).op
        (F.obj.map (pairDβ (d q.1) (d q.2) l₁ (b₁ q.1) (h₁ q.1) (b₁ q.2) (h₁ q.2)).op (τ₁ q.2)) := by
    obtain ⟨α, β⟩ := q
    have hc' := hcomp l₁.left (pairW (d α) (d β) l₁ (b₁ α) (h₁ α) (b₁ β) (h₁ β)) α β (b₁ α) (b₁ β)
      (pairEα (d α) (d β) l₁ (b₁ α) (h₁ α) (b₁ β) (h₁ β))
      (pairEβ (d α) (d β) l₁ (b₁ α) (h₁ α) (b₁ β) (h₁ β))
      (pair_comm (d α) (d β) l₁ (b₁ α) (h₁ α) (b₁ β) (h₁ β))
    have eα := congrArg (fun φ ↦ φ (τ₁ α)) (ι_lanObjIso_inv_mapGen hc p hp
      (pairEα (d α) (d β) l₁ (b₁ α) (h₁ α) (b₁ β) (h₁ β)) (Over.mk (𝟙 l₁.left)) (Over.mk (b₁ α))
      (𝟙 _) rfl F.obj)
    have eβ := congrArg (fun φ ↦ φ (τ₁ β)) (ι_lanObjIso_inv_mapGen hc p hp
      (pairEβ (d α) (d β) l₁ (b₁ α) (h₁ α) (b₁ β) (h₁ β)) (Over.mk (𝟙 l₁.left)) (Over.mk (b₁ β))
      (𝟙 _) rfl F.obj)
    simp only [ConcreteCategory.comp_apply] at eα eβ
    rw [← ht₁, Iso.hom_inv_id_apply] at eα eβ
    have h3 := congrArg (lanObjIso hc p hp _ _ F.obj).hom ((eα.symm.trans hc').trans eβ)
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at h3
    obtain ⟨r', f₁, f₂, hf⟩ := (Concrete.colimit_rep_eq_iff_exists _ _ _).1 h3
    have hff : f₁ = f₂ := by
      apply Quiver.Hom.unop_inj
      ext
      have w₁ := Over.w f₁.unop
      have w₂ := Over.w f₂.unop
      simp only [Over.mk_hom] at w₁ w₂
      simpa using w₁.trans w₂.symm
    subst hff
    exact ⟨r'.unop, f₁.unop, hf⟩
  choose R Fm hR using hpair
  obtain ⟨m₂, c₀, c', hc'⟩ := exists_common_stage (i := l₁.left) (fun q : ι × ι ↦ (R q).left)
    (fun q ↦ (R q).hom) (Over.mk (𝟙 l₁.left))
  let l₂ : Over i := Over.mk (c₀ ≫ l₁.hom)
  let v : l₂ ⟶ l₁ := Over.homMk c₀ rfl
  have hcr (q : ι × ι) : c' q ≫ (R q).hom = v.left := by
    have := hc' q
    erw [Category.comp_id] at this
    exact this
  have hsurj₂ := surjective_of_le d v b₁ h₁ hsurj₁
  let τ₂ (α : ι) := F.obj.map (transα l₁ (b₁ α) v).op (τ₁ α)
  have hcov := (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun α ↦ descStageAt (d α) l₂
    (v.left ≫ b₁ α) (at_cond_trans v (b₁ α) (h₁ α)))).2
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (hsurj₂ x))
  obtain ⟨s₂, hs₂⟩ := sheaf_glue_of_ofArrows F _ hcov τ₂ (fun α β Z z₁ z₂ hz ↦ by
    obtain ⟨ζ, e1, e2⟩ := pair_compat_stage (d α) (d β) l₁ (b₁ α) (h₁ α) (b₁ β) (h₁ β) (R (α, β))
      (Fm (α, β)) v (c' (α, β)) (hcr _) z₁ z₂ hz
    change F.obj.map z₁.op (F.obj.map (transα l₁ (b₁ α) v).op (τ₁ α)) =
      F.obj.map z₂.op (F.obj.map (transβ l₁ (b₁ β) v).op (τ₁ β))
    calc F.obj.map z₁.op (F.obj.map (transα l₁ (b₁ α) v).op (τ₁ α))
        = F.obj.map (z₁ ≫ transα l₁ (b₁ α) v).op (τ₁ α) := (hmap _ _ _).symm
      _ = F.obj.map (ζ ≫ stageHom _ _ (Fm (α, β)) ≫
            pairDα (d α) (d β) l₁ (b₁ α) (h₁ α) (b₁ β) (h₁ β)).op (τ₁ α) := by rw [e1]
      _ = F.obj.map ζ.op (F.obj.map (stageHom _ _ (Fm (α, β))).op
            (F.obj.map (pairDα (d α) (d β) l₁ (b₁ α) (h₁ α) (b₁ β) (h₁ β)).op (τ₁ α))) := by
          rw [hmap, hmap]
      _ = F.obj.map ζ.op (F.obj.map (stageHom _ _ (Fm (α, β))).op
            (F.obj.map (pairDβ (d α) (d β) l₁ (b₁ α) (h₁ α) (b₁ β) (h₁ β)).op (τ₁ β))) := by
          rw [hR (α, β)]
      _ = F.obj.map (ζ ≫ stageHom _ _ (Fm (α, β)) ≫
            pairDβ (d α) (d β) l₁ (b₁ α) (h₁ α) (b₁ β) (h₁ β)).op (τ₁ β) := by rw [hmap, hmap]
      _ = F.obj.map (z₂ ≫ transβ l₁ (b₁ β) v).op (τ₁ β) := by rw [e2]
      _ = _ := hmap _ _ _)
  refine ⟨(lanObjIso hc p hp i V F.obj).inv (colimit.ι (stageF p hp i V F.obj) (op l₂) s₂),
    fun α ↦ ?_⟩
  have e := congrArg (fun φ ↦ φ s₂) (ι_lanObjIso_inv_mapGen hc p hp (d α)
    (Over.mk (v.left ≫ b₁ α)) l₂ (𝟙 _) (at_cond l₂ (v.left ≫ b₁ α)
      (at_cond_trans v (b₁ α) (h₁ α))) F.obj)
  simp only [ConcreteCategory.comp_apply] at e
  refine e.trans ?_
  have e2 : F.obj.map (descStageGen (d α) (Over.mk (v.left ≫ b₁ α)) l₂ (𝟙 _)
      (at_cond l₂ (v.left ≫ b₁ α) (at_cond_trans v (b₁ α) (h₁ α)))).op s₂ = τ₂ α := hs₂ α
  erw [e2]
  have e3 : colimit.ι (stageF p hp (k α) (V' α) F.obj) (op (Over.mk (v.left ≫ b₁ α))) (τ₂ α) =
      colimit.ι (stageF p hp (k α) (V' α) F.obj) (op (Over.mk (b₁ α))) (τ₁ α) := by
    rw [← colimit.w (stageF p hp (k α) (V' α) F.obj)
      (Over.homMk v.left rfl : Over.mk (v.left ≫ b₁ α) ⟶ Over.mk (b₁ α)).op]
    rfl
  erw [e3]
  rw [← ht₁, Iso.hom_inv_id_apply]

end Glue

end WeilConjectures.Etale.ProLim
end

end
