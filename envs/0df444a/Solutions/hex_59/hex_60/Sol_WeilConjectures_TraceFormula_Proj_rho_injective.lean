-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.rho_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:20.41816+00:00
-- url     : https://prove2.me/submissions/9da307a5-917f-4f26-acf3-122adacb77f8

import Mathlib
import Theorems.hex_41.hex_3e.Thm_WeilConjectures_TraceFormula_Proj_exists_limNbhd

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.rho_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section BcN

variable {X X' : Scheme.{u}} (g : X' ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

end BcN

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I] {E : I ⥤ Y.Etale}
  [∀ i, IsAffine (E.obj i).left] {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ c.pt)

variable (l : I) (W : (E.obj l).left.Etale) [IsAffine W.left]
  (lz : Spec (.of Ω) ⟶ (limObj (c := c) l W).left) (hlz : lz ≫ (limObj (c := c) l W).hom = s')

include hc hp in
/-- The map of strict henselizations along a limit is injective -/
theorem _root_.solution : Function.Injective (rho p s') := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨M, t, rfl⟩ := Concrete.colimit_exists_rep (shDiagram (s' ≫ p)) y
  have h1 := ConcreteCategory.congr_hom (ι_rho p s' M.unop) t
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  rw [h1, ← map_zero (colimit.ι (shDiagram s') (op ((bcN p s').obj M.unop))).hom] at hy
  obtain ⟨N, f, f', hf⟩ := (Concrete.colimit_rep_eq_iff_exists (shDiagram s') _ _).1 hy
  rw [map_zero] at hf

  obtain ⟨l, W, hW, lz, hlz, ⟨b₀⟩⟩ := exists_limNbhd hc s' N.unop
  let q : mkN (limObj (c := c) l W) lz hlz ⟶ (bcN p s').obj M.unop := b₀ ≫ f.unop
  have : ∀ {a b : I} (e : a ⟶ b), IsAffineHom (E.map e).left := fun _ ↦ inferInstance
  obtain ⟨j, g, hg⟩ := stage_exists_fac hc p hp l W M.unop.1 q.1
  have hgπ : stπ l W j ≫ g.left = q.1.left ≫ bcFst p s' M.unop := by
    have e := congrArg (fun m ↦ m.left ≫ pullback.fst M.unop.1.hom p) hg
    dsimp only at e
    rw [MorphismProperty.Comma.comp_left, Category.assoc, bc_map_fst, ← Category.assoc,
      canon_left_fst] at e
    exact e
  let gN : stageN p hp s' l W lz hlz j ⟶ M.unop := mkNHom g (by
    change (lz ≫ stπ l W j) ≫ g.left = M.unop.2.left
    rw [Category.assoc, hgπ, ← Category.assoc]
    erw [pt_comp q]
    exact bcNpt_fst p s' M.unop)
  let t' : Γ(M.unop.1.left, ⊤) := t
  have h0 : (stπ l W j).appTop (g.left.appTop t') = (0 : Γ((limObj (c := c) l W).left, ⊤)) := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hgπ, Scheme.Hom.comp_appTop,
      ConcreteCategory.comp_apply]
    change q.1.left.appTop _ = 0
    change (b₀.1 ≫ f.unop.1).left.appTop _ = 0
    rw [MorphismProperty.Comma.comp_left, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    erw [hf]
    exact map_zero _
  have := isAffine_stage l W
  obtain ⟨k, e, hk⟩ := exists_appTop_map_eq_zero_of_isAffine_of_isLimit (stageD l W)
    (stageCone (c := c) l W) (isLimitStage hc l W) j _ h0
  let eN : stageN p hp s' l W lz hlz k ⟶ stageN p hp s' l W lz hlz j := mkNHom (stageHom l W e) (by
    change (lz ≫ stπ l W k) ≫ (stageD l W).map e = lz ≫ stπ l W j
    rw [Category.assoc]
    exact congrArg (lz ≫ ·) ((stageCone (c := c) l W).w e))
  rw [← germ_eq gN, ← germ_eq eN]
  erw [hk]
  exact map_zero _

end WeilConjectures.TraceFormula.Proj
end

end
