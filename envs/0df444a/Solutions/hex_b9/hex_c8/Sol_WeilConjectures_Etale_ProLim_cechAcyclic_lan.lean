-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.cechAcyclic_lan
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T04:56:34.033149+00:00
-- url     : https://prove2.me/submissions/8b448e8d-cbd3-4e73-85cd-a112e06eb5fe

import Mathlib
import Definitions.hex_bd.hex_bf.Def_WeilConjectures_Etale_ProLimitCech

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.cechAcyclic_lan`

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
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)

section Colim

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left]
  [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (m : I)
  (N : (E.obj m).left.Etale)
  [CompactSpace N.left]
  [QuasiSeparatedSpace N.left]

end Colim

section Acyclic

open Cech

variable (m : I)

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

include hc hp in

/-- The left Kan extension of an injective sheaf to a limit is Čech-acyclic on descended families -/
theorem _root_.solution {W : (E.obj m).left.Etale} (𝒱 : Family.{u + 1} W) [Finite 𝒱.ι]
    (hW : qcqsProp _ W) (hV : ∀ i, qcqsProp _ (𝒱.V i))
    (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) [Injective G] :
    CechAcyclic 𝒱 ((smallEtaleBaseChange (c.π.app m)).op ⋙
      (smallEtaleBaseChange p).op.lan.obj G.obj) := by
  have hN : ∀ {n : ℕ} (σ : Fin (n + 1) → 𝒱.ι), qcqsProp _ (nerve 𝒱 σ) := fun σ ↦
    qcqs_widePullback _ _ _ hW fun _ ↦ hV _
  intro n x hx

  have hrep : ∀ σ : Fin (n + 1 + 1) → 𝒱.ι, ∃ (l : Over m)
      (y : ToType (G.obj.obj (op (stageObj m (nerve 𝒱 σ) l)))),
      (kappa p hp m G.obj l).app (op (nerve 𝒱 σ)) y = x σ := fun σ ↦ by
    obtain ⟨h₁, h₂⟩ := hN σ
    exact exists_kappa_eq hc p hp m G.obj _ (x σ)
  choose L y hy using hrep
  obtain ⟨l₀, hl₀⟩ := exists_lower_bound L
  let b : ∀ σ, l₀ ⟶ L σ := fun σ ↦ (hl₀ σ).some
  let r : Cochain 𝒱 ((stageFun m l₀).op ⋙ G.obj) (n + 1) := fun σ ↦
    G.obj.map (stageHom m (nerve 𝒱 σ) (b σ)).op (y σ)
  have hr : mapCochain 𝒱 (kappa p hp m G.obj l₀) (n + 1) r = x := funext fun σ ↦ by
    have := congrArg (fun φ ↦ φ.app (op (nerve 𝒱 σ)) (y σ)) (kappa_trans p hp m G.obj (b σ))
    exact this.trans (hy σ)

  have hdr : ∀ σ' : Fin (n + 1 + 2) → 𝒱.ι,
      (kappa p hp m G.obj l₀).app (op (nerve 𝒱 σ')) (dC 𝒱 _ (n + 1) r σ') = 0 := fun σ' ↦ by
    have := congrFun (dC_mapCochain 𝒱 (kappa p hp m G.obj l₀) (n + 1) r) σ'
    rw [hr, hx] at this
    exact this.symm
  have hkill : ∀ σ' : Fin (n + 1 + 2) → 𝒱.ι, ∃ (l : Over m) (b' : l ⟶ l₀),
      G.obj.map (stageHom m (nerve 𝒱 σ') b').op (dC 𝒱 _ (n + 1) r σ') = 0 := fun σ' ↦ by
    obtain ⟨h₁, h₂⟩ := hN σ'
    exact exists_stageHom_eq_zero hc p hp m G.obj _ l₀ _ (hdr σ')
  choose L' b' hb' using hkill
  obtain ⟨L₁, hL₁⟩ := exists_lower_bound fun σ' ↦ Over.mk (b' σ')
  let t : ∀ σ', L₁ ⟶ Over.mk (b' σ') := fun σ' ↦ (hL₁ σ').some
  let φ : (stageFun m l₀).op ⋙ G.obj ⟶ (stageFun m L₁.left).op ⋙ G.obj :=
    Functor.whiskerRight (NatTrans.op (stageTrans (E := E) m L₁.hom)) G.obj
  let r' := mapCochain 𝒱 φ (n + 1) r
  have hr' : dC 𝒱 _ (n + 1) r' = 0 := by
    rw [dC_mapCochain]
    funext σ'
    change G.obj.map (stageHom m (nerve 𝒱 σ') L₁.hom).op (dC 𝒱 _ (n + 1) r σ') = 0
    have hw : (t σ').left ≫ b' σ' = L₁.hom := Over.w (t σ')
    rw [← hw, stageHom_comp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    erw [hb' σ', map_zero]
  obtain ⟨z, hz⟩ := cechAcyclic_stage m L₁.left 𝒱 G n r' hr'
  refine ⟨mapCochain 𝒱 (kappa p hp m G.obj L₁.left) n z, ?_⟩
  rw [dC_mapCochain, hz, ← mapCochain_comp, kappa_trans, hr]

end Acyclic

end WeilConjectures.Etale.ProLim
end

end
