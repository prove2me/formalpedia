-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.IsFrame.of_cover
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:13:00.335153+00:00
-- url     : https://prove2.me/submissions/418aec8d-7a92-46c5-bd10-2e054cd5f2ae

import Mathlib
import Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.IsFrame.of_cover`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}}

section Local

variable {M₀ : Type u} [AddCommGroup M₀]

variable {L : SmallEtaleAbelianSheaf X} {W : X.Etale}

open IsFrame in

/-- Being a frame is local -/
theorem _root_.solution (f : M₀ →+ Γs L W) {ι : Type*} {Z : ι → X.Etale} (g : ∀ i, Z i ⟶ W)
    (hcov : ∀ w : W.left, ∃ i, w ∈ Set.range (g i).left) (hf : ∀ i, IsFrame (frRes f (g i))) :
    IsFrame f := by
  intro V a
  let p : ∀ i, pullback a (g i) ⟶ V := fun i ↦ pullback.fst a (g i)
  let q : ∀ i, pullback a (g i) ⟶ Z i := fun i ↦ pullback.snd a (g i)
  have hpq : ∀ i, p i ≫ a = q i ≫ g i := fun i ↦ pullback.condition
  have hcovV : ∀ v : V.left, ∃ i, v ∈ Set.range (p i).left := by
    intro v
    obtain ⟨i, z, hz⟩ := hcov (a.left v)
    obtain ⟨y, hy, -⟩ := exists_pt_pullback a (g i) v z hz.symm
    exact ⟨i, y, hy⟩

  have key : ∀ i (Y : X.Etale) (b : Y ⟶ Z i), Phi f (b ≫ g i) = Phi (frRes f (g i)) b :=
    fun i Y b ↦ funext fun c ↦ (Phi_frRes f (g i) b c).symm
  have hinj : ∀ i (Y : X.Etale) (b : Y ⟶ Z i), Function.Injective (Phi f (b ≫ g i)) :=
    fun i Y b ↦ by rw [key]; exact (hf i Y b).1
  have hres : ∀ i (c : LocallyConstant V.left M₀),
      L.obj.map (p i).op (Phi f a c) = Phi f (q i ≫ g i) (lcComap (p i) c) := by
    intro i c
    rw [← Phi_natural, hpq]
  constructor
  · intro c c' hcc'
    ext v
    obtain ⟨i, y, rfl⟩ := hcovV v
    have h := hinj i _ (q i) ((hres i c).symm.trans ((congrArg _ hcc').trans (hres i c')))
    exact DFunLike.congr_fun h y
  · intro σ
    have hsurj : ∀ i, ∃ c : LocallyConstant (pullback a (g i)).left M₀,
        Phi f (q i ≫ g i) c = L.obj.map (p i).op σ := fun i ↦ by
      rw [key]; exact (hf i _ (q i)).2 _
    choose c hc using hsurj
    have hval : ∀ i (Y : X.Etale) (b : Y ⟶ pullback a (g i)) (e : Y ⟶ W),
        e = b ≫ q i ≫ g i → Phi f e (lcComap b (c i)) = L.obj.map (b ≫ p i).op σ := by
      intro i Y b e he
      subst he
      rw [Phi_natural, hc, map_map]
    obtain ⟨c₀, hc₀⟩ := exists_lc_glue p hcovV c (by
      intro i i' Y b b' hbb'
      have he' : b ≫ q i ≫ g i = b' ≫ q i' ≫ g i' := by
        rw [← hpq, ← hpq, ← Category.assoc, hbb', Category.assoc]
      apply hinj i Y (b ≫ q i)
      rw [hval i Y b _ (Category.assoc _ _ _), hval i' Y b' _ ((Category.assoc _ _ _).trans he'),
        hbb'])
    refine ⟨c₀, eq_of_fam L p hcovV fun i ↦ ?_⟩
    rw [hres, hc₀, hc]

end Local

end WeilConjectures.TraceFormula.Finiteness
end

end
