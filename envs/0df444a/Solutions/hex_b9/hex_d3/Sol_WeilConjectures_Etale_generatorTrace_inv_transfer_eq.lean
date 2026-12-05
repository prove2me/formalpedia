-- Prove2me | solution 1 for WeilConjectures.Etale.generatorTrace_inv_transfer_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:59:47.68342+00:00
-- url     : https://prove2.me/submissions/c41b81c7-7349-4fb1-a3bf-044484aa5383

import Mathlib
import Theorems.hex_d0.hex_40.Thm_WeilConjectures_PoincareDuality_TraceFK_etaleAug_comp
import Theorems.hex_81.hex_d1.Thm_WeilConjectures_Etale_exists_etale_generatorTrace_isIso
import Theorems.hex_9b.hex_23.Thm_WeilConjectures_Etale_shriekCompIso_assoc

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.generatorTrace_inv_transfer_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private lemma v8_genTransition_comp {X W V U : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b]
    (c : X ⟶ W) [Etale c] (A : Ab.{1}) :
    genTransition (b ≫ a) c A ≫ genTransition a b A =
      eqToHom (by rw [shriek_congr_fun (Category.assoc c b a).symm]) ≫ genTransition a (c ≫ b) A := by
  unfold genTransition
  have hn := (shriekCompIso b a).hom.naturality (etaleAug c A)
  have hs := shriekCompIso_assoc c b a (const X A)
  have he := etaleAug_comp c b A
  unfold genTransition at he
  simp only [Category.assoc] at he
  simp only [Category.assoc]
  rw [reassoc_of% hn, reassoc_of% hs]
  rw [← Functor.map_comp, ← Functor.map_comp, he]

private lemma v8_tr_congr {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (n ℓ : ℕ) [Fact ℓ.Prime]
    (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j n).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    {X : Scheme.{0}} (e₁ e₂ : X ⟶ U) [Etale e₁] [Etale e₂] (h : e₁ = e₂) (ν : ℕ)
    (h' : (shriek e₁).obj (const X (Lam.{0} ℓ ν)) = (shriek e₂).obj (const X (Lam.{0} ℓ ν))) :
    (compactH j n).map (eqToHom h') ≫ tr e₂ ν = tr e₁ ν := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]

private lemma v8_step {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (n ℓ : ℕ) [Fact ℓ.Prime]
    (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j n).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    (htrans : ∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (ν : ℕ),
      (compactH j n).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b ≫ a) ν)
    {X W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (c : X ⟶ W) [Etale c] (ν : ℕ)
    [IsIso (tr (b ≫ a) ν)] [IsIso (tr ((c ≫ b) ≫ a) ν)] :
    inv (tr (b ≫ a) ν) ≫ (compactH j n).map (genTransition a b (Lam.{0} ℓ ν)) =
      inv (tr ((c ≫ b) ≫ a) ν) ≫ (compactH j n).map (genTransition a (c ≫ b) (Lam.{0} ℓ ν)) := by
  have h' : (shriek (c ≫ b ≫ a)).obj (const X (Lam.{0} ℓ ν)) =
      (shriek ((c ≫ b) ≫ a)).obj (const X (Lam.{0} ℓ ν)) := by
    rw [shriek_congr_fun (Category.assoc c b a).symm]
  have hT : (compactH j n).map (eqToHom h'.symm) ≫ (compactH j n).map
      (genTransition (b ≫ a) c (Lam.{0} ℓ ν)) ≫ tr (b ≫ a) ν = tr ((c ≫ b) ≫ a) ν := by
    rw [htrans (b ≫ a) c ν]
    exact v8_tr_congr j n ℓ tr _ _ (Category.assoc c b a).symm.symm ν h'.symm
  have hC := v8_genTransition_comp a b c (Lam.{0} ℓ ν)
  rw [← cancel_epi (tr ((c ≫ b) ≫ a) ν), IsIso.hom_inv_id_assoc, ← hT]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp]
  rw [hC, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private lemma v8_congr {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (n ℓ : ℕ) [Fact ℓ.Prime]
    (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j n).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    {X V : Scheme.{0}} (a : V ⟶ U) [Etale a] (e₁ e₂ : X ⟶ V) [Etale e₁] [Etale e₂] (h : e₁ = e₂) (ν : ℕ)
    [IsIso (tr (e₁ ≫ a) ν)] [IsIso (tr (e₂ ≫ a) ν)] :
    inv (tr (e₁ ≫ a) ν) ≫ (compactH j n).map (genTransition a e₁ (Lam.{0} ℓ ν)) =
      inv (tr (e₂ ≫ a) ν) ≫ (compactH j n).map (genTransition a e₂ (Lam.{0} ℓ ν)) := by
  subst h
  rfl

private lemma v8_isIso_congr {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (n ℓ : ℕ) [Fact ℓ.Prime]
    (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j n).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    {X : Scheme.{0}} (e₁ e₂ : X ⟶ U) [Etale e₁] [Etale e₂] (h : e₁ = e₂) (ν : ℕ)
    (hi : IsIso (tr e₁ ν)) : IsIso (tr e₂ ν) := by
  subst h
  exact hi

/-- The inverse traces of two overlapping étale neighbourhoods give the same class -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) (hd : 1 ≤ d) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hp : LocallyProjective K p) [SmoothOfRelativeDimension d (j ≫ p)]
    (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    (htrans : ∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (ν : ℕ),
      (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b ≫ a) ν)
    (hchart : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ),
      tr ι ν = chartBaseTrace ℓ hℓ d j p hp ι D ν)
    {V V₁ V₂ : Scheme.{0}} (a : V ⟶ U) [Etale a] (b₁ : V₁ ⟶ V) [Etale b₁] (b₂ : V₂ ⟶ V) [Etale b₂]
    (y₁ : V₁) (y₂ : V₂) (hy : b₁ y₁ = b₂ y₂) (ν : ℕ) [IsIso (tr (b₁ ≫ a) ν)] [IsIso (tr (b₂ ≫ a) ν)] :
    inv (tr (b₁ ≫ a) ν) ≫ (compactH j (2 * d)).map (genTransition a b₁ (Lam.{0} ℓ ν)) =
      inv (tr (b₂ ≫ a) ν) ≫ (compactH j (2 * d)).map (genTransition a b₂ (Lam.{0} ℓ ν)) := by

  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback y₁ y₂ hy
  let 𝒰 := (pullback b₁ b₂).affineCover
  obtain ⟨z', -⟩ := 𝒰.covers z
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := ↥(𝒰.X (𝒰.idx z)))).exists_closed_singleton ⟨z', trivial⟩
  let ι := 𝒰.f (𝒰.idx z)
  obtain ⟨W, w, _, -, -, hw⟩ := exists_etale_generatorTrace_isIso ℓ hℓ d hd j p hp tr htrans hchart
    (ι ≫ pullback.fst b₁ b₂ ≫ b₁ ≫ a) x hx
  let c₁ := w ≫ ι ≫ pullback.fst b₁ b₂
  let c₂ := w ≫ ι ≫ pullback.snd b₁ b₂
  have hc : c₁ ≫ b₁ = c₂ ≫ b₂ := by
    simp only [c₁, c₂, Category.assoc, pullback.condition]
  haveI h₁ : IsIso (tr ((c₁ ≫ b₁) ≫ a) ν) :=
    v8_isIso_congr j (2 * d) ℓ tr _ _ (by simp only [c₁, Category.assoc]) ν (hw ν)
  haveI h₂ : IsIso (tr ((c₂ ≫ b₂) ≫ a) ν) :=
    v8_isIso_congr j (2 * d) ℓ tr _ _ (by simp only [c₂, Category.assoc]; rw [← pullback.condition_assoc]) ν (hw ν)
  rw [v8_step j (2 * d) ℓ tr htrans a b₁ c₁ ν, v8_step j (2 * d) ℓ tr htrans a b₂ c₂ ν]
  exact v8_congr j (2 * d) ℓ tr a _ _ hc ν

end WeilConjectures.Etale
end

end
