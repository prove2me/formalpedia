-- Prove2me | solution 1 for WeilConjectures.Etale.eq_of_eq_on_chart_contributions
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:44.708378+00:00
-- url     : https://prove2.me/submissions/7144b15a-7d60-439d-a69b-985f6db587ef

import Mathlib
import Definitions.hex_af.hex_9a.Def_WeilConjectures_PoincareDuality_ProperTopTrace
import Theorems.hex_26.hex_35.Thm_WeilConjectures_Etale_baseTrace_glue_at
import Theorems.hex_ee.hex_43.Thm_WeilConjectures_Etale_genArrow_comp
import Theorems.hex_3a.hex_22.Thm_WeilConjectures_Etale_genTransition_eq_genArrow

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.eq_of_eq_on_chart_contributions`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- Joint epimorphy of the chart contributions to $H^{2d}$ -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) [SmoothOfRelativeDimension d g]
    (ν : ℕ) {I : Type} {W' : I → Scheme.{0}} (ι' : ∀ i, W' i ⟶ X) [∀ i, IsOpenImmersion (ι' i)]
    (hcov : ∀ x : X, ∃ i, x ∈ Set.range (ι' i).base) {M : Ab.{1}}
    (α β : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj (const X (Lam.{0} ℓ ν)) ⟶ M)
    (h : ∀ i, (compactH (𝟙 X) (2 * d)).map (genTransition (𝟙 X) (ι' i) (Lam.{0} ℓ ν)) ≫
        (properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)) ≫ α =
      (compactH (𝟙 X) (2 * d)).map (genTransition (𝟙 X) (ι' i) (Lam.{0} ℓ ν)) ≫
        (properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)) ≫ β) :
    α = β := by
  classical
  have : SmoothOfRelativeDimension d (𝟙 X ≫ g) := by rw [Category.id_comp]; infer_instance
  let V : X.Etale := Scheme.Etale.mk (𝟙 X)
  have hterm : ∀ {Q : X.Etale} (f f' : Q ⟶ V), f = f' := by
    intro Q f f'
    apply (Scheme.Etale.forget X).map_injective
    ext
    have h1 : ((Scheme.Etale.forget X).map f).left ≫ 𝟙 X = Q.hom := Over.w ((Scheme.Etale.forget X).map f)
    have h2 : ((Scheme.Etale.forget X).map f').left ≫ 𝟙 X = Q.hom := Over.w ((Scheme.Etale.forget X).map f')
    exact (Category.comp_id _).symm.trans (h1.trans (h2.symm.trans (Category.comp_id _)))
  let toV : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ X) [IsOpenImmersion ι], Scheme.Etale.mk ι ⟶ V :=
    fun W ι _ => MorphismProperty.Over.homMk ι (Category.comp_id ι) trivial
  let αt : (compactH (𝟙 X) (2 * d)).obj (genSheaf V (ℓ ^ (ν + 1))) ⟶ M :=
    (properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)) ≫ α
  let βt : (compactH (𝟙 X) (2 * d)).obj (genSheaf V (ℓ ^ (ν + 1))) ⟶ M :=
    (properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)) ≫ β
  let B : ∀ ⦃W : Scheme.{0}⦄, (W ⟶ X) → Prop := fun W ι => ∃ i, ∃ c : W ⟶ W' i, c ≫ ι' i = ι
  let T : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ X) [IsOpenImmersion ι], B ι →
      ((compactH (𝟙 X) (2 * d)).obj (genSheaf (Scheme.Etale.mk ι) (ℓ ^ (ν + 1))) ⟶ M) :=
    fun W ι _ _ => (compactH (𝟙 X) (2 * d)).map (genArrow (toV ι) (ℓ ^ (ν + 1))) ≫ αt
  have hBs : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ X) (b : W' ⟶ W) [IsOpenImmersion ι] [IsOpenImmersion b],
      B ι → B (b ≫ ι) := by
    rintro W W'' ι b _ _ ⟨i, c, hc⟩
    exact ⟨i, b ≫ c, by rw [Category.assoc, hc]⟩
  have hT : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ X) [IsOpenImmersion ι] (hι : B ι) (b : W' ⟶ W)
      [IsOpenImmersion b], (compactH (𝟙 X) (2 * d)).map (genArrow (genTransitionSiteArrow ι b) (ℓ ^ (ν + 1))) ≫
        T ι hι = T (b ≫ ι) (hBs ι b hι) := by
    intro W W'' ι _ hι b _
    show (compactH (𝟙 X) (2 * d)).map (genArrow (genTransitionSiteArrow ι b) (ℓ ^ (ν + 1))) ≫
        (compactH (𝟙 X) (2 * d)).map (genArrow (toV ι) (ℓ ^ (ν + 1))) ≫ αt =
      (compactH (𝟙 X) (2 * d)).map (genArrow (toV (b ≫ ι)) (ℓ ^ (ν + 1))) ≫ αt
    rw [← Category.assoc, ← Functor.map_comp, ← genArrow_comp, hterm (genTransitionSiteArrow ι b ≫ toV ι)]
  have hBc : ∀ x : X, ∃ (W : Scheme.{0}) (ι : W ⟶ X), IsOpenImmersion ι ∧ B ι ∧ x ∈ Set.range ι.base := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨W' i, ι' i, inferInstance, ⟨i, 𝟙 _, Category.id_comp _⟩, hi⟩
  have hU := baseTrace_glue_at ℓ hℓ (𝟙 X) g hproj d ν B T hBs hT hBc V
  have hα : ∀ (Q : X.Etale) ⦃W : Scheme.{0}⦄ (ι : W ⟶ X) [IsOpenImmersion ι] (hι : B ι) (f : Q ⟶ V)
      (g' : Q ⟶ Scheme.Etale.mk ι),
      (compactH (𝟙 X) (2 * d)).map (genArrow f (ℓ ^ (ν + 1))) ≫ αt =
        (compactH (𝟙 X) (2 * d)).map (genArrow g' (ℓ ^ (ν + 1))) ≫ T ι hι := by
    intro Q W ι _ hι f g'
    show _ = (compactH (𝟙 X) (2 * d)).map (genArrow g' (ℓ ^ (ν + 1))) ≫
      (compactH (𝟙 X) (2 * d)).map (genArrow (toV ι) (ℓ ^ (ν + 1))) ≫ αt
    rw [← Category.assoc, ← Functor.map_comp, ← genArrow_comp, hterm (g' ≫ toV ι) f]
  have hβ : ∀ (Q : X.Etale) ⦃W : Scheme.{0}⦄ (ι : W ⟶ X) [IsOpenImmersion ι] (hι : B ι) (f : Q ⟶ V)
      (g' : Q ⟶ Scheme.Etale.mk ι),
      (compactH (𝟙 X) (2 * d)).map (genArrow f (ℓ ^ (ν + 1))) ≫ βt =
        (compactH (𝟙 X) (2 * d)).map (genArrow g' (ℓ ^ (ν + 1))) ≫ T ι hι := by
    intro Q W ι _ hι f g'
    rw [← hα Q ι hι f g']
    obtain ⟨i, c, hc⟩ := hι
    let e : Scheme.Etale.mk ι ⟶ Scheme.Etale.mk (ι' i ≫ 𝟙 X) :=
      MorphismProperty.Over.homMk c (by show c ≫ (ι' i ≫ 𝟙 X) = ι; rw [Category.comp_id, hc]) trivial
    have hf : f = (g' ≫ e) ≫ genTransitionSiteArrow (𝟙 X) (ι' i) := hterm _ _
    have hg : genTransition (𝟙 X) (ι' i) (Lam.{0} ℓ ν) =
        genArrow (genTransitionSiteArrow (𝟙 X) (ι' i)) (ℓ ^ (ν + 1)) :=
      genTransition_eq_genArrow (𝟙 X) (ι' i) (ℓ ^ (ν + 1))
    have hi := h i
    rw [hg] at hi
    rw [hf, genArrow_comp, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (fun φ => (compactH (𝟙 X) (2 * d)).map (genArrow (g' ≫ e) (ℓ ^ (ν + 1))) ≫ φ) hi.symm
  have hαβ : αt = βt := hU.unique (hα) (hβ)
  exact (cancel_epi ((properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)))).mp hαβ

end WeilConjectures.Etale
end

end
