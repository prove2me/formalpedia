-- Prove2me | solution 1 for WeilConjectures.Etale.exists_changeSecond_data
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:09.313846+00:00
-- url     : https://prove2.me/submissions/09f6f32d-8eca-4488-9d98-85cf32e66736

import Mathlib
import Definitions.hex_28.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKLerayCompactificationGraph
import Theorems.hex_03.hex_6b.Thm_WeilConjectures_Etale_locallyProjective_pullback_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_changeSecond_data`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Glue (isPullback_toImage_of_section locallyProjective_comp_closed locallyProjective_pullback_fst)
open WeilConjectures.PoincareDuality.TraceFK (lerayCompactificationGraph)

namespace WeilConjectures.Etale

private lemma lp_snd_comp {K : Type} [Field K] {A B C S : Scheme.{0}} (f : A ⟶ C) (g : C ⟶ S) (q : B ⟶ S)
    (hf : LocallyProjective K f) (hq : LocallyProjective K q) {Z : Scheme.{0}} (z : Z ⟶ pullback q (f ≫ g))
    [IsClosedImmersion z] :
    LocallyProjective K (z ≫ pullback.snd q (f ≫ g) ≫ f) := by
  have h := locallyProjective_comp_closed (z ≫ (pullbackSymmetry q (f ≫ g)).hom)
    (locallyProjective_pullback_comp f g q hf hq)
  simpa only [Category.assoc, pullbackSymmetry_hom_comp_fst_assoc] using h

set_option backward.isDefEq.respectTransparency.types false in

/-- Geometric data for changing the second model of a composite -/
theorem _root_.solution {K : Type} [Field K] {X Y S P Q Q' : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (k' : Y ⟶ Q') [IsOpenImmersion k'] (q' : Q' ⟶ S) [IsProper q']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [LocallyOfFiniteType (q' ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hq' : LocallyProjective K q')
    (hk : k ≫ q = k' ≫ q') (f : X ⟶ Y) (h : j ≫ p = (f ≫ k) ≫ q) :
    ∃ (W T A : Scheme.{0}) (uW : Y ⟶ W) (α : W ⟶ Q) (β : W ⟶ Q') (u : X ⟶ T) (a : T ⟶ P) (c : T ⟶ W)
      (t : A ⟶ T) (r₀ : A ⟶ Y) (i₀ : X ⟶ A),
      IsOpenImmersion uW ∧ IsProper α ∧ IsProper β ∧ LocallyProjective K α ∧ LocallyProjective K β ∧
      α ≫ q = β ≫ q' ∧ IsPullback uW (𝟙 Y) α k ∧ IsPullback uW (𝟙 Y) β k' ∧
      LocallyOfFiniteType (α ≫ q ≫ w) ∧
      IsOpenImmersion u ∧ IsProper a ∧ IsProper c ∧ LocallyProjective K a ∧ LocallyProjective K c ∧
      LocallyProjective K (c ≫ α) ∧ LocallyProjective K (c ≫ β) ∧ u ≫ a = j ∧ a ≫ p = (c ≫ α) ≫ q ∧
      IsPullback u (𝟙 X) a j ∧
      IsOpenImmersion t ∧ IsProper r₀ ∧ LocallyProjective K r₀ ∧ IsPullback t r₀ c uW ∧
      IsOpenImmersion i₀ ∧ i₀ ≫ t = u ∧ i₀ ≫ r₀ = f := by

  have hY : k ≫ q = (𝟙 Y ≫ k') ≫ q' := by rw [Category.id_comp, hk]
  let GY := lerayCompactificationGraph w k q k' q' (𝟙 Y) hq hq' hY
  let iY := pullback.lift k (𝟙 Y ≫ k') hY
  have hiY₂ : iY ≫ pullback.snd q q' = k' := (pullback.lift_snd _ _ _).trans (Category.id_comp k')
  have : IsImmersion iY := by
    have : IsImmersion (iY ≫ pullback.fst q q') := by rw [pullback.lift_fst]; infer_instance
    exact IsImmersion.of_comp iY (pullback.fst q q')
  have : IsProper (pullback.snd q q') := MorphismProperty.pullback_snd _ _ inferInstance
  have Hβ : IsPullback GY.u (𝟙 Y) GY.b k' := by
    change IsPullback iY.toImage (𝟙 Y) (iY.imageι ≫ pullback.snd q q') k'
    exact isPullback_toImage_of_section iY (pullback.snd q q') k' hiY₂
  have hαq : LocallyProjective K (GY.a ≫ q) := by
    change LocallyProjective K ((iY.imageι ≫ pullback.fst q q') ≫ q)
    have h₀ := locallyProjective_pullback_comp q (𝟙 S) q' hq hq'
    revert h₀
    generalize hg : q ≫ 𝟙 S = g
    rw [Category.comp_id] at hg
    subst hg
    intro h₀
    rw [Category.assoc]
    exact locallyProjective_comp_closed iY.imageι h₀
  have hαβ : GY.a ≫ q = GY.b ≫ q' := GY.overBase
  have : LocallyOfFiniteType ((GY.a ≫ q) ≫ w) := by rw [Category.assoc]; infer_instance

  have hT : j ≫ p = (f ≫ GY.u) ≫ GY.a ≫ q := by
    have hl := GY.left
    rw [h]
    simp only [Category.assoc]
    rw [reassoc_of% hl]
  let GT := lerayCompactificationGraph w j p GY.u (GY.a ≫ q) f hp hαq hT
  let iT := pullback.lift j (f ≫ GY.u) hT
  have : IsImmersion iT := by
    have : IsImmersion (iT ≫ pullback.fst p (GY.a ≫ q)) := by rw [pullback.lift_fst]; infer_instance
    exact IsImmersion.of_comp iT (pullback.fst p (GY.a ≫ q))
  have hcα : LocallyProjective K (GT.b ≫ GY.a) := by
    change LocallyProjective K ((iT.imageι ≫ pullback.snd p (GY.a ≫ q)) ≫ GY.a)
    rw [Category.assoc]
    exact lp_snd_comp GY.a q p GY.leftProjective hp iT.imageι
  have hcβ : LocallyProjective K (GT.b ≫ GY.b) := by
    change LocallyProjective K ((iT.imageι ≫ pullback.snd p (GY.a ≫ q)) ≫ GY.b)
    have h₁ : ∀ {Z : Scheme.{0}} (z : Z ⟶ pullback p (GY.b ≫ q')) [IsClosedImmersion z],
        LocallyProjective K (z ≫ pullback.snd p (GY.b ≫ q') ≫ GY.b) :=
      fun z _ ↦ lp_snd_comp GY.b q' p GY.rightProjective hp z
    rw [← hαβ] at h₁
    rw [Category.assoc]
    exact h₁ iT.imageι

  have : LocallyOfFiniteType (GY.u ≫ (GY.a ≫ q) ≫ w) := by infer_instance
  have hr₀ : LocallyProjective K (pullback.fst GY.u GT.b) :=
    locallyProjective_pullback_fst GY.u GT.b ((GY.a ≫ q) ≫ w) GT.rightProjective
  have hsq : f ≫ GY.u = GT.u ≫ GT.b := GT.right.symm
  let i₀ : X ⟶ pullback GY.u GT.b := pullback.lift f GT.u hsq
  have hi₀t : i₀ ≫ pullback.snd GY.u GT.b = GT.u := pullback.lift_snd _ _ _
  have : IsOpenImmersion (i₀ ≫ pullback.snd GY.u GT.b) := by rw [hi₀t]; infer_instance
  have : IsOpenImmersion i₀ := IsOpenImmersion.of_comp i₀ (pullback.snd GY.u GT.b)
  refine ⟨GY.T, GT.T, pullback GY.u GT.b, GY.u, GY.a, GY.b, GT.u, GT.a, GT.b, pullback.snd GY.u GT.b,
    pullback.fst GY.u GT.b, i₀, inferInstance, inferInstance, inferInstance, GY.leftProjective,
    GY.rightProjective, hαβ, GY.leftSquare, Hβ, by rw [← Category.assoc]; infer_instance, inferInstance,
    inferInstance, inferInstance, GT.leftProjective, GT.rightProjective, hcα, hcβ, GT.left,
    by rw [GT.overBase, Category.assoc], GT.leftSquare, inferInstance,
    MorphismProperty.pullback_fst _ _ inferInstance, hr₀, (IsPullback.of_hasPullback GY.u GT.b).flip,
    inferInstance, hi₀t, pullback.lift_fst _ _ _⟩

end WeilConjectures.Etale
end

end
