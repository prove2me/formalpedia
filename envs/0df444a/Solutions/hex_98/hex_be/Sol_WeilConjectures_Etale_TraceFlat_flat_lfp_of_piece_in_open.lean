-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.flat_lfp_of_piece_in_open
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:56.115968+00:00
-- url     : https://prove2.me/submissions/5ac9cf19-dd8c-4d1d-bc4d-9970af895549

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.flat_lfp_of_piece_in_open`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

set_option backward.isDefEq.respectTransparency.types false in

/-- Pieces of a base change lying in a flat open are flat -/
theorem _root_.solution {U P Y T D : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Y) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (v : T ⟶ Y) (i : D ⟶ pullback v p) [IsOpenImmersion i]
    (h : Set.range (i ≫ pullback.snd v p) ⊆ Set.range j) :
    Flat (i ≫ pullback.fst v p) ∧ LocallyOfFinitePresentation (i ≫ pullback.fst v p) := by
  let π₁ := pullback.fst v (j ≫ p)
  let π₂ := pullback.snd v (j ≫ p)
  let l := IsOpenImmersion.lift j (i ≫ pullback.snd v p) h
  have hl : l ≫ j = i ≫ pullback.snd v p := IsOpenImmersion.lift_fac _ _ _
  have hl' : (i ≫ pullback.fst v p) ≫ v = l ≫ (j ≫ p) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← hl, Category.assoc]
  let k := pullback.lift (i ≫ pullback.fst v p) l hl'
  let a : pullback v (j ≫ p) ⟶ pullback v p :=
    pullback.lift π₁ (π₂ ≫ j) (pullback.condition.trans (Category.assoc _ _ _).symm)
  have ha₁ : a ≫ pullback.fst v p = π₁ := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd v p = π₂ ≫ j := pullback.lift_snd _ _ _
  have outer : IsPullback (a ≫ pullback.fst v p) π₂ v (j ≫ p) :=
    ha₁.symm ▸ IsPullback.of_hasPullback v (j ≫ p)
  have inner := outer.of_right ha₂ (IsPullback.of_hasPullback v p)
  letI : IsOpenImmersion a := MorphismProperty.of_isPullback inner.flip inferInstance
  have hka : k ≫ a = i := by
    apply pullback.hom_ext
    · rw [Category.assoc, ha₁]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, ha₂, ← Category.assoc, pullback.lift_snd, hl]
  letI : IsOpenImmersion (k ≫ a) := hka.symm ▸ inferInstanceAs (IsOpenImmersion i)
  letI : IsOpenImmersion k := IsOpenImmersion.of_comp k a
  have hk : k ≫ π₁ = i ≫ pullback.fst v p := pullback.lift_fst _ _ _
  have hf := MorphismProperty.pullback_fst (P := @Flat) v (j ≫ p) inferInstance
  have hp := MorphismProperty.pullback_fst (P := @LocallyOfFinitePresentation)
    v (j ≫ p) inferInstance
  exact ⟨hk ▸ MorphismProperty.comp_mem @Flat k π₁ inferInstance hf,
    hk ▸ MorphismProperty.comp_mem @LocallyOfFinitePresentation k π₁ inferInstance hp⟩

end WeilConjectures.Etale.TraceFlat
end

end
