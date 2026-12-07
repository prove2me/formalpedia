-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_changeTotal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:53.544154+00:00
-- url     : https://prove2.me/submissions/50235519-fe8a-4916-96e1-920b9128f768

import Mathlib
import Theorems.hex_69.hex_6a.Thm_WeilConjectures_Etale_lerayIndependentNatIso_eq_of_dominating
import Theorems.hex_06.hex_c8.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_eq_viaGraph_any
import Theorems.hex_03.hex_6b.Thm_WeilConjectures_Etale_locallyProjective_pullback_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_changeTotal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Glue (locallyProjective_comp_closed locallyProjective_pullback_fst)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayDominatedNatIso lerayIndependentNatIso LerayCompactificationGraph lerayProjectiveCompositionNatIso lerayCompactificationGraph)
open private WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id from Definitions.hex_37.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in
private theorem viaModel_eq {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hr : LocallyProjective K r)
    (G : LerayCompactificationGraph w j p k q (i ≫ r))
    (v : X ⟶ pullback G.b k) [IsOpenImmersion v] (h₁ : v ≫ pullback.fst G.b k = G.u)
    (h₂ : v ≫ pullback.snd G.b k = i ≫ r) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    [IsProper (pullback.snd G.b k)] [LocallyOfFiniteType (r ≫ (k ≫ (q ≫ w)))]
    [LocallyOfFiniteType (pullback.snd G.b k ≫ (k ≫ (q ≫ w)))]
    (hs : LocallyProjective K (pullback.snd G.b k)) :
    lerayCompositionViaModel w j p k q i r hr G v h₁ h₂ E hE =
      (lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).symm ≪≫
        (eqToIso (by rw [lerayShriekAb_congr' h₁, G.overBase])).symm ≪≫
        lerayThroughOpenIso (pullback.fst G.b k) (pullback.snd G.b k) G.b G.rightProjective k
          (IsPullback.of_hasPullback G.b k) v q E hE ≪≫
        (Functor.associator E (lerayShriekAb v (pullback.snd G.b k)) (lerayShriekAb k q)).symm ≪≫
        Functor.isoWhiskerRight (lerayIndependentNatIso (k ≫ (q ≫ w)) v (pullback.snd G.b k) i r hs hr h₂
          E hE) (lerayShriekAb k q) ≪≫
        Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q) :=
  rfl

private theorem graph_a_comp {K : Type} [Field K] {X Y P Q S P₁ : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p₀ : P ⟶ S) [IsProper p₀]
    (k : Y ⟶ Q) (q : Q ⟶ S) [IsProper q] (f : X ⟶ Y)
    [LocallyOfFiniteType (p₀ ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp₀ : LocallyProjective K p₀) (hq : LocallyProjective K q) (h : j ≫ p₀ = (f ≫ k) ≫ q)
    (f' : P ⟶ P₁) (g' : P₁ ⟶ S) (hf' : LocallyProjective K f') (hfg : f' ≫ g' = p₀) :
    LocallyProjective K ((lerayCompactificationGraph w j p₀ k q f hp₀ hq h).a ≫ f') := by
  subst hfg
  have e : (lerayCompactificationGraph w j (f' ≫ g') k q f hp₀ hq h).a =
      (pullback.lift j (f ≫ k) h).imageι ≫ pullback.fst (f' ≫ g') q := rfl
  rw [e, Category.assoc]
  exact locallyProjective_comp_closed _ (locallyProjective_pullback_comp f' g' q hf' hq)

private theorem ind_comp_abs {𝒟 𝒮 : Type*} [Category* 𝒟] [Category* 𝒮] {A A' L L' M Z : 𝒟 ⥤ 𝒮}
    (d' : A' ≅ L') (d : A ≅ L) (e₁ : A' = A) (e₂ : M = A) (e₃ : M = A') (R : M ≅ Z) :
    (d'.symm ≪≫ eqToIso e₁ ≪≫ d) ≪≫ (d.symm ≪≫ (eqToIso e₂).symm ≪≫ R) = d'.symm ≪≫ (eqToIso e₃).symm ≪≫ R := by
  subst e₁ e₃
  ext
  simp

private abbrev graphH' {K : Type} [Field K] {X Y S P P' Q : Scheme.{0}} {w : S ⟶ Spec (.of K)}
    {j : X ⟶ P} {p : P ⟶ S} {j' : X ⟶ P'} {p' : P' ⟶ S} {k : Y ⟶ Q} {q : Q ⟶ S} {f : X ⟶ Y}
    (W : LerayCompactificationGraph w j' p' j p (𝟙 X)) (T : LerayCompactificationGraph w W.u (W.a ≫ p') k q f)
    (ha' : LocallyProjective K (T.a ≫ W.a)) : LerayCompactificationGraph w j' p' k q f where
  T := T.T
  u := T.u
  a := T.a ≫ W.a
  b := T.b
  left := by rw [← Category.assoc, T.left, W.left]
  right := T.right
  overBase := by rw [Category.assoc, T.overBase]
  leftSquare := by simpa only [Category.id_comp] using T.leftSquare.paste_vert W.leftSquare
  leftProjective := ha'
  rightProjective := T.rightProjective

private abbrev graphH {K : Type} [Field K] {X Y S P P' Q : Scheme.{0}} {w : S ⟶ Spec (.of K)}
    {j : X ⟶ P} {p : P ⟶ S} {j' : X ⟶ P'} {p' : P' ⟶ S} {k : Y ⟶ Q} {q : Q ⟶ S} {f : X ⟶ Y}
    (W : LerayCompactificationGraph w j' p' j p (𝟙 X)) (HWr : IsPullback W.u (𝟙 X) W.b j)
    (T : LerayCompactificationGraph w W.u (W.a ≫ p') k q f)
    (ha : LocallyProjective K (T.a ≫ W.b)) : LerayCompactificationGraph w j p k q f where
  T := T.T
  u := T.u
  a := T.a ≫ W.b
  b := T.b
  left := by rw [← Category.assoc, T.left, W.right, Category.id_comp]
  right := T.right
  overBase := by rw [Category.assoc, ← W.overBase, T.overBase]
  leftSquare := by simpa only [Category.id_comp] using T.leftSquare.paste_vert HWr
  leftProjective := ha
  rightProjective := T.rightProjective

private theorem changeTotal_aux {K : Type} [Field K] [PerfectField K]
    {X Y S P P' Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (j' : X ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ S) [IsProper p']
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (p' ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hp' : LocallyProjective K p') (hq : LocallyProjective K q)
    (hr : LocallyProjective K r) (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (h' : j' ≫ p' = ((i ≫ r) ≫ k) ≫ q)
    (W : LerayCompactificationGraph w j' p' j p (𝟙 X)) (HWr : IsPullback W.u (𝟙 X) W.b j)
    (T : LerayCompactificationGraph w W.u (W.a ≫ p') k q (i ≫ r))
    (ha' : LocallyProjective K (T.a ≫ W.a)) (ha : LocallyProjective K (T.a ≫ W.b))
    {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayProjectiveCompositionNatIso w j' p' k q i r hp' hq hr h' E hE =
      lerayIndependentNatIso w j' p' j p hp' hp (h'.trans h.symm) E hE ≪≫
        lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE := by
  have : LocallyOfFiniteType (k ≫ (q ≫ w)) := inferInstance
  have : LocallyOfFiniteType (r ≫ (k ≫ (q ≫ w))) := inferInstance
  have : IsProper (pullback.snd T.b k) := MorphismProperty.pullback_snd _ _ inferInstance
  have : LocallyOfFiniteType (pullback.snd T.b k ≫ (k ≫ (q ≫ w))) := inferInstance
  have hs : LocallyProjective K (pullback.snd T.b k) := by
    have e := locallyProjective_comp_closed (pullbackSymmetry T.b k).hom
      (locallyProjective_pullback_fst k T.b (q ≫ w) T.rightProjective)
    simpa only [pullbackSymmetry_hom_comp_fst] using e
  have := isOpenImmersion_graphLift (graphH' W T ha')
  have := isOpenImmersion_graphLift (graphH W HWr T ha)
  rw [lerayProjectiveCompositionNatIso_eq_viaGraph_any w j' p' k q i r hp' hq hr h' (graphH' W T ha') E hE,
    lerayProjectiveCompositionNatIso_eq_viaGraph_any w j p k q i r hp hq hr h (graphH W HWr T ha) E hE]
  unfold lerayCompositionViaGraph
  rw [viaModel_eq w j' p' k q i r hr (graphH' W T ha') _ _ _ E hE hs,
    viaModel_eq w j p k q i r hr (graphH W HWr T ha) _ _ _ E hE hs]
  have : LocallyOfFiniteType (T.b ≫ q ≫ w) := inferInstance
  rw [lerayIndependentNatIso_eq_of_dominating w j' p' j p hp' hp (h'.trans h.symm) T.u (T.a ≫ W.a) (T.a ≫ W.b)
    ha' ha (by simp only [Category.assoc]; exact congrArg (T.a ≫ ·) W.overBase)
    (graphH' W T ha').leftSquare (graphH W HWr T ha).leftSquare (T.b ≫ q ≫ w) E hE]
  exact (ind_comp_abs _ _ _ _ _ _).symm

/-- Changing the model of the composite in the Leray composition isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P P' Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (j' : X ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ S) [IsProper p']
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (p' ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hp' : LocallyProjective K p') (hq : LocallyProjective K q)
    (hr : LocallyProjective K r) (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (h' : j' ≫ p' = ((i ≫ r) ≫ k) ≫ q)
    {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayProjectiveCompositionNatIso w j' p' k q i r hp' hq hr h' E hE =
      lerayIndependentNatIso w j' p' j p hp' hp (h'.trans h.symm) E hE ≪≫
        lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE := by
  have hW : j' ≫ p' = ((𝟙 X) ≫ j) ≫ p := by rw [Category.id_comp, h', h]

  have hWp : LocallyProjective K ((lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).a ≫ p') :=
    graph_a_comp w j' p' j p (𝟙 X) hp' hp hW p' (𝟙 S) hp' (Category.comp_id _)
  have hT : (lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).u ≫
      ((lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).a ≫ p') = ((i ≫ r) ≫ k) ≫ q := by
    rw [← Category.assoc, (lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).left, h']
  have : LocallyOfFiniteType (((lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).a ≫ p') ≫ w) := by
    rw [Category.assoc]; infer_instance
  exact changeTotal_aux w j p j' p' k q i r hp hp' hq hr h h' (lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW)
    (WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id w j' p' j p hp' hp hW)
    (lerayCompactificationGraph w (lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).u ((lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).a ≫ p') k q (i ≫ r) hWp hq hT)
    (graph_a_comp w (lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).u ((lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).a ≫ p') k q (i ≫ r) hWp hq hT (lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).a p' (lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).leftProjective rfl)
    (graph_a_comp w (lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).u ((lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).a ≫ p') k q (i ≫ r) hWp hq hT (lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).b p (lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).rightProjective (lerayCompactificationGraph w j' p' j p (𝟙 X) hp' hp hW).overBase.symm)
    E hE

end WeilConjectures.Etale
end

end
