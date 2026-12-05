-- Prove2me | solution 1 for WeilConjectures.Etale.cTr.lerayProjectiveCompositionNatIso_corner
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:47.277888+00:00
-- url     : https://prove2.me/submissions/badc0b99-230c-4558-8ae0-34002e313434

import Mathlib
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed
import Theorems.hex_29.hex_74.Thm_WeilConjectures_Etale_cTc_lerayThroughOpenIso_corner
import Theorems.hex_70.hex_c0.Thm_WeilConjectures_Etale_lerayIndependentNatIso_eq_dominated
import Theorems.hex_06.hex_c8.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_eq_viaGraph_any

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.cTr.lerayProjectiveCompositionNatIso_corner`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveCompositionNatIso LerayCompactificationGraph lerayDominatedNatIso lerayIndependentNatIso)

namespace WeilConjectures.Etale.cTr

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

private lemma ind_congr {K : Type} [Field K] [PerfectField K] {X M M' Y : Scheme.{0}} (w : Y ⟶ Spec (.of K))
    (v : X ⟶ M') [IsOpenImmersion v] (s s' : M' ⟶ Y) (e : s = s') [IsProper s] [IsProper s']
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (s ≫ w)] [LocallyOfFiniteType (s' ≫ w)] [LocallyOfFiniteType (r ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hs : LocallyProjective K s) (hs' : LocallyProjective K s') (hr : LocallyProjective K r)
    (h : v ≫ s = i ≫ r) (h' : v ≫ s' = i ≫ r) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayIndependentNatIso w v s i r hs hr h E hE =
      eqToIso (by rw [e]) ≪≫ lerayIndependentNatIso w v s' i r hs' hr h' E hE := by
  subst e
  rw [eqToIso_refl, Iso.refl_trans]

private theorem corner_abs {𝒟 𝒳 𝒴 𝒮 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴] [Category* 𝒮]
    (E : 𝒟 ⥤ 𝒳) (B : 𝒴 ⥤ 𝒮) {L L' L'' : 𝒳 ⥤ 𝒴} {F F' : 𝒟 ⥤ 𝒮} (e₁ : F' = F) (e₂ : E ⋙ L' ⋙ B = E ⋙ L'' ⋙ B)
    (α : F' ≅ E ⋙ L'' ⋙ B) (β : F ≅ E ⋙ L ⋙ B) (γ : E ⋙ L' ≅ E ⋙ L)
    (h : ∀ x, α.hom.app x = eqToHom (by rw [e₁]) ≫ β.hom.app x ≫ B.map (γ.inv.app x) ≫ eqToHom (by rw [← e₂]; rfl)) :
    α = eqToIso e₁ ≪≫ β ≪≫ (Functor.associator E L B).symm ≪≫ Functor.isoWhiskerRight γ.symm B ≪≫
      Functor.associator E L' B ≪≫ eqToIso e₂ := by
  ext x
  rw [h x]
  simp

private lemma corner_iso {K : Type} [Field K] [PerfectField K]
    {X T T' P Q Y S : Scheme.{0}} (t : T ⟶ P) [IsOpenImmersion t] (s : T ⟶ Y)
    (t' : T' ⟶ P) [IsOpenImmersion t'] (s' : T' ⟶ Y) (b : P ⟶ Q) [IsProper b]
    (hb : LocallyProjective K b) (k : Y ⟶ Q) [IsOpenImmersion k]
    (H : IsPullback t s b k) (H' : IsPullback t' s' b k)
    (φ : T' ⟶ T) [IsIso φ] [IsProper φ] (hφ : LocallyProjective K φ) (h1 : LocallyProjective K (𝟙 P))
    (hφt : φ ≫ t = t') (hφs : φ ≫ s = s')
    (v : X ⟶ T) [IsOpenImmersion v] (v' : X ⟶ T') [IsOpenImmersion v'] (hv : v' ≫ φ = v)
    (Hv : IsPullback v' (𝟙 X) φ v) (q : Q ⟶ S) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayThroughOpenIso t' s' b hb k H' v' q E hE =
      eqToIso (by rw [lerayShriekAb_congr' (show v' ≫ t' = v ≫ t by rw [← hφt, ← Category.assoc, hv])]) ≪≫
        lerayThroughOpenIso t s b hb k H v q E hE ≪≫
        (Functor.associator E (lerayShriekAb v s) (lerayShriekAb k q)).symm ≪≫
        Functor.isoWhiskerRight (lerayDominatedNatIso v s φ hφ v' Hv E hE).symm (lerayShriekAb k q) ≪≫
        Functor.associator E (lerayShriekAb v' (φ ≫ s)) (lerayShriekAb k q) ≪≫
        eqToIso (by rw [hφs]) := by
  exact corner_abs E (lerayShriekAb k q) _ _ _ _ _
    (fun x ↦ cTc.lerayThroughOpenIso_corner t s t' s' b hb k H H' φ hφ h1 hφt hφs v v' hv Hv q E hE x)

private theorem comp_cancel {𝒟 𝒳 𝒴 𝒮 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴] [Category* 𝒮]
    (E : 𝒟 ⥤ 𝒳) (L₀ L₁ L₂ : 𝒳 ⥤ 𝒴) (B : 𝒴 ⥤ 𝒮) {F A₀ A₁ A₂ : 𝒟 ⥤ 𝒮} (d : F ≅ A₀)
    (e0 : A₁ = A₀) (e1 : A₁ = A₂) (e : A₀ = A₂) (Th : A₂ ≅ E ⋙ L₀ ⋙ B) (Dφ : E ⋙ L₁ ≅ E ⋙ L₀)
    (e2 : E ⋙ L₁ ⋙ B = E ⋙ L₂ ⋙ B) (e3 : E ⋙ L₂ = E ⋙ L₁) :
    d ≪≫ (eqToIso e0).symm ≪≫ (eqToIso e1 ≪≫ Th ≪≫ (Functor.associator E L₀ B).symm ≪≫
        Functor.isoWhiskerRight Dφ.symm B ≪≫ Functor.associator E L₁ B ≪≫ eqToIso e2) ≪≫
      (Functor.associator E L₂ B).symm ≪≫ Functor.isoWhiskerRight (eqToIso e3 ≪≫ Dφ) B ≪≫
        Functor.associator E L₀ B = d ≪≫ eqToIso e ≪≫ Th := by
  ext x
  simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToIso.inv, Iso.symm_hom, eqToHom_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc,
    eqToHom_map, eqToHom_trans_assoc, eqToHom_refl]
  simp

/-- Reading of the Leray composition isomorphism through an abstract corner -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M T : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] [QuasiCompact i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q)
    (u : X ⟶ T) [IsOpenImmersion u] (a : T ⟶ P) [IsProper a] (b : T ⟶ Q) [IsProper b]
    (hu : u ≫ a = j) (hub : u ≫ b = (i ≫ r) ≫ k) (hab : a ≫ p = b ≫ q) (Hu : IsPullback u (𝟙 X) a j)
    (ha : LocallyProjective K a) (hb : LocallyProjective K b)
    (t : M ⟶ T) [IsOpenImmersion t] (Ht : IsPullback t r b k) (hit : i ≫ t = u)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE =
      (lerayDominatedNatIso j p a ha u Hu E hE).symm ≪≫
        eqToIso (by rw [lerayShriekAb_congr' hit.symm, hab]) ≪≫
        lerayThroughOpenIso t r b hb k Ht i q E hE := by
  have : IsProper (pullback.snd b k) := MorphismProperty.pullback_snd _ _ inferInstance
  have : LocallyOfFiniteType (r ≫ (k ≫ (q ≫ w))) := inferInstance
  have : LocallyOfFiniteType (pullback.snd b k ≫ (k ≫ (q ≫ w))) := inferInstance
  have hs : LocallyProjective K (pullback.snd b k) := by
    have e := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed (pullbackSymmetry b k).hom
      (WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst k b (q ≫ w) hb)
    simpa only [pullbackSymmetry_hom_comp_fst] using e
  let φ : pullback b k ⟶ M := Ht.isoPullback.inv
  have hφt : φ ≫ t = pullback.fst b k := Ht.isoPullback_inv_fst
  have hφs : φ ≫ r = pullback.snd b k := Ht.isoPullback_inv_snd
  have : IsProper φ := inferInstance
  have hφ : LocallyProjective K φ :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K (r ≫ (k ≫ (q ≫ w))) φ
  have h1 : LocallyProjective K (𝟙 T) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K (b ≫ (q ≫ w)) (𝟙 T)
  have hub' : u ≫ b = (i ≫ r) ≫ k := hub
  have := isOpenImmersion_graphLift (LerayCompactificationGraph.mk (w := w) (T := T) (u := u) (a := a) (b := b)
      (left := hu) (right := hub) (overBase := hab) (leftSquare := Hu) (leftProjective := ha)
      (rightProjective := hb))
  have hv : pullback.lift u (i ≫ r) hub ≫ φ = i := by
    rw [← cancel_mono Ht.isoPullback.hom]
    apply pullback.hom_ext <;> simp [φ, hit]
  have Hv : IsPullback (pullback.lift u (i ≫ r) hub) (𝟙 X) φ i :=
    IsPullback.of_vert_isIso ⟨by rw [Category.id_comp, hv]⟩
  have hl : pullback.lift u (i ≫ r) hub = i ≫ Ht.isoPullback.hom := by
    rw [← cancel_mono Ht.isoPullback.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hv
  have : QuasiCompact (pullback.lift u (i ≫ r) hub) := by rw [hl]; infer_instance
  have hφr : LocallyProjective K (φ ≫ r) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed φ hr
  have : LocallyOfFiniteType ((φ ≫ r) ≫ (k ≫ (q ≫ w))) := inferInstance
  rw [lerayProjectiveCompositionNatIso_eq_viaGraph_any w j p k q i r hp hq hr h
    (LerayCompactificationGraph.mk (w := w) (T := T) (u := u) (a := a) (b := b)
      (left := hu) (right := hub) (overBase := hab) (leftSquare := Hu) (leftProjective := ha)
      (rightProjective := hb)) E hE]
  unfold lerayCompositionViaGraph
  rw [viaModel_eq w j p k q i r hr _ _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) E hE hs]
  rw [corner_iso t r (pullback.fst b k) (pullback.snd b k) b hb k Ht (IsPullback.of_hasPullback b k) φ hφ h1
    hφt hφs i (pullback.lift u (i ≫ r) hub) hv Hv q E hE]
  rw [ind_congr (k ≫ (q ≫ w)) (pullback.lift u (i ≫ r) hub) (pullback.snd b k) (φ ≫ r) hφs.symm i r hs hφr hr
    _ (by rw [← Category.assoc, hv]) E hE]
  rw [lerayIndependentNatIso_eq_dominated (k ≫ (q ≫ w)) i r (pullback.lift u (i ≫ r) hub) φ hφ hφr hr
    (by rw [← Category.assoc, hv]) Hv E hE]
  exact comp_cancel E _ _ _ (lerayShriekAb k q) _ _ _ _ _ _ _ _

end WeilConjectures.Etale.cTr
end

end
