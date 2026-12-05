-- Prove2me | solution 1 for WeilConjectures.Etale.finite_range_stalk_higher_shriekGenMap_of_stage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:09.642156+00:00
-- url     : https://prove2.me/submissions/9fe808a9-522f-4d91-b451-8d0a607f9042

import Mathlib
import Theorems.hex_20.hex_d8.Thm_WeilConjectures_Etale_higher_shriekGenMap_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_range_stalk_higher_shriekGenMap_of_stage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale

private theorem finite_range_of_commuting_equivs {A B A' B' : Type*}
    (f : A → B) (g : A' → B') (a : A ≃ A') (b : B ≃ B')
    (h : ∀ x, g (a x) = b (f x)) (n : ℕ)
    (H : Finite (Set.range f) ∧ Nat.card (Set.range f) ≤ n) :
    Finite (Set.range g) ∧ Nat.card (Set.range g) ≤ n := by
  have hb : Set.BijOn b (Set.range f) (Set.range g) := by
    refine ⟨?_, b.injective.injOn, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨a x, h x⟩
    · rintro _ ⟨x', rfl⟩
      refine ⟨f (a.symm x'), ⟨a.symm x', rfl⟩, ?_⟩
      rw [← h, a.apply_symm_apply]
  let e := hb.equiv b
  let : Finite (Set.range f) := H.1
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e.symm).le.trans H.2⟩

/-- Bounds on stalk images of generator maps pass to base changes -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j]
    [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (q : ℕ)
    [IsIso (higherShriekBaseChange j p j' p' hJ hP q)] {W₀ W₀' V V' : Scheme.{0}}
    (a : W₀ ⟶ U) [AlgebraicGeometry.Etale a] (a' : W₀' ⟶ U')
    [AlgebraicGeometry.Etale a'] (h : V ⟶ W₀) [AlgebraicGeometry.Etale h]
    (h' : V' ⟶ W₀') [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀} {x : V' ⟶ V}
    (hA : IsPullback w a' a u) (hH : IsPullback x h' h w) (ν : ℕ)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y') (n : ℕ) :
    let m := (Scheme.pointSmallEtale (t ≫ v)).sheafFiber.map
      ((RfShriek.higher j p q).map (shriekGenMap ℓ a h ν))
    let m' := (Scheme.pointSmallEtale t).sheafFiber.map
      ((RfShriek.higher j' p' q).map (shriekGenMap ℓ a' h' ν))
    Finite (Set.range m) ∧ Nat.card (Set.range m) ≤ n →
      Finite (Set.range m') ∧ Nat.card (Set.range m') ≤ n := by
  intro m m' H
  obtain ⟨α, β, hm⟩ := higher_shriekGenMap_baseChange ℓ j p j' p' hJ hP q a a'
    h h' hA hH ν
  let geom := (Scheme.pointSmallEtale t).sheafFiber (A := Ab.{1})
  let f := (RfShriek.higher j p q).map (shriekGenMap ℓ a h ν)
  let χ := sheafFiberPullbackIso v t
  let α' := χ.app _ ≪≫ (geom.mapIso α).symm
  let β' := χ.app _ ≪≫ geom.mapIso β
  have hn := χ.hom.naturality f
  simp only [Functor.comp_map] at hn
  have he : α'.hom ≫ m' = m ≫ β'.hom := by
    change (χ.app _ ≪≫ (geom.mapIso α).symm).hom ≫ geom.map
      ((RfShriek.higher j' p' q).map (shriekGenMap ℓ a' h' ν)) = _
    rw [hm]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc, Iso.app_hom]
    change χ.hom.app _ ≫ geom.map ((smallEtalePullback v).map f) ≫ geom.map β.hom =
      m ≫ χ.hom.app _ ≫ geom.map β.hom
    rw [← Category.assoc, ← hn, Category.assoc]
  exact finite_range_of_commuting_equivs m m'
    α'.addCommGroupIsoToAddEquiv.toEquiv β'.addCommGroupIsoToAddEquiv.toEquiv
    (ConcreteCategory.congr_hom he) n H

end WeilConjectures.Etale
end

end
