-- Prove2me | solution 1 for WeilConjectures.Etale.RSStrict.exists_rational_neighbourhood_base
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:43.161729+00:00
-- url     : https://prove2.me/submissions/bedc09bb-9cd9-4bd2-af80-a651a2f27eb8

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore
import Theorems.hex_b8.hex_f0.Thm_WeilConjectures_Etale_isPullback_iterated

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSStrict.exists_rational_neighbourhood_base`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.HigherDirectImage.Sp (cPt cPt_tc sigR_tc)

namespace WeilConjectures.Etale.RSStrict

private theorem eq_closedPoint_of_tc_apply {B K : Type} [CommRing B] [Field K] [IsSepClosed K]
    (s : Spec (.of K) ⟶ Spec (.of B)) (p : Spec (OSh s))
    (hp : tc s p = s default) : p = IsLocalRing.closedPoint (OSh s) := by
  have hι : Spec.map (HenselNoeth.ιA s) = tc s := by
    simpa only [Category.comp_id] using
      (sigR_tc s (.of B) (𝟙 _) (HenselNoeth.ψA s) (HenselNoeth.hA s))
  have hsp : Spec.map (Spec.preimage s) default = s default := by rw [Spec.map_preimage]
  rw [← hι, ← hsp] at hp
  have h := congrArg PrimeSpectrum.asIdeal hp
  simp only [Spec.map_apply, PrimeSpectrum.comap_asIdeal] at h
  have h' : p.asIdeal.comap (HenselNoeth.ιA s).hom =
      (default : Spec (.of K)).asIdeal.comap (Spec.preimage s).hom := h
  have hp' := h'.trans (show (default : Spec (.of K)).asIdeal.comap (Spec.preimage s).hom =
      RingHom.ker (Spec.preimage s).hom from by
    rw [Ideal.eq_bot_of_prime (default : Spec (.of K)).asIdeal]
    rfl)
  apply PrimeSpectrum.ext
  change p.asIdeal = IsLocalRing.maximalIdeal (OSh s)
  apply le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime _)
  rw [HenselNoeth.maximalIdeal_OSh_eq s]
  exact Ideal.map_le_iff_le_comap.mpr (le_of_eq hp'.symm)

private theorem exists_unique_lift_over_rational_point {B K : Type} [CommRing B] [Field K] [IsSepClosed K]
    {X Y : Scheme.{0}} (f : X ⟶ Spec (.of B)) (s : Spec (.of K) ⟶ Spec (.of B))
    [IsClosedImmersion s] (a₀ : Spec (.of K) ⟶ X) (ha₀ : a₀ ≫ f = s)
    {fst : Y ⟶ X} {p : Y ⟶ Spec (OSh s)} (H : IsPullback fst p f (tc s)) :
    ∃ a : Spec (.of K) ⟶ Y, a ≫ fst = a₀ ∧ a ≫ p = cPt s ∧
      ∀ y : Y, fst y = a₀ default → y = a default := by
  let w : a₀ ≫ f = cPt s ≫ tc s := ha₀.trans (cPt_tc s).symm
  let a := H.lift a₀ (cPt s) w
  have haF : a ≫ fst = a₀ := H.lift_fst _ _ _
  have haP : a ≫ p = cPt s := H.lift_snd _ _ _
  refine ⟨a, haF, haP, ?_⟩
  intro y hy
  let Q := pullback a₀ fst
  let q := pullback.snd a₀ fst ≫ p
  have Hq : IsPullback (pullback.fst a₀ fst) q s (tc s) := by
    simpa only [ha₀] using (IsPullback.of_hasPullback a₀ fst).paste_vert H
  have : IsClosedImmersion q := MorphismProperty.of_isPullback (P := @IsClosedImmersion) Hq inferInstance
  have hclosed (z : Q) : q z = IsLocalRing.closedPoint (OSh s) := by
    apply eq_closedPoint_of_tc_apply s
    have hz := congrArg (fun g : Q ⟶ Spec (.of B) => g z) Hq.w
    change s (pullback.fst a₀ fst z) = tc s (q z) at hz
    exact hz.symm.trans (congrArg s (Subsingleton.elim _ _))
  have hy' : y ∈ Set.range (pullback.snd a₀ fst) := by
    rw [Scheme.Pullback.range_snd]
    exact ⟨default, hy.symm⟩
  obtain ⟨z, rfl⟩ := hy'
  let b := pullback.lift (𝟙 _) a (by rw [Category.id_comp, haF])
  have hb : b ≫ pullback.snd a₀ fst = a := pullback.lift_snd _ _ _
  have hz : z = b default := q.isClosedEmbedding.injective ((hclosed z).trans (hclosed _).symm)
  rw [hz]
  exact congrArg (fun g : Spec (.of K) ⟶ Y => g default) hb

/-- The point over a closed point after base change to the strict henselization -/
theorem _root_.solution
    {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀]
    (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) (s : Spec (.of K) ⟶ Spec (.of B))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = 𝟙 _)
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) :
    let φ := algebraMap B (OSh s)
    ∃ a : Spec (.of K) ⟶ bcW₀ D e j₀ φ,
      pullback.fst j₀ _ (a default) = w₀ ∧
        ∀ y : bcW₀ D e j₀ φ, pullback.fst j₀ _ y = w₀ → y = a default := by
  intro φ
  let kB := Spec.map (CommRingCat.ofHom (algebraMap K B))
  let f₀ := j₀ ≫ e ≫ D.f
  have : IsProper D.f := by rw [← D.fac]; infer_instance
  have : LocallyOfFiniteType kB := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : LocallyOfFiniteType (f₀ ≫ kB) := inferInstanceAs
    (LocallyOfFiniteType ((j₀ ≫ e ≫ D.f) ≫ kB))
  let a₀ := pointOfClosedPoint (f₀ ≫ kB) w₀ hw₀
  have ha₀ : a₀ ≫ f₀ = s := by
    apply ext_of_apply_closedPoint_eq kB
    · rw [Category.assoc, pointOfClosedPoint_comp]
    · exact hs
    · rw [Scheme.Hom.comp_apply, pointOfClosedPoint_apply]
      exact hws.trans (congrArg s (Subsingleton.elim _ _))
  have : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id kB s hs
  have hσ : Spec.map (CommRingCat.ofHom φ) = tc s := by
    change Spec.map (CommRingCat.ofHom (Spec.preimage (tc s)).hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hp := isPullback_iterated j₀ e D.f (Spec.map (CommRingCat.ofHom φ))
  obtain ⟨a, ha, _, huq⟩ := exists_unique_lift_over_rational_point f₀ s a₀ ha₀
    (by simpa only [hσ] using hp)
  have hpt : pullback.fst j₀ _ (a default) = w₀ := by
    rw [← Scheme.Hom.comp_apply, ha, pointOfClosedPoint_apply]
  exact ⟨a, hpt, fun y hy => huq y (hy.trans (pointOfClosedPoint_apply _ _ _ _).symm)⟩

end WeilConjectures.Etale.RSStrict
end

end
