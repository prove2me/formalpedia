-- Prove2me | solution 1 for WeilConjectures.Etale.B7.killsH_pushforward_of_domain
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:53:26.938752+00:00
-- url     : https://prove2.me/submissions/d5dfb492-179f-487b-ac26-fadfd45f104f

import Mathlib
import Definitions.hex_f7.hex_32.Def_WeilConjectures_Etale_FinitePushforwardExactHeavy
import Definitions.hex_45.hex_89.Def_WeilConjectures_Etale_TorsionClassKillingHeavy1
import Theorems.hex_22.hex_c4.Thm_WeilConjectures_Etale_B7_killsH_biproduct
import Theorems.hex_a9.hex_28.Thm_WeilConjectures_Etale_B7_killsH_pushforward_spec_of_cover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.killsH_pushforward_of_domain`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.Etale.B7.hasFiniteBiproducts_smallEtaleAbelianSheaf

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open TorsionKilling

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- Pushforwards of finite constant sheaves along finite morphisms have the killing property -/
theorem _root_.solution [IsNoetherianRing A] (n : ℕ)
    (hdom : ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
      (M : Ab.{u + 1}) [Finite (ToType M)], CoverKills B (I.map (algebraMap A B)) n M)
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of A)) [IsFinite π] (M : Ab.{u + 1})
    [Finite (ToType M)] : KillsH I n ((smallEtalePushforward π).obj (const Y M)) := by
  classical
  have : IsAffine Y := isAffine_of_isAffineHom π
  let φ : CommRingCat.of A ⟶ Γ(Y, ⊤) := Torsor.ringOf π
  let B : Type u := Γ(Y, ⊤)
  let _ : Algebra A B := φ.hom.toAlgebra
  let e : Y ≅ Torsor.SpecR B := Y.isoSpec
  have hπ : π = e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    rw [Scheme.isoSpec_hom]
    exact Torsor.eq_toSpecΓ_comp π
  have : IsFinite (Spec.map φ) := by
    have h : Spec.map φ = e.inv ≫ π := by
      rw [hπ, Iso.inv_hom_id_assoc]
      rfl
    rw [h]
    infer_instance
  have : Module.Finite A B := (IsFinite.SpecMap_iff φ).1 this
  have : IsNoetherianRing B := isNoetherian_of_tower A inferInstance

  have hfin := minimalPrimes.finite_of_isNoetherianRing B
  let r := Nat.card hfin.toFinset
  let eq : Fin r ≃ hfin.toFinset := (Finite.equivFin _).symm
  let p : Fin r → Ideal B := fun l ↦ (eq l).1
  have hp : ∀ l, p l ∈ minimalPrimes B := fun l ↦ (Set.Finite.mem_toFinset hfin).1 (eq l).2
  have : ∀ l, (p l).IsPrime := fun l ↦ (hp l).isPrime
  let ρ : ∀ l, Torsor.SpecR (B ⧸ p l) ⟶ Y := fun l ↦
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (p l))) ≫ e.inv
  let G := const Y M
  have hlift : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y),
      ∃ l, ∃ t : Spec (.of Ω) ⟶ Torsor.SpecR (B ⧸ p l), t ≫ ρ l = s := by
    intro Ω _ _ s
    let ψ : B →+* Ω := (Spec.preimage (s ≫ e.hom)).hom
    have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
    obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := RingHom.ker ψ) bot_le
    obtain ⟨l, hl⟩ := eq.surjective ⟨q, (Set.Finite.mem_toFinset hfin).2 hq⟩
    have hpl : p l = q := by simp [p, hl]
    refine ⟨l, Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift (p l) ψ
      (fun x hx ↦ hqle (hpl ▸ hx)))), ?_⟩
    change _ ≫ Spec.map _ ≫ e.inv = s
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : (Ideal.Quotient.lift (p l) ψ (fun x hx ↦ hqle (hpl ▸ hx))).comp
        (Ideal.Quotient.mk (p l)) = ψ := by ext; simp
    rw [this, CommRingCat.ofHom_hom, Spec.map_preimage, Category.assoc, e.hom_inv_id,
      Category.comp_id]
  let Φ := biproduct.lift fun l ↦ (smallEtalePullbackPushforwardAdjunction (ρ l)).unit.app G
  have hΦ : Mono Φ := mono_lift_units_of_lift ρ hlift G

  have hρπ : ∀ l, ρ l ≫ π = (Iso.refl _).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (B ⧸ p l))) := by
    intro l
    rw [hπ, Iso.refl_hom, Category.id_comp]
    change (Spec.map _ ≫ e.inv) ≫ e.hom ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let f : Fin r → SmallEtaleAbelianSheaf (Spec (CommRingCat.of A)) := fun l ↦
    (smallEtalePushforward (ρ l ≫ π)).obj (const _ M)
  have hf : ∀ l, KillsH I n (f l) := by
    intro l
    change KillsH I n ((smallEtalePushforward (ρ l ≫ π)).obj (const _ M))
    rw [hρπ l]
    exact killsH_pushforward_spec_of_cover I n (Iso.refl _) M (hdom (B ⧸ p l) M)
  let iso : ∀ l, (smallEtalePushforward π).obj ((smallEtalePushforward (ρ l)).obj
      ((smallEtalePullback (ρ l)).obj G)) ≅ f l := fun l ↦
    (smallEtalePushforwardComp (ρ l) π).app _ ≪≫
      (smallEtalePushforward (ρ l ≫ π)).mapIso (constIso (ρ l) M)
  let m := (smallEtalePushforward π).map Φ ≫
    ((smallEtalePushforward π).mapBiproduct _).hom ≫ biproduct.map fun l ↦ (iso l).hom
  have : Mono m := by
    dsimp only [m]
    infer_instance
  exact killsH_of_mono I m (killsH_biproduct I f hf)

end WeilConjectures.Etale.B7
end

end
