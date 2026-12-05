-- Prove2me | solution 1 for WeilConjectures.Etale.stalk_higher_shriekGenMap_eq_zero_of_stage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:19.349154+00:00
-- url     : https://prove2.me/submissions/a3258d0d-93c1-4861-80d9-1205bb0b5e65

import Mathlib
import Theorems.hex_20.hex_d8.Thm_WeilConjectures_Etale_higher_shriekGenMap_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stalk_higher_shriekGenMap_eq_zero_of_stage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

open WeilConjectures WeilConjectures.Etale in

/-- Vanishing of stalks of generator maps is preserved by base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j]
    [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (q : ℕ)
    [IsIso (higherShriekBaseChange j p j' p' hJ hP q)] {W₀ W₀' V V' : Scheme.{0}} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] (a' : W₀' ⟶ U')
    [AlgebraicGeometry.Etale a'] (h : V ⟶ W₀) [AlgebraicGeometry.Etale h] (h' : V' ⟶ W₀')
    [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀} {x : V' ⟶ V}
    (hA : IsPullback w a' a u) (hH : IsPullback x h' h w) (ν : ℕ)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y')
    (H : (Scheme.pointSmallEtale (t ≫ v)).sheafFiber.map
      ((RfShriek.higher j p q).map (shriekGenMap ℓ a h ν)) = 0) :
    (Scheme.pointSmallEtale t).sheafFiber.map
      ((RfShriek.higher j' p' q).map (shriekGenMap ℓ a' h' ν)) = 0 := by
  obtain ⟨α, β, hm⟩ := WeilConjectures.Etale.higher_shriekGenMap_baseChange ℓ j p j' p' hJ hP q a a'
    h h' hA hH ν
  let m := (RfShriek.higher j p q).map (shriekGenMap ℓ a h ν)
  have hn := (sheafFiberPullbackIso v t).hom.naturality m
  simp only [Functor.comp_map] at hn
  have hv : (Scheme.pointSmallEtale t).sheafFiber.map ((smallEtalePullback v).map m) = 0 := by
    have : (Scheme.pointSmallEtale t).sheafFiber.map ((smallEtalePullback v).map m) =
        (sheafFiberPullbackIso v t).inv.app _ ≫ (Scheme.pointSmallEtale (t ≫ v)).sheafFiber.map m ≫
          (sheafFiberPullbackIso v t).hom.app _ := by
      rw [hn, Iso.inv_hom_id_app_assoc]
    rw [this, H, Limits.zero_comp, Limits.comp_zero]
  rw [hm, Functor.map_comp, Functor.map_comp, hv, Limits.zero_comp, Limits.comp_zero]
end

end
