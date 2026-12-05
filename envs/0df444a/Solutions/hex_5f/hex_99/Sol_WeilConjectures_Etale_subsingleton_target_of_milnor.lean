-- Prove2me | solution 1 for WeilConjectures.Etale.subsingleton_target_of_milnor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:21.473124+00:00
-- url     : https://prove2.me/submissions/3d651003-4e85-4ec4-9671-5937ac6161b3

import Mathlib
import Definitions.hex_0e.hex_e2.Def_WeilConjectures_Etale_SubsingletonTargetOfMilnorDefsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.subsingleton_target_of_milnor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

private lemma subsingleton_ext_of_iso {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [HasExt.{1} 𝒞]
    {P P' Q Q' : 𝒞} (i : P ≅ P') (j : Q ≅ Q') (n : ℕ) (h : Subsingleton (Ext.{1} P' Q' n)) :
    Subsingleton (Ext.{1} P Q n) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : Ext.{1} P Q n, z = (Ext.mk₀ i.hom).comp
      (((Ext.mk₀ i.inv).comp (z.comp (Ext.mk₀ j.hom) (add_zero n)) (zero_add n)).comp
        (Ext.mk₀ j.inv) (add_zero n)) (zero_add n) := fun z => by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.hom_inv_id, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]
  rw [key x, key y, Subsingleton.elim ((Ext.mk₀ i.inv).comp (x.comp (Ext.mk₀ j.hom) (add_zero n))
    (zero_add n)) ((Ext.mk₀ i.inv).comp (y.comp (Ext.mk₀ j.hom) (add_zero n)) (zero_add n))]

/-- Vanishing on the Milnor fibre gives vanishing at the strict henselization -/
theorem _root_.solution (v : ℕ)
    (h : Subsingleton (SmallEtaleCohomology (Spec (milnorRing t f a)) (const _ Λ) v))
    (N : EtNbhd a) :
    Subsingleton (ShStalk.target N.l (pullback.fst (N.u ≫ f) t) v
      (const (fib t (N.u ≫ f)) Λ)) := by
  obtain ⟨U, u, hu, l, rfl⟩ := N
  have hpsi : ShStalk.tc l ≫ u = ShStalk.psi u l ≫ ShStalk.tc (l ≫ u) := (ShStalk.psi_tc u l).symm
  let e1 : ShStalk.Ysh l (pullback.fst (u ≫ f) t) ≅ pullback (ShStalk.tc l ≫ u ≫ f) t :=
    pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso (u ≫ f) t (ShStalk.tc l)
  let e2 : pullback (ShStalk.tc l ≫ u ≫ f) t ≅ pullback (ShStalk.tc (l ≫ u) ≫ f) t :=
    asIso (pullback.map _ _ _ _ (ShStalk.psi u l) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, ← Category.assoc, hpsi, Category.assoc]) (by simp))
  let φ := e1 ≪≫ e2 ≪≫ milnorPullbackIso t f (l ≫ u)
  have hY : Subsingleton (SmallEtaleCohomology (ShStalk.Ysh l (pullback.fst (u ≫ f) t))
      (const _ Λ) v) := ⟨fun e₁ e₂ => by
    have key : ∀ e, e = pullbackH φ.hom Λ v (pullbackH φ.inv Λ v e) := fun e => by
      rw [← pullbackH_comp, φ.hom_inv_id, pullbackH_id]
    rw [key e₁, key e₂, Subsingleton.elim (pullbackH φ.inv Λ v e₁) (pullbackH φ.inv Λ v e₂)]⟩
  exact subsingleton_ext_of_iso
    (freeSheafTerminalIso (smallEtaleSiteTopology _) (termIsTerminal _))
    ((CohPb.pstarIso _).app _ ≪≫ constIso _ Λ) v hY

end WeilConjectures.Etale
end

end
