-- Prove2me | solution 1 for WeilConjectures.ExtMap.mapExactFunctor_iso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:43:00.702588+00:00
-- url     : https://prove2.me/submissions/319897a4-3edc-4cb5-bf1c-99b0a695bfb9

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Definitions.hex_5e.hex_a9.Def_WeilConjectures_Etale_ExtMapFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ExtMap.mapExactFunctor_iso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.ExtMap

universe w w' w'' u u' u'' v v' v''

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]

variable (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

/-- The map on Ext groups induced by an exact functor changes by conjugation under an isomorphism of functors -/
theorem _root_.solution [EnoughInjectives C] (e : F ≅ F') {X Y : C} {n : ℕ}
    (x : Ext X Y n) :
    x.mapExactFunctor F' = (Ext.mk₀ (e.inv.app X)).comp
      ((x.mapExactFunctor F).comp (Ext.mk₀ (e.hom.app Y)) (add_zero n)) (zero_add n) := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 1
    rw [NatTrans.naturality, Iso.inv_hom_id_app_assoc]
  | succ n ih =>
    obtain ⟨x', rfl⟩ := exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, ih x', Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_extClass]
    have hnat := ((injSeq_shortExact Y).map_of_exact F).extClass_naturality
      ((injSeq_shortExact Y).map_of_exact F') (ShortComplex.mapNatTrans (injSeq Y) e.hom)
    have h1 := Ext.comp_assoc (Ext.mk₀ (e.inv.app X))
      ((x'.mapExactFunctor F).comp (Ext.mk₀ (e.hom.app (cokernel (Injective.ι Y)))) (add_zero n))
      ((injSeq_shortExact Y).map_of_exact F').extClass (zero_add n) rfl (show 0 + n + 1 = n + 1 by omega)
    have h2 := Ext.comp_assoc_of_second_deg_zero (x'.mapExactFunctor F)
      (Ext.mk₀ (e.hom.app (cokernel (Injective.ι Y))))
      ((injSeq_shortExact Y).map_of_exact F').extClass rfl
    have h3 := Ext.comp_assoc_of_third_deg_zero (x'.mapExactFunctor F)
      ((injSeq_shortExact Y).map_of_exact F).extClass (Ext.mk₀ (e.hom.app Y)) rfl
    refine h1.trans (congrArg (fun t ↦ (Ext.mk₀ (e.inv.app X)).comp t (zero_add (n + 1))) ?_)
    exact h2.trans ((congrArg (fun t ↦ (x'.mapExactFunctor F).comp t rfl) hnat.symm).trans h3.symm)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w''} E]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

end WeilConjectures.ExtMap
end

end
