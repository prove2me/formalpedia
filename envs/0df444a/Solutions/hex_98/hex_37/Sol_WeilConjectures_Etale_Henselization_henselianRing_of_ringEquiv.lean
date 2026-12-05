-- Prove2me | solution 1 for WeilConjectures.Etale.Henselization.henselianRing_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:47:55.07057+00:00
-- url     : https://prove2.me/submissions/a193b434-ce68-417a-af5b-269f0265d19a

import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Henselization.henselianRing_of_ringEquiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

universe u

/-- Henselian pairs are transported along ring isomorphisms -/
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R}
    [HenselianRing R I] (e : R ≃+* S) : HenselianRing S (I.map e) where
  jac := by
    intro x hx
    obtain ⟨x', hx', rfl⟩ := (Ideal.mem_map_of_equiv e x).mp hx
    rw [Ideal.mem_jacobson_bot]
    intro y
    have h := (Ideal.mem_jacobson_bot.mp (HenselianRing.jac hx') (e.symm y)).map e
    simpa using h
  is_henselian := by
    intro f hf a₀ h₁ h₂
    let f' : Polynomial R := f.map e.symm.toRingHom
    have heval : ∀ g : Polynomial S, ∀ a : S,
        (g.map e.symm.toRingHom).eval (e.symm a) = e.symm (g.eval a) := fun g a ↦
      Polynomial.eval_map_apply (p := g) e.symm.toRingHom a
    have hmem : f'.eval (e.symm a₀) ∈ I := by
      rw [heval]
      obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_of_equiv e _).mp h₁
      rw [← hxe]
      simpa using hx
    let q := Ideal.quotientEquiv I (I.map e) e rfl
    have hq : q (Ideal.Quotient.mk I (f'.derivative.eval (e.symm a₀))) =
        Ideal.Quotient.mk (I.map e) (f.derivative.eval a₀) := by
      rw [Ideal.quotientEquiv_mk, Polynomial.derivative_map, heval]
      simp
    have hunit : IsUnit (Ideal.Quotient.mk I (f'.derivative.eval (e.symm a₀))) := by
      rw [← isUnit_map_iff q, hq]
      exact h₂
    obtain ⟨a, ha_root, ha_mem⟩ :=
      HenselianRing.is_henselian f' (hf.map _) (e.symm a₀) hmem hunit
    refine ⟨e a, ?_, ?_⟩
    · have hf_eq : f'.map e.toRingHom = f := by
        simp [f', Polynomial.map_map]
      have key : f.eval (e a) = e (f'.eval a) := by
        rw [← hf_eq]
        exact Polynomial.eval_map_apply (p := f') e.toRingHom a
      rw [Polynomial.IsRoot.def, key, Polynomial.IsRoot.def.mp ha_root, map_zero]
    · have : e a - a₀ = e (a - e.symm a₀) := by simp
      rw [this]
      exact Ideal.mem_map_of_mem _ ha_mem

end WeilConjectures.Etale.Henselization
end

end
