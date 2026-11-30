-- Prove2me | solution 1 for map_eq_map_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:10:59.703123+00:00
-- url     : https://prove2.me/submissions/6b08650b-ab1d-4691-b76e-dc8f5ec5aadb

import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Category.Cat
import Definitions.hex_dc.hex_f6.Def_Lean4_morphism_aux

set_option autoImplicit true
open CategoryTheory
universe u
variable {C C' : CategoryTheory.Cat.{u, u}}
theorem _root_.solution {F₁ F₂ : C ⥤ C'} (h : F₁ = F₂) {x y : C} (f : x ⟶ y) :
    F₁.map f = (eqToHom (obj_eq_obj_of_eq h x)) ≫ F₂.map f ≫ (eqToHom (obj_eq_obj_of_eq h y).symm) := by
  subst_vars
  simp
