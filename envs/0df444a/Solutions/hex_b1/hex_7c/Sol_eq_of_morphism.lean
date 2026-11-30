-- Prove2me | solution 1 for eq_of_morphism
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:10:59.33748+00:00
-- url     : https://prove2.me/submissions/c7331bc2-3c75-4ff2-80ea-2521787fe5ce

import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Category.Cat
import Definitions.hex_dc.hex_f6.Def_Lean4_morphism_aux

set_option autoImplicit true
open CategoryTheory
universe u
variable {C C' : CategoryTheory.Cat.{u, u}}
theorem _root_.solution {a b₀ b₁ c : C} {f₀ : a ⟶ b₀} {f₁ : a ⟶ b₁} {g₀ : b₀ ⟶ c} {g₁ : b₁ ⟶ c}
  (hb : b₁ = b₀) (hf : f₀ = f₁ ≫ (eqToHom hb)) (hg : g₀ = (eqToHom hb.symm) ≫ g₁) :
    f₀ ≫ g₀ = f₁ ≫ g₁ := by
  subst_vars
  rw [eqToHom_refl, Category.comp_id, Category.id_comp]
