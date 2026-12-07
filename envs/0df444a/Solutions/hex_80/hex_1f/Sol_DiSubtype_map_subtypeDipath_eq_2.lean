-- Prove2me | solution 2 for DiSubtype.map_subtypeDipath_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:21.387366+00:00
-- url     : https://prove2.me/submissions/c1a59caa-ede5-4a3a-a0f8-1e26d299d2a2

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}
theorem solution {x y : X} (γ : Dipath x y) (hγ : range γ ⊆ X₀) :
    (dπₘ (dTopCat.DirectedSubtypeHom X₀)).toFunctor.map ⟦SubtypeDipath γ hγ⟧ = ⟦γ⟧ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
