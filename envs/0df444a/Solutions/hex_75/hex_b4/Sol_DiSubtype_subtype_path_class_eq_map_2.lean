-- Prove2me | solution 2 for DiSubtype.subtype_path_class_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:21.387279+00:00
-- url     : https://prove2.me/submissions/66fbfc1d-ba12-4966-b391-fd819e24f219

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
theorem solution {x y : X₀} (γ : Dipath x y) :
    (dπₘ (dTopCat.DirectedSubtypeHom X₀)).toFunctor.map ⟦γ⟧ = ⟦(γ.map (DirectedSubtypeInclusion X₀))⟧ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
