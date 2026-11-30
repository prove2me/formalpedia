-- Prove2me | solution 1 for DiSubtype.map_subtypeDipath_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:34:47.805531+00:00
-- url     : https://prove2.me/submissions/54879dc9-fb3d-47b9-8166-a99510ecda6a

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Theorems.hex_75.hex_b4.Thm_DiSubtype_subtype_path_class_eq_map

set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}
namespace DiSubtype
theorem _root_.solution {x y : X} (γ : Dipath x y) (hγ : range γ ⊆ X₀) :
    (dπₘ (dTopCat.DirectedSubtypeHom X₀)).toFunctor.map ⟦SubtypeDipath γ hγ⟧ = ⟦γ⟧ := by
  rw [subtype_path_class_eq_map]
  congr 1
end DiSubtype
