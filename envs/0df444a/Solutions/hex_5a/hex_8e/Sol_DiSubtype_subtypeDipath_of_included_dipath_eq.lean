-- Prove2me | solution 1 for DiSubtype.subtypeDipath_of_included_dipath_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:34:51.725336+00:00
-- url     : https://prove2.me/submissions/af1e5997-8aaf-4b5d-bc69-788fb3c35fa4

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext


set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}
namespace DiSubtype
theorem _root_.solution {x y : X₀} (γ : Dipath x y) :
    SubtypeDipath (γ.map (DirectedSubtypeInclusion X₀)) (range_dipath_map_inclusion γ) =
    γ.cast (by ext; rw [←subtypeHom_eq_coe x]; rfl) (by ext; rw [←subtypeHom_eq_coe y]; rfl) := by
  ext t
  rfl
end DiSubtype
