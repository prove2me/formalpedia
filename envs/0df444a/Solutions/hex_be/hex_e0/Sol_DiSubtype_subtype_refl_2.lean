-- Prove2me | solution 2 for DiSubtype.subtype_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:28:09.760643+00:00
-- url     : https://prove2.me/submissions/b16ad769-122e-4627-819e-40ef0888e523

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}
theorem solution {x : X} (hx : x ∈ X₀) : (SubtypeDipath (Dipath.refl x) (range_refl_subset_of_mem hx)) = Dipath.refl (⟨x, hx⟩ : X₀) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
