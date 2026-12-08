-- Prove2me | solution 3 for DiSubtype.subtype_path_class_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:03.958486+00:00
-- url     : https://prove2.me/submissions/de36b99e-4fd7-4c56-9100-312608067b46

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold dTopCat.DirectedSubtypeHom; try unfold toFunctor.map; try unfold map; first | rfl | ring | abel | norm_num | simp_all | grind)
