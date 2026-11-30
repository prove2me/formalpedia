-- Prove2me | solution 1 for SplitProperties.firstPart_eq_of_split_point_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:26:22.732679+00:00
-- url     : https://prove2.me/submissions/5f46fea8-12cf-4d2c-9ea6-610c3d11ddf8

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties

set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties
namespace SplitProperties
theorem _root_.solution (γ : Dipath x₀ x₁) {T T' : I} (hT : T = T') :
  (FirstPart γ T) = (FirstPart γ T').cast rfl (congr_arg γ hT) := by subst_vars; rfl
end SplitProperties
