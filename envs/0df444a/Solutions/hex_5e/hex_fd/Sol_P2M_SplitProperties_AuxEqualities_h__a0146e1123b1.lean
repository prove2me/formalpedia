-- Prove2me | solution 1 for P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:24:31.364284+00:00
-- url     : https://prove2.me/submissions/85e25894-7558-41c4-b3d3-6cbc6aad05f6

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
variable {x₂ : X}
open SplitProperties.AuxEqualities
namespace SplitProperties.AuxEqualities
theorem _root_.solution (n : ℕ) : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
end SplitProperties.AuxEqualities
