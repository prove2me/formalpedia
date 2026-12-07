-- Prove2me | solution 2 for SplitProperties.firstPart_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:10.958902+00:00
-- url     : https://prove2.me/submissions/dbca2aa8-c8db-48ac-a62e-2b1c0b0b22a5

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
theorem solution {x₀' x₁' : X} (γ : Dipath x₀ x₁) (hx₀ : x₀' = x₀) (hx₁ : x₁' = x₁) (T : I) :
  (FirstPart (γ.cast hx₀ hx₁) T) = (FirstPart γ T).cast hx₀ rfl := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
