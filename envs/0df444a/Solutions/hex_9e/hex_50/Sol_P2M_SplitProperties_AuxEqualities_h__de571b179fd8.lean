-- Prove2me | solution 1 for P2M_SplitProperties_AuxEqualities_h__de571b179fd8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:24:58.547097+00:00
-- url     : https://prove2.me/submissions/0b136ee9-069d-4dec-ab34-793a5d5bbb64

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Theorems.hex_5e.hex_fd.Thm_P2M_SplitProperties_AuxEqualities_h__a0146e1123b1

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
theorem _root_.solution (n : ℕ) : (n + n + 1 + 1 + 1: ℝ) ≠ 0 := by linarith [h₂ n]
end SplitProperties.AuxEqualities
