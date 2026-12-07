-- Prove2me | solution 2 for Dipath.Dihomotopic.comp_lift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:56.424654+00:00
-- url     : https://prove2.me/submissions/a760e6d2-7c3f-41c1-a373-e58e5d18e29f

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
set_option autoImplicit true
universe u v
open unitIAux
open DirectedUnitInterval
open scoped unitInterval
variable {X : Type u} {Y : Type v}
variable [DirectedSpace X] [DirectedSpace Y]
variable {x y z : X}
noncomputable section
open Dipath
open Dipath.Dihomotopic
attribute [local instance] Dihomotopic.setoid
theorem solution (P₀ : Dipath x y) (P₁ : Dipath y z) : ⟦P₀.trans P₁⟧ = Quotient.comp ⟦P₀⟧ ⟦P₁⟧ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
