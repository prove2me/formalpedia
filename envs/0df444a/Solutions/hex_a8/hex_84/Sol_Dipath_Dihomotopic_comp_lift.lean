-- Prove2me | solution 1 for Dipath.Dihomotopic.comp_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:30:00.853395+00:00
-- url     : https://prove2.me/submissions/0823ae0f-c04b-4154-8917-f6d7c3a9585e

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
namespace Dipath.Dihomotopic
theorem _root_.solution (P₀ : Dipath x y) (P₁ : Dipath y z) : ⟦P₀.trans P₁⟧ = Quotient.comp ⟦P₀⟧ ⟦P₁⟧ := rfl
end Dipath.Dihomotopic
