-- Prove2me | solution 1 for Dipath.Dihomotopy.trans_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:30:00.397141+00:00
-- url     : https://prove2.me/submissions/1a476862-dc15-499c-a7e0-0cd47cebbf75

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Theorems.hex_5a.hex_c2.Thm_DirectedMap_DihomotopyRel_trans_apply
import Theorems.hex_b9.hex_f2.Thm_DirectedMap_DihomotopyWith_trans_apply
import Theorems.hex_dd.hex_dc.Thm_DirectedMap_Dihomotopy_trans_apply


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
open Dipath.Dihomotopy
variable {p₀ p₁ p₂ : Dipath x y}
namespace Dipath.Dihomotopy
theorem _root_.solution (F : Dihomotopy p₀ p₁) (G : Dihomotopy p₁ p₂) (x : I × I) :
  (F.trans G) x =
    if h : (x.1 : ℝ) ≤ 1/2 then
      F (⟨2 * x.1, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨x.1.2.1, h⟩⟩, x.2)
    else
      G (⟨2 * x.1 - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, x.1.2.2⟩⟩, x.2) :=
DirectedMap.DihomotopyRel.trans_apply _ _ _
end Dipath.Dihomotopy
