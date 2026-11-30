-- Prove2me | solution 1 for DirectedMap.DihomotopyRel.trans_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:27:19.709141+00:00
-- url     : https://prove2.me/submissions/ab581470-000e-482e-af02-b6a9daa41271

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_1c.hex_bc.Def_Lean4_stretch_path
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Theorems.hex_dd.hex_dc.Thm_DirectedMap_Dihomotopy_trans_apply
import Theorems.hex_b9.hex_f2.Thm_DirectedMap_DihomotopyWith_trans_apply

set_option autoImplicit true
noncomputable section
open DirectedMap
open DirectedMap DirectedUnitInterval
open unitIAux
open scoped unitInterval
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [DirectedSpace X] [DirectedSpace Y] [DirectedSpace Z]
open DirectedMap.DihomotopyRel
variable {f₀ f₁ f₂ : D(X, Y)} {S : Set X}
namespace DirectedMap.DihomotopyRel
theorem _root_.solution (F : DihomotopyRel f₀ f₁ S) (G : DihomotopyRel f₁ f₂ S)
  (x : I × X) : (F.trans G) x =
  if h : (x.1 : ℝ) ≤ 1/2 then
    F (⟨2 * x.1, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨x.1.2.1, h⟩⟩, x.2)
  else
    G (⟨2 * x.1 - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, x.1.2.2⟩⟩, x.2) :=
Dihomotopy.trans_apply _ _ _
end DirectedMap.DihomotopyRel
