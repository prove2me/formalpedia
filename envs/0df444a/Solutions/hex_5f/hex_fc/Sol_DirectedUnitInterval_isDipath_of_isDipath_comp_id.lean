-- Prove2me | solution 1 for DirectedUnitInterval.isDipath_of_isDipath_comp_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:19:26.869837+00:00
-- url     : https://prove2.me/submissions/51f1b21f-006f-4376-a28f-db8d2a6c6023

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_03.hex_7e.Thm_isDipath_cast


set_option autoImplicit true
open scoped unitInterval
universe u
open DirectedUnitInterval
namespace DirectedUnitInterval
theorem _root_.solution {X : Type u} [DirectedSpace X] {x y : X} {γ : Path x y}
  (h : IsDipath $ IdentityPath.map γ.continuous_toFun) : IsDipath γ := by
  have hpath : (IdentityPath.map γ.continuous_toFun).cast γ.source.symm γ.target.symm = γ := by
    apply Path.ext
    funext t
    rfl
  rw [← hpath]
  exact isDipath_cast (IdentityPath.map γ.continuous_toFun) γ.source.symm γ.target.symm h
end DirectedUnitInterval
