-- Prove2me | solution 1 for Tile.Witness.T18.roleAt_eq_some_of_topValue
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:39:08.199432+00:00
-- url     : https://prove2.me/submissions/0894dc41-3599-4d86-83d1-afb96ab60506

import Mathlib.Tactic.FinCases
import Definitions.hex_47.hex_0c.Def_Tile_Witness_T18_Shape
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Witness.T18.Shape
section

namespace Tile

namespace Witness

namespace T18

open ATAM

theorem topValue_second_positive {branch : Branch}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : topValue branch p = some role) : 0 < p 1 := by
  cases branch <;> simp [topValue, topArmValue] at hvalue <;> aesop <;> omega

end T18

end Witness

end Tile



end

-- source: Tile.Witness.T18.ShapeDynamics
section

namespace Tile

namespace Witness

namespace T18

open ATAM

/-- An upper-track value is never hidden by the priority order in `roleAt`. -/
theorem roleAt_eq_some_of_topValue_proof {shape : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : topValue shape.top p = some role) :
    roleAt shape p = some role := by
  have hpositive := topValue_second_positive hvalue
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have := congrFun hp 1
    simp at this
    omega
  simp [roleAt, horigin, hvalue]

end T18

end Witness

end Tile



end

section
open Tile in
open Tile.Witness in
open Tile.Witness.T18 in
open Tile.ATAM in
theorem solution :
    ∀ {shape : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : topValue shape.top p = some role),
    roleAt shape p = some role :=
  @Tile.Witness.T18.roleAt_eq_some_of_topValue_proof
end
