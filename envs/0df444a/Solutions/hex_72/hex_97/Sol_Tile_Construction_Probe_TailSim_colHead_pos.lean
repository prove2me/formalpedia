-- Prove2me | solution 1 for Tile.Construction.Probe.TailSim.colHead_pos
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:50:46.01286+00:00
-- url     : https://prove2.me/submissions/8d821160-0e02-4b23-8416-e41e033d8b86

import Definitions.hex_bd.hex_26.Def_Tile_Construction_Prefix_ProbeTailDrivers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Reset.LowerFirst
section

set_option autoImplicit false

namespace Tile.Construction.Reset.LowerFirst

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

theorem lowerFirst_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    (renderEntry (lowerFirstEntry p i)).1 = (sourceMove p i).1 := by
  cases p <;> fin_cases i <;> funext axis <;> fin_cases axis <;> rfl

end

end Tile.Construction.Reset.LowerFirst



end

-- source: Tile.Construction.Reset.LowerMiddle
section

set_option autoImplicit false

namespace Tile.Construction.Reset.LowerMiddle

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

theorem lowerMiddle_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    (renderEntry (lowerMiddleEntry p i)).1 = (sourceMove p i).1 := by
  cases p <;> fin_cases i <;> funext axis <;> fin_cases axis <;> rfl

end

end Tile.Construction.Reset.LowerMiddle



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem colHead_pos_proof (s : Fin 4) (p : Parity) (first : Bool) :
    (colFirstS s p first).1 = (dec (Tile.Construction.Probe.Reset.colHead p first)).1 := by
  cases first
  · have h := Tile.Construction.Reset.LowerMiddle.lowerMiddle_position p 0
    have he : Tile.Construction.Probe.Reset.colHead p false =
        Tile.Construction.Reset.LowerMiddle.lowerMiddleEntry p 0 := by
      cases p <;> rfl
    rw [he]
    exact h.symm
  · have h := Tile.Construction.Reset.LowerFirst.lowerFirst_position p 0
    have he : Tile.Construction.Probe.Reset.colHead p true =
        Tile.Construction.Reset.LowerFirst.lowerFirstEntry p 0 := by
      cases p <;> rfl
    rw [he]
    exact h.symm

end Tile.Construction.Probe.TailSim



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Probe in
open Tile.Construction.Probe.TailSim in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Driver in
open Tile.Construction.Prefix.ProbeTailDrivers in
open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL) in
open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead) in
theorem solution :
    ∀ (s : Fin 4) (p : Parity) (first : Bool),
    (colFirstS s p first).1 = (dec (Tile.Construction.Probe.Reset.colHead p first)).1 :=
  @Tile.Construction.Probe.TailSim.colHead_pos_proof
end
