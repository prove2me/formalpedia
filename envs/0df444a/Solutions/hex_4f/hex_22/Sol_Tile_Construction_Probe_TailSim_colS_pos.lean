-- Prove2me | solution 1 for Tile.Construction.Probe.TailSim.colS_pos
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:52:42.894852+00:00
-- url     : https://prove2.me/submissions/064f8ddc-c3c9-4747-8ffd-c8c09e90f4ad

import Definitions.hex_bd.hex_26.Def_Tile_Construction_Prefix_ProbeTailDrivers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Reset.TailHead
section

set_option autoImplicit false

namespace Tile.Construction.Reset.TailHead

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory

theorem resetMfork_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetMfork p = [forkEntry p false] := by
  cases p <;> rfl

theorem fork_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    (renderEntry (forkEntry p first)).1 =
      (forkSourceMove p first).1 := by
  cases first <;> cases p <;>
    funext axis <;> fin_cases axis <;> rfl

/-- Both fork classes in the existing Probe source grammar. -/
theorem fork_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    rawFork p first = Tile.Construction.Prefix.ProbeResetLN.faces (forkRole p first) := by
  cases p <;> cases first <;> decide +kernel

theorem numeric_middleFork_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetMfork p).map renderEntry =
      [forkSourceMove p false] := by
  rw [resetMfork_entries, List.map_singleton]
  exact congrArg (fun x => [x])
    (Prod.ext (fork_position p false) (fork_numeric_spell p false))

end

end Tile.Construction.Reset.TailHead



end

-- source: Tile.Construction.Reset.LowerFirst
section

set_option autoImplicit false

namespace Tile.Construction.Reset.LowerFirst

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

/-- Ordered occurrence list of this fixed piece only. -/
theorem resetLowerFirst_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetLowerFirst p =
      (List.finRange 47).map (lowerFirstEntry p) := by
  cases p <;> rfl

theorem lowerFirst_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    (renderEntry (lowerFirstEntry p i)).1 = (sourceMove p i).1 := by
  cases p <;> fin_cases i <;> funext axis <;> fin_cases axis <;> rfl

/--
Exact original numeric-to-source tile identity. The only numeric case split
is this 47-occurrence piece, its two parities and its six physical faces.
No stock-membership decision or automaton-state enumeration is used.
-/
theorem numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    rawLowerFirst p i =
      Tile.Construction.Prefix.ProbeResetLN.faces (lowerFirstRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Whole-piece ordered identity: positions and all six physical String faces. -/
theorem numeric_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetLowerFirst p).map renderEntry =
      (List.finRange 47).map (sourceMove p) := by
  rw [resetLowerFirst_entries, List.map_map]
  apply congrArg (fun f : Fin 47 → PhysicalMove 3 String =>
    (List.finRange 47).map f)
  funext i
  exact Prod.ext (lowerFirst_position p i) (numeric_spell p i)

end

end Tile.Construction.Reset.LowerFirst



end

-- source: Tile.Construction.Reset.West
section

set_option autoImplicit false

namespace Tile.Construction.Reset.West

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

/-- Ordered enumeration of THIS thirty-entry piece only. -/
theorem resetWest_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetWest p = (List.finRange 30).map (westEntry p) := by
  cases p <;> rfl

theorem west_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    (renderEntry (westEntry p i)).1 = (sourceMove p i).1 := by
  cases p <;> fin_cases i <;> funext axis <;> fin_cases axis <;> rfl

/--
Exact six-face numeric-to-source identity. Only the fixed resetWest piece
is split: 30 occurrences, 2 parities, 6 faces. Neither stock membership
nor an automaton's state space is enumerated.
-/
theorem numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    rawWest p i = Tile.Construction.Prefix.ProbeResetLN.faces (westRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Whole-piece ordered correspondence, positions AND full physical tiles. -/
theorem numeric_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetWest p).map renderEntry =
      (List.finRange 30).map (sourceMove p) := by
  rw [resetWest_entries, List.map_map]
  apply congrArg (fun f : Fin 30 → PhysicalMove 3 String =>
    (List.finRange 30).map f)
  funext i
  exact Prod.ext (west_position p i) (numeric_spell p i)

end

end Tile.Construction.Reset.West



end

-- source: Tile.Construction.Reset.LowerMiddle
section

set_option autoImplicit false

namespace Tile.Construction.Reset.LowerMiddle

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

/-- Ordered occurrence list of this fixed piece only. -/
theorem resetLowerMid_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetLowerMid p =
      (List.finRange 47).map (lowerMiddleEntry p) := by
  cases p <;> rfl

theorem lowerMiddle_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    (renderEntry (lowerMiddleEntry p i)).1 = (sourceMove p i).1 := by
  cases p <;> fin_cases i <;> funext axis <;> fin_cases axis <;> rfl

/--
Exact original numeric-to-source tile identity. The only numeric case split
is this 47-occurrence piece, its two parities and its six physical faces.
No stock-membership decision or automaton-state enumeration is used.
-/
theorem numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    rawLowerMiddle p i =
      Tile.Construction.Prefix.ProbeResetLN.faces (lowerMiddleRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Whole-piece ordered identity: positions and all six physical String faces. -/
theorem numeric_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetLowerMid p).map renderEntry =
      (List.finRange 47).map (sourceMove p) := by
  rw [resetLowerMid_entries, List.map_map]
  apply congrArg (fun f : Fin 47 → PhysicalMove 3 String =>
    (List.finRange 47).map f)
  funext i
  exact Prod.ext (lowerMiddle_position p i) (numeric_spell p i)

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

theorem renderMove_fst (s : Fin 4) (L : List (PhysicalMove 3 String)) :
    (L.map (renderMove s)).map Prod.fst = L.map Prod.fst := by
  simp only [List.map_map, Function.comp_def, renderMove]

/-- The column pieces have the cells of the structural reset paths. -/
theorem colS_pos_proof (s : Fin 4) (p : Parity) (first : Bool) :
    (colS s p first).map Prod.fst = (mv (Tile.Construction.Probe.Reset.colT p first)).map
        Prod.fst := by
  unfold colS Tile.Construction.Probe.Reset.colT
  rw [renderMove_fst]
  simp only [mv, List.map_append]
  have hw := congrArg (List.map Prod.fst) (Tile.Construction.Reset.West.numeric_source_list p)
  have hf := congrArg (List.map Prod.fst)
    (Tile.Construction.Reset.TailHead.numeric_middleFork_source_list p)
  simp only [List.map_map, Function.comp_def] at hw hf
  cases first
  · have hl := congrArg (List.map Prod.fst) (Tile.Construction.Reset.LowerMiddle.numeric_source_list
      p)
    simp only [List.map_map, Function.comp_def] at hl
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
    rw [← hl, ← hw, ← hf]
    rfl
  · have hl := congrArg (List.map Prod.fst) (Tile.Construction.Reset.LowerFirst.numeric_source_list
      p)
    simp only [List.map_map, Function.comp_def] at hl
    simp only [↓reduceIte, List.map_map, Function.comp_def]
    rw [← hl, ← hw, ← hf]
    rfl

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
    (colS s p first).map Prod.fst = (mv (Tile.Construction.Probe.Reset.colT p first)).map
        Prod.fst :=
  @Tile.Construction.Probe.TailSim.colS_pos_proof
end
