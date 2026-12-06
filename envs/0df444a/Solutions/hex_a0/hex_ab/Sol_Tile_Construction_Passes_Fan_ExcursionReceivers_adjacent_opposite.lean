-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.ExcursionReceivers.adjacent_opposite
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:53:07.020797+00:00
-- url     : https://prove2.me/submissions/6c73bcf5-54c8-47d5-bfe1-a9a1c96e6927

import Definitions.hex_69.hex_87.Def_Tile_Construction_Passes_Fan_Station
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Fan.ExcursionReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion

/-- The next polyline vertex sees the selected edge on its incoming face. -/
theorem adjacent_opposite_proof (w : Output) (i : Fin (excursionPoints w).length)
    (hi : i.val + 1 < (excursionPoints w).length) :
    (toward (excursionPoint w i) (successor w i)).opposite =
      toward (excursionPoint w ⟨i.val + 1,hi⟩) (predecessor w ⟨i.val + 1,hi⟩) := by
  decide +revert

end Tile.Construction.Passes.Fan.ExcursionReceivers



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.ExcursionReceivers in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.StructuralMachine in
open Tile.Construction.Passes.Fan.StructuralGuide (toward) in
open Tile.Construction.Passes.Fan.StructuralExcursion in
theorem solution :
    ∀ (w : Output) (i : Fin (excursionPoints w).length)
    (hi : i.val + 1 < (excursionPoints w).length),
    (toward (excursionPoint w i) (successor w i)).opposite =
      toward (excursionPoint w ⟨i.val + 1,hi⟩) (predecessor w ⟨i.val + 1,hi⟩) :=
  @Tile.Construction.Passes.Fan.ExcursionReceivers.adjacent_opposite_proof
end
