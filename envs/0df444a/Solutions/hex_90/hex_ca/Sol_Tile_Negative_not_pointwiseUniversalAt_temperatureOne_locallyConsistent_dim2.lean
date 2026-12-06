-- Prove2me | solution 1 for Tile.Negative.not_pointwiseUniversalAt_temperatureOne_locallyConsistent_dim2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:27:11.293794+00:00
-- url     : https://prove2.me/submissions/30871fb9-3441-4e9c-9b86-39afa6f9de8c

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.RelClasses
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Range
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Pigeonhole
import Definitions.hex_7d.hex_05.Def_Tile_Negative_Universality2D
import Theorems.hex_31.hex_0f.Thm_Tile_Negative_not_simulates_T18_of_temperatureOne
import Theorems.hex_d2.hex_a6.Thm_Tile_Witness_T18_system_locallyConsistent

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Simulation.IntrinsicUniversality
section

namespace Tile

namespace Simulation

open ATAM

universe u v

namespace PackedSystem

end PackedSystem

namespace TilePlatform

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

/-- Specialization of a platform program at numeric temperature one to the
paper-facing noncooperative predicate. -/
theorem ProgramsAt.temperatureOne {platform : TilePlatform d Label}
    {simulator : System d Label}
    (programmed : platform.ProgramsAt 1 simulator) :
    simulator.TemperatureOne :=
  programmed.temperature_eq

end TilePlatform

end Simulation

end Tile



end

-- source: Tile.Negative.Universality2D
section

namespace Tile

namespace Negative

open ATAM

open Simulation

universe u v

/-- Theorem 1.5 witness membership. The target-class fact used for the locally consistent
corollary is the independently proved exact-threshold and mismatch-free audit
of all finite and omega T18 productions. -/
theorem t18PackedSystem_locallyConsistent :
    LocallyConsistentATAM t18PackedSystem :=
  Witness.T18.system_locallyConsistent

/-- Two-dimensional simulator form of the locally-consistent negative result
(published Theorem 1.4; long-edition Theorem 1.5). The same one-witness
specialization applies because T18 is locally consistent. -/
theorem not_pointwiseUniversalAt_temperatureOne_locallyConsistent_dim2_proof
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 2 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      (Blocks.SliceEmbedding.sameDimension 2) LocallyConsistentATAM := by
  intro huniversal
  rcases huniversal t18PackedSystem t18PackedSystem_locallyConsistent with
    ⟨program⟩
  exact not_simulates_T18_of_temperatureOne program.simulator program.scale
    program.representation program.programmed.temperatureOne program.simulates

end Negative

end Tile



end

section
universe u v
open Tile in
open Tile.Negative in
open Tile.ATAM in
open Tile.Simulation in
theorem solution :
    ∀ {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 2 UniversalLabel),
    ¬PointwiseUniversalAt.{0, u} platform 1
      (Blocks.SliceEmbedding.sameDimension 2) LocallyConsistentATAM :=
  @Tile.Negative.not_pointwiseUniversalAt_temperatureOne_locallyConsistent_dim2_proof
end
