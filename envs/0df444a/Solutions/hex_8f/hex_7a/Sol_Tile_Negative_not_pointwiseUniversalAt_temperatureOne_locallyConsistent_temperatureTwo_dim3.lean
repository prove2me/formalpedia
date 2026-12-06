-- Prove2me | solution 1 for Tile.Negative.not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:53:15.096108+00:00
-- url     : https://prove2.me/submissions/327f48e0-9a35-4d2f-b489-4185646e5d2b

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
import Definitions.hex_2f.hex_61.Def_Tile_Negative_ThreeD_PathReplay
import Definitions.hex_4a.hex_f7.Def_Tile_Negative_ThreeD_DoubleWindow
import Definitions.hex_90.hex_b2.Def_Tile_Negative_ThreeD_ArmClassification
import Theorems.hex_dd.hex_10.Thm_Tile_Negative_ThreeD_not_simulates_T18_of_temperatureOne_dim3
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

end Negative

end Tile



end

-- source: Tile.Negative.Universality3D
section

namespace Tile

namespace Negative

open ATAM

open Simulation

universe u v

/-- Theorem 1.5 with the target temperature explicitly fixed to two.
The fixed T18 witness belongs to this restricted locally consistent class.
Uses P4 simulator-grid face-neighbour fuzz, the cross-dimensional clean-mapping
convention in ERRATA.md P4. -/
theorem not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim3_proof
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 3 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      Blocks.SliceEmbedding.plane2In3
      (fun target => LocallyConsistentATAM target ∧
        target.system.temperature = 2) := by
  intro huniversal
  rcases huniversal t18PackedSystem
    ⟨t18PackedSystem_locallyConsistent, Witness.T18.system_temperature⟩ with
    ⟨program⟩
  exact ThreeD.not_simulates_T18_of_temperatureOne_dim3 program.simulator program.scale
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
    (platform : TilePlatform 3 UniversalLabel),
    ¬PointwiseUniversalAt.{0, u} platform 1
      Blocks.SliceEmbedding.plane2In3
      (fun target => LocallyConsistentATAM target ∧
        target.system.temperature = 2) :=
  @Tile.Negative.not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim3_proof
end
