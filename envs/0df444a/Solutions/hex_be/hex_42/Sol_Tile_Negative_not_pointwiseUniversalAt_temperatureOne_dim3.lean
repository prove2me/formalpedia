-- Prove2me | solution 1 for Tile.Negative.not_pointwiseUniversalAt_temperatureOne_dim3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:50:35.4152+00:00
-- url     : https://prove2.me/submissions/72769ab2-d9d7-44ca-801c-33af9e3de95d

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Partrec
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
import Definitions.hex_d0.hex_3b.Def_Tile_Negative_PrintedErrata
import Theorems.hex_dd.hex_10.Thm_Tile_Negative_ThreeD_not_simulates_T18_of_temperatureOne_dim3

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

-- source: Tile.Simulation.ProgramData
section

namespace Tile

namespace Blocks

namespace Representation

end Representation

end Blocks

namespace Simulation

open ATAM

universe v

namespace SeedPlacementCode

end SeedPlacementCode

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end ProgramData

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- Decode inversion: every defined block decode reads an in-range table
entry and outputs the decoding of a listed target tile. -/
theorem decodeBlock_eq_some {program : ProgramData}
    {index : PlatformTileIndex platform} {targetDim : ℕ}
    {code : CanonicalTargetCode targetDim}
    {content : Blocks.Content d program.scale (TileType d (GluePort Label))}
    {tile : TileType targetDim (GluePort code.Label)}
    (h : program.decodeBlock index code content = some tile) :
    ∃ targetId : ℕ, ∃ hlt : targetId < code.tiles.length,
      program.decoder.getD (index.blockRank program.scale content) none =
          some targetId ∧
        code.decodeTile (code.tiles[targetId]'hlt) = tile := by
  unfold decodeBlock at h
  split at h
  · exact absurd h (by simp)
  · next targetId hentry =>
      split at h
      · next hlt => exact ⟨targetId, hlt, hentry, Option.some.inj h⟩
      · exact absurd h (by simp)

/-- The table representation ranges in the canonical target inventory: every
defined block decode outputs the decoding of a listed target tile.  This
holds for every valid table by decode inversion alone. -/
theorem representation_rangeIn (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (hvalid : program.DecoderValid index code) :
    (program.representation index code hvalid).RangeIn code.tileFinset := by
  intro content tile hdecode
  rw [representation_decode] at hdecode
  rcases decodeBlock_eq_some hdecode with ⟨targetId, hlt, _, htile⟩
  rw [← htile]
  exact List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨code.tiles[targetId]'hlt, List.getElem_mem hlt, rfl⟩)

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Simulation.CanonicalProgram
section

namespace Tile

namespace Simulation

open ATAM

universe v

namespace ProgramAdequate

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}
  {index : PlatformTileIndex platform}
  {temperature : ℕ} {htemperature : 0 < temperature}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {code : CanonicalTargetCode targetDim} {hcode : code.Valid}
  {program : ProgramData}

/-- Range containment travels along the bridge: the packaged representation
ranges in the decoded target inventory.  This is derivable from decoder
validity alone, which is why `ProgramAdequate` carries no separate `RangeIn`
field. -/
theorem toPointwise_representation_rangeIn
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.representation.RangeIn code.tileFinset :=
  program.representation_rangeIn index code adequate.decoderValid

end ProgramAdequate

end Simulation

end Tile



end

-- source: Tile.Simulation.ExecutableCompiler
section

namespace Tile

namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}
  {index : PlatformTileIndex platform} {temperature : ℕ}
  {htemperature : 0 < temperature}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {admissible : CanonicalTargetCode targetDim → Prop}

namespace ExecutableCompiler

/-- The compiler theorem shape: an executable compiler together with
semantic coverage up to relabeling yields fixed-platform pointwise
universality for the covered class.  Each class member is the relabeled
decode of an admissible valid code; the compiled package simulates that
decoded target exactly, and the target-side relabel transport carries full
`Simulates` to the semantic member while the simulator, scale, slice, seed,
and platform stay fixed.

This is the generic composition only.  It asserts nothing about the still
unconstructed Section 4 physical compiler instance, and it does not claim
computability of any semantic `System → CanonicalTargetCode` map — coverage
is consumed as a pure existence statement. -/
theorem coversUpTo_pointwiseUniversalAt
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible)
    {targetClass : PackedSystem.{u} targetDim → Prop}
    (hcovers : CoversUpTo admissible targetClass) :
    PointwiseUniversalAt platform temperature slice targetClass := by
  intro target htarget
  obtain ⟨code, hcode, hadmissible, ⟨rho⟩⟩ := hcovers target htarget
  exact ⟨(compiler.toPointwise code hadmissible hcode).relabelTarget rho
    (ProgramAdequate.toPointwise_representation_rangeIn
      (compiler.correct code hadmissible hcode))⟩

end ExecutableCompiler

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

/-- Theorem 1.1 witness membership: T18 is an aTAM target. -/
@[simp]
theorem t18PackedSystem_allATAM :
    AllATAM t18PackedSystem :=
  trivial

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

/-- Strong semantic form of Theorem 1.2: no fixed three-dimensional
temperature-one platform can even pointwise simulate every two-dimensional
aTAM target. The fixed planar T18 target supplies the contradiction.

Uses P4 simulator-grid face-neighbour fuzz, the conservative cross-dimensional
clean-mapping convention in ERRATA.md P4. -/
theorem not_pointwiseUniversalAt_temperatureOne_dim3_proof
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 3 UniversalLabel) :
    ¬PointwiseUniversalAt.{0, u} platform 1
      Blocks.SliceEmbedding.plane2In3 AllATAM := by
  intro huniversal
  rcases huniversal t18PackedSystem t18PackedSystem_allATAM with ⟨program⟩
  exact ThreeD.not_simulates_T18_of_temperatureOne_dim3 program.simulator
    program.scale program.representation program.programmed.temperatureOne
    program.simulates

end Negative

end Tile



end

-- source: Tile.Negative.PrintedErrata
section

set_option autoImplicit false

namespace Tile

namespace Negative

namespace PrintedErrata

open ATAM

open Simulation

open Movies

open Movies.Counterexamples

noncomputable section

universe u

/-- **Printed Theorem 1.3 is false at its literal all-target scope.**
For every candidate fixed three-dimensional platform operated at temperature
one, pointwise intrinsic universality already fails for `AllATAM`, the class
of all packed two-dimensional aTAM systems.  Since `PointwiseUniversalAt`
forgets compiler computability, this semantic negation is stronger than merely
refuting a computable intrinsic-universality claim. -/
theorem printed_theorem_1_3_false
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 3 UniversalLabel) :
    ¬ PointwiseUniversalAt.{0, u} platform 1
      Blocks.SliceEmbedding.plane2In3
      (AllATAM : PackedSystem.{0} 2 → Prop) :=
  Tile.Negative.not_pointwiseUniversalAt_temperatureOne_dim3_proof platform

/-- The exact executable interface currently available in the repository is
also impossible at the printed all-target scope.  An `ExecutableCompiler`
together with `CoversUpTo ... AllATAM` would imply
`PointwiseUniversalAt ... AllATAM`, contradicting
`printed_theorem_1_3_false`.

This is the executable-interface consequence of the semantic statement
`printed_theorem_1_3_false` (it follows from it; no converse is claimed), and it
avoids inventing a nonexistent computable chooser on the heterogeneous carrier
`PackedSystem`. -/
theorem printed_executable_theorem_1_3_false
    {UniversalLabel : Type u} [DecidableEq UniversalLabel]
    (platform : TilePlatform 3 UniversalLabel) :
    ¬ ∃ (index : PlatformTileIndex platform)
        (admissible : CanonicalTargetCode 2 → Prop)
        (compiler : ExecutableCompiler platform index 1
          (Nat.zero_lt_succ 0) Blocks.SliceEmbedding.plane2In3 admissible),
      CoversUpTo admissible (AllATAM : PackedSystem.{0} 2 → Prop) := by
  rintro ⟨index, admissible, compiler, hcoverage⟩
  exact printed_theorem_1_3_false platform
    (ExecutableCompiler.coversUpTo_pointwiseUniversalAt compiler hcoverage)

end

end PrintedErrata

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
      Blocks.SliceEmbedding.plane2In3 AllATAM :=
  @Tile.Negative.not_pointwiseUniversalAt_temperatureOne_dim3_proof
end
