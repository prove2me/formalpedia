-- Prove2me | solution 1 for Tile.Construction.Family.ProbeTailOwnForeign.gateSide_sep
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:22:53.625126+00:00
-- url     : https://prove2.me/submissions/e8ecefcf-b2ca-4b56-b3d5-25e940a3cca1

import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.ProbeTailOwnForeign
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnForeign

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.FrameZero.ProbeTailOwnClass (HP5 HProbe HReset P5Cls)

open Tile.Construction.Probe.TailOwnPlatform (Absent Owner)

/-- **The PROBE head list is its role spelling.** Both sides are unfolded to string literals. -/
theorem hprobe_rule : HProbe = hp5ProbeRule := by
  unfold Tile.Construction.FrameZero.ProbeTailOwnClass.HProbe hp5ProbeRule hp5ProbeRoles
  dsimp only [List.map, hp5ProbeSpell, HP5Port.portWord, hp5ParityLetter]
  simp only [List.cons_append, List.nil_append, String.reduceAppend]

theorem hp5_rule : HP5 = hp5Rule := by
  simp only [Tile.Construction.FrameZero.ProbeTailOwnClass.HP5, hp5Rule, hprobe_rule]

/-- Separation from the role spelling is separation from `HP5`. -/
theorem sep_of_rule {P : List String} (h : ∀ p ∈ P, Sep p hp5Rule) : ∀ p ∈ P, Sep p HP5 := by
  rw [hp5_rule]
  exact h

theorem gateSide_sep_proof : ∀ p ∈ gateSideStems, Sep p HP5 := by exact sep_of_rule (by decide)

end Tile.Construction.Family.ProbeTailOwnForeign



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.ProbeTailOwnForeign in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamGroupA in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.OwnedFamCbp in
open Tile.Construction.FrameZero.ProbeTailOwnClass (HP5 HProbe HReset P5Cls) in
open Tile.Construction.Probe.TailOwnPlatform (Absent Owner) in
theorem solution :
    ∀ p ∈ gateSideStems, Sep p HP5 :=
  @Tile.Construction.Family.ProbeTailOwnForeign.gateSide_sep_proof
end
