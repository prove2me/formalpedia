-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.TakeExclusion.nsTile_keyed
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:37:13.26857+00:00
-- url     : https://prove2.me/submissions/0071da7c-455a-4753-92cd-661bac7c8202

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end Replace

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- Keyed-return branch: every route spelling is `c43-r1-BFk:`-, `c43-r1-FUPk:`-
or `c43-r1-north`-stemmed (no codebook). -/
theorem cbp_route_stem (d : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    Stem (Tile.Construction.Family.SelectKeyedRoute.spell d parity key p) := by
  cases p
  case launch =>
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
      Tile.Construction.Family.SelectKeyedRoute.launchSpell]
    cases key <;> simp only [str_toString, ← String.append_assoc] <;> ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))
  all_goals
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell, str_toString]
    ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

end CBP

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Passes.Cbp.TakeExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakeExclusion

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead

theorem nsTile_keyed_proof (side : Fin 4) (odd : Bool) (key :
    Tile.Construction.Family.SelectKeyedRoute.Key)
    (t : TileType 3 (GluePort Tile.Construction.Family.SelectKeyedRoute.Port)) :
    NSTile (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd key) t)) := by
  intro e l hl
  rw [Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply, Option.map_map] at hl
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (Tile.Construction.Seed.RootedNative.cbp_route_stem side odd key a).append _

end Tile.Construction.Passes.Cbp.TakeExclusion



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.TakeExclusion in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile) in
open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName) in
open Tile.Construction.Native.SelectClassifier in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Platform.StaticContracts in
open Tile.Construction.Labels.LabelHead in
theorem solution :
    ∀ (side : Fin 4) (odd : Bool) (key :
    Tile.Construction.Family.SelectKeyedRoute.Key)
    (t : TileType 3 (GluePort Tile.Construction.Family.SelectKeyedRoute.Port)),
    NSTile (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd key) t)) :=
  @Tile.Construction.Passes.Cbp.TakeExclusion.nsTile_keyed_proof
end
