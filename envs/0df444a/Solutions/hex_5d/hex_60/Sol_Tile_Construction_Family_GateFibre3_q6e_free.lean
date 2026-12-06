-- Prove2me | solution 1 for Tile.Construction.Family.GateFibre3.q6e_free
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:01:14.927292+00:00
-- url     : https://prove2.me/submissions/c78b78b8-216e-4ce8-b1fd-42a6fb444f0e

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Theorems.hex_5f.hex_44.Thm_Tile_Construction_Prefix_EvenSourceLabels_family_stem

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Race.Race55SourcePorts
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55Source

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The claim launch shares the unprefixed climb interface. -/
theorem climb_spelling : baseSpell .climb = "c43-r1-win-climb[in]" := (rfl)

end Tile.Construction.Race.Race55Source



end

-- source: Tile.Construction.Family.GateFibre3
section

open Tile.Construction.Return.CdNativeJ (gateTile)

set_option autoImplicit false

namespace Tile.Construction.Family.GateFibre3

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

open Tile.Construction.Native.QT (rhoPow)

theorem climbLabel_eq (s frame : Fin 4) :
    climbLabel s frame = G ++ (toString s.val ++ Tile.Construction.Frames.Frozen.suffix frame) := by
  unfold climbLabel Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
  rw [Tile.Construction.Race.Race55Source.climb_spelling]
  have h : G = "c43-r1-win-climb[in]" ++ "#side" := by decide
  rw [h]
  simp only [String.append_assoc]

/-- A separating stem followed by anything is not the target. -/
theorem ne_of_sep {p rest : String} (hp : Sep p) (s frame : Fin 4) :
    p ++ rest ≠ climbLabel s frame := by
  obtain ⟨-, hD1, hD2⟩ := hp
  intro hout
  rw [climbLabel_eq] at hout
  have h := congrArg String.toList hout
  rw [String.toList_append, String.toList_append] at h
  have hp1 : p.toList <+: gStem ++ (toString s.val ++
      Tile.Construction.Frames.Frozen.suffix frame).toList :=
    ⟨rest.toList, h⟩
  have hp2 : gStem <+: gStem ++ (toString s.val ++ Tile.Construction.Frames.Frozen.suffix
      frame).toList :=
    List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hp1 hp2 with h' | h'
  · exact hD1 h'
  · exact hD2 h'

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem Stem.ne {ℓ : String} (h : Stem ℓ) (s frame : Fin 4) :
    ℓ ≠ climbLabel s frame := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ne_of_sep hp s frame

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

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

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

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end FLCZ10B

section Seed

open Tile.Construction.Family.Seed

end Seed

section Drp

open Tile.Construction.Labels.DRPString

open Tile.Construction.Seed.RootedNative (Pre)

end Drp

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPNative cbpLft CBPCodebookNamespaced Pre)

end CBP

section Q6E

/-- The literal stems of the structural Q6E source separate from the target. -/
theorem q6eStems_sep : ∀ p ∈ Tile.Construction.Prefix.EvenSourceLabels.stemsC,
    Sep (String.ofList p) := by decide

set_option linter.unusedVariables false in
/-- **`.q6e` is free of the target label**, every frame: every face label of the structural
`Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j` begins with a stem of
`Tile.Construction.Prefix.EvenSourceLabels.stemsC`.  The codebook argument `hcb` of the former
literal family is no longer read. -/
theorem q6e_free_proof (hcb : Q6ECodebookGate) (s frame j : Fin 4) : ClimbFree s frame (.q6e j) := by
  intro i e l h
  change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e = some l at h
  obtain ⟨p, hp, rest, rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e l h
  exact ((Stem.lit (q6eStems_sep p hp)).append rest).ne s frame

end Q6E

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section Race55

open Tile.Construction.Race.Race55Source

end Race55

section RetC

open Tile.Construction.Return.SourceDecomposition

open Tile.Construction.Return.Generated (Label)

end RetC

section Fibre

open Tile.Construction.Return.Generated (Label)

open Tile.Construction.Family.GateFibre2 (CbpEvenTemplates CbpOddTemplates CbpEvenPrivate CbpOddPrivate)

end Fibre

section Asm2

open Tile.ATAM.R5Service (Macro)

open Tile.Construction.Return.Generated (Label inventoryTileAt cprimeIn)

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Labels.CDprime (Port sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Asm2

end Tile.Construction.Family.GateFibre3



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.GateFibre3 in
open Tile.Construction.Return.CdNativeJ (gateTile) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Seed.RootedNative (NoStartIn) in
open Tile.Construction.Native.QT (rhoPow) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvControl in
open Tile.Construction.Travel.TrvReader in
open Tile.Construction.Travel.TrvStore in
open Tile.Construction.Travel.TrvReturn in
open Tile.Construction.Travel.TrvGuide in
open Tile.Construction.Travel.TrvStation in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Passes.Delay.Core in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.Construction.Passes.Lift.Lft1Reader in
open Tile.Construction.Passes.Lift.Lft1Store in
open Tile.Construction.Passes.Lift.Lft1Return in
open Tile.Construction.Passes.Lift.Lft1Guide in
open Tile.Construction.Passes.Lift.Lft1Station in
open Tile.Construction.Passes.Lift.Lft1Route in
open Tile.Construction.Passes.Lift.Lft1Shear in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdm.Core in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdn.Core in
open Tile.Construction.Family.F0TaggedCore in
open Tile.Checker.TreeStock (xm xp ym yp zm zp) in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Family.Seed in
open Tile.Construction.Labels.DRPString in
open Tile.Construction.Seed.RootedNative (Pre) in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Seed.RootedNative (CBPNative cbpLft CBPCodebookNamespaced Pre) in
set_option linter.unusedVariables false in
theorem solution :
    ∀ (hcb : Q6ECodebookGate) (s frame j : Fin 4),
    ClimbFree s frame (.q6e j) :=
  @Tile.Construction.Family.GateFibre3.q6e_free_proof
end
