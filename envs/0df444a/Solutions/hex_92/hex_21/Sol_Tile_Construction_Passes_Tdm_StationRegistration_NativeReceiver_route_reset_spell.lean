-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.route_reset_spell
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:53:41.945064+00:00
-- url     : https://prove2.me/submissions/b6f3e389-42fc-45f9-ade0-d6573b7e281d

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

theorem intercalate5 (s a b c d e : String) :
    String.intercalate s [a, b, c, d, e] = a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e := rfl

theorem intercalate6 (s a b c d e f : String) :
    String.intercalate s [a, b, c, d, e, f] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f := rfl

theorem intercalate7 (s a b c d e f g : String) :
    String.intercalate s [a, b, c, d, e, f, g] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f ++ s ++ g := rfl

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

open Tile.Construction.Native.KeyParams (frameTile)

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



end

-- source: Tile.Construction.Passes.Tdm.StationHeadGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationHeadGrammar

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Delay.StemClash (northBase northPorts)

theorem StemInL.lit {HL : List (List Char)} {ℓ : String} (h : ℓ.toList ∈ HL) : StemInL HL ℓ :=
  ⟨_, h, List.prefix_refl _⟩

theorem StemInL.append {HL : List (List Char)} {ℓ : String} (h : StemInL HL ℓ) (x : String) :
    StemInL HL (ℓ ++ x) := by
  obtain ⟨q, hq, hpre⟩ := h
  exact ⟨q, hq, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Passes.Tdm.StationHeadGrammar



end

-- source: Tile.Construction.Passes.Tdm.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace StationNamespace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL StemInL)

theorem station_headL (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool)
    (gamma : Tile.Construction.Passes.Tdn.StructJ.GLab)
        (canonical : Tile.Construction.Probe.SpellFaithful3.CanonN gamma = true) :
    StemInL headsL (Tile.Construction.Passes.Tdm.LabelDir.spellGM jm mu gamma) := by
  cases gamma with
  | rdr j p l | prv j p b l =>
    cases l <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›)
    all_goals try contradiction
    all_goals try (simp only [Tile.Construction.Probe.SpellFaithful3.CanonN,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase,
      Tile.Construction.Passes.Lift.Lift1J.isCur] at canonical; contradiction)
    all_goals
      cases p <;>
        dsimp only [Tile.Construction.Passes.Tdm.LabelDir.spellGM,
            Tile.Construction.Passes.Tdm.StationRef.spellM,
          Tile.Construction.Passes.Tdm.StationRef.spellBaseM,Tile.Construction.Passes.Tdm.North.lo,
              Tile.Construction.Passes.Tdm.North.localLab,
          Tile.Construction.Passes.Tdm.North.transitionLab,
              Tile.Construction.Passes.Tdm.North.transitionFields,
          Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
              Tile.Construction.Passes.Tdm.North.stateName,
          Tile.Construction.Passes.Tdm.North.bridgeLab,Tile.Construction.Passes.Tdm.North.sa,
              Tile.Construction.Passes.Tdm.Core.modeSpell,
          Tile.Construction.Passes.Tdm.Core.parityName,Tile.Construction.Passes.Tdm.Core.passName,
              Tile.Construction.Passes.Tdm.Core.guidePortSpell,
          Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
              Tile.Construction.Family.F0Tdm.shearSpelling]
      all_goals
        try simp only
                [List.cons_append,List.nil_append,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
              Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
              Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
          Tile.Construction.Probe.SpellFaithful3.intercalate5,
              Tile.Construction.Probe.SpellFaithful3.intercalate6,
              Tile.Construction.Probe.SpellFaithful3.intercalate7]
        try simp only [← String.append_assoc,String.reduceAppend]
        repeat (first
          | exact Tile.Construction.Passes.Tdm.StationHeadGrammar.StemInL.lit (by decide)
          | apply Tile.Construction.Passes.Tdm.StationHeadGrammar.StemInL.append)

namespace Z10B

end Z10B

end StationNamespace

namespace NativeReceiver

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE)

open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG Shp)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

theorem route_reset_spell_proof (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) :
    Tile.Construction.Passes.Tdm.RouteRef.spellTM jm mu p .resetStart =
        spellGM jm mu (.rdr 0 p .reset) := by
  have commaTdm (s : String) : s ++ "," ++ "TDM" = s ++ ",TDM" := by
    rw [String.append_assoc]
    rfl
  change Tile.Construction.Passes.Tdm.RouteFamily.resetStart jm mu p =
    Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling jm mu p
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
      Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
        Tile.Construction.Passes.Tdm.Core.modeSpell,← String.append_assoc,commaTdm]

end NativeReceiver

namespace SourceRoute

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Passes.Tdn.StructJ (entsN)

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

end

end SourceRoute

end Tile.Construction.Passes.Tdm.StationRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.StationRegistration in
open Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems) in
open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL StemInL) in
open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab) in
open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN) in
open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP) in
open Tile.Construction.Passes.Tdm.StationRef (strTileM) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN) in
open Tile.Construction.Passes.Tdm.SpellInj (castP) in
open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE) in
open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG Shp) in
open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT) in
theorem solution :
    ∀ (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool),
    Tile.Construction.Passes.Tdm.RouteRef.spellTM jm mu p .resetStart =
        spellGM jm mu (.rdr 0 p .reset) :=
  @Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.route_reset_spell_proof
end
