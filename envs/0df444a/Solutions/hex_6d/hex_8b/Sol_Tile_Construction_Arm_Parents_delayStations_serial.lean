-- Prove2me | solution 1 for Tile.Construction.Arm.Parents.delayStations_serial
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:45:56.691243+00:00
-- url     : https://prove2.me/submissions/cbb6688c-fb7d-4871-97ae-bd57869e201f

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Theorems.hex_95.hex_84.Thm_Tile_Construction_Passes_Delay_StationRoute_wholeStation_route

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

end KernelSnapshot

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Passes.Delay.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Guide

theorem fork_next_launch (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    forkTile μ p s b zp =
      readerTile μ p (delta s b).2 false .lu zm := by
  simp [forkTile, readerTile, zp, zm, xm]

end Tile.Construction.Passes.Delay.Station



end

-- source: Tile.Construction.Passes.Delay.StoreRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

theorem runY_lt (b w : Bool)
    (i : Fin (northRunCount b w)) :
    sourceStartY b + 1 + (i.val : Int) < sourceStoreY w := by
  have hi := i.isLt
  cases b <;> cases w <;>
    simp [northRunCount, sourceStartY, sourceStoreY] at hi ⊢ <;> omega

theorem runRaw_ne_terminal (p : Parity) (b w : Bool)
    (i : Fin (northRunCount b w)) :
    pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 ≠
      pos (storeX p) (sourceStoreY w) 2 := by
  intro h
  have hy := congrArg (fun q : Position 3 => q 1) h
  have hlt := runY_lt b w i
  simp [pos] at hy
  omega

end Tile.Construction.Passes.Delay.StoreRun



end

-- source: Tile.Construction.Passes.Delay.PassRouteRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PassRouteRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.StoreRunRoute

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StoreNorth

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.PassRouteNorth

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Inventory

theorem expand_start (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (startMoves μ p s b).flatMap (expandMove μ p s b) =
      startMoves μ p s b := by
  cases hw : (delta s b).1 <;> cases p <;> cases b <;>
    simp [startMoves,expandMove,patchMove,northShift,changedStoreTile,
      storeX,sourceStartY,sourceStoreY,pos,hw]

theorem expand_run (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    expandMove μ p s b
      (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
        northRunTile μ p s b i) = [runMove μ p s b i] := by
  have hb := runRaw_ne_terminal p b (delta s b).1 i
  simp [expandMove,patchMove,runMove,hb]

theorem expand_terminal (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b).flatMap
      (expandMove μ p s b) =
        storeBridge μ p s b :: terminalMoves μ p s b := by
  cases p <;>
    simp [terminalMoves,evenTerminal,oddTerminal,expandMove,
      storeX,pos]

theorem nativeStore_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    nativeStorePiece μ p s b = startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b := by
  change ((startMoves μ p s b ++
      (List.finRange (northRunCount b (delta s b).1)).map
        (fun i => (pos (storeX p)
            (sourceStartY b + 1 + (i.val : Int)) 2,
          northRunTile μ p s b i))) ++
      (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b)).flatMap
      (expandMove μ p s b) = _
  rw [List.flatMap_append,List.flatMap_append,expand_start,expand_terminal]
  congr 1
  apply congrArg (List.append (startMoves μ p s b))
  simp only [List.flatMap_map]
  simp_rw [expand_run]
  generalize (List.finRange (northRunCount b (delta s b).1)) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

/-- Exact source-order expansion of the typed driver's actual template.
The store run and inserted bridge are the same moves checked by RouteOK. -/
theorem driver_template_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Driver.driver μ p).template s b =
      readerPiece μ p s b ++ startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b ++
      nativeReturnPiece μ p s b ++
      guidePiece μ p (delta s b).2 ++
      [(pos 31 1 0,forkTile μ p s b)] := by
  simp only [Tile.Construction.Passes.Delay.Driver.driver,
      Tile.Construction.Passes.Delay.Driver.localMoves,
    stationPiece,nativeStationPiece,nativeStore_decomposition]
  simp only [List.append_assoc]

/-- The common reader/store prefix is exactly the source reader and start list. -/
theorem start_eq_cornerPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerPiece μ p s b ++ startMoves μ p s b = readerCornerPrefix μ p s b := by
  cases p <;>
    simp [readerCornerPrefix,readerBridgePrefix,readerRisePrefix,startMoves,
      oddReaderStorePrefix,readerStoreRoute,readerPiece,storeX,List.append_assoc]

end Tile.Construction.Passes.Delay.PassRouteRun



end

-- source: Tile.Construction.Passes.Delay.LoRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.LoRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

theorem oddLoTail_normalized (μ : Mode) (s : DState) (b : Bool) :
    (oddLoTail μ .odd s b).map (fun (q,t) =>
      (q,changedLoTile μ .odd s b q t)) =
      [oddLoMove μ (delta s b).2] := by
  simp only [oddLoTail,List.map_cons,List.map_nil]
  congr 2
  funext e
  simp [changedLoTile,oddLoMove,tile2]
  split_ifs <;> simp_all [xm,xp,zp]

/-- The complete patched source LO list, in source order. -/
theorem loTail_normalized (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b).map
      (fun (q,t) => (q,changedLoTile μ p s b q t))) =
    (List.finRange (loCount p)).map (loMove μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    cases p <;> simp [loCount,evenLoTail,oddLoTail,List.finRange_succ,List.map_cons,List.map_nil,
        loMove]
    all_goals repeat' apply And.intro
    all_goals funext e <;>
      simp [changedLoTile,tile2,pos] <;> split_ifs <;> simp_all [xm,xp,zp]

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

end Tile.Construction.Passes.Delay.LoRoute



end

-- source: Tile.Construction.Passes.Delay.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Store Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreRun Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnReceivers Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.GuideFork Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Station Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Driver (driver readGuard exitGuard)

/-- The composed source phases are exactly the actual driver template. -/
theorem wholeStation_template (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    wholeStation μ p s b = (driver μ p).template s b := by
  rw [driver_template_decomposition,start_eq_cornerPrefix]
  simp only [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
    beforeTerminal,nativeReturnPiece]
  rw [loTail_normalized]
  simp [loPiece,forkMove,List.append_assoc]

end Tile.Construction.Passes.Delay.StationRoute



end

-- source: Tile.Construction.Passes.Delay.StageJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Delay

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

theorem refDly_tileSet : refDly.tileSet = delayFamily.stock := rfl

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

/-- Two serial chains joined at a link of the last entry to the first. -/
theorem Serial.append {l₁ l₂ : List Move} (h₁ : Serial l₁) (h₂ : Serial l₂)
    (hj : ∀ (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length),
      SLink (l₁[l₁.length - 1]'(by omega)) (l₂[0]'h₂)) : Serial (l₁ ++ l₂) := by
  intro i h
  rw [List.length_append] at h
  by_cases hi : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
    exact h₁ i hi
  · by_cases hi' : i < l₁.length
    · have he : i = l₁.length - 1 := by omega
      rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
      have h0 : i + 1 - l₁.length = 0 := by omega
      simp only [h0]
      subst he
      exact hj (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h3 : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [h3]
      exact h₂ (i - l₁.length) (by omega)

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

theorem head?_append_of {l m : List Move} {y : Move} (h : l.head? = some y) :
    (l ++ m).head? = some y := by
  cases l with
  | nil => simp at h
  | cons x t => simpa using h

section Root

variable (root : Root)

theorem origin_pos {Lb : Type} [DecidableEq Lb] {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    {s : ℤ}
    (h : D.shift = pos s 0 0) (k : ℕ) : D.origin k = pos ((k : ℤ) * s) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply, h]
  fin_cases a <;> simp [pos]

theorem stationOrigin_pos {Lb : Type} [DecidableEq Lb]
    {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    (h : D.shift = pos (-32) 0 0) {L c : ℕ} (hc : c < L) :
    stationOrigin D L c = pos (32 * (c : ℤ)) 0 0 := by
  unfold stationOrigin
  rw [origin_pos h, origin_pos h]
  funext a
  fin_cases a <;> simp [pos, Position.translate_apply] <;> omega

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

theorem seam_congr {l l' m m' : List Move} (h : Seam l m) (hl : l'.getLast? = l.getLast?)
    (hm : m'.head? = m.head?) : Seam l' m' := by
  intro a b ha hb
  rw [hl] at ha; rw [hm] at hb
  exact h a b ha hb

theorem serial_append_of_seam {l m : List Move} (hl : Serial l) (hm : Serial m)
    (hs : Seam l m) : Serial (l ++ m) := by
  refine Tile.Construction.Intake.DeliveryLinks.Serial.append hl hm ?_
  intro h₁ h₂
  apply hs
  · rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  · cases m with
    | nil => simp at h₂
    | cons b t => rfl

theorem ne_nil_of_head? {l : List Move} {y : Move} (h : l.head? = some y) : l ≠ [] := by
  rintro rfl; simp at h

/-- Serial pieces with seams along `Fin (n+1)`. -/
theorem serial_flatMap_succ : ∀ (n : Nat) (g : Fin (n+1) → List Move),
    (∀ c, Serial (g c)) → (∀ c, g c ≠ []) → (∀ c : Fin n, Seam (g c.castSucc) (g c.succ)) →
    Serial ((List.finRange (n+1)).flatMap g) ∧
      ((List.finRange (n+1)).flatMap g).getLast? = (g (Fin.last n)).getLast?
  | 0, g, h1, _, _ => by
    simpa [List.finRange_succ] using h1 0
  | n + 1, g, h1, hne, h3 => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have ih := serial_flatMap_succ n (fun c => g c.succ) (fun c => h1 c.succ) (fun c => hne c.succ)
      (fun c => by
        have h := h3 c.succ
        have hc : c.succ.castSucc = c.castSucc.succ := Fin.ext (by simp)
        rw [hc] at h
        exact h)
    have hlast : (Fin.last n).succ = Fin.last (n+1) := Fin.ext (by simp)
    rw [hlast] at ih
    obtain ⟨y, hy⟩ : ∃ y, (g (1 : Fin (n+2))).head? = some y := by
      cases h : g (1 : Fin (n+2)) with
      | nil => exact absurd h (hne _)
      | cons y t => exact ⟨y, rfl⟩
    have hrest : ((List.finRange (n+1)).flatMap fun c => g c.succ).head? = some y := by
      rw [List.finRange_succ, List.flatMap_cons]
      exact head?_append_of hy
    refine ⟨serial_append_of_seam (h1 0) ih.1 ?_, ?_⟩
    · have h := h3 0
      have h0 : (0 : Fin (n+1)).castSucc = 0 := Fin.ext (by simp)
      have h1' : (0 : Fin (n+1)).succ = 1 := Fin.ext (by simp)
      rw [h0, h1'] at h
      exact seam_congr h rfl (hrest.trans hy.symm)
    · rw [List.getLast?_append, ih.2]
      cases hg : (g (Fin.last (n+1))).getLast? with
      | none =>
        exfalso
        exact hne _ (List.getLast?_eq_none_iff.mp hg)
      | some z => rfl

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Lift.PaintChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- Every move after the first bonds to its predecessor: index form. -/
theorem bondChain_index : ∀ (ms : List SMove), BondChain ms →
    ∀ (k : ℕ) (hk : k + 1 < ms.length), Bonds (ms[k]'(by omega)) (ms[k + 1]'hk)
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | _ :: _ :: _, h, 0, _ => h.1
  | a :: b :: rest, h, k + 1, hk => by
      have hk' : k + 1 < (b :: rest).length := by simpa using hk
      simpa only [List.getElem_cons_succ] using bondChain_index (b :: rest) h.2 k hk'

end Tile.Construction.Passes.Lift.PaintChain

namespace Tile.Construction.Passes.Lift.PaintChain.MoveMap

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- A positive bond of the source glue between adjacent moves is carried. -/
theorem bonds (F : MoveMap G) (a b : PhysicalMove 3 L) (e : Direction 3)
    (hpos : nbr a.1 e = b.1) (hb : 0 < bondStrength G.interactionLaw a.2 b.2 e) :
    Bonds (F.apply a) (F.apply b) :=
  ⟨F.dir e, by rw [apply_fst, apply_fst, ← F.nbr_eq, hpos], F.bond_pos a.2 b.2 e hb⟩

@[simp] theorem relabel_apply (g : L → String) (m : PhysicalMove 3 L) :
    (relabel (G := G) g).apply m = (m.1, GlueLift.liftTile g m.2) := rfl

@[simp] theorem rotate_apply (q : QuarterTurn) (m : SMove) :
    (rotate q).apply m = (q.rotatePosition m.1, Tile.ATAM.rotateTile q m.2) := rfl

@[simp] theorem translate_apply (v : Position 3) (m : SMove) :
    (translate v).apply m = (Position.translate v m.1, m.2) := rfl

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

end Good

end Tile.Construction.Passes.Lift.PaintChain



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationParents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun NativeFrame SourcePiece Engine columnOrigin delayTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- One checked station step supplies the *positive source bond*. It is
obtained from indexedIncoming and canonical index soundness, not merely
from adjacency, or from a fabricated GoodStep certificate. -/
theorem localStep_positive
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    {B : Finset (Position 3)} {a b : PhysicalMove 3 L}
    {out : Direction 3}
    (h : LocalStepOK S index B ⟨a, out, b⟩) :
    ∃ e : Direction 3,
      nbr a.1 e = b.1 ∧
      0 < bondStrength S.glue.interactionLaw a.2 b.2 e := by
  obtain ⟨hpos, _, hrecv, _⟩ := h
  refine ⟨out, hpos, ?_⟩
  have hm : b.2 ∈ incomingTiles S a.2 out := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex a.2 out]
    rw [hrecv]
    exact Finset.mem_singleton_self _
  have hb := (mem_incomingTiles.mp hm).2
  rw [← bondStrength_reverse]
  simpa only [bondStrength, Direction.opposite_opposite] using hb

/-- Generic RouteOK recursion, preserving its source occupancy update.
Each adjacent source step is mapped by a genuine positive-bond MoveMap. -/
theorem routeOK_bondChain
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    (F : Tile.Construction.Passes.Lift.PaintChain.MoveMap S.glue) :
    ∀ (B : Finset (Position 3)) (route : List (PhysicalMove 3 L)),
      RouteOK S index B route →
      Tile.Construction.Passes.Lift.PaintChain.BondChain (route.map F.apply)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | B, a :: b :: rest, h => by
      obtain ⟨out, hstep⟩ := h.1
      obtain ⟨e, hp, hb⟩ :=
        localStep_positive S index hindex hstep
      exact ⟨F.bonds a b e hp hb,
        routeOK_bondChain S index hindex F
          (insert a.1 B) (b :: rest) h.2⟩

/-- Facewise equality with the installed DELAY renderer. The fixed source
gate's taggedSpell tag (possibly F1) is retained by boundaryRendered.
This is not plainTile, nor Tile.Construction.Frames.Frozen.tile of an untagged String tile. -/
theorem rotated_delay_tile (j : Fin 4)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow j.val)
      (GlueLift.liftTile
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) t) =
    delayTile j t := by
  funext e
  change (t ((Tile.Construction.Native.QT.rhoPow j.val).inverse.rotateDirection e)).map
    (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) =
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j t e
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  rfl

/-- Exactly the expression emitted by the real SourcePiece and placed:
the *tile* is delayTile f.turn; the *position* includes columnOrigin before
outer rotation/translation. No modification of its six-face function. -/
theorem delayFrameMap_apply
    (f : NativeFrame) (v : Position 3)
    (m : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label) :
    (delayFrameMap f v).apply m =
      (f.place (Position.translate v m.1), delayTile f.turn m.2) := by
  simp only [delayFrameMap, Tile.Construction.Passes.Lift.PaintChain.MoveMap.comp_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.rotate_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.relabel_apply]
  rw [rotated_delay_tile]
  rfl

theorem bondChain_serial (l : List Tile.Construction.Passes.Lift.PaintChain.SMove)
    (hc : Tile.Construction.Passes.Lift.PaintChain.BondChain l) :
    Serial l := by
  intro i hi
  obtain ⟨e, hp, hb⟩ :=
    Tile.Construction.Passes.Lift.PaintChain.bondChain_index l hc i hi
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
      ((l[i]'(by omega)).2 e) ((l[i + 1]'hi).2 e.opposite) at hb
  obtain ⟨g, hleft, hright, _⟩ :=
    (GluePhysics.bond_pos_iff _ _ _).mp hb
  refine Tile.Construction.Intake.DeliveryLinks.sLink_of_port e.opposite ?_ g hright ?_
  · change nbr (l[i + 1]'hi).1 e.opposite = (l[i]'(by omega)).1
    rw [← hp]
    exact nbr_nbr_opposite _ _
  · simpa only [Direction.opposite_opposite] using hleft

theorem delayStation_serial (run : DelayRun)
    (c : Fin run.word.bits.length) (f : NativeFrame) :
    Serial (placed f ((SourcePiece.delayStation run c).moves f.turn)) := by
  let s := Engine.stateAt (.delay run.initial) run.word.bits c.val
  let b := run.word.bits[c.val]'c.isLt
  let station := Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity s b
  let off := columnOrigin run.word.bits.length c.val

  -- The reference U4 theorem is independent of the final blocker flag.
  -- Choose false; this is not an assumption on the original DELAY run.
  have hr :
      RouteOK refDly (canonicalIndex refDly.tileSet)
        (Tile.Construction.Passes.Delay.StationRoute.stationInitial
          run.mode run.parity s b false) station := by
    have h := Tile.Construction.Passes.Delay.StationRoute.wholeStation_route
      refDly refDly_tileSet refDly_pos
      run.mode run.parity s b false
    rw [Tile.Construction.Passes.Delay.StationRoute.wholeStation_template run.mode run.parity s b]
        at h
    change RouteOK refDly (canonicalIndex refDly.tileSet)
      (Tile.Construction.Passes.Delay.StationRoute.stationInitial
        run.mode run.parity s b false) station at h
    exact h

  -- Construct source positive bonds from the actual indexed RouteOK,
  -- then map the FULL tiles through the original installed renderer.
  have hc : Tile.Construction.Passes.Lift.PaintChain.BondChain
      (station.map (delayFrameMap f off).apply) :=
    routeOK_bondChain refDly (canonicalIndex refDly.tileSet)
      (canonicalIndex_checkB refDly.tileSet)
      (delayFrameMap f off) _ _ hr

  have hlist :
      station.map (delayFrameMap f off).apply =
        placed f ((SourcePiece.delayStation run c).moves f.turn) := by
    simp only [placed,SourcePiece.moves,List.map_map]
    change station.map (delayFrameMap f off).apply =
      station.map (fun m => (f.place (Position.translate off m.1),delayTile f.turn m.2))
    apply List.map_congr_left
    intro m hm
    exact delayFrameMap_apply f off m

  have hs : Serial (station.map (delayFrameMap f off).apply) :=
    bondChain_serial _ hc
  rw [hlist] at hs
  exact hs

/-- A source DELAY face match keeps both full rendered tiles and the
original native frame. This includes the gate's exceptional frame tag. -/
theorem delay_frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) (e : Direction 3)
    (hp : nbr pa e=pb) (l : Tile.Construction.Passes.Delay.Core.Label)
    (ha : ta e=some l) (hb : tb e.opposite=some l) :
    SLink (f.place pa,delayTile f.turn ta) (f.place pb,delayTile f.turn tb) := by
  have hbond : 0 < bondStrength refDly.glue.interactionLaw ta tb e := by
    change 0 < refDly.glue.bond (ta e) (tb e.opposite)
    rw [ha,hb,GluePhysics.bond_same]
    exact refDly_pos l
  have hm := (delayFrameMap f 0).bonds (pa,ta) (pb,tb) e hp hbond
  have hs := bondChain_serial
    [(delayFrameMap f 0).apply (pa,ta),(delayFrameMap f 0).apply (pb,tb)] ⟨hm,trivial⟩
    0 (by simp)
  change SLink ((delayFrameMap f 0).apply (pa,ta))
    ((delayFrameMap f 0).apply (pb,tb)) at hs
  simpa only [delayFrameMap_apply,Position.translate,zero_add] using hs

end

end Tile.Construction.Passes.Delay.StationParents



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.Tail

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

/-- The retained control after concatenation is the suffix run from the
retained prefix control, for the original bit-level source recursion. -/
theorem bitRun_state_append {State : Type} (delta : State → Bool → Bool × State)
    (s : State) (xs ys : List Bool) :
    (bitRun delta s (xs ++ ys)).2 = (bitRun delta (bitRun delta s xs).2 ys).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih => exact ih (delta s b).2

end Travel

/-- A nonempty finite list of serial blocks with consecutive seams retains
the exact last block's endpoint. -/
theorem serial_blocks {L : Nat} (hL : 0 < L) (g : Fin L → List Move)
    (hs : ∀ c, Serial (g c)) (hne : ∀ c, g c ≠ [])
    (hseam : ∀ i j : Fin L, i.val+1=j.val → Tile.Construction.Passes.Fup.Links.Seam (g i) (g j)) :
    Serial ((List.finRange L).flatMap g) ∧
      ∀ c : Fin L, c.val+1=L → ((List.finRange L).flatMap g).getLast?=(g c).getLast? := by
  cases L with
  | zero => omega
  | succ n =>
    have h := Tile.Construction.Passes.Fup.Links.serial_flatMap_succ n g hs hne
      (fun c => hseam c.castSucc c.succ rfl)
    refine ⟨h.1,?_⟩
    intro c hc
    have he : c=Fin.last n := Fin.ext (by simp only [Fin.val_last];omega)
    rw [he]
    exact h.2

/-- Every original engine advances its retained prefix control by its
literal next transition. -/
theorem engine_stateAt_next (m : Engine) (bits : List Bool) (c : Nat) (hc : c < bits.length) :
    Engine.stateAt m bits (c+1)=(m.delta (Engine.stateAt m bits c) (bits[c]'hc)).2 := by
  simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt]
  rw [List.take_succ_eq_append_getElem hc,Travel.bitRun_state_append]
  rfl

/-- The exact DELAY station begins with its reader LU. -/
theorem delay_station_head (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (s : Tile.Construction.Passes.Delay.Control.DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Station.stationPiece mode p s b).head?=
      some (Tile.Checker.TreeStock.pos (-1) 1 1,Tile.Construction.Passes.Delay.Reader.readerTile
          mode p s b .lu) := rfl

/-- The exact DELAY station ends at its full fork tile. -/
theorem delay_station_last (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (s : Tile.Construction.Passes.Delay.Control.DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Station.stationPiece mode p s b).getLast?=
      some (Tile.Checker.TreeStock.pos 31 1 0,Tile.Construction.Passes.Delay.Station.forkTile mode p
          s b) := by
  simp only [Tile.Construction.Passes.Delay.Station.stationPiece,List.getLast?_append,
      List.getLast?_singleton,
    Option.some_or]

/-- The actual first full rendered tile of a placed DELAY source station. -/
theorem delayStation_head (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (c : Fin run.word.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.delayStation run c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length c.val)
          (Tile.Checker.TreeStock.pos (-1) 1 1)),
        Tile.Construction.Passes.Out.OutgoingSource.delayTile f.turn
            (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.parity
          (Engine.stateAt (.delay run.initial) run.word.bits c.val)
              (run.word.bits[c.val]'c.isLt) .lu)) := by
  simp only [SourcePiece.moves,placed,List.head?_map]
  rw [delay_station_head run.mode run.parity
    (Engine.stateAt (.delay run.initial) run.word.bits c.val) (run.word.bits[c.val]'c.isLt)]
  rfl

/-- The actual final full rendered tile of a placed DELAY source station. -/
theorem delayStation_last (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (c : Fin run.word.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.delayStation run c).moves f.turn)).getLast?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length c.val)
          (Tile.Checker.TreeStock.pos 31 1 0)),
        Tile.Construction.Passes.Out.OutgoingSource.delayTile f.turn
            (Tile.Construction.Passes.Delay.Station.forkTile run.mode run.parity
          (Engine.stateAt (.delay run.initial) run.word.bits c.val)
              (run.word.bits[c.val]'c.isLt))) := by
  simp only [SourcePiece.moves,placed,List.getLast?_map]
  rw [delay_station_last run.mode run.parity
    (Engine.stateAt (.delay run.initial) run.word.bits c.val) (run.word.bits[c.val]'c.isLt)]
  rfl

/-- Actual DELAY prefix controls and complete rendered fork/LU tiles
supply every consecutive column seam. -/
theorem delayStation_seam (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (i j : Fin run.word.bits.length) (hij : i.val+1=j.val) (f : NativeFrame) :
    Tile.Construction.Passes.Fup.Links.Seam (placed f ((SourcePiece.delayStation run i).moves
        f.turn))
      (placed f ((SourcePiece.delayStation run j).moves f.turn)) := by
  intro a b ha hb
  rw [delayStation_last] at ha
  rw [delayStation_head] at hb
  cases ha
  cases hb
  have hstate : Engine.stateAt (.delay run.initial) run.word.bits j.val=
      (Tile.Construction.Passes.Delay.Control.delta (Engine.stateAt (.delay run.initial)
          run.word.bits i.val)
        (run.word.bits[i.val]'i.isLt)).2 := by
    rw [←hij]
    exact engine_stateAt_next (.delay run.initial) run.word.bits i.val i.isLt
  rw [hstate]
  have hp : nbr (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
      run.word.bits.length i.val)
      (Tile.Checker.TreeStock.pos 31 1 0)) Tile.Checker.TreeStock.zp=
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length j.val)
        (Tile.Checker.TreeStock.pos (-1) 1 1) := by
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq i.isLt,
        Tile.Construction.Passes.Fup.Links.columnOrigin_eq j.isLt]
    funext a
    fin_cases a <;> simp [nbr,Position.translate_apply,Tile.Checker.TreeStock.pos,
      Tile.Checker.TreeStock.zp,Direction.step,AxisSign.coefficient,Pi.single_apply] <;> omega
  have hd : Tile.Checker.TreeStock.zp.opposite=Tile.Checker.TreeStock.zm := by decide
  refine Tile.Construction.Passes.Delay.StationParents.delay_frame_sLink f _ _ _ _
      Tile.Checker.TreeStock.zp hp
    (.north run.mode (.lo run.parity
      (Tile.Construction.Passes.Delay.Control.delta (Engine.stateAt (.delay run.initial)
          run.word.bits i.val)
        (run.word.bits[i.val]'i.isLt)).2 3)) ?_ ?_
  · rw [Tile.Construction.Passes.Delay.Station.fork_next_launch run.mode run.parity
      (Engine.stateAt (.delay run.initial) run.word.bits i.val) (run.word.bits[i.val]'i.isLt)]
    rfl
  · rw [hd]
    rfl

/-- All columns of the original DELAY word form one serial list, retaining
the actual last-column endpoint. -/
theorem delayStations_serial_proof (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (f : NativeFrame)
    (hL : 0 < run.word.bits.length) :
    Serial ((List.finRange run.word.bits.length).flatMap fun c =>
        placed f ((SourcePiece.delayStation run c).moves f.turn)) ∧
      ∀ c : Fin run.word.bits.length, c.val+1=run.word.bits.length →
        ((List.finRange run.word.bits.length).flatMap fun j =>
          placed f ((SourcePiece.delayStation run j).moves f.turn)).getLast?=
        (placed f ((SourcePiece.delayStation run c).moves f.turn)).getLast? := by
  refine serial_blocks hL _
      (fun c => Tile.Construction.Passes.Delay.StationParents.delayStation_serial run c f) ?_
    (fun i j hij => delayStation_seam run i j hij f)
  intro c
  exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head? (delayStation_head run c f)

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

end

end Tile.Construction.Arm.Parents



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Arm in
open Tile.Construction.Arm.Parents in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile) in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile) in
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit) in
open Tile.Construction.Select.PrefixEffect (OutputPath) in
open Tile.Construction.Select.Tail in
open Tile.Construction.Intake.DeliveryMoves (placed) in
open Tile.Construction.Passes.Lift.PaintChain in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Family.SelectKeyedRoute (Port tailStep) in
open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove) in
theorem solution :
    ∀ (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (f : NativeFrame)
    (hL : 0 < run.word.bits.length),
    Serial ((List.finRange run.word.bits.length).flatMap fun c =>
        placed f ((SourcePiece.delayStation run c).moves f.turn)) ∧
      ∀ c : Fin run.word.bits.length, c.val+1=run.word.bits.length →
        ((List.finRange run.word.bits.length).flatMap fun j =>
          placed f ((SourcePiece.delayStation run j).moves f.turn)).getLast?=
        (placed f ((SourcePiece.delayStation run c).moves f.turn)).getLast? :=
  @Tile.Construction.Arm.Parents.delayStations_serial_proof
end
