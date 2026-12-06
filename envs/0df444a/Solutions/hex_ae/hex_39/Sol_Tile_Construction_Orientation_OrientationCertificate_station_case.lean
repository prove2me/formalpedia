-- Prove2me | solution 1 for Tile.Construction.Orientation.OrientationCertificate.station_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T17:50:33.130586+00:00
-- url     : https://prove2.me/submissions/79551c91-8622-4f16-ba89-41dbc0c0991a

import Theorems.hex_97.hex_3f.Thm_Tile_Construction_Prefix_GuideFork_station_postReader_routeOK
import Theorems.hex_a0.hex_91.Thm_Tile_Construction_Prefix_RouteOwnership_route_owned
import Theorems.hex_9f.hex_0a.Thm_Tile_Construction_Family_OwnedSourceClosed_inc_zp
import Definitions.hex_7f.hex_3e.Def_Tile_Construction_Orientation_OrientationCertificate
import Theorems.hex_d0.hex_4e.Thm_Tile_Construction_Prefix_StationRoute_face_cases
import Theorems.hex_08.hex_ff.Thm_Tile_Construction_Prefix_StationContact_base_yp
import Theorems.hex_94.hex_a0.Thm_Tile_Construction_Prefix_StationContact_fork_mem_U5
import Theorems.hex_45.hex_bd.Thm_Tile_Construction_Prefix_StationRoute_fork_input
import Theorems.hex_86.hex_bf.Thm_Tile_Construction_Prefix_StationContact_star_out

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.Transition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.State

theorem trigger_iff (s : State) (b : Bool) :
    isTrigger s b = true ↔
      ∃ p : Prefix bodyWords, s = .body p ∧ p.1 = [false, false] ∧ b = false := by
  cases s <;> simp [isTrigger]

end Tile.Construction.Prefix.Transition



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

-- source: Tile.Checker.FiniteSingletonRouteNodup
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : Nat} {Label : Type*} [DecidableEq Label]

/-- Every cell after the first avoids the initial occupied region. The first
cell is deliberately excluded because RouteOK specifies only outgoing edges. -/
theorem routeOK_tail_avoids (S : System d Label) (index : PortIndex d Label)
    (moves : List (PhysicalMove d Label)) (occupied : Finset (Position d))
    (h : RouteOK S index occupied moves) :
    ∀ m ∈ moves.tail, m.1 ∉ occupied := by
  induction moves generalizing occupied with
  | nil => simp
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons next tail =>
      obtain ⟨⟨e,hl⟩,hr⟩ := h
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hl.2.1
      · exact fun ho => ih (insert first.1 occupied) hr m hm (Finset.mem_insert_of_mem ho)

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

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Prefix.ResetReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ResetReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.PrefixStructuralReader (Label GuidePort)

open Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.WorkingReset (resetEntry headTile)

open Tile.Construction.Prefix.Return (ym)

/-- Each constructor is a real rawStorePiece role, before any shift. -/
theorem rawStoreRole_mem (r : StorePathRole) :
    rawStoreRoleCell r ∈ Tile.Construction.Prefix.Store.rawStorePiece true r.1.1 r.1.2 := by
  obtain ⟨sb,a⟩ := r
  cases a with
  | inl a =>
      cases a <;> simp [Tile.Construction.Prefix.Store.rawStorePiece, rawStoreRoleCell,
          storeInitialCell]
  | inr a =>
      cases a with
      | inl i =>
          unfold Tile.Construction.Prefix.Store.rawStorePiece
          apply List.mem_append_left
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨i, by simp, rfl⟩
      | inr a =>
          unfold Tile.Construction.Prefix.Store.rawStorePiece
          apply List.mem_append_right
          exact List.getElem_mem (storeTerminalIndex a).isLt

/-- Source membership preserves the store bridge insertion predicate. -/
theorem shiftedStoreRole_mem (r : ShiftedStoreRole) :
    shiftedStoreRoleCell r ∈ Tile.Construction.Prefix.StationShift.shiftedStorePiece true
      (storeRoleInput r).1 (storeRoleInput r).2 := by
  cases r with
  | inl r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r, rawStoreRole_mem r, ?_⟩
      cases hc : rawStoreRoleCell r with
      | mk q t =>
          dsimp only
          split_ifs <;> simp [shiftedStoreRoleCell, storeRoleInput, hc]
  | inr r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r.val, rawStoreRole_mem r.val, ?_⟩
      simp only [storeRoleInput, r.property, if_true, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl rfl

end Tile.Construction.Prefix.ResetReceivers



end

-- source: Tile.Construction.Prefix.OddCoverage
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.Spelling

/-- Every raw odd store source occurrence has a semantic role with the same
state/input and the same position and physical tile. -/
theorem rawStore_source_role (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Tile.Construction.Prefix.Store.rawStorePiece true s b) :
    ∃ a : StoreAtom (s,b), rawStoreRoleCell ⟨(s,b),a⟩ = (q,t) := by
  unfold Tile.Construction.Prefix.Store.rawStorePiece at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp only [if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((h | h) | (h | h))
      · exact ⟨.inl .start, h.symm⟩
      · exact ⟨.inl .second, h.symm⟩
      · exact ⟨.inl .bridgeStart, h.symm⟩
      · exact ⟨.inl .northCorner, h.symm⟩
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact ⟨.inr (.inl i),he⟩
  · simp only [if_true, Tile.Construction.Prefix.Store.oddTerminal,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · exact ⟨.inr (.inr .topDrop),h.symm⟩
    · exact ⟨.inr (.inr .lowerTurn),h.symm⟩
    · exact ⟨.inr (.inr .eastZero),h.symm⟩
    · exact ⟨.inr (.inr .eastOne),h.symm⟩
    · exact ⟨.inr (.inr .eastDrop),h.symm⟩
    · exact ⟨.inr (.inr .returnPort),h.symm⟩

end Tile.Construction.Prefix.OddCoverage



end

-- source: Tile.Construction.Prefix.StationRouteReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRouteReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

theorem wrap_noLN (s : State) (t : PhysicalTile 3 Label)
    (h : NoLN t) : NoLN (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, lnKey] using h e
  · exact h e

theorem rawStore_noLN (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoLN (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro e
  cases a with
  | inl a =>
    cases a <;>
      simp only [rawStoreRoleCell, storeInitialCell, startTile, startSecondTile,
        bridgeStartTile, northCornerTile, Bool.true_eq, ↓reduceIte, tile2] <;>
      split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i =>
      simp only [rawStoreRoleCell, northRunTile, tile2]
      split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell, storeTerminalCell, storeTerminalIndex,
          oddTerminal, List.getElem_cons_zero, List.getElem_cons_succ, tile2] <;>
        dsimp <;>
        simp only [tile2] <;>
        split_ifs <;> rfl

theorem shiftedStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (shiftedStoreTile true s b q t) := by
  intro e
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h e

theorem nativeStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeStoreTile true s b q t) := by
  intro e
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedStore_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoLN (nativeStoreTile true s b q t) := by
  apply nativeStoreTile_noLN
  obtain ⟨⟨q₀,t₀⟩,hm,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q₀ t₀ hm
  have ht : NoLN t₀ := by
    have hh := rawStore_noLN s b a
    rw [ha] at hh
    exact hh
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [storeBridge, tile2]
      split_ifs <;> rfl
    · rcases h with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noLN s b q₀ t₀ ht
  · rcases h with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noLN s b q₀ t₀ ht

theorem returnTile_noLN (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoLN (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedReturn_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoLN (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noLN
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noLN s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noLN s b i

theorem nativeLoTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedLo_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoLN (nativeLoTile true s b q t) := by
  apply nativeLoTile_noLN
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

theorem double_noLN (s : State) (b : Bool) (i : Fin 30) :
    NoLN (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem marker_noLN (s : State) (i : Fin 90) :
    NoLN (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noLN (i : Fin 534) :
    NoLN (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noLN (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoLN (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noLN (s : State) (b : Bool) :
    NoLN (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

theorem native_reader_or_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoLN t := by
  simp only [nativePiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedStore_source_noLN s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noLN s b i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noLN s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noLN s b q0 t0 hm

/-- Every actual station source tile is a reader role or avoids the LN
namespace on all faces. Used by targeted physical spelling transport. -/
theorem station_reader_or_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoLN t := by
  simp only [stationPiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_reader_or_noLN s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noLN (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noLN i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noLN s b _ i
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    exact fork_noLN s b

theorem lnPort_key (s : State) : lnKey (lnPort s) = some (true,s,0) := by
  unfold lnPort
  split_ifs <;> rfl

/-- The source reader xm face carries only the LN0 or LN1 reader keys. -/
theorem reader_xm_key (s : State) (b : Bool) (r : Role) :
    (readerTile true s b r xm).bind lnKey =
      match r with
      | .ln => some (true,s,0)
      | .pb => some (true,s,1)
      | _ => none := by
  cases r <;> cases b <;> by_cases ht : hasTail s = true <;>
    simp [readerTile, rawTile, ht, lnKey, xm, xp, ym, yp, zm, zp]

theorem reader_ln_unique (s s' : State) (b b' : Bool) (r : Role)
    (h : readerTile true s' b' r xm = some (lnPort s)) :
    readerTile true s' b' r = readerTile true s b .ln := by
  have hk := congrArg (fun p : Option Label => p.bind lnKey) h
  rw [reader_xm_key] at hk
  simp only [Option.bind_some, lnPort_key] at hk
  cases r <;> simp only [Option.some.injEq, Prod.mk.injEq, true_and,
    reduceCtorEq] at hk
  all_goals first
    | contradiction
    | (obtain ⟨rfl,hi⟩ := hk; rfl)
    | (obtain ⟨hs,hi⟩ := hk; contradiction)

/-- Every source station tile receiving the LU port on xm is the LN tile.
Non-reader source components are eliminated by a namespace projection;
reader roles are classified structurally, preserving physical aliases. -/
theorem station_ln_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm = some (lnPort s)) : t = readerTile true s b .ln := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noLN s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_ln_unique s s' b b' r hf
  · have hh := hn xm
    rw [hf] at hh
    simp [lnPort_key] at hh

/-- Exact first-edge receiving fibre in the entire canonical typed odd
station family. There is no cross-family containment premise. -/
theorem station_ln_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm (some (lnPort s)) =
      {readerTile true s b .ln} := by
  apply Finset.ext
  intro t
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_ln_receiver_unique s b t ht hf
  · intro he
    subst t
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,b,readerPos b .ln,?_⟩
      simp [stationPiece, nativePiece, readerPiece]
    · unfold readerTile rawTile lnPort
      split_ifs <;> simp_all [xm, xp, zm]

theorem pbPort_key (s : State) : lnKey (pbPort s) = some (true,s,1) := by
  unfold pbPort
  split_ifs <;> rfl

theorem reader_pb_unique (s s' : State) (b b' : Bool) (r : Role)
    (h : readerTile true s' b' r xm = some (pbPort s)) :
    readerTile true s' b' r = readerTile true s b .pb := by
  have hk := congrArg (fun p : Option Label => p.bind lnKey) h
  rw [reader_xm_key] at hk
  simp only [Option.bind_some, pbPort_key] at hk
  cases r <;> simp only [Option.some.injEq, Prod.mk.injEq, true_and,
    reduceCtorEq] at hk
  all_goals first
    | contradiction
    | (obtain ⟨rfl,hi⟩ := hk; rfl)
    | (obtain ⟨hs,hi⟩ := hk; contradiction)

/-- The LN-to-PB receiver is unique throughout the original typed station
family, using the same source-component exclusion as the first reader edge. -/
theorem station_pb_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm = some (pbPort s)) : t = readerTile true s b .pb := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noLN s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_pb_unique s s' b b' r hf
  · have hh := hn xm
    rw [hf] at hh
    simp [pbPort_key] at hh

/-- Exact second-edge receiving fibre, scoped to the canonical typed odd
station stock rather than any extended runtime inventory. -/
theorem station_pb_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm (some (pbPort s)) =
      {readerTile true s b .pb} := by
  apply Finset.ext
  intro t
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_pb_receiver_unique s b t ht hf
  · intro he
    subst t
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,b,readerPos b .pb,?_⟩
      simp [stationPiece, nativePiece, readerPiece]
    · unfold readerTile rawTile pbPort
      split_ifs <;> simp_all [xm, xp, zm]

end Tile.Construction.Prefix.StationRouteReceivers



end

-- source: Tile.Construction.Prefix.ReaderRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

theorem wrap_noInput (s : State) (t : PhysicalTile 3 Label)
    (h : NoInput t) : NoInput (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, inputKey] using h e
  · exact h e

theorem rawStore_noInput (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoInput (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro e
  cases a with
  | inl a =>
    cases a <;>
      simp only [rawStoreRoleCell, storeInitialCell, startTile, startSecondTile,
        bridgeStartTile, northCornerTile, Bool.true_eq, ↓reduceIte, tile2] <;>
      split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i =>
      simp only [rawStoreRoleCell, northRunTile, tile2]
      split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell, storeTerminalCell, storeTerminalIndex,
          oddTerminal, List.getElem_cons_zero, List.getElem_cons_succ, tile2] <;>
        dsimp <;>
        simp only [tile2] <;>
        split_ifs <;> rfl

theorem shiftedStoreTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (shiftedStoreTile true s b q t) := by
  intro e
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h e

theorem nativeStoreTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeStoreTile true s b q t) := by
  intro e
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

theorem shiftedStore_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoInput (nativeStoreTile true s b q t) := by
  apply nativeStoreTile_noInput
  obtain ⟨⟨q₀,t₀⟩,hm,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q₀ t₀ hm
  have ht : NoInput t₀ := by
    have hh := rawStore_noInput s b a
    rw [ha] at hh
    exact hh
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [storeBridge, tile2]
      split_ifs <;> rfl
    · rcases h with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noInput s b q₀ t₀ ht
  · rcases h with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noInput s b q₀ t₀ ht

theorem returnTile_noInput (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoInput (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

theorem shiftedReturn_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoInput (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noInput
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noInput s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noInput s b i

theorem nativeLoTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

theorem shiftedLo_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoInput (nativeLoTile true s b q t) := by
  apply nativeLoTile_noInput
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

theorem double_noInput (s : State) (b : Bool) (i : Fin 30) :
    NoInput (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem marker_noInput (s : State) (i : Fin 90) :
    NoInput (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noInput (i : Fin 534) :
    NoInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noInput (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noInput (s : State) (b : Bool) :
    NoInput (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

theorem native_reader_or_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoInput t := by
  simp only [nativePiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedStore_source_noInput s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noInput s b i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noInput s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noInput s b q0 t0 hm

/-- Every actual station source tile is a reader role or avoids the BI/CP/BRANCH/Q/D
namespaces on all faces. Used by targeted physical spelling transport. -/
theorem station_reader_or_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoInput t := by
  simp only [stationPiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_reader_or_noInput s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noInput (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noInput i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noInput s b _ i
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    exact fork_noInput s b

theorem inputLabel_key (s : State) (k : Input) :
    inputKey (inputLabel s k) = some (true,s,k) := by
  cases k <;> unfold inputLabel <;> split_ifs <;> rfl

/-- Tail wrapping preserves this namespace projection. -/
theorem reader_key_raw (s : State) (b : Bool) (r : Role) (e : Direction 3) :
    (readerTile true s b r e).bind inputKey = (rawTile true s b r e).bind inputKey := by
  simp only [readerTile,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  split_ifs
  · cases h : rawTile true s b r e <;> simp [h,inputKey]
  · rfl

theorem reader_bl_unique (s s' : State) (b' : Bool) (r : Role)
    (hf : readerTile true s' b' r zp = some (inputLabel s .bl)) :
    readerTile true s' b' r = receiver s .bl := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> simp [rawTile,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_en_unique (s s' : State) (b' : Bool) (r : Role)
    (hf : readerTile true s' b' r (xm) = some (inputLabel s (.en))) :
    readerTile true s' b' r = receiver s (.en) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b'  <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_branch_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (inputFace (.branch b)) = some (inputLabel s (.branch b))) :
    readerTile true s' b' r = receiver s (.branch b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_back_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (xp) = some (inputLabel s (.back b))) :
    readerTile true s' b' r = receiver s (.back b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_low_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (inputFace (.low b)) = some (inputLabel s (.low b))) :
    readerTile true s' b' r = receiver s (.low b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_receiver_unique (s s' : State) (b' : Bool) (k : Input) (r : Role)
    (hf : readerTile true s' b' r (inputFace k) = some (inputLabel s k)) :
    readerTile true s' b' r = receiver s k := by
  cases k with
  | bl => exact reader_bl_unique s s' b' r hf
  | en => exact reader_en_unique s s' b' r hf
  | branch b => exact reader_branch_unique s s' b' b r hf
  | back b => exact reader_back_unique s s' b' b r hf
  | low b => exact reader_low_unique s s' b' b r hf

/-- Every semantic reader input receives only its source reader role, over the
entire original odd station stock. Each namespace is classified separately. -/
theorem station_reader_receiver_unique (s : State) (k : Input)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (inputFace k) = some (inputLabel s k)) : t=receiver s k := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noInput s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_receiver_unique s s' b' k r hf
  · have hh := hn (inputFace k)
    rw [hf] at hh
    simp [inputLabel_key] at hh

theorem receiver_input (s : State) (k : Input) :
    receiver s k (inputFace k) = some (inputLabel s k) := by
  cases k with
  | bl | en =>
    by_cases hs : hasTail s=true <;>
      simp [receiver,readerTile,rawTile,inputRole,inputBit,inputFace,inputLabel,
        rawInput,hs,xm,xp,ym,yp,zm,zp]
  | branch b | back b | low b =>
    cases b <;> by_cases hs : hasTail s=true <;>
      simp [receiver,readerTile,rawTile,inputRole,inputBit,inputFace,inputLabel,
        rawInput,hs,xm,xp,ym,yp,zm,zp]

/-- Complete typed odd-source fibres for the remaining five reader inputs. -/
theorem station_reader_fibre (s : State) (k : Input) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (inputFace k) (some (inputLabel s k)) =
      {receiver s k} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_reader_receiver_unique s k t ht hf
  · rintro rfl
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,inputBit k,readerPos (inputBit k) (inputRole k),?_⟩
      cases k <;> simp [receiver,stationPiece,nativePiece,readerPiece,inputRole]
    · exact receiver_input s k

end Tile.Construction.Prefix.ReaderRoute



end

-- source: Tile.Construction.Prefix.ReaderSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.ReaderRoute

open Tile.Construction.Prefix.Transition (hasTail)

theorem output_face (s : State) (b : Bool) (k : Edge) :
    readerTile true s b (sourceRole k) (out b k) = some (port s b k) := by
  cases k <;> cases b <;> by_cases hs : Tile.Construction.Prefix.Transition.hasTail s=true <;>
    simp [readerTile,rawTile,sourceRole,out,port,lnPort,pbPort,inputLabel,
      rawInput,hs,xm,xp,ym,yp,zm,zp]

theorem receiving_fibre (s : State) (b : Bool) (k : Edge) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out b k).opposite (some (port s b k)) =
      {readerTile true s b (targetRole k)} := by
  cases k with
  | lu => exact station_ln_fibre s b
  | ln => exact station_pb_fibre s b
  | pb => exact station_reader_fibre s .bl
  | bl => exact station_reader_fibre s .en
  | en =>
    cases b with
    | false =>
      have hop : ym.opposite=yp := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.branch false)
    | true =>
      have hop : yp.opposite=ym := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.branch true)
  | branch => exact station_reader_fibre s (.back b)
  | back =>
    cases b with
    | false =>
      have hop : ym.opposite=yp := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.low false)
    | true =>
      have hop : yp.opposite=ym := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.low true)

theorem next_position (b : Bool) (k : Edge) :
    nbr (readerPos b (sourceRole k)) (out b k) = readerPos b (targetRole k) := by
  cases k <;> cases b <;> decide

theorem next_fresh (b final : Bool) (k : Edge) :
    readerPos b (targetRole k) ∉ occupied b final k := by
  cases k <;> cases b <;> cases final <;> decide

theorem other_faces (s : State) (b final : Bool) (k : Edge)
    (e : Direction 3) (hne : e ≠ out b k) :
    nbr (readerPos b (sourceRole k)) e ∈ occupied b final k ∨
      readerTile true s b (sourceRole k) e = none := by
  rcases e with ⟨axis,sign⟩
  cases k <;> cases b <;> cases final <;> fin_cases axis <;> cases sign
  all_goals first
    | exact False.elim (hne rfl)
    | exact Or.inl (by decide)
    | (right; simp [sourceRole,readerTile,rawTile,xm,xp,ym,yp,zm,zp])

/-- Every edge in the reader prefix satisfies LocalStepOK, including the
read-guard-blocked alternate EN branch, in the entire typed odd station stock. -/
theorem reader_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (k : Edge)
    (hstrength : 0 < S.glue.strength (port s b k)) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied b final k)
      ⟨(readerPos b (sourceRole k),readerTile true s b (sourceRole k)),out b k,
        (readerPos b (targetRole k),readerTile true s b (targetRole k))⟩ := by
  refine ⟨next_position b k,next_fresh b final k,?_,?_⟩
  · change indexedIncoming S _ (readerTile true s b (sourceRole k)) (out b k) = _
    simp only [indexedIncoming,output_face,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup ((out b k).opposite,some (port s b k)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out b k).opposite
            (some (port s b k)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hi,receiving_fibre]
  · intro e he
    rcases other_faces s b final k e he with ho | hb
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (readerTile true s b (sourceRole k)) e = ∅
      rw [indexedIncoming,hb]

/-- RouteOK for the first eight actual station moves, for both exit guards.
The continuation from branchLow into the store remains the next clause. -/
theorem reader_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ k,0 < S.glue.strength (port s b k)) :
    RouteOK S (canonicalIndex S.tileSet) (initialOccupied b final) (readerPiece true s b) := by
  refine ⟨⟨_,reader_localStep S hstock s b final .lu (hstrength .lu)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .ln (hstrength .ln)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .pb (hstrength .pb)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .bl (hstrength .bl)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .en (hstrength .en)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .branch (hstrength .branch)⟩,?_⟩
  exact ⟨⟨_,reader_localStep S hstock s b final .back (hstrength .back)⟩,True.intro⟩

end Tile.Construction.Prefix.ReaderSchedule



end

-- source: Tile.Construction.Prefix.StoreRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

theorem wrap_noStoreInput (s : State) (t : PhysicalTile 3 Label)
    (h : NoStoreInput t) : NoStoreInput (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, storeKey] using h e
  · exact h e

theorem returnTile_noStoreInput (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoStoreInput (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput s t h e

theorem shiftedReturn_source_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noStoreInput
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noStoreInput s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noStoreInput s b i

theorem nativeLoTile_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput s t h e

theorem shiftedLo_source_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoStoreInput (nativeLoTile true s b q t) := by
  apply nativeLoTile_noStoreInput
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

theorem double_noStoreInput (s : State) (b : Bool) (i : Fin 30) :
    NoStoreInput (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem marker_noStoreInput (s : State) (i : Fin 90) :
    NoStoreInput (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noStoreInput (i : Fin 534) :
    NoStoreInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noStoreInput (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoStoreInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noStoreInput (s : State) (b : Bool) :
    NoStoreInput (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

theorem native_source_cases (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ StoreOccurrence s b q t ∨ NoStoreInput t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_map.mp h))
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noStoreInput s b i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noStoreInput s b q0 t0 hm
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noStoreInput s b q0 t0 hm

theorem station_source_cases (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ StoreOccurrence s b q t ∨ NoStoreInput t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases s b q t h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noStoreInput (step s b).2 i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noStoreInput i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noStoreInput s b _ i
  · right; right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noStoreInput s b

theorem startPort_key (s : State) (b : Bool) :
    storeKey (startPort s b)=some (true,s,b,.start) := by
  unfold startPort
  split_ifs <;> rfl

theorem reader_xp_noStoreInput (s : State) (b : Bool) (r : Role) :
    (readerTile true s b r xp).bind storeKey=none := by
  cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,storeKey,hs,xm,xp,ym,yp,zm,zp]

theorem wrap_key (s : State) (t : PhysicalTile 3 Label) (e : Direction 3) :
    (wrapNative s t e).bind storeKey=(t e).bind storeKey := by
  unfold wrapNative
  split_ifs
  · cases h : t e <;> simp [h,storeKey]
  · rfl

theorem native_xp_key (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (v : Parity × State × Bool × StoreTag)
    (h : (nativeStoreTile true s b q t xp).bind storeKey=some v) :
    (t xp).bind storeKey=some v := by
  unfold nativeStoreTile at h
  split_ifs at h
  · simp at h
  · simp [storeKey] at h
  · simpa only [wrap_key] using h

theorem shifted_xp (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) : shiftedStoreTile true s b q t xp=t xp := by
  simp [shiftedStoreTile,xp,yp,ym]

theorem raw_sa_role (s s' : State) (b b' : Bool) (a : StoreAtom (s',b'))
    (h : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) xp).bind storeKey=some (true,s,b,.start)) :
    s'=s ∧ b'=b ∧ a=Sum.inl StoreInitialRole.start := by
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,storeKey,xp,xm,ym,yp,zm,zp] at h
    exact ⟨h.1,h.2,rfl⟩
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,storeKey,xp,ym,yp] at h
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,storeKey,xp,xm,ym,yp,zm,zp] at h

theorem normal_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (t xp).bind storeKey=some (true,s,b,.start)) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (startCell s b).2 := by
  obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
  have hh : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) xp).bind storeKey=some (true,s,b,.start) := by
    rw [ha]
    exact hk
  obtain ⟨hs,hb,hrole⟩ := raw_sa_role s s' b b' a hh
  subst s'; subst b'; subst a
  change (pos 0 (sourceStartY b) 0,startTile true s b)=(q,t) at ha
  cases ha
  rfl

theorem store_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t xp=some (startPort s b)) : t=(startCell s b).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,startPort_key] at hk
  have hk1 := native_xp_key s' b' q1 t1 (true,s,b,.start) hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,xp,ym,yp] at hk1
    · cases hmap
      rw [shifted_xp] at hk1
      exact normal_start_unique s s' b b' q0 t0 hraw hk1
  · cases hmap
    rw [shifted_xp] at hk1
    exact normal_start_unique s s' b b' q0 t0 hraw hk1

/-- The full odd station stock has only the actual patched store-start tile
receiving SA on xp. Reader SA outputs are on xm and cannot be receivers. -/
theorem station_start_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xp=some (startPort s b)) : t=(startCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have h := reader_xp_noStoreInput s' b' r
    rw [hf] at h
    simp [startPort_key] at h
  · exact store_start_unique s s' b b' q t hs hf
  · have h := hn xp
    rw [hf] at h
    simp [startPort_key] at h

theorem startCell_faces (s : State) (b : Bool) :
    (startCell s b).2=wrapNative s (startTile true s b) := by
  have hs : ∀ z : Int,pos 0 (sourceStartY b) 0 ≠ pos (storeX true) z 2 := by
    intro z he
    have hx := congrArg (fun q : Position 3 => q 0) he
    simp [pos,storeX] at hx
  have hn : northShift (sourceStoreY (step s b).1) (pos 0 (sourceStartY b) 0) ≠
      storeSite s b := by
    intro he
    have hx := congrArg (fun q : Position 3 => q 0) he
    simp [northShift,storeSite,pos] at hx
  ext e
  simp [startCell,nativeStoreTile,shiftedStoreTile,hs,hn]

theorem startCell_input (s : State) (b : Bool) :
    (startCell s b).2 xp=some (startPort s b) := by
  rw [startCell_faces]
  unfold wrapNative startPort
  split_ifs <;> simp [startTile,tile2,xp,xm]

theorem startCell_mem (s : State) (b : Bool) :
    (startCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(startCell s b).1,?_⟩
  have hrole := shiftedStoreRole_mem (Sum.inl (⟨(s,b),Sum.inl StoreInitialRole.start⟩ :
      StorePathRole))
  have hmap : ((startCell s b).1,(startCell s b).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

/-- Exact source fibre at the reader/store seam, including every station
summand and the final shifted/native store patches. -/
theorem station_start_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xp (some (startPort s b)) =
      {(startCell s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_start_receiver_unique s b t ht hf
  · rintro rfl
    exact ⟨startCell_mem s b,startCell_input s b⟩

/-- The dependent run length ends exactly one cell below the source crossing. -/
theorem northRun_height (b w : Bool) :
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w := by
  cases b <;> cases w <;> decide

end Tile.Construction.Prefix.StoreRoute



end

-- source: Tile.Construction.Prefix.StoreSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.ResetReceivers

theorem start_position (s : State) (b : Bool) :
    (startCell s b).1 = pos 0 (sourceStartY b) 0 := by
  cases b with
  | false => cases hw : (step s false).1 <;>
      simp [startCell,northShift,sourceStartY,sourceStoreY,hw,pos]
  | true => cases hw : (step s true).1 <;>
      simp [startCell,northShift,sourceStartY,sourceStoreY,hw,pos]

theorem low_output (s : State) (b : Bool) :
    readerTile true s b .branchLow xm = some (startPort s b) := by
  cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,startPort,hs,xm,xp,ym,yp,zm,zp]

/-- First store edge in the complete typed odd source inventory. The parent
branchBack cell is occupied; no other face of branchLow is live. -/
theorem store_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : 0<S.glue.strength (startPort s b)) :
    LocalStepOK S (canonicalIndex S.tileSet) (entryOccupied b final)
      ⟨(readerPos b .branchLow,readerTile true s b .branchLow),xm,startCell s b⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (readerPos b .branchLow) xm=(startCell s b).1
    rw [start_position]
    cases b <;> decide
  · change (startCell s b).1 ∉ entryOccupied b final
    rw [start_position]
    cases b <;> cases final <;> decide
  · change indexedIncoming S _ (readerTile true s b .branchLow) xm = _
    simp only [indexedIncoming,low_output,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup (xp,some (startPort s b)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre xp (some (startPort s b)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    change (canonicalIndex S.tileSet).lookup (xp,some (startPort s b)) = _
    rw [hi,station_start_fibre]
  · intro e he
    by_cases hp : e=(if b then ym else yp)
    · left
      subst e
      have hn : nbr (readerPos b .branchLow) (if b then ym else yp)=readerPos b .branchBack := by
        cases b <;> decide
      change nbr (readerPos b .branchLow) (if b then ym else yp) ∈ entryOccupied b final
      rw [hn]
      exact Finset.mem_insert_self _ _
    · right
      have hb : readerTile true s b .branchLow e=none := by
        simp [readerTile,rawTile,he,hp]
      change indexedIncoming S _ (readerTile true s b .branchLow) e=∅
      rw [indexedIncoming,hb]

/-- Source order of the entire native odd store summand. The crossing inserts
bridge before topDrop, while every dependent north-run index occurs once. -/
theorem store_source_schedule (s : State) (b : Bool) :
    (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) =
      initialRoles.map (initialCell s b) ++
      (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
      [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
  let rawRun := fun (i : Fin (northRunCount b (step s b).1)) =>
    rawStoreRoleCell ⟨(s,b),Sum.inr (Sum.inl i)⟩
  let trans := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    let y := sourceStoreY (step s b).1
    let shifted := (northShift y qt.1,shiftedStoreTile true s b qt.1 qt.2)
    if qt.1=pos (storeX true) y 2 then [storeBridge true s b,shifted] else [shifted]
  let native := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    (qt.1,nativeStoreTile true s b qt.1 qt.2)
  have hraw : rawStorePiece true s b = initialRoles.map (storeInitialCell (s,b)) ++
      (List.finRange (northRunCount b (step s b).1)).map rawRun ++
      terminalRoles.map (storeTerminalCell (s,b)) := by
    simp [rawStorePiece,initialRoles,terminalRoles,storeInitialCell,storeTerminalCell,
      storeTerminalIndex,oddTerminal,rawRun,rawStoreRoleCell,storeX,List.append_assoc]
  have hn (k : StoreInitialRole) : (storeInitialCell (s,b) k).1 ≠
      pos (storeX true) (sourceStoreY (step s b).1) 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    have hqy : (storeInitialCell (s,b) k).1 1=sourceStartY b := by cases k <;> rfl
    change (storeInitialCell (s,b) k).1 1=sourceStoreY (step s b).1 at hy
    rw [hqy] at hy
    have hlt : ∀ x w : Bool,sourceStartY x<sourceStoreY w := by decide
    exact (ne_of_lt (hlt b (step s b).1)) hy
  have hinit : ((initialRoles.map (storeInitialCell (s,b))).flatMap trans).map native =
      initialRoles.map (initialCell s b) := by
    simp [initialRoles,trans,native,hn .start,hn .second,hn .bridgeStart,hn .northCorner,
        initialCell]
  have hrunCell (i : Fin (northRunCount b (step s b).1)) :
      (trans (rawRun i)).map native=[northCell s b i] := by
    have hn : (rawRun i).1 ≠ pos (storeX true) (sourceStoreY (step s b).1) 2 := by
      intro he
      have hy := congrArg (fun p : Position 3 => p 1) he
      change sourceStartY b+1+(i.val : Int)=sourceStoreY (step s b).1 at hy
      have hh := northRun_height b (step s b).1
      have hi := i.isLt
      omega
    simp [trans,hn,native,northCell,rawRun]
  have hrun : (((List.finRange (northRunCount b (step s b).1)).map rawRun).flatMap trans).map
      native =
      (List.finRange (northRunCount b (step s b).1)).map (northCell s b) := by
    simp only [List.flatMap_map,List.map_flatMap,hrunCell]
    generalize List.finRange (northRunCount b (step s b).1)=xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simpa using congrArg (List.cons (northCell s b i)) ih
  have hterminal : ((terminalRoles.map (storeTerminalCell (s,b))).flatMap trans).map native =
      [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
    simp [terminalRoles,trans,native,storeTerminalCell,storeTerminalIndex,oddTerminal,
      terminalCell,bridgeCell,storeX,pos]
  change ((rawStorePiece true s b).flatMap trans).map native = _
  rw [hraw,List.flatMap_append,List.flatMap_append,List.map_append,List.map_append]
  rw [hinit,hrun,hterminal]
  simp [List.append_assoc]

end Tile.Construction.Prefix.StoreSchedule



end

-- source: Tile.Construction.Prefix.StoreComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

/-- Join two checked routes at their common endpoint, inserting only the
strict prefix of the first route into the second route's occupied set. -/
theorem route_join (S : System 3 Label) (index : PortIndex 3 Label)
    (xs ys : List (Position 3 × PhysicalTile 3 Label))
    (middle : Position 3 × PhysicalTile 3 Label) (occupied : Finset (Position 3))
    (hfirst : RouteOK S index occupied (xs ++ [middle]))
    (hsecond : RouteOK S index
      (xs.foldl (fun o m => insert m.1 o) occupied) (middle :: ys)) :
    RouteOK S index occupied (xs ++ middle :: ys) := by
  induction xs generalizing occupied with
  | nil => exact hsecond
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨hfirst.1,hsecond⟩
    | cons b xs => exact ⟨hfirst.1,ih _ hfirst.2 hsecond⟩

end Tile.Construction.Prefix.StoreComposition



end

-- source: Tile.Construction.Prefix.DoubleComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreComposition Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.DoubleSchedule

theorem storePrefix_endpoint (s : State) (b : Bool) :
    storePrefix s b ++ [terminalCell s b .returnPort] =
      initialRoles.map (initialCell s b) ++
        (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
        [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
  simp [storePrefix,terminalRoles,List.append_assoc]

end Tile.Construction.Prefix.DoubleComposition



end

-- source: Tile.Construction.Prefix.ReturnPath
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnPath

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers

/-- The semantic role list reproduces the source order and final patches. -/
theorem nativeSource_roles (s : State) (b : Bool) :
    nativeSource s b=(roles s b).map roleCell := by
  simp only [nativeSource,shiftedReturnPiece,roles,List.map_flatMap]
  congr 1
  funext i
  by_cases hc : crossesDown true (step s b).1 i=true
  · simp only [hc,if_true,dif_pos,List.map_cons,List.map_nil]
    rfl
  · simp only [hc,Bool.false_eq_true,if_false,dif_neg,List.map_cons,List.map_nil]
    rfl

/-- Source identity includes the final LO patch; it adds no continuation beyond LO. -/
theorem nativeSchedule_roles (s : State) (b : Bool) :
    nativeSchedule s b=(roles s b).map roleCell ++ [loCell s b] := by
  rw [nativeSchedule,nativeSource_roles]
  rfl

end Tile.Construction.Prefix.ReturnPath



end

-- source: Tile.Construction.Prefix.ReturnOrder
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnOrder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ResetReceivers

/-- Pure source-order identity; payloads remain abstract, so no states or
physical tiles are enumerated to establish the flatMap order. -/
theorem flatMap_order {α : Type} (w : Bool) (path : Fin (returnPoints true w).length → α)
    (bridge lo : α) :
    ((List.finRange (returnPoints true w).length).flatMap fun i =>
      if crossesDown true w i then [path i,bridge] else [path i]) ++ [lo]=
    List.ofFn (ordered w path bridge lo) := by
  cases w <;> rfl

/-- The explicit source-indexed schedule is exactly the original two patched
source lists, including the one inserted bridge and retained LO endpoint. -/
theorem nativeSchedule_order (s : State) (b : Bool) :
    nativeSchedule s b=List.ofFn (move s b) := by
  rw [nativeSchedule_roles]
  have hm : (roles s b).map roleCell=
      (List.finRange (returnPoints true (step s b).1).length).flatMap (fun i =>
        if crossesDown true (step s b).1 i then [pathCell s b i,bridgeCell s b]
        else [pathCell s b i]) := by
    simp only [roles,List.map_flatMap]
    congr 1
    funext i
    split_ifs <;> rfl
  rw [hm]
  exact flatMap_order (step s b).1 (pathCell s b) (bridgeCell s b) (loCell s b)

end Tile.Construction.Prefix.ReturnOrder



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem prefix_append_str {p a : String} (h : p.toList <+: a.toList) (b : String) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- **Every Q6SER state name begins with `Q6SER.`** (one case per state constructor). -/
theorem q6ser_name_stem (s : Tile.Construction.Prefix.State.State) :
    ∃ r, Tile.Construction.Prefix.State.sourceName s = "Q6SER." ++ r := by
  have key : ("Q6SER." : String).toList <+: (Tile.Construction.Prefix.State.sourceName
      s).toList := by
    cases s <;>
      simp only [Tile.Construction.Prefix.State.sourceName, ← String.append_assoc,
          String.reduceAppend] <;>
      repeat (first
        | (decide)
        | apply prefix_append_str)
  obtain ⟨t, ht⟩ := key
  refine ⟨String.ofList t, ?_⟩
  calc Tile.Construction.Prefix.State.sourceName s
        = String.ofList (Tile.Construction.Prefix.State.sourceName s).toList :=
            (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Prefix.GuideFork
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.GuideInterior

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PostLoRoute

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.OddCoverage

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.ReturnPath

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.OddContinuation

open Tile.Construction.Prefix.ReaderSchedule Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.DoubleComposition

open Tile.Construction.Prefix.StoreExit Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.ReturnOrder

theorem backwriteSegment_append (lo m n : Nat)
    (hbound : lo + (m+n) ≤ 534) :
    backwriteSegment lo (m+n) hbound =
      backwriteSegment lo m (by omega) ++
      backwriteSegment (lo+m) n (by omega) := by
  unfold backwriteSegment
  rw [List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg backwriteCell
  apply Fin.ext
  simp [Fin.natAdd,Nat.add_assoc]

/-- The indexed eight-segment expression is exactly the source's complete
BACKWRITE role order. This is an append recurrence, not a tile census. -/
theorem bwTail_full_eq_segment :
    bwTail 8 (by decide) = backwriteSegment 0 534 (by decide) := by
  simp only [bwTail,bwSegment,bwStart,bwLength,
    Nat.reduceSub,Nat.reduceAdd]
  rw [backwriteSegment_append 0 15 519 (by decide)]
  rw [backwriteSegment_append 15 105 414 (by decide)]
  rw [backwriteSegment_append 120 71 343 (by decide)]
  rw [backwriteSegment_append 191 76 267 (by decide)]
  rw [backwriteSegment_append 267 72 195 (by decide)]
  rw [backwriteSegment_append 339 52 143 (by decide)]
  rw [backwriteSegment_append 391 66 77 (by decide)]
  rfl

theorem bwSegment_full_eq_backwritePiece :
    backwriteSegment 0 534 (by decide) =
      Tile.Construction.Prefix.Backwrite.backwritePiece := by
  unfold backwriteSegment Tile.Construction.Prefix.Backwrite.backwritePiece
  rw [← List.ofFn_eq_map]
  apply congrArg List.ofFn
  funext i
  simp [backwriteCell,Tile.Construction.Prefix.Backwrite.backwritePoint]

theorem bwTail_full_eq_backwritePiece :
    bwTail 8 (by decide) =
      Tile.Construction.Prefix.Backwrite.backwritePiece :=
  bwTail_full_eq_segment.trans bwSegment_full_eq_backwritePiece

theorem tail_not_trigger (s : State) (b : Bool)
    (ht : hasTail s = true) : isTrigger s b = false := by
  by_cases hb : isTrigger s b = true
  · obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp hb
    simp only [hasTail,hp] at ht
    cases ht
  · exact Bool.eq_false_iff.mpr hb

theorem readerPiece_split (s : State) (b : Bool) :
    readerPiece true s b = readerHead s b ++
      [(readerPos b .branchLow,readerTile true s b .branchLow)] := by
  rfl

theorem readerHead_fold (s : State) (b final : Bool) :
    (readerHead s b).foldl (fun o m => insert m.1 o)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final) =
      entryOccupied b final := by
  simp only [readerHead,entryOccupied,Tile.Construction.Prefix.ReaderSchedule.occupied,
    Tile.Construction.Prefix.ReaderSchedule.roles,Tile.Construction.Prefix.ReaderSchedule.ordinal,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,
    List.foldl_cons,List.foldl_nil]

theorem nativeThroughLo_first (s : State) (b : Bool) :
    nativeThroughLo s b = startCell s b ::
      (nativeThroughLo s b).drop 1 := by
  have hlen : 0 < (nativeThroughLo s b).length := by
    simp [nativeThroughLo,storePrefix,initialRoles]
  have hhead : (nativeThroughLo s b)[0]'hlen = startCell s b := by
    simp [nativeThroughLo,storePrefix,initialRoles,initialCell,
      startCell,storeInitialCell]
  simpa only [Nat.zero_add,List.drop_zero,hhead] using
    (List.cons_getElem_drop_succ (l := nativeThroughLo s b) (n := 0)
      (h := hlen)).symm

/-- Complete odd source station route through its fork, with the reader
segment attached at its true seven-cell occupied cut. -/
theorem station_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
      (readerPiece true s b ++ nativeThroughLo s b ++
        stationContinuation s b) := by
  have hreader : RouteOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
      (readerHead s b ++
        [(readerPos b .branchLow,readerTile true s b .branchLow)]) := by
    rw [←readerPiece_split]
    exact reader_routeOK S hstock s b final (fun k => hstrength _)
  have hpost := station_postReader_routeOK S hstock s b final hstrength
  have hsplit : nativeThroughLo s b ++ stationContinuation s b =
      startCell s b ::
        ((nativeThroughLo s b).drop 1 ++ stationContinuation s b) := by
    rw [nativeThroughLo_first]
    rfl
  have hsecond : RouteOK S (canonicalIndex S.tileSet)
      (entryOccupied b final)
      ((readerPos b .branchLow,readerTile true s b .branchLow) ::
        (nativeThroughLo s b ++ stationContinuation s b)) := by
    rw [hsplit]
    exact ⟨⟨xm,store_entry_localStep S hstock s b final (hstrength _)⟩,
      (by rw [←hsplit]; exact hpost)⟩
  have hr := Tile.Construction.Prefix.StoreComposition.route_join S
    (canonicalIndex S.tileSet) (readerHead s b)
    (nativeThroughLo s b ++ stationContinuation s b)
    (readerPos b .branchLow,readerTile true s b .branchLow)
    (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final) hreader (by
      rw [readerHead_fold]
      exact hsecond)
  rw [readerPiece_split,List.append_assoc]
  simpa only [List.singleton_append,List.append_assoc] using hr

theorem doublePiece_eq_ofFn (s : State) (b : Bool) :
    doublePiece true s b = List.ofFn (doubleCell s b) := by
  change (List.finRange 30).map (doubleCell s b) = List.ofFn (doubleCell s b)
  rw [←List.ofFn_eq_map]

theorem nativePiece_eq_route (s : State) (b : Bool) :
    nativePiece true s b = readerPiece true s b ++ nativeThroughLo s b := by
  have hstore := store_source_schedule s b
  have hreturn := nativeSchedule_order s b
  unfold nativePiece nativeThroughLo
  rw [hstore,←storePrefix_endpoint,doublePiece_eq_ofFn]
  rw [←hreturn]
  unfold nativeSchedule Tile.Construction.Prefix.ReturnPath.nativeSource
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

theorem markerPiece_eq_ofFn (s : State) (b : Bool) :
    markerPiece true (step s b).2 = List.ofFn (markerCell s b) := by
  unfold markerPiece
  rw [←List.ofFn_eq_map]
  rfl

theorem patchedGuidePiece_eq_ofFn (s : State) (b : Bool) :
    patchedGuidePiece true s b = List.ofFn (guideCell s b) := by
  unfold patchedGuidePiece Tile.Construction.Prefix.Guide.guidePiece
  rw [List.map_map,←List.ofFn_eq_map]
  rfl

/-- The checked route is the original `stationPiece` constructor order,
including the trigger's source BACKWRITE list. -/
theorem stationPiece_eq_route (s : State) (b : Bool) :
    stationPiece true s b =
      readerPiece true s b ++ nativeThroughLo s b ++ stationContinuation s b := by
  rw [stationPiece,nativePiece_eq_route]
  rw [markerPiece_eq_ofFn,patchedGuidePiece_eq_ofFn]
  change (readerPiece true s b ++ nativeThroughLo s b) ++
    (if hasTail s then List.ofFn (markerCell s b) else []) ++
    (if isTrigger s b then Tile.Construction.Prefix.Backwrite.backwritePiece else []) ++
    List.ofFn (guideCell s b) ++ [forkCell s b] = _
  by_cases ht : hasTail s = true
  · have hb := tail_not_trigger s b ht
    simp only [stationContinuation,ht,hb,Bool.false_eq_true,ite_true,ite_false,
      List.nil_append,List.append_nil,List.append_assoc]
  · by_cases hb : isTrigger s b = true
    · simp only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,ite_true,←bwTail_full_eq_backwritePiece,
        List.nil_append,List.append_assoc]
    · simp only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,List.nil_append,List.append_assoc]

theorem stationPiece_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
      (stationPiece true s b) := by
  rw [stationPiece_eq_route]
  exact station_routeOK S hstock s b final hstrength

end Tile.Construction.Prefix.GuideFork



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

theorem boundary_tail (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k .tailFork) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

/-- Q6 north LO states begin with Q6SER, including both parities. -/
theorem q6_north_head (port : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    Head (Tile.Construction.Prefix.Spelling.northPortSpell port) := by
  cases port with
  | lo p s n =>
    obtain ⟨r, hr⟩ := Tile.Construction.Prefix.EvenSourceLabels.q6ser_name_stem s
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase,
      Tile.Construction.Prefix.Spelling.stateSpell, Tile.Construction.Prefix.Spelling.paritySpell]
    cases p <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend] <;> ((
                                                          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                             ← String.append_assoc, String.reduceAppend]
                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The complete Q6 typed spelling grammar, before framing. -/
theorem q6_label_head (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Head (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port => exact q6_north_head port
  | guide a b port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.guidePortSpell] <;> ((
                                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart p key =>
    cases p <;> cases key <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.paritySpell,
        Tile.Construction.Prefix.Spelling.resetKeySpell] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend] <;> ((
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ => dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; ((
                                                                        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- The exact physical renderer preserves the selected query prefix. -/
theorem foreign_query_rendered (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render (g,j)) := by
  have h : QueryStem g := by
    rcases hg with ⟨k,_,rfl⟩ | ⟨s,_,rfl⟩ | ⟨k,_,rfl⟩ |
      ⟨ph,bit,first,final,n,rfl⟩ | rfl
    · exact live_reset_query μ p k
    · exact dormant_reset_query μ p s
    · exact tail_query μ p k
    · exact excursion_query μ p ph bit first final n
    · exact gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Native.RotatedRef
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.RotatedRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

noncomputable section

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- Positive bond under all-positive strengths: equal, non-blank faces. -/
theorem pos_bond_iff {L : Type} [DecidableEq L] (G : GluePhysics L)
    (hG : ∀ l, 0 < G.strength l) (a b : GluePort L) :
    0 < G.bond a b ↔ a = b ∧ b.isSome := by
  rw [GluePhysics.bond_pos_iff]
  constructor
  · rintro ⟨l, rfl, rfl, -⟩
    simp
  · rintro ⟨rfl, h⟩
    obtain ⟨l, rfl⟩ := Option.isSome_iff_exists.mp h
    exact ⟨l, rfl, rfl, hG l⟩

end Generic

section Native

open Tile.Construction.Native.KeyParams (frameTile)

open Tile.Construction.Native.QT (rhoPow)

end Native

end

end Tile.Construction.Native.RotatedRef



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem key_live (a : Params) : (key a).live = true := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  simp only [hk,DKey.live]

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Family.OwnedSource
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedAssembly

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Native.RotatedRef (FaceRel pos_bond_iff unitGlue)

open Tile.Construction.Passes.Choice (mapMoveR)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Transition (hasTail isTrigger step)

open Tile.Construction.Prefix.PrefixStructuralReader (Label readerTile readerPos readerPiece)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.Station (stationPiece forkTile nativePiece patchedGuidePiece)

open Tile.Construction.Prefix.Tail (markerPiece)

open Tile.Construction.Prefix.Backwrite (backwritePiece)

open Tile.Construction.Prefix.OddFamily (stationFamily stringFamily)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Generic

theorem SL_tileSet : SL.tileSet = stationFamily.stock := rfl

theorem SL_strength (l : Label) : 0 < SL.glue.strength l := Nat.one_pos

theorem Sz_bond (a b : GluePort String) :
    0 < Sz.glue.interactionLaw.strength a b ↔ a = b ∧ b.isSome :=
  pos_bond_iff Tile.Construction.Platform.TileNumbering.glue (fun _ => Nat.one_pos) a b

theorem template_eq (t : State × Bool × List Bool) :
    typedDriver.template t.1 t.2.1 = (piece t).map spellMove := rfl

theorem srcOcc_eq (t : State × Bool × List Bool) (final : Bool) :
    srcOcc t final = pieceOcc t final := by
  ext p
  simp only [srcOcc, typedDriver, pieceOcc,
    Tile.Construction.Prefix.ReaderSchedule.initialOccupied,
    Tile.Construction.Passes.Lift.TypedDriver.readGuard,
    Tile.Construction.Passes.Lift.TypedDriver.exitGuard, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedSource



end

-- source: Tile.Construction.Prefix.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL SL_tileSet SL_strength occAtG)

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

theorem routeOK_SL (s : State) (b final : Bool) :
    RouteOK SL idx (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final) (route s b) :=
  Tile.Construction.Prefix.GuideFork.stationPiece_routeOK SL SL_tileSet s b final SL_strength

theorem outDir_spec (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    LocalStepOK SL idx (occAtG (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false)
      (route s b) k) ⟨(route s b)[k], outDir s b k, (route s b)[k + 1]⟩ := by
  unfold outDir
  rw [dif_pos hk]
  exact Classical.choose_spec (step_exists_defemb s b k hk)

theorem nbr_out (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    nbr ((route s b)[k]).1 (outDir s b k) = ((route s b)[k + 1]).1 :=
  (outDir_spec s b k hk).1

theorem route_zero (s : State) (b : Bool) (h : 0 < (route s b).length) :
    (route s b)[0] = (readerPos b .lu, readerTile true s b .lu) := rfl

theorem route_three (s : State) (b : Bool) (h : 3 < (route s b).length) :
    (route s b)[3] = (readerPos b .bl, readerTile true s b .bl) := rfl

theorem route_four (s : State) (b : Bool) (h : 4 < (route s b).length) :
    (route s b)[4] = (readerPos b .en, readerTile true s b .en) := rfl

theorem route_five (s : State) (b : Bool) (h : 5 < (route s b).length) :
    (route s b)[5] = (readerPos b .branch, readerTile true s b .branch) := rfl

theorem out_three (s : State) (b : Bool) (hk : 3 + 1 < (route s b).length) :
    outDir s b 3 = xp := by
  have h := nbr_out s b 3 hk
  rw [route_three, route_four] at h
  apply nbr_dir_inj (p := readerPos b .bl)
  rw [h]
  funext i; fin_cases i <;> rfl

theorem out_four (s : State) (b : Bool) (hk : 4 + 1 < (route s b).length) :
    outDir s b 4 = (if b then yp else ym) := by
  have h := nbr_out s b 4 hk
  rw [route_four, route_five] at h
  apply nbr_dir_inj (p := readerPos b .en)
  rw [h]
  cases b <;> (funext i; fin_cases i <;> rfl)

theorem route_split (s : State) (b : Bool) :
    route s b = Tile.Construction.Family.OwnedSource.xsT (s, b, []) ++
        [(pos 31 1 0, forkTile true s b)] := rfl

theorem route_last (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length)
    (hlast : k + 1 = (route s b).length) :
    (route s b)[k] = (pos 31 1 0, forkTile true s b) := by
  have hlen : (route s b).length = (Tile.Construction.Family.OwnedSource.xsT (s, b, [])).length +
      1 := by
    rw [route_split]; simp
  have hkx : k = (Tile.Construction.Family.OwnedSource.xsT (s, b, [])).length := by omega
  subst hkx
  simp only [route_split, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_singleton]

theorem tail_avoids (s : State) (b final : Bool) (k : ℕ) (hk : k < (route s b).length)
    (hk0 : 0 < k) :
    ((route s b)[k]).1 ∉ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final := by
  apply routeOK_tail_avoids SL idx _ _ (routeOK_SL s b final)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j < (route s b).tail.length := by simp; omega
  have he : (route s b)[j + 1] = (route s b).tail[j] := by simp [List.getElem_tail]
  rw [he]
  exact List.getElem_mem hj

theorem fork_faces (s : State) (b : Bool) (d : Direction 3)
    (h : forkTile true s b d ≠ none) : d = xm ∨ d = zp ∨ d = yp := by
  by_contra hc
  push Not at hc
  apply h
  simp [forkTile, hc.1, hc.2.1, hc.2.2]

/-- The other EN branch is the checked output of the other read bit's
station, at the same physical EN role. -/
theorem en_other (s : State) (b : Bool) (hk : 4 + 1 < (route s b).length)
    (hk' : 4 + 1 < (route s (!b)).length) :
    ((route s (!b))[4]).2 = ((route s b)[4]).2 ∧ outDir s (!b) 4 = enOther b ∧
      inDir s (!b) 4 = inDir s b 4 := by
  refine ⟨by rw [route_four, route_four]; rfl, ?_, ?_⟩
  · rw [out_four s (!b) hk']; cases b <;> rfl
  · change (outDir s (!b) 3).opposite = (outDir s b 3).opposite
    rw [out_three s (!b) (by omega), out_three s b (by omega)]

end Tile.Construction.Prefix.StationRoute



end

-- source: Tile.Construction.Family.OwnedSourceClosed
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSourceClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Family.OwnedSource.xsT

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedAssembly

open Tile.Construction.Family.Owned (Sz)

open Tile.Construction.Family.OwnedFrameZero (oddHeads)

open Tile.Construction.Family.OwnedSource

open Tile.Construction.Family.OwnedBaseRecv

open Tile.Construction.Family.OwnedBaseAtWalk

open Tile.Construction.Prefix.PrefixeTypedOff (Off)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Transition (step)

open Tile.Construction.Prefix.PrefixStructuralReader (Label readerTile readerPos readerPiece)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece forkTile nativePiece resetKey)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver luTile nextState)

open Tile.Construction.Passes.Choice (mapMoveR)

noncomputable section

theorem mem_inc {x u : PhysicalTile 3 String} {e : Direction 3} :
    x ∈ incomingTiles Sz u e ↔
      x ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock ∧ x e.opposite = u e ∧
          (u e).isSome := by
  rw [mem_incomingTiles, Sz_bond]
  exact Iff.rfl

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end

end Tile.Construction.Family.OwnedSourceClosed



end

-- source: Tile.Construction.Prefix.StationContact
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

noncomputable section

theorem frameTile_face (turn : Fin 4) (u : PhysicalTile 3 Label) (d : Direction 3) :
    frameTile turn u (turnJ turn d) = ((u d).map labelSpell).map
        (Tile.Construction.Frames.Frozen.label turn) :=
  tile_face turn (physicalSpell u) d

theorem typed_label_ne_query (l : Label) (turn : Fin 4)
    (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn (labelSpell l) ≠
        Tile.Construction.Family.F0DelayTagged.render (g,j) :=
  ((q6_label_head l).frame turn).ne_query (foreign_query_rendered μ p g hg j)

theorem label_ne_final (l : Label) (turn : Fin 4)
    (a : Params) (j : Fin 4) (d : Direction 3) (lab : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,lab)) :
    Tile.Construction.Frames.Frozen.label turn (labelSpell l) ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered lab j := by
  obtain ⟨ph,bit,first,final,hkey⟩ := key_deposit a
  rw [hkey] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply typed_label_ne_query l turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false,by rfl,rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply typed_label_ne_query l turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- No face of a new deposit tile carries a framed typed station label that
some U5 tile carries. -/
theorem N_no_label (l : Label) (turn : Fin 4) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (Tile.Construction.Frames.Frozen.label turn (labelSpell l)))
    (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn (labelSpell l)) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,lab,hf,_,hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact typed_label_ne_query l turn a.1 a.2.1 _
      (Or.inl ⟨key a,Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a,rfl⟩) j hspell
  · have hold : y ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ hy
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      y hold dy _ hyl hfresh.symm
  · exact label_ne_final l turn a j d lab hf hspell

theorem srcRoute_eq (s : State) (b final : Bool) :
    Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final =
      (route s b).map Tile.Construction.Family.OwnedSource.spellMove ++
        [Tile.Construction.Passes.Lift.TypedDriver.typedDriver.exit s b final] := by
  rw [Tile.Construction.Family.OwnedAssembly.srcRoute,
      Tile.Construction.Family.OwnedSource.template_eq]

theorem srcRoute_len (s : State) (b final : Bool) :
    (Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final).length = (route s b).length +
        1 := by
  rw [srcRoute_eq]; simp

theorem srcRoute_get (s : State) (b final : Bool) (k : ℕ) (hk : k < (route s b).length) :
    (Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final)[k]'(by
        rw [srcRoute_len]; omega) =
      (((route s b)[k]).1, physicalSpell ((route s b)[k]).2) := by
  have hk' : k < ((route s b).map Tile.Construction.Family.OwnedSource.spellMove).length := by
      simpa using hk
  simp only [srcRoute_eq, List.getElem_append_left hk', List.getElem_map]
  rfl

theorem fst_spellMove : (Prod.fst ∘ Tile.Construction.Family.OwnedSource.spellMove :
    PhysicalMove 3 Label → Position 3) = Prod.fst := rfl

theorem occAt_eq (s : State) (b final : Bool) (k : ℕ) (hk : k ≤ (route s b).length) :
    Tile.Construction.Family.Owned.occAt (Tile.Construction.Family.OwnedAssembly.srcOcc (tri s b)
        final)
      (Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final) k =
      Tile.Construction.Family.OwnedSource.occAtG
          (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
        (route s b) k := by
  have h1 : Tile.Construction.Family.OwnedAssembly.srcOcc (tri s b) final =
      Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final :=
          Tile.Construction.Family.OwnedSource.srcOcc_eq _ final
  have h2 : ((Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final).take k).map
      Prod.fst =
      ((route s b).take k).map Prod.fst := by
    rw [srcRoute_eq, List.take_append_of_le_length (by simpa using hk), ← List.map_take,
      List.map_map, fst_spellMove]
  unfold Tile.Construction.Family.Owned.occAt Tile.Construction.Family.OwnedSource.occAtG
  rw [h1, h2]

theorem src_dom (s : State) (b final : Bool) (k : ℕ) (hk : k < (route s b).length) :
    Tile.Construction.Family.Owned.DomRoute (Tile.Construction.Family.OwnedAssembly.srcRoute
        (tri s b) final)
      (physicalSpell ((route s b)[k]).2) :=
  ⟨k, by rw [srcRoute_len]; omega, by rw [srcRoute_get s b final k hk]⟩

theorem src_nonexempt (s : State) (b final : Bool) (k : ℕ) (hk : k < (route s b).length)
    (d : Direction 3)
    (hfresh : nbr ((route s b)[k]).1 d ∉
      Tile.Construction.Family.OwnedSource.occAtG
          (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
        (route s b) k) :
    ¬ Tile.Construction.Family.Owned.XRoute (Tile.Construction.Family.OwnedAssembly.srcOcc (tri s b)
        final)
      (Tile.Construction.Family.OwnedAssembly.srcRoute (tri s b) final)
          (physicalSpell ((route s b)[k]).2) d := by
  intro h
  have hm := h k (by rw [srcRoute_len]; omega) (by rw [srcRoute_get s b final k hk])
  rw [srcRoute_get s b final k hk, occAt_eq s b final k (Nat.le_of_lt hk)] at hm
  exact hfresh hm

theorem frame_face_inj (turn : Fin 4) {x y : PhysicalTile 3 String} {d d' : Direction 3}
    (h : Tile.Construction.Frames.Frozen.tile turn x (turnJ turn d) =
        Tile.Construction.Frames.Frozen.tile turn y (turnJ turn d')) :
    x d = y d' := by
  rw [tile_face, tile_face] at h
  exact Option.map_injective (Tile.Construction.Frames.Frozen.label_injective turn) h

theorem child_of_out (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k + 1 < (route s b).length) (x : PhysicalTile 3 String) (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn (outDir s b k)).opposite =
      frameTile turn ((route s b)[k]).2 (turnJ turn (outDir s b k))) :
    StationChild turn x (turnJ turn (outDir s b k)).opposite :=
  ⟨s, b, k + 1, hk, star_out turn s b k hk x hx hf, turnJ_opp turn _⟩

theorem nonterminal_contact (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k + 1 < (route s b).length) (x : PhysicalTile 3 String) (e : Direction 3)
    (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (frameTile turn ((route s b)[k]).2) x e) :
    e = turnJ turn (inDir s b k) ∨ StationChild turn x e.opposite := by
  obtain ⟨g, hu, hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  have hd : ((route s b)[k]).2 d ≠ none := by
    intro h
    rw [frameTile_face, h] at hu
    cases hu
  rcases face_cases s b k hk d hd with rfl | rfl | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (child_of_out turn s b k hk x hx (hv.trans hu.symm))
  · right
    have hk' : 4 + 1 < (route s (!b)).length := by
      have := len_gt s (!b); omega
    obtain ⟨htile, hout, _⟩ := en_other s b hk hk'
    have hf : x (turnJ turn (outDir s (!b) 4)).opposite =
        frameTile turn ((route s (!b))[4]).2 (turnJ turn (outDir s (!b) 4)) := by
      rw [htile, hout]
      exact hv.trans hu.symm
    have hc := child_of_out turn s (!b) 4 hk' x hx hf
    rwa [hout] at hc

theorem len_pos (s : State) (b : Bool) : 0 < (route s b).length := by
  have := len_gt s b; omega

theorem last_fresh (s : State) (b final : Bool) (k : ℕ) (p : Position 3)
    (hocc : p ∉ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
    (hroute : ∀ j (hj : j < (route s b).length), ((route s b)[j]).1 ≠ p) :
    p ∉ Tile.Construction.Family.OwnedSource.occAtG
        (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
      (route s b) k := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact hocc h
  · obtain ⟨m, hm, hmp⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hm)
    exact hroute j hj hmp

theorem route_avoids (s : State) (b final : Bool) (p : Position 3)
    (hp : p ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
    (hlu : p ≠ readerPos b .lu) :
    ∀ j (hj : j < (route s b).length), ((route s b)[j]).1 ≠ p := by
  intro j hj h
  cases j with
  | zero =>
      rw [route_zero s b hj] at h
      exact hlu h.symm
  | succ j => exact tail_avoids s b final (j + 1) hj (by omega) (h ▸ hp)

theorem fork_U5_zp (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) (hlast : k + 1 = (route s b).length)
    (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn zp).opposite = frameTile turn (forkTile true s b) (turnJ turn zp)) :
    x = frameTile turn (readerTile true (step s b).2 false .lu) := by
  have hrl := route_last s b k hk hlast
  have hfresh : nbr ((route s b)[k]).1 zp ∉
      Tile.Construction.Family.OwnedSource.occAtG
          (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false)
        (route s b) k := by
    rw [hrl]
    have h1 : nbr (pos 31 1 0) zp = pos 31 1 1 := by funext i; fin_cases i <;> rfl
    rw [h1]
    apply last_fresh s b false k _ (by cases b <;> decide)
    apply route_avoids s b true _ (by cases b <;> decide) (by cases b <;> decide)
  have hsome : (frameTile turn (forkTile true s b) (turnJ turn zp)).isSome := by
    rw [frameTile_face]; rfl
  have hdom := src_dom s b false k hk
  rw [hrl] at hdom
  have hnx := src_nonexempt s b false k hk zp hfresh
  rw [hrl] at hnx
  have hown := Tile.Construction.Prefix.RouteOwnership.route_owned turn (tri s b) false
    (physicalSpell (forkTile true s b)) hdom zp hnx x hx hf hsome
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hown
  have hf' : y zp.opposite = physicalSpell (forkTile true s b) zp := by
    rw [← turnJ_opp] at hf
    exact frame_face_inj turn hf
  have hmem : y ∈ incomingTiles Tile.Construction.Family.Owned.Sz
      (Tile.Construction.Family.OwnedSourceClosed.fkS (tri s b)) zp :=
    Tile.Construction.Family.OwnedSourceClosed.mem_inc.mpr ⟨hy, hf', by rfl⟩
  rw [Tile.Construction.Family.OwnedSourceClosed.inc_zp] at hmem
  rw [Finset.mem_singleton.mp hmem]
  rfl

theorem fork_U5_yp (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) (hlast : k + 1 = (route s b).length)
    (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn yp).opposite = frameTile turn (forkTile true s b) (turnJ turn yp)) :
    (step s b).2 = .done ∧ x = Tile.Construction.Frames.Frozen.tile turn
        Tile.Construction.Prefix.WorkingReset.headTile := by
  have hrl := route_last s b k hk hlast
  have hfresh : nbr ((route s b)[k]).1 yp ∉
      Tile.Construction.Family.OwnedSource.occAtG
          (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b true)
        (route s b) k := by
    rw [hrl]
    have h1 : nbr (pos 31 1 0) yp = pos 31 2 0 := by funext i; fin_cases i <;> rfl
    rw [h1]
    apply last_fresh s b true k _ (by cases b <;> decide)
    apply route_avoids s b false _ (by cases b <;> decide) (by cases b <;> decide)
  have hsome : (frameTile turn (forkTile true s b) (turnJ turn yp)).isSome := by
    rw [frameTile_face]; rfl
  have hdom := src_dom s b true k hk
  rw [hrl] at hdom
  have hnx := src_nonexempt s b true k hk yp hfresh
  rw [hrl] at hnx
  have hown := Tile.Construction.Prefix.RouteOwnership.route_owned turn (tri s b) true
    (physicalSpell (forkTile true s b)) hdom yp hnx x hx hf hsome
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hown
  have hf' : y yp.opposite = physicalSpell (forkTile true s b) yp := by
    rw [← turnJ_opp] at hf
    exact frame_face_inj turn hf
  obtain ⟨hdone, rfl⟩ := base_yp s b y hy hf'
  exact ⟨hdone, rfl⟩

theorem fork_contact (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) (hlast : k + 1 = (route s b).length) (x : PhysicalTile 3 String)
    (e : Direction 3) (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (frameTile turn (forkTile true s b)) x e) :
    e = turnJ turn xm ∨ StationChild turn x e.opposite ∨
      ((step s b).2 = .done ∧ x = Tile.Construction.Frames.Frozen.tile turn
          Tile.Construction.Prefix.WorkingReset.headTile ∧
        e.opposite = turnJ turn ym) := by
  obtain ⟨g, hu, hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  have hd : forkTile true s b d ≠ none := by
    intro h
    rw [frameTile_face, h] at hu
    cases hu
  have hf : x (turnJ turn d).opposite = frameTile turn (forkTile true s b) (turnJ turn d) :=
    hv.trans hu.symm
  rcases fork_faces s b d hd with rfl | rfl | rfl
  · exact Or.inl rfl
  · right; left
    rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
    · refine ⟨(step s b).2, false, 0, len_pos _ _, ?_, ?_⟩
      · rw [fork_U5_zp turn s b k hk hlast x hold hf, route_zero]
      · rw [← turnJ_opp]; rfl
    · exfalso
      have hlab : frameTile turn (forkTile true s b) (turnJ turn zp) =
          some (Tile.Construction.Frames.Frozen.label turn (labelSpell
              (.north (.lo true (step s b).2 3)))) := by
        rw [frameTile_face]; rfl
      exact N_no_label _ turn _ (fork_mem_U5 turn s b k hk hlast) _ hlab x hnew _ (hf.trans hlab)
  · right; right
    rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
    · obtain ⟨hdone, hxe⟩ := fork_U5_yp turn s b k hk hlast x hold hf
      exact ⟨hdone, hxe, by rw [← turnJ_opp]; rfl⟩
    · exfalso
      have hlab : frameTile turn (forkTile true s b) (turnJ turn yp) =
          some (Tile.Construction.Frames.Frozen.label turn
            (labelSpell (.resetStart true (resetKey (step s b).2)))) := by
        rw [frameTile_face]; rfl
      exact N_no_label _ turn _ (fork_mem_U5 turn s b k hk hlast) _ hlab x hnew _ (hf.trans hlab)

/-- **Whole-U* outgoing law of every odd Q6SER station role.** Every positive
contact of a framed station role with a tile of the actual U* stock is on its
designated input, or with a framed station role whose designated input is the
opposite face, or (fork of a final station) with the framed working-reset
head on its `ym` input. -/
theorem positive_contact (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) (x : PhysicalTile 3 String) (e : Direction 3)
    (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (frameTile turn ((route s b)[k]).2) x e) :
    e = turnJ turn (inDir s b k) ∨ StationChild turn x e.opposite ∨
      ((step s b).2 = .done ∧ x = Tile.Construction.Frames.Frozen.tile turn
          Tile.Construction.Prefix.WorkingReset.headTile ∧
        e.opposite = turnJ turn ym) := by
  by_cases hlast : k + 1 = (route s b).length
  · have hrl := route_last s b k hk hlast
    rw [hrl] at hpos
    rw [fork_input s b k hk hlast]
    exact fork_contact turn s b k hk hlast x e hx hpos
  · rcases nonterminal_contact turn s b k (by omega) x e hx hpos with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end

end Tile.Construction.Prefix.StationContact



end

-- source: Tile.Construction.Orientation.OddCore
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OddCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tileRaw_station (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
    (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length) :
    tileRaw (.station turn s b k hk) =
      Tile.Construction.Prefix.StationContact.frameTile turn
          ((Tile.Construction.Prefix.StationRoute.route s b)[k]'hk).2 := rfl

theorem tileRaw_reset (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    tileRaw (.reset turn r) = Tile.Construction.Prefix.WorkingResetContact.frameRole turn r := rfl

theorem input_station (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
    (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length) :
    input (.station turn s b k hk) = turnJ turn (Tile.Construction.Prefix.StationRoute.inDir s b
        k) := by
  simp only [input]

theorem input_reset (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    input (.reset turn r) = turnJ turn (Tile.Construction.Prefix.WorkingResetContact.roleIn r) := by
  simp only [input]

/-- Odd stations: the done-fork child is the working-reset head, a reset source with input `ym`. -/
theorem station_case (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
    (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length) :
        Case (.station turn s b k hk) := by
  intro u e hu hpos
  rcases Tile.Construction.Prefix.StationContact.positive_contact turn s b k hk u e hu hpos with
    h | ⟨s', b', k', hk', hx, hd⟩ | ⟨-, hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨.station turn s' b' k' hk', ?_, ?_⟩
    · rw [tileRaw_station]; exact hx.symm
    · rw [input_station]; exact hd.symm
  · refine Or.inr ⟨.reset turn (.inl ⟨.tail, ⟨0, by decide⟩⟩), ?_, ?_⟩
    · rw [tileRaw_reset]; exact hx.symm
    · rw [input_reset, hd]
      exact congrArg (turnJ turn) (by decide)

end Tile.Construction.Orientation.OddCore



end

-- source: Tile.Construction.Orientation.OrientationCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem of_odd {s : Tile.Construction.Orientation.OddCore.Src}
    (h : Tile.Construction.Orientation.OddCore.Case s) :
    SumCase (.odd s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.odd s', hx, hd⟩

theorem station_case_proof (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
    (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length) :
        SumCase (.odd (.station turn s b k hk)) :=
  of_odd (Tile.Construction.Orientation.OddCore.station_case turn s b k hk)

end Tile.Construction.Orientation.OrientationCertificate



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.OrientationCertificate in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
    (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length),
    SumCase (.odd (.station turn s b k hk)) :=
  @Tile.Construction.Orientation.OrientationCertificate.station_case_proof
end
