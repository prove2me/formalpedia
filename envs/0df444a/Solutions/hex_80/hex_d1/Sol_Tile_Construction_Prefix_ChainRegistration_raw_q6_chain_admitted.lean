-- Prove2me | solution 1 for Tile.Construction.Prefix.ChainRegistration.raw_q6_chain_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T17:30:59.268548+00:00
-- url     : https://prove2.me/submissions/6995c5bb-c20a-42bd-b694-6f2b38a17080

import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_94.hex_a0.Thm_Tile_Construction_Prefix_StationContact_fork_mem_U5
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Theorems.hex_97.hex_3f.Thm_Tile_Construction_Prefix_GuideFork_station_postReader_routeOK
import Theorems.hex_45.hex_bd.Thm_Tile_Construction_Prefix_StationRoute_fork_input
import Theorems.hex_a0.hex_91.Thm_Tile_Construction_Prefix_RouteOwnership_route_owned
import Theorems.hex_08.hex_ff.Thm_Tile_Construction_Prefix_StationContact_base_yp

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

-- source: Tile.Construction.Return.PeriodicReturnSupport
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

theorem twoSupported_map {A B : Type} (t : PhysicalTile 3 A)
    (f : A → B) (σ : Direction 3 ≃ Direction 3) (ht : TwoSupported t) :
    TwoSupported (fun e => (t (σ e)).map f) := by
  obtain ⟨a, b, h⟩ := ht
  refine ⟨σ.symm a, σ.symm b, ?_⟩
  intro e ha hb
  have ha' : σ e ≠ a := by
    intro he
    apply ha
    simpa only [Equiv.symm_apply_apply] using congrArg σ.symm he
  have hb' : σ e ≠ b := by
    intro he
    apply hb
    simpa only [Equiv.symm_apply_apply] using congrArg σ.symm he
  change (t (σ e)).map f = none
  rw [h _ ha' hb']
  rfl

theorem twoSupported_ne_three {Label : Type} (t u : PhysicalTile 3 Label)
    (ht : TwoSupported t) (x y z : Direction 3)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : u x ≠ none) (hy : u y ≠ none) (hz : u z ≠ none) : t ≠ u := by
  intro heq
  subst u
  obtain ⟨a, b, h⟩ := ht
  have hmem : ∀ e, t e ≠ none → e = a ∨ e = b := by
    intro e he
    by_cases ha : e = a
    · exact Or.inl ha
    · right
      by_contra hb
      exact he (h e ha hb)
  rcases hmem x hx with hxa | hxb <;>
    rcases hmem y hy with hya | hyb <;>
    rcases hmem z hz with hza | hzb <;> simp_all

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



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

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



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

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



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

-- source: Tile.Construction.Reset.WorkingResetSupport
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Return (zm)

open Tile.Construction.Reset.WorkingResetGeometry

open Tile.Construction.Return.PeriodicReturnFibres (TwoSupported twoSupported_map)

theorem resetTile_twoSupported (p : ResetPhase) (i : Fin (points p).length) :
    TwoSupported (resetTile p i) := by
  refine ⟨incomingDir p i, outgoingDir p i, ?_⟩
  intro e hin hout
  unfold resetTile
  change (if e = incomingDir p i then _ else _) = none
  rw [if_neg hin]
  by_cases hn : i.val + 1 < (points p).length
  · rw [dif_pos hn]
    have ho : e ≠ Tile.Construction.Prefix.NativeReturn.toward
        ((points p)[i.val]) ((points p)[i.val + 1]'hn) := by
      simpa only
          [outgoingDir,
          Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.outgoingDir,
        dif_pos hn] using hout
    exact if_neg ho
  · rw [dif_neg hn]
    have ho : e ≠ finalDirection p := by
      simpa only
          [outgoingDir,
          Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.outgoingDir,
        dif_neg hn] using hout
    exact if_neg ho

theorem frozen_resetTile_twoSupported (p : ResetPhase) (i : Fin (points p).length)
    (j : Fin 4) : TwoSupported (Tile.Construction.Frames.Frozen.tile j (resetTile p i)) :=
  twoSupported_map _ (Tile.Construction.Frames.Frozen.label j)
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        (resetTile_twoSupported p i)

/-- The true three-face fork is distinguished from an old deletion key by
its nonblank downward face; it is not treated as a two-face serial tile. -/
theorem resetFork_zm (b : Bool) :
    resetFork b zm = some (firstLabel (if b then .lowerFirst else .lowerMiddle)) := by
  cases b <;> rfl

end Tile.Construction.Reset.WorkingResetFibres



end

-- source: Tile.Construction.Probe.RepairKeySupport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RepairKeySupport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.Prefix.Return (zm)

open Tile.Construction.Return.PeriodicReturnFibres (TwoSupported)

/-- The inverse direction action fixes the downward face for every quarter turn. -/
theorem dirPerm_symm_zm (q : QuarterTurn) :
    (Tile.Construction.Family.FrameAction.dirPerm q).symm zm = zm := by
  cases q <;> rfl

/-- Exact production frame transport at the fixed downward face. -/
theorem frozen_zm (j : Fin 4) (t : PhysicalTile 3 String) :
    Tile.Construction.Frames.Frozen.tile j t zm = (t zm).map
        (Tile.Construction.Frames.Frozen.label j) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply, dirPerm_symm_zm]

/-- No label or support approximation is used in this rotated-face identity. -/
theorem oldFork_rot_apply (j : Fin 4) (p : Bool) (d : Direction 3) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j d) =
      (Tile.Construction.Prefix.InventoryRepair.sideZeroFork (sourceFork p) d).map
        (Tile.Construction.Frames.Frozen.label j) := by
  simp only [oldFork, Tile.Construction.Frames.Frozen.tile, Equiv.symm_apply_apply]

theorem oldFork_rot_xm (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.xm) =
      some (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Race.Race55Source.baseSpell
          (.guideFork p))) := by
  rw [oldFork_rot_apply]
  rfl

theorem oldFork_rot_yp (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.yp) =
      some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++ "#side0")) := by
  rw [oldFork_rot_apply]
  rfl

theorem oldFork_rot_zp (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.zp) =
      some (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Race.Race55Source.baseSpell
          (.launchNorth p))) := by
  rw [oldFork_rot_apply]
  rfl

/-- The old deletion key has no downward port in any actual physical frame. -/
theorem oldFork_zm (j : Fin 4) (p : Bool) : oldFork j p zm = none := by
  rw [oldFork, frozen_zm]
  rfl

/-- A two-supported physical tile cannot be an old deletion key, independently
of the source frame and the key frame. -/
theorem twoSupported_ne_oldFork (t : PhysicalTile 3 String) (ht : TwoSupported t)
    (j : Fin 4) (p : Bool) : t ≠ oldFork j p := by
  apply Tile.Construction.Return.PeriodicReturnFibres.twoSupported_ne_three t (oldFork j p) ht
    (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.xm)
    (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.yp)
    (Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.zp)
  · intro h
    exact (by decide : Tile.Construction.Race.Race55Source.xm ≠
                Tile.Construction.Race.Race55Source.yp)
      ((Tile.Construction.Race.Race55Source.rot j).injective h)
  · intro h
    exact (by decide : Tile.Construction.Race.Race55Source.xm ≠
                Tile.Construction.Race.Race55Source.zp)
      ((Tile.Construction.Race.Race55Source.rot j).injective h)
  · intro h
    exact (by decide : Tile.Construction.Race.Race55Source.yp ≠
                Tile.Construction.Race.Race55Source.zp)
      ((Tile.Construction.Race.Race55Source.rot j).injective h)
  · rw [oldFork_rot_xm]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · rw [oldFork_rot_yp]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · rw [oldFork_rot_zp]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true]

/-- The genuine three-supported forks use this face test instead of the
serial two-face bound. -/
theorem nonblank_zm_ne_oldFork (t : PhysicalTile 3 String) (ht : t zm ≠ none)
    (j : Fin 4) (p : Bool) : t ≠ oldFork j p := by
  intro h
  apply ht
  rw [h, oldFork_zm]

theorem frozen_resetFork_zm (j : Fin 4) (b : Bool) :
    Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.WorkingReset.resetFork b) zm =
      some
          (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Prefix.WorkingReset.firstLabel
        (if b then .lowerFirst else .lowerMiddle))) := by
  rw [frozen_zm, Tile.Construction.Reset.WorkingResetFibres.resetFork_zm]
  rfl

theorem frozen_resetFork_ne_oldFork (j : Fin 4) (b : Bool)
    (k : Fin 4) (p : Bool) :
    Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.WorkingReset.resetFork b) ≠
        oldFork k p := by
  apply nonblank_zm_ne_oldFork
  rw [frozen_resetFork_zm]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true]

end Tile.Construction.Probe.RepairKeySupport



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

-- source: Tile.Construction.Probe.SeamRepairTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair

/-- Directly unfold the three production replacement steps; no Delete6,
old-key installation, frame equality or stock hypothesis is required. -/
theorem seamRepairAll_fixed_of_ne (t : PhysicalTile 3 String)
    (hne : ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p) : seamRepairAll t = t := by
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true) (hne 3 false),
    seamRepair_of_ne 1 t (hne 1 true) (hne 1 false),
    seamRepair_of_ne 0 t (hne 0 true) (hne 0 false)]

end Tile.Construction.Probe.SeamRepairTransport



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

-- source: Tile.Construction.Probe.RepairFamilyIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RepairFamilyIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.FrameZero.ApexSeamRepair Tile.Construction.Prefix.Index

open Tile.Construction.Probe.SeamRepairTransport Tile.Construction.Probe.RepairKeySupport

/-- Actual serial and fork constructors, not an arbitrary support premise. -/
theorem working_reset_frozen_fixed (j : Fin 4) (r :
    Tile.Construction.Prefix.WorkingReset.ResetRole) :
    seamRepairAll (Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Prefix.WorkingReset.faces r)) =
      Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.WorkingReset.faces r) := by
  apply seamRepairAll_fixed_of_ne
  intro k b
  rcases r with ⟨p,i⟩ | first
  · exact twoSupported_ne_oldFork _
      (Tile.Construction.Reset.WorkingResetFibres.frozen_resetTile_twoSupported p i j) k b
  · exact frozen_resetFork_ne_oldFork j first k b

end Tile.Construction.Probe.RepairFamilyIdentity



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

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

theorem tmpl_cons (k : CKind) : chainTmpl k = headE k :: (chainTmpl k).tail := by
  cases k <;> rfl

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline InReg region_of_covers ClipApart)

theorem headE_P : headE .P = (-1, 2, 0, qHead) := by decide +kernel

end Tile.Construction.Chain.Chain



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

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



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

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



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

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem predCell_mem_Blk (s : AuthSource code hcode hseed) : s.predCell ∈ s.Blk :=
  List.mem_cons_self

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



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

open Tile.Construction.Native.RotatedRef (FaceRel unitGlue)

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

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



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

theorem nbr_in (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    nbr ((route s b)[k + 1]).1 (inDir s b (k + 1)) = ((route s b)[k]).1 := by
  change nbr _ (outDir s b k).opposite = _
  rw [← nbr_out s b k hk]
  exact nbr_nbr_opposite _ _

theorem route_zero (s : State) (b : Bool) (h : 0 < (route s b).length) :
    (route s b)[0] = (readerPos b .lu, readerTile true s b .lu) := rfl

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

end Tile.Construction.Prefix.StationRoute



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

end

end Tile.Construction.Prefix.StationContact



end

-- source: Tile.Construction.Prefix.InteriorGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.InteriorGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos zm)

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.PredCell

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Prefix.StationRoute Tile.Construction.Prefix.StationContact

open Tile.Construction.Family.OwnedFrame (turnJ)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem q6_moves_eq (context : ReceiverContext code)
    (column : Fin context.original.bits.length) :
    context.q6Moves column =
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).map (fun move =>
          (context.place (Position.translate
            (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
                context.original.bits.length column.val)
            move.1), frameTile context.turn move.2)) := by
  unfold ReceiverContext.q6Moves
  simp only [q6SourcePiece, if_true, List.map_map, Function.comp_def]
  rfl

theorem q6_length (context : ReceiverContext code)
    (column : Fin context.original.bits.length) :
    (context.q6Moves column).length =
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
  rw [q6_moves_eq, List.length_map]

theorem q6_get (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    (context.q6Moves column).get index =
      (context.place (Position.translate
        (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
            context.original.bits.length column.val)
        ((route (q6StateBefore context.original.bits column.val)
          (context.original.bits.get column))[index.val]'
            (by rw [← q6_length]; exact index.isLt)).1),
       frameTile context.turn
        ((route (q6StateBefore context.original.bits column.val)
          (context.original.bits.get column))[index.val]'
            (by rw [← q6_length]; exact index.isLt)).2) := by
  have typedBound : index.val <
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact index.isLt
  rw [List.get_eq_getElem, List.getElem_eq_iff]
  simp only [q6_moves_eq, List.getElem?_map,
    List.getElem?_eq_getElem typedBound, Option.map_some]

/-- The source's suffix-indexed origin, evaluated from Driver.origin.
No forward pitch is an input to the proof. -/
theorem q6_origin (length column : Nat) (bound : column < length) :
    stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver length column =
      pos (32 * (column : Int)) 0 0 := by
  have subtract : ((length - 1 - column : Nat) : Int) =
      ((length - 1 : Nat) : Int) - (column : Int) := by omega
  funext axis
  fin_cases axis <;>
    simp [stationOrigin, Position.translate, Tile.Construction.Passes.Driver.Driver.origin_apply,
      Tile.Construction.Prefix.PrefixReader.q6serDriver, pos, subtract] <;> ring

/-- The installed tile turn is the direction map of the same affine frame. -/
theorem frame_nbr (frame : NativeFrame) (point : Position 3) (direction : Direction 3) :
    nbr (frame.place point) (turnJ frame.turn direction) =
      frame.place (nbr point direction) := by
  change (QuarterTurn.rotateDirection (Tile.Construction.Native.QT.rhoPow frame.turn.val)
      direction).step +
      (frame.origin + QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow frame.turn.val)
          point) =
    frame.origin + QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow frame.turn.val)
      (direction.step + point)
  rw [QuarterTurn.rotateDirection_step, QuarterTurn.rotatePosition_add]
  abel

theorem place_nbr (context : ReceiverContext code) (point : Position 3)
    (direction : Direction 3) :
    nbr (context.place point) (turnJ context.turn direction) =
      context.place (nbr point direction) := by
  have result := frame_nbr context.firstFrame point direction
  have turn : context.firstFrame.turn = context.turn := rfl
  rw [turn, Tile.Construction.Tower.PredSeams.firstFrame_place,
      Tile.Construction.Tower.PredSeams.firstFrame_place] at result
  exact result

theorem place_shift_nbr (context : ReceiverContext code) (offset point : Position 3)
    (direction : Direction 3) :
    nbr (context.place (Position.translate offset point)) (turnJ context.turn direction) =
      context.place (Position.translate offset (nbr point direction)) := by
  rw [place_nbr]
  apply congrArg context.place
  change direction.step + (offset + point) = offset + (direction.step + point)
  abel

theorem q6_input_pred (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    nbr ((context.q6Moves column).get index).1
        (turnJ context.turn (inDir (q6StateBefore context.original.bits column.val)
          (context.original.bits.get column) index.val)) =
      (AuthSource.receiver context (.q6 column index) : AuthSource code hcode hseed).predCell := by
  obtain ⟨k, bound⟩ := index
  have typedBound : k < (route (q6StateBefore context.original.bits column.val)
      (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact bound
  rw [q6_get]
  dsimp only [Prod.fst]
  rw [place_shift_nbr]
  change context.place (Position.translate
      (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver context.original.bits.length
          column.val)
      (nbr ((route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column))[k]).1
        (inDir (q6StateBefore context.original.bits column.val)
          (context.original.bits.get column) k))) =
    receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column ⟨k, bound⟩)
  cases k with
  | succ k =>
      rw [nbr_in _ _ k typedBound, receiverPred, dif_pos (Nat.zero_lt_succ k), q6_get]
      rfl
  | zero =>
      rw [route_zero]
      have localInput : nbr (pos (-1) 1 1) zm = pos (-1) 1 0 := by
        funext axis
        fin_cases axis <;> rfl
      change context.place (Position.translate
          (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
              context.original.bits.length column.val)
          (nbr (pos (-1) 1 1) zm)) = _
      rw [localInput, receiverPred, dif_neg (Nat.lt_irrefl 0)]
      by_cases positive : 0 < column.val
      · rw [dif_pos positive]
        let previous : Fin context.original.bits.length :=
          ⟨column.val - 1, by have := column.isLt; omega⟩
        have lengthPositive : 0 < (context.q6Moves previous).length := by
          rw [q6_length]
          have := len_gt (q6StateBefore context.original.bits previous.val)
            (context.original.bits.get previous)
          omega
        let last : Fin (context.q6Moves previous).length :=
          ⟨(context.q6Moves previous).length - 1, by omega⟩
        change _ = lastCell context.gatePosition (context.q6Moves previous)
        rw [lastCell_of_last last (by dsimp [last]; omega), q6_get]
        have lastTyped : last.val + 1 =
            (route (q6StateBefore context.original.bits previous.val)
              (context.original.bits.get previous)).length := by
          rw [← q6_length]
          dsimp [last]
          omega
        rw [route_last _ _ last.val _ lastTyped]
        dsimp only [Prod.fst]
        apply congrArg context.place
        rw [q6_origin _ _ column.isLt, q6_origin _ _ previous.isLt]
        have previousVal : (previous.val : Int) = (column.val : Int) - 1 := by
          dsimp [previous]
          omega
        funext axis
        fin_cases axis <;> simp [Position.translate, pos, previousVal] <;> ring
      · rw [dif_neg positive]
        have zero : column.val = 0 := by omega
        rw [q6_origin _ _ column.isLt, zero]
        change context.place (Position.translate (pos (32 * (0 : Int)) 0 0)
          (pos (-1) 1 0)) = context.place (pos (-1) 1 0)
        congr 1
        funext axis
        fin_cases axis <;> rfl

theorem q6_input_mem_blocked (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    nbr ((context.q6Moves column).get index).1
        (turnJ context.turn (inDir (q6StateBefore context.original.bits column.val)
          (context.original.bits.get column) index.val)) ∈
      (AuthSource.receiver context (.q6 column index) : AuthSource code hcode hseed).Blk := by
  rw [q6_input_pred]
  exact predCell_mem_Blk _

theorem q6_entry_mem_blocked (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) (point : Position 3)
    (member : point ∈ Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc context.C
        context.M context.fields) :
    context.place point ∈
      (AuthSource.receiver context (.q6 column index) : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change context.place point ∈
    (needs hcode hseed (.receiver context .q6)).map Need.position
  unfold needs
  have need : (⟨.cut, context.place point⟩ : Need) ∈
      receiverNeeds hcode hseed context .q6 := by
    unfold receiverNeeds
    exact List.mem_map.mpr ⟨point, Finset.mem_toList.mpr member, rfl⟩
  exact List.mem_map.mpr ⟨_, need, rfl⟩

end

end Tile.Construction.Prefix.InteriorGeometry



end

-- source: Tile.Construction.Prefix.ActualBirthFrontier
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ActualBirthFrontier

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- At a genuine birth, the new position is outside the blocked cells of
every earlier registered source in the given tower. The source chosen by
the old records is retained literally. -/
theorem birth_not_mem_blocked {raw : RawSkeleton history} {n : Nat}
    (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c) :
    (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  intro hblocked
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have occupied := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past
    (history.placement c).position hblocked
  exact occupied (Tile.Construction.Invariant.ParentPresent.past_canAttach c past).2.1

end Tile.Construction.Prefix.ActualBirthFrontier



end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Prefix.ColumnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ColumnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos yp zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Prefix.StationRoute Tile.Construction.Prefix.StationContact

open Tile.Construction.Prefix.InteriorGeometry

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Passes.Out.OutgoingSource (stationOrigin)

open Tile.Construction.Family.OwnedFrame (turnJ)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Exact old terminal node, including its whole installed tile. -/
theorem q6_terminal_node (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (terminal : index.val + 1 = (context.q6Moves column).length) :
    (context.q6Moves column).get index =
      (context.place (Position.translate
        (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
            context.original.bits.length column.val)
        (pos 31 1 0)),
       frameTile context.turn (forkTile true
         (q6StateBefore context.original.bits column.val) (context.original.bits.get column))) := by
  have typedBound : index.val <
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact index.isLt
  have typedLast : index.val + 1 =
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact terminal
  rw [q6_get, route_last _ _ index.val typedBound typedLast]

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Prefix.ColumnRegistration



end

-- source: Tile.Construction.Prefix.ChainRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ChainHeadRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Both sides are the original tail-phase serial tile at index zero;
the different proofs of the index bound are irrelevant. -/
theorem headRole_faces :
    Tile.Construction.Prefix.WorkingReset.faces headRole =
      Tile.Construction.Prefix.WorkingReset.headTile := rfl

/-- The original whole-role repair theorem specialized to the actual
head. No Delete6 or old-key inequality is assumed. -/
theorem framed_head_seam_fixed (frame : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile frame
            Tile.Construction.Prefix.WorkingReset.headTile) =
      Tile.Construction.Frames.Frozen.tile frame
          Tile.Construction.Prefix.WorkingReset.headTile := by
  simpa only [headRole_faces] using
    Tile.Construction.Probe.RepairFamilyIdentity.working_reset_frozen_fixed frame headRole

/-- Exact whole-tile bridge between the installed structural CHAIN
rendering and the frame used by the terminal Q6 contact theorem. -/
theorem render_head (side : Fin 4) :
    Tile.Construction.Prefix.ProbeTailDrivers.renderS side
        Tile.Construction.Prefix.WorkingReset.headTile =
      Tile.Construction.Frames.Frozen.tile (side + 2)
          Tile.Construction.Prefix.WorkingReset.headTile := by
  change Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile (side + 2)
          Tile.Construction.Prefix.WorkingReset.headTile) = _
  exact framed_head_seam_fixed (side + 2)

end Tile.Construction.Prefix.Q6ChainHeadRepair

set_option autoImplicit false

namespace Tile.Construction.Prefix.ChainRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos yp zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Prefix.StationRoute Tile.Construction.Prefix.StationContact

open Tile.Construction.Prefix.InteriorGeometry

open Tile.Construction.Prefix.ColumnRegistration Tile.Construction.Prefix.Q6ChainHeadRepair

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Passes.Out.OutgoingSource (stationOrigin)

open Tile.Construction.Family.OwnedFrame (turnJ)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The first structural P role is the original working-reset tail head.
Only the source constructor list's head is exposed, not a stock census. -/
theorem p_roles_cons : Tile.Construction.Passes.Lift.ChainStock.roles .P =
    Sum.inl headRole :: (Tile.Construction.Passes.Lift.ChainStock.roles .P).tail := rfl

/-- The two original lists zipped by pmS have their literal first cell and
first structural role. No numeric tile lookup is used. -/
theorem pmS_head (side : Fin 4) (column : Int) :
    ∃ rest, Tile.Construction.Prefix.ProbeTailDrivers.pmS side (.P, column) =
      (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.addCell
          (Tile.Construction.Chain.Chain.col column) (-1, 2, 0)),
       Tile.Construction.Prefix.ProbeTailDrivers.renderS side
           Tile.Construction.Prefix.WorkingReset.headTile) :: rest := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.pmS
  rw [Tile.Construction.Chain.Chain.tmpl_cons .P, p_roles_cons]
  simp only [List.map_cons, List.zipWith_cons_cons]
  rw [Tile.Construction.Chain.Chain.headE_P]
  exact ⟨_, rfl⟩

/-- The complete first CHAIN move, with the original seam repair removed
by its existing whole-role fixed theorem. -/
theorem walkMovesS_head (side : Fin 4) (C M : Nat) :
    ∃ rest, Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS side C M =
      (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col ((C : Int) + 2))
            (-1, 2, 0)),
       Tile.Construction.Frames.Frozen.tile (side + 2)
           Tile.Construction.Prefix.WorkingReset.headTile) :: rest := by
  obtain ⟨tail, first⟩ := pmS_head side ((C : Int) + 2)
  unfold Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS
  rw [Tile.Construction.Prefix.ProbeTailDrivers.routeS, first, List.cons_append, render_head]
  exact ⟨_, rfl⟩

theorem chain_length_pos (context : ReceiverContext code) :
    0 < context.chainMoves.length := by
  obtain ⟨rest, first⟩ := walkMovesS_head context.side context.C context.M
  unfold ReceiverContext.chainMoves
  rw [first, List.length_map, List.length_cons] <;> omega

/-- Evaluate both coordinates and the whole installed tile at actual CHAIN
index zero. The context's position-only lane map is unchanged. -/
theorem chain_first_node (context : ReceiverContext code)
    (index : Fin context.chainMoves.length) (firstIndex : index.val = 0) :
    context.chainMoves.get index =
      (context.place (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col
            ((context.C : Int) + 2)) (-1, 2, 0))),
       Tile.Construction.Frames.Frozen.tile context.turn
           Tile.Construction.Prefix.WorkingReset.headTile) := by
  obtain ⟨rest, first⟩ := walkMovesS_head context.side context.C context.M
  have mapped : context.chainMoves =
      (context.place (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col
            ((context.C : Int) + 2)) (-1, 2, 0))),
       Tile.Construction.Frames.Frozen.tile context.turn
           Tile.Construction.Prefix.WorkingReset.headTile) ::
        rest.map (fun move => (context.place move.1, move.2)) := by
    unfold ReceiverContext.chainMoves
    rw [first, List.map_cons]
    rfl
  rw [List.get_eq_getElem, List.getElem_eq_iff, firstIndex, mapped] <;> rfl

theorem original_length (context : ReceiverContext code) :
    context.original.bits.length = context.C + 2 := by
  rw [context.word_eq]
  exact context.fields.full_length

/-- The final original cap is the terminal fork's next-LU blocker. -/
theorem original_final_cap_mem (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (lastColumn : column.val + 1 = context.original.bits.length) :
    Position.translate
        (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
            context.original.bits.length column.val)
        (pos 31 1 1) ∈
      Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc context.C context.M
          context.fields := by
  have finalOffset : (context.fields.word.length : Int) - 1 = (column.val : Int) := by
    rw [← context.word_eq]
    omega
  have samePosition : Position.translate
      (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver context.original.bits.length
          column.val)
      (pos 31 1 1) = Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.finalCap context.C context.M
          context.fields := by
    rw [q6_origin _ _ column.isLt]
    unfold Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.finalCap
    have columnCap : Position.translate (pos (32 * (column.val : Int)) 0 0)
        (pos 31 1 1) = Tile.Construction.Chain.Chain.cp (column.val : Int)
          (Tile.Construction.Probe.RowReset.posCell (Tile.Construction.Prefix.PrefixReader.exitGuard
              true)) := by
      funext axis
      fin_cases axis <;>
        simp [Position.translate, Tile.Construction.Prefix.PrefixReader.exitGuard,
            Tile.Construction.Chain.Chain.cp,
          Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
              Tile.Construction.Chain.Chain.col,
          Tile.Construction.Probe.RowReset.posCell, pos]
    exact columnCap.trans (congrArg (fun offset : Int => Tile.Construction.Chain.Chain.cp offset
      (Tile.Construction.Probe.RowReset.posCell (Tile.Construction.Prefix.PrefixReader.exitGuard
          true))) finalOffset.symm)
  rw [samePosition]
  simp only [Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc, Finset.mem_union,
      Finset.mem_singleton] <;> tauto

theorem q6_terminal_zp_mem_blocked (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (lastColumn : column.val + 1 = context.original.bits.length) :
    nbr ((context.q6Moves column).get index).1 (turnJ context.turn zp) ∈
      (AuthSource.receiver context (.q6 column index) : AuthSource code hcode hseed).Blk := by
  rw [q6_terminal_node context column index terminal]
  dsimp only [Prod.fst]
  rw [place_shift_nbr]
  have localCap : nbr (pos 31 1 0) zp = pos 31 1 1 := by
    funext axis
    fin_cases axis <;> rfl
  rw [localCap]
  exact q6_entry_mem_blocked context column index _
    (original_final_cap_mem context column lastColumn)

/-- Existing final-fork yp classification over the actual whole stock.
Both the done state and whole working-reset head tile are conclusions. -/
theorem fork_star_yp (turn : Fin 4) (state : State) (bit : Bool) (k : Nat)
    (bound : k < (route state bit).length)
    (terminal : k + 1 = (route state bit).length)
    (tile : PhysicalTile 3 String)
    (member : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (contact : tile (turnJ turn yp).opposite =
      frameTile turn (forkTile true state bit) (turnJ turn yp)) :
    (step state bit).2 = .done ∧
      tile =
          Tile.Construction.Frames.Frozen.tile turn
          Tile.Construction.Prefix.WorkingReset.headTile := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff tile).mp member with
      ⟨old, _⟩ | added
  · exact fork_U5_yp turn state bit k bound terminal tile old contact
  · exfalso
    have label : frameTile turn (forkTile true state bit) (turnJ turn yp) =
        some (Tile.Construction.Frames.Frozen.label turn
          (labelSpell (.resetStart true (resetKey (step state bit).2)))) := by
      rw [frameTile_face] <;> rfl
    exact N_no_label _ turn _ (fork_mem_U5 turn state bit k bound terminal)
      _ label tile added _ (contact.trans label)

/-- The literal first CHAIN node is the final Q6 fork's yp successor. -/
theorem q6_fork_chain_node (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (first : Fin context.chainMoves.length)
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (lastColumn : column.val + 1 = context.original.bits.length)
    (firstIndex : first.val = 0) :
    context.chainMoves.get first =
      (nbr ((context.q6Moves column).get index).1 (turnJ context.turn yp),
       Tile.Construction.Frames.Frozen.tile context.turn
           Tile.Construction.Prefix.WorkingReset.headTile) := by
  rw [chain_first_node context first firstIndex,
    q6_terminal_node context column index terminal]
  dsimp only [Prod.fst]
  rw [place_shift_nbr]
  have localExit : nbr (pos 31 1 0) yp = pos 31 2 0 := by
    funext axis
    fin_cases axis <;> rfl
  rw [localExit]
  refine Prod.ext ?_ rfl
  apply congrArg context.place
  rw [q6_origin _ _ column.isLt]
  have columnNat : column.val = context.C + 1 := by
    have length := original_length context
    omega
  have columnInt : (column.val : Int) = (context.C : Int) + 1 := by
    exact_mod_cast columnNat
  funext axis
  fin_cases axis <;>
    simp [Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col,
      Position.translate, pos, columnInt] <;> ring

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Actual final-fork contact derives the done state and exact whole CHAIN
head node, without assuming either a forward face or a completed Q6 run. -/
theorem raw_q6_chain_node (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver context (.q6 column index))
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (lastColumn : column.val + 1 = context.original.bits.length) :
    (step (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).2 = .done ∧
      context.chainMoves.get ⟨0, chain_length_pos context⟩ =
        ((history.placement child).position, (history.placement child).tile) := by
  let first : Fin context.chainMoves.length := ⟨0, chain_length_pos context⟩
  change _ ∧ context.chainMoves.get first = _
  have fresh := Tile.Construction.Prefix.ActualBirthFrontier.birth_not_mem_blocked
    T child atRank parent earlier
  rw [source] at fresh
  have parentNode : (context.q6Moves column).get index =
      ((history.placement parent).position, (history.placement parent).tile) := by
    have node := (prevOf T child atRank parent earlier).node_eq
    rw [source] at node
    exact node
  obtain ⟨rawPosition, rawTile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw
    (show Tile.Construction.Invariant.ParentPresent.ParentOf raw parent child from parentRef)
  have parentPosition : (raw.parent child).atom.position =
      ((context.q6Moves column).get index).1 :=
    rawPosition.trans (congrArg Prod.fst parentNode).symm
  have parentTile : (raw.parent child).atom.tile =
      ((context.q6Moves column).get index).2 :=
    rawTile.trans (congrArg Prod.snd parentNode).symm
  have back : nbr ((context.q6Moves column).get index).1
      (raw.parent child).direction.opposite = (history.placement child).position := by
    rw [← parentPosition, ← (raw.parent child).adjacent]
    exact nbr_nbr_opposite _ _
  obtain ⟨direction, directionEq⟩ : ∃ direction : Direction 3,
      (raw.parent child).direction.opposite = turnJ context.turn direction :=
    ⟨(turnJ context.turn).symm (raw.parent child).direction.opposite, by simp⟩
  have childDirection : (raw.parent child).direction =
      (turnJ context.turn direction).opposite := by
    have equality := congrArg Direction.opposite directionEq
    simpa only [Direction.opposite_opposite] using equality
  have positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (history.placement child).tile (raw.parent child).atom.tile
      (raw.parent child).direction := by
    have result := (raw.parent child).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue] at result
    exact result
  obtain ⟨label, childFace, parentFace⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  rw [parentTile, q6_terminal_node context column index terminal] at parentFace
  dsimp only [Prod.snd] at parentFace
  rw [directionEq] at parentFace
  rw [childDirection] at childFace
  have typedBound : index.val <
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact index.isLt
  have typedLast : index.val + 1 =
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact terminal
  have nonblank : forkTile true (q6StateBefore context.original.bits column.val)
      (context.original.bits.get column) direction ≠ none := by
    intro blank
    rw [frameTile_face, blank] at parentFace
    cases parentFace
  rcases fork_faces (q6StateBefore context.original.bits column.val)
      (context.original.bits.get column) direction nonblank with input | cap | output
  · exfalso
    apply fresh
    rw [← back, directionEq, input]
    have blocked := q6_input_mem_blocked (hcode := hcode) (hseed := hseed)
      context column index
    rw [fork_input _ _ index.val typedBound typedLast] at blocked
    exact blocked
  · exfalso
    apply fresh
    rw [← back, directionEq, cap]
    exact q6_terminal_zp_mem_blocked context column index terminal lastColumn
  · rw [output] at parentFace childFace
    obtain ⟨done, exactTile⟩ := fork_star_yp context.turn
      (q6StateBefore context.original.bits column.val) (context.original.bits.get column)
      index.val typedBound typedLast (history.placement child).tile
      (history.placement_mem child) (childFace.trans parentFace.symm)
    have exactPosition := back
    rw [directionEq, output] at exactPosition
    refine ⟨done, ?_⟩
    rw [q6_fork_chain_node context column index first terminal lastColumn rfl]
    exact Prod.ext exactPosition exactTile.symm

/-- Actual final-column terminal-fork branch of SourceRegistration. The
same HEAD bound and raw parent are consumed by the existing checked assembly. -/
theorem raw_q6_chain_admitted_proof (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver context (.q6 column index))
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (lastColumn : column.val + 1 = context.original.bits.length) :
    Tile.Construction.Select.SeamLifts.Admitted raw child (prevOf T child atRank) := by
  let first : Fin context.chainMoves.length := ⟨0, chain_length_pos context⟩
  have node : (AuthSource.receiver context (.chain first) : AuthSource code hcode hseed).move =
      ((history.placement child).position, (history.placement child).tile) :=
    (raw_q6_chain_node raw T child atRank parent earlier parentRef context column index
      source terminal lastColumn).2
  have root : (AuthSource.receiver context (.chain first) : AuthSource code hcode hseed).RootBound
      history child := by
    have oldRoot := (prevOf T child atRank parent earlier).root_bound
    rw [source] at oldRoot
    obtain ⟨⟨head, headRef, headBefore, headPosition, headTile⟩, _⟩ := oldRoot
    exact ⟨⟨head, headRef, Nat.le_trans headBefore (Nat.le_of_lt earlier),
      headPosition, headTile⟩, True.intro⟩
  refine Tile.Construction.Select.SeamLifts.admit_birth raw child parent earlier
      (prevOf T child atRank)
    parentRef (.receiver context (.chain first)) node True.intro root True.intro ?_ ?_
  · rw [source]
    exact AuthSourceEdge.receiver context (.q6 column index) (.chain first)
      (ReceiverEdge.q6Chain column index first lastColumn terminal rfl)
  · intro dispatch impossible
    cases impossible

end

end Tile.Construction.Prefix.ChainRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.ChainRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos yp zp) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Prefix.StationRoute in
open Tile.Construction.Prefix.StationContact in
open Tile.Construction.Prefix.Q6ChainHeadRepair in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Passes.Out.OutgoingSource (stationOrigin) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver context (.q6 column index))
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (lastColumn : column.val + 1 = context.original.bits.length),
    Tile.Construction.Select.SeamLifts.Admitted raw child (prevOf T child atRank) :=
  @Tile.Construction.Prefix.ChainRegistration.raw_q6_chain_admitted_proof
end
