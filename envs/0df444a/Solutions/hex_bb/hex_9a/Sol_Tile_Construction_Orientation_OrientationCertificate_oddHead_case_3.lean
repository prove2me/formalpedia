-- Prove2me | solution 3 for Tile.Construction.Orientation.OrientationCertificate.oddHead_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:31:56.876076+00:00
-- url     : https://prove2.me/submissions/46378017-c557-4d5f-9b09-93cb78114cd2

import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Definitions.hex_10.hex_0c.Def_Tile_Construction_Prefix_HeadReaderStation
import Theorems.hex_57.hex_33.Thm_Tile_Construction_Head_OwnershipOdd_receiver_source
import Definitions.hex_7f.hex_3e.Def_Tile_Construction_Orientation_OrientationCertificate
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_stock_image {j : Fin 4} {F : Tile.Construction.Family.Family String}
    {s : PhysicalTile 3 String} (hs : s ∈ F.stock) :
    tile j s ∈ (family j F).stock := by
  rw [stock_family]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Prefix.ProbeFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

/-- The typed station stock is exactly the image of source station roles. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

/-- String stock membership retains a source-role witness. This makes no
injectivity claim about label spelling or physical tile identity. -/
theorem mem_stringFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stringFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3)
        (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece p s b ∧ physicalSpell a = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨i, rfl⟩
    rcases (mem_stationFamily_stock_iff (stationTile i)).mp
        (Tile.Construction.Family.Family.gen_mem_stock stationFamily i) with ⟨p, s, b, q, hmem⟩
    exact ⟨p, s, b, q, stationTile i, hmem, rfl⟩
  · rintro ⟨p, s, b, q, a, hmem, rfl⟩
    obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp
      ((mem_stationFamily_stock_iff a).mpr ⟨p, s, b, q, hmem⟩)
    exact ⟨i, by
      change physicalSpell (stationFamily.gen i) = physicalSpell a
      exact congrArg physicalSpell hi⟩

/-- A String receiver in this leaf has an actual semantic station role on the
queried face. The common inventory must still account for other families
sharing that wire. -/
theorem mem_stringFamily_fibre_iff (e : Direction 3) (l : String)
    (t : PhysicalTile 3 String) :
    t ∈ stringFamily.fibre e (some l) ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3)
        (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece p s b ∧
        physicalSpell a = t ∧ physicalSpell a e = some l := by
  constructor
  · intro ht
    obtain ⟨hs, he⟩ := (Tile.Construction.Family.Family.mem_fibre).mp ht
    obtain ⟨p, s, b, q, a, ha, hta⟩ := (mem_stringFamily_stock_iff t).mp hs
    exact ⟨p, s, b, q, a, ha, hta, by simpa [hta] using he⟩
  · rintro ⟨p, s, b, q, a, ha, rfl, he⟩
    exact (Tile.Construction.Family.Family.mem_fibre).mpr
      ⟨(mem_stringFamily_stock_iff _).mpr ⟨p, s, b, q, a, ha, rfl⟩, he⟩

end Tile.Construction.Prefix.ProbeFamily



end

-- source: Tile.Construction.Prefix.OddFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

/-- String stock membership retains a source-role witness. This makes no
injectivity claim about label spelling or physical tile identity. -/
theorem mem_stringFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stringFamily.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3) (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece true s b ∧ physicalSpell a = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨i, rfl⟩
    rcases (mem_stationFamily_stock_iff (stationTile i)).mp
        (Tile.Construction.Family.Family.gen_mem_stock stationFamily i) with ⟨s, b, q, hmem⟩
    exact ⟨s, b, q, stationTile i, hmem, rfl⟩
  · rintro ⟨s, b, q, a, hmem, rfl⟩
    obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp
      ((mem_stationFamily_stock_iff a).mpr ⟨s, b, q, hmem⟩)
    exact ⟨i, by
      change physicalSpell (stationFamily.gen i) = physicalSpell a
      exact congrArg physicalSpell hi⟩

end Tile.Construction.Prefix.OddFamily



end

-- source: Tile.Construction.Prefix.WorkingReset
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.WorkingReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

open Tile.Construction.Prefix.Stitch (ResetPhase points producer finalDirection)

/-- Source-local fibre characterization keeps the geometric reset witness
rather than a generated stock row. Full-stock exclusion remains separate. -/
theorem mem_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ r : ResetRole, faces r = t ∧ t d = some l := by
  rw [Tile.Construction.Family.Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨r,hr⟩,he⟩ => ⟨r,hr,he⟩, fun ⟨r,hr,he⟩ => ⟨⟨r,hr⟩,he⟩⟩

end Tile.Construction.Prefix.WorkingReset



end

-- source: Tile.Construction.Prefix.Decrement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Decrement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

/-- The direct-even repair and odd reader both retain the raw HEAD interfaces. -/
theorem reader_eq_raw (p b : Bool) : reader p b = rawTile p .head b .lu := by
  funext e
  cases p <;> simp [reader, Tile.Construction.Prefix.EvenStation.reader, readerTile,
    Tile.Construction.Prefix.Transition.hasTail]

/-- The even literal key is the restored direct-even HEAD reader. -/
theorem even_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[0] = family.gen (0 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- The odd literal key is the native odd HEAD reader. -/
theorem odd_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[1] = family.gen (1 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

end Tile.Construction.Prefix.Decrement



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

/-- The source reader xm face carries only the LN0 or LN1 reader keys. -/
theorem reader_xm_key (s : State) (b : Bool) (r : Role) :
    (readerTile true s b r xm).bind lnKey =
      match r with
      | .ln => some (true,s,0)
      | .pb => some (true,s,1)
      | _ => none := by
  cases r <;> cases b <;> by_cases ht : hasTail s = true <;>
    simp [readerTile, rawTile, ht, lnKey, xm, xp, ym, yp, zm, zp]

end Tile.Construction.Prefix.StationRouteReceivers



end

-- source: Tile.Construction.Prefix.StringLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StringLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

/-- Reading a fixed prefix never evaluates the symbolic suffix. -/
theorem prefix_char (k : Nat) (pre tail : String) (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

theorem suffix_char (k : Nat) (head tail : String)
    (hk : k < tail.toList.reverse.length) :
    (head ++ tail).toList.reverse[k]? = tail.toList.reverse[k]? := by
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left hk]

theorem prefixes_ne (k : Nat) (a b x y : String)
    (ha : k < a.toList.length) (hb : k < b.toList.length)
    (hne : a.toList[k]? ≠ b.toList[k]?) : a ++ x ≠ b ++ y := by
  intro h
  have hc := congrArg (fun text : String => text.toList[k]?) h
  rw [prefix_char k a x ha, prefix_char k b y hb] at hc
  exact hne hc

theorem wrap_eq (l : Label) :
    labelSpell (.downDown l) = "z9-down[z9-down[" ++ labelSpell l ++ "]]" := rfl

theorem wrap_inj {a b : Label}
    (h : labelSpell (.downDown a) = labelSpell (.downDown b)) :
    labelSpell a = labelSpell b := by
  change ("z9-down[z9-down[" ++ labelSpell a) ++ "]]" =
    ("z9-down[z9-down[" ++ labelSpell b) ++ "]]" at h
  exact (String.append_right_inj "z9-down[z9-down[").mp
    ((String.append_left_inj "]]").mp h)

theorem closing_brackets : "]" ++ "]]" = "]]]" := by decide

theorem ln_render (p : Parity) (s : State) (i : Fin 2) :
    labelSpell (.north (.ln p s i)) = "c43-r1-north[north17[base,ln[" ++
      (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString i.val ++ "]]]") := by
  change ("c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString i.val ++ "]") ++
    "]]") = _
  rw [show "c43-r1-north[north17[base,ln[" =
    "c43-r1-north[north17[base," ++ "ln[" from by decide]
  simp only [String.append_assoc, closing_brackets]

theorem ln_true_render (s : State) (i : Fin 2) :
    labelSpell (.north (.ln true s i)) =
      ("c43-r1-north[north17[base,ln[o,o:k" ++ sourceName s) ++
        ("," ++ toString i.val ++ "]]]") := by
  rw [ln_render]
  change ("c43-r1-north[north17[base,ln[" ++
    ("o" ++ "," ++ ("o" ++ ":k" ++ sourceName s) ++ "," ++ toString i.val ++ "]]]")) = _
  rw [show "c43-r1-north[north17[base,ln[o,o:k" =
    "c43-r1-north[north17[base,ln[" ++ "o" ++ "," ++ "o" ++ ":k" from by decide]
  simp only [String.append_assoc]

/-- Each semantic constructor supplies a short literal prefix. A non-LN
constructor differs from the LN prefix before any state or index payload. -/
theorem spelling_prefix (l : Label) :
    ∃ pre tail : String, labelSpell l = pre ++ tail ∧
      0 < pre.toList.length ∧
      pre.toList[0]? = (match l with | .downDown _ => some 'z' | _ => some 'c') ∧
      (lnKey l = none → ∃ k : Nat, k < pre.toList.length ∧
        k < "c43-r1-north[north17[base,ln[".toList.length ∧
        pre.toList[k]? ≠ "c43-r1-north[north17[base,ln[".toList[k]?) := by
  cases l with
  | north port =>
      cases port with
      | lo p s n =>
          refine ⟨"c43-r1-north[north17[base,lo[", (paritySpell p ++ "," ++ stateSpell p s ++ "," ++
              toString n ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,lo[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("lo[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ toString n ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,lo[" =
              "c43-r1-north[north17[base," ++ "lo[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨27, by decide, by decide, by decide⟩
      | ln p s n =>
          refine ⟨"c43-r1-north[north17[base,ln[", (paritySpell p ++ "," ++ stateSpell p s ++ "," ++
              toString n.val ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,ln[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("ln[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ toString n.val ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,ln[" =
              "c43-r1-north[north17[base," ++ "ln[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro h
            change (some _ : Option (Parity × State × Fin 2)) = none at h
            cases h
      | bi p s =>
          refine ⟨"c43-r1-north[north17[base,bi[", (paritySpell p ++ "," ++ stateSpell p s ++
              "]]]"), ?_, by decide, (by change "c43-r1-north[north17[base,bi[".toList[0]? =
                                          some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("bi[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,bi[" =
              "c43-r1-north[north17[base," ++ "bi[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | cp p s =>
          refine ⟨"c43-r1-north[north17[base,cp[", (paritySpell p ++ "," ++ stateSpell p s ++
              "]]]"), ?_, by decide, (by change "c43-r1-north[north17[base,cp[".toList[0]? =
                                          some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("cp[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,cp[" =
              "c43-r1-north[north17[base," ++ "cp[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | branch p s b =>
          refine ⟨"c43-r1-north[north17[base,branch[", (paritySpell p ++ "," ++ stateSpell p s ++
              "," ++ bitSpell b ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,branch[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("branch[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ bitSpell b ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,branch[" =
              "c43-r1-north[north17[base," ++ "branch[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | q p s b =>
          refine ⟨"c43-r1-north[north17[base,q[", (paritySpell p ++ "," ++ stateSpell p s ++ "," ++
              bitSpell b ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,q[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("q[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ bitSpell b ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,q[" =
              "c43-r1-north[north17[base," ++ "q[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | d p s b =>
          refine ⟨"c43-r1-north[north17[base,d[", (paritySpell p ++ "," ++ stateSpell p s ++ "," ++
              bitSpell b ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,d[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("d[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ bitSpell b ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,d[" =
              "c43-r1-north[north17[base," ++ "d[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | sa p s b =>
          refine ⟨"c43-r1-north[north17[base,sa[", (paritySpell p ++ "," ++ stateSpell p s ++ "," ++
              bitSpell b ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,sa[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("sa[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ bitSpell b ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,sa[" =
              "c43-r1-north[north17[base," ++ "sa[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | store tr edge =>
          refine ⟨"c43-r1-north[north17[base,store[", (transitionSpell tr ++ "," ++
              storeEdgeSpell edge ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,store[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("store[" ++ transitionSpell tr ++ "," ++
              storeEdgeSpell edge ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,store[" =
              "c43-r1-north[north17[base," ++ "store[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | northPath tr edge =>
          refine ⟨"c43-r1-north[north17[base,np[", (transitionSpell tr ++ "," ++ toString edge ++
              "]]]"), ?_, by decide, (by change "c43-r1-north[north17[base,np[".toList[0]? =
                                          some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("np[" ++ transitionSpell tr ++ "," ++
              toString edge ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,np[" =
              "c43-r1-north[north17[base," ++ "np[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | evenJog tr edge =>
          refine ⟨"c43-r1-north[north17[base,even-jog[", (transitionSpell tr ++ "," ++
              toString edge.val ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,even-jog[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("even-jog[" ++ transitionSpell tr ++ "," ++
              toString edge.val ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,even-jog[" =
              "c43-r1-north[north17[base," ++ "even-jog[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | evenDrop tr edge =>
          refine ⟨"c43-r1-north[north17[base,even-drop[", (transitionSpell tr ++ "," ++
              toString edge.val ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,even-drop[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("even-drop[" ++ transitionSpell tr ++ "," ++
              toString edge.val ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,even-drop[" =
              "c43-r1-north[north17[base," ++ "even-drop[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | oddRepair tr edge =>
          refine ⟨"c43-r1-north[north17[base,odd-repair[", (transitionSpell tr ++ "," ++
              toString edge ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,odd-repair[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("odd-repair[" ++ transitionSpell tr ++ "," ++
              toString edge ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,odd-repair[" =
              "c43-r1-north[north17[base," ++ "odd-repair[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | returnPath tr edge =>
          refine ⟨"c43-r1-north[north17[base,return[", (transitionSpell tr ++ "," ++
              toString edge ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,return[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("return[" ++ transitionSpell tr ++ "," ++
              toString edge ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,return[" =
              "c43-r1-north[north17[base," ++ "return[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | bridge tr number outgoing =>
          refine ⟨"c43-r1-north[north17[bridge,", (transitionSpell tr ++ "," ++
              toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"),
              ?_, by decide, (by change "c43-r1-north[north17[bridge,".toList[0]? =
                                  some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
              toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]") = _
            simp only [String.append_assoc]
          · intro _
            exact ⟨22, by decide, by decide, by decide⟩
  | guide p s port =>
      cases port with
      | entrance =>
          refine ⟨"c43-r1-guide-in[", (paritySpell p ++ "," ++ sourceName s ++ "]"), ?_, by decide,
              (by change "c43-r1-guide-in[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]") = _
            simp only [String.append_assoc]
          · intro _
            exact ⟨7, by decide, by decide, by decide⟩
      | edge i =>
          refine ⟨"c43-r1-edge[guide,", (paritySpell p ++ "," ++ sourceName s ++ "," ++
              toString i.val ++ "]"), ?_, by decide, (by change "c43-r1-edge[guide,".toList[0]? =
                                                          some 'c'; decide), ?_⟩
          · change ("c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
              toString i.val ++ "]") = _
            simp only [String.append_assoc]
          · intro _
            exact ⟨7, by decide, by decide, by decide⟩
      | fork =>
          refine ⟨"c43-r1-guide-fork[", (paritySpell p ++ "," ++ sourceName s ++ "]"),
              ?_, by decide, (by change "c43-r1-guide-fork[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]") = _
            simp only [String.append_assoc]
          · intro _
            exact ⟨7, by decide, by decide, by decide⟩
  | downDown a =>
      refine ⟨"z9-down[z9-down[", (labelSpell a ++ "]]"), ?_, by decide,
          (by change "z9-down[z9-down[".toList[0]? = some 'z'; decide), ?_⟩
      · change ("z9-down[z9-down[" ++ labelSpell a ++ "]]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨0, by decide, by decide, by decide⟩
  | entryRoute =>
      refine ⟨"c43-r1-Q6SER[entry-route]", (""), ?_, by decide,
          (by change "c43-r1-Q6SER[entry-route]".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SER[entry-route]" ++ "") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | resetStart p key =>
      refine ⟨"c43-r1-reset-start[", (paritySpell p ++ "," ++ resetKeySpell key ++ "]"),
          ?_, by decide, (by change "c43-r1-reset-start[".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | doubleIn p s b =>
      refine ⟨"c43-r1-Q6SER-double-in[", (paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]"), ?_, by decide, (by change "c43-r1-Q6SER-double-in[".toList[0]? =
                                                  some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | doubleOut p s b =>
      refine ⟨"c43-r1-Q6SER-double-out[", (paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]"), ?_, by decide, (by change "c43-r1-Q6SER-double-out[".toList[0]? =
                                                  some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | doubleEdge p s b i =>
      refine ⟨"c43-r1-edge[Q6SER,double-store,", (paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "," ++ toString i.val ++ "]"), ?_, by decide,
          (by change "c43-r1-edge[Q6SER,double-store,".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "," ++ toString i.val ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | markIn p s =>
      refine ⟨"c43-r1-Q6SEAL-mark[", (guidePortSpell p s .entrance ++ "]"), ?_, by decide,
          (by change "c43-r1-Q6SEAL-mark[".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s .entrance ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | markEdge p s i =>
      refine ⟨"c43-r1-edge[Q6SEAL,mark,", (guidePortSpell p s .entrance ++ "," ++ toString i ++
          "]"), ?_, by decide, (by change "c43-r1-edge[Q6SEAL,mark,".toList[0]? = some 'c'; decide),
          ?_⟩
      · change ("c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++ "," ++ toString i ++
          "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | backwriteIn =>
      refine ⟨"c43-r1-Q6SER[backwrite,o,in]", (""), ?_, by decide,
          (by change "c43-r1-Q6SER[backwrite,o,in]".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SER[backwrite,o,in]" ++ "") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | backwriteEdge i =>
      refine ⟨"c43-r1-edge[Q6SER,backwrite,o,", (toString i.val ++ "]"), ?_, by decide,
          (by change "c43-r1-edge[Q6SER,backwrite,o,".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | backwriteResume =>
      refine ⟨"c43-r1-Q6SER[backwrite,o,resume]", (""), ?_, by decide,
          (by change "c43-r1-Q6SER[backwrite,o,resume]".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SER[backwrite,o,resume]" ++ "") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩

theorem spelling_first (l : Label) :
    (labelSpell l).toList[0]? =
      (match l with | .downDown _ => some 'z' | _ => some 'c') := by
  obtain ⟨pre, tail, he, hlen, hchar, _⟩ := spelling_prefix l
  rw [he, prefix_char 0 pre tail hlen]
  exact hchar

theorem ln_source_of_eq (s s' : State)
    (h : labelSpell (.north (.ln true s 0)) = labelSpell (.north (.ln true s' 0))) :
    sourceName s = sourceName s' := by
  rw [ln_true_render s 0, ln_true_render s' 0] at h
  exact (String.append_right_inj "c43-r1-north[north17[base,ln[o,o:k").mp
    ((String.append_left_inj ("," ++ toString (0 : Fin 2).val ++ "]]]")).mp h)

theorem ln_one_ne_zero (s s' : State) :
    labelSpell (.north (.ln true s 1)) ≠ labelSpell (.north (.ln true s' 0)) := by
  intro h
  rw [ln_true_render s 1, ln_true_render s' 0] at h
  have hc := congrArg (fun text : String => text.toList.reverse[3]?) h
  rw [suffix_char 3 _ ("," ++ toString (1 : Fin 2).val ++ "]]]") (by decide),
    suffix_char 3 _ ("," ++ toString (0 : Fin 2).val ++ "]]]") (by decide)] at hc
  exact (by decide : ("," ++ toString (1 : Fin 2).val ++ "]]]").toList.reverse[3]? ≠
    ("," ++ toString (0 : Fin 2).val ++ "]]]").toList.reverse[3]?) hc

/-- A label with no typed LN namespace cannot spell an unwrapped LN port.
Only fixed namespace characters are inspected, independently of state names. -/
theorem noLN_base_ne (l : Label) (h : lnKey l = none)
    (p : Parity) (s : State) (i : Fin 2) :
    labelSpell l ≠ labelSpell (.north (.ln p s i)) := by
  obtain ⟨pre, tail, he, _, _, hsep⟩ := spelling_prefix l
  obtain ⟨k, hk, hk', hne⟩ := hsep h
  rw [he, ln_render]
  exact prefixes_ne k _ _ _ _ hk hk' hne

/-- The same namespace exclusion under the one source tail wrapper. -/
theorem noLN_wrapped_ne (l : Label) (h : lnKey l = none)
    (p : Parity) (s : State) (i : Fin 2) :
    labelSpell l ≠ labelSpell (.downDown (.north (.ln p s i))) := by
  intro he
  cases l with
  | downDown a => exact noLN_base_ne a h p s i (wrap_inj he)
  | _ =>
      have hc := congrArg (fun text : String => text.toList[0]?) he
      rw [spelling_first, spelling_first] at hc
      exact (by decide : (some 'c' : Option Char) ≠ some 'z') hc

/-- Targeted source localization before String decoding: a source tile
receiving the LN spelling must belong to the original reader piece. -/
theorem station_ln_spelling_reader (s s' : State) (b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ Tile.Construction.Prefix.Station.stationPiece true s' b')
    (hf : physicalSpell t xm = some (labelSpell (lnPort s))) :
    ∃ r : Role, (readerPos b' r, readerTile true s' b' r) = (q,t) := by
  rcases station_reader_or_noLN s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    exact ⟨r,he⟩
  · have hn := hn xm
    cases he : t xm with
    | none => simp [physicalSpell, he] at hf
    | some l =>
      simp only [physicalSpell, he, Option.map_some, Option.some.injEq] at hf
      simp only [he, Option.bind_some] at hn
      unfold lnPort at hf
      split_ifs at hf
      · exact False.elim (noLN_wrapped_ne l hn true s 0 hf)
      · exact False.elim (noLN_base_ne l hn true s 0 hf)

theorem pb_input_ne_ln (s s' : State) (b' : Bool) :
    physicalSpell (readerTile true s' b' .pb) xm ≠ some (labelSpell (lnPort s)) := by
  intro he
  cases ht : Tile.Construction.Prefix.Transition.hasTail s <;>
    cases ht' : Tile.Construction.Prefix.Transition.hasTail s' <;>
    simp [physicalSpell, readerTile, rawTile, lnPort, ht, ht', xm, xp, zm] at he
  all_goals first
    | exact ln_one_ne_zero s' s he
    | exact ln_one_ne_zero s' s (wrap_inj he)
    | (have hc := congrArg (fun text : String => text.toList[0]?) he
       rw [spelling_first, spelling_first] at hc
       first
       | exact (by decide : (some 'c' : Option Char) ≠ some 'z') hc
       | exact (by decide : (some 'z' : Option Char) ≠ some 'c') hc)

theorem noLN_port_ne (g : Option Label) (hg : g.bind lnKey = none)
    (s : State) : g.map labelSpell ≠ some (labelSpell (lnPort s)) := by
  intro hf
  cases g with
  | none => simp at hf
  | some l =>
    simp only [Option.bind_some] at hg
    simp only [Option.map_some, Option.some.injEq] at hf
    unfold lnPort at hf
    split_ifs at hf
    · exact noLN_wrapped_ne l hg true s 0 hf
    · exact noLN_base_ne l hg true s 0 hf

theorem reader_ln_spelling_role (s s' : State) (b' : Bool) (r : Role)
    (hf : physicalSpell (readerTile true s' b' r) xm = some (labelSpell (lnPort s))) :
    r = .ln := by
  cases r <;> first
    | rfl
    | exact False.elim (pb_input_ne_ln s s' b' hf)
    | exact False.elim (noLN_port_ne _ (by rw [reader_xm_key]) s hf)

theorem ln_physical_of_input (s s' : State) (b b' : Bool)
    (hf : physicalSpell (readerTile true s' b' .ln) xm = some (labelSpell (lnPort s))) :
    physicalSpell (readerTile true s' b' .ln) = physicalSpell (readerTile true s b .ln) := by
  cases ht : Tile.Construction.Prefix.Transition.hasTail s <;>
    cases ht' : Tile.Construction.Prefix.Transition.hasTail s' <;>
    simp [physicalSpell, readerTile, rawTile, lnPort, ht, ht', xm, xp, zm] at hf
  all_goals first
    | (have hc := congrArg (fun text : String => text.toList[0]?) hf
       rw [spelling_first, spelling_first] at hc
       first
       | exact False.elim ((by decide : (some 'c' : Option Char) ≠ some 'z') hc)
       | exact False.elim ((by decide : (some 'z' : Option Char) ≠ some 'c') hc))
    | (have hs : sourceName s' = sourceName s := by
         first
         | exact ln_source_of_eq s' s hf
         | exact ln_source_of_eq s' s (wrap_inj hf)
       funext e
       by_cases hx : e = xm <;> by_cases hp : e = xp <;>
         simp_all [physicalSpell, readerTile, rawTile, ht, ht', wrap_eq,
           ln_true_render, hs, xm, xp, zm])

/-- The actual String receiver is determined without recovering the semantic
state from its spelling. The shared state-name substring fixes both LN faces. -/
theorem string_ln_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock)
    (hf : t xm = some (labelSpell (lnPort s))) :
    t = physicalSpell (readerTile true s b .ln) := by
  obtain ⟨s',b',q,a,hm,he⟩ := (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff t).mp
      ht
  subst t
  obtain ⟨r,he⟩ := station_ln_spelling_reader s s' b' q a hm hf
  cases he
  have he := reader_ln_spelling_role s s' b' r hf
  subst r
  exact ln_physical_of_input s s' b b' hf

/-- Exact first reader receiver in the physical String image of the original
odd station family, without any injectivity assumption on label spelling. -/
theorem string_ln_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stringFamily.fibre xm (some (labelSpell (lnPort s))) =
      {physicalSpell (readerTile true s b .ln)} := by
  apply Finset.ext
  intro t
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact string_ln_receiver_unique s b t ht hf
  · intro he
    subst t
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff _).mpr
      refine ⟨s,b,readerPos b .ln,readerTile true s b .ln,?_,rfl⟩
      simp [Tile.Construction.Prefix.Station.stationPiece,
          Tile.Construction.Prefix.Station.nativePiece, readerPiece]
    · unfold physicalSpell readerTile rawTile lnPort
      split_ifs <;> simp_all [xm, xp, zm]

theorem namespace_ne_ln (l : String)
    (h0 : l.toList[0]? = some 'c') (h7 : l.toList[7]? ≠ some 'n') (s : State) :
    l ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have hc := congrArg (fun text : String => text.toList[0]?) he
    rw [h0, spelling_first] at hc
    exact (by decide : (some 'c' : Option Char) ≠ some 'z') hc
  · have hc := congrArg (fun text : String => text.toList[7]?) he
    rw [ln_render, prefix_char 7 "c43-r1-north[north17[base,ln[" _ (by decide)] at hc
    exact h7 hc

theorem prefix_namespace_ne_ln (pre tail : String)
    (hlen : 7 < pre.toList.length)
    (h0 : pre.toList[0]? = some 'c') (h7 : pre.toList[7]? ≠ some 'n') (s : State) :
    pre ++ tail ≠ labelSpell (lnPort s) := by
  apply namespace_ne_ln
  · rw [prefix_char 0 pre tail (by omega)]
    exact h0
  · rw [prefix_char 7 pre tail hlen]
    exact h7

theorem reset_namespace_ne_ln (l : String) (s : State) :
    Tile.Construction.Prefix.WorkingReset.namespaceReset l ≠ labelSpell (lnPort s) := by
  change ("c43-r1-Q6SER-working-reset[" ++ l ++ "]") ≠ labelSpell (lnPort s)
  rw [String.append_assoc]
  apply prefix_namespace_ne_ln <;> decide

theorem reset_first_ne_ln (p : Tile.Construction.Prefix.Stitch.ResetPhase) (s : State) :
    Tile.Construction.Prefix.WorkingReset.firstLabel p ≠ labelSpell (lnPort s) := by
  cases p <;> first
    | exact reset_namespace_ne_ln _ s
    | (apply namespace_ne_ln <;> simp [Tile.Construction.Prefix.WorkingReset.firstLabel,
        Tile.Construction.Prefix.WorkingReset.resetEntry, String.toList_append])

theorem reset_final_ne_ln (p : Tile.Construction.Prefix.Stitch.ResetPhase) (s : State) :
    Tile.Construction.Prefix.WorkingReset.finalLabel p ≠ labelSpell (lnPort s) := by
  cases p <;> first
    | exact reset_namespace_ne_ln _ s
    | (apply namespace_ne_ln <;> simp [Tile.Construction.Prefix.WorkingReset.finalLabel,
        Tile.Construction.Prefix.WorkingReset.returnEntry, String.toList_append])

theorem reset_role_no_ln (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (s : State) (e : Direction 3) :
    Tile.Construction.Prefix.WorkingReset.faces r e ≠ some (labelSpell (lnPort s)) := by
  intro h
  cases r with
  | inl pi =>
    obtain ⟨p,i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals first
      | exact reset_first_ne_ln _ s h
      | exact reset_final_ne_ln _ s h
      | exact reset_namespace_ne_ln _ s h
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals first
      | exact reset_first_ne_ln _ s h
      | exact reset_namespace_ne_ln _ s h

/-- Actual working-reset labels cannot receive the first reader LN port,
on any face, by their fixed source namespace prefixes. -/
theorem reset_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.WorkingReset.family.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  obtain ⟨r,rfl,hf⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff _ _ _).mp
    (Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hf⟩)
  exact reset_role_no_ln r s e hf

theorem return_port_ne_ln (p : Tile.Construction.Prefix.Return.Port) (s : State) :
    Tile.Construction.Prefix.Return.spell p ≠ labelSpell (lnPort s) := by
  cases p with
  | entrance i =>
      change ("c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ "," ++ toString i ++ "]") ≠ _
      simp only [String.append_assoc]
      apply prefix_namespace_ne_ln <;> decide
  | middle i =>
      change ("c43-r1-Q6SER-periodic-return[" ++ "middle" ++ "," ++ toString i ++ "]") ≠ _
      simp only [String.append_assoc]
      apply prefix_namespace_ne_ln <;> decide
  | terminal i =>
      change ("c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ "," ++ toString i ++ "]") ≠ _
      simp only [String.append_assoc]
      apply prefix_namespace_ne_ln <;> decide
  | forkIn => apply namespace_ne_ln <;> decide
  | continuePort => apply namespace_ne_ln <;> decide
  | stopPort => apply namespace_ne_ln <;> decide
  | fromHead => apply namespace_ne_ln <;> decide
  | toQ0 => apply namespace_ne_ln <;> decide

/-- The actual periodic-return family has no LN receiver; the proof keeps
its semantic port constructors and does not enumerate path roles. -/
theorem return_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.Return.family.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  change t ∈ Tile.Construction.Prefix.Return.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨r,rfl⟩ := ht
  change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell =
    some (labelSpell (lnPort s)) at hf
  cases he : Tile.Construction.Prefix.Return.typedFaces r e with
  | none => simp [he] at hf
  | some p =>
    simp only [he, Option.map_some, Option.some.injEq] at hf
    exact return_port_ne_ln p s hf

end Tile.Construction.Prefix.StringLN



end

-- source: Tile.Construction.Prefix.ProbeLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

theorem prefixes_ne (a b : String) {x y : String}
    (k : Nat) (ca cb : Char)
    (ha : a.toList[k]? = some ca)
    (hb : b.toList[k]? = some cb)
    (hne : ca ≠ cb) : a ++ x ≠ b ++ y := by
  intro h
  have hc := congrArg (fun z : String => z.toList[k]?) h
  have hka : k < a.toList.length := (List.getElem?_eq_some_iff.mp ha).1
  have hkb : k < b.toList.length := (List.getElem?_eq_some_iff.mp hb).1
  rw [prefix_char k a x hka, prefix_char k b y hkb, ha, hb] at hc
  exact hne (Option.some.inj hc)

theorem append_assoc3 (a b c : String) :
    a ++ b ++ c = a ++ (b ++ (c)) := by
  simp only [String.append_assoc]

theorem append_assoc4 (a b c d : String) :
    a ++ b ++ c ++ d = a ++ (b ++ (c ++ (d))) := by
  simp only [String.append_assoc]

theorem append_assoc5 (a b c d e : String) :
    a ++ b ++ c ++ d ++ e = a ++ (b ++ (c ++ (d ++ (e)))) := by
  simp only [String.append_assoc]

theorem append_assoc6 (a b c d e f : String) :
    a ++ b ++ c ++ d ++ e ++ f = a ++ (b ++ (c ++ (d ++ (e ++ (f))))) := by
  simp only [String.append_assoc]

theorem append_assoc7 (a b c d e f g : String) :
    a ++ b ++ c ++ d ++ e ++ f ++ g = a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g)))))) := by
  simp only [String.append_assoc]

theorem extend_literal_prefix (lit pre rest tail : String)
    (h : lit = pre ++ rest) : lit ++ tail = pre ++ (rest ++ tail) := by
  exact (congrArg (fun text : String => text ++ tail) h).trans
    (append_assoc3 pre rest tail)

theorem q6_name_factor (s : State) :
    ∃ tail : String, sourceName s = "Q" ++ tail := by
  cases s with
  | head =>
    refine ⟨"6SER.HEAD", ?_⟩
    change "Q6SER.HEAD" = "Q" ++ "6SER.HEAD"
    decide
  | bad =>
    refine ⟨"6SER.BAD", ?_⟩
    change "Q6SER.BAD" = "Q" ++ "6SER.BAD"
    decide
  | done =>
    refine ⟨"6SER.DONE.15.0.p", ?_⟩
    change "Q6SER.DONE.15.0.p" = "Q" ++ "6SER.DONE.15.0.p"
    decide
  | d0 q =>
    refine ⟨"6SER.D0.0.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.D0.0.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.D0.0.0.p" "Q" "6SER.D0.0.0.p" (bitsCode q.1) (by decide)
  | d1 q =>
    refine ⟨"6SER.D1.0.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.D1.0.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.D1.0.0.p" "Q" "6SER.D1.0.0.p" (bitsCode q.1) (by decide)
  | mark q =>
    refine ⟨"6SER.MARK.0.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.MARK.0.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.MARK.0.0.p" "Q" "6SER.MARK.0.0.p" (bitsCode q.1) (by decide)
  | a i saved q =>
    refine ⟨"6SER.A." ++ (toString (i.val + 1) ++ ("." ++
        ((if saved then "1" else "0") ++ (".p" ++ (bitsCode q.1))))), ?_⟩
    change ("Q6SER.A." ++ toString (i.val + 1) ++ "." ++ (if saved then "1" else "0") ++ ".p" ++
        bitsCode q.1) = _
    exact (append_assoc6 ("Q6SER.A.") (toString (i.val + 1)) (".") ((if saved then "1" else "0"))
        (".p") (bitsCode q.1)).trans
      (extend_literal_prefix "Q6SER.A." "Q" "6SER.A." (toString (i.val + 1) ++
          ("." ++ ((if saved then "1" else "0") ++ (".p" ++ (bitsCode q.1))))) (by decide))
  | b i q =>
    refine ⟨"6SER.B." ++ (toString (i.val + 1) ++ (".0.p" ++ (bitsCode q.1))), ?_⟩
    change ("Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode q.1) = _
    exact (append_assoc4 ("Q6SER.B.") (toString (i.val + 1)) (".0.p") (bitsCode q.1)).trans
      (extend_literal_prefix "Q6SER.B." "Q" "6SER.B." (toString (i.val + 1) ++
          (".0.p" ++ (bitsCode q.1))) (by decide))
  | body q =>
    refine ⟨"6SER.BODY.15.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.BODY.15.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.BODY.15.0.p" "Q" "6SER.BODY.15.0.p" (bitsCode q.1)
        (by decide)
  | probe q =>
    refine ⟨"6SER.P.15.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.P.15.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.P.15.0.p" "Q" "6SER.P.15.0.p" (bitsCode q.1) (by decide)
  | ending q =>
    refine ⟨"6SER.E.15.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.E.15.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.E.15.0.p" "Q" "6SER.E.15.0.p" (bitsCode q.1) (by decide)

theorem probe_name_factor (s : Tile.Construction.Prefix.ProbeState.State) :
    ∃ tail : String, Tile.Construction.Prefix.ProbeState.sourceName s = "P" ++ tail := by
  cases s with
  | head =>
    refine ⟨"ROBE6.HEAD", ?_⟩
    change "PROBE6.HEAD" = "P" ++ "ROBE6.HEAD"
    decide
  | bad =>
    refine ⟨"ROBE6.BAD", ?_⟩
    change "PROBE6.BAD" = "P" ++ "ROBE6.BAD"
    decide
  | start q =>
    refine ⟨"ROBE6.S.b1.seen0.p" ++ (bitsCode q.1), ?_⟩
    change ("PROBE6.S.b1.seen0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "PROBE6.S.b1.seen0.p" "P" "ROBE6.S.b1.seen0.p" (bitsCode q.1)
        (by decide)
  | digits0 q =>
    refine ⟨"ROBE6.P.b1.seen0.p" ++ (bitsCode q.1), ?_⟩
    change ("PROBE6.P.b1.seen0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "PROBE6.P.b1.seen0.p" "P" "ROBE6.P.b1.seen0.p" (bitsCode q.1)
        (by decide)
  | digits1 borrow q =>
    refine ⟨"ROBE6.P.b" ++ (Tile.Construction.Prefix.ProbeState.boolCode borrow ++
        (".seen1.p" ++ (bitsCode q.1))), ?_⟩
    change ("PROBE6.P.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++ ".seen1.p" ++
        bitsCode q.1) = _
    exact (append_assoc4 ("PROBE6.P.b") (Tile.Construction.Prefix.ProbeState.boolCode borrow)
        (".seen1.p") (bitsCode q.1)).trans
      (extend_literal_prefix "PROBE6.P.b" "P" "ROBE6.P.b"
          (Tile.Construction.Prefix.ProbeState.boolCode borrow ++ (".seen1.p" ++ (bitsCode q.1)))
          (by decide))
  | ending borrow q =>
    refine ⟨"ROBE6.E.b" ++ (Tile.Construction.Prefix.ProbeState.boolCode borrow ++
        (".seen1.p" ++ (bitsCode q.1))), ?_⟩
    change ("PROBE6.E.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++ ".seen1.p" ++
        bitsCode q.1) = _
    exact (append_assoc4 ("PROBE6.E.b") (Tile.Construction.Prefix.ProbeState.boolCode borrow)
        (".seen1.p") (bitsCode q.1)).trans
      (extend_literal_prefix "PROBE6.E.b" "P" "ROBE6.E.b"
          (Tile.Construction.Prefix.ProbeState.boolCode borrow ++ (".seen1.p" ++ (bitsCode q.1)))
          (by decide))
  | done borrow =>
    refine ⟨"ROBE6.DONE.b" ++ (Tile.Construction.Prefix.ProbeState.boolCode borrow ++ (".seen1.p")),
        ?_⟩
    change ("PROBE6.DONE.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++ ".seen1.p") =
        _
    exact (append_assoc3 ("PROBE6.DONE.b") (Tile.Construction.Prefix.ProbeState.boolCode borrow)
        (".seen1.p")).trans
      (extend_literal_prefix "PROBE6.DONE.b" "P" "ROBE6.DONE.b"
          (Tile.Construction.Prefix.ProbeState.boolCode borrow ++ (".seen1.p")) (by decide))

theorem q6_name_char (s : State) :
    (sourceName s).toList[0]? = some 'Q' := by
  obtain ⟨tail, h⟩ := q6_name_factor s
  rw [h, prefix_char 0 "Q" tail (by decide)]
  decide

theorem probe_name_char (s : Tile.Construction.Prefix.ProbeState.State) :
    (Tile.Construction.Prefix.ProbeState.sourceName s).toList[0]? = some 'P' := by
  obtain ⟨tail, h⟩ := probe_name_factor s
  rw [h, prefix_char 0 "P" tail (by decide)]
  decide

theorem northBase_payload_eq (a b : String)
    (h : Tile.Construction.Prefix.ProbeReader.northBase a = northBase b) : a = b := by
  change (("c43-r1-north[north17[base," ++ a) ++ "]]") =
    (("c43-r1-north[north17[base," ++ b) ++ "]]") at h
  exact (String.append_right_inj "c43-r1-north[north17[base,").mp
    ((String.append_left_inj "]]").mp h)

theorem q6_northBase_char7 (raw : String) :
    (northBase raw).toList[7]? = some 'n' := by
  change (("c43-r1-north[north17[base," ++ raw) ++ "]]").toList[7]? = some 'n'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-north[north17[base," _ (by decide)]
  decide

theorem q6_ln_char7 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[7]? = some 'n' := by
  change (northBase ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
    toString (0 : Fin 2).val ++ "]")).toList[7]? = some 'n'
  exact q6_northBase_char7 _

theorem q6_down_first (l : Label) :
    (labelSpell (.downDown l)).toList[0]? = some 'z' := by
  change (("z9-down[z9-down[" ++ labelSpell l) ++ "]]").toList[0]? = some 'z'
  rw [String.append_assoc,
    prefix_char 0 "z9-down[z9-down[" _ (by decide)]
  decide

theorem probe_guide_render (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (port : Tile.Construction.Prefix.ProbeReader.GuidePort) :
    ∃ pre tail : String, Tile.Construction.Prefix.ProbeReader.guidePortSpell p s port = pre ++
        tail ∧
      7 < pre.toList.length ∧ pre.toList[0]? = some 'c' ∧
      pre.toList[7]? ≠ some 'n' := by
  cases port with
  | entrance =>
    refine ⟨"c43-r1-guide-in[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeState.sourceName s ++ ("]")))),
        ?_, by decide, by decide, by decide⟩
    change ("c43-r1-guide-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeState.sourceName s ++ "]") = _
    exact append_assoc5 ("c43-r1-guide-in[") (Tile.Construction.Prefix.ProbeReader.paritySpell p)
        (",") (Tile.Construction.Prefix.ProbeState.sourceName s) ("]")
  | edge i =>
    refine ⟨"c43-r1-edge[guide,", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeState.sourceName s ++
        ("," ++ (toString i.val ++ ("]")))))), ?_, by decide, by decide, by decide⟩
    change ("c43-r1-edge[guide," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeState.sourceName s ++ "," ++ toString i.val ++ "]") = _
    exact append_assoc7 ("c43-r1-edge[guide,") (Tile.Construction.Prefix.ProbeReader.paritySpell p)
        (",") (Tile.Construction.Prefix.ProbeState.sourceName s) (",") (toString i.val) ("]")
  | fork =>
    refine ⟨"c43-r1-guide-fork[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeState.sourceName s ++ ("]")))),
        ?_, by decide, by decide, by decide⟩
    change ("c43-r1-guide-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeState.sourceName s ++ "]") = _
    exact append_assoc5 ("c43-r1-guide-fork[") (Tile.Construction.Prefix.ProbeReader.paritySpell p)
        (",") (Tile.Construction.Prefix.ProbeState.sourceName s) ("]")

theorem probe_reset_render (p : Bool) (k : Tile.Construction.Prefix.ProbeReader.ResetKey) :
    Tile.Construction.Prefix.ProbeReader.labelSpell (.resetStart p k) = "c43-r1-reset-start[" ++
      (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ("," ++ (Tile.Construction.Prefix.ProbeReader.resetKeySpell k ++ "]"))) := by
  change ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
    Tile.Construction.Prefix.ProbeReader.resetKeySpell k ++ "]") = _
  exact append_assoc5 _ _ _ _ _

theorem closing_brackets : "]" ++ "]]" = "]]]" := by decide

theorem q6_ln_render (s : State) :
    labelSpell (.north (.ln true s 0)) =
      "c43-r1-north[north17[base,ln[" ++
        (paritySpell true ++ "," ++ stateSpell true s ++ "," ++
          toString (0 : Fin 2).val ++ "]]]") := by
  change ("c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
      toString (0 : Fin 2).val ++ "]")) ++ "]]" = _
  rw [show "c43-r1-north[north17[base,ln[" =
    "c43-r1-north[north17[base," ++ "ln[" from by decide]
  simp only [String.append_assoc, closing_brackets]

theorem probe_bridge_render (tr : Tile.Construction.Prefix.ProbeReader.Transition)
    (number : Fin 2) (outgoing : Bool) :
    Tile.Construction.Prefix.ProbeReader.northPortSpell (.bridge tr number outgoing) =
      "c43-r1-north[north17[bridge," ++
        (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ ("," ++ (toString number.val ++
          ("," ++ ((if outgoing then "out" else "in") ++ "]]"))))) := by
  change ("c43-r1-north[north17[bridge," ++
    Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++ toString number.val ++ "," ++
      (if outgoing then "out" else "in") ++ "]]") = _
  exact append_assoc7 _ _ _ _ _ _ _

theorem q6_ln_base_render (s : State) :
    labelSpell (.north (.ln true s 0)) =
      northBase ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
        toString (0 : Fin 2).val ++ "]") := rfl

theorem ln_payload_render (p name index : String) :
    "ln[" ++ p ++ "," ++ (p ++ ":k" ++ name) ++ "," ++ index ++ "]" =
      ("ln[" ++ p ++ "," ++ p ++ ":k") ++ (name ++ ("," ++ index ++ "]")) := by
  simp only [String.append_assoc]

theorem probe_northBase_factor (raw : String) :
    Tile.Construction.Prefix.ProbeReader.northBase raw = "c" ++
      ("43-r1-north[north17[base," ++ (raw ++ "]]")) := by
  change ("c43-r1-north[north17[base," ++ raw) ++ "]]" = _
  exact (append_assoc3 _ _ _).trans
    (extend_literal_prefix "c43-r1-north[north17[base," "c"
      "43-r1-north[north17[base," (raw ++ "]]") (by decide))

/-- Constructor elimination exposes String equalities; character observations
only concern the fresh literal prefix witnesses, never the semantic spelling. -/
theorem probe_north_grammar (n : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    (∃ (p : Bool) (q : Tile.Construction.Prefix.ProbeState.State) (i : Fin 2),
      Tile.Construction.Prefix.ProbeReader.northPortSpell n =
          Tile.Construction.Prefix.ProbeReader.northBase ("ln[" ++
          Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
          Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++ toString i.val ++ "]")) ∨
    (∃ pre tail : String,
      Tile.Construction.Prefix.ProbeReader.northPortSpell n =
          Tile.Construction.Prefix.ProbeReader.northBase (pre ++ tail) ∧
      ∃ (k : Nat) (a b : Char), pre.toList[k]? = some a ∧
        "ln[".toList[k]? = some b ∧ a ≠ b) ∨
    (∃ tail : String,
      Tile.Construction.Prefix.ProbeReader.northPortSpell n = "c43-r1-north[north17[bridge," ++
          tail) := by
  cases n with
  | lo p q number =>
    apply Or.inr
    apply Or.inl
    refine ⟨"lo[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++
        ("," ++ (toString number ++ ("]")))))), ?_, 1, 'o', 'n', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("lo[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++ toString number ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc7 ("lo[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) (",") (toString number) ("]"))
  | ln p q i =>
    exact Or.inl ⟨p, q, i, rfl⟩
  | bi p q =>
    apply Or.inr
    apply Or.inl
    refine ⟨"bi[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ ("]")))), ?_, 0, 'b',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("bi[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("bi[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) ("]"))
  | cp p q =>
    apply Or.inr
    apply Or.inl
    refine ⟨"cp[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ ("]")))), ?_, 0, 'c',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("cp[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("cp[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) ("]"))
  | branch p q b =>
    apply Or.inr
    apply Or.inl
    refine ⟨"branch[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.bitSpell b ++ ("]")))))), ?_, 0, 'b',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("branch[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++
        Tile.Construction.Prefix.ProbeReader.bitSpell b ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc7 ("branch[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) (",")
        (Tile.Construction.Prefix.ProbeReader.bitSpell b) ("]"))
  | q p q b =>
    apply Or.inr
    apply Or.inl
    refine ⟨"q[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.bitSpell b ++ ("]")))))), ?_, 0, 'q',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("q[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++
        Tile.Construction.Prefix.ProbeReader.bitSpell b ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc7 ("q[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) (",")
        (Tile.Construction.Prefix.ProbeReader.bitSpell b) ("]"))
  | d p q b =>
    apply Or.inr
    apply Or.inl
    refine ⟨"d[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.bitSpell b ++ ("]")))))), ?_, 0, 'd',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("d[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++
        Tile.Construction.Prefix.ProbeReader.bitSpell b ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc7 ("d[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) (",")
        (Tile.Construction.Prefix.ProbeReader.bitSpell b) ("]"))
  | sa p q b =>
    apply Or.inr
    apply Or.inl
    refine ⟨"sa[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.bitSpell b ++ ("]")))))), ?_, 0, 's',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("sa[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++
        Tile.Construction.Prefix.ProbeReader.bitSpell b ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc7 ("sa[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) (",")
        (Tile.Construction.Prefix.ProbeReader.bitSpell b) ("]"))
  | store tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"store[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ ((match edge with | .saSa2 => "sa-sa2" | .saSb => "sa-sb" | .sbSc => "sb-sc") ++
        ("]")))), ?_, 0, 's', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("store[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++
        (match edge with | .saSa2 => "sa-sa2" | .saSb => "sa-sb" | .sbSc => "sb-sc") ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("store[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr) (",")
        ((match edge with | .saSa2 => "sa-sa2" | .saSb => "sa-sb" | .sbSc => "sb-sc")) ("]"))
  | northPath tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"np[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ (toString edge ++ ("]")))), ?_, 0, 'n', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("np[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++ toString edge ++
        "]") = Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("np[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr) (",")
        (toString edge) ("]"))
  | evenJog tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"even-jog[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ (toString edge.val ++ ("]")))), ?_, 0, 'e', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("even-jog[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++
        toString edge.val ++ "]") = Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("even-jog[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr) (",")
        (toString edge.val) ("]"))
  | evenDrop tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"even-drop[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ (toString edge.val ++ ("]")))), ?_, 0, 'e', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("even-drop[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++
        toString edge.val ++ "]") = Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("even-drop[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr)
        (",") (toString edge.val) ("]"))
  | oddRepair tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"odd-repair[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ (toString edge ++ ("]")))), ?_, 0, 'o', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("odd-repair[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++
        toString edge ++ "]") = Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("odd-repair[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr)
        (",") (toString edge) ("]"))
  | returnPath tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"return[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ (toString edge ++ ("]")))), ?_, 0, 'r', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("return[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++
        toString edge ++ "]") = Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("return[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr) (",")
        (toString edge) ("]"))
  | bridge tr number outgoing =>
    exact Or.inr (Or.inr ⟨_, probe_bridge_render tr number outgoing⟩)

theorem probe_north_factor (n : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    ∃ tail : String, Tile.Construction.Prefix.ProbeReader.northPortSpell n = "c" ++ tail := by
  rcases probe_north_grammar n with ⟨p, q, i, h⟩ | ⟨pre, tail, h, _⟩ | ⟨tail, h⟩
  · exact ⟨_, h.trans (probe_northBase_factor _)⟩
  · exact ⟨_, h.trans (probe_northBase_factor _)⟩
  · exact ⟨_, h.trans (extend_literal_prefix "c43-r1-north[north17[bridge," "c"
      "43-r1-north[north17[bridge," tail (by decide))⟩

theorem probe_label_grammar (l : Tile.Construction.Prefix.ProbeReader.Label) :
    (∃ n : Tile.Construction.Prefix.ProbeReader.NorthPort,
        Tile.Construction.Prefix.ProbeReader.labelSpell l =
        Tile.Construction.Prefix.ProbeReader.northPortSpell n) ∨
    (∃ pre tail : String, Tile.Construction.Prefix.ProbeReader.labelSpell l = pre ++ tail ∧
      7 < pre.toList.length ∧ pre.toList[0]? = some 'c' ∧
      pre.toList[7]? ≠ some 'n') := by
  cases l with
  | north n => exact Or.inl ⟨n, rfl⟩
  | guide p q port =>
    apply Or.inr
    change ∃ pre tail : String, Tile.Construction.Prefix.ProbeReader.guidePortSpell p q port =
        pre ++ tail ∧
      7 < pre.toList.length ∧ pre.toList[0]? = some 'c' ∧ pre.toList[7]? ≠ some 'n'
    exact probe_guide_render p q port
  | resetStart p k =>
    exact Or.inr ⟨_, _, probe_reset_render p k, by decide, by decide, by decide⟩

theorem probe_label_prefix (l : Tile.Construction.Prefix.ProbeReader.Label) :
    (Tile.Construction.Prefix.ProbeReader.labelSpell l).toList[0]? = some 'c' := by
  rcases probe_label_grammar l with ⟨n, h⟩ | ⟨pre, tail, h, hlen, hc, _⟩
  · obtain ⟨tail, hn⟩ := probe_north_factor n
    rw [h, hn, prefix_char 0 "c" tail (by decide)]
    decide
  · rw [h, prefix_char 0 pre tail (by omega)]
    exact hc

theorem probe_ln_raw_ne (p : Bool) (q : Tile.Construction.Prefix.ProbeState.State)
    (i : Fin 2) (s : State) :
    Tile.Construction.Prefix.ProbeReader.northBase ("ln[" ++
        Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++ toString i.val ++ "]") ≠
        northBase ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
        toString (0 : Fin 2).val ++ "]") := by
  cases p with
  | false =>
    intro h
    have hr := northBase_payload_eq _ _ h
    change ("ln[" ++ "e" ++ "," ++ ("e" ++ ":k" ++ Tile.Construction.Prefix.ProbeState.sourceName
        q) ++ "," ++ toString i.val ++ "]") = ("ln[" ++ "o" ++ "," ++
        ("o" ++ ":k" ++ sourceName s) ++ "," ++ toString (0 : Fin 2).val ++ "]") at hr
    have hleft := ln_payload_render "e" (Tile.Construction.Prefix.ProbeState.sourceName q)
        (toString i.val)
    have hright := ln_payload_render "o" (sourceName s) (toString (0 : Fin 2).val)
    have hh := hleft.symm.trans (hr.trans hright)
    change "ln[e,e:k" ++ (Tile.Construction.Prefix.ProbeState.sourceName q ++
        ("," ++ toString i.val ++ "]")) =
      "ln[o,o:k" ++ (sourceName s ++ ("," ++ toString (0 : Fin 2).val ++ "]")) at hh
    exact (prefixes_ne "ln[e,e:k" "ln[o,o:k" 3 'e' 'o'
      (by decide) (by decide) (by decide)) hh
  | true =>
    intro h
    have hr := northBase_payload_eq _ _ h
    change ("ln[" ++ "o" ++ "," ++ ("o" ++ ":k" ++ Tile.Construction.Prefix.ProbeState.sourceName
        q) ++ "," ++ toString i.val ++ "]") = ("ln[" ++ "o" ++ "," ++
        ("o" ++ ":k" ++ sourceName s) ++ "," ++ toString (0 : Fin 2).val ++ "]") at hr
    have hleft := ln_payload_render "o" (Tile.Construction.Prefix.ProbeState.sourceName q)
        (toString i.val)
    have hright := ln_payload_render "o" (sourceName s) (toString (0 : Fin 2).val)
    have hh := hleft.symm.trans (hr.trans hright)
    change "ln[o,o:k" ++ (Tile.Construction.Prefix.ProbeState.sourceName q ++
        ("," ++ toString i.val ++ "]")) =
      "ln[o,o:k" ++ (sourceName s ++ ("," ++ toString (0 : Fin 2).val ++ "]")) at hh
    have hs := (String.append_right_inj "ln[o,o:k").mp hh
    exact (prefixes_ne (Tile.Construction.Prefix.ProbeState.sourceName q) (sourceName s) 0 'P' 'Q'
      (probe_name_char q) (q6_name_char s) (by decide)) hs

theorem probe_north_ne_ln (n : Tile.Construction.Prefix.ProbeReader.NorthPort) (s : State) :
    Tile.Construction.Prefix.ProbeReader.northPortSpell n ≠ labelSpell (.north (.ln true s 0)) := by
  rcases probe_north_grammar n with ⟨p, q, i, h⟩ | ⟨pre, tail, h, k, a, b, ha, hb, hab⟩ | ⟨tail, h⟩
  · intro he
    exact probe_ln_raw_ne p q i s (h.symm.trans (he.trans (q6_ln_base_render s)))
  · intro he
    have hr := northBase_payload_eq _ _ (h.symm.trans (he.trans (q6_ln_base_render s)))
    have hh := hr.trans (append_assoc7 ("ln[") (paritySpell true) (",") (stateSpell true s) (",")
        (toString (0 : Fin 2).val) ("]"))
    exact (prefixes_ne pre "ln[" k a b ha hb hab) hh
  · intro he
    have hh := h.symm.trans (he.trans (q6_ln_render s))
    exact (prefixes_ne "c43-r1-north[north17[bridge," "c43-r1-north[north17[base,ln["
      22 'r' 'a' (by decide) (by decide) (by decide)) hh

/-- Every PROBE6 semantic label is distinct from the Q6SER LN0 spelling.
The sole matching outer namespace is north-LN, where the source grammar's
PROBE6/Q6SER initial distinguishes the states without enumerating them. -/
theorem probe_label_ne_ln (l : Tile.Construction.Prefix.ProbeReader.Label) (s : State) :
    Tile.Construction.Prefix.ProbeReader.labelSpell l ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have hc := congrArg (fun a : String => a.toList[0]?) he
    rw [probe_label_prefix, q6_down_first] at hc
    cases hc
  · rcases probe_label_grammar l with ⟨n, h⟩ | ⟨pre, tail, h, hlen, _, hne⟩
    · exact probe_north_ne_ln n s (h.symm.trans he)
    · have hc := congrArg (fun a : String => a.toList[7]?) (h.symm.trans he)
      rw [prefix_char 7 pre tail hlen, q6_ln_char7] at hc
      exact hne hc

/-- The entire original PROBE6 station source family excludes the Q6SER LN
receiving port on every face, via its actual physical spelling map. -/
theorem probe_ln_fibre_empty (s : State) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeFamily.stringFamily.fibre e
        (some (labelSpell (lnPort s))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨p,s',b,q,a,hm,he,hf⟩ :=
    (Tile.Construction.Prefix.ProbeFamily.mem_stringFamily_fibre_iff _ _ _).mp ht
  unfold Tile.Construction.Prefix.ProbeReader.physicalSpell at hf
  cases ha : a e with
  | none => simp [ha] at hf
  | some l =>
    simp only [ha, Option.map_some, Option.some.injEq] at hf
    exact probe_label_ne_ln l s hf

end Tile.Construction.Prefix.ProbeLN



end

-- source: Tile.Construction.Prefix.SealLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.SealLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- Exact physical stock image of the retained cap, west, head and fork roles. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  rfl

theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

theorem q6_down_first (l : Label) :
    (labelSpell (.downDown l)).toList[0]? = some 'z' := by
  change (("z9-down[z9-down[" ++ labelSpell l) ++ "]]").toList[0]? = some 'z'
  rw [String.append_assoc,
    prefix_char 0 "z9-down[z9-down[" _ (by decide)]
  decide

theorem q6_north_char7 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[7]? = some 'n' := by
  change (("c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
      toString (0 : Fin 2).val ++ "]")) ++ "]]").toList[7]? = some 'n'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-north[north17[base," _ (by decide)]
  decide

theorem odd_char0 (l : String) :
    (oddNamespace l).toList[0]? = some 'c' := by
  change (("c43-r1-Q6SEAL-odd[" ++ l) ++ "]").toList[0]? = some 'c'
  rw [String.append_assoc,
    prefix_char 0 "c43-r1-Q6SEAL-odd[" _ (by decide)]
  decide

theorem odd_char7 (l : String) :
    (oddNamespace l).toList[7]? = some 'Q' := by
  change (("c43-r1-Q6SEAL-odd[" ++ l) ++ "]").toList[7]? = some 'Q'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-Q6SEAL-odd[" _ (by decide)]
  decide

theorem namespace_ne_ln (l : String) (s : State) :
    oddNamespace l ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have hc := congrArg (fun a : String => a.toList[0]?) he
    rw [odd_char0, q6_down_first] at hc
    cases hc
  · have hc := congrArg (fun a : String => a.toList[7]?) he
    rw [odd_char7, q6_north_char7] at hc
    cases hc

/-- Every semantic seal port excludes the Q6SER LN spelling, including its
external return and actual even PROBE6 launch seams. -/
theorem port_ne_ln (p : Port) (s : State) : spell p ≠ labelSpell (lnPort s) := by
  cases p with
  | edge p i => exact namespace_ne_ln _ s
  | forkIn => exact namespace_ne_ln _ s
  | continuePort => exact namespace_ne_ln _ s
  | stopPort => exact namespace_ne_ln _ s
  | launch =>
    exact Tile.Construction.Prefix.ProbeLN.probe_label_ne_ln (.north (.lo false .head 3)) s
  | originalReset =>
    intro he
    unfold lnPort at he
    split_ifs at he
    · have hc := congrArg (fun a : String => a.toList[0]?) he
      have hl : (spell Port.originalReset).toList[0]? = some 'c' := by decide
      rw [hl, q6_down_first] at hc
      cases hc
    · have hc := congrArg (fun a : String => a.toList[7]?) he
      have hl : (spell Port.originalReset).toList[7]? = some 'r' := by decide
      rw [hl, q6_north_char7] at hc
      cases hc
  | directReturn =>
    intro he
    unfold lnPort at he
    split_ifs at he
    · have hc := congrArg (fun a : String => a.toList[0]?) he
      have hl : (spell Port.directReturn).toList[0]? = some 'c' := by decide
      rw [hl, q6_down_first] at hc
      cases hc
    · have hc := congrArg (fun a : String => a.toList[7]?) he
      have hl : (spell Port.directReturn).toList[7]? = some 'Q' := by decide
      rw [hl, q6_north_char7] at hc
      cases hc

/-- Pointwise receiver exclusion over the exact semantic seal stock image. -/
theorem seal_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  obtain ⟨r,rfl⟩ := (mem_stock_iff t).mp ht
  intro hf
  unfold faces at hf
  cases he : typedFaces r e with
  | none => simp [he] at hf
  | some p =>
    simp only [he, Option.map_some, Option.some.injEq] at hf
    exact port_ne_ln p s hf

end Tile.Construction.Prefix.SealLN



end

-- source: Tile.Construction.Prefix.ProbeResetLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeResetLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- Exact image of all nonstation roles added by Probe private_inventory. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  rfl

theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

theorem append_assoc3 (a b c : String) :
    a ++ b ++ c = a ++ (b ++ (c)) := by
  simp only [String.append_assoc]

theorem append_assoc5 (a b c d e : String) :
    a ++ b ++ c ++ d ++ e = a ++ (b ++ (c ++ (d ++ (e)))) := by
  simp only [String.append_assoc]

theorem q6_northBase_char7 (raw : String) :
    (northBase raw).toList[7]? = some 'n' := by
  change (("c43-r1-north[north17[base," ++ raw) ++ "]]").toList[7]? = some 'n'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-north[north17[base," _ (by decide)]
  decide

theorem q6_ln_char7 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[7]? = some 'n' := by
  change (northBase ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
    toString (0 : Fin 2).val ++ "]")).toList[7]? = some 'n'
  exact q6_northBase_char7 _

theorem q6_down_first (l : Label) :
    (labelSpell (.downDown l)).toList[0]? = some 'z' := by
  change (("z9-down[z9-down[" ++ labelSpell l) ++ "]]").toList[0]? = some 'z'
  rw [String.append_assoc,
    prefix_char 0 "z9-down[z9-down[" _ (by decide)]
  decide

theorem spell_grammar (port : Port) :
    (∃ p : Bool, spell port =
      Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo (!p) .head 3))) ∨
    (∃ pre tail : String, spell port = pre ++ tail ∧
      7 < pre.toList.length ∧ pre.toList[0]? = some 'c' ∧
      pre.toList[7]? ≠ some 'n') := by
  cases port with
  | launch p => exact Or.inl ⟨p, rfl⟩
  | edge p ph i =>
    refine Or.inr ⟨"c43-r1-edge[",
      phaseStem p ph ++ ("," ++ (toString i ++ "]")), ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-edge[" ++ phaseStem p ph ++ "," ++ toString i ++ "]" = _
    exact append_assoc5 _ _ _ _ _
  | continueIn p =>
    refine Or.inr ⟨"c43-r1-reset-start[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ ",continue]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ",continue]" = _
    exact append_assoc3 _ _ _
  | terminalIn p =>
    refine Or.inr ⟨"c43-r1-reset-start[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ ",terminal]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ",terminal]" = _
    exact append_assoc3 _ _ _
  | tailFork p =>
    refine Or.inr ⟨"c43-r1-reset-tail-fork[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-tail-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" =
        _
    exact append_assoc3 _ _ _
  | lower p first =>
    refine Or.inr ⟨"c43-r1-reset-lower[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          (if first then ",first]" else ",middle]"), ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-lower[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        (if first then ",first]" else ",middle]") = _
    exact append_assoc3 _ _ _
  | westIn p =>
    refine Or.inr ⟨"c43-r1-reset-west-in[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-west-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
    exact append_assoc3 _ _ _
  | arrive p =>
    refine Or.inr ⟨"c43-r1-reset-arrive[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-arrive[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
    exact append_assoc3 _ _ _
  | upper p =>
    refine Or.inr ⟨"c43-r1-reset-upper[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-upper[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
    exact append_assoc3 _ _ _
  | r2 =>
    refine Or.inr ⟨"c43-r1-r2-port[]", "", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-r2-port[]" = "c43-r1-r2-port[]" ++ ""
    decide

/-- Internal restart tags and the external Probe launch cannot spell a Q6SER LN port. -/
theorem port_ne_ln (p : Port) (s : State) : spell p ≠ labelSpell (lnPort s) := by
  rcases spell_grammar p with ⟨q, hspell⟩ | ⟨pre, tail, hspell, hlen, hfirst, hnot⟩
  · intro he
    exact Tile.Construction.Prefix.ProbeLN.probe_label_ne_ln _ s (hspell.symm.trans he)
  · intro he
    unfold lnPort at he
    split_ifs at he
    · have hc := congrArg (fun a : String => a.toList[0]?) (hspell.symm.trans he)
      rw [prefix_char 0 pre tail (by omega), hfirst, q6_down_first] at hc
      cases hc
    · have hc := congrArg (fun a : String => a.toList[7]?) (hspell.symm.trans he)
      rw [prefix_char 7 pre tail hlen, q6_ln_char7] at hc
      exact hnot hc

/-- Pointwise exclusion feeds the common physical String inventory union. -/
theorem reset_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  obtain ⟨r,rfl⟩ := (mem_stock_iff t).mp ht
  intro hf
  unfold faces at hf
  cases he : typedFaces r e with
  | none => simp [he] at hf
  | some p =>
    simp only [he, Option.map_some, Option.some.injEq] at hf
    exact port_ne_ln p s hf

end Tile.Construction.Prefix.ProbeResetLN



end

-- source: Tile.Construction.FrameZero.Probe
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Probe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact retained source-role provenance for the reset component. -/
theorem mem_reset_stock (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔ ∃ r : Tile.Construction.Prefix.ProbeResetLN.Role,
      keepReset r = true ∧ Tile.Construction.Prefix.ProbeResetLN.faces r = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨⟨r, hr⟩, ht⟩

/-- Every retained reset tile comes from the existing complete reset grammar. -/
theorem reset_stock_subset : resetFamily.stock ⊆
    Tile.Construction.Prefix.ProbeResetLN.family.stock := by
  intro t ht
  obtain ⟨r, _, hr⟩ := (mem_reset_stock t).mp ht
  exact (Tile.Construction.Prefix.ProbeResetLN.mem_stock_iff t).mpr ⟨r, hr⟩

end Tile.Construction.FrameZero.Probe



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.Head.CoreLN
section

set_option autoImplicit false

namespace Tile.Construction.Head.CoreLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.StationRouteReceivers

/-- Both possible LN spellings retain the closing brackets of their source
namespace. This factors the symbolic state spelling rather than decoding it. -/
theorem ln_closing_suffix (s : State) :
    ∃ pre : String, labelSpell (lnPort s) = pre ++ "]]" := by
  unfold lnPort
  split_ifs
  · exact ⟨"z9-down[z9-down[" ++ labelSpell (.north (.ln true s 0)), rfl⟩
  · exact ⟨"c43-r1-north[north17[base," ++
      ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
        toString (0 : Fin 2).val ++ "]"), rfl⟩

theorem side_zero_last (l : String) :
    (l ++ "#side0").toList.reverse[0]? = some '0' := by
  rw [String.toList_append, List.reverse_append] <;> rfl

theorem ln_last (s : State) :
    (labelSpell (lnPort s)).toList.reverse[0]? = some ']' := by
  obtain ⟨pre, hpre⟩ := ln_closing_suffix s
  rw [hpre, String.toList_append, List.reverse_append] <;> rfl

/-- The actual repair suffix cannot equal an LN port, independently of the
unmodified payload. Only the two final source characters are inspected. -/
theorem side_zero_suffix_ne_ln (l : String) (s : State) :
    l ++ "#side0" ≠ labelSpell (lnPort s) := by
  intro h
  have hc := congrArg (fun text : String => text.toList.reverse[0]?) h
  rw [side_zero_last, ln_last] at hc
  have hn := congrArg Char.toNat (Option.some.inj hc)
  change (48 : Nat) = 93 at hn
  cases hn

/-- Pointwise form of the existing unrepaired PROBE source exclusion. -/
theorem probe_source_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.ProbeFamily.stringFamily.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  have hm : t ∈ Tile.Construction.Prefix.ProbeFamily.stringFamily.fibre e
      (some (labelSpell (lnPort s))) := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, hf⟩
  rw [Tile.Construction.Prefix.ProbeLN.probe_ln_fibre_empty s e] at hm
  exact Finset.notMem_empty t hm

/-- On the changed yp face, the exact #side0 suffix excludes LN. Every other
face is the original PROBE face. This covers the real replacement operation,
without treating a repaired tile as an unrepaired stock member. -/
theorem sideZeroFork_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.ProbeFamily.stringFamily.stock) :
    Tile.Construction.Prefix.InventoryRepair.sideZeroFork t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at hf
  split_ifs at hf
  · cases hp : t yp with
    | none => simp [hp] at hf
    | some l =>
      simp only [hp, Option.map_some, Option.some.injEq] at hf
      exact side_zero_suffix_ne_ln l s hf
  · exact probe_source_ln_no_receiver s e t ht hf

/-- The source repair preserves LN exclusion in both predicate branches. -/
theorem repair_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.ProbeFamily.stringFamily.stock) :
    Tile.Construction.FrameZero.Probe.repair t e ≠ some (labelSpell (lnPort s)) := by
  unfold Tile.Construction.FrameZero.Probe.repair
  split_ifs
  · exact sideZeroFork_ln_no_receiver s e t ht
  · exact probe_source_ln_no_receiver s e t ht

/-- Every actual repaired station tile is the repair of a source-generated
PROBE tile. No premise equating the two physical stocks is introduced. -/
theorem probe_repaired_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e ≠ _
  exact repair_ln_no_receiver s e _
    (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.Prefix.ProbeFamily.stringFamily
        i)

/-- The actual restricted reset stock inherits the established exclusion
through its proved source-subset map, including the retained launch roles. -/
theorem probe_reset_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) :
    t e ≠ some (labelSpell (lnPort s)) :=
  Tile.Construction.Prefix.ProbeResetLN.reset_ln_no_receiver s e t
    (Tile.Construction.FrameZero.Probe.reset_stock_subset ht)

theorem fibre_empty_of_no_receiver (F : Tile.Construction.Family.Family String)
    (s : State) (e : Direction 3)
    (h : ∀ t : PhysicalTile 3 String, t ∈ F.stock →
      t e ≠ some (labelSpell (lnPort s))) :
    F.fibre e (some (labelSpell (lnPort s))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hm, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  exact h t hm hf

theorem probe_repaired_ln_fibre_empty (s : State) (e : Direction 3) :
    Tile.Construction.FrameZero.Probe.stationFamily.fibre e
      (some (labelSpell (lnPort s))) = ∅ :=
  fibre_empty_of_no_receiver _ s e (probe_repaired_ln_no_receiver s e)

theorem probe_reset_ln_fibre_empty (s : State) (e : Direction 3) :
    Tile.Construction.FrameZero.Probe.resetFamily.fibre e
      (some (labelSpell (lnPort s))) = ∅ :=
  fibre_empty_of_no_receiver _ s e (probe_reset_ln_no_receiver s e)

/-- Exact LN0 receiver fibre in all six summands of the actual Z10B core.
The unique physical receiver is the source odd-station LN tile. -/
theorem core_ln_fibre (s : State) (b : Bool) :
    Tile.Construction.FrameZero.Core.coreFamily.fibre xm
      (some (labelSpell (lnPort s))) =
        {physicalSpell (readerTile true s b .ln)} := by
  have hworking := fibre_empty_of_no_receiver Tile.Construction.Prefix.WorkingReset.family s xm
    (Tile.Construction.Prefix.StringLN.reset_ln_no_receiver s xm)
  have hreturn := fibre_empty_of_no_receiver Tile.Construction.Prefix.Return.family s xm
    (Tile.Construction.Prefix.StringLN.return_ln_no_receiver s xm)
  have hseal := fibre_empty_of_no_receiver Tile.Construction.Prefix.SealLN.family s xm
    (Tile.Construction.Prefix.SealLN.seal_ln_no_receiver s xm)
  simp only [Tile.Construction.FrameZero.Core.coreFamily,
      Tile.Construction.Family.Family.fibre_union,
    Tile.Construction.Prefix.StringLN.string_ln_fibre s b, hworking, hreturn, hseal,
    probe_repaired_ln_fibre_empty, probe_reset_ln_fibre_empty, Finset.union_empty]

end Tile.Construction.Head.CoreLN



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



end

-- source: Tile.Construction.Head.BaseExtras
section

set_option autoImplicit false

namespace Tile.Construction.Head.BaseExtras

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.StationRouteReceivers

/-- Read inside a fixed prefix without reducing its symbolic suffix. -/
theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

theorem down_char0 (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    (labelSpell (.downDown l)).toList[0]? = some 'z' := by
  change (("z9-down[z9-down[" ++ labelSpell l) ++ "]]").toList[0]? = some 'z'
  rw [String.append_assoc,
    prefix_char 0 "z9-down[z9-down[" _ (by simp)] <;> rfl

/-- Association is done once, before any character observation. -/
theorem ln_prefix (s : State) :
    labelSpell (.north (.ln true s 0)) =
      "c43-r1-north[north17[base,ln[" ++
        (paritySpell true ++ "," ++ stateSpell true s ++ "," ++
          toString (0 : Fin 2).val ++ "]" ++ "]]") := by
  change (("c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
      toString (0 : Fin 2).val ++ "]")) ++ "]]") = _
  rw [show "c43-r1-north[north17[base,ln[" =
    "c43-r1-north[north17[base," ++ "ln[" from rfl]
  simp only [String.append_assoc]

theorem ln_char0 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[0]? = some 'c' := by
  rw [ln_prefix, prefix_char 0 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

theorem ln_char7 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[7]? = some 'n' := by
  rw [ln_prefix, prefix_char 7 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

theorem ln_char27 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[27]? = some 'n' := by
  rw [ln_prefix, prefix_char 27 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

/-- An LN0 spelling starts with either the raw north namespace or the
actual double-down wrapper. A different first character excludes both. -/
theorem first_ne_ln (g : String)
    (hc : g.toList[0]? ≠ some 'c') (hz : g.toList[0]? ≠ some 'z')
    (s : State) : g ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have h := congrArg (fun text : String => text.toList[0]?) he
    rw [down_char0] at h
    exact hz h
  · have h := congrArg (fun text : String => text.toList[0]?) he
    rw [ln_char0] at h
    exact hc h

/-- Within a c-namespace, character seven distinguishes the raw north
spelling; character zero independently excludes the wrapped spelling. -/
theorem c_namespace_ne_ln (g : String)
    (hc : g.toList[0]? = some 'c') (hn : g.toList[7]? ≠ some 'n')
    (s : State) : g ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have h := congrArg (fun text : String => text.toList[0]?) he
    rw [hc, down_char0] at h
    cases h
  · have h := congrArg (fun text : String => text.toList[7]?) he
    rw [ln_char7] at h
    exact hn h

theorem leg_spell_ne_ln (l : Tile.Construction.Labels.LegSource.Label) (s : State) :
    Tile.Construction.Labels.LegSource.spell l ≠ labelSpell (lnPort s) := by
  apply c_namespace_ne_ln <;>
    cases l <;> (try (rename_i b; cases b)) <;>
    simp [Tile.Construction.Labels.LegSource.spell, String.toList_append]

theorem private_prefix_ne_ln (s : State) (g : String) :
    "DRP7_Q6SER_PRIVATE:" ++ g ≠ labelSpell (lnPort s) := by
  apply first_ne_ln <;> simp [String.toList_append]

theorem root_glue_ne_ln (s : State) :
    Tile.Construction.FrameZero.Seed.privateRootGlue ≠ labelSpell (lnPort s) := by
  exact private_prefix_ne_ln s _

/-- Every face of an actual seed source tile excludes the LN0 spelling.
Support and controller membership is inverted structurally; neither the
support masks nor the physical stock is enumerated. -/
theorem seed_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.FrameZero.Seed.family.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some (labelSpell (lnPort s))) : False := by
    obtain ⟨l, hl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_spell_ne_ln l s hl.symm
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock t).mp hs
    exact hleg r hf
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hf
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst t
    unfold Tile.Construction.FrameZero.Seed.predecessorTile
        Tile.Construction.Family.FamiliesSmall.mk at hf
    split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
    exact leg_spell_ne_ln .predecessor s hf
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst t
    unfold Tile.Construction.FrameZero.Seed.rootTile Tile.Construction.Family.FamiliesSmall.mk at hf
    split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
    exact root_glue_ne_ln s hf

/-- Empty LN0 fibre on every seed face, including HEAD as s = .head. -/
theorem seed_ln_fibre_empty (s : State) (e : Direction 3) :
    Tile.Construction.FrameZero.Seed.family.fibre e (some (labelSpell (lnPort s))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  exact seed_ln_no_receiver s e t hs hf

theorem drop_prefix_ne_ln (s : State) (g : String) :
    Tile.Construction.Prefix.DropSource.prefixLabel "DRP7" g ≠ labelSpell (lnPort s) := by
  unfold Tile.Construction.Prefix.DropSource.prefixLabel
  split_ifs
  · apply c_namespace_ne_ln <;> simp [String.toList_append]
  · apply first_ne_ln <;> simp [String.toList_append]

theorem drop_bridge_ne_ln (s : State) (g : String) (k : Nat) :
    Tile.Construction.Prefix.DropSource.bridgeLabel g k ≠ labelSpell (lnPort s) := by
  apply first_ne_ln <;>
    simp [Tile.Construction.Prefix.DropSource.bridgeLabel, String.toList_append]

theorem old_launch_ne_ln (s : State) :
    Tile.Construction.Labels.DRPString.oldLaunch false ≠ labelSpell (lnPort s) := by
  apply c_namespace_ne_ln <;> simp [Tile.Construction.Labels.DRPString.oldLaunch,
      String.toList_append]

/-- The private writer preserves an odd HEAD LO3 launch. In the raw case
LO versus LN differs at character 27; in the wrapped case character zero
already separates the labels. -/
theorem public_launch_ne_ln (s : State) :
    Tile.Construction.Labels.DRPString.portLabel ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have h := congrArg (fun text : String => text.toList[0]?) he
    rw [down_char0] at h
    change some 'c' = some 'z' at h
    cases h
  · have h := congrArg (fun text : String => text.toList[27]?) he
    rw [ln_char27] at h
    change some 'o' = some 'n' at h
    cases h

/-- The public writer's relabel/shear grammar excludes LN0 on every face. -/
theorem old_drop_ln_fibre_empty (s : State) (e : Direction 3) :
    Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some (labelSpell (lnPort s))) = ∅ :=
  Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint _ e
    (drop_prefix_ne_ln s) (drop_bridge_ne_ln s) (old_launch_ne_ln s)

/-- The private writer's preserved launch and private namespace both
exclude LN0, without evaluating its source word or occurrence list. -/
theorem private_drop_ln_fibre_empty (s : State) (e : Direction 3) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some (labelSpell (lnPort s))) = ∅ :=
  Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint _ e
    (public_launch_ne_ln s) (private_prefix_ne_ln s)

/-- Both actual DROP writers have empty LN0 fibre on every face. -/
theorem drop_ln_fibre_empty (s : State) (e : Direction 3) :
    Tile.Construction.FrameZero.Drop.family.fibre e (some (labelSpell (lnPort s))) = ∅ := by
  simp [Tile.Construction.FrameZero.Drop.family, Tile.Construction.Family.Family.fibre_union,
    old_drop_ln_fibre_empty, private_drop_ln_fibre_empty]

end Tile.Construction.Head.BaseExtras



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

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem not_cover_of_three {α : Type} (t : PhysicalTile 3 α)
    (h3 : ThreePorts t) : ¬ PortCover t := by
  rintro ⟨u,v,h⟩
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h3
  rcases h a ha with hau | hav <;>
    rcases h b hb with hbu | hbv <;>
    rcases h c hc with hcu | hcv <;> simp_all

theorem map_ne_none {α β : Type} (f : α → β) (o : Option α) :
    o.map f ≠ none ↔ o ≠ none := by cases o <;> simp

theorem three_lift {α β : Type} (f : α → β) (t : PhysicalTile 3 α)
    (h : ThreePorts t) : ThreePorts (GlueLift.liftTile f t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨a,b,c,hab,hac,hbc,(map_ne_none f _).mpr ha,
    (map_ne_none f _).mpr hb,(map_ne_none f _).mpr hc⟩

theorem three_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : ThreePorts t) :
    ThreePorts (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  refine ⟨π a,π b,π c,fun h => hab (π.injective h),
    fun h => hac (π.injective h),fun h => hbc (π.injective h),?_,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using ha
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hb
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hc

/-- The three source fork ports are distinct for every symbolic parity. -/
theorem nativeFork_three (p : Bool) : ThreePorts (Tile.Construction.Race.Race55Source.nativeTile
    (.fork p)) := by
  refine ⟨Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Tile.Construction.Race.Race55Source.nativeTile,
      Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp]

theorem sideZeroFork_three (t : PhysicalTile 3 String) (h : ThreePorts t) :
    ThreePorts (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  have hs (d : Direction 3) : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d ≠ none ↔
      t d ≠ none := by
    by_cases hd : d = yp <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,hd,
        map_ne_none]
  exact ⟨a,b,c,hab,hac,hbc,(hs a).mpr ha,(hs b).mpr hb,(hs c).mpr hc⟩

/-- All actual P5-deleted fork functions retain three ports after framing. -/
theorem oldFork_three (j : Fin 4) (p : Bool) :
    ThreePorts (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  apply three_image
  apply sideZeroFork_three
  apply three_lift
  exact nativeFork_three p

end Tile.Construction.Passes.Delay.DepositRepairStock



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

-- source: Tile.Construction.Orientation.Heads
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Heads

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

theorem base_output (parity : Bool) :
    base parity xp = some (outputLabel parity) := by
  change ((Tile.Construction.Prefix.Decrement.reader parity false) xp).map labelSpell = _
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw] <;> rfl

theorem base_support (parity : Bool) (e : Direction 3)
    (h : base parity e ≠ none) : e = zm ∨ e = xp := by
  by_cases hi : e = zm
  · exact Or.inl hi
  by_cases ho : e = xp
  · exact Or.inr ho
  exfalso
  apply h
  change ((Tile.Construction.Prefix.Decrement.reader parity false) e).map labelSpell = none
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw]
  simp only [rawTile, if_neg hi, if_neg ho, Option.map_none]

theorem rotation_zm (turn : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        zm = zm := by
  generalize Tile.Construction.Native.QT.rhoPow turn.val = q
  cases q <;> rfl

theorem output_face (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn (output turn) =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) := by
  change (base parity ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).symm
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        xp))).map
      (Tile.Construction.Frames.Frozen.label turn) = _
  rw [Equiv.symm_apply_apply, base_output] <;> rfl

/-- The support statement keeps the actual rotated output, not a chosen alias. -/
theorem support (parity : Bool) (turn : Fin 4) (e : Direction 3)
    (h : ordinaryHead parity turn e ≠ none) : e = zm ∨ e = output turn := by
  have hbase : base parity
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          turn.val)).symm e) ≠ none :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none
        (Tile.Construction.Frames.Frozen.label turn) _).mp h
  rcases base_support parity _ hbase with hi | ho
  · exact Or.inl (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) hi
      simpa only [Equiv.apply_symm_apply, rotation_zm] using he)
  · exact Or.inr (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) ho
      simpa only [Equiv.apply_symm_apply, output] using he)

/-- The two structural roles are individually the installed two Q6D keys. -/
theorem base_eq_installed (parity : Bool) :
    base parity = if parity then Tile.Construction.Family.FamiliesSmall.q6dKeys[1]
      else Tile.Construction.Family.FamiliesSmall.q6dKeys[0] := by
  cases parity
  · exact Tile.Construction.Prefix.Decrement.even_key.symm
  · exact Tile.Construction.Prefix.Decrement.odd_key.symm

theorem base_member (parity : Bool) : base parity ∈
    Tile.Construction.Family.FamiliesSmall.q6dFamily.stock := by
  rw [Tile.Construction.Family.FamiliesSmall.q6dFamily,
      Tile.Construction.Family.Family.stock_ofList]
  apply List.mem_toFinset.mpr
  rw [base_eq_installed]
  cases parity <;> simp [Tile.Construction.Family.FamiliesSmall.q6dKeys]

/-- Normalize only the designated Q6D catalog row, including frame zero. -/
theorem catalog_stock (turn : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d turn)).stock =
      (Tile.Construction.Frames.Frozen.family turn
          Tile.Construction.Family.FamiliesSmall.q6dFamily).stock := by
  by_cases hz : turn.val = 0
  · have ht : turn = 0 := Fin.ext hz
    subst turn
    change Tile.Construction.Family.FamiliesSmall.q6dFamily.stock =
      (Tile.Construction.Frames.Frozen.family 0
          Tile.Construction.Family.FamiliesSmall.q6dFamily).stock
    exact (Tile.Construction.Frames.Frozen.stock_family_zero
        Tile.Construction.Family.FamiliesSmall.q6dFamily).symm
  · change (if turn.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily else
      Tile.Construction.Frames.FrozenFamilies.frame .q6d turn).stock = _
    rw [if_neg hz] <;> rfl

theorem member_U0 (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.q6d turn, ?_⟩
  rw [catalog_stock]
  exact Tile.Construction.Frames.Frozen.mem_stock_image (base_member parity)

theorem not_delete6 (parity : Bool) (turn : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (ordinaryHead parity turn) := by
  intro hdelete
  obtain ⟨j, p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdelete
  have hcover : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (ordinaryHead parity turn) :=
    ⟨zm, output turn, support parity turn⟩
  rw [he] at hcover
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three j p) hcover

theorem member_U5 (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨member_U0 parity turn, not_delete6 parity turn⟩)

end Tile.Construction.Orientation.Heads



end

-- source: Tile.Construction.Head.NewExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Head.NewExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem head_ne_query (parity : Bool) (turn : Fin 4)
    (μ : Mode) (p : Parity) (g : String) (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn (outputLabel parity) ≠
      Tile.Construction.Family.F0DelayTagged.render (g,j) :=
  ((q6_label_head (.north (.ln parity .head 0))).frame turn).ne_query
    (foreign_query_rendered μ p g hg j)

theorem head_ne_final (parity : Bool) (turn : Fin 4) (a : Params) (j : Fin 4)
    (d : Direction 3) (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l)) :
    Tile.Construction.Frames.Frozen.label turn (outputLabel parity) ≠
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [hk] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply head_ne_query parity turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false, by rfl, rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply head_ne_query parity turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- All actual N roles and all faces are excluded; neither output parity
is assumed absent merely from an informal family name. -/
theorem new_no_head (parity : Bool) (turn : Fin 4) (a : Params) (j : Fin 4)
    (i : Fin (newPoints a).length) (e : Direction 3) :
    newTile a j i e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) := by
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_, _, hspell⟩ | ⟨n, hfresh⟩ | ⟨d, l, hf, _, hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact head_ne_query parity turn a.1 a.2.1 _
      (Or.inl ⟨key a, Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a, rfl⟩) j hspell
  · have hold : ordinaryHead parity turn ∈
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ (member_U5 parity turn)
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      (ordinaryHead parity turn) hold (output turn)
      (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) (output_face parity turn)
      hfresh.symm
  · exact head_ne_final parity turn a j d l hf hspell

theorem N_no_head (parity : Bool) (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  exact new_no_head parity turn a j i e

end Tile.Construction.Head.NewExclusion



end

-- source: Tile.Construction.Prefix.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL occAtG)

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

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

end Tile.Construction.Prefix.StationRoute



end

-- source: Tile.Construction.Head.ContactOdd
section

set_option autoImplicit false

namespace Tile.Construction.Head.ContactOdd

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Family.OwnedFrame

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Exact LN0 fibre of the actual complete frame-zero Z10B base. -/
theorem base_ln_fibre (s : Tile.Construction.Prefix.State.State) (b : Bool) :
    Tile.Construction.FrameZero.Z10BStructural.base.fibre xm (some (labelSpell (lnPort s))) =
      {physicalSpell (readerTile true s b .ln)} := by
  calc
    _ = Tile.Construction.FrameZero.Core.coreFamily.fibre xm (some (labelSpell (lnPort s))) := by
      simp only [Tile.Construction.FrameZero.Z10BStructural.base,
          Tile.Construction.Family.Family.fibre_union,
        Tile.Construction.Head.BaseExtras.seed_ln_fibre_empty s xm,
        Tile.Construction.Head.BaseExtras.drop_ln_fibre_empty s xm, Finset.empty_union]
    _ = _ := Tile.Construction.Head.CoreLN.core_ln_fibre s b

theorem base_ln_receiver_unique (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock)
    (hf : t xm = some (labelSpell (lnPort s))) :
    t = physicalSpell (readerTile true s b .ln) := by
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hf⟩
  rw [base_ln_fibre s b] at hm
  exact Finset.mem_singleton.mp hm

theorem receiverPred_eq_opposite (turn : Fin 4) :
    receiverPred turn = (output turn).opposite := turnJ_opp turn xp

theorem U5_receiver_unique (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : t (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel true))) : t =
          receiver turn := by
  obtain ⟨y,hy,he,hinput⟩ := Tile.Construction.Head.OwnershipOdd.receiver_source turn t ht hf
  have hy' : y = receiverBase := base_ln_receiver_unique .head false y hy hinput
  exact he.trans (congrArg (Tile.Construction.Frames.Frozen.tile turn) hy')

/-- Whole repaired-stock classification, including the added N summand. -/
theorem star_receiver_unique (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : t (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel true))) : t =
          receiver turn := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff t).mp ht with
      ⟨hold,_⟩ | hnew
  · exact U5_receiver_unique turn t hold hf
  · exact False.elim (Tile.Construction.Head.NewExclusion.N_no_head true turn t hnew
      (output turn).opposite hf)

/-- Every positive contact from an odd ordinary HEAD either uses its
designated input, or meets the genuine LN input role on the opposite face.
The target quantifier ranges over the entire actual U* stock. -/
theorem positive_contact (turn : Fin 4) (t : PhysicalTile 3 String)
    (e : Direction 3)
        (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (ordinaryHead true turn) t e) :
    e = zm ∨ (t = receiver turn ∧ receiverPred turn = e.opposite) := by
  obtain ⟨g,hu,hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have hn : ordinaryHead true turn e ≠ none := by
    rw [hu]
    exact Option.some_ne_none g
  rcases support true turn e hn with hi | ho
  · exact Or.inl hi
  · subst e
    have hg : g = Tile.Construction.Frames.Frozen.label turn (outputLabel true) :=
      Option.some.inj (hu.symm.trans (output_face true turn))
    refine Or.inr ⟨star_receiver_unique turn t ht ?_, receiverPred_eq_opposite turn⟩
    simpa only [hg] using hv

end Tile.Construction.Head.ContactOdd



end

-- source: Tile.Construction.Orientation.OddCore
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OddCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp)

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

theorem input_station (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
    (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length) :
    input (.station turn s b k hk) = turnJ turn (Tile.Construction.Prefix.StationRoute.inDir s b
        k) := by
  simp only [input]

end Tile.Construction.Orientation.OddCore



end

-- source: Tile.Construction.Prefix.HeadReaderStation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.HeadReaderStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Orientation.OddCore (Src tileRaw input tileRaw_station input_station Case)

theorem route_one (s : State) (b : Bool) (h : 1 < (route s b).length) :
    (route s b)[1] = (readerPos b .ln, readerTile true s b .ln) := rfl

/-- The LU hands over to LN eastward. -/
theorem out_zero (s : State) (b : Bool) : outDir s b 0 = Tile.Construction.Prefix.Return.xp := by
  have h := nbr_out s b 0 (one_lt s b)
  rw [route_zero s b (by have := len_gt s b; omega), route_one s b (one_lt s b)] at h
  apply nbr_dir_inj (p := readerPos b .lu)
  rw [h]
  funext i; fin_cases i <;> rfl

theorem in_one (s : State) (b : Bool) : inDir s b 1 = Tile.Construction.Prefix.Return.xm := by
  change (outDir s b 0).opposite = _
  rw [out_zero]; rfl

/-- **The odd HEAD LN0 role is the odd station occurrence 1 of the `head` state.** -/
theorem ln_tile (turn : Fin 4) :
    tileRaw (lnSrc turn) =
      Tile.Construction.Frames.Frozen.tile turn (physicalSpell
          (readerTile true .head false .ln)) := by
  rw [lnSrc, tileRaw_station]
  rfl

theorem ln_input (turn : Fin 4) : input (lnSrc turn) =
    turnJ turn Tile.Construction.Prefix.Return.xm := by
  rw [lnSrc, input_station, in_one]

end Tile.Construction.Prefix.HeadReaderStation



end

-- source: Tile.Construction.Orientation.Head
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Head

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

/-- **The odd HEAD case**: a positive U* bond is on `zm`, or with the odd-core LN0 station
source on its input. -/
theorem odd_case (turn : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (true, turn)) u e) :
    e = input (true, turn) ∨ ∃ s' : Tile.Construction.Orientation.OddCore.Src,
      Tile.Construction.Orientation.OddCore.tileRaw s' = u ∧ e.opposite =
          Tile.Construction.Orientation.OddCore.input s' := by
  rcases Tile.Construction.Head.ContactOdd.positive_contact turn u e hu hpos with h | ⟨hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨Tile.Construction.Prefix.HeadReaderStation.lnSrc turn, ?_, ?_⟩
    · rw [Tile.Construction.Prefix.HeadReaderStation.ln_tile, hx]; rfl
    · rw [Tile.Construction.Prefix.HeadReaderStation.ln_input, ← hd]; rfl

end Tile.Construction.Orientation.Head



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

theorem oddHead_case_proof (turn : Fin 4) : SumCase (.head (true, turn)) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Head.odd_case turn u e hu hpos with h | ⟨s', hx, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨.odd s', hx, hd⟩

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
    ∀ (turn : Fin 4),
    SumCase (.head (true, turn)) :=
  @Tile.Construction.Orientation.OrientationCertificate.oddHead_case_proof
end
