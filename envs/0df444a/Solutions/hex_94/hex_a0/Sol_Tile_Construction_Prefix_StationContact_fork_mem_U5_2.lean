-- Prove2me | solution 2 for Tile.Construction.Prefix.StationContact.fork_mem_U5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T18:02:10.252992+00:00
-- url     : https://prove2.me/submissions/52b09dd8-7408-42b1-b14d-e28bd21eb2e8

import Definitions.hex_f3.hex_d9.Def_Tile_Construction_Family_OwnedBaseAtWalk
import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
import Theorems.hex_ee.hex_01.Thm_Tile_Construction_Family_OwnedPresent_oddPresents
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.NorthStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NorthStationHeads

/-- The character list of a head of `H` is in `HL`. -/
theorem mem_of_map {H : List String} {HL : List (List Char)} (hH : H.map String.toList = HL)
    {s : String} (hs : s ∈ H) : s.toList ∈ HL := by
  rw [← hH]
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- A label under a head of the string list `H` (the unfolded
`Tile.Construction.Family.OwnedCore.HeadIn H ℓ`) is under a character list of `HL`. -/
theorem headInL_of_mem {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) {ℓ : String} (h : ∃ s ∈ H, s.toList <+: ℓ.toList) :
    HeadInL HL ℓ := by
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s.toList, mem_of_map hH hs, hp⟩

/-- A stem prefix-incomparable with every character list of `HL` is prefix-incomparable with
every head of `H` (the unfolded `Tile.Construction.Family.OwnedCore.Sep p H`). -/
theorem sep_of_charSep {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) {p : String}
    (h : ∀ c ∈ HL, ¬ p.toList <+: c ∧ ¬ c <+: p.toList) :
    ∀ s ∈ H, ¬ p.toList <+: s.toList ∧ ¬ s.toList <+: p.toList :=
  fun _ hs => h _ (mem_of_map hH hs)

/-- The strings of character lists have those character lists. -/
theorem map_toList_ofList : ∀ L : List (List Char), (L.map String.ofList).map String.toList = L
  | [] => rfl
  | c :: L => by rw [List.map_cons, List.map_cons, String.toList_ofList, map_toList_ofList L]

/-- Two string lists with the same character lists are equal. -/
theorem eq_of_map_toList {H H' : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) (hH' : H'.map String.toList = HL) : H = H' :=
  List.map_injective_iff.mpr (fun _ _ h => String.toList_injective h)
    (hH.trans hH'.symm)

end Tile.Construction.Prefix.NorthStationHeads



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

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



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

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | start p =>
      change "PROBE6.S.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'S', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits0 p =>
      change "PROBE6.P.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits1 borrow p =>
      change "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | ending borrow p =>
      change "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | done borrow =>
      change "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p" =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'D', 'O', 'N', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'])
      rewrite [String.ofList_append, String.ofList_append, boolCode_eq]
      rfl

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  rfl

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  ((
      
          ((repeat rewrite [String.ofList_append]);
           (repeat rewrite [paritySpell_eq]);
           (repeat rewrite [bitSpell_eq]);
           (repeat rewrite [stateSpell_eq]);
           (repeat rewrite [sourceName_eq]);
           (repeat rewrite [toString_eq]);
           rfl)))

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | continueKey => rfl
  | terminalKey => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
label. Symbolic: no label, state or index is enumerated beyond constructor cases. -/
theorem labelSpell_eq (l : Label) : labelSpell l = String.ofList (labelChars l) := by
  cases l with
  | north port => exact northPortSpell_eq port
  | guide p s port => exact guidePortSpell_eq p s port
  | resetStart p key =>
      dsimp only [labelSpell, labelChars]
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, String.ofList_append, paritySpell_eq, resetKeySpell_eq]
      rfl

end Tile.Construction.Passes.Lift.SpellChars



end

-- source: Tile.Construction.Family.OwnedSpellInjChars
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | done => rfl
  | d0 p =>
      change "Q6SER.D0.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '0', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | d1 p =>
      change "Q6SER.D1.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '1', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | mark p =>
      change "Q6SER.MARK.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'M', 'A', 'R', 'K', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | a i saved p =>
      change "Q6SER.A." ++ toString (i.val + 1) ++ "." ++ bitSpell saved ++ ".p" ++
          bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'A', '.'] ++ natChars (i.val + 1) ++ ['.'] ++
          boolChars saved ++ ['.', 'p'] ++ bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitSpell_eq, bitsCode_eq]
      rfl
  | b i p =>
      change "Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', '.'] ++ natChars (i.val + 1) ++ ['.', '0', '.', 'p'] ++
          bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitsCode_eq]
      rfl
  | body p =>
      change "Q6SER.BODY.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', 'O', 'D', 'Y', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | probe p =>
      change "Q6SER.P.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'P', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | ending p =>
      change "Q6SER.E.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'E', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  rfl

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  ((
      
          ((repeat rewrite [String.ofList_append]);
           (repeat rewrite [paritySpell_eq]);
           (repeat rewrite [bitSpell_eq]);
           (repeat rewrite [stateSpell_eq]);
           (repeat rewrite [sourceName_eq]);
           (repeat rewrite [toString_eq]);
           rfl)))

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | complete => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
station label. Symbolic: recursion on the `downDown` wrapper, constructor cases otherwise;
no label, state or index is enumerated. Each `change` exposes one branch of the recursive
`labelSpell` without generating its equation lemmas. -/
theorem labelSpell_eq : ∀ l : Label, labelSpell l = String.ofList (labelChars l)
  | .north g => northPortSpell_eq g
  | .downDown g => by
      change "z9-down[z9-down[" ++ labelSpell g ++ "]]" =
        String.ofList (['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'])
      rewrite [String.ofList_append, String.ofList_append, labelSpell_eq g]
      rfl
  | .entryRoute => by rfl
  | .guide p s port => guidePortSpell_eq p s port
  | .resetStart p key => by
      change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
          resetKeyChars key ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleIn p s b => by
      change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleOut p s b => by
      change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleEdge p s b i => by
      change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
          "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ','] ++ parityChars p ++
          [','] ++ nameChars s ++ [','] ++ boolChars b ++ [','] ++
          natChars i.val ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markIn p s => by
      change "c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s GuidePort.entrance ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '['] ++
          guidePortChars p s GuidePort.entrance ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markEdge p s i => by
      change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s GuidePort.entrance ++ "," ++
          toString i ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ','] ++
          guidePortChars p s GuidePort.entrance ++ [','] ++ natChars i ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteIn => by rfl
  | .backwriteEdge i => by
      change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ','] ++ natChars i.val ++
          [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteResume => by rfl

end Tile.Construction.Family.OwnedSpellInjChars



end

-- source: Tile.Construction.Family.OwnedSpellInjFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

theorem free_of_all {a : List Char} (h : a.all fldB = true) : Free a :=
  fun c hc => List.all_eq_true.mp h c hc

theorem free_append {a b : List Char} (ha : Free a) (hb : Free b) : Free (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

theorem fld_of_digit {c : Char} (h : c.isDigit = true) : fldB c = true := by
  have h1 : c ≠ ',' := by rintro rfl; exact absurd h (by decide)
  have h2 : c ≠ ']' := by rintro rfl; exact absurd h (by decide)
  have h3 : c ≠ '@' := by rintro rfl; exact absurd h (by decide)
  simp [fldB, h1, h2, h3]

theorem digits_isDigit (n : Nat) : ∀ c ∈ natChars n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

theorem free_nat (n : Nat) : Free (natChars n) :=
  fun c hc => fld_of_digit (digits_isDigit n c hc)

theorem free_parity (p : Parity) : Free (parityChars p) := by
  cases p <;> exact free_of_all (by decide)

theorem free_bool (b : Bool) : Free (boolChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_dir (b : Bool) : Free (dirChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_storeEdge (e : StoreEdge) : Free (storeEdgeChars e) := by
  cases e <;> exact free_of_all (by decide)

theorem free_bits : ∀ w : List Bool, Free (bitsChars w)
  | [] => free_of_all (by decide)
  | false :: xs =>
      show Free (['0'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)
  | true :: xs =>
      show Free (['1'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)

/-- A source state name has no separator, bracket or `@`: literal stems, decimal counters
and bit words. -/
theorem free_name (s : State) : Free (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;>
    repeat (first
      | exact free_bits _
      | exact free_nat _
      | exact free_bool _
      | apply free_append
      | exact free_of_all (by decide))

theorem free_state (p : Parity) (s : State) : Free (stateChars p s) :=
  show Free (parityChars p ++ [':', 'k'] ++ nameChars s) from
    free_append (free_append (free_parity p) (free_of_all (by decide))) (free_name s)

end Tile.Construction.Family.OwnedSpellInjFree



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

-- source: Tile.Construction.FrameZero.Core
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Core

open Tile.Checker.FiniteSingletonTrace

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Tile.Construction.Prefix.OddFamily.stringFamily.stock ∪
      (Tile.Construction.Prefix.WorkingReset.family.stock ∪
        (Tile.Construction.Prefix.Return.family.stock ∪
          (Tile.Construction.Prefix.SealLN.family.stock ∪
            (Tile.Construction.FrameZero.Probe.stationFamily.stock ∪
              Tile.Construction.FrameZero.Probe.resetFamily.stock)))) := by
  simp only [coreFamily, Tile.Construction.Family.Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      t ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨
      t ∈ Tile.Construction.Prefix.Return.family.stock ∨
      t ∈ Tile.Construction.Prefix.SealLN.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Core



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

-- source: Tile.Construction.FrameZero.Base
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BStructural

open Tile.Checker.FiniteSingletonTrace

/-- Physical stock of the source union, with the same right association as
the family constructor. This exposes component provenance to the catalog. -/
theorem base_stock : base.stock =
    Tile.Construction.FrameZero.Seed.family.stock ∪
      (Tile.Construction.FrameZero.Drop.family.stock ∪
          Tile.Construction.FrameZero.Core.coreFamily.stock) := by
  simp only [base, Tile.Construction.Family.Family.stock_union]

/-- A source-base tile comes from the seed, one of the DROP writers, or the
six-component core. This membership interface does not require disjointness. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ Tile.Construction.FrameZero.Seed.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Drop.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock := by
  simp only [base_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Z10BStructural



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

-- source: Tile.Construction.Labels.PartialCatalog
section

set_option autoImplicit false

namespace Tile.Construction.Labels.Inventory

@[simp] theorem z10bFamily_zero :
    z10bFamily (0 : Fin 4) = Tile.Construction.Frames.Frozen.family 0
        Tile.Construction.FrameZero.Z10BStructural.base := by
  simp [z10bFamily]

@[simp] theorem z10bFamily_zero_stock :
    (z10bFamily (0 : Fin 4)).stock = Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  rw [z10bFamily_zero, Tile.Construction.Frames.Frozen.stock_family_zero]

/-- The odd-station source is a component of installed frame-zero Z10B. -/
theorem odd_stock_subset_z10b_zero
    {tile : Tile.ATAM.TileType 3 (Tile.ATAM.GluePort String)}
    (ht : tile ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock) :
    tile ∈ (z10bFamily 0).stock := by
  rw [z10bFamily_zero_stock]
  exact (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock tile).2
    (Or.inr (Or.inr ((Tile.Construction.FrameZero.Core.mem_core_stock tile).2 (Or.inl ht))))

end Tile.Construction.Labels.Inventory



end

-- source: Tile.Construction.Platform.TileNumbering
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.TileNumbering

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory

/-- Membership in the installed platform records the physical six-key replacement. -/
theorem mem_platform_iff (tile : R5Tile) :
    tile ∈ platform.tileSet ↔
      (tile ∈ r5Inventory.stock ∧ ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
          tile) ∨
        ∃ j p, j ≠ 2 ∧ tile = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p := by
  change tile ∈ installedInventory.stock ↔ _
  exact Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff tile

/-- An old installed tile survives when it is not one of the deleted keys. -/
theorem mem_platform_of_mem_old_stock (tile : R5Tile)
    (hstock : tile ∈ r5Inventory.stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 tile) :
    tile ∈ platform.tileSet :=
  (mem_platform_iff tile).2 (Or.inl ⟨hstock, hkeep⟩)

end Tile.Construction.Platform.TileNumbering



end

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

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedBaseAtWalk
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtWalk

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

/-- The character lists of `H` are the grammar heads. -/
theorem H_toList : H.map String.toList = Tile.Construction.Prefix.NorthStationHeads.oddHeadsL :=
  Tile.Construction.Prefix.NorthStationHeads.map_toList_ofList _

/-- Every stem of `P` is prefix-incomparable with every grammar head (closed literals). -/
theorem P_charSep : ∀ p ∈ P, ∀ c ∈ Tile.Construction.Prefix.NorthStationHeads.oddHeadsL,
    ¬ p.toList <+: c ∧ ¬ c <+: p.toList := by
  decide +kernel

/-- Every stem of `P` is prefix-incomparable with every head of `H`. -/
theorem P_sep : ∀ p ∈ P, Sep p H := fun p hp =>
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep H_toList (P_charSep p hp)

theorem ok_of_stem {ℓ : String} (h : StemIn P ℓ) : Ok ℓ :=
  fun hh => absurd hh (not_headIn_of_stemIn P_sep h)

theorem ok_of_noat {ℓ : String} (h : NoAt ℓ) : Ok ℓ := fun _ => h

theorem noAt_append {a b : String} (ha : NoAt a) (hb : NoAt b) : NoAt (a ++ b) := by
  unfold NoAt at *
  rw [String.toList_append]
  exact fun hm => (List.mem_append.mp hm).elim ha hb

theorem noAt_lit {a : String} (h : '@' ∉ a.toList) : NoAt a := h

theorem noAt_ite {c : Prop} [Decidable c] {a b : String} (ha : NoAt a) (hb : NoAt b) :
    NoAt (if c then a else b) := by
  split_ifs
  · exact ha
  · exact hb

/-- A decimal numeral has no `@`. -/
theorem noAt_nat (n : Nat) : NoAt (toString n) := by
  unfold NoAt
  rw [Tile.Construction.Passes.Lift.SpellChars.toString_eq, String.toList_ofList]
  intro h
  exact absurd (Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h) (by decide)

/-- A closed label one of whose stems is found by evaluation. -/
theorem stemIn_of_any {Q : List String} {ℓ : String}
    (h : (Q.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn Q ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

section Probe

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

theorem na_append {a b : List Char} (ha : NA a) (hb : NA b) : NA (a ++ b) :=
  fun hm => (List.mem_append.mp hm).elim ha hb

theorem na_lit {a : List Char} (h : a.all (fun c => c != '@') = true) : NA a :=
  fun hm => absurd (List.all_eq_true.mp h '@' hm) (by decide)

theorem na_ite {c : Prop} [Decidable c] {a b : List Char} (ha : NA a) (hb : NA b) :
    NA (if c then a else b) := by
  split_ifs
  · exact ha
  · exact hb

theorem na_nat (n : Nat) : NA (natChars n) :=
  fun h => absurd (Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h) (by decide)

theorem na_bool (b : Bool) : NA (boolChars b) := by
  cases b <;> exact na_lit (by decide)

theorem na_parity (p : Parity) : NA (parityChars p) := by
  cases p <;> exact na_lit (by decide)

theorem na_bits : ∀ w : List Bool, NA (bitsChars w)
  | [] => na_lit (by decide)
  | false :: xs =>
      show NA (['0'] ++ bitsChars xs) from na_append (na_lit (by decide)) (na_bits xs)
  | true :: xs =>
      show NA (['1'] ++ bitsChars xs) from na_append (na_lit (by decide)) (na_bits xs)

theorem na_storeEdge (e : StoreEdge) : NA (storeEdgeChars e) := by
  cases e <;> exact na_lit (by decide)

theorem na_name (s : State) : NA (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;> ((
                                             repeat (first
                                                 | (with_reducible exact na_parity _)
                                                 | (with_reducible exact na_bool _)
                                                 | (with_reducible exact na_nat _)
                                                 | (with_reducible exact na_bits _)
                                                 | (with_reducible exact na_storeEdge _)
                                                 | with_reducible apply na_append
                                                 | (exact na_lit (by decide)))))

theorem na_state (p : Parity) (s : State) : NA (stateChars p s) :=
  na_append (na_append (na_parity p) (na_lit (by decide))) (na_name s)

theorem na_transition (tr : Transition) : NA (transitionChars tr) := by
  unfold transitionChars
  repeat (first
    | (with_reducible exact na_state _ _)
    | (with_reducible exact na_parity _)
    | (with_reducible exact na_bool _)
    | with_reducible apply na_append
    | (exact na_lit (by decide)))

theorem na_north (g : NorthPort) : NA (northPortChars g) := by
  cases g <;> dsimp only [northPortChars, northBaseChars] <;> ((
                                                                  repeat (first
                                                                      | (with_reducible exact na_transition _)
                                                                      | (with_reducible exact na_state _ _)
                                                                      | (with_reducible exact na_name _)
                                                                      | (with_reducible exact na_parity _)
                                                                      | (with_reducible exact na_bool _)
                                                                      | (with_reducible exact na_nat _)
                                                                      | (with_reducible exact na_storeEdge _)
                                                                      | with_reducible apply na_append
                                                                      | (with_reducible apply na_ite)
                                                                      | (exact na_lit (by decide)))))

theorem na_guide (p : Parity) (s : State) (port : GuidePort) :
    NA (guidePortChars p s port) := by
  cases port <;> dsimp only [guidePortChars] <;> ((
                                                     repeat (first
                                                         | (with_reducible exact na_transition _)
                                                         | (with_reducible exact na_state _ _)
                                                         | (with_reducible exact na_name _)
                                                         | (with_reducible exact na_parity _)
                                                         | (with_reducible exact na_bool _)
                                                         | (with_reducible exact na_nat _)
                                                         | (with_reducible exact na_storeEdge _)
                                                         | with_reducible apply na_append
                                                         | (with_reducible apply na_ite)
                                                         | (exact na_lit (by decide)))))

theorem na_resetKey (k : ResetKey) : NA (resetKeyChars k) := by
  cases k <;> dsimp only [resetKeyChars] <;> ((
                                                 repeat (first
                                                     | (with_reducible exact na_transition _)
                                                     | (with_reducible exact na_state _ _)
                                                     | (with_reducible exact na_name _)
                                                     | (with_reducible exact na_parity _)
                                                     | (with_reducible exact na_bool _)
                                                     | (with_reducible exact na_nat _)
                                                     | (with_reducible exact na_storeEdge _)
                                                     | with_reducible apply na_append
                                                     | (with_reducible apply na_ite)
                                                     | (exact na_lit (by decide)))))

theorem na_label (l : Label) : NA (labelChars l) := by
  cases l with
  | north g => exact na_north g
  | guide p s port => exact na_guide p s port
  | resetStart p key =>
    dsimp only [labelChars]
    repeat (first
      | (with_reducible exact na_resetKey _)
      | (with_reducible exact na_parity _)
      | with_reducible apply na_append
      | (exact na_lit (by decide)))

/-- **No PROBE station label spelling contains `@`.** -/
theorem probe_noat (l : Label) : NoAt (labelSpell l) := by
  unfold NoAt
  rewrite [labelSpell_eq, String.toList_ofList]
  exact na_label l

theorem noAt_parity (p : Parity) : NoAt (paritySpell p) := by
  cases p
  · exact noAt_lit (by decide)
  · exact noAt_lit (by decide)

end Probe

theorem faceOk_union {F G : Family String} (hF : FaceOk F) (hG : FaceOk G) :
    FaceOk (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceOk_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Ok l) :
    FaceOk F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_ok (l : Tile.Construction.Labels.LegSource.Label) :
    Ok (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> ((
                                                                                    first
                                                                                        | (apply ok_of_stem
                                                                                           (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                                             String.reduceAppend])
                                                                                           (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                                     repeat (first
                                                                                         | with_reducible apply StemIn.append
                                                                                         | (exact stemIn_of_any (by decide)))))
                                                                                           done)
                                                                                        | (apply ok_of_noat
                                                                                           (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                                     repeat (first
                                                                                         | (with_reducible exact probe_noat _)
                                                                                         | (with_reducible exact noAt_parity _)
                                                                                         | (with_reducible exact noAt_nat _)
                                                                                         | with_reducible apply noAt_append
                                                                                         | (with_reducible apply noAt_ite)
                                                                                         | (exact noAt_lit (by decide)))))
                                                                                           done)))

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_ok : Ok Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

/-- **Seed block.** -/
theorem seed_ok : FaceOk Tile.Construction.FrameZero.Seed.family := by
  apply faceOk_of_stock
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Ok l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_ok m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_ok .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_ok)

section Drop

open Tile.Construction.Prefix.DropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` or `DRP7:…`. -/
theorem prefix_ok (g : String) : Ok (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ((
        first
            | (apply ok_of_stem
               (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                 String.reduceAppend])
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
         repeat (first
             | with_reducible apply StemIn.append
             | (exact stemIn_of_any (by decide)))))
               done)
            | (apply ok_of_noat
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
         repeat (first
             | (with_reducible exact probe_noat _)
             | (with_reducible exact noAt_parity _)
             | (with_reducible exact noAt_nat _)
             | with_reducible apply noAt_append
             | (with_reducible apply noAt_ite)
             | (exact noAt_lit (by decide)))))
               done)))
  · ((
        first
            | (apply ok_of_stem
               (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                 String.reduceAppend])
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
         repeat (first
             | with_reducible apply StemIn.append
             | (exact stemIn_of_any (by decide)))))
               done)
            | (apply ok_of_noat
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
         repeat (first
             | (with_reducible exact probe_noat _)
             | (with_reducible exact noAt_parity _)
             | (with_reducible exact noAt_nat _)
             | with_reducible apply noAt_append
             | (with_reducible apply noAt_ite)
             | (exact noAt_lit (by decide)))))
               done)))

theorem bridge_ok (g : String) (k : Nat) : Ok (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

theorem oldLaunch_ok : Ok (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

/-- The private port label is under `H`; it is a closed literal without `@`. -/
theorem portLabel_ok : Ok Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  exact ok_of_noat (noAt_lit (by decide))

theorem private_prefix_ok (g : String) : Ok ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

/-- **Old DROP7 writer**, read off the source fibre lemma. -/
theorem old_ok : FaceOk Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceOk_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_ok g))
    (fun g k hg => hn (hg ▸ bridge_ok g k))
    (fun hg => hn (hg ▸ oldLaunch_ok))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_ok : FaceOk Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceOk_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_ok))
    (fun g hg => hn (hg ▸ private_prefix_ok g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_ok : FaceOk Tile.Construction.FrameZero.Drop.family :=
  faceOk_union old_ok private_ok

end Drop

theorem reset_namespace_ok (l : String) :
    Ok (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

/-- The tail entry is the reset entry `c43-r1-reset-start[o,Q6SER-complete]`, under `H`: a
closed literal without `@`. The other first labels are in the working-reset namespace. -/
theorem reset_first_ok (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Ok (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> ((
                                                                      first
                                                                          | (apply ok_of_stem
                                                                             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                               String.reduceAppend])
                                                                             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                       repeat (first
                                                                           | with_reducible apply StemIn.append
                                                                           | (exact stemIn_of_any (by decide)))))
                                                                             done)
                                                                          | (apply ok_of_noat
                                                                             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                       repeat (first
                                                                           | (with_reducible exact probe_noat _)
                                                                           | (with_reducible exact noAt_parity _)
                                                                           | (with_reducible exact noAt_nat _)
                                                                           | with_reducible apply noAt_append
                                                                           | (with_reducible apply noAt_ite)
                                                                           | (exact noAt_lit (by decide)))))
                                                                             done)))

theorem reset_final_ok (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Ok (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> ((
                                                                      first
                                                                          | (apply ok_of_stem
                                                                             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                               String.reduceAppend])
                                                                             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                       repeat (first
                                                                           | with_reducible apply StemIn.append
                                                                           | (exact stemIn_of_any (by decide)))))
                                                                             done)
                                                                          | (apply ok_of_noat
                                                                             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                       repeat (first
                                                                           | (with_reducible exact probe_noat _)
                                                                           | (with_reducible exact noAt_parity _)
                                                                           | (with_reducible exact noAt_nat _)
                                                                           | with_reducible apply noAt_append
                                                                           | (with_reducible apply noAt_ite)
                                                                           | (exact noAt_lit (by decide)))))
                                                                             done)))

theorem reset_edge_ok (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Ok (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

/-- Every working-reset role face. -/
theorem reset_role_ok (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Ok l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_ok _
      | with_reducible exact reset_final_ok _
      | with_reducible exact reset_edge_ok _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_ok _
      | with_reducible exact reset_namespace_ok _

theorem return_port_ok (a : Tile.Construction.Prefix.Return.Port) :
    Ok (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;> ((
                                                               first
                                                                   | (apply ok_of_stem
                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                        String.reduceAppend])
                                                                      (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                repeat (first
                                                                    | with_reducible apply StemIn.append
                                                                    | (exact stemIn_of_any (by decide)))))
                                                                      done)
                                                                   | (apply ok_of_noat
                                                                      (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                repeat (first
                                                                    | (with_reducible exact probe_noat _)
                                                                    | (with_reducible exact noAt_parity _)
                                                                    | (with_reducible exact noAt_nat _)
                                                                    | with_reducible apply noAt_append
                                                                    | (with_reducible apply noAt_ite)
                                                                    | (exact noAt_lit (by decide)))))
                                                                      done)))

theorem noAt_phaseStem (p : Bool) (ph : Tile.Construction.Prefix.ProbeResetLN.Phase) :
    NoAt (Tile.Construction.Prefix.ProbeResetLN.phaseStem p ph) := by
  cases ph <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.phaseStem] <;> ((
                                                                                    repeat (first
                                                                                        | (with_reducible exact probe_noat _)
                                                                                        | (with_reducible exact noAt_parity _)
                                                                                        | (with_reducible exact noAt_nat _)
                                                                                        | with_reducible apply noAt_append
                                                                                        | (with_reducible apply noAt_ite)
                                                                                        | (exact noAt_lit (by decide)))))

/-- The PROBE reset ports: append trees of closed literals, the parity letter and a decimal
numeral, or the PROBE launch label; none contains `@`. -/
theorem probe_reset_port_noat (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    NoAt (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_noat (.north (.lo (!b) .head 3))
  | edge p ph i =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    exact noAt_append (noAt_append (noAt_append (noAt_append (noAt_lit (by decide))
      (noAt_phaseStem p ph)) (noAt_lit (by decide))) (noAt_nat i)) (noAt_lit (by decide))
  | _ => dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; ((
                                                                       repeat (first
                                                                           | (with_reducible exact probe_noat _)
                                                                           | (with_reducible exact noAt_parity _)
                                                                           | (with_reducible exact noAt_nat _)
                                                                           | with_reducible apply noAt_append
                                                                           | (with_reducible apply noAt_ite)
                                                                           | (exact noAt_lit (by decide)))))

theorem seal_port_ok (a : Tile.Construction.Prefix.SealLN.Port) :
    Ok (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact ok_of_noat (probe_noat (.north (.lo false .head 3)))
  | _ => dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; ((
                                                                 first
                                                                     | (apply ok_of_stem
                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                          String.reduceAppend])
                                                                        (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                  repeat (first
                                                                      | with_reducible apply StemIn.append
                                                                      | (exact stemIn_of_any (by decide)))))
                                                                        done)
                                                                     | (apply ok_of_noat
                                                                        (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                  repeat (first
                                                                      | (with_reducible exact probe_noat _)
                                                                      | (with_reducible exact noAt_parity _)
                                                                      | (with_reducible exact noAt_nat _)
                                                                      | with_reducible apply noAt_append
                                                                      | (with_reducible apply noAt_ite)
                                                                      | (exact noAt_lit (by decide)))))
                                                                        done)))

theorem side0_noat : NoAt "#side0" := noAt_lit (by decide)

/-- **Core.** The odd Q6SER station labels by the hypothesis `hN`; the PROBE repair only
appends `#side0`. -/
theorem core_ok (hN : ∀ l : Tile.Construction.Prefix.PrefixStructuralReader.Label,
      '@' ∉ (Tile.Construction.Prefix.Spelling.labelSpell l).toList) :
    FaceOk Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ok_of_noat (hN m)
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_ok r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_ok m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_ok m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        NoAt m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_noat a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ok_of_noat (noAt_append (hbase _ m hm) side0_noat)
      · exact ok_of_noat (hbase e l h)
    · exact ok_of_noat (hbase e l h)
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ok_of_noat (probe_reset_port_noat m)

/-- **The complete Z10B source base**, generator form. -/
theorem base_ok (hN : ∀ l : Tile.Construction.Prefix.PrefixStructuralReader.Label,
      '@' ∉ (Tile.Construction.Prefix.Spelling.labelSpell l).toList) :
    FaceOk Tile.Construction.FrameZero.Z10BStructural.base :=
  faceOk_union seed_ok (faceOk_union drop_ok (core_ok hN))

/-- **The complete Z10B source base**, stock form: a face label of a source tile that begins
with a head of `H` contains no `@`. -/
theorem base_stock_ok (hN : ∀ l : Tile.Construction.Prefix.PrefixStructuralReader.Label,
      '@' ∉ (Tile.Construction.Prefix.Spelling.labelSpell l).toList) :
    ∀ y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock, ∀ (d : Direction 3) (ℓ : String),
      y d = some ℓ → HeadIn H ℓ → '@' ∉ ℓ.toList := by
  intro y hy d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  exact base_ok hN i d ℓ hℓ

end Tile.Construction.Family.OwnedBaseAtWalk



end

-- source: Tile.Construction.Family.OwnedFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrameZero

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-- The fine heads are the grammar heads `Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`: the
one comparison of the literal list with its grammar. -/
theorem oddHeads_toList : oddHeads.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.oddHeadsL := by
  decide +kernel

theorem suffix_length (j : Fin 4) (hj : j ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.length = 3 := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem suffix_inj (j j' : Fin 4) (h : Tile.Construction.Frames.Frozen.suffix j =
    Tile.Construction.Frames.Frozen.suffix j') :
    j = j' := by
  fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd h (by decide)

/-- Two nonzero frames with the same framed label are the same frame. -/
theorem frame_eq_of_label {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) {a b : String}
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' b) :
        j = j' := by
  apply suffix_inj
  apply String.toList_injective
  have h' := congrArg String.toList h
  simp only [Tile.Construction.Frames.Frozen.label, String.toList_append] at h'
  exact List.append_inj_right' h' (by rw [suffix_length j hj, suffix_length j' hj'])

/-- A nonzero frame suffix contains `@`. -/
theorem at_mem_suffix (j : Fin 4) (hj : j ≠ 0) (a : String) :
    '@' ∈ (Tile.Construction.Frames.Frozen.label j a).toList := by
  simp only [Tile.Construction.Frames.Frozen.label, String.toList_append, List.mem_append]
  right
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

theorem z10b_stock (j' : Fin 4) (x : PhysicalTile 3 String) :
    x ∈ (Inv.family (.z10b j')).stock ↔ ∃ y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock,
      Tile.Construction.Frames.Frozen.tile j' y = x := by
  change x ∈ (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.FrameZero.Z10BStructural.base).stock ↔ _
  rw [Tile.Construction.Frames.Frozen.stock_family, Finset.mem_image]

end

end Tile.Construction.Family.OwnedFrameZero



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

/-- Spelled station tiles are Z10B source tiles. -/
theorem spell_mem_Sz {x : PhysicalTile 3 Label} (hx : x ∈ stationFamily.stock) :
    physicalSpell x ∈ Sz.tileSet := by
  have h1 : physicalSpell x ∈ stringFamily.stock := by
    rw [Tile.Construction.Prefix.OddFamily.stringFamily, Tile.Construction.Family.Family.stock_map]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have h2 := Tile.Construction.Labels.Inventory.odd_stock_subset_z10b_zero h1
  rw [Tile.Construction.Labels.Inventory.z10bFamily_zero_stock] at h2
  exact h2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- The faces of the side-zero PROBE terminal fork carry no odd-Q6SER-headed label and no `@`
(two parities, six faces, kernel-decided from the generator). -/
theorem fork_facesL : ∀ (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.Prefix.InventoryRepair.sideZeroFork
        (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork p) d).toList,
      ¬ Tile.Construction.Prefix.NorthStationHeads.HeadInL
          Tile.Construction.Prefix.NorthStationHeads.oddHeadsL l ∧ '@' ∉ l.toList := by
  decide +kernel

theorem fork_faces : ∀ (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.Prefix.InventoryRepair.sideZeroFork
        (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork p) d).toList,
      ¬ HeadIn oddHeads l ∧ '@' ∉ l.toList :=
  fun p d l hl =>
    ⟨fun h => (fork_facesL p d l hl).1
        (Tile.Construction.Prefix.NorthStationHeads.headInL_of_mem
            Tile.Construction.Family.OwnedFrameZero.oddHeads_toList h),
      (fork_facesL p d l hl).2⟩

end

end Tile.Construction.Family.OwnedSource



end

-- source: Tile.Construction.Family.OwnedSpellInjNoAt
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjNoAt

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

theorem noAt_free {a : List Char} (h : Free a) : NoAt a :=
  fun hm => absurd (h '@' hm) (by decide)

theorem noAt_lit {a : List Char} (h : a.all (fun c => c != '@') = true) : NoAt a :=
  fun hm => absurd (List.all_eq_true.mp h '@' hm) (by decide)

theorem noAt_append {a b : List Char} (ha : NoAt a) (hb : NoAt b) : NoAt (a ++ b) :=
  fun hm => (List.mem_append.mp hm).elim ha hb

theorem noAt_transition (tr : Transition) : NoAt (transitionChars tr) := by
  unfold transitionChars
  ((
      
          repeat (first
            | with_reducible exact noAt_free (free_parity _)
            | with_reducible exact noAt_free (free_bool _)
            | with_reducible exact noAt_free (free_nat _)
            | with_reducible exact noAt_free (free_name _)
            | with_reducible exact noAt_free (free_state _ _)
            | with_reducible exact noAt_free (free_storeEdge _)
            | with_reducible exact noAt_free (free_dir _)
            | with_reducible apply noAt_append
            | exact noAt_lit (by decide))))

theorem noAt_north (g : NorthPort) : NoAt (northPortChars g) := by
  cases g <;> dsimp only [northPortChars, northBaseChars] <;> ((
                                                                  
                                                                      repeat (first
                                                                        | with_reducible exact noAt_transition _
                                                                        | with_reducible exact noAt_free (free_parity _)
                                                                        | with_reducible exact noAt_free (free_bool _)
                                                                        | with_reducible exact noAt_free (free_nat _)
                                                                        | with_reducible exact noAt_free (free_state _ _)
                                                                        | with_reducible exact noAt_free (free_storeEdge _)
                                                                        | with_reducible exact noAt_free (free_dir _)
                                                                        | with_reducible apply noAt_append
                                                                        | exact noAt_lit (by decide))))

theorem noAt_guide (p : Parity) (s : State) (port : GuidePort) :
    NoAt (guidePortChars p s port) := by
  cases port <;> dsimp only [guidePortChars] <;> ((
                                                     
                                                         repeat (first
                                                           | with_reducible exact noAt_free (free_parity _)
                                                           | with_reducible exact noAt_free (free_bool _)
                                                           | with_reducible exact noAt_free (free_nat _)
                                                           | with_reducible exact noAt_free (free_name _)
                                                           | with_reducible exact noAt_free (free_state _ _)
                                                           | with_reducible exact noAt_free (free_storeEdge _)
                                                           | with_reducible exact noAt_free (free_dir _)
                                                           | with_reducible apply noAt_append
                                                           | exact noAt_lit (by decide))))

theorem noAt_resetKey (k : ResetKey) : NoAt (resetKeyChars k) := by
  cases k <;> dsimp only [resetKeyChars] <;> ((
                                                 
                                                     repeat (first
                                                       | with_reducible exact noAt_free (free_parity _)
                                                       | with_reducible exact noAt_free (free_bool _)
                                                       | with_reducible exact noAt_free (free_nat _)
                                                       | with_reducible exact noAt_free (free_name _)
                                                       | with_reducible exact noAt_free (free_state _ _)
                                                       | with_reducible exact noAt_free (free_storeEdge _)
                                                       | with_reducible exact noAt_free (free_dir _)
                                                       | with_reducible apply noAt_append
                                                       | exact noAt_lit (by decide))))

/-- The character form of every station label is free of `@`; recursion on the `downDown`
wrapper. -/
theorem noAt_label : ∀ l : Label, NoAt (labelChars l)
  | .north g => noAt_north g
  | .downDown g =>
      show NoAt (['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']']) from
        noAt_append (noAt_append (noAt_lit (by decide)) (noAt_label g)) (noAt_lit (by decide))
  | .entryRoute => noAt_lit (by decide)
  | .guide p s port => noAt_guide p s port
  | .resetStart p key =>
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
        resetKeyChars key ++ [']']) from
        noAt_append (noAt_append (noAt_append (noAt_append (noAt_lit (by decide))
          (noAt_free (free_parity p))) (noAt_lit (by decide))) (noAt_resetKey key))
          (noAt_lit (by decide))
  | .doubleIn p s b => by
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
        nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              repeat (first
                | with_reducible exact noAt_free (free_parity _)
                | with_reducible exact noAt_free (free_bool _)
                | with_reducible exact noAt_free (free_nat _)
                | with_reducible exact noAt_free (free_name _)
                | with_reducible exact noAt_free (free_state _ _)
                | with_reducible exact noAt_free (free_storeEdge _)
                | with_reducible exact noAt_free (free_dir _)
                | with_reducible apply noAt_append
                | exact noAt_lit (by decide))))
  | .doubleOut p s b => by
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '['] ++ parityChars p ++ [','] ++
        nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              repeat (first
                | with_reducible exact noAt_free (free_parity _)
                | with_reducible exact noAt_free (free_bool _)
                | with_reducible exact noAt_free (free_nat _)
                | with_reducible exact noAt_free (free_name _)
                | with_reducible exact noAt_free (free_state _ _)
                | with_reducible exact noAt_free (free_storeEdge _)
                | with_reducible exact noAt_free (free_dir _)
                | with_reducible apply noAt_append
                | exact noAt_lit (by decide))))
  | .doubleEdge p s b i => by
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ','] ++ parityChars p ++
        [','] ++ nameChars s ++ [','] ++ boolChars b ++ [','] ++
        natChars i.val ++ [']'])
      ((
          
              repeat (first
                | with_reducible exact noAt_free (free_parity _)
                | with_reducible exact noAt_free (free_bool _)
                | with_reducible exact noAt_free (free_nat _)
                | with_reducible exact noAt_free (free_name _)
                | with_reducible exact noAt_free (free_state _ _)
                | with_reducible exact noAt_free (free_storeEdge _)
                | with_reducible exact noAt_free (free_dir _)
                | with_reducible apply noAt_append
                | exact noAt_lit (by decide))))
  | .markIn p s =>
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '['] ++ guidePortChars p s GuidePort.entrance ++
        [']']) from
        noAt_append (noAt_append (noAt_lit (by decide)) (noAt_guide p s _))
          (noAt_lit (by decide))
  | .markEdge p s i =>
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ','] ++
        guidePortChars p s GuidePort.entrance ++ [','] ++ natChars i ++ [']']) from
        noAt_append (noAt_append (noAt_append (noAt_append (noAt_lit (by decide))
          (noAt_guide p s _)) (noAt_lit (by decide))) (noAt_free (free_nat i)))
          (noAt_lit (by decide))
  | .backwriteIn => noAt_lit (by decide)
  | .backwriteEdge i => by
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ','] ++ natChars i.val ++ [']'])
      ((
          
              repeat (first
                | with_reducible exact noAt_free (free_parity _)
                | with_reducible exact noAt_free (free_bool _)
                | with_reducible exact noAt_free (free_nat _)
                | with_reducible exact noAt_free (free_name _)
                | with_reducible exact noAt_free (free_state _ _)
                | with_reducible exact noAt_free (free_storeEdge _)
                | with_reducible exact noAt_free (free_dir _)
                | with_reducible apply noAt_append
                | exact noAt_lit (by decide))))
  | .backwriteResume => noAt_lit (by decide)

/-- **No typed Q6SER station label spelling contains the frame delimiter `@`.** -/
theorem labelSpell_no_at (l : Label) : '@' ∉ (labelSpell l).toList := by
  rewrite [labelSpell_eq, String.toList_ofList]
  exact noAt_label l

/-- The named input `Tile.Construction.Family.OwnedFrameZero.OddNoAt`. -/
theorem oddNoAt : Tile.Construction.Family.OwnedFrameZero.OddNoAt := labelSpell_no_at

end Tile.Construction.Family.OwnedSpellInjNoAt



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

theorem outDir_spec (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    LocalStepOK SL idx (occAtG (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false)
      (route s b) k) ⟨(route s b)[k], outDir s b k, (route s b)[k + 1]⟩ := by
  unfold outDir
  rw [dif_pos hk]
  exact Classical.choose_spec (step_exists_defemb s b k hk)

theorem SL_bond (a c : GluePort Label) :
    0 < SL.glue.interactionLaw.strength a c ↔ a = c ∧ c.isSome :=
  Tile.Construction.Native.RotatedRef.pos_bond_iff _ SL_strength a c

theorem mem_idx_iff (u x : PhysicalTile 3 Label) (d : Direction 3) :
    x ∈ indexedIncoming SL idx u d ↔
      x ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock ∧ x d.opposite = u d ∧
          (u d).isSome := by
  rw [indexedIncoming_eq_incomingTiles SL idx (canonicalIndex_checkB _), mem_incomingTiles,
    SL_bond, SL_tileSet]

/-- The typed whole-station-stock receiver fibre of a checked output. -/
theorem out_fibre (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length)
    (x : PhysicalTile 3 Label) :
    (x ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock ∧
      x (outDir s b k).opposite = ((route s b)[k]).2 (outDir s b k)) ↔
      x = ((route s b)[k + 1]).2 := by
  have h3 := (outDir_spec s b k hk).2.2.1
  have hmem : ((route s b)[k + 1]).2 ∈ indexedIncoming SL idx ((route s b)[k]).2
      (outDir s b k) := by
    rw [h3]; exact Finset.mem_singleton_self _
  have hsome := ((mem_idx_iff _ _ _).mp hmem).2.2
  constructor
  · rintro ⟨hx, hf⟩
    have hm : x ∈ indexedIncoming SL idx ((route s b)[k]).2 (outDir s b k) :=
      (mem_idx_iff _ _ _).mpr ⟨hx, hf, hsome⟩
    rw [h3] at hm
    exact Finset.mem_singleton.mp hm
  · rintro rfl
    exact ⟨((mem_idx_iff _ _ _).mp hmem).1, ((mem_idx_iff _ _ _).mp hmem).2.1⟩

theorem out_face (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    ((route s b)[k]).2 (outDir s b k) ≠ none := by
  have h3 := (outDir_spec s b k hk).2.2.1
  have hmem : ((route s b)[k + 1]).2 ∈ indexedIncoming SL idx ((route s b)[k]).2
      (outDir s b k) := by
    rw [h3]; exact Finset.mem_singleton_self _
  have hsome := ((mem_idx_iff _ _ _).mp hmem).2.2
  intro h; rw [h] at hsome; cases hsome

theorem next_input (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    ((route s b)[k + 1]).2 (inDir s b (k + 1)) = ((route s b)[k]).2 (outDir s b k) :=
  ((out_fibre s b k hk _).mpr rfl).2

theorem route_zero (s : State) (b : Bool) (h : 0 < (route s b).length) :
    (route s b)[0] = (readerPos b .lu, readerTile true s b .lu) := rfl

theorem lu_input (s : State) (b : Bool) (h : 0 < (route s b).length) :
    ((route s b)[0]).2 (inDir s b 0) ≠ none := by
  rw [route_zero s b h]
  change readerTile true s b .lu zm ≠ none
  simp [readerTile, rawTile, zm, xp]

theorem in_face (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    ((route s b)[k]).2 (inDir s b k) ≠ none := by
  cases k with
  | zero => exact lu_input s b hk
  | succ k =>
      rw [next_input s b k hk]
      exact out_face s b k hk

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

end Tile.Construction.Prefix.StationRoute



end

-- source: Tile.Construction.Family.OwnedBaseAt
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAt

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedSource

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-- The head list of the walk is `oddHeads`: both have the character lists of the grammar
`Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`. -/
theorem walk_heads : Tile.Construction.Family.OwnedBaseAtWalk.H =
    Tile.Construction.Family.OwnedFrameZero.oddHeads :=
  Tile.Construction.Prefix.NorthStationHeads.eq_of_map_toList
      Tile.Construction.Family.OwnedBaseAtWalk.H_toList
      Tile.Construction.Family.OwnedFrameZero.oddHeads_toList

/-- **`BaseOddNoAt` from `OddNoAt`**, by the structural walk of the source base. -/
theorem baseOddNoAt (hN : Tile.Construction.Family.OwnedFrameZero.OddNoAt) : BaseOddNoAt := by
  intro y hy d ℓ hℓ hh
  rw [← walk_heads] at hh
  exact Tile.Construction.Family.OwnedBaseAtWalk.base_stock_ok hN y hy d ℓ hℓ hh

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedBaseAt



end

-- source: Tile.Construction.Family.OwnedBaseAtClosed
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedBaseAt

/-- **The weak base fact holds.** -/
theorem baseOddNoAt_closed : BaseOddNoAt :=
  baseOddNoAt Tile.Construction.Family.OwnedSpellInjNoAt.oddNoAt

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Family.OwnedBaseAtClosed



end

-- source: Tile.Construction.Prefix.RouteOwnership
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.RouteOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedPresent Tile.Construction.Family.OwnedSpecial

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Spelling (labelSpell)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Any native source-stock tile with an odd-namespace face survives P5 repair
after framing. This installation fact is independent of a route or exemption. -/
theorem install_of_odd_face (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ Sz.tileSet) (d : Direction 3) (l : String)
    (hxl : x d = some l) (hhead : HeadIn oddHeads l) :
    Tile.Construction.Frames.Frozen.tile turn x ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  change Tile.Construction.Frames.Frozen.tile turn x ∈
      Tile.Construction.Platform.TileNumbering.platform.tileSet
  apply Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock
  · exact Tile.Construction.Family.Inventory.mem_stock.mpr
      ⟨.z10b turn, (z10b_stock turn _).mpr ⟨x, hx, rfl⟩⟩
  · intro hdel
    obtain ⟨j, p, _hj, heq⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdel
    have h1 : Tile.Construction.Frames.Frozen.tile turn x (turnJ turn d) =
        some (Tile.Construction.Frames.Frozen.label turn l) := by
      rw [tile_face, hxl]
      rfl
    rw [heq, Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork,
        Tile.Construction.Frames.Frozen.tile_apply] at h1
    obtain ⟨lf, hlf, hlab⟩ := Option.map_eq_some_iff.mp h1
    have hf := Tile.Construction.Family.OwnedSource.fork_faces p _ lf
      (by rw [hlf]; exact Option.mem_toList.mpr rfl)
    by_cases hj : j = turn
    · subst j
      exact hf.1 (Tile.Construction.Frames.Frozen.label_injective _ hlab ▸ hhead)
    · have hxat := Tile.Construction.Family.OwnedBaseAtClosed.baseOddNoAt_closed x hx _ l hxl hhead
      by_cases h0 : turn = 0
      · rw [h0, Tile.Construction.Frames.Frozen.label_zero] at hlab
        have hj0 : j ≠ 0 := fun h => hj (h.trans h0.symm)
        exact hxat (hlab ▸ at_mem_suffix j hj0 lf)
      · by_cases hj0 : j = 0
        · rw [hj0, Tile.Construction.Frames.Frozen.label_zero] at hlab
          exact hf.2 (hlab ▸ at_mem_suffix turn h0 l)
        · exact hj (frame_eq_of_label hj0 h0 hlab)

end Tile.Construction.Prefix.RouteOwnership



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

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

noncomputable section

theorem station_mem (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    ((route s b)[k]).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  exact ⟨s, b, ((route s b)[k]).1, List.getElem_mem hk⟩

theorem frame_mem_U5 (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) :
    frameTile turn ((route s b)[k]).2 ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have hin := in_face s b k hk
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hin
  exact Tile.Construction.Prefix.RouteOwnership.install_of_odd_face turn _
    (Tile.Construction.Family.OwnedSource.spell_mem_Sz (station_mem s b k hk)) (inDir s b k)
        (labelSpell l)
    (by simp [physicalSpell, hl])
    (Tile.Construction.Family.OwnedPresent.oddPresents s b _ _ (List.getElem_mem hk) _ l hl)

theorem fork_mem_U5_proof (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) (hlast : k + 1 = (route s b).length) :
    frameTile turn (forkTile true s b) ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have h := frame_mem_U5 turn s b k hk
  rwa [route_last s b k hk hlast] at h

end

end Tile.Construction.Prefix.StationContact



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.StationContact in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.StationRoute in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.DepositRepairStock in
open Tile.Construction.Passes.Delay.DepositPrefixForeign in
theorem solution :
    ∀ (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) (hlast : k + 1 = (route s b).length),
    frameTile turn (forkTile true s b) ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  @Tile.Construction.Prefix.StationContact.fork_mem_U5_proof
end
