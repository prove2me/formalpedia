-- Prove2me | solution 1 for Tile.Construction.Passes.Tdn.RouteRegistration.raw_serial_receiver
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:13:23.722203+00:00
-- url     : https://prove2.me/submissions/fc595d62-687a-4c6b-b7e8-3d41057556bd

import Theorems.hex_0b.hex_b1.Thm_Tile_Construction_Passes_Out_OutgoingStationChain_route_station_writer
import Definitions.hex_c7.hex_78.Def_Tile_Construction_Passes_Tdn_StripWriters
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Theorems.hex_8f.hex_c5.Thm_Tile_Construction_Passes_Tdm_RouteDir_spellTM_inj
import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow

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

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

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

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

end Tile.Construction.Family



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

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

end Tile.Construction.Family.OwnedFrame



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

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

theorem GoodRoute.mono {B B' : Finset (Position 3)} (hB : B ⊆ B') :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → GoodRoute S B' pred ms
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, a :: b :: rest, ⟨⟨out, h1, h2, h3⟩, hr⟩ =>
    ⟨⟨out, h1, h2, fun e he => (h3 e he).imp_right (Or.imp_left (fun h => hB h))⟩,
      GoodRoute.mono hB a.1 (b :: rest) hr⟩

/-- **Good routes glue at a shared move**: a good route ending in `b`, and a
good route starting at `b` behind the last cell of the first, form one. -/
theorem GoodRoute.append {B : Finset (Position 3)} :
    ∀ (A : List (PhysicalMove 3 L)) (pred q : Position 3) (b : PhysicalMove 3 L)
      (C : List (PhysicalMove 3 L)),
      GoodRoute S B pred (A ++ [b]) → GoodRoute S B q (b :: C) →
      (A = [] → q = pred) → (∀ A0 x, A = A0 ++ [x] → q = x.1) →
      GoodRoute S B pred (A ++ b :: C)
  | [], _, q, b, C, _, h2, hq, _ => by
    rw [hq rfl] at h2; exact h2
  | [a], _, q, b, C, h1, h2, _, hl => by
    have hq := hl [] a rfl
    subst hq
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, pred, q, b, C, h1, h2, _, hl => by
    refine ⟨h1.1, ?_⟩
    have := GoodRoute.append (a' :: A) a.1 q b C h1.2 h2 (by simp) (by
      intro A0 x hA
      exact hl (a :: A0) x (by rw [hA]; rfl))
    exact this

/-- **A good route is a checked route**: with the predecessor and the blockers
occupied, the route cells distinct and vacant of the occupied set, a good
route satisfies `RouteOK` for the canonical index (every other face of a
placed tile looks at an occupied cell or admits nothing). -/
theorem routeOK_of_good {B : Finset (Position 3)} :
    ∀ (ms : List (PhysicalMove 3 L)) (pred : Position 3) (occ : Finset (Position 3)),
      GoodRoute S B pred ms → pred ∈ occ → B ⊆ occ → (ms.map Prod.fst).Nodup →
      (∀ m ∈ ms, m.1 ∉ occ) → RouteOK S (canonicalIndex S.tileSet) occ ms
  | [], _, _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, _, _, _ => trivial
  | a :: b :: rest, pred, occ, ⟨⟨out, h1, h2, h3⟩, hr⟩, hpred, hB, hnd, hvac => by
    have hidx := indexedIncoming_eq_incomingTiles S (canonicalIndex S.tileSet)
      (canonicalIndex_checkB S.tileSet)
    refine ⟨⟨out, h1, hvac b (by simp), by rw [hidx]; exact h2, fun e he => ?_⟩, ?_⟩
    · rcases h3 e he with h | h | h
      · exact Or.inl (h ▸ hpred)
      · exact Or.inl (hB h)
      · exact Or.inr (by rw [hidx]; exact h)
    · have hnd' := List.nodup_cons.mp hnd
      refine routeOK_of_good (b :: rest) a.1 (insert a.1 occ) hr (Finset.mem_insert_self _ _)
        (hB.trans (Finset.subset_insert _ _)) hnd'.2 ?_
      intro m hm hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hnd'.1 (h ▸ List.mem_map_of_mem hm)
      · exact hvac m (List.mem_cons_of_mem _ hm) h

end Good

theorem mv_add (c s : Pt) (d : Direction 3) : mv (c + s) d = mv c d + s := by
  simp only [mv]; abel

theorem blk_sub {s : Pt} {Bl : List Pt} {B : Finset (Position 3)}
    (h : ∀ c ∈ Bl, P (c + s) ∈ B) : blk s Bl ⊆ B := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact h c hc

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute routeOK_of_good)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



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

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

/-- **Frame transport of a face match**: two raw tiles meeting with one label on the faces
`e`/`-e`, placed by a native frame with the frozen frame of its turn, are positively linked. -/
theorem frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile f.turn ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile f.turn tb) := by
  refine sLink_of_port (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) ?_
      (Tile.Construction.Frames.Frozen.label f.turn l) ?_ ?_
  · show Position.translate _ (f.place pb) = f.place pa
    rw [← place_step, hpos]
  · show Tile.Construction.Frames.Frozen.tile f.turn tb
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, hb]; rfl
  · show Tile.Construction.Frames.Frozen.tile f.turn ta
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, ha]; rfl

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

/-- The prefix of a chain is a chain. -/
theorem BondChain.of_append_left (ys : List SMove) :
    ∀ xs : List SMove, BondChain (xs ++ ys) → BondChain xs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨h.1, BondChain.of_append_left ys (b :: rest) h.2⟩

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

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

end Good

end Tile.Construction.Passes.Lift.PaintChain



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

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Tdm.North.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      Tile.Construction.Passes.Tdm.North.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, Tile.Construction.Passes.Tdm.North.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceL, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem reader_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.reader j p b =
        (readerN b).map (relabelMove (spellN j p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdn.Station.reader, readerN, relabelMove, relabel_tile2N,
        relabel_tile3N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa] <;> rfl

theorem store_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.store j p b =
        (storeN p b).map (relabelMove (spellN j p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdn.Station.store, storeN, relabelMove, relabel_tile2N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa,
          Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.returning j p b =
        (returningN p b).map (relabelMove (spellN j p b)) := by
  simp only [Tile.Construction.Passes.Tdn.Station.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [Tile.Construction.Passes.Tdn.Station.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellN j p b)]
  rfl

theorem loTail_eq (j : Pass) (p : Bool) :
    Tile.Construction.Passes.Tdn.Station.loTail j p = (loTailN p).map
        (relabelMove (spellN j p false)) := by
  cases p <;> simp [Tile.Construction.Passes.Tdn.Station.loTail, loTailN, relabelMove,
      relabel_tile2N,
    spellN, spellBase] <;> rfl

/-- `lo` labels do not read the bit. -/
theorem loTail_eq' (j : Pass) (p b : Bool) :
    (loTailN p).map (relabelMove (spellN j p b)) =
      (loTailN p).map (relabelMove (spellN j p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellN, spellBase]

theorem rawNative_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.rawNative j p b =
        (rawNativeN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdn.Station.patchLo3 j p q (relabel (spellN j p b) t) =
      relabel (spellN j p b) (patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdn.Station.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

/-- A spelled north17 bridge face edit is the spelling of the local edit. -/
theorem withFace_bridge (j : Pass) (p b : Bool) (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace (relabel (spellN j p b) t) d
        (some (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b k o)) =
      relabel (spellN j p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.nativeStation j p b =
      (nativeStationN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.nativeStation, rawNative_eq, nativeStationN,
      List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel,
        Tile.Construction.Passes.Tdn.Station.bridge0,
      Tile.Construction.Passes.Tdn.Station.bridge1, bridge0N, bridge1N, relabel_tile2N, spellN,
          spellBase] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b (relabelMove (spellN j p b) m) =
      relabelMove (spellN j p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [Tile.Construction.Passes.Tdn.Station.outerBaseMove, outerBaseMoveN, relabelMove]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem bridgeTile_relabel (j : Pass) (p b : Bool)
    (c : Tile.Construction.Passes.Tdn.Station.Crossing)
    (k : Fin 7) :
    relabel (spellN j p b) (bridgeTileN p b c k) = Tile.Construction.Passes.Tdn.Station.bridgeTile j
        p b c k := by
  cases c <;>
    simp only [bridgeTileN, Tile.Construction.Passes.Tdn.Station.bridgeTile,
        Tile.Construction.Passes.Tdn.Station.crossed] <;>
    split_ifs <;>
    simp only [shearBridgeTileN, Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
        relabel_tile2N] <;> rfl

theorem orderedStation_eq (j : Pass) (p b : Bool) :
    srcOrderedStation j p b = (orderedStationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcOrderedStation, nativeStation_eq, orderedStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, outerBaseMove_relabel]
  have hpos : (relabelMove (spellN j p b) m).1 = m.1 := rfl
  rw [hpos]
  split_ifs <;>
    simp [srcNorthBridgeMoves, srcReturnBridgeMoves, northBridgeMovesN, returnBridgeMovesN,
      List.map_ofFn, Function.comp_def, relabelMove, bridgeTile_relabel]

theorem guide_eq (j : Pass) (p b : Bool) :
    srcGuide j p = guidePieceL.map (relabelMove (spellN j p b)) := by
  simp only [srcGuide, guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile, relabel,
      guideTileL]
  split_ifs
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming]
    split_ifs <;> rfl
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing]
    split_ifs <;> rfl
  · rfl

theorem fork_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.GuideFork.forkTile j p = relabel (spellN j p b) forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdn.GuideFork.forkTile,
      Tile.Construction.Passes.Tdm.North.tile3, relabel, forkTileL]
  split_ifs <;> rfl

/-- **The positioned source station is the local station spelled**: for every
pass `j`, parity `p` and bit `b`. -/
theorem srcStation_eq (j : Pass) (p b : Bool) :
    srcStation j p b = (stationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcStation, stationN, orderedStation_eq, guide_eq j p b, fork_eq j p b]
  simp [List.map_append, relabelMove]

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (relabel_relabel)

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

/-- The face grammar, kernel-checked on the five fixed blocks. -/
theorem facesOK_true : facesOK = true := by decide +kernel

/-- The block route checks, kernel-checked on the five fixed blocks. -/
theorem routeOK_true : routeOK = true := by decide +kernel

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem routeSys_tileSet : routeSys.tileSet = stockR := rfl

theorem bondR_pos_iff (a : GluePort GR) (g : GR) :
    0 < routeSys.glue.interactionLaw.strength a (some g) ↔ a = some g := by
  cases a with
  | none => simp [routeSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = g
    · subst h
      simp [routeSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPhR]
    · simp [routeSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

theorem recvR_blank (t : PhysicalTile 3 GR) (d : Direction 3) (ht : t d = none) :
    incomingTiles routeSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < routeSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

theorem headE_mem {L : List EntR} (h : ∀ x ∈ L, x ∈ allE) : headE L ∈ allE := by
  cases L with
  | nil => exact luE_mem
  | cons x L => exact h x (by simp)

theorem faceOKR_sound {en : EntR} {nx : List EntR} (hnx : ∀ n ∈ nx, n ∈ allE) {e : Direction 3}
    (h : faceOKR en nx e = true) : FaceR en e := by
  unfold faceOKR at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨n, hn, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨n, hnx n hn, h1, by rw [ht, h2]⟩)

theorem facesCk_sound {last : List EntR} (hl : ∀ n ∈ last, n ∈ allE) :
    ∀ L : List EntR, (∀ x ∈ L, x ∈ allE) → facesCk last L = true →
      ∀ en ∈ L, (en.t en.ind).isSome ∧ ∀ e, FaceR en e
  | [], _, _ => by simp
  | [en], _, h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1, fun e => faceOKR_sound hl (h.2 e (mem_dirs e))⟩
  | en :: en' :: rest, hsub, h => by
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.1.1, fun e => faceOKR_sound (by simpa using hsub en' (by simp))
        (h.1.2 e (mem_dirs e))⟩
    · exact facesCk_sound hl (en' :: rest) (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
        h.2 x hx

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

/-- **The route face grammar**: every entry has a non-blank receiving face and
every face is blank, receiving, or producing towards a receiving face. -/
theorem faces_all : ∀ en ∈ allE, (en.t en.ind).isSome ∧ ∀ e, FaceR en e := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := h
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  intro en hen
  simp only [allE, List.mem_append, List.mem_singleton] at hen
  rcases hen with ((((hen | hen) | hen) | hen) | hen) | rfl
  · exact facesCk_sound (by simp [headE_mem sLt, headE_mem sH]) eT sT h1 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLt h2 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLf h3 en hen
  · exact facesCk_sound (by simp [headE_mem sLf, headE_mem sH]) eW sW h4 en hen
  · exact facesCk_sound (by simp [luE_mem]) eH sH h5 en hen
  · exact facesCk_sound (by simp) [luE] (by simp [luE_mem]) h6 luE (by simp)

theorem nodup_all : (allE.map inLabR).Nodup := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem inFaceR (en : EntR) (h : (en.t en.ind).isSome = true) :
    en.t en.ind = some (inLabR en) := by
  unfold inLabR
  cases ht : en.t en.ind with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l => rfl

theorem find_allE {L : List EntR} (hnd : (L.map inLabR).Nodup) {en : EntR} (hen : en ∈ L) :
    L.find? (fun x => inLabR x == inLabR en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLabR x = inLabR en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_contra hxe
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg some h.symm) hxe
        · exact h
      exact (List.nodup_cons.mp hnd).1 (hx ▸ List.mem_map_of_mem hen')
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLabR h.symm) hx
        · exact h
      exact ih (List.nodup_cons.mp hnd).2 hen'

/-- **The receiving face of every route entry**: the tagged label it receives
has that tagged entry as its unique receiver, on its receiving face. -/
theorem recvR_in (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    recvR (tagR j p (inLabR en)) = some (relabel (tagR j p) en.t) ∧
      dirR (tagR j p (inLabR en)) = en.ind := by
  simp only [tagR, recvR, dirR, searchR, find_allE nodup_all hen]
  exact ⟨rfl, rfl⟩

theorem face_specR (u : PhysicalTile 3 GR) (hu : u ∈ stockR) (e : Direction 3) (γ : GR)
    (h : u e = some γ) : (recvR γ = some u ∧ e = dirR γ) ∨ e = (dirR γ).opposite := by
  obtain ⟨⟨j, p⟩, -, hc⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  obtain ⟨hin, hface⟩ := faces_all en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨n, hn, he, hl⟩
    · rw [ht] at hb; exact absurd hb (by simp)
    · subst hind
      have hl : l = inLabR en := by rw [inFaceR en hin] at ht; exact (Option.some.inj ht).symm
      subst hl
      obtain ⟨h1, h2⟩ := recvR_in j p en hen
      exact Or.inl ⟨h1, h2.symm⟩
    · rw [ht] at hl
      have hll := Option.some.inj hl
      subst hll
      right
      rw [(recvR_in j p n hn).2]
      exact he

/-- **The receivers of a producing route face** are exactly the next entry. -/
theorem recvR_next (j : Pass) (p : Bool) (en n : EntR) (hn : n ∈ allE)
    (hout : en.t n.ind.opposite = some (inLabR n)) :
    incomingTiles routeSys (relabel (tagR j p) en.t) n.ind.opposite =
      {relabel (tagR j p) n.t} := by
  obtain ⟨h1, h2⟩ := recvR_in j p n hn
  ext w
  rw [mem_incomingTiles, Finset.mem_singleton, show relabel (tagR j p) en.t n.ind.opposite =
    some (tagR j p (inLabR n)) by simp [relabel, hout], bondR_pos_iff, routeSys_tileSet]
  constructor
  · rintro ⟨hw, hf⟩
    rcases face_specR w hw _ _ hf with ⟨hr, -⟩ | h
    · rw [h1] at hr; exact (Option.some.inj hr).symm
    · rw [h2, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨mem_stockR j p n hn, ?_⟩
    rw [Direction.opposite_opposite]
    simp [relabel, inFaceR n (faces_all n hn).1]

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P nbr_P mv_add blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

/-- **A checked block is a good route at every shift** in any system whose
receivers on the route entries are the next entries. -/
theorem block_good (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (Bl : List Pt) (nx : EntR) (s : Pt)
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (hnx : ∃ n ∈ allE, n.t = nx.t ∧ n.ind = nx.ind) :
    ∀ (pred : Pt) (L : List EntR), (∀ x ∈ L, x ∈ allE) → blockCk Bl nx pred L = true →
      GoodRoute S (blk s Bl) (P (pred + s)) (L.map (mvS M s) ++ [mvS M s nx])
  | _, [], _, _ => trivial
  | pred, [en], hsub, h => by
    have hen := hsub en (by simp)
    obtain ⟨n, hn, hnt, hni⟩ := hnx
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩ := h
    have hl : inLabR nx = inLabR n := by simp [inLabR, hnt, hni]
    refine ⟨⟨nx.ind.opposite, ?_, ?_, fun e he => ?_⟩, trivial⟩
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · simp only [mvS]
      rw [← hni, ← hnt]
      exact hout en hen n hn (by rw [hni]; exact hne) (by rw [hni, hlab, hl])
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
  | pred, en :: en' :: rest, hsub, h => by
    have hen := hsub en (by simp)
    have hen' := hsub en' (by simp)
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩, hrest⟩ := h
    refine ⟨⟨en'.ind.opposite, ?_, hout en hen en' hen' hne hlab, fun e he => ?_⟩, ?_⟩
    · simp only [List.map_cons, List.cons_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
    · have := block_good S M Bl nx s hout hblank hnx en.c (en' :: rest)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest
      simpa [mvS] using this

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute GoodRoute.mono GoodRoute.append blk_sub)

variable {L' : Type} [DecidableEq L']

theorem mem_BR {n : ℕ} {c : Pt} (h : c ∈ blockersR n) : P c ∈ BR n :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem glue {S : System 3 L'} {B : Finset (Position 3)} (L : List EntR)
    (f : EntR → PhysicalMove 3 L') (pred : Position 3) (b : PhysicalMove 3 L')
    (C : List (PhysicalMove 3 L')) (c : Pt) (hL : L.getLast?.map EntR.c = some c)
    (h1 : GoodRoute S B pred (L.map f ++ [b]))
    (h2 : ∀ en, L.getLast? = some en → en.c = c → GoodRoute S B (f en).1 (b :: C)) :
    GoodRoute S B pred (L.map f ++ b :: C) := by
  cases hl : L.getLast? with
  | none => rw [hl] at hL; simp at hL
  | some en =>
    have hc : en.c = c := by rw [hl] at hL; simpa using hL
    refine GoodRoute.append _ pred (f en).1 b C h1 (h2 en hl hc) (fun h => ?_) (fun A0 x hx => ?_)
    · have : L = [] := by simpa using h
      subst this; simp at hl
    · have hne : L ≠ [] := by rintro rfl; simp at hl
      rw [← List.dropLast_append_getLast hne, List.map_append, List.map_singleton] at hx
      have := (List.append_inj' hx rfl).2
      simp only [List.cons.injEq, and_true] at this
      rw [← this]
      rw [List.getLast?_eq_some_getLast hne] at hl
      simp only [Option.some.injEq] at hl
      rw [hl]

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

theorem guide_shift (m : ℕ) (hm : 1 ≤ m) : ((-1, 8, 6) : Pt) + sh32 (m : ℤ) = guideC (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem guide_shift' (n : ℕ) (hn : 1 ≤ n) :
    ((31, 8, 6) : Pt) + sh32 ((n : ℤ) - 1) = guideC (n - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  simp only [guideC, sh32, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem pt_shift (a b : Pt) (i j : ℤ) (h1 : a.1 + 32 * i = b.1 + 32 * j) (h2 : a.2 = b.2) :
    a + sh32 i = b + sh32 j := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq] at h2 ⊢
  exact ⟨h1, by rw [h2]⟩

omit [DecidableEq L'] in
theorem mvS_shE {M : PhysicalTile 3 LR → PhysicalTile 3 L'} (en : EntR) (m : ℤ) :
    mvS M (sh32 m) (shE (-32) en) = mvS M (sh32 (m - 1)) en := by
  simp only [mvS, shE]
  congr 2
  apply pt_shift <;> simp; ring

omit [DecidableEq L'] in
theorem segG_succ (lo : Bool → List EntR) (w : List EntR)
    (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n m : ℕ) :
    segG lo w M n (m + 1) =
      (lo (decide (m + 1 = n)) ++ w).map (mvS M (sh32 (m : ℤ))) ++ segG lo w M n m := by
  simp [segG, List.range_succ, List.reverse_append]

omit [DecidableEq L'] in
theorem map_cons_head (g : EntR → PhysicalMove 3 L') (L : List EntR) (hL : L ≠ [])
    (R : List (PhysicalMove 3 L')) : L.map g ++ R = g (headE L) :: (L.tail.map g ++ R) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x L => rfl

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

theorem good_segG : ∀ m, m ≤ n →
    GoodRoute S (BR n) (P ((31, 8, 5) + sh32 ((m : ℤ) - 1)))
      (segG lo w M n m ++ (h ++ [lu]).map (mvS M (sh32 0)))
  | 0, _ => by
    have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
      apply pt_shift <;> simp
    simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
      List.map_append, List.map_singleton, he]
    exact hH
  | m + 1, hm => by
    have ih := good_segG m (by omega)
    have hpred : ((31, 8, 5) : Pt) + sh32 (((m + 1 : ℕ) : ℤ) - 1) = (31, 8, 5) + sh32 (m : ℤ) := by
      apply pt_shift <;> simp
    rw [segG_succ, List.map_append, List.append_assoc, List.append_assoc, hpred,
      map_cons_head _ w nW]
    refine glue (lo _) _ _ _ _ (30, 8, 5) (eLo _) (hLo _ _) ?_
    intro en _ hc
    rw [show (mvS M (sh32 (m : ℤ)) en).1 = P ((30, 8, 5) + sh32 (m : ℤ)) by simp [mvS, hc],
      ← map_cons_head _ w nW]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        Nat.cast_zero, List.map_append]
      rw [map_cons_head _ h nH]
      refine glue w _ _ _ _ (-1, 8, 5) eWl hWl ?_
      intro en' _ hc'
      have := good_segG 0 (by omega)
      simp only [segG, List.range_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
        List.map_append] at this
      rw [map_cons_head _ h nH] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((0 : ℕ) : ℤ) - 1) = (-1, 8, 5) + sh32 0 := by
        apply pt_shift <;> simp
      rw [show (mvS M (sh32 0) en').1 = P ((-1, 8, 5) + sh32 0) by simp [mvS, hc'], ← he]
      exact this
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hf' : decide (m' + 1 = n) = false := by simp; omega
      rw [segG_succ, hf', List.map_append, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)]
      have hW := hWc (m' + 1) (by omega) (by omega)
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hW
      refine glue w _ _ _ _ (-1, 8, 5) eWl hW ?_
      intro en' _ hc'
      have := ih
      rw [segG_succ, hf', List.map_append, List.append_assoc, List.append_assoc,
        map_cons_head _ (lo false) (nLo false)] at this
      have he : ((31, 8, 5) : Pt) + sh32 (((m' + 1 : ℕ) : ℤ) - 1) =
          (-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ) := by
        apply pt_shift <;> simp; ring
      rw [show (mvS M (sh32 ((m' + 1 : ℕ) : ℤ)) en').1 = P ((-1, 8, 5) + sh32 ((m' + 1 : ℕ) : ℤ))
        by simp [mvS, hc'], ← he]
      simpa only [List.append_assoc, List.append_eq] using this

end Generic

/-- Fixed facts about the block ends. -/
theorem ends_facts :
    eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW ≠ [] ∧ eH ≠ [] ∧ eLo true ≠ [] ∧ eLo false ≠ [] := by
  have h : eT.getLast?.map EntR.c = some (31, 8, 5) ∧
    (eLo true).getLast?.map EntR.c = some (30, 8, 5) ∧
    (eLo false).getLast?.map EntR.c = some (30, 8, 5) ∧
    eW.getLast?.map EntR.c = some (-1, 8, 5) ∧
    eW.isEmpty = false ∧ eH.isEmpty = false ∧ (eLo true).isEmpty = false ∧
    (eLo false).isEmpty = false := by decide +kernel
  simp only [List.isEmpty_eq_false_iff] at h
  exact h

theorem block_facts : blockCk [(31, 8, 6)] (headE (eLo true)) (31, 1, 0) eT = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo true) = true ∧
    blockCk [] (headE eW) (31, 8, 5) (eLo false) = true ∧
    blockCk [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (30, 8, 5) eW = true ∧
    blockCk [(-1, 8, 4)] (headE eH) (30, 8, 5) eW = true ∧
    blockCk [] luE (-1, 8, 5) eH = true := by
  have h := routeOK_true
  simp only [routeOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The keyed route is a good route** of any system with the route receivers,
behind the last station's fork, against the guide cells and the head guard. -/
theorem good_routeM (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    GoodRoute S (BR n) (P ((31, 1, 0) + sh32 ((n : ℤ) - 1))) (routeM M n) := by
  obtain ⟨hT, hLt, hLf, hWc, hWl, hH⟩ := block_facts
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  obtain ⟨eTl, eLt, eLf, eWl, nW, nH, nLt, nLf⟩ := ends_facts
  have bg := fun Bl nx s (hnx : ∃ n ∈ allE, n.t = EntR.t nx ∧ n.ind = EntR.ind nx) =>
    block_good S M Bl nx s hout hblank hnx
  have hseg := good_segG S M eLo eW eH luE n
    (fun f s => GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] (headE eW) s ⟨_, headE_mem sW, rfl, rfl⟩ (31, 8, 5) (eLo f)
        (by cases f <;> assumption) (by cases f <;> assumption)))
    (fun m hm1 hmn => by
      have h := bg [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (sh32 (m : ℤ))
        ⟨_, headE_mem sLf, rfl, rfl⟩ (30, 8, 5) eW sW hWc
      rw [mvS_shE] at h
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [guide_shift m hm1]
      exact mem_BR (List.mem_append_left _ (List.mem_map.mpr
          ⟨m - 1, List.mem_range.mpr (by omega), rfl⟩)))
    (GoodRoute.mono (blk_sub (by
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [sh32_zero, add_zero]
      exact mem_BR (by simp [blockersR]))) _ _
      (bg [(-1, 8, 4)] (headE eH) (sh32 0) ⟨_, headE_mem sH, rfl, rfl⟩ (30, 8, 5) eW sW hWl))
    (GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] luE (sh32 0) ⟨_, luE_mem, rfl, rfl⟩ (-1, 8, 5) eH sH hH))
    (fun f => by cases f <;> assumption) eWl nW nH (fun f => by cases f <;> assumption)
    n le_rfl
  have hTg := GoodRoute.mono (blk_sub (B := BR n) (by
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    rw [guide_shift' n hn]
    exact mem_BR (List.mem_append_left _ (List.mem_map.mpr
        ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩)))) _ _
    (bg [(31, 8, 6)] (headE (eLo true)) (sh32 ((n : ℤ) - 1)) ⟨_, headE_mem sLt, rfl, rfl⟩
      (31, 1, 0) eT sT hT)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hd : decide (n' + 1 = n' + 1) = true := by simp
  have hs : sh32 (((n' + 1 : ℕ) : ℤ) - 1) = sh32 (n' : ℤ) := by push_cast; ring_nf
  rw [routeM, segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt]
  rw [hs] at hTg ⊢
  refine glue eT _ _ _ _ (31, 8, 5) eTl hTg ?_
  intro en _ hc
  have := hseg
  rw [segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt] at this
  rw [show (mvS M (sh32 (n' : ℤ)) en).1 = P ((31, 8, 5) + sh32 (n' : ℤ)) by simp [mvS, hc]]
  rw [show (((n' + 1 : ℕ) : ℤ) - 1) = (n' : ℤ) by push_cast; ring] at this
  simpa only [headM, List.append_assoc] using this

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

theorem routeM_fst {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n : ℕ) :
    (routeM M n).map Prod.fst = (cellsR n).map P := by
  simp [routeM, cellsR, segG, headM, cT, cS, cH, mvS, List.map_map, Function.comp_def,
    List.map_flatMap]

theorem geo_nT : cT.Nodup := by decide +kernel

theorem geo_nS : ∀ f, (cS f).Nodup := by decide +kernel

theorem geo_nH : cH.Nodup := by decide +kernel

theorem geo_T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6) := by
  decide +kernel

theorem geo_S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6) := by decide +kernel

theorem geo_H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧
    c ≠ (-1, 8, 4) := by decide +kernel

theorem geo : Geo := ⟨geo_nT, geo_nS, geo_nH, geo_T, geo_S, geo_H⟩

attribute [local irreducible] cT cS cH

theorem shift_eq (a b : Pt) (i j : ℤ) (h : a + sh32 i = b + sh32 j) :
    a.1 + 32 * i = b.1 + 32 * j ∧ a.2 = b.2 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem mem_segC {n m : ℕ} {c : Pt}
    (h : c ∈ (List.range m).reverse.flatMap (fun i => (cS (decide (i + 1 = n))).map
        (· + sh32 (i : ℤ)))) :
    ∃ i, i < m ∧ ∃ c0 ∈ cS (decide (i + 1 = n)), c = c0 + sh32 (i : ℤ) := by
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, c0, hc0, rfl⟩ := h
  exact ⟨i, hi, c0, hc0, rfl⟩

theorem segC_nodup (n : ℕ) : ∀ m, ((List.range m).reverse.flatMap
    (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ)))).Nodup
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons]
    refine List.Nodup.append ((geo.nS _).map (add_left_injective _)) (segC_nodup n m) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (geo.S _ c hc).1
    have g0 := (geo.S _ c0 hc0).1
    have hi' : (i : ℤ) + 1 ≤ m := by exact_mod_cast hi
    have hc1 : c.1 ≤ 0 := by push_cast at h1; omega
    have hc01 : 31 ≤ c0.1 := by push_cast at h1; omega
    exact g0.2.2.2.1 hc01 (h2 ▸ g.2.2.1 hc1)

/-- **The route cells are distinct.** -/
theorem cellsR_nodup (n : ℕ) (hn : 1 ≤ n) : (cellsR n).Nodup := by
  have G := geo
  refine List.Nodup.append (G.nT.map (add_left_injective _)) ?_ ?_
  · refine List.Nodup.append (segC_nodup n n) (G.nH.map (add_left_injective _)) ?_
    intro a ha hb
    obtain ⟨i, hi, c0, hc0, rfl⟩ := mem_segC ha
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (G.H c hc)
    have g0 := (G.S _ c0 hc0).1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Nat.cast_zero, mul_zero, add_zero] at h1
      have : c = c0 := Prod.ext (by omega) h2
      exact g.2.1 _ (this ▸ hc0)
    · have : (1 : ℤ) ≤ i := by exact_mod_cast hi0
      omega
  · intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    have g := G.T c hc
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
      obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
      have g0 := (G.S _ c0 hc0).1
      have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
      by_cases hin : i + 1 = n
      · subst hin
        simp only [decide_true] at hc0
        have : c = c0 := Prod.ext (by push_cast at h1; omega) h2
        exact g.2.1 (this ▸ hc0)
      · have hi2 : (i : ℤ) + 2 ≤ n := by have := Nat.lt_of_le_of_ne hi hin; omega
        omega
    · obtain ⟨c0, hc0, he⟩ := List.mem_map.mp hb
      obtain ⟨h1, -⟩ := shift_eq _ _ _ _ he
      have g0 := G.H c0 hc0
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      omega

/-- **The route cells are off the blockers and the predecessor.** -/
theorem cellsR_off (n : ℕ) (hn : 1 ≤ n) :
    ∀ c ∈ cellsR n, c ∉ blockersR n ∧ c ≠ predR n := by
  have G := geo
  intro r hr
  have hgu : ∀ (c0 : Pt) (s : ℤ) (i : ℕ), c0 + sh32 s = guideC i → c0.1 + 32 * s = 32 * i + 31 ∧
      c0.2 = (8, 6) := by
    intro c0 s i he
    have := shift_eq c0 (31, 8, 6) s i (by rw [he]; simp [guideC, sh32]; ring)
    exact ⟨by simpa [add_comm] using this.1, this.2⟩
  simp only [blockersR, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    not_or, not_exists, not_and, predR]
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨x1, x2, y2⟩, -, hne⟩ := G.T c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, h2⟩ := hgu c _ i he.symm
      have : c = (31, 8, 6) := Prod.ext (by push_cast at h1 ⊢; omega) h2
      exact hne this
    · have := shift_eq c (-1, 8, 4) _ 0 (by rw [he]; simp [sh32])
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      push_cast at *; omega
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, c, hc, rfl⟩ := mem_segC hr
    obtain ⟨⟨x1, x2, xl, xh, y8⟩, hne⟩ := G.S _ c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, h2⟩ := hgu c _ i he.symm
      by_cases hij : (i : ℤ) = j
      · exact hne (Prod.ext (by omega) h2)
      · have : c.1 ≤ 0 := by omega
        rw [xl this] at h2; simp at h2
    · have hs := shift_eq c (-1, 8, 4) _ 0 (by rw [he]; simp [sh32])
      have hj0 : (0 : ℤ) ≤ j := by positivity
      have hx : c.1 ≤ 0 := by simp at hs; omega
      have h2 := hs.2
      rw [xl hx] at h2; simp at h2
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨x1, x2, y8⟩, -, hne⟩ := G.H c hc
    refine ⟨⟨fun i _ he => ?_, fun he => ?_⟩, fun he => ?_⟩
    · obtain ⟨h1, -⟩ := hgu c _ i he.symm
      have : (0 : ℤ) ≤ i := by positivity
      simp at h1; omega
    · exact hne (by simpa [sh32_zero] using he)
    · have h2 := (shift_eq _ _ _ _ he).2
      have : c.2.1 = 1 := congrArg Prod.fst h2
      omega

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective routeOK_of_good)

variable {L' : Type} [DecidableEq L']

/-- **A good keyed route is a checked route** (`RouteOK` for the canonical
index), in any system with the route receivers. -/
theorem routeOK_route (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ allE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ allE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    RouteOK S (canonicalIndex S.tileSet) (occR n) (routeM M n) := by
  refine routeOK_of_good _ _ _ (good_routeM S M hout hblank n hn)
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Finset.subset_union_left ?_ ?_
  · rw [routeM_fst]; exact (cellsR_nodup n hn).map P_injective
  · intro m hm hocc
    have hm' : m.1 ∈ (routeM M n).map Prod.fst := List.mem_map_of_mem hm
    rw [routeM_fst] at hm'
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm'
    rw [← hce] at hocc
    obtain ⟨h1, h2⟩ := cellsR_off n hn c hc
    rcases Finset.mem_union.mp hocc with h | h
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact h1 (P_injective he ▸ hc')
    · exact h2 (P_injective (Finset.mem_singleton.mp h))

/-- **Non-vacuity**: the route reference system obeys its own law. -/
theorem routeLaw_ref : RouteLaw id routeSys := ⟨rfl, fun _ _ _ _ _ _ => by simp⟩

/-- **The checked keyed route in `U`**, over any number `n ≥ 1` of stations. -/
theorem routeOK_routeJ {F : PhysicalTile 3 GR → PhysicalTile 3 L'} {U : System 3 L'}
    (hR : RouteLaw F U) (j : Pass) (p : Bool) (n : ℕ) (hn : 1 ≤ n) :
    RouteOK U (canonicalIndex U.tileSet) (occR n)
      (routeM (fun t => F (relabel (tagR j p) t)) n) :=
  routeOK_route U _
    (fun en hen n' hn' hne hlab => by
      rw [hR.recv j p en hen _ hne, recvR_next j p en n' hn' hlab, Finset.image_singleton])
    (fun en hen e he hb => by
      rw [hR.recv j p en hen e he, recvR_blank _ _ (by simp [relabel, hb]), Finset.image_empty])
    n hn

/-- The route in the reference system itself. -/
theorem routeOK_routeRef (j : Pass) (p : Bool) (n : ℕ) (hn : 1 ≤ n) :
    RouteOK routeSys (canonicalIndex routeSys.tileSet) (occR n)
      (routeM (fun t => relabel (tagR j p) t) n) :=
  routeOK_routeJ routeLaw_ref j p n hn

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

theorem routeM_split (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) :
    routeM M n = routeBody M n ++ [mvS M (sh32 0) luE] := by
  simp [routeM, routeBody, headM, List.map_append, List.append_assoc]

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

theorem headE_eT : (headE eT).c = (31, 2, 0) := by decide

theorem eT_ne : eT ≠ [] := by
  have h : eT.isEmpty = false := by decide
  simpa using h

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

/-- Digit prefixes followed by non-digit delimiters split uniquely. -/
theorem split_delim : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, a.isDigit = true) → (∀ a ∈ y, a.isDigit = true) →
    c.isDigit = false → c'.isDigit = false →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      have hb := hy b (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [h.1] at hc
        simp [hc] at hb
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      have ha := hx a (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [← h.1] at hc'
        simp [hc'] at ha
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_delim (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := String.toList_inj.mp (by simpa using h)
  simpa using h'

@[simp] theorem toDigits_eq_iff (i j : ℕ) : Nat.toDigits 10 i = Nat.toDigits 10 j ↔ i = j :=
  ⟨toDigits_inj, fun h => h ▸ rfl⟩

/-- **Numerals followed by delimiters** (`simp` form). -/
@[simp] theorem toDigits_append_cons (i j : ℕ) (c c' : Char) (r r' : List Char)
    (hc : c.isDigit = false) (hc' : c'.isDigit = false) :
    Nat.toDigits 10 i ++ c :: r = Nat.toDigits 10 j ++ c' :: r' ↔ i = j ∧ c = c' ∧ r = r' := by
  rw [split_delim (digits_isDigit i) (digits_isDigit j) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩; exact ⟨toDigits_inj h, h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

/-- **The last comma before a trailing numeral and `]` splits uniquely.** -/
theorem rsplit_comma {x y : List Char} (i j : ℕ)
    (h : x ++ ',' :: (Nat.toDigits 10 i ++ [']']) = y ++ ',' :: (Nat.toDigits 10 j ++ [']'])) :
    x = y ∧ i = j := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.singleton_append, List.cons_append] at hr
  simp only [List.cons.injEq, true_and] at hr
  have hd : ∀ i : ℕ, ∀ a ∈ (Nat.toDigits 10 i).reverse, a.isDigit = true :=
    fun i a ha => digits_isDigit i a (List.mem_reverse.mp ha)
  have := (split_delim (r := x.reverse) (r' := y.reverse) (c := ',') (c' := ',') (hd i) (hd j)
      (by decide) (by decide)).mp
    (by simpa [List.append_assoc] using hr)
  refine ⟨List.reverse_injective this.2.2, toDigits_inj (List.reverse_injective this.1)⟩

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

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

/-- **The TDN key names are injective.** -/
@[simp] theorem keyName_toList_inj (j j' : Pass) :
    (keyName j).toList = (keyName j').toList ↔ j = j' := by
  constructor
  · intro h
    unfold keyName at h
    split_ifs at h with h1 h2 h2
    · simp at h
      exact Fin.ext (by omega)
    · simp at h
    · simp at h
    · exact Fin.ext (by omega)
  · rintro rfl; rfl

/-- **Separation by literal heads.**  If a list of literal tags is pairwise prefix-incomparable,
two tagged lists that agree are headed by the same tag. -/
theorem sep_of_pairwise {tags : List (List Char)}
    (hpw : tags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a)
    {i j : ℕ} (hi : i < tags.length) (hj : j < tags.length) {r r' : List Char}
    (h : tags[i] ++ r = tags[j] ++ r') : i = j := by
  by_cases hne : i = j
  · exact hne
  exfalso
  have h1 : tags[i] <+: tags[j] ++ r' := h ▸ List.prefix_append _ _
  have h2 : tags[j] <+: tags[j] ++ r' := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).1 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).2 h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).2 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).1 h3

/-- The twelve heads are pairwise incomparable (66 literal prefix checks). -/
theorem tagsT_pairwise : tagsT.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeT_lt {l : LR} (hl : Shallow l) : codeT l < tagsT.length := by
  cases l <;> first | exact absurd hl id | (dsimp only [codeT, tagsT]; decide)

/-- **Every shallow TDN spelling starts with the head of its constructor.** -/
theorem spellT_tag (j : Pass) (p : Bool) (l : LR) (hl : Shallow l) :
    ∃ r, (spellT j p l).toList = tagsT[codeT l]'(codeT_lt hl) ++ r := by
  cases l <;> first
    | exact absurd hl id
    | (dsimp only [spellT, tagsT, codeT, Tile.Construction.Passes.Tdn.Core.resetStart,
        Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
        Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
        Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
        Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
        Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
        Tile.Construction.Passes.Tdn.Route.keyed, Tile.Construction.Passes.Tdn.Core.shearSpelling,
        Tile.Construction.Passes.Tdn.Core.nextLaunch, Tile.Construction.Passes.Tdn.Core.lo,
        Tile.Construction.Passes.Tdn.Core.q6serLaunch, Tile.Construction.Passes.Tdn.Core.northBase,
        intercalate1, intercalate2, intercalate3, intercalate4]
       (try split) <;> simp <;> exact ⟨_, rfl⟩)

/-- **Equal shallow spellings come from the same constructor.** -/
theorem codeT_eq {j j' : Pass} {p p' : Bool} {l l' : LR} (hl : Shallow l) (hl' : Shallow l')
    (h : (spellT j p l).toList = (spellT j' p' l').toList) : codeT l = codeT l' := by
  obtain ⟨r, hr⟩ := spellT_tag j p l hl
  obtain ⟨r', hr'⟩ := spellT_tag j' p' l' hl'
  exact sep_of_pairwise tagsT_pairwise (codeT_lt hl) (codeT_lt hl') (hr ▸ hr' ▸ h)

theorem shallow_of_notShear {l : LR} (hl : NotShear l) : Shallow l := by
  cases l <;> first | exact absurd hl id | trivial

/-- The parity letter separates (no case split on the parities in the spelling lemmas). -/
theorem parityName_toList_append_inj (p p' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Tdn.Core.parityName p).toList ++ r =
      (Tile.Construction.Passes.Tdn.Core.parityName p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> dsimp only [Tile.Construction.Passes.Tdn.Core.parityName] <;> simp

/-- The lower-phase word separates. -/
theorem phaseWord_toList_append_inj (f f' : Bool) (r r' : List Char) :
    (if f then "first" else "middle").toList ++ r =
      (if f' then "first" else "middle").toList ++ r' ↔ f = f' ∧ r = r' := by
  cases f <;> cases f' <;> simp

/-- **The gate launch spelling is injective in `(j, p)`**: `lo (j+1) (!p) 3` for `j < 11`,
`q6serLaunch (!p)` for the last pass; the parity letter and the numeral `j + 2` separate,
and `TDN.` against `Q6SER.` separates the two shapes. -/
theorem nextLaunch_toList_inj (j j' : Pass) (p p' : Bool)
    (h : (Tile.Construction.Passes.Tdn.Core.nextLaunch j p).toList =
      (Tile.Construction.Passes.Tdn.Core.nextLaunch j' p').toList) : j = j' ∧ p = p' := by
  cases p <;> cases p' <;>
  dsimp only [Tile.Construction.Passes.Tdn.Core.nextLaunch, Tile.Construction.Passes.Tdn.Core.lo,
    Tile.Construction.Passes.Tdn.Core.q6serLaunch, Tile.Construction.Passes.Tdn.Core.northBase,
    Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
    Tile.Construction.Passes.Tdn.Core.parityName] at h <;>
  by_cases hj : j.val < 11 <;> by_cases hj' : j'.val < 11 <;>
  simp only [hj, hj', dite_true, dite_false] at h <;>
  simp (disch := decide) at h ⊢ <;> exact Fin.ext (by omega)

/-- **Injectivity of the base TDN route spelling.** -/
theorem spellT_inj_base (j j' : Pass) (p p' : Bool) (l l' : LR) (hl : NotShear l)
    (hl' : NotShear l')
    (h : (spellT j p l).toList = (spellT j' p' l').toList) : j = j' ∧ p = p' ∧ l = l' := by
  have hc := codeT_eq (shallow_of_notShear hl) (shallow_of_notShear hl') h
  rcases l with _ | i | _ | f | ⟨f, i⟩ | _ | i | _ | _ | i | _ | ⟨l, kk⟩ | _ <;>
  rcases l' with _ | i' | _ | f' | ⟨f', i'⟩ | _ | i' | _ | _ | i' | _ | ⟨l', kk'⟩ | _
  case launch.launch =>
    have hjp := nextLaunch_toList_inj j j' p p' h
    exact ⟨hjp.1, hjp.2, rfl⟩
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeT] at hc; omega)
    | ((dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.resetStart,
         Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
         Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
         Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
         Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
         Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
         Tile.Construction.Passes.Tdn.Route.keyed,
         intercalate1, intercalate2, intercalate3, intercalate4] at h) <;>
       simp (disch := decide) [parityName_toList_append_inj, phaseWord_toList_append_inj] at h ⊢ <;>
       first
         | exact h
         | exact ⟨h.2, h.1⟩
         | exact ⟨h.2.2, h.1, h.2.1⟩
         | simp_all)

/-- **Injectivity of the TDN route spelling on shallow labels.** -/
theorem spellT_inj (j j' : Pass) (p p' : Bool) (l l' : LR) (hl : Shallow l)
    (hl' : Shallow l') (h : spellT j p l = spellT j' p' l') : j = j' ∧ p = p' ∧ l = l' := by
  have h' := congrArg String.toList h
  have hc := codeT_eq hl hl' h'
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨a, i⟩ | _ <;>
  rcases l' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨b, k⟩ | _
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeT] at hc; omega)
    | exact spellT_inj_base j j' p p' _ _ trivial trivial h'
    | (have hs : (spellT j p a).toList ++ ',' :: (Nat.toDigits 10 i ++ [']']) =
          (spellT j' p' b).toList ++ ',' :: (Nat.toDigits 10 k ++ [']']) := by
          (dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.shearSpelling] at h' ⊢; simpa [] using h')
       obtain ⟨hab, rfl⟩ := rsplit_comma i k hs
       obtain ⟨rfl, rfl, rfl⟩ := spellT_inj_base j j' p p' a b hl hl' hab
       exact ⟨rfl, rfl, rfl⟩)

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph Tile.Construction.Orientation.SelectOccurrence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

/-- **A bond between two oriented tiles off the first input face is on the second input face.** -/
theorem pair {R : String → Direction 3 → Prop} (hR : Functional R) {T U : PhysicalTile 3 String}
    {i i' : Direction 3} (hT : OrientedBy R T i) (hU : OrientedBy R U i') (e : Direction 3)
    (L : String) (h1 : T e = some L) (h2 : U e.opposite = some L) (he : e ≠ i) :
    e.opposite = i' := by
  by_contra hne
  have r1 := hT.2 e L h1 he
  have r2 := hU.2 e.opposite L h2 hne
  rw [Direction.opposite_opposite] at r2
  exact Direction.opposite_ne_self e (hR _ _ _ r1 r2)

end Tile.Construction.Family.FOrientCore



end

-- source: Tile.Construction.Passes.Tdn.RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR inFaceR faces_all nodup_all spellT roleTileL)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem inLabR_inj {en en' : EntR} (hen : en ∈ allE) (hen' : en' ∈ allE)
    (h : inLabR en = inLabR en') : en = en' :=
  List.inj_on_of_nodup_map nodup_all hen hen' h

theorem recvTR_functional : Functional RecvTR := by
  rintro L d d' ⟨j, p, en, hen, rfl, rfl⟩ ⟨j', p', en', hen', he, rfl⟩
  obtain ⟨-, -, hl⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.spellT_inj j j' p p' _ _
      (inLab_shallow en hen)
    (inLab_shallow en' hen') he.symm
  rw [inLabR_inj hen hen' hl]

/-- **Every TDN route entry tile is oriented on its receiving face.** -/
theorem route_oriented (j : Pass) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    OrientedBy RecvTR (rTile j p en) en.ind := by
  obtain ⟨hin, hface⟩ := faces_all en hen
  constructor
  · intro L h
    change (en.t en.ind).map (spellT j p) = some L at h
    rw [inFaceR en hin, Option.map_some, Option.some.injEq] at h
    exact ⟨j, p, en, hen, h, rfl⟩
  · intro e L h he
    change (en.t e).map (spellT j p) = some L at h
    rcases hface e with hb | hind | ⟨n, hn, he', hl⟩
    · rw [hb] at h; cases h
    · exact absurd hind he
    · rw [hl, Option.map_some, Option.some.injEq] at h
      refine ⟨j, p, n, hn, h, ?_⟩
      rw [he', Direction.opposite_opposite]

end Tile.Construction.Passes.Tdn.RouteOrient



end

-- source: Tile.Construction.Passes.Tdm.RouteRef
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tailForkTileR westTileR middleForkTileR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR inFaceR faces_all roleTileU roleTileL baseTileL bridgeRoleL tailTileL lowerTileL headTileL clearAndSetL tile2R crossedL)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Family.FOrientCore (OrientedBy)

/-- **Every TDM route entry tile is oriented on its receiving face.** -/
theorem route_oriented (j : Pass) (μ : Mode) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    OrientedBy RecvTMR (rTileM j μ p en) en.ind := by
  obtain ⟨hin, hface⟩ := faces_all en hen
  constructor
  · intro L h
    change (en.t en.ind).map (spellTM j μ p) = some L at h
    rw [inFaceR en hin, Option.map_some, Option.some.injEq] at h
    exact ⟨j, μ, p, en, hen, h, rfl⟩
  · intro e L h he
    change (en.t e).map (spellTM j μ p) = some L at h
    rcases hface e with hb | hind | ⟨n, hn, he', hl⟩
    · rw [hb] at h; cases h
    · exact absurd hind he
    · rw [hl, Option.map_some, Option.some.injEq] at h
      refine ⟨j, μ, p, n, hn, h, ?_⟩
      rw [he', Direction.opposite_opposite]

end Tile.Construction.Passes.Tdm.RouteRef



end

-- source: Tile.Construction.Passes.Tdm.RouteDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Tdn.RouteOrient (inLab_shallow inLabR_inj)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow rsplit_comma)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT codeT_lt tagsT_pairwise sep_of_pairwise shallow_of_notShear)

open Tile.Construction.Family.FOrientCore (Functional)

theorem recvTMR_functional : Functional RecvTMR := by
  rintro L d d'
    ⟨j, μ, p, en, hen, rfl, rfl⟩
    ⟨j', μ', p', en', hen', he, rfl⟩
  have hl := spellTM_inj j j' μ μ' p p' _ _
    (inLab_shallow en hen) (inLab_shallow en' hen') he.symm
  rw [inLabR_inj hen hen' hl]

end Tile.Construction.Passes.Tdm.RouteDir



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

theorem plainTile_eq (j : Fin 4) (t : PhysicalTile 3 String) :
    plainTile j t = Tile.Construction.Frames.Frozen.tile j t :=
  Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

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

open Tile.Construction.Family.OwnedSource (SL occAtG)

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

end Tile.Construction.Prefix.StationRoute



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

end Receiver

end

end Tile.Construction.Select.InteriorLift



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

end

end Tile.Construction.Passes.Delay.StationParents



end

-- source: Tile.Construction.Passes.Tdm.TdnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

noncomputable section

/-- Pointwise tile spelling commutes with the whole structural return
grammar, including its original reversed segment order. -/
theorem routeM_map {L : Type} [DecidableEq L] {K : Type} [DecidableEq K]
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 L) (g : L → K)
        (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map (relabelMove g)=
      Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel g (M t)) n := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeM,Tile.Construction.Passes.Tdn.RouteJ.headM,
      Tile.Construction.Passes.Tdn.RouteJ.segG,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def,
        Tile.Construction.Passes.Tdn.RouteJ.mvS,relabelMove]
  rfl

/-- The complete emitted shared return body has positive bonds under any
original source spelling. Only the reference next-pass LU is discarded. -/
theorem routeBody_chain (g : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) (n : Nat)
    (hn : 1 ≤ n) :
    BondChain (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile g) n) := by
  let tag := Tile.Construction.Passes.Tdn.RouteJ.tagR (0 : Tile.Construction.Passes.Tdn.Core.Pass)
      false
  let spell : Tile.Construction.Passes.Tdn.RouteJ.GR → String := fun x => g x.2.2
  have hr := Tile.Construction.Passes.Tdn.RouteJ.routeOK_routeRef
      (0 : Tile.Construction.Passes.Tdn.Core.Pass) false n hn
  have hc := Tile.Construction.Passes.Delay.StationParents.routeOK_bondChain
      Tile.Construction.Passes.Tdn.RouteJ.routeSys
    (canonicalIndex Tile.Construction.Passes.Tdn.RouteJ.routeSys.tileSet)
    (canonicalIndex_checkB Tile.Construction.Passes.Tdn.RouteJ.routeSys.tileSet)
    (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell) _ _ hr
  have hm :
      ((Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
        (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell).apply)=
      Tile.Construction.Passes.Tdn.RouteJ.routeM (GlueLift.liftTile g) n := by
    change (Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
        (relabelMove spell)=_
    rw [routeM_map]
    apply congrArg (fun M => Tile.Construction.Passes.Tdn.RouteJ.routeM M n)
    funext t
    rw [relabel_relabel]
    rfl
  change BondChain ((Tile.Construction.Passes.Tdn.RouteJ.routeM (fun t => relabel tag t) n).map
    (MoveMap.relabel (G := Tile.Construction.Passes.Tdn.RouteJ.routeSys.glue) spell).apply) at hc
  rw [hm,Tile.Construction.Passes.Tdn.RouteJ.routeM_split] at hc
  exact BondChain.of_append_left _ _ hc

/-- The original return body starts at the reset-tail entry, with its
complete spelled tile; the remaining route stays opaque. -/
theorem routeBody_head (g : Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String) (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile g) n).head?=
      some (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,2,
          0)+Tile.Construction.Passes.Tdn.RouteJ.sh32 ((n:ℤ)-1)),
        GlueLift.liftTile g (Tile.Construction.Passes.Tdn.RouteJ.headE
            Tile.Construction.Passes.Tdn.RouteJ.eT).t) := by
  unfold Tile.Construction.Passes.Tdn.RouteJ.routeBody
  rw [Tile.Construction.Passes.Tdn.RouteJ.map_cons_head _ _
      Tile.Construction.Passes.Tdn.RouteJ.eT_ne]
  simp only [List.head?_cons,Tile.Construction.Passes.Tdn.RouteJ.mvS,
      Tile.Construction.Passes.Tdn.RouteJ.headE_eT]

/-- The actual TDN return, retaining its final gate even on pass eleven. -/
theorem tdn_route_chain (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (n : Nat)
    (hn : 1 ≤ n) :
    BondChain (Tile.Construction.Passes.Tdn.RouteJ.routeBody
        (GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT j p)) n) :=
  routeBody_chain _ n hn

/-- The actual TDM return uses its original mode and parity spelling. -/
theorem tdm_route_chain (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) (n : Nat)
    (hn : 1 ≤ n) :
    BondChain (Tile.Construction.Passes.Tdn.RouteJ.routeBody
      (GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p)) n) :=
  routeBody_chain _ n hn

end

end Tile.Construction.Passes.Tdm.TdnParents



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

end Tile.Construction.Return.KeyedReturnContact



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

/-- A positive native bond keeps its complete tiles under the installed
outer renderer and the native frame. -/
theorem native_bond_link (f : NativeFrame) {a b : Tile.Construction.Passes.Lift.PaintChain.SMove}
    (h : Tile.Construction.Passes.Lift.PaintChain.Bonds a b) :
    SLink (f.place a.1,plainTile f.turn a.2) (f.place b.1,plainTile f.turn b.2) := by
  obtain ⟨e,hpos,hbond⟩ := h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (a.2 e) (b.2 e.opposite) at hbond
  obtain ⟨l,ha,hb,-⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hbond
  rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,
      Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
  refine Tile.Construction.Intake.DeliveryLinks.frame_sLink f a.1 b.1 a.2 b.2 e.opposite ?_ l hb ?_
  · rw [←hpos]
    exact nbr_nbr_opposite _ _
  · rw [Direction.opposite_opposite]
    exact ha

/-- An original whole-pass native chain becomes a serial list of the exact
placed, fully rendered source moves. -/
theorem native_chain_serial (f : NativeFrame) (l :
    List Tile.Construction.Passes.Lift.PaintChain.SMove)
    (h : Tile.Construction.Passes.Lift.PaintChain.BondChain l) :
    Serial (placed f (l.map fun m => (m.1,plainTile f.turn m.2))) := by
  intro i hi
  simp only [placed,List.length_map] at hi
  simp only [placed,List.getElem_map]
  exact native_bond_link f (Tile.Construction.Passes.Lift.PaintChain.bondChain_index l h i hi)

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

end Travel

/-- The complete emitted TDN route body remains serial, including its
final gate; the reference next-pass LU is not emitted. -/
theorem tdnRoute_serial (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (f : NativeFrame) (hL : 1 ≤ w.bits.length) :
    Serial (placed f ((SourcePiece.tdnRoute w j p).moves f.turn)) := by
  exact native_chain_serial f _ (Tile.Construction.Passes.Tdm.TdnParents.tdn_route_chain j p
      w.bits.length hL)

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

end

end Tile.Construction.Arm.Parents



end

-- source: Tile.Construction.Select.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin columnOrigin EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An earlier occurrence's cell is not the cell of a later birth. -/
theorem not_earlier_cell (c g : history.NonseedOccurrence) (hg : history.rank g < history.rank c)
    (h : (history.placement g).position = (history.placement c).position) : False := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hv : past.state.1 (history.placement c).position = none := hatt.2.1
  have hpl := Tile.Construction.Tower.BlockedOccupied.placed_present hg past
  rw [h, hv] at hpl
  cases hpl

variable {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Select.ReturnRegistration



end

-- source: Tile.Construction.Passes.Out.OutgoingPassWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The framed position of a registered writer is its literal indexed source move. -/
theorem writer_position (w : Occurrence) (piece : SourcePiece) (frame : NativeFrame)
    (index : Fin (piece.moves frame.turn).length)
    (hs : w.source = piece) (hf : w.frame = frame) (hi : w.index.val = index.val) :
    w.position = frame.place ((piece.moves frame.turn).get index).1 := by
  unfold Occurrence.position Occurrence.localMove
  subst hs hf
  simp only [hi, List.get_eq_getElem]

end Tile.Construction.Passes.Out.OutgoingPassWriters



end

-- source: Tile.Construction.Passes.Tdm.RouteRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp ym)

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow rsplit_comma)

namespace ActualInput

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT beforeBridgeT afterBridgeT shearGoT shearMovesT)

open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain (GoodLabel TileGood YNoLaunch AllGood RawGood)

end ActualInput

/-- The source constructor calls precisely the already checked TDM spelling. -/
theorem source_spell (j : Pass) (mu p : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mu p=spellTM j mu p := by
  funext l
  induction l with
  | shear l k ih =>
    simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell,spellTM,ih]
  | _ => rfl

/-- Full emitted route tiles retain their original source entry. The
prospective LU in the reference route is absent from this statement. -/
theorem body_entry {L : Type} [DecidableEq L]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L) (n : Nat)
    (move : PhysicalMove 3 L) (member : move ∈ Tile.Construction.Passes.Tdn.RouteJ.routeBody M n) :
    ∃ en ∈ actualE,move.2=M en.t := by
  have tail : ∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eT,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have lo : ∀ b,∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo b,x ∈ actualE := by
    intro b x hx
    cases b <;> simp only [actualE,List.mem_append]
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have west : ∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eW,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inl (Or.inr hx)
  have head : ∀ x ∈ Tile.Construction.Passes.Tdn.RouteJ.eH,x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]; exact Or.inr hx
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody,Tile.Construction.Passes.Tdn.RouteJ.segG,
      List.mem_append,
    List.mem_map,List.mem_flatMap] at member
  rcases member with ⟨en,hen,rfl⟩ | ⟨i,hi,⟨en,hen,rfl⟩⟩ | ⟨en,hen,rfl⟩
  · exact ⟨en,tail en hen,rfl⟩
  · refine ⟨en,?_,rfl⟩
    rcases hen with lower | we
    · exact lo _ en lower
    · exact west en we
  · exact ⟨en,head en hen,rfl⟩

/-- Rendering changes tile payloads only; segment order and all positions
are the original symbolic routeBody, including arbitrary station count. -/
theorem body_map {L K : Type} [DecidableEq L] [DecidableEq K]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L)
    (F : PhysicalTile 3 L → PhysicalTile 3 K) (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody M n).map (fun m => (m.1,F m.2))=
      Tile.Construction.Passes.Tdn.RouteJ.routeBody (fun t => F (M t)) n := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody,Tile.Construction.Passes.Tdn.RouteJ.segG,
      List.map_append,
    List.map_flatMap,List.map_map]
  rfl

open Tile.Construction.Passes.Out.OutgoingSource

/-- The existing reference route supplies geometry and masks only; its
receiver law is not used as a claim about the installed whole inventory. -/
theorem reference_good (n : Nat) (positive : 1≤n) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute Tile.Construction.Passes.Tdn.RouteJ.routeSys
        (Tile.Construction.Passes.Tdn.RouteJ.BR n)
      (Tile.Construction.Passes.Out.BtermLiftJ.P ((31,1,0)+Tile.Construction.Passes.Tdn.RouteJ.sh32
          ((n : Int)-1)))
      (Tile.Construction.Passes.Tdn.RouteJ.routeM (Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Tdn.RouteJ.tagR 0 false)) n) := by
  apply Tile.Construction.Passes.Tdn.RouteJ.good_routeM
  · intro en hen next hnext different face
    exact Tile.Construction.Passes.Tdn.RouteJ.recvR_next 0 false en next hnext face
  · intro en hen e different blank
    exact Tile.Construction.Passes.Tdn.RouteJ.recvR_blank _ _
        (by simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,blank,Option.map_none])
  · exact positive

/-- Extract the actual next step of an existing checked route at any
ordinal. This is structural list recursion, with no length enumeration. -/
theorem good_at {L : Type} [DecidableEq L] (S : Tile.ATAM.System 3 L)
    (B : Finset (Position 3)) (pred : Position 3) (xs : List (PhysicalMove 3 L))
    (good : Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute S B pred xs)
    (i : Nat) (a b : PhysicalMove 3 L)
    (current : xs[i]?=some a) (next : xs[i+1]?=some b) :
    Tile.Construction.Passes.Out.BtermLiftJ.GoodStep S B (previous pred xs i) a b := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases rest with
    | nil =>
      have bound := (List.getElem?_eq_some_iff.mp next).1
      simp only [List.length_cons,List.length_nil] at bound
      omega
    | cons second rest =>
      change Tile.Construction.Passes.Out.BtermLiftJ.GoodStep S B pred first second ∧
        Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute S B first.1 (second::rest) at good
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        simp only [Nat.zero_add,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.some.injEq] at next
        subst a; subst b
        exact good.1
      | succ i =>
        have same : previous pred (first::second::rest) (i+1)=
            previous first.1 (second::rest) i := by
          cases i with
          | zero => rfl
          | succ k =>
            have bound : k < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        rw [same]
        exact ih first.1 good.2 i current next

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Adjacent original bonds and source position uniqueness propagate the
assigned input from the source head. No inventory receiver law is assumed. -/
theorem chain_inputs (R : String → Direction 3 → Prop)
    (functional : Tile.Construction.Family.FOrientCore.Functional R)
    (xs : List Tile.Construction.Passes.Lift.PaintChain.SMove) (pred : Position 3)
    (unique : (pred::xs.map Prod.fst).Nodup)
        (chain : Tile.Construction.Passes.Lift.PaintChain.BondChain xs)
    (support : ∀ m ∈ xs,∃ d,Tile.Construction.Family.FOrientCore.OrientedBy R m.2 d)
    (base : ∀ m,xs.head?=some m → ∀ d,Tile.Construction.Family.FOrientCore.OrientedBy R m.2 d →
        nbr m.1 d=pred)
    (i : Nat) (a : Tile.Construction.Passes.Lift.PaintChain.SMove) (current : xs[i]?=some a)
    (d : Direction 3) (orientation : Tile.Construction.Family.FOrientCore.OrientedBy R a.2 d) :
    nbr a.1 d=previous pred xs i := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at current
      subst a
      exact base first rfl d orientation
    | succ i =>
      cases rest with
      | nil => simp at current
      | cons second rest =>
        obtain ⟨input,oriented⟩ := support first (List.mem_cons_self)
        obtain ⟨out,edge,positive⟩ := chain.1
        have off : out ≠ input := by
          intro same
          have backward : second.1=pred := edge.symm.trans (same ▸ base first rfl input oriented)
          apply (List.nodup_cons.mp unique).1
          exact List.mem_map.mpr ⟨second,by simp,backward⟩
        obtain ⟨label,face,face',restPositive⟩ :=
          (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue _ _).mp positive
        have nextBase : ∀ m,(second::rest).head?=some m → ∀ e,
            Tile.Construction.Family.FOrientCore.OrientedBy R m.2 e → nbr m.1 e=first.1 := by
          intro m hm e he
          simp only [List.head?_cons,Option.some.injEq] at hm
          subst m
          have backward := Tile.Construction.Family.FOrientCore.pair functional oriented he out
              label face face' off
          rw [←edge,←backward]
          exact nbr_nbr_opposite _ _
        have same : previous pred (first::second::rest) (i+1)=
            previous first.1 (second::rest) i := by
          cases i with
          | zero => rfl
          | succ k =>
            have bound : k < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        rw [same]
        exact ih first.1 (List.nodup_cons.mp unique).2 chain.2
          (fun m hm => support m (List.mem_cons_of_mem _ hm)) nextBase i current

/-- The original producer is outside the entire checked route, including
its appended reference LU; restriction to the emitted body retains it. -/
theorem body_unique (j : Pass) (mu p : Bool) (n : Nat) (positive : 1≤n) :
    (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellTM j mu p)) n).map
          Prod.fst).Nodup := by
  let M : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellTM j mu p)
  have unique : ((Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst).Nodup := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_fst]
    exact (Tile.Construction.Passes.Tdn.RouteJ.cellsR_nodup n positive).map
        Tile.Construction.Passes.Out.BtermLiftJ.P_injective
  have off : Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR n) ∉
      (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_fst]
    intro member
    obtain ⟨c,hc,equal⟩ := List.mem_map.mp member
    exact ((Tile.Construction.Passes.Tdn.RouteJ.cellsR_off n positive c hc).2)
      (Tile.Construction.Passes.Out.BtermLiftJ.P_injective equal)
  have all : (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
      (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst).Nodup :=
          List.nodup_cons.mpr ⟨off,unique⟩
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,List.map_append] at all
  change ((Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody M n).map Prod.fst)++_).Nodup at all
  exact (List.nodup_append.mp all).1

/-- Every original route input, including ordinal zero, points to its
actual source predecessor. The reset head is the induction base; original
positive bonds and non-repeating positions exclude reverse propagation. -/
theorem body_inputs (j : Pass) (mu p : Bool) (n : Nat) (positive : 1≤n)
    (i : Nat) (move : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (current : (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellTM j mu p))
        n)[i]?=some move)
    (d : Direction 3) (orientation : Tile.Construction.Family.FOrientCore.OrientedBy
      Tile.Construction.Passes.Tdm.RouteRef.RecvTMR move.2 d) :
    nbr move.1 d=previous (Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Tdn.RouteJ.predR n))
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellTM j mu p)) n) i := by
  apply chain_inputs Tile.Construction.Passes.Tdm.RouteRef.RecvTMR
      Tile.Construction.Passes.Tdm.RouteDir.recvTMR_functional
    _ _ (body_unique j mu p n positive) _ _ _ i move current d orientation
  · rw [←source_spell]
    exact Tile.Construction.Passes.Tdm.TdnParents.tdm_route_chain j mu p n positive
  · intro m hm
    obtain ⟨en,hen,tile⟩ := body_entry _ _ m hm
    refine ⟨en.ind,?_⟩
    rw [tile]
    exact Tile.Construction.Passes.Tdm.RouteRef.route_oriented j mu p en
        (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)
  · intro m head input oriented
    rw [Tile.Construction.Passes.Tdm.TdnParents.routeBody_head] at head
    have eq := Option.some.inj head
    subst m
    have face : GlueLift.liftTile (spellTM j mu p) (Tile.Construction.Passes.Tdn.RouteJ.headE
        Tile.Construction.Passes.Tdn.RouteJ.eT).t
        ym=some (spellTM j mu p .resetStart) := rfl
    have known : Tile.Construction.Passes.Tdm.RouteRef.RecvTMR (spellTM j mu p .resetStart) ym := by
      refine ⟨j,mu,p,Tile.Construction.Passes.Tdn.RouteJ.headE
          Tile.Construction.Passes.Tdn.RouteJ.eT,
        Tile.Construction.Passes.Tdn.RouteJ.headE_mem
            Tile.Construction.Passes.Tdn.RouteJ.sub_allE.1,rfl,rfl⟩
    have inputEq : input=ym := by
      by_contra different
      have other := oriented.2 ym _ face (Ne.symm different)
      exact Direction.opposite_ne_self ym
        (Tile.Construction.Passes.Tdm.RouteDir.recvTMR_functional _ _ _ other known)
    rw [inputEq,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,
        Tile.Construction.Passes.Out.BtermLiftJ.mv_add]
    rfl

/-- On a non-input source face, an empty reference fibre really means
blank: the original face grammar supplies a reference receiver otherwise. -/
theorem reference_blank (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (member : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE)
    (d : Direction 3) (off : d ≠ en.ind)
    (empty : incomingTiles Tile.Construction.Passes.Tdn.RouteJ.routeSys
      (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.RouteJ.tagR 0
          false) en.t) d=∅) : en.t d=none := by
  rcases (Tile.Construction.Passes.Tdn.RouteJ.faces_all en member).2 d with
      blank | input | ⟨next,hn,dir,face⟩
  · exact blank
  · exact (off input).elim
  · have nonempty := Tile.Construction.Passes.Tdn.RouteJ.recvR_next 0 false en next hn (by
      rw [←dir]; exact face)
    rw [←dir] at nonempty
    rw [empty] at nonempty
    exact (Finset.empty_ne_singleton _ nonempty).elim

/-- The existing checked reference step yields the actual source's face
mask once its input is aligned. This transports geometry only, and makes
no receiver-law assertion about the installed whole-star inventory. -/
theorem reference_step_mask (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (member : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE)
    (point pred : Position 3) (next : PhysicalMove 3 Tile.Construction.Passes.Tdn.RouteJ.GR)
    (B : Finset (Position 3))
    (input : nbr point en.ind=pred)
    (step : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep
        Tile.Construction.Passes.Tdn.RouteJ.routeSys B pred
      (point,Tile.Construction.Passes.Lift.Lift1J.relabel
          (Tile.Construction.Passes.Tdn.RouteJ.tagR 0 false) en.t) next) :
    ∃ out,nbr point out=next.1 ∧ ∀ d,d ≠ out →
      nbr point d=pred ∨ nbr point d ∈ B ∨ en.t d=none := by
  obtain ⟨out,edge,receiver,mask⟩ := step
  refine ⟨out,edge,?_⟩
  intro d different
  by_cases same : d=en.ind
  · exact Or.inl (same ▸ input)
  · rcases mask d different with prior | blocked | empty
    · exact Or.inl prior
    · exact Or.inr (Or.inl blocked)
    · exact Or.inr (Or.inr (reference_blank en member d same empty))

theorem body_view {L : Type} [DecidableEq L]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L) (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody id n).map
        (view M)=Tile.Construction.Passes.Tdn.RouteJ.routeBody M n :=
  body_map id M n

theorem previous_view {L : Type} (M : PhysicalTile 3 LR → PhysicalTile 3 L)
    (pred : Position 3) (xs : List (PhysicalMove 3 LR)) (i : Nat) :
    previous pred (xs.map (view M)) i=previous pred xs i := by
  cases i with
  | zero => rfl
  | succ k => simp only [previous,List.getElem?_map,Option.map_map]; rfl

theorem previous_append {L : Type} (pred : Position 3)
    (xs ys : List (PhysicalMove 3 L)) (i : Nat) (bound : i≤xs.length) :
    previous pred (xs++ys) i=previous pred xs i := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [previous]
    rw [List.getElem?_append_left (by omega)]

/-- The actual indexed nonterminal route step has the source's original
predecessor/guide/stop/blank mask. Both its next position and mask come
from the checked symbolic route, independent of any whole-stock inverse. -/
theorem body_step_mask (j : Pass) (mu p : Bool) (n : Nat) (positive : 1≤n)
    (i : Nat) (old next : PhysicalMove 3 LR)
    (current : (Tile.Construction.Passes.Tdn.RouteJ.routeBody id n)[i]?=some old)
    (successor : (Tile.Construction.Passes.Tdn.RouteJ.routeBody id n)[i+1]?=some next) :
    ∃ out,nbr old.1 out=next.1 ∧ ∀ d,d ≠ out →
      nbr old.1 d=previous (Tile.Construction.Passes.Out.BtermLiftJ.P
          (Tile.Construction.Passes.Tdn.RouteJ.predR n))
        (Tile.Construction.Passes.Tdn.RouteJ.routeBody id n) i ∨
      nbr old.1 d ∈ Tile.Construction.Passes.Tdn.RouteJ.BR n ∨ old.2 d=none := by
  let tag := Tile.Construction.Passes.Lift.Lift1J.relabel
      (Tile.Construction.Passes.Tdn.RouteJ.tagR 0 false)
  let spell : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellTM j mu p)
  let pred := Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR n)
  have oldBound := (List.getElem?_eq_some_iff.mp current).1
  have nextBound := (List.getElem?_eq_some_iff.mp successor).1
  have refCurrent : (Tile.Construction.Passes.Tdn.RouteJ.routeM tag n)[i]?=some (view tag old) := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,←body_view]
    rw [List.getElem?_append_left (by simpa only [List.length_map] using oldBound)]
    simp only [List.getElem?_map,current,Option.map_some]
  have refNext : (Tile.Construction.Passes.Tdn.RouteJ.routeM tag n)[i+1]?=some (view tag next) := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,←body_view]
    rw [List.getElem?_append_left (by simpa only [List.length_map] using nextBound)]
    simp only [List.getElem?_map,successor,Option.map_some]
  have checked := good_at Tile.Construction.Passes.Tdn.RouteJ.routeSys
      (Tile.Construction.Passes.Tdn.RouteJ.BR n) pred
    (Tile.Construction.Passes.Tdn.RouteJ.routeM tag n) (reference_good n positive) i _ _ refCurrent
        refNext
  have refLength : i≤(Tile.Construction.Passes.Tdn.RouteJ.routeBody tag n).length := by
    rw [←body_view,List.length_map]
    omega
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,previous_append _ _ _ _ refLength,
    ←body_view,previous_view] at checked
  obtain ⟨en,hen,tile⟩ := body_entry id n old (List.mem_of_getElem? current)
  have spelled : (Tile.Construction.Passes.Tdn.RouteJ.routeBody spell n)[i]?=some
      (view spell old) := by
    rw [←body_view]
    simp only [List.getElem?_map,current,Option.map_some]
  have orient : Tile.Construction.Family.FOrientCore.OrientedBy
      Tile.Construction.Passes.Tdm.RouteRef.RecvTMR
      (view spell old).2 en.ind := by
    change Tile.Construction.Family.FOrientCore.OrientedBy _ (spell old.2) en.ind
    rw [tile]
    exact Tile.Construction.Passes.Tdm.RouteRef.route_oriented j mu p en
        (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)
  have aligned := body_inputs j mu p n positive i (view spell old) spelled en.ind orient
  rw [←body_view,previous_view] at aligned
  change nbr old.1 en.ind=previous pred (Tile.Construction.Passes.Tdn.RouteJ.routeBody id n) i
      at aligned
  change Tile.Construction.Passes.Out.BtermLiftJ.GoodStep _ _ _ (old.1,tag old.2) (view tag next)
      at checked
  rw [tile] at checked
  obtain ⟨out,edge,mask⟩ := reference_step_mask en (List.mem_append_left
      [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)
    old.1 _ (view tag next) _ aligned checked
  refine ⟨out,edge,?_⟩
  intro d off
  rcases mask d off with input | blocked | blank
  · exact Or.inl input
  · exact Or.inr (Or.inl blocked)
  · exact Or.inr (Or.inr (by rw [tile]; exact blank))

attribute [local irreducible] SourcePiece.moves

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Pt)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR tailForkTileR westTileR middleForkTileR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL roleTileU baseTileL bridgeRoleL crossedL tailTileL lowerTileL headTileL clearAndSetL tile2R)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece StringMove Occurrence plainTile plainTile_eq)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore (StemIn HeadIn Sep)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent inLab)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM rTileM)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end Tile.Construction.Passes.Tdm.RouteRegistration

namespace Tile.Construction.Passes.Tdm.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Tdm.Core (Pass)

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.History

open Tile.Construction.Prefix.Source Tile.Construction.Tower.BirthChain

open Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdm.RouteRegistration



end

-- source: Tile.Construction.Passes.Tdn.RouteRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp ym)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.Construction.Passes.Tdm.RouteRegistration (previous body_entry body_map chain_inputs)

/-- The original emitted body uses the same symbolic route blocks as TDM,
with the original TDN spelling and full physical frame. -/
theorem source_moves (word : WordVersion) (j : Pass) (p : Bool) (f : Fin 4) :
    (SourcePiece.tdnRoute word j p).moves f=
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellT j p))
          word.bits.length).map
        (fun m => (m.1,Tile.Construction.Frames.Frozen.tile f m.2)) := by
  simp only [SourcePiece.moves,plainTile_eq]

theorem body_unique (j : Pass) (p : Bool) (n : Nat) (positive : 1≤n) :
    (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellT j p)) n).map
          Prod.fst).Nodup := by
  let M : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellT j p)
  have unique : ((Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst).Nodup := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_fst]
    exact (Tile.Construction.Passes.Tdn.RouteJ.cellsR_nodup n positive).map
        Tile.Construction.Passes.Out.BtermLiftJ.P_injective
  have off : Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR n) ∉
      (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_fst]
    intro member
    obtain ⟨c,hc,equal⟩ := List.mem_map.mp member
    exact ((Tile.Construction.Passes.Tdn.RouteJ.cellsR_off n positive c hc).2)
      (Tile.Construction.Passes.Out.BtermLiftJ.P_injective equal)
  have all : (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
      (Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst).Nodup :=
          List.nodup_cons.mpr ⟨off,unique⟩
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,List.map_append] at all
  change ((Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Tdn.RouteJ.predR n)::
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody M n).map Prod.fst)++_).Nodup at all
  exact (List.nodup_append.mp all).1

theorem body_inputs (j : Pass) (p : Bool) (n : Nat) (positive : 1≤n)
    (i : Nat) (move : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (current : (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellT j p))
        n)[i]?=some move)
    (d : Direction 3) (orientation : Tile.Construction.Family.FOrientCore.OrientedBy
      Tile.Construction.Passes.Tdn.RouteOrient.RecvTR move.2 d) :
    nbr move.1 d=previous (Tile.Construction.Passes.Out.BtermLiftJ.P
        (Tile.Construction.Passes.Tdn.RouteJ.predR n))
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellT j p)) n) i := by
  apply chain_inputs Tile.Construction.Passes.Tdn.RouteOrient.RecvTR
      Tile.Construction.Passes.Tdn.RouteOrient.recvTR_functional
    _ _ (body_unique j p n positive) _ _ _ i move current d orientation
  · exact Tile.Construction.Passes.Tdm.TdnParents.tdn_route_chain j p n positive
  · intro m hm
    obtain ⟨en,hen,tile⟩ := body_entry _ _ m hm
    refine ⟨en.ind,?_⟩
    rw [tile]
    exact Tile.Construction.Passes.Tdn.RouteOrient.route_oriented j p en
        (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)
  · intro m head input oriented
    rw [Tile.Construction.Passes.Tdm.TdnParents.routeBody_head] at head
    have eq := Option.some.inj head
    subst m
    have face : GlueLift.liftTile (spellT j p) (Tile.Construction.Passes.Tdn.RouteJ.headE
        Tile.Construction.Passes.Tdn.RouteJ.eT).t
        ym=some (spellT j p .resetStart) := rfl
    have known : Tile.Construction.Passes.Tdn.RouteOrient.RecvTR (spellT j p .resetStart) ym := by
      refine ⟨j,p,Tile.Construction.Passes.Tdn.RouteJ.headE Tile.Construction.Passes.Tdn.RouteJ.eT,
        Tile.Construction.Passes.Tdn.RouteJ.headE_mem
            Tile.Construction.Passes.Tdn.RouteJ.sub_allE.1,rfl,rfl⟩
    have inputEq : input=ym := by
      by_contra different
      have other := oriented.2 ym _ face (Ne.symm different)
      exact Direction.opposite_ne_self ym
        (Tile.Construction.Passes.Tdn.RouteOrient.recvTR_functional _ _ _ other known)
    rw [inputEq,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,
        Tile.Construction.Passes.Out.BtermLiftJ.mv_add]
    rfl

theorem previous_nonzero {L : Type} (pred : Position 3)
    (xs : List (PhysicalMove 3 L)) (k : Nat) (nonzero : k ≠ 0) (bound : k-1<xs.length) :
    previous pred xs k=(xs[k-1]'bound).1 := by
  cases k with
  | zero => exact (nonzero rfl).elim
  | succ k =>
    have hk : k<xs.length := by omega
    simp only [previous,Nat.add_sub_cancel,List.getElem?_eq_getElem hk,
      Option.map_some,Option.getD_some]

theorem occurrence_entry (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p) :
    ∃ en ∈ actualE,r.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p en) ∧
      r.inputFace=r.frame.direction en.ind ∧
      nbr r.position (r.frame.direction en.ind)=r.predecessorPosition := by
  let xs := Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (spellT j p))
      word.bits.length
  have positive : 1≤word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have moves : r.source.moves r.frame.turn=xs.map
      (fun m => (m.1,Tile.Construction.Frames.Frozen.tile r.frame.turn m.2)) := by
    rw [source]
    exact source_moves word j p r.frame.turn
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have bound : r.index.val<xs.length := lt_of_lt_of_eq r.index.isLt length
  let m := xs[r.index.val]'bound
  have lookup (k : Nat) (hk : k<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[k]'hk=
        ((xs[k]'(lt_of_lt_of_eq hk length)).1,
          Tile.Construction.Frames.Frozen.tile r.frame.turn (xs[k]'(lt_of_lt_of_eq hk
              length)).2) := by
    have same := congrArg (fun ys : List StringMove => ys[k]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hk length),Option.map_some,Option.some.injEq] at same
    exact same
  have move : r.localMove=(m.1,Tile.Construction.Frames.Frozen.tile r.frame.turn m.2) := lookup _ _
  obtain ⟨en,hen,tile⟩ := body_entry (GlueLift.liftTile (spellT j p)) word.bits.length m
    (List.getElem_mem bound)
  have pred : r.predecessorLocal=previous (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR word.bits.length))
      xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero]
      rw [source,SourcePiece.producer]
      simp only [previous]
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)]
      have cast : ((word.bits.length-1 : Nat) : Int)=(word.bits.length : Int)-1 := by omega
      funext axis
      fin_cases axis <;>
        simp [Tile.Construction.Passes.Tdn.RouteJ.predR,Tile.Construction.Passes.Tdn.RouteJ.sh32,
            Tile.Construction.Passes.Out.BtermLiftJ.P,
          Position.translate_apply,Tile.Checker.TreeStock.pos,cast] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  have oriented : Tile.Construction.Family.FOrientCore.OrientedBy
      Tile.Construction.Passes.Tdn.RouteOrient.RecvTR m.2 en.ind := by
    rw [tile]
    exact Tile.Construction.Passes.Tdn.RouteOrient.route_oriented j p en
        (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen)
  have aligned : nbr r.localMove.1 en.ind=r.predecessorLocal := by
    rw [move,pred]
    exact body_inputs j p word.bits.length positive r.index.val m
      (List.getElem?_eq_getElem bound) en.ind oriented
  refine ⟨en,hen,?_,?_,?_⟩
  · change r.localMove.2=_
    rw [move,tile]
    rfl
  · change r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)=_
    rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ aligned]
  · change nbr (r.frame.place r.localMove.1) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
      en.ind)=
      r.frame.place r.predecessorLocal
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,aligned]

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The exact original guide cap remains a station source move under the
TDN source spelling. Only the already-used original ordinal40 is projected. -/
theorem station_guide_position (word : WordVersion) (j : Pass) (p : Bool)
    (column : Fin word.bits.length) (f : Fin 4) :
    ∃ i : Fin ((SourcePiece.tdnStation word j p column).moves f).length,
      (((SourcePiece.tdnStation word j p column).moves f).get i).1=
        Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Checker.TreeStock.pos 31 8 6) := by
  let i : Fin 63 := ⟨40,by decide⟩
  have point : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i=(31,8,6) := by
      decide +kernel
  let native := (Tile.Checker.TreeStock.pos 31 8 6,Tile.Construction.Passes.Lift.Lift1J.guideTileL
      i)
  have emitted : native∈Tile.Construction.Passes.Tdn.StructJ.stationN p
      (word.bits[column.val]'column.isLt) := by
    unfold Tile.Construction.Passes.Tdn.StructJ.stationN
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨i,List.mem_finRange _,?_⟩
    rw [point]
  let spell := Tile.Construction.Passes.Tdn.StructJ.spellN j p (word.bits[column.val]'column.isLt)
  have actual : Tile.Construction.Passes.Lift.Lift1J.relabelMove spell native∈
      Tile.Construction.Passes.Tdn.StructJ.srcStation j p (word.bits[column.val]'column.isLt) := by
    rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq]
    exact List.mem_map_of_mem emitted
  have member :
      (Position.translate (columnOrigin word.bits.length column.val) native.1,
        plainTile f (Tile.Construction.Passes.Lift.Lift1J.relabel spell native.2))∈
        (SourcePiece.tdnStation word j p column).moves f := by
    apply List.mem_map.mpr
    refine ⟨_,List.mem_map.mpr ⟨_,actual,rfl⟩,rfl⟩
  obtain ⟨index,eq⟩ := List.mem_iff_get.mp member
  exact ⟨index,congrArg Prod.fst eq⟩

theorem station_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool)
    (source : r.source=.tdnRoute word j p)
    (column : Fin word.bits.length)
    (index : Fin ((SourcePiece.tdnStation word j p column).moves r.frame.turn).length) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b<history.rank a)
      (w : Occurrence), (T.1 b (lt_trans hb ha)).source=.outgoing w ∧
      w.source=.tdnStation word j p column ∧ w.frame=r.frame ∧ w.index.val=index.val := by
  exact route_station_writer T
    (Tile.Construction.Passes.Tdn.StripWriters.tdnFamily (code:=code) (hcode:=hcode) (hseed:=hseed)
        word j p)
    a ha r registered (by rw [source]; trivial)
    (fun r' same entry => by simp only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.IsEntry,
                                same,source] at entry)
    (fun before join => by
      rw [source] at join
      cases join with
      | tdnReset _ _ _ c final => exact ⟨c,final,rfl⟩)
    column index

/-- An actual route birth cannot occupy an original guide cap: its full
source station writer is strictly earlier in the same actual Tower. -/
theorem guide_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool)
    (source : r.source=.tdnRoute word j p) (column : Fin word.bits.length)
    (position : r.frame.place (Position.translate (columnOrigin word.bits.length column.val)
      (Tile.Checker.TreeStock.pos 31 8 6))=(history.placement c).position) : False := by
  obtain ⟨index,eq⟩ := station_guide_position word j p column r.frame.turn
  obtain ⟨b,hb,w,hw,ws,wf,wi⟩ := station_writer T a ha r registered word j p source column index
  have placed := Tile.Construction.Passes.Out.OutgoingPassWriters.writer_position w
      (.tdnStation word j p column)
    r.frame index ws wf wi
  rw [eq] at placed
  have node := (T.1 b (lt_trans hb ha)).node_eq
  rw [hw] at node
  have earlier : (history.placement b).position=w.position := (congrArg Prod.fst node).symm
  exact Tile.Construction.Select.ReturnRegistration.not_earlier_cell c b (by omega)
    (earlier.trans (placed.trans position))

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

theorem route_stop_mem_Blk (r : Occurrence) :
    r.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have stageEq : stage (AuthSource.outgoing r : AuthSource code hcode hseed)=
      some (.outgoing r.source.context r.frame) := rfl
  rw [stageEq]
  change _ ∈ (needs hcode hseed (.outgoing r.source.context r.frame)).map Need.position
  unfold needs
  exact List.mem_map.mpr ⟨⟨.stop,r.frame.place (Tile.Checker.TreeStock.pos (-1) 8 4)⟩,
    by simp [strip],rfl⟩

/-- Every original reference blocker is occupied by an actual earlier
station writer or the inherited stop. The reference inventory itself is
never used to infer an installed receiver. -/
theorem blocker_not_birth {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool) (source : r.source=.tdnRoute word j p)
    (fresh : (history.placement c).position∉(AuthSource.outgoing r :
        AuthSource code hcode hseed).Blk)
    (q : Position 3) (blocked : q∈Tile.Construction.Passes.Tdn.RouteJ.BR word.bits.length)
    (position : r.frame.place q=(history.placement c).position) : False := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.BR,List.mem_toFinset,List.mem_map] at blocked
  obtain ⟨point,member,rfl⟩ := blocked
  simp only [Tile.Construction.Passes.Tdn.RouteJ.blockersR,List.mem_append,List.mem_map,
      List.mem_range,
    List.mem_singleton] at member
  rcases member with ⟨column,bound,rfl⟩ | stop
  · have coordinate : Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.guideC column)=
        Position.translate (columnOrigin word.bits.length column)
            (Tile.Checker.TreeStock.pos 31 8 6) := by
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq bound]
      funext axis;fin_cases axis <;>
        simp [Tile.Construction.Passes.Out.BtermLiftJ.P,Tile.Construction.Passes.Tdn.RouteJ.guideC,
            Position.translate_apply,Tile.Checker.TreeStock.pos]
    rw [coordinate] at position
    exact guide_not_birth T c hc a ha r registered word j p source ⟨column,bound⟩ position
  · rw [stop] at position
    exact fresh (position ▸ route_stop_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) r)

theorem body_view {L : Type} [DecidableEq L]
    (M : PhysicalTile 3 LR → PhysicalTile 3 L) (n : Nat) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody id n).map
        (view M)=Tile.Construction.Passes.Tdn.RouteJ.routeBody M n :=
  body_map id M n

theorem occurrence_step_mask (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ out,nbr r.localMove.1 out=((r.source.moves r.frame.turn)[r.index.val+1]'more).1 ∧
      ∀ d,d≠out → nbr r.localMove.1 d=r.predecessorLocal ∨
        nbr r.localMove.1 d∈Tile.Construction.Passes.Tdn.RouteJ.BR word.bits.length ∨
        r.tile (r.frame.direction d)=none := by
  let xs := Tile.Construction.Passes.Tdn.RouteJ.routeBody id word.bits.length
  let spell : PhysicalTile 3 LR → PhysicalTile 3 String := GlueLift.liftTile (spellT j p)
  let render : PhysicalMove 3 LR → StringMove := fun m =>
    (m.1,Tile.Construction.Frames.Frozen.tile r.frame.turn (spell m.2))
  have moves : r.source.moves r.frame.turn=xs.map render := by
    rw [source,source_moves,←body_view]
    simp only [List.map_map]
    rfl
  have length : (r.source.moves r.frame.turn).length=xs.length := by rw [moves,List.length_map]
  have lookup (k : Nat) (hk : k<(r.source.moves r.frame.turn).length) :
      (r.source.moves r.frame.turn)[k]'hk=render (xs[k]'(lt_of_lt_of_eq hk length)) := by
    have same := congrArg (fun ys : List StringMove => ys[k]?) moves
    simp only [List.getElem?_map,List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hk length),Option.map_some,Option.some.injEq] at same
    exact same
  let old := xs[r.index.val]'(lt_of_lt_of_eq r.index.isLt length)
  let next := xs[r.index.val+1]'(lt_of_lt_of_eq more length)
  have move : r.localMove=render old := lookup _ _
  have nextMove : (r.source.moves r.frame.turn)[r.index.val+1]'more=render next := lookup _ _
  have positive : 1≤word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have pred : r.predecessorLocal=previous (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Tdn.RouteJ.predR word.bits.length))
      xs r.index.val := by
    unfold Occurrence.predecessorLocal
    split
    next zero =>
      rw [zero,source,SourcePiece.producer]
      simp only [previous]
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)]
      have cast : ((word.bits.length-1 : Nat) : Int)=(word.bits.length : Int)-1 := by omega
      funext axis;fin_cases axis <;>
        simp [Tile.Construction.Passes.Tdn.RouteJ.predR,Tile.Construction.Passes.Tdn.RouteJ.sh32,
            Tile.Construction.Passes.Out.BtermLiftJ.P,
          Position.translate_apply,Tile.Checker.TreeStock.pos,cast] <;> ring
    next nonzero =>
      rw [lookup (r.index.val-1) (by omega)]
      rw [previous_nonzero _ _ _ nonzero (by omega)]
  obtain ⟨out,edge,mask⟩ := Tile.Construction.Passes.Tdm.RouteRegistration.body_step_mask
      (0 : Fin 3) false false word.bits.length positive r.index.val old next
    (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
  refine ⟨out,?_,?_⟩
  · rw [move,nextMove]
    exact edge
  · intro d off
    rcases mask d off with prior | blocked | blank
    · exact Or.inl (by rw [move,pred];exact prior)
    · exact Or.inr (Or.inl (by rw [move];exact blocked))
    · apply Or.inr;apply Or.inr
      change r.localMove.2 (r.frame.direction d)=none
      rw [move]
      change Tile.Construction.Frames.Frozen.tile r.frame.turn (spell old.2)
        ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
            r.frame.turn.val)) d)=none
      simp only [Tile.Construction.Frames.Frozen.tile_apply,Equiv.symm_apply_apply]
      change ((old.2 d).map (spellT j p)).map (Tile.Construction.Frames.Frozen.label
          r.frame.turn)=none
      rw [blank]
      rfl

theorem raw_serial_position {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool) (source : r.source=.tdnRoute word j p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    (history.placement c).position=
      r.frame.place ((r.source.moves r.frame.turn)[r.index.val+1]'more).1 := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ positive
  let d := (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)).symm e
  have physical : r.frame.direction d=e := by
    change (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow r.frame.turn.val)) d=e
    exact Equiv.apply_symm_apply _ e
  have placed : nbr r.position e=r.frame.place (nbr r.localMove.1 d) := by
    rw [←physical]
    change nbr (r.frame.place r.localMove.1) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn
        d)=_
    exact Tile.Construction.Return.KeyedReturnContact.place_nbr r.frame _ d
  obtain ⟨out,edge,mask⟩ := occurrence_step_mask word j p r source more
  have forward : d=out := by
    by_contra different
    rcases mask d different with prior | blocked | blank
    · apply fresh
      rw [position,placed,prior]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact blocker_not_birth T c hc a (hc ▸ha) r registered word j p source fresh
        (nbr r.localMove.1 d) blocked (position.trans placed).symm
    · rw [physical] at blank
      rw [blank] at parentFace
      cases parentFace
  rw [position,placed,forward,edge]

theorem route_choice_none (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p) : r.choice=none := by
  have chosen := r.choice_eq
  have zero : r.source.choiceReached r.index.val=false := by
    generalize r.index.val=k
    rw [source]
    rfl
  rw [zero] at chosen
  cases eq : r.choice with
  | none => rfl
  | some v => rw [eq] at chosen; cases chosen

theorem serial_successor (word : WordVersion) (j : Pass) (p : Bool)
    (r : Occurrence) (source : r.source=.tdnRoute word j p) (ref : EntryRef)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ (after : Occurrence) (en : Tile.Construction.Passes.Tdn.RouteJ.EntR),
      SourceSuccessor r after ∧ after.source=r.source ∧ after.ref=ref ∧
      after.parent=r.ref ∧ after.choice=none ∧ after.frame=r.frame ∧
      after.localMove=(r.source.moves r.frame.turn)[r.index.val+1]'more ∧
      en∈actualE ∧ after.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p en) ∧
      after.inputFace=r.frame.direction en.ind := by
  let after : Occurrence := ⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,more⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  have graph : SourceGraph r after := by
    apply SourceGraph.serial r after rfl rfl rfl
    unfold ChoiceStep
    rw [route_choice_none word j p r source]
    exact Or.inl rfl
  have pred : after.predecessorLocal=r.localMove.1 := by
    change (if h : r.index.val+1=0 then r.source.producer else
        ((r.source.moves r.frame.turn)[r.index.val+1-1]'(by omega)).1)=_
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl
  have predecessor : after.predecessorPosition=r.position := by
    change r.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [pred]
  have afterSource : after.source=.tdnRoute word j p := source
  obtain ⟨en,member,tile,input,adjacent⟩ := occurrence_entry word j p after afterSource
  have adjacent' : nbr after.position after.inputFace=r.position := by
    rw [input]
    exact adjacent.trans predecessor
  have positive : 1≤word.bits.length := by
    have h := r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have serial : Tile.Construction.Intake.DeliveryLinks.Serial
      (Tile.Construction.Intake.DeliveryMoves.placed r.frame (r.source.moves r.frame.turn)) := by
    rw [source]
    exact Tile.Construction.Arm.Parents.tdnRoute_serial word j p r.frame positive
  have linked := serial r.index.val (by simpa only [Tile.Construction.Intake.DeliveryMoves.placed,
                                          List.length_map] using more)
  simp only [Tile.Construction.Intake.DeliveryMoves.placed,List.getElem_map] at linked
  change Tile.Construction.Intake.DeliveryLinks.SLink (r.position,r.tile)
      (after.position,after.tile) at linked
  obtain ⟨d,edge,bond⟩ := linked
  have nativeEdge : nbr after.position d=r.position := by
    exact edge
  have direction : d=after.inputFace :=
    Tile.Construction.Prefix.StationRoute.nbr_dir_inj (nativeEdge.trans adjacent'.symm)
  rw [direction] at bond
  obtain ⟨label,childFace,parentFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ bond
  refine ⟨after,en,⟨graph,rfl,predecessor.symm,adjacent',label,childFace,parentFace⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,member,tile,input⟩

theorem raw_serial_receiver_proof {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool) (source : r.source=.tdnRoute word j p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length) :
    ∃ (after : Occurrence) (en : Tile.Construction.Passes.Tdn.RouteJ.EntR),
      SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      (history.placement c).position=after.position ∧ en∈actualE ∧
      after.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p en) ∧
      (history.placement
          c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      (history.placement c).tile (r.frame.direction en.ind)=some
        (Tile.Construction.Frames.Frozen.label r.frame.turn
            (spellT j p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en))) := by
  obtain ⟨after,en,successor,same,ref,parentEq,none,frame,move,member,tile,input⟩ :=
    serial_successor word j p r source (.birth (history.rank c)) more
  have placed : (history.placement c).position=after.position := by
    have h := raw_serial_position T c hc a ha parent r registered word j p source more
    change (history.placement c).position=after.frame.place after.localMove.1
    rw [frame,move]
    exact h
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _
      _ positive
  have back : nbr r.position after.inputFace.opposite=after.position := by
    rw [←successor.adjacent]
    exact nbr_nbr_opposite _ _
  have direction : e=after.inputFace.opposite :=
    Tile.Construction.Prefix.StationRoute.nbr_dir_inj (position.symm.trans (placed.trans back.symm))
  have nativeFace : after.tile after.inputFace=some
      (Tile.Construction.Frames.Frozen.label r.frame.turn
          (spellT j p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en))) := by
    rw [tile,input]
    change Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p en)
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          r.frame.turn.val)) en.ind)=_
    simp only [Tile.Construction.Frames.Frozen.tile_apply,Equiv.symm_apply_apply]
    change ((en.t en.ind).map (spellT j p)).map (Tile.Construction.Frames.Frozen.label
        r.frame.turn)=_
    rw [Tile.Construction.Passes.Tdn.RouteJ.inFaceR en
        (Tile.Construction.Passes.Tdn.RouteJ.faces_all en
      (List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] member)).1]
    rfl
  obtain ⟨glue,afterFace,beforeFace⟩ := successor.port
  have glueEq := Option.some.inj (afterFace.symm.trans nativeFace)
  rw [glueEq] at beforeFace
  rw [direction] at parentFace childFace
  have labelEq := Option.some.inj (parentFace.symm.trans beforeFace)
  rw [labelEq,Direction.opposite_opposite,input] at childFace
  exact ⟨after,en,successor,ref,parentEq,none,placed,member,tile,stock,childFace⟩

attribute [local irreducible] SourcePiece.moves

end Tile.Construction.Passes.Tdn.RouteRegistration

namespace Tile.Construction.Passes.Tdn.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.History

open Tile.Construction.Prefix.Source Tile.Construction.Tower.BirthChain

open Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Tdn.Core (Pass)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdn.RouteRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdn in
open Tile.Construction.Passes.Tdn.RouteRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (yp ym) in
open Tile.Construction.Passes.Tdn.Core (Pass) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.RouteJ (spellT) in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Out.OutgoingPassWriters in
open Tile.Construction.Passes.Tdm.RouteRegistration (previous) in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (Tile.Construction.Tower.BirthStep.prevOf T c hc a
        ha).source=.outgoing r)
    (word : WordVersion) (j : Pass) (p : Bool) (source : r.source=.tdnRoute word j p)
    (more : r.index.val+1<(r.source.moves r.frame.turn).length),
    ∃ (after : Occurrence) (en : Tile.Construction.Passes.Tdn.RouteJ.EntR),
      SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      (history.placement c).position=after.position ∧ en∈actualE ∧
      after.tile=Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p en) ∧
      (history.placement
          c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      (history.placement c).tile (r.frame.direction en.ind)=some
        (Tile.Construction.Frames.Frozen.label r.frame.turn
            (spellT j p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en))) :=
  @Tile.Construction.Passes.Tdn.RouteRegistration.raw_serial_receiver_proof
end
