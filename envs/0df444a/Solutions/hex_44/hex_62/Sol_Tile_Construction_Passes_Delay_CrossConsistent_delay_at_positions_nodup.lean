-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.CrossConsistent.delay_at_positions_nodup
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:50:23.162676+00:00
-- url     : https://prove2.me/submissions/2e37f901-355f-475b-a074-b3f44da12663

import Definitions.hex_df.hex_a7.Def_Tile_Construction_Passes_Delay_ReturnConsistent
import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Theorems.hex_63.hex_72.Thm_Tile_Construction_Passes_Delay_CrossConsistent_repaired_new_slices
import Theorems.hex_50.hex_75.Thm_Tile_Construction_Passes_Delay_CrossConsistent_stations_tail_positions_disjoint
import Theorems.hex_4e.hex_2d.Thm_Tile_Construction_Passes_Delay_PiecesConsistent_repairedNew_placed_positions_nodup
import Theorems.hex_e1.hex_21.Thm_Tile_Construction_Passes_Delay_CrossConsistent_stations_idle_positions_disjoint
import Theorems.hex_0a.hex_a4.Thm_Tile_Construction_Passes_Delay_ReturnConsistent_delayIdle_placed_positions_nodup

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

namespace Move

@[simp] theorem toPlacement_position (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) :
    (toPlacement S move).position = move.1 := rfl

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Passes.Delay.IndexedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.IndexedRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

theorem rangeOccupied_succ {d : Nat} {Label : Type*}
    (B : Finset (Position d)) (move : Nat → PhysicalMove d Label) (k : Nat) :
    rangeOccupied B move (k+1) = insert (move k).1 (rangeOccupied B move k) := by
  ext q
  simp [rangeOccupied,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro (hB | ⟨j,hj,rfl⟩)
    · exact Or.inr (Or.inl hB)
    · by_cases he : j = k
      · subst j; exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨j,by omega,rfl⟩)
  · rintro (he | hB | ⟨j,hj,rfl⟩)
    · exact Or.inr ⟨k,by omega,he.symm⟩
    · exact Or.inl hB
    · exact Or.inr ⟨j,by omega,rfl⟩

/-- Consecutive local steps assemble a route at its accumulated prefix cut.
The occupied-set successor law states exactly which current cell is inserted;
no parity, fixed terminal length, or receiver identity enters the induction. -/
theorem indexed_range_route {d : Nat} {Label : Type*} [DecidableEq Label]
    (S : System d Label) (index : PortIndex d Label)
    (move : Nat → PhysicalMove d Label)
    (occupied : Nat → Finset (Position d)) (count : Nat)
    (hsucc : ∀ k, occupied (k+1) = insert (move k).1 (occupied k))
    (hstep : ∀ k, k+1 < count →
      ∃ out, LocalStepOK S index (occupied k) ⟨move k,out,move (k+1)⟩)
    (n k : Nat) (hbound : k+n ≤ count) :
    RouteOK S index (occupied k) ((List.range' k n).map move) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S index (occupied k)
        ⟨move k,out,move (k+1)⟩) ∧ _
      constructor
      · exact hstep k (by omega)
      · have h := ih (k+1) (by omega)
        simpa only [hsucc,List.range'_succ,List.map_cons] using h

end Tile.Construction.Passes.Delay.IndexedRoute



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

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem translate_zero (p : Position d) : Position.translate 0 p = p := by
  funext i
  simp [Position.translate]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

theorem translate_origin_succ (k : ℕ) (p : Position d) :
    Position.translate (D.origin (k + 1)) p =
      Position.translate (D.origin k) (Position.translate D.shift p) := by
  funext i
  simp only [origin_succ, Position.translate_apply]
  ring

theorem translate_origin_add (i j : ℕ) (p : Position d) :
    Position.translate (D.origin (i + j)) p =
      Position.translate (D.origin i) (Position.translate (D.origin j) p) := by
  induction j generalizing p with
  | zero => simp [translate_zero]
  | succ j ih =>
      rw [← Nat.add_assoc, D.translate_origin_succ (i + j), ih, ← D.translate_origin_succ j]

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

theorem stations_length_lt (s : D.State) (w : List Bool) :
    ∀ t ∈ D.stations s w, t.2.2.length < w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
      intro t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · have := ih (D.step s b) t ht
        simp only [List.length_cons]
        omega

@[simp] theorem lastStation_nil (s : D.State) (b : Bool) : D.lastStation s b [] = (s, b) := rfl

/-- Every placement of a row is a template entry of one of its stations at
that station's origin. -/
theorem mem_passSchedule (S : System d Label) (s : D.State) (w : List Bool)
    (pl : S.Placement) :
    pl ∈ D.passSchedule S s w ↔
      ∃ t ∈ D.stations s w, ∃ q ∈ D.template t.1 t.2.1,
        pl = Move.toPlacement S (translateMove (D.origin t.2.2.length) q) := by
  induction w generalizing s with
  | nil => simp [passSchedule]
  | cons b w ih =>
      rw [passSchedule_cons, List.mem_append, ih, stations_cons]
      constructor
      · rintro (h | ⟨t, ht, q, hq, rfl⟩)
        · simp only [stationSchedule, placed, List.mem_map] at h
          obtain ⟨m, ⟨q, hq, rfl⟩, rfl⟩ := h
          exact ⟨(s, b, w), List.mem_cons_self, q, hq, rfl⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, q, hq, rfl⟩
      · rintro ⟨t, ht, q, hq, rfl⟩
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · left
          simp only [stationSchedule, placed, List.mem_map]
          exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · right
          exact ⟨t, ht, q, hq, rfl⟩

end Driver

end Tile.Construction.Passes.Driver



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

-- source: Tile.Construction.Passes.Delay.West
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.West

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

theorem west_faces (μ : Mode) (p : Parity) (k : DKey) (i : Fin 30) :
    westTile μ p k i xp = some (label μ p k (incoming i)) ∧
    westTile μ p k i xm = some (label μ p k (outgoing i)) := by
  constructor <;> simp [westTile, xp, xm]

theorem west_edge_matches (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin 30) (hi : i.val + 1 < 30) :
    westTile μ p k i xm =
      westTile μ p k ⟨i.val + 1, hi⟩ xp := by
  rw [(west_faces μ p k i).2, (west_faces μ p k ⟨i.val + 1, hi⟩).1]
  simp [incoming, outgoing, hi]

theorem west_last_out (μ : Mode) (p : Parity) (k : DKey) :
    westTile μ p k ⟨29, by omega⟩ xm = some (label μ p k .arrive) := by
  simpa [outgoing] using (west_faces μ p k ⟨29, by omega⟩).2

end Tile.Construction.Passes.Delay.West



end

-- source: Tile.Construction.Passes.Delay.WestReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.WestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West

theorem incomingCode_incoming (i : Fin 30) :
    incomingCode (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming, incomingCode, hi]
  · simp [incoming, incomingCode, hi]
    omega

theorem incoming_injective : Function.Injective incoming := by
  intro i j h
  apply Fin.ext
  have hc := congrArg incomingCode h
  simpa only [incomingCode_incoming] using hc

end Tile.Construction.Passes.Delay.WestReceivers



end

-- source: Tile.Construction.Passes.Delay.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRouteRoles

theorem delayFamily_fibre_union (e : Direction 3)
    (p : GluePort Tile.Construction.Passes.Delay.Core.Label) :
    delayFamily.fibre e p =
      stationFamily.fibre e p ∪ routeFamily.fibre e p := by
  simp only [delayFamily, Tile.Construction.Family.Family.fibre_union]

end Tile.Construction.Passes.Delay.Inventory



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem toward_shiftX (d : Int) (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward (shiftX d a) (shiftX d b) =
      Tile.Construction.Passes.Fan.StructuralGuide.toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.toward, shiftX, hp, hm]
  rfl

theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile (xs.map (shiftX d)) (shiftX d producer) incoming edge finalPort
      ⟨i.val, by simpa using i.isLt⟩ =
    serialTile xs producer incoming edge finalPort i := by
  have hp (j : Fin xs.length) :
      point (xs.map (shiftX d)) ⟨j.val, by simpa using j.isLt⟩ =
        shiftX d (point xs j) := by simp [point]
  have hprior :
      prior (xs.map (shiftX d)) (shiftX d producer)
        ⟨i.val, by simpa using i.isLt⟩ = shiftX d (prior xs producer i) := by
    unfold prior
    split_ifs <;> simp [point]
  funext e
  simp only [serialTile, List.length_map, hp, hprior, toward_shiftX]
  split_ifs <;> simp only [point, List.getElem_map, toward_shiftX]
  rfl

theorem serialTile_cast (xs ys : List Pt) (h : xs = ys) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

/-- A lower-route tile depends on the semantic path index, never its column. -/
theorem lowerTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) (i : Fin (lowerPoints x 0 first).length) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first x 0 i =
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first 31 0
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (lowerPoints x 0 first) (x,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩)) i = _
  have h := serialTile_shiftX (x - 31) (lowerPoints 31 0 first) (31,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) (hin : incoming ≠ g)
    (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.SerialClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Every present serial face is its incoming label, an indexed internal
output, or the declared final output. This holds even before proving that
input and output directions differ. -/
theorem serialTile_face_cases (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) (e : Direction 3) (g : Label)
    (hf : serialTile xs producer incoming edge finalPort i e = some g) :
    (e = toward (point xs i) (prior xs producer i) ∧
      (if i.val = 0 then incoming else edge (i.val-1)) = g) ∨
    (∃ h : i.val+1 < xs.length,
      e = toward (point xs i) (point xs ⟨i.val+1,h⟩) ∧ edge i.val = g) ∨
    (¬i.val+1 < xs.length ∧ finalPort = some (e,g)) := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · left
    refine ⟨he,?_⟩
    simpa only [serialTile,he,↓reduceIte,Option.some.injEq] using hf
  · simp only [serialTile,he,↓reduceIte] at hf
    by_cases hn : i.val+1 < xs.length
    · simp only [hn,dite_true] at hf
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val+1,hn⟩)
      · right; left
        refine ⟨hn,hd,?_⟩
        simpa only [hd,↓reduceIte,Option.some.injEq] using hf
      · simp only [hd,↓reduceIte] at hf
        contradiction
    · simp only [hn,dite_false] at hf
      cases hfinal : finalPort with
      | none => simp only [hfinal] at hf; contradiction
      | some pair =>
        obtain ⟨d,l⟩ := pair
        by_cases hd : e = d
        · right; right
          refine ⟨hn,?_⟩
          have hg : l = g := by simpa only [hfinal,hd,↓reduceIte,Option.some.injEq] using hf
          simpa only [hd,hg] using hfinal
        · simp only [hfinal,hd,↓reduceIte] at hf
          contradiction

/-- The incoming face is always the source incoming label at zero, and
otherwise the immediately preceding indexed edge. -/
theorem serialTile_incoming_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (prior xs producer i)) =
      some (if i.val = 0 then incoming else edge (i.val-1)) := by
  simp [serialTile]

/-- With distinct ports, the internal output agrees with the source
constructor's outgoing assignment. -/
theorem serialTile_internal_out (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val+1 < xs.length)
    (hno : toward (point xs i) (prior xs producer i) ≠
      toward (point xs i) (point xs ⟨i.val+1,hn⟩)) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (point xs ⟨i.val+1,hn⟩)) = some (edge i.val) := by
  simp [serialTile,hn,hno.symm]

/-- The final outgoing assignment is unmasked when its face differs from
incoming. This is the terminal source-fidelity condition. -/
theorem serialTile_final_out (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : ¬i.val+1 < xs.length) (d : Direction 3) (g : Label)
    (hfinal : finalPort = some (d,g))
    (hno : toward (point xs i) (prior xs producer i) ≠ d) :
    serialTile xs producer incoming edge finalPort i d = some g := by
  simp [serialTile,hn,hfinal,hno.symm]

end Tile.Construction.Passes.Delay.SerialClassifier



end

-- source: Tile.Construction.Passes.Delay.SegmentGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

/-- Incoming and outgoing ports never coincide, including the entry and west boundary. -/
theorem lower_ports_distinct (first : Bool) :
    ∀ i, lowerIncoming first i ≠ lowerOutgoing first i := by
  cases first <;> decide

/-- Every internal edge is a unit lattice move with opposite receiver face. -/
theorem lower_internal_geometry (first : Bool) :
    ∀ i : Fin (lowerPoints 31 0 first).length,
      ∀ h : i.val+1 < (lowerPoints 31 0 first).length,
        nbr (lowerPosition first i) (lowerOutgoing first i) =
          lowerPosition first ⟨i.val+1,h⟩ ∧
        lowerIncoming first ⟨i.val+1,h⟩ = (lowerOutgoing first i).opposite := by
  cases first <;> decide

theorem segmentPiece_positions (μ : Mode) (p : Parity) (k : DKey) (first : Bool) :
    (segmentPiece μ p k first 31 0).map Prod.fst = segmentPositions first := by
  simp [segmentPiece,lowerPiece,westPiece,segmentPositions,lowerPosition,
    List.map_map,Function.comp_def]

/-- The complete segment plus either selected next-piece entry has no repeated site. -/
theorem segment_exit_nodup (first final : Bool) :
    (segmentPositions first ++ [if final then pos (-1) 8 6 else pos (-1) 8 4]).Nodup := by
  cases first <;> cases final <;> decide

end Tile.Construction.Passes.Delay.SegmentGeometry



end

-- source: Tile.Construction.Passes.Delay.StationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

@[simp] theorem north_ne_forbidden (μ : Mode) (port : NorthPort) (w : ForbiddenLabel) :
    Label.north μ port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem guide_ne_forbidden (μ : Mode) (p : Parity) (s : DState)
    (port : GuidePort) (w : ForbiddenLabel) :
    Label.guide μ p s port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem reset_ne_forbidden (μ : Mode) (p : Parity) (k : ResetToken)
    (w : ForbiddenLabel) :
    Label.resetStart μ p k ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

theorem noForbidden_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : ∀ w, g₁ ≠ forbiddenLabel w) (h₂ : ∀ w, g₂ ≠ forbiddenLabel w) :
    NoForbidden (tile2 d₁ g₁ d₂ g₂) := by
  intro e w
  simp only [tile2]
  split_ifs <;> simp_all

theorem noForbidden_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) (μ : Mode) :
    NoForbidden (tile2 d₁ (.north μ g₁) d₂ (.north μ g₂)) := by
  apply noForbidden_tile2
  · intro w; simp
  · intro w; simp

theorem noForbidden_readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : Tile.Construction.Passes.Delay.Reader.Role) : NoForbidden (readerTile μ p s b r) := by
  intro e w
  cases r <;> simp [readerTile] <;> try split_ifs <;> simp_all

theorem noForbidden_readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ readerPiece μ p s b) : NoForbidden x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noForbidden_readerTile μ p s b r

theorem noForbidden_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoForbidden (guideTile μ p s i) := by
  intro e w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noForbidden_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoForbidden x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noForbidden_guideTile μ p s i

theorem noForbidden_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startTile μ p s b) := by
  cases p <;> exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startSecondTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (bridgeStartTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (northCornerTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoForbidden (northRunTile μ p s b i) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoForbidden x.2 := by
  cases p
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_bridgeStartTile,
      noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .even s b i
    · exact noForbidden_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_startSecondTile,
      noForbidden_bridgeStartTile, noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .odd s b i
    · exact noForbidden_oddTerminal μ .odd s b (a, t) h

theorem noForbidden_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) :
    NoForbidden (changedStoreTile μ p s b q t) := by
  intro e w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoForbidden t := noForbidden_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_north_tile2 _ _ _ _ μ
    · simpa only [hbridge] using noForbidden_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noForbidden_changedStoreTile μ p s b q t ht

theorem noForbidden_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (returnTile μ p s b i) := by
  intro e w
  simp only [returnTile]
  split_ifs <;> simp

theorem noForbidden_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (changedReturnTile μ p s b i) := by
  intro e w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noForbidden_returnTile μ p s b i e w

theorem noForbidden_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) : NoForbidden (changedLoTile μ p s b q t) := by
  intro e w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_changedReturnTile μ p s b i
    · exact noForbidden_north_tile2 _ _ _ _ μ
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noForbidden_changedReturnTile μ p s b i

theorem noForbidden_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noForbidden_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoForbidden t := by
      cases p
      · exact noForbidden_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noForbidden_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noForbidden_changedLoTile μ p s b q t ht

theorem noForbidden_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (forkTile μ p s b) := by
  intro e w
  simp only [forkTile]
  split_ifs <;> simp_all

theorem noForbidden_nativeStationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStationPiece μ p s b) : NoForbidden x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  · rcases List.mem_append.mp hfront with hreader | hstore
    · exact noForbidden_readerPiece μ p s b x hreader
    · exact noForbidden_nativeStorePiece μ p s b x hstore
  · exact noForbidden_nativeReturnPiece μ p s b x hreturn

theorem noForbidden_stationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ p s b) : NoForbidden x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact noForbidden_nativeStationPiece μ p s b x hnative
    · exact noForbidden_guidePiece μ p (delta s b).2 x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noForbidden_forkTile μ p s b

theorem stationFamily_noForbidden (e : Direction 3)
    (w : ForbiddenLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (forbiddenLabel w) := by
  obtain ⟨μ,p,s,b,q,hmem⟩ := (mem_stationFamily_stock_iff t).mp ht
  exact noForbidden_stationPiece μ p s b (q,t) hmem e w

end Tile.Construction.Passes.Delay.StationExclusion



end

-- source: Tile.Construction.Passes.Delay.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

theorem stationFamily_noWest (e : Direction 3)
    (w : Tile.Construction.Passes.Delay.West.WestLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.west w) := by
  exact Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden e (.west w) t ht

/-- Route labels occur only in reset-route tiles, never in a station tile. -/
theorem stationFamily_noRoute (e : Direction 3) (μ : Mode) (p : Parity)
    (k : DKey) (port : RoutePort) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.route μ p k port) := by
  exact Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden e
      (.route μ p k port) t ht

end Tile.Construction.Passes.Delay.StructuralWestExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.West

open Tile.Construction.Passes.Delay.WestReceivers

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Construction.Passes.Delay.Inventory

theorem incoming_ne_arrive (i : Fin 30) : incoming i ≠ .arrive := by
  intro h
  have hc : i.val = 30 := by
    calc
      i.val = incomingCode (incoming i) := (incomingCode_incoming i).symm
      _ = incomingCode .arrive := congrArg incomingCode h
      _ = 30 := rfl
  exact (Nat.ne_of_lt i.isLt) hc

theorem role_receiver_west_or_middle (μ μ' : Mode) (p p' : Parity)
    (k k' : DKey) (port : WestPort) (r : Role k')
    (hface : roleTile μ' p' k' r xp =
      some (.west (label μ p k port))) :
    (∃ (h : continuing k' = true) (j : Fin 30), r = .west h j) ∨
      (∃ h : continuing k' = true, r = .middleFork h) := by
  cases r with
  | west h j => exact Or.inl ⟨h,j,rfl⟩
  | «prefix» j =>
      have h := serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
        (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
        (prefixFinal μ' p' k') j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; cases k' <;> simp [prefixEdge])
        (by
          intro d l hf hd
          cases k' with
          | idle phase =>
              simp [prefixFinal] at hf
              cases hf
              subst l
              simp
          | deposit phase bit first final =>
              cases final <;> simp [prefixFinal] at hf <;>
                cases hf <;> subst l <;> simp
          | dormant => simp [prefixFinal] at hf)
      exact False.elim (h hface)
  | tailFork h => simp [roleTile, tailForkTile, xp, xm, zm, zp] at hface
  | lowerFirst h j =>
      have hn := serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
        (.route μ' p' k' (.lowerStart true))
        (fun n => .route μ' p' k' (.lowerEdge true n))
        (some (xm, .west (label μ' p' k' .entrance))) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
      exact False.elim (hn hface)
  | lowerMiddle h j =>
      have hn := serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
        (.route μ' p' k' (.lowerStart false))
        (fun n => .route μ' p' k' (.lowerEdge false n))
        (some (xm, .west (label μ' p' k' .entrance))) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
      exact False.elim (hn hface)
  | middleFork h => exact Or.inr ⟨h,rfl⟩
  | head h j =>
      have hn := serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
        (.route μ' p' k' .upperStart)
        (fun n => .route μ' p' k' (.headEdge n))
        (some (zp, nextLaunch μ' p' k')) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,zp] using hd))
      exact False.elim (hn hface)

theorem role_receiver_west (μ μ' : Mode) (p p' : Parity)
    (k k' : DKey) (i : Fin 30) (r : Role k')
    (hface : roleTile μ' p' k' r xp =
      some (.west (label μ p k (incoming i)))) :
    ∃ (h : continuing k' = true) (j : Fin 30), r = .west h j := by
  obtain hwest | ⟨h,hr⟩ := role_receiver_west_or_middle μ μ' p p' k k' (incoming i) r hface
  · exact hwest
  · subst r
    simp [roleTile,middleForkTile,xp,xm,zm,zp] at hface
    have hp : incoming i = .arrive := (congrArg WestLabel.port hface).symm
    exact False.elim (incoming_ne_arrive i hp)

theorem routeFamily_west_fibre (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hs : continuing (keyOf s) = true) :
    routeFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming i)))) =
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨⟨⟨μ',p',s'⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile μ' p' (keyOf s'.val) r = t at hr
    rw [← hr] at hface ⊢
    obtain ⟨h,j,hrole⟩ := role_receiver_west μ μ' p p'
      (keyOf s) (keyOf s'.val) i r hface
    subst r
    have hwest : label μ' p' (keyOf s'.val) (incoming j) =
        label μ p (keyOf s) (incoming i) := by
      simpa only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile,
        (west_faces μ' p' (keyOf s'.val) j).1, Option.map_some,
        Option.some.injEq, Tile.Construction.Passes.Delay.Core.Label.west.injEq] using hface
    have hμ : μ' = μ := congrArg WestLabel.mode hwest
    have hp : p' = p := congrArg WestLabel.parity hwest
    have hk : keyOf s'.val = keyOf s := congrArg WestLabel.key hwest
    have hj : j = i := incoming_injective (congrArg WestLabel.port hwest)
    subst μ'; subst p'; subst j
    change Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s'.val)
        i ∈
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i}
    simp [hk]
  · intro ht
    have ht' : t = Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s)
        i := by
      simpa using ht
    subst t
    have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [continuing, DKey.live]
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock routeFamily
      (⟨(μ,p,⟨s,hlive⟩),.west hs i⟩),
      by simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile,
        (west_faces μ p (keyOf s) i).1, Option.map_some]⟩

theorem delayFamily_west_fibre (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hs : continuing (keyOf s) = true) :
    delayFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming i)))) =
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i} := by
  have hstation : stationFamily.fibre xp
      (some (.west (label μ p (keyOf s) (incoming i)))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨hstock,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    exact stationFamily_noWest xp (label μ p (keyOf s) (incoming i)) t hstock hface
  rw [delayFamily_fibre_union, hstation,
    routeFamily_west_fibre μ p s i hs]
  simp

end Tile.Construction.Passes.Delay.StructuralWestJoint



end

-- source: Tile.Construction.Passes.Delay.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Driver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.Core

/-- The eight semantic reader roles satisfy the actual station extent. -/
theorem reader_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ readerPiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨role, hrole, heq⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrole
  rcases hrole with h | h | h | h | h | h | h | h <;> subst role <;>
    cases b <;> subst q <;> simp [readerPos, pos]

theorem reader_x_upper (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ readerPiece μ p s b) : q.1 0 ≤ 2 := by
  obtain ⟨role, hrole, heq⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrole
  rcases hrole with h | h | h | h | h | h | h | h <;> subst role <;>
    cases b <;> subst q <;> simp [readerPos, pos]

/-- The fixed source guide has 63 interior positions. This finite terminal
geometry check concerns those positions only, not a stock or route census. -/
theorem guide_point_geometry :
    ∀ i : Fin 63,
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i;
      -1 ≤ a.1 ∧ a.1 ≤ 31 ∧
      (a.1 = -1 → a.2.2 ≤ 2 ∧ pos a.1 a.2.1 a.2.2 ≠ pos (-1) 1 0) ∧
      (a.1 = 31 → pos a.1 a.2.1 a.2.2 = pos 31 1 0 ∨ 6 ≤ a.2.2) := by
  decide

theorem guide_geometry (μ : Mode) (p : Parity) (next : DState)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ guidePiece μ p next) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  obtain ⟨i, _, heq⟩ := List.mem_map.mp hq
  subst q
  exact guide_point_geometry i

/-- The bounded source return polylines have this x-range, independently of
state labels and stock. -/
theorem returnPoint_x_bounds :
    ∀ (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length),
      3 ≤ (returnPoint p w i).1 ∧ (returnPoint p w i).1 ≤ 6 := by
  decide

/-- The source store's horizontal footprint is confined to x = -1, 0, 1, 2. -/
theorem rawStore_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ rawStorePiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | even =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos]
      | odd =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;> simp [pos]
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos]
  · cases p with
    | even =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos]
    | odd =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos]

theorem rawStore_low_face (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ rawStorePiece μ p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold rawStorePiece at hq
  rcases List.mem_append.mp hq with hpre | hterminal
  · rcases List.mem_append.mp hpre with hstart | hrun
    · cases p with
      | even =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h <;> subst q <;> simp [pos] at hlo
      | odd =>
          simp [storeX, pos] at hstart
          rcases hstart with h | h | h | h <;> subst q <;>
            cases b <;> simp [sourceStartY, pos] at hlo ⊢
    · obtain ⟨i, _, heq⟩ := List.mem_map.mp hrun
      subst q
      cases p <;> simp [storeX, pos] at hlo ⊢
  · cases p with
    | even =>
        simp [evenTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h <;> subst q <;> simp [pos] at hlo
    | odd =>
        simp [oddTerminal, pos] at hterminal
        rcases hterminal with h | h | h | h | h | h <;> subst q <;> simp [pos] at hlo ⊢

theorem northShift_low_face (y : Int) (hy : 2 ≤ y)
    (r : Position 3) (hx : r 0 = -1) (hz : r 2 ≤ 2)
    (hne : r ≠ pos (-1) 1 0) :
    (northShift y r) 2 ≤ 2 ∧ northShift y r ≠ pos (-1) 1 0 := by
  constructor
  · simpa [northShift, pos] using hz
  · intro heq
    have hy' := congrArg (fun q : Position 3 => q 1) heq
    have hz' := congrArg (fun q : Position 3 => q 2) heq
    simp [northShift, pos] at hy' hz'
    by_cases hc : y ≤ r 1
    · simp [hc] at hy'
      omega
    · simp [hc] at hy'
      apply hne
      funext axis
      fin_cases axis <;> simp [pos, hx, hy', hz']

theorem nativeStore_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeStorePiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 2 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hx := rawStore_x_bounds μ p s b a ha
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · rw [hc] at hx
    simp only [hc, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, storeX, pos]
    · subst q
      simpa [northShift, pos] using hx
  · simp only [hc, ↓reduceIte, List.mem_singleton] at hqa
    subst q
    simpa [northShift, pos] using hx

theorem nativeStore_low_face (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeStorePiece μ p s b) (hlo : q.1 0 = -1) :
    q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0 := by
  unfold nativeStorePiece at hq
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
  have hy : 2 ≤ sourceStoreY (delta s b).1 := by
    cases (delta s b).1 <;> simp [sourceStoreY]
  by_cases hc : a.1 = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp [hc] at hqa
    rcases hqa with h | h
    · subst q
      cases p <;> simp [storeBridge, sourceStoreY, pos] at hlo ⊢
    · subst q
      have hrawx : a.1 0 = -1 := by
        rw [hc]
        simpa [northShift, pos] using hlo
      obtain ⟨hz, hne⟩ := rawStore_low_face μ p s b a ha hrawx
      simpa [hc] using northShift_low_face _ hy a.1 hrawx hz hne
  · simp [hc] at hqa
    subst q
    have hrawx : a.1 0 = -1 := by simpa [northShift, pos] using hlo
    obtain ⟨hz, hne⟩ := rawStore_low_face μ p s b a ha hrawx
    exact northShift_low_face _ hy a.1 hrawx hz hne

theorem nativeReturnPath_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeReturnPath μ p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 6 := by
  unfold nativeReturnPath at hq
  obtain ⟨i, _, hqi⟩ := List.mem_flatMap.mp hq
  have hx := returnPoint_x_bounds p (delta s b).1 i
  by_cases hc : crossesDown p (delta s b).1 i
  · simp [hc] at hqi
    rcases hqi with h | h
    · subst q
      simpa [northShift, pos] using hx
    · subst q
      cases p <;> simp [returnBridge, pos]
  · simp [hc] at hqi
    subst q
    simpa [northShift, pos] using hx

theorem nativeReturn_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeReturnPiece μ p s b) :
    3 ≤ q.1 0 ∧ q.1 0 ≤ 7 := by
  unfold nativeReturnPiece at hq
  rcases List.mem_append.mp hq with hpath | htail
  · have hx := nativeReturnPath_x_bounds μ p s b q hpath
    omega
  · obtain ⟨a, ha, heq⟩ := List.mem_map.mp htail
    subst q
    cases p <;> simp [evenLoTail, oddLoTail, pos] at ha ⊢
    · rcases ha with h | h | h <;> subst a <;> simp [pos]
    · subst a; simp [pos]

theorem nativeStation_x_bounds (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeStationPiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 7 := by
  unfold nativeStationPiece at hq
  rcases List.mem_append.mp hq with hpre | hreturn
  · rcases List.mem_append.mp hpre with hreader | hstore
    · have h := reader_geometry μ p s b q hreader
      have hupper := reader_x_upper μ p s b q hreader
      omega
    · have h := nativeStore_x_bounds μ p s b q hstore
      omega
  · have h := nativeReturn_x_bounds μ p s b q hreturn
    omega

theorem nativeStation_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ nativeStationPiece μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  unfold nativeStationPiece at hq
  rcases List.mem_append.mp hq with hpre | hreturn
  · rcases List.mem_append.mp hpre with hreader | hstore
    · exact reader_geometry μ p s b q hreader
    · have hx := nativeStore_x_bounds μ p s b q hstore
      refine ⟨hx.1, by omega, ?_, ?_⟩
      · intro hlow
        exact nativeStore_low_face μ p s b q hstore hlow
      · intro hhigh
        omega
  · have hx := nativeReturn_x_bounds μ p s b q hreturn
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hlow
      omega
    · intro hhigh
      omega

theorem localMoves_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ localMoves μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  change q ∈ stationPiece μ p s b at hq
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hnative | hguide
    · exact nativeStation_geometry μ p s b q hnative
    · exact guide_geometry μ p (delta s b).2 q hguide
  · simp at hfork
    subst q
    simp [pos]

end Tile.Construction.Passes.Delay.Driver



end

-- source: Tile.Construction.Passes.Delay.SegmentReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.SegmentGeometry

/-- An indexed lower label occurs only as the preceding input or current
output of the same keyed lower path. The statement covers both lower shapes. -/
theorem lowerEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (i : Nat)
    (j : Fin (lowerPoints 31 0 first').length) (e : Direction 3)
    (hf : lowerTile μ' p' k' first' 31 0 j e =
      some (.route μ p k (.lowerEdge first i))) :
    μ' = μ ∧ p' = p ∧ k' = k ∧ first' = first ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = lowerIncoming first' j) ∨
       (j.val+1 < (lowerPoints 31 0 first').length ∧ j.val = i ∧
        e = lowerOutgoing first' j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (lowerPoints 31 0 first') (31,8,5)
    (.route μ' p' k' (.lowerStart first'))
    (fun n => .route μ' p' k' (.lowerEdge first' n))
    (some (xm, .west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j e
    (.route μ p k (.lowerEdge first i)) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · simp [hz] at hg
    · simp only [hz,↓reduceIte,Label.route.injEq,RoutePort.lowerEdge.injEq] at hg
      obtain ⟨hμ,hp,hk,hfirst,hi⟩ := hg
      exact ⟨hμ,hp,hk,hfirst,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    simp only [Label.route.injEq,RoutePort.lowerEdge.injEq] at hg
    obtain ⟨hμ,hp,hk,hfirst,hi⟩ := hg
    exact ⟨hμ,hp,hk,hfirst,Or.inr ⟨hn,hi,by simpa [lowerOutgoing,hn] using he⟩⟩
  · simp at hfinal

/-- At the receiving face of an internal edge, the emitting source index
is impossible; the source tile must be the next cell of this exact path. -/
theorem lowerEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length)
    (j : Fin (lowerPoints 31 0 first').length)
    (hf : lowerTile μ' p' k' first' 31 0 j (lowerOutgoing first i).opposite =
      some (.route μ p k (.lowerEdge first i.val))) :
    lowerTile μ' p' k' first' 31 0 j =
      lowerTile μ p k first 31 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hfirst,hin | hout⟩ :=
    lowerEdge_face_source μ μ' p p' k k' first first' i.val j _ hf
  · subst μ'; subst p'; subst k'; subst first'
    have hj : j = ⟨i.val+1,hi⟩ := by
      apply Fin.ext
      change j.val = i.val+1
      omega
    subst j
    rfl
  · subst μ'; subst p'; subst k'; subst first'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- All other route roles are excluded by source label constructors. -/
theorem role_lowerEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) (r : Role k')
    (hf : roleTile μ' p' k' r (lowerOutgoing first i).opposite =
      some (.route μ p k (.lowerEdge first i.val))) :
    roleTile μ' p' k' r = lowerTile μ p k first 31 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | lowerFirst h j => exact lowerEdge_receiver_eq μ μ' p p' k k' first true i hi j hf
  | lowerMiddle h j => exact lowerEdge_receiver_eq μ μ' p p' k k' first false i hi j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
      (prefixFinal μ' p' k') j (.route μ p k (.lowerEdge first i.val))
      (lowerOutgoing first i).opposite (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> simp_all
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> simp_all
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> simp_all
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k (.lowerEdge first i.val))
      (lowerOutgoing first i).opposite (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd
    cases hfinal
    simp [nextLaunch]

/-- Lift source-role uniqueness and station exclusion to the joint family.
The positive member must be an actual route-family tile, not an arbitrary key. -/
theorem delayFamily_fibre_singleton (e : Direction 3) (g : Label)
    (target : PhysicalTile 3 Label)
    (hstation : ∀ t ∈ stationFamily.stock, t e ≠ some g)
    (hrole : ∀ (μ : Mode) (p : Parity) (k : DKey) (r : Role k),
      roleTile μ p k r e = some g → roleTile μ p k r = target)
    (hmem : target ∈ routeFamily.stock) (hface : target e = some g) :
    delayFamily.fibre e (some g) = {target} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    rw [mem_delayFamily_stock_iff] at ht
    rcases ht with ht | ht
    · exact False.elim (hstation t ht hf)
    · obtain ⟨⟨⟨μ,p,s⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile μ p (keyOf s.val) r = t at hr
      rw [← hr] at hf ⊢
      simpa only [Finset.mem_singleton] using hrole μ p (keyOf s.val) r hf
  · intro ht
    have heq : t = target := by simpa using ht
    subst t
    exact ⟨(mem_delayFamily_stock_iff _).mpr (Or.inr hmem),hface⟩

/-- The entire operational family has exactly the next source lower tile
at an internal receiving face; station exclusion is consumed here. -/
theorem delayFamily_lowerEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) :
    delayFamily.fibre (lowerOutgoing first i).opposite
      (some (.route μ p (keyOf s) (.lowerEdge first i.val))) =
      {lowerTile μ p (keyOf s) first 31 0 ⟨i.val+1,hi⟩} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute _ μ p (keyOf s) (.lowerEdge first i.val) t ht
  · intro μ' p' k' r hf
    exact role_lowerEdge_receiver_eq μ μ' p p' (keyOf s) k' first i hi r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    cases first
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerMiddle hs ⟨i.val+1,hi⟩⟩
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerFirst hs ⟨i.val+1,hi⟩⟩
  · rw [← (lower_internal_geometry first i hi).2]
    simpa [lowerTile,lowerIncoming,Tile.Construction.Passes.Delay.West.label] using
        serialTile_incoming_face
      (lowerPoints 31 0 first) (31,8,5)
      (.route μ p (keyOf s) (.lowerStart first))
      (fun n => .route μ p (keyOf s) (.lowerEdge first n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance)))
          ⟨i.val+1,hi⟩

/-- The last west tile is received by the keyed middle fork. The generic
west classifier simultaneously excludes every serial source role. -/
theorem delayFamily_west_arrive_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    delayFamily.fibre xp
      (some (.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive))) =
      {middleForkTile μ p (keyOf s)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noWest xp _ t ht
  · intro μ' p' k' r hf
    obtain ⟨h,j,hr⟩ | ⟨h,hr⟩ :=
      Tile.Construction.Passes.Delay.StructuralWestJoint.role_receiver_west_or_middle μ μ' p p'
          (keyOf s) k' .arrive r hf
    · subst r
      have hw : Tile.Construction.Passes.Delay.West.label μ' p' k'
          (Tile.Construction.Passes.Delay.West.incoming j) =
          Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive := by
        simpa only [roleTile,westTile,(Tile.Construction.Passes.Delay.West.west_faces μ' p' k' j).1,
          Option.map_some,Option.some.injEq,Label.west.injEq] using hf
      exact False.elim (Tile.Construction.Passes.Delay.StructuralWestJoint.incoming_ne_arrive j
        (congrArg Tile.Construction.Passes.Delay.West.WestLabel.port hw))
    · subst r
      have hw : Tile.Construction.Passes.Delay.West.label μ' p' k' .arrive =
          Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive := by
        simpa [roleTile,middleForkTile,xp,xm,zm,zp,Tile.Construction.Passes.Delay.West.label] using
            hf
      have hμ : μ' = μ := congrArg Tile.Construction.Passes.Delay.West.WestLabel.mode hw
      have hp : p' = p := congrArg Tile.Construction.Passes.Delay.West.WestLabel.parity hw
      have hk : k' = keyOf s := congrArg Tile.Construction.Passes.Delay.West.WestLabel.key hw
      subst μ'; subst p'
      simpa only [roleTile,hk]
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily ⟨(μ,p,⟨s,hlive⟩),.middleFork hs⟩
  · simp [middleForkTile,xp,xm,zm,zp,Tile.Construction.Passes.Delay.West.label]

end Tile.Construction.Passes.Delay.SegmentReceivers



end

-- source: Tile.Construction.Passes.Delay.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Driver

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (rawStorePiece μ p s b).map Prod.fst =
      rawStorePositions p b (delta s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hbridge : bridge.1 = pos x y 2) :
    (xs.flatMap fun (q,t) =>
      let translated := (northShift y q, change q t)
      if q = pos x y 2 then [bridge,translated] else [translated]).map Prod.fst =
    (xs.map Prod.fst).flatMap (fun q =>
      if q = pos x y 2 then [pos x y 2,northShift y q]
      else [northShift y q]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rcases a with ⟨q,t⟩
      by_cases hq : q = pos x y 2
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, hbridge, ih]
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, ih]

theorem nativeStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeStorePiece μ p s b).map Prod.fst =
      nativeStorePositions p b (delta s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (delta s b).1) (storeX p)
      (rawStorePiece μ p s b) (changedStoreTile μ p s b)
      (storeBridge μ p s b) rfl

theorem nativeStorePositions_nodup (p : Parity) (b w : Bool) :
    (nativeStorePositions p b w).Nodup := by
  cases p <;> cases b <;> cases w <;>
    decide

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeReturnPiece μ p s b).map Prod.fst =
      nativeReturnPositions p (delta s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath μ p s b).map Prod.fst =
      returnPathPositions p (delta s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (delta s b).1).length)
        (fun i => let q := returnPoint p (delta s b).1 i;
          northShift (sourceStoreY (delta s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile μ p s b)
        (crossesDown p (delta s b).1)
        (returnBridge μ p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

/-- Four parity/write coordinate cases, with no state or tile labels. -/
theorem nativeReturnPositions_nodup (p : Parity) (w : Bool) :
    (nativeReturnPositions p w).Nodup := by
  cases p <;> cases w <;>
    decide

theorem localMoves_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).map Prod.fst =
      stationPositions p b (delta s b).1 := by
  simp only [localMoves, stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, nativeReturn_positions]
  rfl

theorem readerCells_nodup (b : Bool) :
    (readerPositions b).Nodup := by
  cases b <;> decide

theorem guideCells_nodup : guidePositions.Nodup := by
  decide

theorem guideForkPositions_nodup :
    (guidePositions ++ [pos 31 1 0]).Nodup := by
  apply List.Nodup.append guideCells_nodup (by simp)
  apply List.disjoint_left.mpr
  intro q hq hsingle
  simp only [List.mem_singleton] at hsingle
  subst q
  exact (by decide : pos 31 1 0 ∉ guidePositions) hq

theorem readerStore_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeStorePositions p b w) := by
  have hall : (readerPositions b).all (fun q =>
      decide (q ∉ nativeStorePositions p b w)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ nativeStorePositions p b w := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp hall q hq
  exact hnot hq'

theorem disjoint_of_all {xs ys : List (Position 3)}
    (h : xs.all (fun q => decide (q ∉ ys)) = true) :
    List.Disjoint xs ys := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ ys := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq
  exact hnot hq'

theorem readerReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem readerGuideFork_disjoint (b : Bool) :
    List.Disjoint (readerPositions b) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases b <;> decide

theorem storeReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem storePositions_x_upper (p : Parity) (b w : Bool) :
    ∀ q ∈ nativeStorePositions p b w, q 0 ≤ 2 := by
  have h : (nativeStorePositions p b w).all (fun q => decide (q 0 ≤ 2)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem returnPositions_x_upper (p : Parity) (w : Bool) :
    ∀ q ∈ nativeReturnPositions p w, q 0 ≤ 7 := by
  have h : (nativeReturnPositions p w).all (fun q => decide (q 0 ≤ 7)) = true := by
    cases p <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem guideFork_x_lower :
    ∀ q ∈ guidePositions ++ [pos 31 1 0], 8 ≤ q 0 := by
  have h : (guidePositions ++ [pos 31 1 0]).all (fun q => decide (8 ≤ q 0)) = true := by
    decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem storeGuideFork_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hstore hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := storePositions_x_upper p b w q hstore
  omega

theorem returnGuideFork_disjoint (p : Parity) (w : Bool) :
    List.Disjoint (nativeReturnPositions p w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hreturn hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := returnPositions_x_upper p w q hreturn
  omega

theorem stationPositions_nodup (p : Parity) (b w : Bool) :
    (stationPositions p b w).Nodup := by
  simp only [stationPositions, List.append_assoc]
  apply List.Nodup.append (readerCells_nodup b)
  · apply List.Nodup.append (nativeStorePositions_nodup p b w)
    · apply List.Nodup.append (nativeReturnPositions_nodup p w)
        guideForkPositions_nodup (returnGuideFork_disjoint p w)
    · apply List.disjoint_left.mpr
      intro q hstore htail
      rcases List.mem_append.mp htail with hreturn | hguide
      · exact (List.disjoint_left.mp (storeReturn_disjoint p b w)) hstore hreturn
      · exact (List.disjoint_left.mp (storeGuideFork_disjoint p b w)) hstore hguide
  · apply List.disjoint_left.mpr
    intro q hreader htail
    rcases List.mem_append.mp htail with hstore | htail
    · exact (List.disjoint_left.mp (readerStore_disjoint p b w)) hreader hstore
    rcases List.mem_append.mp htail with hreturn | hguide
    · exact (List.disjoint_left.mp (readerReturn_disjoint p b w)) hreader hreturn
    · exact (List.disjoint_left.mp (readerGuideFork_disjoint b)) hreader hguide

/-- The complete station's actual source positions satisfy the driver Nodup
premise without evaluating any tile stock or control-state table. -/
theorem localMoves_positions_nodup
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((localMoves μ p s b).map Prod.fst).Nodup := by
  rw [localMoves_positions]
  exact stationPositions_nodup p b (delta s b).1

end Tile.Construction.Passes.Delay.Positions



end

-- source: Tile.Construction.Passes.Delay.SegmentRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory

/-- The source no-reversal certificate ensures the outgoing assignment is
not masked by the serial constructor's incoming-face test. -/
theorem lower_output_face (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) :
    (lowerMove μ p k first i).2 (lowerOutgoing first i) =
      some (.route μ p k (.lowerEdge first i.val)) := by
  simp only [lowerMove,lowerTile,lowerOutgoing,hi,dite_true]
  apply Tile.Construction.Passes.Delay.SerialClassifier.serialTile_internal_out
  simpa [lowerIncoming,lowerOutgoing,hi] using lower_ports_distinct first i

/-- The final source edge to the west chain is also free of input clobber. -/
theorem lower_final_output (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length)
    (hi : ¬i.val+1 < (lowerPoints 31 0 first).length) :
    (lowerMove μ p k first i).2 xm =
      some (.west (Tile.Construction.Passes.Delay.West.label μ p k .entrance)) := by
  simp only [lowerMove,lowerTile,Tile.Construction.Passes.Delay.West.label]
  apply Tile.Construction.Passes.Delay.SerialClassifier.serialTile_final_out _ _ _ _ _ i hi xm _ rfl
  simpa [lowerIncoming,lowerOutgoing,hi] using lower_ports_distinct first i

theorem lower_other_empty (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) (e : Direction 3)
    (hin : e ≠ lowerIncoming first i) (hout : e ≠ lowerOutgoing first i) :
    (lowerMove μ p k first i).2 e = none := by
  simp only [lowerIncoming] at hin
  by_cases hi : i.val+1 < (lowerPoints 31 0 first).length
  · simp only [lowerOutgoing,hi,dite_true] at hout
    simp [lowerMove,lowerTile,serialTile,hi,hin,hout]
  · simp only [lowerOutgoing,hi,dite_false] at hout
    simp [lowerMove,lowerTile,serialTile,hi,hin,hout]

end Tile.Construction.Passes.Delay.SegmentRoute



end

-- source: Tile.Construction.Passes.Delay.SegmentStarts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentStarts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- A glue excluded from every internal and final output can occur only
at serial index zero, as the declared incoming label. -/
theorem serial_start_source (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label))
    (j : Fin xs.length) (e : Direction 3) (g : Label)
    (hedge : ∀ n, edge n ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g)
    (hf : serialTile xs producer incoming edge finalPort j e = some g) :
    j.val = 0 ∧ incoming = g := by
  obtain ⟨he,hg⟩ | ⟨hn,he,hg⟩ | ⟨hn,hg⟩ :=
    serialTile_face_cases xs producer incoming edge finalPort j e g hf
  · by_cases hz : j.val = 0
    · exact ⟨hz,by simpa only [hz,↓reduceIte] using hg⟩
    · exact False.elim (hedge _ (by simpa only [hz,↓reduceIte] using hg))
  · exact False.elim (hedge _ hg)
  · exact False.elim (hfinal e g hg rfl)

theorem lowerStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (j : Fin (lowerPoints 31 0 first').length)
    (hf : lowerTile μ' p' k' first' 31 0 j zp =
      some (.route μ p k (.lowerStart first))) :
    lowerTile μ' p' k' first' 31 0 j = lowerTile μ p k first 31 0 (lowerZero first) := by
  obtain ⟨hj,hg⟩ := serial_start_source (lowerPoints 31 0 first') (31,8,5)
    (.route μ' p' k' (.lowerStart first'))
    (fun n => .route μ' p' k' (.lowerEdge first' n))
    (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j zp
    (.route μ p k (.lowerStart first)) (by intro n; simp)
    (by intro d l h; cases h; simp) hf
  simp only [Label.route.injEq,RoutePort.lowerStart.injEq] at hg
  obtain ⟨hμ,hp,hk,hfirst⟩ := hg
  subst μ'; subst p'; subst k'; subst first'
  have hidx : j = lowerZero first := Fin.ext hj
  subst j
  rfl

/-- Only the lower source's zero index receives a lowerStart glue on zp. -/
theorem role_lowerStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (r : Role k')
    (hf : roleTile μ' p' k' r zp = some (.route μ p k (.lowerStart first))) :
    roleTile μ' p' k' r = lowerTile μ p k first 31 0 (lowerZero first) := by
  cases r with
  | lowerFirst h j => exact lowerStart_receiver_eq μ μ' p p' k k' first true j hf
  | lowerMiddle h j => exact lowerStart_receiver_eq μ μ' p p' k k' first false j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k') (prefixFinal μ' p' k') j
      (.route μ p k (.lowerStart first)) zp (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h => simp [roleTile,tailForkTile,zp,xp,zm] at hf
  | middleFork h => simp [roleTile,middleForkTile,zp,xp,zm] at hf
  | west h j => simp [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile,zp,xp,xm] at hf
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k (.lowerStart first)) zp
      (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd
    cases hfinal
    simp [nextLaunch]

theorem delayFamily_lowerStart_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (first : Bool) :
    delayFamily.fibre zp (some (.route μ p (keyOf s) (.lowerStart first))) =
      {lowerTile μ p (keyOf s) first 31 0 (lowerZero first)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute zp μ p (keyOf s) (.lowerStart first) t ht
  · intro μ' p' k' r hf
    exact role_lowerStart_receiver_eq μ μ' p p' (keyOf s) k' first r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    cases first
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerMiddle hs (lowerZero false)⟩
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerFirst hs (lowerZero true)⟩
  · have hin : lowerIncoming first (lowerZero first) = zp := by cases first <;> decide
    rw [← hin]
    simpa [lowerTile,lowerIncoming,lowerZero,Tile.Construction.Passes.Delay.West.label] using
      serialTile_incoming_face (lowerPoints 31 0 first) (31,8,5)
        (.route μ p (keyOf s) (.lowerStart first))
        (fun n => .route μ p (keyOf s) (.lowerEdge first n))
        (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance)))
            (lowerZero first)

/-- Both lower shapes exclude the upper-start glue by keyed port tags. -/
theorem lower_ne_upperStart (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (j : Fin (lowerPoints 31 0 first).length) :
    lowerTile μ' p' k' first 31 0 j zm ≠ some (.route μ p k .upperStart) := by
  apply serialTile_ne_face (lowerPoints 31 0 first) (31,8,5)
    (.route μ' p' k' (.lowerStart first))
    (fun n => .route μ' p' k' (.lowerEdge first n))
    (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
    (.route μ p k .upperStart) zm (by simp) (by intro n; simp)
  intro d l h hd
  cases h
  simp

/-- Only head zero receives the final fork's upper-start glue on zm. -/
theorem role_upperStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (r : Role k')
    (hf : roleTile μ' p' k' r zm = some (.route μ p k .upperStart)) :
    roleTile μ' p' k' r = headTile μ p k (nextLaunch μ p k) (-1) 0 headZero := by
  cases r with
  | lowerFirst h j => exact False.elim (lower_ne_upperStart μ μ' p p' k k' true j hf)
  | lowerMiddle h j => exact False.elim (lower_ne_upperStart μ μ' p p' k k' false j hf)
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k') (prefixFinal μ' p' k') j
      (.route μ p k .upperStart) zm (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h => simp [roleTile,tailForkTile,zp,xp,zm] at hf
  | middleFork h => simp [roleTile,middleForkTile,zp,xp,zm] at hf
  | west h j => simp [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile,zm,xp,xm] at hf
  | head h j =>
    obtain ⟨hj,hg⟩ := serial_start_source (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j zm (.route μ p k .upperStart)
      (by intro n; simp) (by intro d l h; cases h; simp [nextLaunch]) hf
    simp only [Label.route.injEq] at hg
    obtain ⟨hμ,hp,hk,hport⟩ := hg
    subst μ'; subst p'; subst k'
    have hidx : j = headZero := Fin.ext hj
    subst j
    rfl

theorem delayFamily_upperStart_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    delayFamily.fibre zm (some (.route μ p (keyOf s) .upperStart)) =
      {headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 headZero} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute zm μ p (keyOf s) .upperStart t ht
  · intro μ' p' k' r hf
    exact role_upperStart_receiver_eq μ μ' p p' (keyOf s) k' r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.head hs headZero⟩
  · have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point (headPoints (-1) 0) headZero)
        (prior (headPoints (-1) 0) (-1,8,5) headZero) = zm := by decide
    rw [← hin]
    simpa [headTile,headZero] using serialTile_incoming_face
      (headPoints (-1) 0) (-1,8,5) (.route μ p (keyOf s) .upperStart)
      (fun n => .route μ p (keyOf s) (.headEdge n))
      (some (zp,nextLaunch μ p (keyOf s))) headZero

end Tile.Construction.Passes.Delay.SegmentStarts



end

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

theorem headPiece_positions (μ : Mode) (p : Parity) (k : DKey)
    (next : Tile.Construction.Passes.Delay.Core.Label) :
    (headPiece μ p k next (-1) 0).map Prod.fst = headGeom := by
  simp [headPiece,headGeom,pointPosition,List.map_map,Function.comp_def]

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.SegmentIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts

theorem sourceMoves_length (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    (sourceMoves μ p s first final).length = 79 := by
  simp [sourceMoves,segmentPiece,lowerPiece,westPiece,lower_length]

/-- The induction enumerates precisely the source list, including its exit. -/
theorem sourceMoves_eq_range (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMoves μ p s first final = (List.range 79).map (sourceMove μ p s first final) := by
  apply List.ext_getElem
  · simp [sourceMoves_length]
  · intro n hn hm
    simp only [List.getElem_map,List.getElem_range]
    simp [sourceMove,List.getElem?_eq_getElem,hn]

theorem map_getD {α β : Type*} (f : α → β) (xs : List α) (n : Nat) (d : α) :
    f ((xs[n]?).getD d) = (((xs.map f)[n]?).getD (f d)) := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem sourceMove_position (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) :
    (sourceMove μ p s first final n).1 = segmentPosition first final n := by
  unfold sourceMove
  rw [map_getD Prod.fst]
  simp only [sourceMoves,List.map_append,segmentPiece_positions,List.map_singleton]
  cases final <;> rfl

/-- Source-index lookup for all lower cells at once. -/
theorem sourceMove_lower (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (i : Fin (lowerPoints 31 0 first).length) :
    sourceMove μ p s first final i.val = lowerMove μ p (keyOf s) first i := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,List.finRange,List.getElem?_ofFn,i.isLt,lowerMove,lowerPosition]

theorem sourceMove_west (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (i : Fin 30) :
    sourceMove μ p s first final (47+i.val) =
      (pos (29-(i.val : Int)) 8 5,westTile μ p (keyOf s) i) := by
  have h47 : ¬47+i.val < 47 := by omega
  have h77 : 47+i.val < 77 := by omega
  have h78 : 47+i.val < 78 := by omega
  have hlow : (lowerPiece μ p (keyOf s) first 31 0).length = 47 := by
    simp [lowerPiece,lower_length]
  have hwest : (westPiece μ p (keyOf s) 31 0).length = 30 := by simp [westPiece]
  simp only [sourceMove,sourceMoves,segmentPiece,List.getElem?_append,
    List.length_append,List.length_cons,List.length_nil,hlow,hwest]
  simp only [show 47+30+1 = 78 by decide,show 47+30 = 77 by decide,
    h78,h77,h47,↓reduceIte,Nat.add_sub_cancel_left]
  simp only [westPiece,List.getElem?_map,List.finRange,List.getElem?_ofFn,
    i.isLt,↓reduceDIte,Option.map_some,Option.getD_some]
  rfl

theorem sourceMove_fork (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMove μ p s first final 77 = (pos (-1) 8 5,middleForkTile μ p (keyOf s)) := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,lower_length]

theorem sourceMove_exit (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMove μ p s first final 78 = segmentExitMove μ p s final := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,lower_length]

/-- The exact source list and selected exit inherit the coordinate Nodup
certificate; no separate abstract position list is supplied by the caller. -/
theorem sourceMoves_nodup (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    ((sourceMoves μ p s first final).map Prod.fst).Nodup := by
  simp only [sourceMoves,List.map_append,segmentPiece_positions,List.map_singleton]
  have he : (segmentExitMove μ p s final).1 =
      (if final then pos (-1) 8 6 else pos (-1) 8 4) := by cases final <;> rfl
  rw [he]
  exact segment_exit_nodup first final

/-- Distinct valid indices cannot collide in the actual source route. -/
theorem sourceMove_position_injective (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (i j : Nat) (hi : i < 79) (hj : j < 79)
    (heq : (sourceMove μ p s first final i).1 = (sourceMove μ p s first final j).1) :
    i = j := by
  have hi' : i < (sourceMoves μ p s first final).length := by simpa [sourceMoves_length] using hi
  have hj' : j < (sourceMoves μ p s first final).length := by simpa [sourceMoves_length] using hj
  simp only [sourceMove,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj',Option.getD_some]
      at heq
  have hnodup := sourceMoves_nodup μ p s first final
  apply (hnodup.getElem_inj_iff (hi := by simpa only [List.length_map] using hi')
    (hj := by simpa only [List.length_map] using hj')).mp
  rw [List.getElem_map,List.getElem_map]
  exact heq

end Tile.Construction.Passes.Delay.SegmentIndexed



end

-- source: Tile.Construction.Passes.Delay.HeadGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

/-- The head plus the next-generation LU has no repeated position. -/
theorem head_exit_nodup : (headGeom ++ [pos (-1) 18 1]).Nodup := by decide

/-- The initial reset-fork parent is separate from the entire route. -/
theorem head_parent_fresh : pos (-1) 8 5 ∉ headGeom ++ [pos (-1) 18 1] := by decide

end Tile.Construction.Passes.Delay.HeadGeometry



end

-- source: Tile.Construction.Passes.Delay.SegmentIndexedGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentIndexedGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentIndexed

theorem segmentPosition_eq (first final : Bool) (n : Nat) (hn : n < 79) :
    segmentPosition first final n = indexedPosition first final n := by
  -- Projection is independent of control; instantiate the universal source
  -- lookup theorem once, then discard its tile component.
  rw [← sourceMove_position .D .even Tile.Construction.Passes.Delay.Control.initial first final n]
  by_cases hl : n < (lowerPoints 31 0 first).length
  · rw [sourceMove_lower .D .even Tile.Construction.Passes.Delay.Control.initial first final ⟨n,hl⟩]
    simp only [Tile.Construction.Passes.Delay.SegmentRoute.lowerMove,indexedPosition,hl,dite_true]
  · have hn47 : ¬n < 47 := by simpa only [lower_length] using hl
    by_cases hw : n < 77
    · have hi : n-47 < 30 := by omega
      have he : 47+(n-47) = n := by omega
      have hlookup := sourceMove_west .D .even Tile.Construction.Passes.Delay.Control.initial first
          final ⟨n-47,hi⟩
      simp only [he] at hlookup
      rw [hlookup]
      simp only [indexedPosition,hl,dite_false,hw,ite_true]
    · have hc : n = 77 ∨ n = 78 := by omega
      rcases hc with rfl | rfl
      · rw [sourceMove_fork]
        simp [indexedPosition,lower_length]
      · rw [sourceMove_exit]
        cases final <;> simp [indexedPosition,lower_length,segmentExitMove]

theorem lower_edge_geometry (first final : Bool) :
    ∀ n : Fin 47,
      nbr (indexedPosition first final n.val) (segmentOutput first final n.val) =
        indexedPosition first final (n.val+1) ∧
      nbr (indexedPosition first final n.val) (segmentInput first n.val) =
        (if n.val = 0 then pos 31 8 5 else indexedPosition first final (n.val-1)) := by
  cases first <;> cases final <;> decide

theorem west_fork_edge_geometry (first final : Bool) :
    ∀ n : Fin 31,
      nbr (indexedPosition first final (47+n.val)) (segmentOutput first final (47+n.val)) =
        indexedPosition first final (47+n.val+1) ∧
      nbr (indexedPosition first final (47+n.val)) (segmentInput first (47+n.val)) =
        indexedPosition first final (47+n.val-1) := by
  cases first <;> cases final <;> decide

/-- Every edge of the exact indexed source list has its intended unit
neighbor and occupied predecessor, including the selected exit. -/
theorem segment_edge_geometry (first final : Bool) (n : Nat) (hn : n < 78) :
    nbr (segmentPosition first final n) (segmentOutput first final n) =
      segmentPosition first final (n+1) ∧
    nbr (segmentPosition first final n) (segmentInput first n) =
      (if n = 0 then pos 31 8 5 else segmentPosition first final (n-1)) := by
  rw [segmentPosition_eq first final n (by omega),
    segmentPosition_eq first final (n+1) (by omega),
    segmentPosition_eq first final (n-1) (by omega)]
  by_cases hl : n < 47
  · exact lower_edge_geometry first final ⟨n,hl⟩
  · have hw : n-47 < 31 := by omega
    have he : 47+(n-47) = n := by omega
    simpa only [he,show n ≠ 0 by omega,↓reduceIte] using
      west_fork_edge_geometry first final ⟨n-47,hw⟩

theorem lower_initial_vacant (first final : Bool) :
    ∀ n : Fin 47, indexedPosition first final n.val ∉ segmentInitial final := by
  cases first <;> cases final <;> decide

theorem west_fork_exit_initial_vacant (first final : Bool) :
    ∀ n : Fin 32, indexedPosition first final (47+n.val) ∉ segmentInitial final := by
  cases first <;> cases final <;> decide

theorem segment_initial_vacant (first final : Bool) (n : Nat) (hn : n < 79) :
    segmentPosition first final n ∉ segmentInitial final := by
  rw [segmentPosition_eq first final n hn]
  by_cases hl : n < 47
  · exact lower_initial_vacant first final ⟨n,hl⟩
  · have hw : n-47 < 32 := by omega
    have he : 47+(n-47) = n := by omega
    simpa only [he] using west_fork_exit_initial_vacant first final ⟨n-47,hw⟩

end Tile.Construction.Passes.Delay.SegmentIndexedGeometry



end

-- source: Tile.Construction.Passes.Delay.StageBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StageBoxes

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Positions

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageNear

/-- A collision belongs to both clipped lists. -/
theorem apart_of_clip (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B)
    (h : NearApart (clip RB m n A) (clip RA (-m) (-n) B) m n) :
    NearApart A B m n := by
  intro q hq r hr heq
  apply h q (List.mem_filter.mpr ⟨hq,?_⟩) r (List.mem_filter.mpr ⟨hr,?_⟩) heq
  · simp only [decide_eq_true_eq]
    rw [heq]
    exact hB r hr
  · simp only [decide_eq_true_eq]
    have hback : Position.translate (pos (32 * -m) (17 * -n) 0) r = q := by
      rw [← heq]
      funext i
      fin_cases i <;> simp [Position.translate_apply,pos] <;> ring
    rw [hback]
    exact hA q hq

theorem segment_rect (first : Bool) : Encloses segmentRect (segmentPositions first) := by
  unfold Encloses
  cases first <;> decide

theorem head_rect : Encloses headRect headGeom := by
  unfold Encloses
  decide

/-- Disjoint x intervals suffice at any generation offset. -/
theorem apart_of_x (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B) (hx : RB.xhi < RA.xlo + 32*m) :
    NearApart A B m n := by
  intro q hq r hr heq
  have ha := hA q hq
  have hb := hB r hr
  have he := congrFun heq 0
  simp only [InRect] at ha hb
  simp [Position.translate_apply,pos] at he
  omega

/-- Same-generation segments do not reach west beyond the reset head. -/
theorem segment_same_head_apart (first : Bool) (m : Int) (hm : m = 0 ∨ m = 1) :
    NearApart (segmentPositions first) headGeom m 0 := by
  rcases hm with rfl | rfl
  · apply apart_of_clip _ _ segmentRect headRect _ _ (segment_rect first) head_rect
    unfold NearApart
    cases first <;> decide
  · exact apart_of_x _ _ _ _ _ _ (segment_rect first) head_rect (by decide)

end Tile.Construction.Passes.Delay.StageBoxes



end

-- source: Tile.Construction.Passes.Delay.SegmentConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.Construction.Passes.Delay.SegmentIndexedGeometry

open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.Inventory

/-- Every future source position is vacant at the current driver cut. -/
theorem source_future_vacant (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n m : Nat) (hnm : n ≤ m) (hm : m < 79) :
    (sourceMove μ p s first final m).1 ∉ segmentOccupied μ p s first final n := by
  intro h
  rcases Finset.mem_union.mp h with hinit | hprefix
  · rw [sourceMove_position] at hinit
    exact segment_initial_vacant first final m hm hinit
  · obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hprefix
    have hjn : j < n := Finset.mem_range.mp hj
    have hidx := sourceMove_position_injective μ p s first final j m (by omega) hm heq
    omega

/-- The input neighbor is the initial fork parent or the immediately
preceding source cell, already present in the accumulated cut. -/
theorem source_predecessor_occupied (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    nbr (sourceMove μ p s first final n).1 (segmentInput first n) ∈
      segmentOccupied μ p s first final n := by
  rw [sourceMove_position,(segment_edge_geometry first final n hn).2]
  by_cases hz : n = 0
  · simp only [hz,ite_true]
    apply Finset.mem_union.mpr
    left
    simp [segmentInitial]
  · simp only [hz,ite_false]
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_image.mpr
    refine ⟨n-1,Finset.mem_range.mpr (by omega),?_⟩
    exact sourceMove_position μ p s first final (n-1)

/-- Indexed incoming sets are the family fibre when the source face has
positive glue strength. -/
theorem indexedIncoming_singleton (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (tile target : PhysicalTile 3 Label) (out : Direction 3) (g : Label)
    (hface : tile out = some g)
    (hfibre : delayFamily.fibre out.opposite (some g) = {target}) :
    indexedIncoming S (canonicalIndex S.tileSet) tile out = {target} := by
  simp only [indexedIncoming,hface,hpositive,↓reduceIte]
  ext t
  rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
    (canonicalIndex_checkB S.tileSet) (out.opposite,some g) t]
  rw [hstock,← Tile.Construction.Family.Family.mem_fibre,hfibre]

/-- Every source output has exactly its indexed next tile as receiver.
The internal ranges share one proof each; only the three source splices
and selected fork exit require boundary cases. -/
theorem source_edge_receiver (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    ∃ g : Label,
      (sourceMove μ p s first final n).2 (segmentOutput first final n) = some g ∧
      delayFamily.fibre (segmentOutput first final n).opposite (some g) =
        {(sourceMove μ p s first final (n+1)).2} := by
  by_cases hl : n < (lowerPoints 31 0 first).length
  · let i : Fin (lowerPoints 31 0 first).length := ⟨n,hl⟩
    have hout : segmentOutput first final n = lowerOutgoing first i := by
      simp [segmentOutput,hl,i]
    rw [hout,sourceMove_lower μ p s first final i]
    by_cases hnext : n+1 < (lowerPoints 31 0 first).length
    · rw [sourceMove_lower μ p s first final ⟨n+1,hnext⟩]
      exact ⟨.route μ p (keyOf s) (.lowerEdge first n),
        lower_output_face μ p (keyOf s) first i hnext,
        delayFamily_lowerEdge_fibre μ p s hs first i hnext⟩
    · have hn46 : n = 46 := by have hlen := lower_length first; omega
      have hdir : lowerOutgoing first i = xm := by simp [lowerOutgoing,i,hnext]
      rw [hdir]
      have hnextMove := sourceMove_west μ p s first final ⟨0,by decide⟩
      simp only [Nat.add_zero] at hnextMove
      rw [hn46,hnextMove]
      refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance),
        lower_final_output μ p (keyOf s) first i hnext,?_⟩
      simpa [Tile.Construction.Passes.Delay.West.incoming,xm,xp,Direction.opposite,
          AxisSign.opposite] using
        Tile.Construction.Passes.Delay.StructuralWestJoint.delayFamily_west_fibre μ p s
            ⟨0,by decide⟩ hs
  · have hn47 : 47 ≤ n := by have hlen := lower_length first; omega
    by_cases hw : n < 77
    · let i : Fin 30 := ⟨n-47,by omega⟩
      have he : n = 47+i.val := by dsimp [i]; omega
      have hout : segmentOutput first final n = xm := by simp [segmentOutput,hl,hw]
      rw [hout,he,sourceMove_west μ p s first final i]
      by_cases hi : i.val+1 < 30
      · have hadd : 47+i.val+1 = 47+(i.val+1) := by omega
        rw [hadd,sourceMove_west μ p s first final ⟨i.val+1,hi⟩]
        refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s)
          (Tile.Construction.Passes.Delay.West.incoming ⟨i.val+1,hi⟩)),?_,?_⟩
        · have hf := (Tile.Construction.Passes.Delay.West.west_edge_matches μ p (keyOf s) i
            hi).trans
            (Tile.Construction.Passes.Delay.West.west_faces μ p (keyOf s) ⟨i.val+1,hi⟩).1
          simp only [westTile,hf,Option.map_some]
        · simpa [xm,xp,Direction.opposite,AxisSign.opposite] using
            Tile.Construction.Passes.Delay.StructuralWestJoint.delayFamily_west_fibre
            μ p s ⟨i.val+1,hi⟩ hs
      · have hi29 : i = ⟨29,Nat.lt_succ_self 29⟩ := by
          apply Fin.ext
          change i.val = 29
          have h := i.isLt
          omega
        simp only [hi29,Fin.val_mk]
        rw [show (47 : Nat)+29+1 = 77 by omega,sourceMove_fork]
        refine ⟨.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive),?_,?_⟩
        · simp only [westTile,Tile.Construction.Passes.Delay.West.west_last_out,Option.map_some]
        · simpa [xm,xp,Direction.opposite,AxisSign.opposite] using delayFamily_west_arrive_fibre μ p
            s hs
    · have hn77 : n = 77 := by omega
      subst n
      rw [sourceMove_fork,sourceMove_exit]
      cases final
      · refine ⟨.route μ p (keyOf s) (.lowerStart false),?_,?_⟩
        · simp [segmentOutput,lower_length,middleForkTile,xp,zm,zp]
        · simpa [segmentOutput,lower_length,segmentExitMove,zm,zp,Direction.opposite,
            AxisSign.opposite] using
            delayFamily_lowerStart_fibre μ p s hs false
      · refine ⟨.route μ p (keyOf s) .upperStart,?_,?_⟩
        · simp [segmentOutput,lower_length,middleForkTile,xp,zm,zp]
        · simpa [segmentOutput,lower_length,segmentExitMove,zm,zp,Direction.opposite,
            AxisSign.opposite] using
            delayFamily_upperStart_fibre μ p s hs

/-- Every nonselected face is empty or blocked by the exact accumulated
cut. At the middle fork, the carried guard blocks its unselected exit. -/
theorem source_other_blocked (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n < 78) (d : Direction 3)
    (hout : d ≠ segmentOutput first final n) :
    nbr (sourceMove μ p s first final n).1 d ∈ segmentOccupied μ p s first final n ∨
      (sourceMove μ p s first final n).2 d = none := by
  by_cases hin : d = segmentInput first n
  · left; subst d
    exact source_predecessor_occupied μ p s first final n hn
  · by_cases hl : n < (lowerPoints 31 0 first).length
    · right
      rw [sourceMove_lower μ p s first final ⟨n,hl⟩]
      apply lower_other_empty
      · simpa only [segmentInput,hl,dite_true] using hin
      · simpa only [segmentOutput,hl,dite_true] using hout
    · have hn47 : 47 ≤ n := by have hlen := lower_length first; omega
      have hxp : d ≠ xp := by simpa only [segmentInput,hl,dite_false] using hin
      by_cases hw : n < 77
      · right
        let i : Fin 30 := ⟨n-47,by omega⟩
        have he : 47+i.val = n := by dsimp [i]; omega
        have hm := sourceMove_west μ p s first final i
        rw [he] at hm
        rw [hm]
        have hxm : d ≠ xm := by simpa only [segmentOutput,hl,dite_false,hw,ite_true] using hout
        simp [westTile,Tile.Construction.Passes.Delay.West.westTile,hxp,hxm]
      · have hn77 : n = 77 := by omega
        subst n
        rw [sourceMove_fork]
        have hsel : d ≠ (if final then zp else zm) := by
          simpa [segmentOutput,lower_length] using hout
        by_cases hguard : d = (if final then zm else zp)
        · left
          subst d
          have hg : nbr (pos (-1) 8 5) (if final then zm else zp) =
              (if final then pos (-1) 8 4 else pos (-1) 8 6) := by cases final <;> decide
          rw [hg]
          apply Finset.mem_union.mpr
          left
          simp [segmentInitial]
        · right
          cases final <;> simp_all [middleForkTile]

/-- One local step for an arbitrary source segment index, with all cut
premises discharged by actual prefix occupancy. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    LocalStepOK S (canonicalIndex S.tileSet) (segmentOccupied μ p s first final n)
      ⟨sourceMove μ p s first final n,segmentOutput first final n,
        sourceMove μ p s first final (n+1)⟩ := by
  refine ⟨?_,source_future_vacant μ p s first final n (n+1) (by omega) (by omega),?_,?_⟩
  · simpa only [sourceMove_position] using (segment_edge_geometry first final n hn).1
  · obtain ⟨g,hface,hfibre⟩ := source_edge_receiver μ p s hs first final n hn
    exact indexedIncoming_singleton S hstock hpositive _ _ _ g hface hfibre
  · intro d hd
    obtain hblocked | hempty := source_other_blocked μ p s first final n hn d hd
    · exact Or.inl hblocked
    · right
      simp [indexedIncoming,hempty]

/-- The complete actual reset segment, including its selected exit, is a
route from the exact parent/guard cut. One indexed induction covers all 79
placements; no external vacancy, Nodup or receiver premises are carried. -/
theorem segment_route_ok (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (segmentInitial final)
      (segmentPiece μ p (keyOf s) first 31 0 ++ [segmentExitMove μ p s final]) := by
  change RouteOK S (canonicalIndex S.tileSet) (segmentInitial final)
    (sourceMoves μ p s first final)
  rw [sourceMoves_eq_range]
  have h := indexed_range_route S (canonicalIndex S.tileSet)
    (sourceMove μ p s first final) (segmentOccupied μ p s first final) 79
    (fun k => rangeOccupied_succ _ _ k)
    (fun k hk => ⟨segmentOutput first final k,
      source_localStep S hstock hpositive μ p s hs first final k (by omega)⟩)
    79 0 (by omega)
  have hzero : segmentOccupied μ p s first final 0 = segmentInitial final := by
    simp [segmentOccupied,rangeOccupied]
  have hrange : List.range' 0 79 = List.range 79 := by decide
  simpa only [hzero,hrange] using h

end Tile.Construction.Passes.Delay.SegmentConsumer



end

-- source: Tile.Construction.Passes.Delay.RouteDriver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.RouteDriver

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.Construction.Passes.Delay.SegmentConsumer Tile.Construction.Passes.Delay.Inventory

theorem lower_boundary_bounds (first : Bool) :
    ∀ i : Fin (lowerPoints 31 0 first).length,
      -1 ≤ lowerPosition first i 0 ∧ lowerPosition first i 0 ≤ 32 ∧
      (lowerPosition first i 0 ≤ 0 → lowerPosition first i 2 = 5) ∧
      (31 ≤ lowerPosition first i 0 → lowerPosition first i 2 ≠ 5) := by
  cases first <;> decide

/-- Only z=5 occurs on the low x boundary; z=5 is absent on the high
boundary. Along with x bounds, this separates translated adjacent segments. -/
theorem segment_boundary_bounds (first : Bool) (q : Position 3)
    (hq : q ∈ segmentPositions first) :
    -1 ≤ q 0 ∧ q 0 ≤ 32 ∧ (q 0 ≤ 0 → q 2 = 5) ∧ (31 ≤ q 0 → q 2 ≠ 5) := by
  simp only [segmentPositions,List.mem_append,or_assoc] at hq
  rcases hq with hlow | hwest | hfork
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hlow
    exact lower_boundary_bounds first i
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hwest
    have hib : (i.val : Int) ≤ 29 := by exact_mod_cast (show i.val ≤ 29 by omega)
    have hia : (0 : Int) ≤ i.val := by exact_mod_cast Nat.zero_le i.val
    dsimp [pos]
    omega
  · simp only [List.mem_singleton] at hfork
    subst q
    decide

theorem template_bounds (μ : Mode) (p : Parity) (s : DState)
    (first b : Bool) (q : PhysicalMove 3 Label)
    (hq : q ∈ (routeDriver μ p s).template first b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 32 ∧ (q.1 0 ≤ 0 → q.1 2 = 5) ∧
      (31 ≤ q.1 0 → q.1 2 ≠ 5) := by
  have hp := List.mem_map_of_mem (f := Prod.fst) hq
  change q.1 ∈ (segmentPiece μ p (keyOf s) first 31 0).map Prod.fst at hp
  rw [segmentPiece_positions] at hp
  exact segment_boundary_bounds first q.1 hp

set_option backward.isDefEq.respectTransparency false in
/-- The exact structural counterpart of the reset-route consumer's seven
Driver obligations. Its key is witnessed by the actual source DState. -/
theorem route_obligations (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    (routeDriver μ p s).Obligations S (canonicalIndex S.tileSet) where
  head_first := by
    intro first b
    have hn : 0 < (lowerPoints 31 0 first).length := by rw [lower_length]; decide
    have hh : (lowerPiece μ p (keyOf s) first 31 0).head? =
        some (lowerMove μ p (keyOf s) first (lowerZero first)) := by
      simp [lowerPiece,List.head?_map,List.head?_eq_getElem?,List.finRange,
        List.getElem?_ofFn,hn,lowerMove,lowerPosition,lowerZero]
    simpa [routeDriver,segmentPiece,List.head?_append,hh] using hh
  nodup := by
    intro first b final hlive
    exact sourceMoves_nodup μ p s first final
  route := by
    intro first b final hlive
    have h := segment_route_ok S hstock hpositive μ p s hs first final
    have hc : (routeDriver μ p s).carried first b final ∪
        (routeDriver μ p s).parent first b final = segmentInitial final := by
      ext q
      simp [routeDriver,segmentInitial,or_comm]
    rw [hc]
    exact h
  exit_nonfinal := by
    intro first b b'
    change lowerMove μ p (keyOf s) false (lowerZero false) =
      translateMove (pos 32 0 0) (segmentExitMove μ p s false)
    simp only [lowerMove,segmentExitMove,Bool.false_eq_true,ite_false,translateMove]
    congr 1
    ext i
    fin_cases i <;> decide
  parent_produced := by
    intro first b b' final q hq
    change q ∈ ({pos 31 8 5} : Finset (Position 3)) at hq
    simp only [Finset.mem_singleton] at hq
    subst q
    refine ⟨(pos (-1) 8 5,middleForkTile μ p (keyOf s)),?_,?_⟩
    · change _ ∈ segmentPiece μ p (keyOf s) first 31 0
      simp [segmentPiece]
    · change pos 31 8 5 = Position.translate (pos 32 0 0) (pos (-1) 8 5)
      ext i
      fin_cases i <;> decide
  separated := by
    intro j hj first b first' b' q hq q' hq' heq
    obtain ⟨hlo,hhi,hleft,hright⟩ := template_bounds μ p s first b q hq
    obtain ⟨hlo',hhi',hleft',hright'⟩ := template_bounds μ p s first' b' q' hq'
    have hx := congrFun heq 0
    have hz := congrFun heq 2
    simp [Position.translate_apply,Driver.origin_apply,routeDriver,pos] at hx hz
    have hj' : (1 : Int) ≤ j := by exact_mod_cast hj
    have hlow : q.1 0 ≤ 0 := by omega
    have hhigh : 31 ≤ q'.1 0 := by omega
    exact hright' hhigh (by have h := hleft hlow; omega)
  exit_separated := by
    intro j hj first b first' b' hlive q hq heq
    obtain ⟨hlo,hhi,hleft,hright⟩ := template_bounds μ p s first b q hq
    have hx := congrFun heq 0
    simp [Position.translate_apply,Driver.origin_apply,routeDriver,segmentExitMove,pos] at hx
    have hj' : (1 : Int) ≤ j := by exact_mod_cast hj
    omega

end Tile.Construction.Passes.Delay.RouteDriver



end

-- source: Tile.Construction.Passes.Delay.Stage
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Construction.Passes.Delay.StageBoxes

open Tile.Construction.Passes.Delay.StageNear

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey isOutPhase)

theorem route_origin (μ : Mode) (p : Parity) (key : DState) (k : ℕ) :
    (routeDriver μ p key).origin k = ofs (32 * k) 0 := by
  funext i
  rw [Driver.origin_apply]
  fin_cases i <;> simp [routeDriver, Tile.Construction.Passes.Delay.RouteDriver.routeDriver,
                      pos] <;> ring

section Keys

variable {w : List Bool}

end Keys

section Cells

variable (p0 : Parity) (w : List Bool)

end Cells

section Apart

variable {p0 : Parity} {w : List Bool} {c : Position 3} {g g' : ℕ}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end Apart

end Tile.Construction.Passes.Delay.Stage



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

-- source: Tile.Construction.Reset.Nodup
section

set_option autoImplicit false

namespace Tile.Construction.Reset.Nodup

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

/-- Position distinctness needs only local template distinctness and geometric
separation; route and inventory certificates play no part. -/
theorem pass_positions_nodup_of_geometry
    {d : ℕ} {A : Type} [DecidableEq A]
    (S : System d A) (G : Driver d A)
    (hlocal : ∀ s b, ((G.template s b).map Prod.fst).Nodup)
    (hseparated : ∀ j, 1 ≤ j → ∀ s b s' b',
      ∀ q ∈ G.template s b, ∀ q' ∈ G.template s' b',
      Position.translate (G.origin j) q.1 ≠ q'.1) :
    ∀ s w, ((G.passSchedule S s w).map (fun pl => pl.position)).Nodup := by
  intro s w
  induction w generalizing s with
  | nil =>
      simp [Tile.Construction.Passes.Driver.Driver.passSchedule]
  | cons b w ih =>
      change ((G.stationSchedule S s b w.length ++
        G.passSchedule S (G.step s b) w).map
          (fun pl => pl.position)).Nodup
      rw [List.map_append, List.nodup_append]
      refine ⟨?_, ih (G.step s b), ?_⟩
      · have hloc := hlocal s b
        have ht := hloc.map (Position.translate_injective (G.origin w.length))
        simpa only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
            Tile.Construction.Passes.Driver.Driver.placed,
          List.map_map, Function.comp_def,
          Move.toPlacement_position, translateMove] using ht
      · intro x hx y hy he
        have hleft :
            ∃ u ∈ G.template s b,
              x = Position.translate (G.origin w.length) u.1 := by
          simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
              Tile.Construction.Passes.Driver.Driver.placed,
            List.map_map] at hx
          obtain ⟨u, hu, hx⟩ := List.mem_map.mp hx
          exact ⟨u, hu, by
            simpa only [Function.comp_def,
              Move.toPlacement_position, translateMove] using hx.symm⟩
        obtain ⟨pl, hpl, hpy⟩ := List.mem_map.mp hy
        obtain ⟨t, ht, u', hu', hplu⟩ :=
          (G.mem_passSchedule S (G.step s b) w pl).mp hpl
        have hright : y = Position.translate (G.origin t.2.2.length) u'.1 := by
          calc
            y = pl.position := hpy.symm
            _ = Position.translate (G.origin t.2.2.length) u'.1 := by
              rw [hplu]
              rfl
        obtain ⟨u, hu, hleft'⟩ := hleft
        have hlen := G.stations_length_lt (G.step s b) w t ht
        have hj : 1 ≤ w.length - t.2.2.length := by omega
        have hsum :
            t.2.2.length + (w.length - t.2.2.length) = w.length := by omega
        have hpos :
            Position.translate (G.origin (w.length - t.2.2.length)) u.1 =
              u'.1 := by
          apply Position.translate_injective (G.origin t.2.2.length)
          calc
            Position.translate (G.origin t.2.2.length)
                (Position.translate (G.origin (w.length - t.2.2.length)) u.1) =
              Position.translate (G.origin (t.2.2.length +
                (w.length - t.2.2.length))) u.1 :=
                (G.translate_origin_add _ _ _).symm
            _ = Position.translate (G.origin w.length) u.1 := by rw [hsum]
            _ = Position.translate (G.origin t.2.2.length) u'.1 :=
                hleft'.symm.trans (he.trans hright)
        exact (hseparated _ hj s b t.1 t.2.1 u hu u' hu') hpos

/-- All stations of a driver with universal separation write different cells,
without any entry-state satisfiability or run existence. -/
theorem pass_positions_nodup
    {d : ℕ} {A : Type} [DecidableEq A]
    (S : System d A) (G : Driver d A)
    (index : PortIndex d A) (O : G.Obligations S index) :
    ∀ s w, ((G.passSchedule S s w).map (fun pl => pl.position)).Nodup := by
  apply pass_positions_nodup_of_geometry S G
  · intro s b
    have h := O.nodup s b false (by intro hf; cases hf)
    exact (List.nodup_append.mp
      (show ((G.template s b).map Prod.fst ++
        ([G.exit s b false].map Prod.fst)).Nodup by
          simpa only [List.map_append] using h)).1
  · exact O.separated

end Tile.Construction.Reset.Nodup



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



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

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Passes.Delay.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube)

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

/-- The continuing route without its prefix (`delayTail`'s moves). -/
theorem drop_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0 L).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32 * (L : ℤ) - 1) 0
            k).length =
      [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  have hx : (32 * (L : ℤ) - 1) = 0 - 1 + 32 * (L : ℤ) := by ring
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
  rw [hx, List.append_assoc, List.append_assoc, List.append_assoc]
  apply List.drop_left'
  simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece]

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Passes.Lift.CopyConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent ents P3 parentC)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx stations liftSt liftPass)

open Tile.Construction.Passes.Lift.PaintLiftGeom (tabOdd cellOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

noncomputable section

/-- Native placement preserves distinct source positions. -/
theorem placed_positions_nodup (f : NativeFrame) (ms :
    List Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (h : (ms.map Prod.fst).Nodup) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f ms).map Prod.fst).Nodup := by
  have hf : Function.Injective f.place := by
    intro u v h
    apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
    exact add_left_cancel h
  simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def] using
      h.map hf

end

end Tile.Construction.Passes.Lift.CopyConsistent



end

-- source: Tile.Construction.Passes.Delay.ReturnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece)

open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap)

noncomputable section

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

theorem lowerPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    lowerPiece μ p k first x 0 =
      (lowerPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [lowerPiece, lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints 31 0 first).length := by
      simpa [lowerPiece, lowerPoints_length] using hi
    have hpts := lowerPoints_shiftX first 31 (x-31)
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [lowerPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact lowerTile_eq μ p k first x
        ⟨i, by simpa only [lowerPoints_length first x] using hbase⟩

theorem westPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) :
    westPiece μ p k x 0 =
      (westPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westPiece]
  · intro i hi hj
    simp only [westPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;> simp [translateMove, pos,
        Position.translate_apply] <;> ring
    · rfl

theorem segmentPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    segmentPiece μ p k first x 0 =
      (segmentPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  simp only [segmentPiece, List.map_append, List.map_singleton]
  rw [lowerPiece_shift, westPiece_shift]
  congr 1
  apply congrArg List.singleton
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove, pos, Position.translate] <;> ring
  · rfl

end

end Tile.Construction.Passes.Delay.ReturnParents



end

-- source: Tile.Construction.Passes.Delay.ReturnConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece NativeFrame StringMove)

open Tile.Construction.Intake.DeliveryMoves (placed)

theorem translate_zero (q : Position 3) :
    Position.translate (pos 0 0 0) q = q := by
  funext d
  fin_cases d <;> simp [Position.translate_apply,pos]

theorem station_positions_eq (μ : Mode) (p : Parity) (s : DState)
    (first : Bool) (m : Nat) :
    (((Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).stationSchedule
      refDly first false m).map (fun pl => pl.position)) =
    ((segmentPiece μ p (keyOf s) first
      (-1 + 32 * ((m + 1 : Nat) : Int)) 0).map Prod.fst) := by
  have ho := Tile.Construction.Passes.Delay.Stage.route_origin μ p s m
  have hoff :
      pos ((-1 + 32 * ((m + 1 : Nat) : Int)) - 31) 0 0 =
        (Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).origin m := by
    rw [ho]
    funext d
    fin_cases d <;>
      simp [Tile.Construction.Passes.Delay.Stage.ofs, pos] <;> omega
  simp only [Driver.stationSchedule, Driver.placed, List.map_map,
    Function.comp_def, Move.toPlacement_position]
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift]
  rw [hoff]
  simp only [List.map_map,Function.comp_def,Tile.Construction.Passes.Delay.RouteDriver.routeDriver]

theorem scheduled_segments_positions (μ : Mode) (p : Parity)
    (s : DState) (L : Nat) :
    ∀ m : Nat, m ≤ L →
      (((Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).passSchedule
        refDly (decide (m = L)) (List.replicate m false)).map
          (fun pl => pl.position)) =
      (((List.range m).reverse.flatMap fun i =>
        segmentPiece μ p (keyOf s) (decide (i + 1 = L))
          (-1 + 32 * ((i + 1 : Nat) : Int)) 0).map Prod.fst) := by
  intro m
  induction m with
  | zero =>
      intro hm
      simp [Driver.passSchedule]
  | succ m ih =>
      intro hm
      have hlt : m < L := by omega
      have hfalse : decide (m = L) = false := by
        simp [Nat.ne_of_lt hlt]
      have hstep :
          (Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).step
            (decide (m + 1 = L)) false = decide (m = L) := by
        simp [Tile.Construction.Passes.Delay.RouteDriver.routeDriver, hfalse]
      rw [List.replicate_succ]
      have hcons := Driver.passSchedule_cons
        (D := Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s) refDly
        (decide (m+1=L)) false (List.replicate m false)
      rw [hcons, List.map_append, List.length_replicate, hstep,
        List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons, List.map_append]
      rw [station_positions_eq μ p s (decide (m + 1 = L)) m]
      rw [ih (by omega)]

theorem segs_nodup (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (L : Nat) :
    ((segs μ p (keyOf s) L).map Prod.fst).Nodup := by
  have O := Tile.Construction.Passes.Delay.RouteDriver.route_obligations
    refDly refDly_tileSet refDly_pos μ p s hs
  have h := Tile.Construction.Reset.Nodup.pass_positions_nodup
    refDly (Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s)
      (canonicalIndex refDly.tileSet) O true (List.replicate L false)
  have heq :
      (((Tile.Construction.Passes.Delay.RouteDriver.routeDriver μ p s).passSchedule
        refDly true (List.replicate L false)).map
          (fun pl => pl.position)) =
      ((segs μ p (keyOf s) L).map Prod.fst) := by
    simpa [segs] using
      (scheduled_segments_positions μ p s L L (Nat.le_refl L))
  rw [heq] at h
  exact h

theorem segment_member_bounds (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (i : Nat) (q : Position 3)
    (hq : q ∈
      (segmentPiece μ p k first
        (-1 + 32 * ((i + 1 : Nat) : Int)) 0).map Prod.fst) :
    (32 * (i : Int) - 1 ≤ q 0 ∧ q 0 ≤ 32 * (i : Int) + 32) ∧
    (q 0 ≤ 32 * (i : Int) → q 2 = 5) ∧
    (32 * (i : Int) + 31 ≤ q 0 → q 2 ≠ 5) := by
  have hoff :
      pos ((-1 + 32 * ((i + 1 : Nat) : Int)) - 31) 0 0 =
        pos (32 * (i : Int)) 0 0 := by
    funext d
    fin_cases d <;> simp [pos] <;> omega
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift, hoff] at hq
  simp only [List.map_map, Function.comp_def] at hq
  obtain ⟨v, hv, hqv⟩ := List.mem_map.mp hq
  have hb : v.1 ∈ segmentPositions first := by
    have hp :
        v.1 ∈ ((segmentPiece μ p k first 31 0).map Prod.fst) :=
      List.mem_map_of_mem hv
    simpa only [segmentPiece_positions] using hp
  obtain ⟨hlo, hhi, hlow, hhigh⟩ :=
    Tile.Construction.Passes.Delay.RouteDriver.segment_boundary_bounds first v.1 hb
  have hx : q 0 = 32 * (i : Int) + v.1 0 := by
    rw [← hqv]
    simp [translateMove, Position.translate_apply, pos]
  have hz : q 2 = v.1 2 := by
    rw [← hqv]
    simp [translateMove, Position.translate_apply, pos]
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · intro h
    exact hz.trans (hlow (by omega))
  · intro h he
    exact (hhigh (by omega)) (by omega)

theorem fork_avoids_segs (μ : Mode) (p : Parity) (k : DKey)
    (L : Nat) :
    pos (-1 + 32 * (L : Int)) 8 5 ∉
      ((segs μ p k L).map Prod.fst) := by
  intro h
  obtain ⟨v, hv, hveq⟩ := List.mem_map.mp h
  obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.mp hv
  have hiL : i < L := List.mem_range.mp (by simpa using hi)
  have hb := segment_member_bounds μ p k (decide (i + 1 = L))
    i v.1 (List.mem_map_of_mem hvi)
  have hx : v.1 0 = -1 + 32 * (L : Int) := by
    rw [hveq]
    rfl
  have hz : v.1 2 = 5 := by
    rw [hveq]
    rfl
  by_cases hlast : i + 1 = L
  · exact (hb.2.2 (by omega)) hz
  · have hbefore : i + 1 < L := by omega
    have hupper := hb.1.2
    omega

theorem fork_avoids_head (L : Nat) :
    pos (-1 + 32 * (L : Int)) 8 5 ∉ headGeom := by
  intro h
  cases L with
  | zero =>
      have h' : pos (-1) 8 5 ∈ headGeom := by simpa using h
      exact Tile.Construction.Passes.Delay.HeadGeometry.head_parent_fresh
        (List.mem_append.mpr (Or.inl h'))
  | succ n =>
      have hh := (Tile.Construction.Passes.Delay.StageBoxes.head_rect
        (pos (-1 + 32 * ((n + 1 : Nat) : Int)) 8 5) h).2.1
      change -1 + 32 * ((n+1 : Nat) : Int) ≤ 1 at hh
      omega

theorem segs_avoid_head (μ : Mode) (p : Parity) (k : DKey)
    (L : Nat) :
    ∀ q ∈ ((segs μ p k L).map Prod.fst),
      ∀ r ∈ headGeom, q ≠ r := by
  intro q hq r hr heq
  obtain ⟨v, hv, hvq⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.mp hv
  have hiL : i < L := List.mem_range.mp (by simpa using hi)
  by_cases iz : i = 0
  · subst i
    have hzero :
        (-1 + 32 * (((0 : Nat) + 1 : Nat) : Int)) = 31 := by norm_num
    simp only [hzero] at hvi
    have hs :
        v.1 ∈ segmentPositions (decide ((0 : Nat) + 1 = L)) := by
      have hm : v.1 ∈ (segmentPiece μ p k (decide ((0 : Nat)+1=L)) 31 0).map Prod.fst :=
        List.mem_map_of_mem hvi
      simpa only [segmentPiece_positions] using hm
    have hapart := Tile.Construction.Passes.Delay.StageBoxes.segment_same_head_apart
      (decide ((0 : Nat) + 1 = L)) 0 (Or.inl rfl)
      v.1 hs r hr
    apply hapart
    have hvr : v.1 = r := hvq.trans heq
    simpa only [mul_zero,translate_zero] using hvr
  · have hi1 : 1 ≤ i := by omega
    have hb := segment_member_bounds μ p k (decide (i + 1 = L))
      i v.1 (List.mem_map_of_mem hvi)
    have hh : r 0 ≤ 1 := (Tile.Construction.Passes.Delay.StageBoxes.head_rect r hr).2.1
    have hvr : v.1 = r := hvq.trans heq
    rw [hvr] at hb
    omega

theorem returnCore_nodup (μ : Mode) (p : Parity)
    (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L : Nat) :
    ((returnCore μ p (keyOf s) L).map Prod.fst).Nodup := by
  have hseg := segs_nodup μ p s hs L
  have hhead : headGeom.Nodup :=
    (List.nodup_append.mp Tile.Construction.Passes.Delay.HeadGeometry.head_exit_nodup).1
  have hsh :
      (((segs μ p (keyOf s) L).map Prod.fst) ++ headGeom).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hseg, hhead, ?_⟩
    intro q hq r hr heq
    exact segs_avoid_head μ p (keyOf s) L q hq r hr heq
  have hf :
      pos (-1 + 32 * (L : Int)) 8 5 ∉
        ((segs μ p (keyOf s) L).map Prod.fst) ++ headGeom := by
    simp only [List.mem_append, not_or]
    exact ⟨fork_avoids_segs μ p (keyOf s) L, fork_avoids_head L⟩
  have hcore := List.nodup_cons.mpr ⟨hf, hsh⟩
  unfold returnCore
  simpa only [List.singleton_append, List.map_cons, List.map_append,
    List.map_nil, headPiece_positions,List.cons_append,List.nil_append] using hcore

/-- The exact emitted delayTail retains its fork, all reversed source
segments and head after removing only its actual old prefix. -/
theorem delayTail_placed_positions_nodup (run : DelayRun)
    (deposit : ∃ phase bit first final,
      run.key = .deposit phase bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (f : NativeFrame) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.delayTail run deposit continuing).moves f.turn)).map
        Prod.fst).Nodup := by
  let L := run.word.bits.length
  have hs :
      Tile.Construction.Passes.Delay.West.continuing (keyOf run.finalState) = true :=
    continuing
  have hcore := returnCore_nodup run.mode run.parity run.finalState hs L
  have heq :
      (((SourcePiece.delayTail run deposit continuing).moves f.turn).map
        Prod.fst) =
      ((returnCore run.mode run.parity run.key L).map Prod.fst) := by
    simp only [SourcePiece.moves, Tile.Construction.Passes.Delay.Cube.drop_continuing,
      returnCore, segs, List.map_map, Function.comp_def,
      zero_sub, zero_add]
    rfl
  have hsrc :
      (((SourcePiece.delayTail run deposit continuing).moves f.turn).map
        Prod.fst).Nodup := by
    rw [heq]
    exact hcore
  exact Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f _ hsrc

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

end Tile.Construction.Passes.Delay.ReturnConsistent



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

/-- Every scheduled source word has the protocol's positive word length. -/
theorem at_bits_nonempty {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : Tile.Construction.Passes.Out.OutgoingSource.RunContext} {frame : NativeFrame}
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx frame) :
        ctx.word.bits ≠ [] := by
  intro hz
  have hlen := hA.2.2.1
  have hpos := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
  rw [hz] at hlen
  simp only [List.length_nil] at hlen
  omega

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

end Travel

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

end

end Tile.Construction.Arm.Parents



end

-- source: Tile.Construction.Passes.Delay.PiecesConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PiecesConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.DepositRepairStock

noncomputable section

/-- Only the two slab boundaries can meet. The right fork is the missing
left parent cell; every other right boundary has z>=6 and left has z<=2. -/
theorem native_station_columns_disjoint
    (mu : Tile.Construction.Passes.Delay.Control.Mode)
        (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s t : Tile.Construction.Passes.Delay.Control.DState) (b c : Bool)
    (a z : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ Tile.Construction.Passes.Delay.Station.stationPiece mu p s b)
    (hz : z ∈ Tile.Construction.Passes.Delay.Station.stationPiece mu p t c)
    (i j : Nat) (hij : i < j) :
    Position.translate (pos (32*(i:Int)) 0 0) a.1 ≠
      Position.translate (pos (32*(j:Int)) 0 0) z.1 := by
  have hga := Tile.Construction.Passes.Delay.Driver.localMoves_geometry mu p s b a ha
  have hgz := Tile.Construction.Passes.Delay.Driver.localMoves_geometry mu p t c z hz
  obtain ⟨hax0,hax1,hal,har⟩ := hga
  obtain ⟨hzx0,hzx1,hzl,hzr⟩ := hgz
  intro he
  have hx := congrFun he (0 : Fin 3)
  have hy := congrFun he (1 : Fin 3)
  have hzz := congrFun he (2 : Fin 3)
  simp [Position.translate_apply,pos] at hx hy hzz
  have hij' : (i:Int) < j := by exact_mod_cast hij
  have hright : a.1 0 = 31 := by omega
  have hleft : z.1 0 = -1 := by omega
  obtain ⟨hzlow,hznot⟩ := hzl hleft
  rcases har hright with hend | hhigh
  · apply hznot
    have hay := congrFun hend (1 : Fin 3)
    have haz := congrFun hend (2 : Fin 3)
    funext d
    fin_cases d <;> simp [pos] at hay haz ⊢ <;> omega
  · omega

/-- Every actual station has distinct source positions, with its real
stateAt, input symbol, original column origin and installed renderer. -/
theorem station_positions_nodup (run : DelayRun)
    (c : Fin run.word.bits.length) (turn : Fin 4) :
    (((SourcePiece.delayStation run c).moves turn).map Prod.fst).Nodup := by
  have h := Tile.Construction.Passes.Delay.Positions.localMoves_positions_nodup run.mode run.parity
    (Engine.stateAt (.delay run.initial) run.word.bits c.val) (run.word.bits[c.val]'c.isLt)
  have hs := h.map (Position.translate_injective (columnOrigin run.word.bits.length c.val))
  simpa only [SourcePiece.moves,Tile.Construction.Passes.Delay.Driver.localMoves,
    List.map_map,Function.comp_def] using hs

/-- Distinct original columns never share a station site. -/
theorem station_positions_disjoint (run : DelayRun)
    (c d : Fin run.word.bits.length) (hcd : c ≠ d) (turn : Fin 4) :
    List.Disjoint (((SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayStation run d).moves turn).map Prod.fst) := by
  intro q hqc hqd
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hqc hqd
  obtain ⟨a,ha,haq⟩ := List.mem_map.mp hqc
  obtain ⟨z,hz,hzq⟩ := List.mem_map.mp hqd
  have he := haq.trans hzq.symm
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt,
    Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ d.isLt] at he
  rcases lt_or_gt_of_ne (show c.val ≠ d.val from fun h => hcd (Fin.ext h)) with hlt | hgt
  · exact native_station_columns_disjoint run.mode run.parity _ _ _ _ a z ha hz
      c.val d.val hlt he
  · exact native_station_columns_disjoint run.mode run.parity _ _ _ _ z a hz ha
      d.val c.val hgt he.symm

/-- Every original station in the generation, in source order, has a
unique site. No word header, continuation key or disjointness premise. -/
theorem stations_positions_nodup (run : DelayRun) (turn : Fin 4) :
    (((List.finRange run.word.bits.length).flatMap fun c =>
      (SourcePiece.delayStation run c).moves turn).map Prod.fst).Nodup := by
  rw [List.map_flatMap,List.nodup_flatMap]
  refine ⟨fun c hc => station_positions_nodup run c turn,?_⟩
  exact (List.nodup_finRange _).pairwise_of_forall_ne
    (fun c hc d hd hcd => station_positions_disjoint run c d hcd turn)

/-- The same complete generation station row in its actual native frame. -/
theorem stations_placed_positions_nodup (run : DelayRun) (f : NativeFrame) :
    (((List.finRange run.word.bits.length).flatMap fun c =>
      Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.delayStation run c).moves
          f.turn)).map
        Prod.fst).Nodup := by
  have h := Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f _
    (stations_positions_nodup run f.turn)
  simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_flatMap,List.map_map,
      Function.comp_def] using h

end

end Tile.Construction.Passes.Delay.PiecesConsistent



end

-- source: Tile.Construction.Passes.Delay.CrossConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.CrossConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

theorem guide_right_slices :
    ∀ i : Fin 63,
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
      a.1 = 31 → 6 ≤ a.2.1 ∧ 6 ≤ a.2.2 := by
  decide

/-- All high right-boundary cells belong to the actual interior guide.
The reader, native store, and native return lie at x≤7. -/
theorem station_right_slices (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b) (hx : q.1 0 = 31) :
    q.1 = pos 31 1 0 ∨ (6 ≤ q.1 1 ∧ 6 ≤ q.1 2) := by
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hn | hg
    · have hb := Tile.Construction.Passes.Delay.Driver.nativeStation_x_bounds mu p s b q hn
      omega
    · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hg
      subst q
      right
      exact guide_right_slices i hx
  · have he : q = (pos 31 1 0, forkTile mu p s b) := by simpa using hfork
    exact Or.inl (congrArg Prod.fst he)

theorem first_segment_shape_slices :
    ∀ q ∈ segmentPositions true,
      q 0 < 31 ∨ (q 0 = 31 ∧ 8 ≤ q 1) ∨ (q 0 = 32 ∧ q 1 = 18) := by
  decide

/-- The actual highest return segment has only these rightmost slices.
Mode, parity, key and tiles are retained by segmentPiece_positions. -/
theorem first_segment_right_slices (mu : Mode) (p : Parity) (k : DKey)
    (q : Position 3)
    (hq : q ∈ (segmentPiece mu p k true 31 0).map Prod.fst) :
    q 0 < 31 ∨ (q 0 = 31 ∧ 8 ≤ q 1) ∨ (q 0 = 32 ∧ q 1 = 18) := by
  rw [segmentPiece_positions] at hq
  exact first_segment_shape_slices q hq

open Tile.Construction.Passes.Out.OutgoingSource

theorem placed_positions_disjoint (f : NativeFrame)
    (xs ys : List StringMove) (h : List.Disjoint (xs.map Prod.fst) (ys.map Prod.fst)) :
    List.Disjoint ((Tile.Construction.Intake.DeliveryMoves.placed f xs).map Prod.fst)
      ((Tile.Construction.Intake.DeliveryMoves.placed f ys).map Prod.fst) := by
  have hf : Function.Injective f.place := by
    intro u v he
    apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
    exact add_left_cancel he
  intro x hx hy
  simp only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def] at hx hy
  obtain ⟨a,ha,hax⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,hbx⟩ := List.mem_map.mp hy
  have he := hf (hax.trans hbx.symm)
  apply h (List.mem_map_of_mem ha)
  rw [he]
  exact List.mem_map_of_mem hb

/-- The complete original idle generation, at an arbitrary native frame.
No nonempty or scheduledness premise is needed for these source lists. -/
theorem idle_placed_positions_nodup (run : DelayRun) (phase : Nat)
    (hk : run.key = .idle phase) (f : NativeFrame) :
    (((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  have he : Tile.Construction.Arm.Passes.delayEnd run = [SourcePiece.delayIdle run phase hk] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split
    · rename_i ph hcase
      have hp : ph = phase := DKey.idle.inj (hcase.symm.trans hk)
      subst ph
      rfl
    · rename_i ph bit first final hcase
      cases hcase.symm.trans hk
    · rename_i hcase
      cases hcase.symm.trans hk
  simp only [Tile.Construction.Arm.Passes.delayPieces,he,List.flatMap_append,List.flatMap_map,
    List.flatMap_singleton,List.map_append]
  refine List.nodup_append.mpr ⟨
    Tile.Construction.Passes.Delay.PiecesConsistent.stations_placed_positions_nodup run f,
    Tile.Construction.Passes.Delay.ReturnConsistent.delayIdle_placed_positions_nodup run phase hk f,
        ?_⟩
  have hs := placed_positions_disjoint f _ _
    (stations_idle_positions_disjoint run phase hk f.turn)
  have hd : List.Disjoint
      (((List.finRange run.word.bits.length).flatMap fun c =>
        Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.delayStation run c).moves
            f.turn)).map Prod.fst)
      ((Tile.Construction.Intake.DeliveryMoves.placed f
        ((SourcePiece.delayIdle run phase hk).moves f.turn)).map Prod.fst) := by
    simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_flatMap,List.map_map,
        Function.comp_def] using hs
  intro a ha b hb hab
  subst b
  exact hd ha hb

/-- Dormant generations retain exactly their original station row. -/
theorem dormant_placed_positions_nodup (run : DelayRun)
    (hk : run.key = .dormant) (f : NativeFrame) :
    (((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  have he : Tile.Construction.Arm.Passes.delayEnd run = [] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split <;> simp_all
  simpa only [Tile.Construction.Arm.Passes.delayPieces,he,List.flatMap_append,List.flatMap_map,
    List.flatMap_nil,List.append_nil] using
      Tile.Construction.Passes.Delay.PiecesConsistent.stations_placed_positions_nodup run f

namespace RepairedLeft

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment)

open Tile.Construction.Passes.Delay.Control (DState keyOf)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned)

end RepairedLeft

/-- The actual repaired path is east of the station row. At the last
station boundary its y≤5 avoids all high guide cells and its y≥2 the fork. -/
theorem station_new_positions_disjoint (run : DelayRun)
    (c : Fin run.word.bits.length)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) :
    List.Disjoint (((SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayNew run deposit).moves turn).map Prod.fst) := by
  intro x hx hy
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hx
  obtain ⟨q,hq,hqx⟩ := List.mem_map.mp hx
  obtain ⟨r,hr,hrx⟩ := List.mem_map.mp hy
  have hs := repaired_new_slices run deposit turn (Nat.lt_of_le_of_lt (Nat.zero_le c.val) c.isLt) r
      hr
  have hg := Tile.Construction.Passes.Delay.Driver.localMoves_geometry run.mode run.parity _ _ q hq
  have he := hqx.trans hrx.symm
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt] at he
  have hx := congrFun he (0 : Fin 3)
  have hy := congrFun he (1 : Fin 3)
  have hz := congrFun he (2 : Fin 3)
  simp [Position.translate_apply,pos] at hx hy hz
  have hcl : (c.val:Int) < run.word.bits.length := by exact_mod_cast c.isLt
  have hqx : q.1 0 = 31 := by omega
  have hrx : r.1 0 = 32*(run.word.bits.length:Int)-1 := by omega
  have hright := hs.2.1 hrx
  rcases station_right_slices run.mode run.parity _ _ q hq hqx with hf | hh
  · have hfy := congrFun hf (1 : Fin 3)
    simp [pos] at hfy
    omega
  · omega

/-- The same separation for the entire actual source station row. -/
theorem stations_new_positions_disjoint (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) :
    List.Disjoint
      (((List.finRange run.word.bits.length).flatMap fun c =>
        (SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayNew run deposit).moves turn).map Prod.fst) := by
  intro x hx hy
  rw [List.map_flatMap] at hx
  obtain ⟨c,hc,hxc⟩ := List.mem_flatMap.mp hx
  exact station_new_positions_disjoint run c deposit turn hxc hy

theorem new_segment_positions_ne (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) (hL : 0 < run.word.bits.length)
    (r : StringMove) (hr : r ∈ (SourcePiece.delayNew run deposit).moves turn)
    (i : Nat) (hi : i < run.word.bits.length)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ segmentPiece run.mode run.parity run.key
      (decide (i+1=run.word.bits.length)) (-1+32*((i+1:Nat):Int)) 0) :
    r.1 ≠ q.1 := by
  have hs := repaired_new_slices run deposit turn hL r hr
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift] at hq
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hq
  subst q
  have hvp : v.1 ∈ segmentPositions (decide (i+1=run.word.bits.length)) := by
    rw [← segmentPiece_positions run.mode run.parity run.key]
    exact List.mem_map_of_mem hv
  have hb := Tile.Construction.Passes.Delay.StageBoxes.segment_rect _ v.1 hvp
  simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
      Tile.Construction.Passes.Delay.StageBoxes.segmentRect] at hb
  intro he
  have hx := congrFun he (0 : Fin 3)
  have hy := congrFun he (1 : Fin 3)
  simp [translateMove,Position.translate_apply,pos] at hx hy
  by_cases hlast : i+1=run.word.bits.length
  · have hv' : v.1 ∈ (segmentPiece run.mode run.parity run.key true 31 0).map Prod.fst := by
      simpa only [hlast,decide_true] using (List.mem_map_of_mem hv :
        v.1 ∈ (segmentPiece run.mode run.parity run.key
          (decide (i+1=run.word.bits.length)) 31 0).map Prod.fst)
    rcases first_segment_right_slices run.mode run.parity run.key v.1 hv' with hwest | h31 | h32
    · omega
    · have hnew := hs.2.1 (by omega)
      omega
    · have hnew := hs.2.2 (by omega)
      omega
  · have hi' : (i:Int)+1 < run.word.bits.length := by omega
    omega

/-- The repaired new path and the actual emitted tail share no site.
Only actual length positivity is used; the old prefix is removed exactly. -/
theorem new_tail_positions_disjoint (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (turn : Fin 4) (hL : 0 < run.word.bits.length) :
    List.Disjoint (((SourcePiece.delayNew run deposit).moves turn).map Prod.fst)
      (((SourcePiece.delayTail run deposit continuing).moves turn).map Prod.fst) := by
  intro x hx hy
  obtain ⟨r,hr,hrx⟩ := List.mem_map.mp hx
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hy
  obtain ⟨q,hq,hqx⟩ := List.mem_map.mp hy
  have hs := repaired_new_slices run deposit turn hL r hr
  have he : r.1 = q.1 := hrx.trans hqx.symm
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at hq
  simp only [zero_sub,zero_add,List.mem_append,List.mem_singleton] at hq
  rcases hq with (hf | hseg) | hhead
  · subst q
    have hnew := hs.2.1 (by rw [he]; simp [pos]; omega)
    have hy := congrFun he (1 : Fin 3)
    simp [pos] at hy
    omega
  · obtain ⟨i,hi,hqi⟩ := List.mem_flatMap.mp hseg
    have hiL : i < run.word.bits.length := List.mem_range.mp (List.mem_reverse.mp hi)
    exact new_segment_positions_ne run deposit turn hL r hr i hiL q hqi he
  · have hqp : q.1 ∈ Tile.Construction.Passes.Delay.StageGeometry.headGeom := by
      rw [← Tile.Construction.Passes.Delay.StageGeometry.headPiece_positions run.mode run.parity
          run.key
        (nextLaunch run.mode run.parity run.key)]
      exact List.mem_map_of_mem hhead
    have hb := Tile.Construction.Passes.Delay.StageBoxes.head_rect q.1 hqp
    simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
        Tile.Construction.Passes.Delay.StageBoxes.headRect] at hb
    have hx := congrFun he (0 : Fin 3)
    omega

theorem append_positions_nodup (xs ys : List StringMove)
    (hx : (xs.map Prod.fst).Nodup) (hy : (ys.map Prod.fst).Nodup)
    (hd : List.Disjoint (xs.map Prod.fst) (ys.map Prod.fst)) :
    ((xs++ys).map Prod.fst).Nodup := by
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨hx,hy,?_⟩
  intro a ha b hb hab
  subst b
  exact hd ha hb

/-- Every actual deposit generation retains the repaired new piece and
its selected original tail. Length positivity is supplied by scheduled At. -/
theorem deposit_placed_positions_nodup (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (f : NativeFrame) (hL : 0 < run.word.bits.length) :
    (((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  have he : Tile.Construction.Arm.Passes.delayEnd run = SourcePiece.delayNew run deposit ::
      if hc : Tile.Construction.Passes.Delay.West.continuing run.key = true then
        [SourcePiece.delayTail run deposit hc] else [] := by
    obtain ⟨ph,bit,first,final,hk⟩ := deposit
    unfold Tile.Construction.Arm.Passes.delayEnd
    split
    · rename_i ph' hcase
      cases hcase.symm.trans hk
    · rename_i ph' bit' first' final' hcase
      have hj := DKey.deposit.inj (hcase.symm.trans hk)
      rcases hj with ⟨rfl,rfl,rfl,rfl⟩
      rfl
    · rename_i hcase
      cases hcase.symm.trans hk
  let row := (List.finRange run.word.bits.length).flatMap fun c =>
    Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.delayStation run c).moves f.turn)
  let fresh := Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.delayNew run deposit).moves f.turn)
  have hrow : (row.map Prod.fst).Nodup :=
    Tile.Construction.Passes.Delay.PiecesConsistent.stations_placed_positions_nodup run f
  have hfresh : (fresh.map Prod.fst).Nodup :=
    Tile.Construction.Passes.Delay.PiecesConsistent.repairedNew_placed_positions_nodup run deposit f
  have hrf : List.Disjoint (row.map Prod.fst) (fresh.map Prod.fst) := by
    have h := placed_positions_disjoint f _ _
      (stations_new_positions_disjoint run deposit f.turn)
    simpa only [row,fresh,Tile.Construction.Intake.DeliveryMoves.placed,List.map_flatMap,
        List.map_map,
      Function.comp_def] using h
  have hrfN := append_positions_nodup row fresh hrow hfresh hrf
  simp only [Tile.Construction.Arm.Passes.delayPieces,he,List.flatMap_append,List.flatMap_map,
    List.flatMap_cons]
  by_cases hc : Tile.Construction.Passes.Delay.West.continuing run.key = true
  · simp only [dif_pos hc,List.flatMap_singleton]
    let tail := Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.delayTail run deposit hc).moves f.turn)
    have htail : (tail.map Prod.fst).Nodup :=
      Tile.Construction.Passes.Delay.ReturnConsistent.delayTail_placed_positions_nodup run deposit
          hc f
    have hrt : List.Disjoint (row.map Prod.fst) (tail.map Prod.fst) := by
      have h := placed_positions_disjoint f _ _
        (stations_tail_positions_disjoint run deposit hc f.turn)
      simpa only [row,tail,Tile.Construction.Intake.DeliveryMoves.placed,List.map_flatMap,
          List.map_map,
        Function.comp_def] using h
    have hft : List.Disjoint (fresh.map Prod.fst) (tail.map Prod.fst) :=
      placed_positions_disjoint f _ _ (new_tail_positions_disjoint run deposit hc f.turn hL)
    have hboth : List.Disjoint ((row++fresh).map Prod.fst) (tail.map Prod.fst) := by
      intro x hx hy
      rw [List.map_append] at hx
      rcases List.mem_append.mp hx with hr | hf
      · exact hrt hr hy
      · exact hft hf hy
    have h := append_positions_nodup (row++fresh) tail hrfN htail hboth
    simpa only [row,fresh,tail,List.append_assoc] using h
  · simp only [dif_neg hc,List.flatMap_nil,List.append_nil]
    exact hrfN

/-- The complete original scheduled DELAY pass, for every actual branch.
At supplies length positivity; all physical lists and native frames remain
those of passPieces. No cross-piece separation hypothesis is exposed. -/
theorem delay_at_positions_nodup_proof
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f) :
    (((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  have hL : 0 < run.word.bits.length := List.length_pos_of_ne_nil
    (Tile.Construction.Arm.Parents.at_bits_nonempty hA)
  change (((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
    Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup
  cases hk : run.key with
  | idle ph => exact idle_placed_positions_nodup run ph hk f
  | dormant => exact dormant_placed_positions_nodup run hk f
  | deposit ph bit first final =>
    exact deposit_placed_positions_nodup run ⟨ph,bit,first,final,hk⟩ f hL

end Tile.Construction.Passes.Delay.CrossConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.CrossConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.Station in
open Tile.Construction.Passes.Delay.StructuralRouteContinuation in
open Tile.Construction.Passes.Delay.SegmentGeometry in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment) in
open Tile.Construction.Passes.Delay.Control (DState keyOf) in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners) in
open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned) in
theorem solution :
    ∀ {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f),
    (((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup :=
  @Tile.Construction.Passes.Delay.CrossConsistent.delay_at_positions_nodup_proof
end
