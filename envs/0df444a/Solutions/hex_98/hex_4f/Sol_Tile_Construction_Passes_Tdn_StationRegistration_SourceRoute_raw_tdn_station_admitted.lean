-- Prove2me | solution 1 for Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.raw_tdn_station_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:42:13.138192+00:00
-- url     : https://prove2.me/submissions/e0adc33a-c7ca-44b8-b0b7-166499fc5234

import Theorems.hex_a7.hex_a7.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_f_lo3
import Theorems.hex_5d.hex_8b.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_N_lo3_ne
import Theorems.hex_f1.hex_36.Thm_Tile_Construction_Passes_Tdn_Lo3NonF_nonF_lo3_zm
import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Theorems.hex_46.hex_48.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_star_route
import Theorems.hex_b0.hex_d0.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_star_station_internal
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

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

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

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

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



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

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P nbr_P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem faceF_mono {L L' : List Ent} (h : ∀ x ∈ L, x ∈ L') {en : Ent} {e : Direction 3}
    (hf : FaceF L en e) : FaceF L' en e := by
  rcases hf with h1 | h1 | ⟨l, hl, (⟨hp, n, hn, he⟩ | h2)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inl ⟨hp, n, h n hn, he⟩⟩)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inr h2⟩)

theorem faceOK_sound {en : Ent} {next : Option Ent} {e : Direction 3} {L : List Ent}
    (hn : ∀ n, next = some n → n ∈ L) (h : faceOK en next e = true) : FaceF L en e := by
  unfold faceOK at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨l, ht, ?_⟩
      cases hp : isPriv l
      · rw [hp] at h
        simp only [Bool.false_eq_true, if_false, beq_iff_eq] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [hp] at h
        simp only [if_true] at h
        cases next with
        | none => simp at h
        | some n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact Or.inl ⟨rfl, n, hn n rfl, h.1, h.2⟩

/-- Every entry of a checked station has an admissible receiving label and
the face grammar. -/
theorem stationCk_ents {p : Parity} {b final : Bool} :
    ∀ (pred : Pt) (L : List Ent), stationCk p b final pred L = true →
      ∀ en ∈ L, inOK p b en = true ∧ ∀ e, FaceF L en e
  | _, [], _ => by simp
  | pred, [en], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, fun e => faceOK_sound (by simp) (h.1.2 e (mem_dirs e))⟩
  | pred, en :: en' :: rest, h => by
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, fun e => faceOK_sound (by simp) (h2 e (mem_dirs e))⟩
    · obtain ⟨a, b'⟩ := stationCk_ents en.c (en' :: rest) h4 x hx
      exact ⟨a, fun e => faceF_mono (fun y hy => List.mem_cons_of_mem _ hy) (b' e)⟩

attribute [local irreducible] stockG

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P nbr_P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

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

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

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

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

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

end Root

end Tile.Construction.Passes.Fup.Links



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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem mem_stockG_ctx (j : Pass) (p b : Bool) (en : Ent) (h : en ∈ entsN p b) :
    relabel (tag j p b) en.t ∈ stockG := by
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(j, p, b), Finset.mem_univ _, ?_⟩)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem ShapeFacts.ent {p b : Bool} (hF : ShapeFacts p b) :
    ∀ en ∈ entsN p b, inOK (par p) b en = true ∧ ∀ e, FaceF (entsN p b) en e :=
  stationCk_ents parentC _ (hF.ck false)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

theorem spellG_tag (j : Pass) (p b : Bool) (l : LL) : spellG (tag j p b l) = spellN j p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | guide g => cases g <;> rfl
  | _ => rfl

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Tdn.StationNoninitial
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationNoninitial

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The four fixed original TDN station shapes have no `lo _ 3` receiving input
after the genuine first LU. -/
theorem entsN_tail_no_lo3 (p b : Bool) :
    ((Tile.Construction.Passes.Tdn.StructJ.entsN p b).tail.all fun en =>
      (Tile.Construction.Passes.Lift.Lift1J.inLab en != Tile.Construction.Passes.Lift.Lift1J.LL.lo
          false 3) &&
      (Tile.Construction.Passes.Lift.Lift1J.inLab en != Tile.Construction.Passes.Lift.Lift1J.LL.lo
          true 3)) = true := by
  cases p <;> cases b <;> decide +kernel

/-- A positive-index lookup lies in the tail of the annotated station. -/
theorem mem_tail_of_getElem?_succ {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i + 1]? = some x) : x ∈ l.tail := by
  rw [← List.getElem?_tail] at h
  exact List.mem_of_getElem? h

/-- The genuine first LU at index 0 is the only `lo _ 3` receiver of an original
TDN station; every positive-index annotated entry receives something else. -/
theorem station_noninitial_ne_lo3 (p b : Bool) (i : Nat) (hi : 0 < i)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (current :
        (Tile.Construction.Passes.Tdn.StructJ.entsN p b)[i]? = some en) :
    ∀ q : Bool, Tile.Construction.Passes.Lift.Lift1J.inLab en ≠
        Tile.Construction.Passes.Lift.Lift1J.LL.lo q 3 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have htail : en ∈ (Tile.Construction.Passes.Tdn.StructJ.entsN p b).tail :=
    mem_tail_of_getElem?_succ current
  have hall := List.all_eq_true.mp (entsN_tail_no_lo3 p b) en htail
  obtain ⟨hf, ht⟩ := Bool.and_eq_true_iff.mp hall
  intro q
  cases q
  · simpa [bne_iff_ne] using hf
  · simpa [bne_iff_ne] using ht

end Tile.Construction.Passes.Tdn.StationNoninitial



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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P nbr_P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P nbr_P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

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

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS allShapesN globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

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

/-- The parity letter separates (no case split on the parities in the spelling lemmas). -/
theorem parityName_toList_append_inj (p p' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Tdn.Core.parityName p).toList ++ r =
      (Tile.Construction.Passes.Tdn.Core.parityName p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> dsimp only [Tile.Construction.Passes.Tdn.Core.parityName] <;> simp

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

open Tile.Construction.Select.BondGraph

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

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem nonF_or_F (f : Tile.Construction.Labels.Inventory.Fam) : NonF f ∨ ∃ j, f = .f j := by
  cases f with
  | f j => exact Or.inr ⟨j,rfl⟩
  | _ => exact Or.inl trivial

end Tile.Construction.Passes.Delay.DepositOldBoundary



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

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys mem_stockG_ctx)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

@[simp] theorem tdn_bit_toList_inj (b b' : Bool) :
    (Tile.Construction.Passes.Tdn.Core.bitName b).toList =
      (Tile.Construction.Passes.Tdn.Core.bitName b').toList ↔ b = b' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Tdn.Core.bitName]

@[simp] theorem tdn_bit_split (b b' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Tdn.Core.bitName b).toList ++ r =
      (Tile.Construction.Passes.Tdn.Core.bitName b').toList ++ r' ↔ b = b' ∧ r = r' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Tdn.Core.bitName]

/-- The twenty-one heads are pairwise incomparable (210 literal prefix checks). -/
theorem tagsN_pairwise : tagsN.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeL_lt (l : LL) : codeL l < tagsN.length := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [codeL, tagsN]; decide)

theorem codeG_lt (a : GLab) : codeG a < tagsN.length := by
  cases a <;> exact codeL_lt _

/-- **Every local spelling starts with the head of its constructor** (any label, any context;
the shear and `missing` spellings included). -/
theorem spellN_head (j : Pass) (p b : Bool) (l : LL) :
    ∃ r, (spellN j p b l).toList = tagsN[codeL l]'(codeL_lt l) ++ r := by
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  (dsimp only [spellN, spellBase, tagsN, codeL,
     Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
     Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
     Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
     Tile.Construction.Passes.Tdn.Core.shearSpelling,
     Tile.Construction.Passes.Tdn.Station.localLab,
         Tile.Construction.Passes.Tdn.Station.transitionLab,
     Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
     Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab]
   simp) <;> exact ⟨_, rfl⟩

/-- **Every station spelling starts with the head of its constructor.** -/
theorem spellG_head (a : GLab) : ∃ r, (spellG a).toList = tagsN[codeG a]'(codeG_lt a) ++ r := by
  cases a <;> exact spellN_head _ _ _ _

/-- **Equal station spellings come from the same constructor.** -/
theorem codeG_eq {a a' : GLab} (h : (spellG a).toList = (spellG a').toList) :
    codeG a = codeG a' := by
  obtain ⟨r, hr⟩ := spellG_head a
  obtain ⟨r', hr'⟩ := spellG_head a'
  exact sep_of_pairwise tagsN_pairwise (codeG_lt a) (codeG_lt a') (hr ▸ hr' ▸ h)

/-- The store edge separates. -/
theorem storeEdge_toList_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ↔ e = e' := by
  cases e <;> cases e' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

theorem storeEdge_toList_append_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge)
    (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList ++ r =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ++ r' ↔ e = e' ∧ r =
          r' := by
  cases e <;> cases e' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

/-- The bridge direction separates. -/
theorem inout_toList_inj (o o' : Bool) :
    (if o then "out" else "in").toList = (if o' then "out" else "in").toList ↔ o = o' := by
  cases o <;> cases o' <;> simp

theorem inout_toList_append_inj (o o' : Bool) (r r' : List Char) :
    (if o then "out" else "in").toList ++ r = (if o' then "out" else "in").toList ++ r' ↔
      o = o' ∧ r = r' := by
  cases o <;> cases o' <;> simp

/-- A canonical non-shear label has the shape of its code. -/
theorem shp_of_code (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : Shp (codeG a) a := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL]
     first
     | exact ⟨_, _, rfl⟩
     | exact ⟨_, _, _, rfl⟩
     | exact ⟨_, _, _, _, rfl⟩
     | exact ⟨_, _, _, _, _, rfl⟩)

set_option linter.unusedSimpArgs false in
/-- **Injectivity of the base TDN station spelling** on canonical non-shear labels. -/
theorem spellN_inj_base (a a' : GLab) (ha : CanonN a = true) (ha' : CanonN a' = true)
    (hs : NSN a = true) (hs' : NSN a' = true)
    (h : (spellG a).toList = (spellG a').toList) : a = a' := by
  have hsh := shp_of_code a' ha' hs'
  rw [← codeG_eq h] at hsh
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL] at hsh
     first
     | obtain ⟨_, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, _, _, rfl⟩ := hsh
     dsimp only [spellG, spellN, spellBase,
       Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
       Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
       Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
       Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
       Tile.Construction.Passes.Tdn.Station.localLab,
       Tile.Construction.Passes.Tdn.Station.transitionLab,
       Tile.Construction.Passes.Tdn.Station.transitionFields,
       Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
       Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
       List.cons_append, List.nil_append,
       intercalate1, intercalate2, intercalate3, intercalate4, intercalate5, intercalate6,
       intercalate7] at h
     simp (disch := decide) [parityName_toList_append_inj, storeEdge_toList_inj,
       storeEdge_toList_append_inj, inout_toList_inj, inout_toList_append_inj] at h ⊢
     simp_all [Fin.ext_iff])

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

theorem shearN_toList (j : Pass) (p b : Bool) (l : LL) (k : ℕ) :
    (spellG (.prv j p b (.shear l k))).toList =
      "c43-r1-shear[tdn,".toList ++ ((spellG (.prv j p b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellG, spellN, Tile.Construction.Passes.Tdn.Core.shearSpelling]
  simp

/-- The shear code is the code of a shear label only (a reader shear is not canonical, a
private shear is excluded by `NSN`). -/
theorem code_ne_shear (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : codeG a ≠ 19 := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [codeG, codeL]; omega)

theorem shearN_ne (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) (rest : List Char) :
    (spellG a).toList ≠ "c43-r1-shear[tdn,".toList ++ rest := by
  intro h
  obtain ⟨r, hr⟩ := spellG_head a
  have h19 : tagsN[19]'(by decide) = "c43-r1-shear[tdn,".toList := by
    dsimp only [tagsN]; simp
  have h2 : tagsN[codeG a]'(codeG_lt a) ++ r = tagsN[19]'(by decide) ++ rest := by
    rw [h19, ← hr, h]
  exact code_ne_shear a ha hs (sep_of_pairwise tagsN_pairwise (codeG_lt a) (by decide) h2)

/-- **The TDN station spelling is injective on the canonical labels** (outright). -/
theorem spellN_inj (a a' : GLab) (ha : CanonN a = true) (ha' : CanonN a' = true)
    (h : spellG a = spellG a') : a = a' := by
  have h' := congrArg String.toList h
  cases hs : NSN a <;> cases hs' : NSN a'
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    obtain ⟨j', p', b', l', k2, rfl⟩ := shearN_form hs'
    rw [shearN_toList, shearN_toList] at h'
    have h2 := (List.append_cancel_left_eq _ _ _).mp h'
    obtain ⟨hab, rfl⟩ := rsplit_comma k k2 h2
    have hc : ∀ (j : Pass) (p b : Bool) (l : LL) (k : ℕ),
        CanonN (.prv j p b (.shear l k)) = true →
        CanonN (.prv j p b l) = true ∧ NSN (.prv j p b l) = true := by
      intro j p b l k h
      rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _ <;>
        simp_all [CanonN, NSN, privBase]
    have := spellN_inj_base _ _ (hc j p b l k ha).1 (hc j' p' b' l' k ha').1 (hc j p b l k ha).2
      (hc j' p' b' l' k ha').2 hab
    cases this
    rfl
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    rw [shearN_toList] at h'
    exact absurd h'.symm (shearN_ne a' ha' hs' _)
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs'
    rw [shearN_toList] at h'
    exact absurd h' (shearN_ne a ha hs _)
  · exact spellN_inj_base a a' ha ha' hs hs' h'

theorem entsN_okN : ∀ p b : Bool,
    ((entsN p b).all fun en =>
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okN l | none => true)) = true := by
  intro p b
  cases p <;> cases b <;> decide +kernel

theorem tagN_canon (j : Pass) (p b : Bool) (l : LL) (hl : okN l = true) :
    CanonN (tag j p b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, CanonN, okN, isCur, privBase]

theorem stockN_canon {t : PhysicalTile 3 GLab} (ht : t ∈ stockG) {d : Direction 3} {a : GLab}
    (ha : t d = some a) : CanonN a = true := by
  unfold stockG at ht
  rcases Finset.mem_union.mp ht with h | h
  · obtain ⟨⟨j, p, b⟩, -, hc⟩ := Finset.mem_biUnion.mp h
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    simp only [relabel] at ha
    cases hl : en.t d with
    | none => rw [hl] at ha; cases ha
    | some l =>
        rw [hl] at ha
        cases ha
        have h1 := List.all_eq_true.mp (entsN_okN p b) en hen
        have h2 := List.all_eq_true.mp h1 d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
        rw [hl] at h2
        exact tagN_canon j p b l h2
  · obtain ⟨⟨j, p⟩, -, rfl⟩ := Finset.mem_image.mp h
    simp only [t0Tile] at ha
    split_ifs at ha
    · cases ha; rfl

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys mem_stockG_ctx entsN tag)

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

theorem StemIn.lit {P : List String} {ℓ : String} (h : ℓ ∈ P) : StemIn P ℓ :=
  ⟨ℓ, h, "", by simp⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

theorem HeadIn.of_stemIn {H : List String} {ℓ : String} (h : StemIn H ℓ) : HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Tdn.StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (northAfter returnAfter)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN tag entsN dirG allShapesN mem_stockG_ctx stationN orderedStationN nativeStationN outerBaseMoveN bridgeTileN northBridgeMovesN returnBridgeMovesN entsN_map)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab inFace_some LL guidePieceL forkTileL MoveL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem face_canon (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) (e : Direction 3)
    (γ : GLab) (h : relabel (tag j p b) en.t e = some γ) :
        Tile.Construction.Probe.SpellFaithful3.CanonN γ = true :=
  Tile.Construction.Probe.SpellFaithful3.stockN_canon (mem_stockG_ctx j p b en hen) h

end Tile.Construction.Passes.Tdn.StationOrient



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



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

/-- The corresponding fact for a new outgoing occurrence. -/
theorem outgoing_none_bound (d : OutOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Occurrence.ChoiceBinding, hs, hnone]
  · intro ref h
    rw [hnone] at h
    cases h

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

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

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

-- source: Tile.Construction.Passes.Tdm.TdnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section

/-- The exact source station's final full tile is its installed fork. -/
theorem tdn_station_last (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) :
    (Tile.Construction.Passes.Tdn.StructJ.srcStation j p b).getLast?=
      some (Tile.Checker.TreeStock.pos 31 1 0,Tile.Construction.Passes.Tdn.GuideFork.forkTile j
          p) := by
  simp only [Tile.Construction.Passes.Tdn.StructJ.srcStation,List.getLast?_append,
      List.getLast?_singleton,Option.some_or]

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

-- source: Tile.Construction.Passes.Tdn.InternalStationReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel inFace_some)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag spellG spellN entsN allShapesN)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

open Tile.Construction.Probe.SpellFaithful3 (CanonN)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

theorem input_canon (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    CanonN (tag j p b (inLab en)) = true := by
  apply Tile.Construction.Passes.Tdn.StationOrient.face_canon j p b en hen en.ind
  simp only [relabel, inFace_some ((allShapesN p b).ent en hen).1, Option.map_some]

namespace StationNamespace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL)

namespace Z10B

end Z10B

end StationNamespace

namespace SourceAlphabet

end SourceAlphabet

namespace DelayFields

end DelayFields

end Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver



end

-- source: Tile.Construction.Passes.Tdn.RouteReceiving
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab inFace_some relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL spellT)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN allShapesN spellN spellG)

open Tile.Construction.Passes.Tdn.RouteOrient (rTile)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm xp)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some readerTileL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN allShapesN spellG)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

theorem seam_ne_prefixed (side : Fin 4) (q : Bool)
    (head tail : String) (f : Fin 4)
    (apart : ∀ s ∈ seamStems, Sep s [head]) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (head ++ tail) := by
  intro equal
  have start : HeadIn [head] head :=
    HeadIn.of_stemIn (StemIn.lit (by simp))
  have incoming := (start.append tail).append (Tile.Construction.Frames.Frozen.suffix f)
  change HeadIn [head] (Tile.Construction.Frames.Frozen.label f (head ++ tail)) at incoming
  rw [← equal] at incoming
  exact not_headIn_of_stemIn apart (seam_grammar side q) incoming

theorem seam_north_label_ne (side : Fin 4) (q : Bool)
    (raw : String) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.northBase
          raw) := by
  have apart := seam_ne_prefixed side q
    "c43-r1-north[north17[base," (raw ++ "]]") f (by decide +kernel)
  change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
    Tile.Construction.Frames.Frozen.label f (("c43-r1-north[north17[base," ++ raw) ++ "]]")
  rw [String.append_assoc]
  exact apart

theorem seam_lo3_label_ne (side : Fin 4) (q : Bool)
    (j : Pass) (p : Bool) (f : Fin 4) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.lo j p 3) := by
  change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel side q ≠
    Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.Core.northBase _)
  exact seam_north_label_ne side q _ f

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

/-- The actual LO3 receiving face selects the complete first TDN station tile
from the original repaired stock. The genuine seed launch on zp is retained. -/
theorem star_lo3 (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (f : Fin 4)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (firstLO3 j p) := by
  have old (u : PhysicalTile 3 String)
      (owned : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
      (face : u zm = some (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Tdn.Core.lo j p 3))) :
      u = Tile.Construction.Frames.Frozen.tile f (firstLO3 j p) := by
    obtain ⟨fam, member⟩ := (Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory)).mp owned
    rcases Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_or_F fam with nonF | ⟨frame,rfl⟩
    · exact (Tile.Construction.Passes.Tdn.Lo3NonF.nonF_lo3_zm fam
        (by intro frame equal; cases equal; exact nonF) u member j p f face).elim
    · exact f_lo3 j p f frame u member face
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨prior,_⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp prior
      with
      ⟨owned,_⟩ | ⟨side,q,_,rfl⟩
    · exact old u owned face
    · by_cases output : zm = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir side
      · rw [output,Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output,Option.some.injEq]
          at face
        exact (seam_lo3_label_ne (side+2) q j p f face).elim
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output side q zm output] at face
        have owned : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
            (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b side)).stock := by
          change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork side q ∈
              (Tile.Construction.Frames.Frozen.family side
              Tile.Construction.FrameZero.Z10BStructural.base).stock
          exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base side q
        exact (Tile.Construction.Passes.Tdn.Lo3NonF.nonF_lo3_zm (.z10b side)
          (by intro jf same; cases same) _ owned j p f face).elim
  · exact (N_lo3_ne j p f u fresh face).elim

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Tdn.RouteReceiving



end

-- source: Tile.Construction.Passes.Tdn.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace SourceRoute

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Passes.Tdn.StructJ (entsN allShapesN)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem checked_at (p b final : Bool) (pred : Pt) (xs : List Ent)
    (checked : stationCk (Tile.Construction.Passes.Tdn.StructJ.par p) b final pred xs = true)
    (i : Nat) (en : Ent) (current : xs[i]? = some en) :
    (∃ next, xs[i+1]? = some next ∧
      stepOK [readGuardC b,exitGuardC final] (previous pred xs i) en
        next.ind.opposite next.c (inLab next) = true) ∨
    (xs[i+1]? = none ∧
      stepOK [readGuardC b,exitGuardC final] (previous pred xs i) en
        (exitDir final) (exitCell final) (exitLab final) = true) := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases rest with
    | nil =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        subst en
        simp only [stationCk,Bool.and_eq_true] at checked
        exact Or.inr ⟨rfl,checked.2⟩
      | succ i => simp at current
    | cons second rest =>
      simp only [stationCk,Bool.and_eq_true] at checked
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        subst en
        exact Or.inl ⟨second,rfl,checked.1.2⟩
      | succ i =>
        have same : previous pred (first::second::rest) (i+1) =
            previous first.c (second::rest) i := by
          cases i with
          | zero => rfl
          | succ n =>
            have bound : n < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        simpa only [List.getElem?_cons_succ,same] using
          ih first.c checked.2 i current

theorem station_moves (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (f : Fin 4) :
    (SourcePiece.tdnStation word jm p col).moves f =
      (entsN p (word.bits[col.val]'col.isLt)).map (fun en =>
        (Position.translate (offset col.val) (P en.c),
          Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile
              jm p (word.bits[col.val]'col.isLt) en))) := by
  simp only [SourcePiece.moves,shiftMoves,List.map_map,plainTile_eq]
  rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq,
      ←Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map]
  rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
  rfl

theorem station_length (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) :
    (r.source.moves r.frame.turn).length = (entsN p (word.bits[col.val]'col.isLt)).length := by
  rw [source,station_moves,List.length_map]

theorem station_move (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) :
    r.localMove = renderEntry r.frame word jm p col
      ((entsN p (word.bits[col.val]'col.isLt))[r.index.val]'(lt_of_lt_of_eq r.index.isLt
        (station_length word jm p col r source))) := by
  unfold Occurrence.localMove
  simp only [source,station_moves,List.getElem_map]
  rfl

/-- Read the original previous tile with an independent natural index.
The explicit source bound avoids rewriting the type of a retained Fin. -/
theorem previous_source (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col)
    (k : Nat) (hk : k < (r.source.moves r.frame.turn).length) (nonzero : k ≠ 0) :
    ((r.source.moves r.frame.turn)[k-1]'(by omega)).1 = Position.translate (offset col.val)
      (P (previous Tile.Construction.Passes.Lift.Lift1J.parentC
          (entsN p (word.bits[col.val]'col.isLt)) k)) := by
  have bound : k-1 < (entsN p (word.bits[col.val]'col.isLt)).length := by
    have eq := station_length word jm p col r source
    omega
  have moves : r.source.moves r.frame.turn =
      (entsN p (word.bits[col.val]'col.isLt)).map (fun en =>
        (Position.translate (offset col.val) (P en.c),Tile.Construction.Frames.Frozen.tile
            r.frame.turn
          (Tile.Construction.Passes.Tdn.StationOrient.strTile jm p (word.bits[col.val]'col.isLt)
              en))) :=
    source ▸ station_moves word jm p col r.frame.turn
  have oldBound : k-1 < (r.source.moves r.frame.turn).length := by omega
  have mapped := congrArg (fun ys : List StringMove => ys[k-1]?) moves
  simp only [List.getElem?_map,List.getElem?_eq_getElem oldBound,
    List.getElem?_eq_getElem bound,Option.map_some,Option.some.injEq] at mapped
  rw [mapped]
  cases k with
  | zero => exact (nonzero rfl).elim
  | succ k =>
    have kb : k < (entsN p (word.bits[col.val]'col.isLt)).length := by omega
    simp only [previous,Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem kb]
    rfl

theorem predecessor (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) :
    r.predecessorLocal = Position.translate (offset col.val)
      (P (previous Tile.Construction.Passes.Lift.Lift1J.parentC
          (entsN p (word.bits[col.val]'col.isLt)) r.index.val)) := by
  unfold Occurrence.predecessorLocal
  split
  next zero =>
    simp only [zero,previous,source,SourcePiece.producer]
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    rfl
  next nonzero =>
    exact previous_source word jm p col r source r.index.val r.index.isLt nonzero

theorem choice_none (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) : r.choice = none := by
  have h := r.choice_eq
  have zero : r.source.choiceReached r.index.val = false := by
    generalize r.index.val = k
    rw [source]
    rfl
  rw [zero] at h
  cases chosen : r.choice with
  | none => rfl
  | some v => rw [chosen] at h; cases h

theorem serial_target (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) (ref : EntryRef)
    (more : r.index.val+1 < (r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (r.source.moves r.frame.turn)[r.index.val+1] := by
  let after : Occurrence := ⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
      ⟨r.index.val+1,more⟩,none,
    by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  refine ⟨after,SourceGraph.serial r after rfl rfl rfl ?_,rfl,rfl,rfl,rfl,?_,rfl⟩
  · unfold ChoiceStep
    rw [choice_none word jm p col r source]
    exact Or.inl rfl
  · change (if h : r.index.val+1 = 0 then r.source.producer else
        ((r.source.moves r.frame.turn)[r.index.val+1-1]'(by omega)).1) = _
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl

theorem head_entry (p b : Bool) :
    ∃ en, (entsN p b).head? = some en ∧ en.c = (-1,1,1) ∧
      en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu ∧ en.ind = zm := by
  obtain ⟨en,hh,hc,ht⟩ := (allShapesN p b).head
  refine ⟨en,hh,hc,ht,?_⟩
  cases station : Tile.Construction.Passes.Tdn.StructJ.stationN p b with
  | nil => simp [Tile.Construction.Passes.Tdn.StructJ.entsN,station,
              Tile.Construction.Passes.Lift.Lift1J.annotate] at hh
  | cons m rest =>
    simp only [Tile.Construction.Passes.Tdn.StructJ.entsN,station,
        Tile.Construction.Passes.Lift.Lift1J.annotate,List.head?_cons,
      Option.some.injEq] at hh
    subst en
    change Tile.Construction.Passes.Lift.Lift1J.dirTo (Tile.Construction.Passes.Lift.Lift1J.P3 m.1)
        Tile.Construction.Passes.Lift.Lift1J.parentC = zm
    change Tile.Construction.Passes.Lift.Lift1J.P3 m.1 = (-1,1,1) at hc
    rw [hc]
    rfl

theorem station_head (f : NativeFrame) (word : WordVersion)
    (jm : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (col : Fin word.bits.length) :
    ((SourcePiece.tdnStation word jm p col).moves f.turn).head? = some
      (Position.translate (offset col.val) (pos (-1) 1 1),
          Tile.Construction.Frames.Frozen.tile f.turn
        (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN
            jm p false)
          (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  rw [station_moves,List.head?_map]
  obtain ⟨en,hh,hc,ht,hi⟩ := head_entry p (word.bits[col.val]'col.isLt)
  rw [hh]
  have reader : Tile.Construction.Passes.Lift.Lift1J.relabel
      (Tile.Construction.Passes.Tdn.StructJ.spellN jm p (word.bits[col.val]'col.isLt))
      (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu) =
      Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN jm p
          false) (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu) := by
    funext d
    rcases d with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;> rfl
  simp only [Option.map_some,hc,Tile.Construction.Passes.Tdn.StationOrient.strTile,ht,reader]
  rfl

theorem station_last (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    r.localMove = (Position.translate (offset col.val) (pos 31 1 0),
      Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Tdn.GuideFork.forkTile jm p)) := by
  have endpoint : ((r.source.moves r.frame.turn)).getLast? = some
      (Position.translate (offset col.val) (pos 31 1 0),
        Tile.Construction.Frames.Frozen.tile r.frame.turn
            (Tile.Construction.Passes.Tdn.GuideFork.forkTile jm p)) := by
    rw [source]
    simp only [SourcePiece.moves,shiftMoves,List.getLast?_map]
    rw [Tile.Construction.Passes.Tdm.TdnParents.tdn_station_last]
    simp only [plainTile_eq]
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    rfl
  rw [List.getLast?_eq_getElem?,show (r.source.moves r.frame.turn).length-1=r.index.val by omega,
    List.getElem?_eq_getElem r.index.isLt,Option.some.injEq] at endpoint
  exact endpoint

theorem next_target (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) (ref : EntryRef)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length)
    (more : col.val+1 < word.bits.length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧ after.localMove =
        (Position.translate (offset col.val) (pos 31 1 1),
            Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Tdn.StructJ.spellN
              jm p false)
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  let next : Fin word.bits.length := ⟨col.val+1,more⟩
  have nonempty : 0 < ((SourcePiece.tdnStation word jm p next).moves r.frame.turn).length := by
    have h := station_head r.frame word jm p next
    cases xs : ((SourcePiece.tdnStation word jm p next).moves r.frame.turn) with
    | nil => simp [xs] at h
    | cons a rest => simp
  let after : Occurrence := ⟨ref,r.ref,.tdnStation word jm p next,r.frame,by trivial,
    by simpa only [source,SourcePiece.context] using r.nonemptyWord,⟨0,nonempty⟩,none,rfl⟩
  refine ⟨after,SourceGraph.join r after
    (source ▸ PieceJoin.tdnNext word jm p col next rfl) rfl last rfl
    (by unfold JoinChoice; rw [source]; exact (choice_none word jm p col r source).symm),rfl,rfl,
        rfl,
    rfl,?_,?_⟩
  · rw [station_last word jm p col r source last]
    change Position.translate (columnOrigin word.bits.length next.val) (pos (-1) 1 0) = _
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl next.isLt]
    funext axis
    fin_cases axis <;> simp [offset,Position.translate,pos,next] <;> ring
  · have first := station_head r.frame word jm p next
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem nonempty,Option.some.injEq] at first
    change ((SourcePiece.tdnStation word jm p next).moves r.frame.turn)[0] = _
    rw [first]
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [offset,Position.translate,pos,next] <;> ring
    · rfl

theorem reset_target (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) (ref : EntryRef)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length)
    (terminal : col.val+1 = word.bits.length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧ after.localMove =
        (Position.translate (offset col.val) (pos 31 2 0),
            Tile.Construction.Frames.Frozen.tile r.frame.turn
          (Tile.Construction.Passes.Tdn.RouteOrient.rTile jm p
              (Tile.Construction.Passes.Tdn.RouteJ.headE
              Tile.Construction.Passes.Tdn.RouteJ.eT))) := by
  let piece := SourcePiece.tdnRoute word jm p
  have first : (piece.moves r.frame.turn).head? = some
      (Position.translate (offset col.val) (pos 31 2 0),
          Tile.Construction.Frames.Frozen.tile r.frame.turn
        (Tile.Construction.Passes.Tdn.RouteOrient.rTile jm p
            (Tile.Construction.Passes.Tdn.RouteJ.headE
            Tile.Construction.Passes.Tdn.RouteJ.eT))) := by
    simp only [piece,SourcePiece.moves,List.head?_map]
    rw [Tile.Construction.Passes.Tdm.TdnParents.routeBody_head]
    simp only [Option.map_some,Tile.Construction.Passes.Tdn.RouteOrient.rTile,plainTile_eq]
    apply congrArg some
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,
                          Tile.Construction.Passes.Out.BtermLiftJ.P,offset,Position.translate,
                          pos] <;> omega
    · rfl
  have nonempty : 0 < (piece.moves r.frame.turn).length := by
    cases xs : piece.moves r.frame.turn with
    | nil => simp [xs] at first
    | cons a rest => simp
  let after : Occurrence := ⟨ref,r.ref,piece,r.frame,by trivial,
    by simpa only [source,SourcePiece.context,piece] using r.nonemptyWord,⟨0,nonempty⟩,none,rfl⟩
  refine ⟨after,SourceGraph.join r after
    (source ▸ PieceJoin.tdnReset word jm p col terminal) rfl last rfl
    (by unfold JoinChoice; rw [source]; exact (choice_none word jm p col r source).symm),rfl,rfl,
        rfl,
    rfl,?_,?_⟩
  · rw [station_last word jm p col r source last]
    change Position.translate (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 1 0) = _
    have eq : word.bits.length-1=col.val := by omega
    rw [eq,columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    rfl
  · change (piece.moves r.frame.turn)[0] = _
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem nonempty,Option.some.injEq] at first
    exact first

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

theorem guard_blocked (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdnStation word jm p col) (q : Pt)
    (member : q ∈ [readGuardC (word.bits[col.val]'col.isLt),
      exitGuardC (decide (col.val+1 = word.bits.length))]) :
    r.frame.place (Position.translate (offset col.val) (P q)) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  simp only [stage,source,SourcePiece.context,Option.elim_some,needs]
  have read : (⟨.read col.val (word.bits[col.val]'col.isLt),r.frame.place
      (Position.translate (columnOrigin word.bits.length col.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits[col.val]'col.isLt)))⟩ : Need) ∈
      strip word r.frame := by
    unfold strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange _,by simp⟩
  have stop : (⟨.exit col.val (decide (col.val+1 = word.bits.length)),r.frame.place
      (Position.translate (columnOrigin word.bits.length col.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (col.val+1 = word.bits.length))))⟩ : Need) ∈
      strip word r.frame := by
    unfold strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange _,by simp⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · refine List.mem_map.mpr ⟨_,read,?_⟩
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    cases word.bits[col.val] <;> rfl
  · refine List.mem_map.mpr ⟨_,stop,?_⟩
    rw [columnOrigin,Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl col.isLt]
    cases decide (col.val+1 = word.bits.length) <;> rfl

/-- The original raw child selects the checked forward station step.
Both strict predecessor and real read/exit blockers are supplied from the
actual source; no station receiver ownership is assumed. -/
theorem raw_station_query (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c=N) (a : history.NonseedOccurrence)
    (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (col : Fin word.bits.length) (source : r.source=.tdnStation word jm p col) :
    let b := word.bits[col.val]'col.isLt
    let final := decide (col.val+1=word.bits.length)
    ∃ en∈entsN p b,r.localMove=renderEntry r.frame word jm p col en ∧
      (history.placement
          c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      ((∃ next∈entsN p b,(entsN p b)[r.index.val+1]?=some next ∧
          (history.placement c).position=r.frame.place
            (Position.translate (offset col.val) (P next.c)) ∧
          (history.placement c).tile (Tile.Construction.Travel.TrvStationOrient.rot r.frame.turn
              next.ind)=some
            (Tile.Construction.Frames.Frozen.label r.frame.turn
                (Tile.Construction.Passes.Tdn.StructJ.spellN jm p b (inLab next)))) ∨
        (r.index.val+1=(r.source.moves r.frame.turn).length ∧
          (history.placement c).position=r.frame.place
            (Position.translate (offset col.val) (P (exitCell final))) ∧
          (history.placement c).tile
            (Tile.Construction.Travel.TrvStationOrient.rot r.frame.turn
                (exitDir final).opposite)=some
            (Tile.Construction.Frames.Frozen.label r.frame.turn
                (Tile.Construction.Passes.Tdn.StructJ.spellN jm p b (exitLab final))))) := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  let b := word.bits[col.val]'col.isLt
  let xs := entsN p b
  have bound : r.index.val < xs.length := lt_of_lt_of_eq r.index.isLt
      (station_length word jm p col r source)
  let en := xs[r.index.val]'bound
  have member : en ∈ entsN p b := List.getElem_mem bound
  have move : r.localMove = renderEntry r.frame word jm p col en :=
      station_move word jm p col r source
  have tile : r.tile = Tile.Construction.Frames.Frozen.tile r.frame.turn
      (Tile.Construction.Passes.Tdn.StationOrient.strTile jm p b en) := congrArg Prod.snd move
  let e := (raw.parent c).direction.opposite
  let d := (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e
  have de : Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d = e :=
      Equiv.apply_symm_apply _ _
  have direction : r.frame.direction d = e := by exact de
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have placed : (history.placement c).position = r.frame.place
      (Position.translate (offset col.val) (nbr (P en.c) d)) := by
    rw [position]
    change nbr (r.frame.place r.localMove.1) e = _
    rw [move,←direction]
    change nbr (r.frame.place (Position.translate (offset col.val) (P en.c)))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,route_nbr_translate]
  have selected := checked_at p b (decide (col.val+1=word.bits.length))
      Tile.Construction.Passes.Lift.Lift1J.parentC xs
    ((allShapesN p b).ck _) r.index.val en (List.getElem?_eq_getElem bound)
  have choose (out : Direction 3) (nextC : Pt) (lab : LL)
      (checked : stepOK [readGuardC b,exitGuardC (decide (col.val+1=word.bits.length))]
        (previous Tile.Construction.Passes.Lift.Lift1J.parentC xs r.index.val) en out nextC lab =
            true) :
      d = out ∧ mv en.c out = nextC ∧ en.t out = some lab := by
    simp only [stepOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq,List.all_eq_true] at checked
    obtain ⟨⟨⟨nextCell,parentFace⟩,notInput⟩,all⟩ := checked
    have alternatives := all d (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs d)
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne,ne_eq,
      Option.isNone_iff_eq_none,List.contains_cons,List.contains_nil,Bool.or_false] at alternatives
    refine ⟨?_,nextCell,parentFace⟩
    rcases alternatives with ((forward | ⟨input,back⟩) | ⟨notInput,blank⟩) | guarded
    · exact forward
    · apply False.elim
      apply fresh
      have same : (history.placement c).position = r.predecessorPosition := by
        rw [placed,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,back]
        change _ = r.frame.place r.predecessorLocal
        rw [predecessor word jm p col r source]
      rw [same]
      exact List.mem_cons_self
    · obtain ⟨label,parentFace,_⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _
        positive
      rw [tile,←de,Tile.Construction.Frames.Frozen.tile_apply] at parentFace
      simp only [Tile.Construction.Passes.Tdn.StationOrient.strTile,
          Tile.Construction.Passes.Lift.Lift1J.relabel,
        Equiv.symm_apply_apply,blank,Option.map_none] at parentFace
      cases parentFace
    · apply False.elim
      apply fresh
      rw [placed,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
      apply guard_blocked word jm p col r source
      simpa only [b,List.mem_cons,List.not_mem_nil,or_false] using guarded
  have receiving (out : Direction 3) (lab : LL) (forward : d=out)
      (face : en.t out = some lab) :
      (history.placement c).tile (Tile.Construction.Travel.TrvStationOrient.rot r.frame.turn
          out.opposite) =
        some (Tile.Construction.Frames.Frozen.label r.frame.turn
            (Tile.Construction.Passes.Tdn.StructJ.spellN jm p b lab)) := by
    obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces _
        _ _ positive
    rw [tile,←de,forward,Tile.Construction.Frames.Frozen.tile_apply] at parentFace
    simp only [Tile.Construction.Passes.Tdn.StationOrient.strTile,
        Tile.Construction.Passes.Lift.Lift1J.relabel,
      Equiv.symm_apply_apply,face,Option.map_some] at parentFace
    have labels := Option.some.inj parentFace
    rw [←labels] at childFace
    change (history.placement c).tile
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn out.opposite) = _
    rw [Tile.Construction.Family.OwnedFrame.turnJ_opp,←forward,de]
    exact childFace

  refine ⟨en,member,move,stock,?_⟩
  rcases selected with ⟨next,get,checked⟩ | ⟨get,checked⟩
  · obtain ⟨forward,cell,face⟩ := choose next.ind.opposite next.c (inLab next) checked
    have required := receiving _ _ forward face
    rw [Direction.opposite_opposite] at required
    refine Or.inl ⟨next,List.mem_of_getElem? get,get,?_,required⟩
    rw [placed,forward,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,cell]
  · obtain ⟨forward,cell,face⟩ := choose (exitDir (decide (col.val+1=word.bits.length)))
      (exitCell (decide (col.val+1=word.bits.length)))
      (exitLab (decide (col.val+1=word.bits.length))) checked
    have last : r.index.val+1=(r.source.moves r.frame.turn).length := by
      have lower := List.getElem?_eq_none_iff.mp get
      have upper := r.index.isLt
      have length := station_length word jm p col r source
      change (entsN p (word.bits[col.val]'col.isLt)).length ≤ r.index.val+1 at lower
      omega
    refine Or.inr ⟨last,?_,receiving _ _ forward face⟩
    rw [placed,forward,Tile.Construction.Passes.Out.BtermLiftJ.nbr_P,cell]

end

end SourceRoute

end Tile.Construction.Passes.Tdn.StationRegistration

namespace Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem tag_lo3_source (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (l : LL)
    (same : Tile.Construction.Passes.Tdn.StructJ.tag j p b l = .rdr j p (.lo false 3)) :
    ∃ q, l = .lo q 3 := by
  cases l with
  | lo q n =>
    have level : n=3 := by simpa [Tile.Construction.Passes.Tdn.StructJ.tag] using same
    subst n
    exact ⟨q,rfl⟩
  | _ => simp [Tile.Construction.Passes.Tdn.StructJ.tag] at same

theorem internal_next_query (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (i : Nat) (next : Ent) (get : (Tile.Construction.Passes.Tdn.StructJ.entsN p b)[i+1]?=some
        next) :
    Tile.Construction.Passes.Tdn.StructJ.spellN j p b (inLab next) ≠
        Tile.Construction.Passes.Tdn.Core.lo j p 3 := by
  intro same
  have member := List.mem_of_getElem? get
  have labels : Tile.Construction.Passes.Tdn.StructJ.spellG
      (Tile.Construction.Passes.Tdn.StructJ.tag j p b (inLab next)) =
      Tile.Construction.Passes.Tdn.StructJ.spellG (.rdr j p (.lo false 3)) := by
    rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag]
    exact same
  have tagged := Tile.Construction.Probe.SpellFaithful3.spellN_inj _ _
    (NativeReceiver.input_canon j p b next member) rfl labels
  obtain ⟨q,input⟩ := tag_lo3_source j p b (inLab next) tagged
  exact Tile.Construction.Passes.Tdn.StationNoninitial.station_noninitial_ne_lo3 p b (i+1)
    (by omega) next get q input

theorem place_injective (f : NativeFrame) : Function.Injective f.place := by
  intro a b equal
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel equal

theorem input_of_neighbor (r : Occurrence) (e : Direction 3)
    (edge : nbr r.position e=r.predecessorPosition) : r.inputFace=e := by
  let d := (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e
  have dir : r.frame.direction d=e := by
    change (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn)
        ((Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e)=e
    exact Equiv.apply_symm_apply _ _
  have native : nbr r.localMove.1 d=r.predecessorLocal := by
    apply place_injective r.frame
    rw [←Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change nbr (r.frame.place r.localMove.1) (r.frame.direction d)=r.frame.place r.predecessorLocal
    rw [dir]
    exact edge
  change r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)=e
  rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ native]
  exact dir

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- All original station cells and columns select their exact original child.
The internal, next-column LO3 and final reset receivers are derived from the
same complete physical stock, with no caller-owned receiver premise. -/
theorem raw_tdn_station_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c=N) (a : history.NonseedOccurrence)
    (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (col : Fin word.bits.length) (source : r.source=.tdnStation word jm p col) :
    ∃ after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨en,member,move,stock,selected⟩ :=
    raw_station_query T c hc a ha parent r registered word jm p col source
  let b := word.bits[col.val]'col.isLt
  have target : ∃ after : Occurrence, SourceGraph r after ∧
      after.ref=.birth (history.rank c) ∧ after.parent=r.ref ∧ after.choice=none ∧
      after.frame=r.frame ∧ after.predecessorLocal=r.localMove.1 ∧
      (history.placement c).position=after.position ∧ (history.placement c).tile=after.tile := by
    rcases selected with ⟨next,nextMember,get,position,required⟩ | ⟨last,position,required⟩
    · have whole := NativeReceiver.star_station_internal jm p b next nextMember
        (internal_next_query jm p b r.index.val next get) r.frame.turn
        (history.placement c).tile stock required
      obtain ⟨nextBound,nextEq⟩ := List.getElem?_eq_some_iff.mp get
      have more : r.index.val+1 < (r.source.moves r.frame.turn).length :=
        lt_of_lt_of_eq nextBound (station_length word jm p col r source).symm
      obtain ⟨after,graph,ref,parentEq,none,frame,pred,afterMove⟩ :=
        serial_target word jm p col r source (.birth (history.rank c)) more
      have rendered : after.localMove=renderEntry r.frame word jm p col next := by
        have moves : r.source.moves r.frame.turn =
            (Tile.Construction.Passes.Tdn.StructJ.entsN p b).map
                (fun entry => renderEntry r.frame word jm p col entry) := by
          rw [source,station_moves]
          rfl
        have lookup : (r.source.moves r.frame.turn)[r.index.val+1]? =
            some (renderEntry r.frame word jm p col next) := by
          have mapped (i : Nat) (entry : (Tile.Construction.Passes.Tdn.StructJ.entsN p b)[i]?=some
              next) :
              ((Tile.Construction.Passes.Tdn.StructJ.entsN p b).map
                (fun item => renderEntry r.frame word jm p col item))[i]? =
                some (renderEntry r.frame word jm p col next) := by
            rw [List.getElem?_map,entry]
            rfl
          exact (congrArg (fun xs : List StringMove => xs[r.index.val+1]?) moves).trans
            (mapped (r.index.val+1) get)
        exact afterMove.trans (Option.some.inj ((List.getElem?_eq_getElem more).symm.trans lookup))
      refine ⟨after,graph,ref,parentEq,none,frame,pred,?_,?_⟩
      · change _=after.frame.place after.localMove.1
        rw [frame,rendered]
        exact position
      · change _=after.localMove.2
        rw [rendered]
        exact whole
    · by_cases terminal : col.val+1=word.bits.length
      · simp only [terminal,decide_true,exitDir,exitCell,exitLab,ite_true] at position required
        let first := Tile.Construction.Passes.Tdn.RouteJ.headE
                    Tile.Construction.Passes.Tdn.RouteJ.eT
        have firstMember : first ∈ Tile.Construction.Passes.Tdn.RouteReceiving.actualE := by
          simp only [Tile.Construction.Passes.Tdn.RouteReceiving.actualE,List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inl
            (List.mem_of_head? (show Tile.Construction.Passes.Tdn.RouteJ.eT.head?=some first
                from rfl)))))
        have receives : (history.placement c).tile
            (Tile.Construction.Travel.TrvStationOrient.rot r.frame.turn first.ind)=some
            (Tile.Construction.Frames.Frozen.label r.frame.turn
                (Tile.Construction.Passes.Tdn.RouteJ.spellT jm p
                (Tile.Construction.Passes.Tdn.RouteJ.inLabR first))) := by
          exact required
        have whole := Tile.Construction.Passes.Tdn.RouteReceiving.star_route jm p first firstMember
          r.frame.turn (history.placement c).tile stock receives
        obtain ⟨after,graph,ref,parentEq,none,frame,pred,afterMove⟩ :=
          reset_target word jm p col r source (.birth (history.rank c)) last terminal
        refine ⟨after,graph,ref,parentEq,none,frame,pred,?_,?_⟩
        · change _=after.frame.place after.localMove.1
          rw [frame,afterMove]
          exact position
        · change _=after.localMove.2
          rw [afterMove]
          exact whole
      · simp only [terminal,decide_false,exitDir,exitCell,exitLab,
          Bool.false_eq_true,ite_false] at position required
        have receives : (history.placement c).tile zm=some
            (Tile.Construction.Frames.Frozen.label r.frame.turn
                (Tile.Construction.Passes.Tdn.Core.lo jm p 3)) := by
          have vertical : Tile.Construction.Travel.TrvStationOrient.rot r.frame.turn zm=zm := by
            generalize r.frame.turn=f
            fin_cases f <;> rfl
          change (history.placement c).tile (Tile.Construction.Travel.TrvStationOrient.rot
              r.frame.turn zm)=
            some (Tile.Construction.Frames.Frozen.label r.frame.turn
                (Tile.Construction.Passes.Tdn.Core.lo jm p 3)) at required
          rw [vertical] at required
          exact required
        have whole := Tile.Construction.Passes.Tdn.RouteReceiving.star_lo3 jm p r.frame.turn
          (history.placement c).tile stock receives
        have more : col.val+1<word.bits.length := by have bound:=col.isLt; omega
        obtain ⟨after,graph,ref,parentEq,none,frame,pred,afterMove⟩ :=
          next_target word jm p col r source (.birth (history.rank c)) last more
        have lu : Tile.Construction.Passes.Lift.Lift1J.relabel
            (Tile.Construction.Passes.Tdn.StructJ.spellN jm p false)
            (Tile.Construction.Passes.Lift.Lift1J.readerTileL
                false .lu)=Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 jm p := by
          funext d
          rcases d with ⟨axis,sign⟩
          fin_cases axis <;> cases sign <;> rfl
        refine ⟨after,graph,ref,parentEq,none,frame,pred,?_,?_⟩
        · change _=after.frame.place after.localMove.1
          rw [frame,afterMove]
          exact position
        · change _=after.localMove.2
          rw [afterMove,lu]
          exact whole
  obtain ⟨after,graph,ref,parentEq,none,frame,pred,position,tile⟩ := target
  obtain ⟨placed,_,positive,_⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc a ha
      parent
  rw [registered] at placed positive
  let e := (raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at placed
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [frame,pred]
  have incoming : after.inputFace=e.opposite := by
    apply input_of_neighbor
    rw [predecessor,←position,placed,nbr_nbr_opposite]
  have successor : SourceSuccessor r after := by
    refine ⟨graph,parentEq,predecessor.symm,?_,?_⟩
    · rw [incoming,←position,placed,nbr_nbr_opposite]
    · obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces
        _ _ _ positive
      refine ⟨label,?_,?_⟩
      · rw [incoming,←tile]
        exact childFace
      · rw [incoming,Direction.opposite_opposite]
        exact parentFace
  exact ⟨after,successor,ref,parentEq,none,Prod.ext position tile⟩

/-- Complete original TDN station registration from the actual raw parent,
strict earlier Tower and original source word, pass, parity and column. -/
theorem raw_tdn_station_admitted_proof (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (col : Fin word.bits.length) (source : r.source=.tdnStation word jm p col) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,ref,parentEq,none,node⟩ :=
    raw_tdn_station_node T c hc a ha parent r registered word jm p col source
  have binding := (prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (outgoing_none_bound after c ref none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact parentEq.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.outgoing r after successor
  · intro d hd
    cases hd

end

end Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdn in
open Tile.Construction.Passes.Tdn.StationRegistration in
open Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab) in
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs) in
open Tile.Simulation in
open Tile.Construction.Passes.Tdn.StructJ (entsN) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (zm) in
open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab exitDir exitCell exitLab) in
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (word : WordVersion) (jm : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (col : Fin word.bits.length) (source : r.source=.tdnStation word jm p col),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute.raw_tdn_station_admitted_proof
end
