-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:29:51.951801+00:00
-- url     : https://prove2.me/submissions/626d3191-5168-4816-a49c-62e023cb570c

import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Theorems.hex_41.hex_67.Thm_Tile_Construction_Passes_Tdm_LabelDir_station_oriented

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

set_option backward.isDefEq.respectTransparency false in
theorem stock_product {Label' : Type} [DecidableEq Label'] (P : Type) [Fintype P]
    (φ : P → PhysicalTile 3 Label → PhysicalTile 3 Label') (F : Family Label) :
    (F.product P φ).stock = Finset.univ.biUnion fun a => F.stock.image (φ a) := by
  ext t
  simp only [stock, product, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨a, i, h⟩ => ⟨a, F.gen i, ⟨i, rfl⟩, h⟩,
    fun ⟨a, s, ⟨i, hi⟩, hs⟩ => ⟨a, i, by rw [hi, hs]⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Tdm.ForkFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ForkFamily

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.North

theorem incomingDir_eq_xm : incomingDir = xm := by decide

end Tile.Construction.Passes.Tdm.ForkFamily



end

-- source: Tile.Construction.Passes.Tdm.RouteOrder
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteOrder

open Tile.ATAM Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Passes.Tdm.RouteFamily

open Tile.Construction.Passes.Tdm.RouteShear

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

theorem base_mem_shearedRoleOrder (n0 : Nat) (r : Role)
    (hr : r ∈ routeRoleOrder n0) :
    .base r ∈ shearedRoleOrder n0 := by
  simp only [shearedRoleOrder, List.mem_flatMap]
  refine ⟨r, hr, ?_⟩
  cases r with
  | tail i => simp [expandRole]
  | tailFork => simp [expandRole]
  | lowerFirst i =>
      by_cases h₁ : i.val = 11
      · simp [expandRole, h₁]
      · by_cases h₂ : i.val = 36 <;> simp [expandRole, h₁, h₂]
  | lowerMiddle i =>
      by_cases h₁ : i.val = 11
      · simp [expandRole, h₁]
      · by_cases h₂ : i.val = 36 <;> simp [expandRole, h₁, h₂]
  | west i => simp [expandRole]
  | middleFork => simp [expandRole]
  | head i =>
      by_cases h : i.val = 12 <;> simp [expandRole, h]

/-- Two source stations already exhibit every physical route role: the first
station supplies `lowerFirst`, and the replicated middle station supplies
`lowerMiddle`.  Longer routes repeat these same physical types. -/
theorem routeRole_mem_two (r : Role) : r ∈ routeRoleOrder 1 := by
  cases r with
  | tail i =>
      simp [routeRoleOrder, tailRoles]
  | tailFork =>
      simp [routeRoleOrder]
  | lowerFirst i =>
      simp [routeRoleOrder, firstBlock, lowerFirstRoles]
  | lowerMiddle i =>
      simp [routeRoleOrder, middleBlock, lowerMiddleRoles]
  | west i =>
      simp [routeRoleOrder, firstBlock, westRoles]
  | middleFork =>
      simp [routeRoleOrder, firstBlock]
  | head i =>
      simp [routeRoleOrder, headRoles]

theorem crossing_after_mem_two (c : Crossing) :
    (match c with
      | .lowerFirstUp => Role.lowerFirst ⟨11, by decide⟩
      | .lowerFirstDown => Role.lowerFirst ⟨36, by decide⟩
      | .lowerMiddleUp => Role.lowerMiddle ⟨11, by decide⟩
      | .lowerMiddleDown => Role.lowerMiddle ⟨36, by decide⟩
      | .headUp => Role.head ⟨12, by decide⟩) ∈ routeRoleOrder 1 := by
  cases c <;> apply routeRole_mem_two

theorem bridge_mem_shearedRoleOrder_two (c : Crossing) (k : Fin 7) :
    .bridge c k ∈ shearedRoleOrder 1 := by
  simp only [shearedRoleOrder, List.mem_flatMap]
  refine ⟨match c with
    | .lowerFirstUp => Role.lowerFirst ⟨11, by decide⟩
    | .lowerFirstDown => Role.lowerFirst ⟨36, by decide⟩
    | .lowerMiddleUp => Role.lowerMiddle ⟨11, by decide⟩
    | .lowerMiddleDown => Role.lowerMiddle ⟨36, by decide⟩
    | .headUp => Role.head ⟨12, by decide⟩,
    crossing_after_mem_two c, ?_⟩
  cases c <;> fin_cases k <;> simp [expandRole, bridgeRoles]

/-- The finite semantic index is exactly witnessed by the two-station source
order after inserting the five shear bridges. -/
theorem shearedRole_mem_two (r : ShearedRole) :
    r ∈ shearedRoleOrder 1 := by
  cases r with
  | base r => exact base_mem_shearedRoleOrder 1 r (routeRole_mem_two r)
  | bridge c k => exact bridge_mem_shearedRoleOrder_two c k

end Tile.Construction.Passes.Tdm.RouteOrder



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

-- source: Tile.Construction.Passes.Tdm.PassFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.PassFamily

open Tile.ATAM Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

namespace Guide

open Tile.Construction.Passes.Tdm.GuideFamily

open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint)

theorem stock :
    family.stock = Finset.univ.biUnion fun q : Params =>
      baseFamily.stock.image (GlueLift.liftTile (relabel q)) := by
  exact Tile.Construction.Family.Family.stock_product Params
    (fun q t => GlueLift.liftTile (relabel q) t) baseFamily

end Guide

open Tile.Construction.Passes.Tdm.StationShear

open Tile.Construction.Passes.Tdm.ForkFamily

open Tile.Construction.Passes.Tdm.RouteShear

theorem component_stock :
    componentFamily.stock =
      ((shearedStationFamily.stock ∪ Guide.family.stock) ∪ forkFamily.stock) ∪
        shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Passes.Tdm.PassFamily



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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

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

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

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

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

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

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

/-- The face grammar, kernel-checked on the five fixed blocks. -/
theorem facesOK_true : facesOK = true := by decide +kernel

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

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

theorem inFaceR (en : EntR) (h : (en.t en.ind).isSome = true) :
    en.t en.ind = some (inLabR en) := by
  unfold inLabR
  cases ht : en.t en.ind with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some l => rfl

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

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

theorem relabel_setFaceR (g : LR → String) (t : PhysicalTile 3 LR) (d : Direction 3)
    (o : Option LR) :
    relabel g (setFaceR t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceR, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem serialTile_relabel (g : LR → String) (xs : List Pt) (producer : Pt) (incoming : LR)
    (edge : ℕ → LR) (finalPort : Option (Direction 3 × LR)) (i : Fin xs.length) :
    relabel g (serialTileR xs producer incoming edge finalPort i) =
      Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer (g incoming) (g ∘ edge)
        (finalPort.map fun x => (x.1, g x.2)) i := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile, serialTileR, relabel,
    Tile.Construction.Passes.Lift.Lft1Route.point, Tile.Construction.Passes.Lift.Lft1Route.prior,
    Tile.Construction.Passes.Tdm.RouteFamily.point, Tile.Construction.Passes.Tdm.RouteFamily.prior]
  cases finalPort with
  | none => split_ifs <;> simp_all
  | some fp => split_ifs <;> simp_all

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem tilesEqR_sound : ∀ {A B : List (PhysicalTile 3 LR)}, tilesEqR A B = true → A = B
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    simp only [tilesEqR, Bool.and_eq_true] at h
    rw [tileEqR_sound h.1, tilesEqR_sound h.2]
  | [], _ :: _, h => by simp [tilesEqR] at h
  | _ :: _, [], h => by simp [tilesEqR] at h

theorem blk_T : tilesEqR (eT.map EntR.t) (rT.map roleTileL) = true := by decide +kernel

theorem blk_Lt : tilesEqR ((eLo true).map EntR.t) ((rLo true).map roleTileL) = true := by
  decide +kernel

theorem blk_Lf : tilesEqR ((eLo false).map EntR.t) ((rLo false).map roleTileL) = true := by
  decide +kernel

theorem blk_W : tilesEqR (eW.map EntR.t) (rW.map roleTileL) = true := by decide +kernel

theorem blk_H : tilesEqR (eH.map EntR.t) (rH.map roleTileL) = true := by decide +kernel

/-- **The five fixed blocks are the role blocks.** -/
theorem blocks_roles : eT.map EntR.t = rT.map roleTileL ∧
    (∀ f, (eLo f).map EntR.t = (rLo f).map roleTileL) ∧
    eW.map EntR.t = rW.map roleTileL ∧ eH.map EntR.t = rH.map roleTileL :=
  ⟨tilesEqR_sound blk_T, fun f => match f with
    | true => tilesEqR_sound blk_Lt
    | false => tilesEqR_sound blk_Lf, tilesEqR_sound blk_W, tilesEqR_sound blk_H⟩

theorem flatMap_replicate_flatten {α β : Type} (f : α → List β) (l : List α) :
    ∀ n : ℕ, (List.replicate n l).flatten.flatMap f = (List.replicate n (l.flatMap f)).flatten
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, List.flatten_cons, List.flatMap_append,
      flatMap_replicate_flatten f l n]

/-- **The source role order, by blocks.** -/
theorem shearedRoleOrder_blocks (n0 : ℕ) :
    shearedRoleOrder n0 = rT ++ rLo true ++ rW ++
      (List.replicate n0 (rLo false ++ rW)).flatten ++ rH := by
  simp only [shearedRoleOrder, routeRoleOrder, firstBlock, middleBlock, List.flatMap_append,
    flatMap_replicate_flatten, rT, rLo, rW, rH, if_true, Bool.false_eq_true, if_false,
    List.append_assoc]

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS allShapesN globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem mono {R R' : String → Direction 3 → Prop} (h : ∀ L d, R L d → R' L d)
    {T : PhysicalTile 3 String} {i : Direction 3} (hT : OrientedBy R T i) : OrientedBy R' T i :=
  ⟨fun L hL => h _ _ (hT.1 L hL), fun e L hL he => h _ _ (hT.2 e L hL he)⟩

end Tile.Construction.Family.FOrientCore



end

-- source: Tile.Construction.Passes.Tdn.StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (northAfter returnAfter)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN tag entsN dirG allShapesN stationN orderedStationN nativeStationN outerBaseMoveN bridgeTileN northBridgeMovesN returnBridgeMovesN entsN_map)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab inFace_some LL guidePieceL forkTileL MoveL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem ordered_sub (p b : Bool) (m : MoveL) (hm : m ∈ orderedStationN p b) : m ∈ stationN p b := by
  unfold stationN
  exact List.mem_append_left _ (List.mem_append_left _ hm)

theorem moved_mem (p b : Bool) (m : MoveL) (hm : m ∈ nativeStationN p b) :
    outerBaseMoveN p b m ∈ orderedStationN p b := by
  unfold orderedStationN
  refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
  split_ifs <;> simp

theorem north_at (p b : Bool) : ∃ m ∈ nativeStationN p b, m.1 = northAfter p := by
  cases p <;> cases b <;> decide +kernel

theorem return_at (p b : Bool) :
    ∃ m ∈ nativeStationN p b, m.1 = returnAfter p ∧ m.1 ≠ northAfter p := by
  cases p <;> cases b <;> decide +kernel

theorem bridge_mem (p b : Bool) (c : Tile.Construction.Passes.Tdn.Station.Crossing) (k : Fin 7) :
    ∃ m ∈ stationN p b, m.2 = bridgeTileN p b c k := by
  cases c with
  | north =>
    obtain ⟨m, hm, hpos⟩ := north_at p b
    refine ⟨(pos (Tile.Construction.Passes.Tdm.North.storeX p) 13 (2 - (k.val : Int)),
        bridgeTileN p b .north k),
      ordered_sub p b _ ?_, rfl⟩
    unfold orderedStationN
    refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
    rw [if_pos hpos]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  | returning =>
    obtain ⟨m, hm, hpos, hne⟩ := return_at p b
    refine ⟨(pos (Tile.Construction.Passes.Tdn.Station.returnX p) 12 (-4 + (k.val : Int)),
      bridgeTileN p b .returning k), ordered_sub p b _ ?_, rfl⟩
    unfold orderedStationN
    refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
    rw [if_neg hne, if_pos hpos]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)

end Tile.Construction.Passes.Tdn.StationOrient



end

-- source: Tile.Construction.Passes.Tdm.StationRef
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode modeSpell guidePortSpell)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.StructJ (readerN storeN returningN returnTileN loTailN rawNativeN patchLo3N bridge0N bridge1N nativeStationN outerBaseMoveN bridgeTileN shearBridgeTileN northCrossedN returnCrossedN orderedStationN northBridgeMovesN returnBridgeMovesN stationN entsN entsN_map relabel_tile2N relabel_tile3N relabel_setFace)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL Ent guidePieceL guideTileL forkTileL)

theorem reader_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.reader j μ p b =
        (readerN b).map (relabelMove (spellM j μ p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdm.North.reader, readerN, relabelMove, relabel_tile2N,
        relabel_tile3N,
      spellM, spellBaseM, Tile.Construction.Passes.Tdm.North.sa] <;> rfl

theorem store_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.store j μ p b =
        (storeN p b).map (relabelMove (spellM j μ p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.store, storeN, relabelMove, relabel_tile2N,
      spellM, spellBaseM, Tile.Construction.Passes.Tdm.North.sa,
          Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.returning j μ p b =
      (returningN p b).map (relabelMove (spellM j μ p b)) := by
  simp only [Tile.Construction.Passes.Tdm.North.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [Tile.Construction.Passes.Tdm.North.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellM j μ p b)]
  rfl

theorem loTail_eq (j : Pass) (μ : Mode) (p : Bool) :
    Tile.Construction.Passes.Tdm.North.loTail j μ p = (loTailN p).map
        (relabelMove (spellM j μ p false)) := by
  cases p <;> simp [Tile.Construction.Passes.Tdm.North.loTail, loTailN, relabelMove, relabel_tile2N,
    spellM, spellBaseM] <;> rfl

theorem loTail_eq' (j : Pass) (μ : Mode) (p b : Bool) :
    (loTailN p).map (relabelMove (spellM j μ p b)) =
      (loTailN p).map (relabelMove (spellM j μ p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellM, spellBaseM]

theorem rawNative_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.rawNative j μ p b =
      (rawNativeN p b).map (relabelMove (spellM j μ p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j μ p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (μ : Mode) (p b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q (relabel (spellM j μ p b) t) =
      relabel (spellM j μ p b) (patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

theorem withFace_bridge (j : Pass) (μ : Mode) (p b : Bool) (t : PhysicalTile 3 LL)
    (d : Direction 3) (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace (relabel (spellM j μ p b) t) d
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b k o)) =
      relabel (spellM j μ p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.North.nativeStation j μ p b =
      (nativeStationN p b).map (relabelMove (spellM j μ p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.nativeStation, rawNative_eq, nativeStationN,
      List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel,
        Tile.Construction.Passes.Tdm.North.bridge0,
      Tile.Construction.Passes.Tdm.North.bridge1, bridge0N, bridge1N, relabel_tile2N, spellM,
          spellBaseM] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (μ : Mode) (p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j μ p b
        (relabelMove (spellM j μ p b) m) =
      relabelMove (spellM j μ p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove, outerBaseMoveN, relabelMove]
  rw [show Tile.Construction.Passes.Tdm.StationShear.northBefore =
      Tile.Construction.Passes.Tdn.Station.northBefore from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.northAfter =
        Tile.Construction.Passes.Tdn.Station.northAfter from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.returnBefore =
        Tile.Construction.Passes.Tdn.Station.returnBefore from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.returnAfter =
        Tile.Construction.Passes.Tdn.Station.returnAfter from rfl,
    show Tile.Construction.Passes.Tdm.StationShear.outerShift =
        Tile.Construction.Passes.Tdn.Station.outerShift from rfl]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem shearBridge_relabel (j : Pass) (μ : Mode) (p b : Bool) (crossed : LL) (k : ℕ)
    (i o : Direction 3) :
    relabel (spellM j μ p b) (shearBridgeTileN crossed k i o) =
      Tile.Construction.Family.F0Tdm.shearBridgeTile (spellM j μ p b crossed) k i o := by
  funext e
  simp only [relabel, shearBridgeTileN, tile2L, Tile.Construction.Family.F0Tdm.shearBridgeTile]
  split_ifs <;> rfl

theorem bridgeTile_north (j : Pass) (μ : Mode) (p b : Bool) (k : Fin 7) :
    relabel (spellM j μ p b) (bridgeTileN p b .north k) =
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile j μ p b .north k := by
  simp only [bridgeTileN, Tile.Construction.Passes.Tdm.StationShear.bridgeTile]
  split_ifs <;> rw [shearBridge_relabel] <;> rfl

theorem bridgeTile_return (j : Pass) (μ : Mode) (p b : Bool) (k : Fin 7) :
    relabel (spellM j μ p b) (bridgeTileN p b .returning k) =
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile j μ p b .returning k := by
  simp only [bridgeTileN, Tile.Construction.Passes.Tdm.StationShear.bridgeTile]
  split_ifs <;> rw [shearBridge_relabel] <;> rfl

theorem stationN_ent (j : Pass) (μ : Mode) (p b : Bool) (m : MoveL) (hm : m ∈ stationN p b) :
    ∃ en ∈ entsN p b, relabel (spellM j μ p b) m.2 = strTileM j μ p b en := by
  rw [← entsN_map] at hm
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
  exact ⟨en, hen, rfl⟩

theorem base_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.stationBaseFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  obtain ⟨⟨⟨⟨j, μ, p⟩, b⟩, i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hm := List.getElem_mem i.isLt
  change _ ∈ (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b).map
    (Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j μ p b) at hm
  obtain ⟨m', hm', he⟩ := List.mem_map.mp hm
  rw [nativeStation_eq] at hm'
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
  rw [outerBaseMove_relabel] at he
  obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p b _
    (Tile.Construction.Passes.Tdn.StationOrient.ordered_sub p b _
        (Tile.Construction.Passes.Tdn.StationOrient.moved_mem p b m0 hm0))
  refine ⟨j, μ, p, b, en, hen, ?_⟩
  change ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b)[i.val]'i.isLt).2 = _
  rw [← hen', ← he]
  rfl

theorem bridge_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.stationBridgeFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  obtain ⟨⟨⟨⟨j, μ, p⟩, b⟩, c, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change ∃ j' μ' p' b' en, en ∈ entsN p' b' ∧
    Tile.Construction.Passes.Tdm.StationShear.bridgeTile j μ p b c k = strTileM j' μ' p' b' en
  cases c with
  | north =>
    obtain ⟨m, hm, hmt⟩ := Tile.Construction.Passes.Tdn.StationOrient.bridge_mem p b .north k
    obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p b m hm
    refine ⟨j, μ, p, b, en, hen, ?_⟩
    rw [← hen', hmt, bridgeTile_north]
  | returning =>
    obtain ⟨m, hm, hmt⟩ := Tile.Construction.Passes.Tdn.StationOrient.bridge_mem p b .returning k
    obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p b m hm
    refine ⟨j, μ, p, b, en, hen, ?_⟩
    rw [← hen', hmt, bridgeTile_return]

theorem guide_tile (j : Pass) (μ : Mode) (p b : Bool) (i : Fin 63) :
    GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel (j, μ, p))
        (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i) =
      relabel (spellM j μ p b) (guideTileL i) := by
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

theorem guide_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  rw [Tile.Construction.Passes.Tdm.PassFamily.Guide.stock] at ht
  obtain ⟨⟨j, μ, p⟩, -, ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  have hm : ((pos (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i).1
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i).2.1
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i).2.2 : Position 3), guideTileL i) ∈
          stationN p false := by
    unfold stationN
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p false _ hm
  refine ⟨j, μ, p, false, en, hen, ?_⟩
  change GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel (j, μ, p))
    (Tile.Construction.Passes.Tdm.GuideFamily.baseFamily.gen i) = _
  rw [← hen']
  exact guide_tile j μ p false i

theorem fork_eq (j : Pass) (μ : Mode) (p b : Bool) :
    Tile.Construction.Passes.Tdm.ForkFamily.forkTile j μ p =
        relabel (spellM j μ p b) forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.ForkFamily.forkTile,
      Tile.Construction.Passes.Tdm.North.tile3, relabel, forkTileL,
    Tile.Construction.Passes.Tdm.ForkFamily.incomingDir_eq_xm]
  split_ifs <;> rfl

theorem fork_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  obtain ⟨⟨j, μ, p⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hm : ((pos 31 1 0 : Position 3), forkTileL) ∈ stationN p false := by
    unfold stationN
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨en, hen, hen'⟩ := stationN_ent j μ p false _ hm
  refine ⟨j, μ, p, false, en, hen, ?_⟩
  change Tile.Construction.Passes.Tdm.ForkFamily.forkTile j μ p = _
  rw [← hen', fork_eq j μ p false]

/-- **Every TDM station, bridge, guide and fork tile is a station entry tile.** -/
theorem mem_station_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock ∨
      t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock ∨
      t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) :
    ∃ j μ p b en, en ∈ entsN p b ∧ t = strTileM j μ p b en := by
  rcases ht with ht | ht | ht
  · rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at ht
    rcases ht with ht | ht
    · exact base_cases t ht
    · exact bridge_cases t ht
  · exact guide_cases t ht
  · exact fork_cases t ht

end Tile.Construction.Passes.Tdm.StationRef



end

-- source: Tile.Construction.Passes.Tdn.RouteOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR inFaceR faces_all spellT roleTileL)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem role_ent (r : ShearedRole) : ∃ en ∈ allE, en.t = roleTileL r := by
  have hr := Tile.Construction.Passes.Tdm.RouteOrder.shearedRole_mem_two r
  rw [Tile.Construction.Passes.Tdn.RouteJ.shearedRoleOrder_blocks 1] at hr
  obtain ⟨hT, hLo, hW, hH⟩ := Tile.Construction.Passes.Tdn.RouteJ.blocks_roles
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := Tile.Construction.Passes.Tdn.RouteJ.sub_allE
  have key : ∀ (L : List ShearedRole) (E : List EntR), E.map EntR.t = L.map roleTileL →
      (∀ x ∈ E, x ∈ allE) → r ∈ L → ∃ en ∈ allE, en.t = roleTileL r := by
    intro L E hE hs hrL
    have hm : roleTileL r ∈ E.map EntR.t := hE ▸ List.mem_map_of_mem hrL
    obtain ⟨en, hen, he⟩ := List.mem_map.mp hm
    exact ⟨en, hs en hen, he⟩
  simp only [List.replicate_one, List.flatten_singleton, List.mem_append] at hr
  rcases hr with ((((h | h) | h) | (h | h)) | h)
  · exact key _ _ hT sT h
  · exact key _ _ (hLo true) sLt h
  · exact key _ _ hW sW h
  · exact key _ _ (hLo false) sLf h
  · exact key _ _ hW sW h
  · exact key _ _ hH sH h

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

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR inFaceR faces_all roleTileU roleTileL baseTileL bridgeRoleL tailTileL lowerTileL headTileL clearAndSetL tile2R relabel_setFaceR serialTile_relabel crossedL)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Family.FOrientCore (OrientedBy)

theorem roleTileU_spellM (j : Pass) (μ : Mode) (p : Bool) (r : Role) :
    relabel (spellTM j μ p) (roleTileU r) = Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p
        r := by
  cases r with
  | tail i => rw [roleTileU, tailTileL, serialTile_relabel]; rfl
  | tailFork =>
    funext e; simp only [roleTileU, relabel, tailForkTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile]; split_ifs <;> rfl
  | lowerFirst i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | lowerMiddle i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | west i =>
    funext e; simp only [roleTileU, relabel, westTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.westTile]; split_ifs <;> rfl
  | middleFork =>
    funext e; simp only [roleTileU, relabel, middleForkTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile]; split_ifs <;> rfl
  | head i => rw [roleTileU, headTileL, serialTile_relabel]; rfl

theorem shearBridgeR (j : Pass) (μ : Mode) (p : Bool) (crossed : LR) (k : ℕ)
    (i o : Direction 3) :
    relabel (spellTM j μ p) (tile2R i (.shear crossed k) o (.shear crossed (k + 1))) =
      Tile.Construction.Family.F0Tdm.shearBridgeTile (spellTM j μ p crossed) k i o := by
  funext e
  simp only [relabel, tile2R, Tile.Construction.Family.F0Tdm.shearBridgeTile]
  split_ifs <;> rfl

/-- **The local role tiles spelled are the TDM source role tiles.** -/
theorem roleTileL_spellM (j : Pass) (μ : Mode) (p : Bool) (r : ShearedRole) :
    relabel (spellTM j μ p) (roleTileL r) = Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile
        j μ p r := by
  cases r with
  | base r =>
    have hb := roleTileU_spellM j μ p
    cases r with
    | lowerFirst i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
        Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.lowerFirst i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | lowerMiddle i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
        Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.lowerMiddle i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | head i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
        Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.head i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | tail i => exact hb (.tail i)
    | tailFork => exact hb .tailFork
    | west i => exact hb (.west i)
    | middleFork => exact hb .middleFork
  | bridge c k =>
    cases c <;>
    simp only [roleTileL, bridgeRoleL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
      Tile.Construction.Passes.Tdm.RouteShear.bridgeTile] <;>
    split_ifs <;> rw [shearBridgeR] <;> rfl

/-- **Every TDM route tile is a block entry tile.** -/
theorem mem_route_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) :
    ∃ j μ p en, en ∈ allE ∧ t = rTileM j μ p en := by
  obtain ⟨⟨⟨j, μ, p⟩, r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Tdn.RouteOrient.role_ent r
  refine ⟨j, μ, p, en, hen, ?_⟩
  change Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile j μ p r = _
  rw [← roleTileL_spellM, rTileM, he]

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

theorem in_some (j : Pass) (μ : Mode) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    (rTileM j μ p en en.ind).isSome = true := by
  change ((en.t en.ind).map (spellTM j μ p)).isSome = true
  rw [Option.isSome_map]
  exact (faces_all en hen).1

end Tile.Construction.Passes.Tdm.RouteRef



end

-- source: Tile.Construction.Passes.Tdm.LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN allShapesN)

open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem in_some (jm : Pass) (μ : Mode) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    (strTileM jm μ p b en en.ind).isSome = true := by
  have h := inFace_some ((allShapesN p b).ent en hen).1
  simp only [strTileM, relabel, h, Option.map_some, Option.isSome_some]

end Tile.Construction.Passes.Tdm.LabelDir



end

-- source: Tile.Construction.Passes.Tdm.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp)

open Tile.Construction.Passes.Tdm.StationRef (spellM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem tdm_oriented_proof (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    ∃ i, OrientedBy RecvTdm t i ∧ (t i).isSome = true := by
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · obtain ⟨j, μ, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inl hs)
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
      (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j μ p b en hen),
      Tile.Construction.Passes.Tdm.LabelDir.in_some j μ p b en hen⟩
  · obtain ⟨j, μ, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inr (Or.inl hg))
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
      (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j μ p b en hen),
      Tile.Construction.Passes.Tdm.LabelDir.in_some j μ p b en hen⟩
  · obtain ⟨j, μ, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inr (Or.inr hf))
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
      (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j μ p b en hen),
      Tile.Construction.Passes.Tdm.LabelDir.in_some j μ p b en hen⟩
  · obtain ⟨j, μ, p, en, hen, rfl⟩ := Tile.Construction.Passes.Tdm.RouteRef.mem_route_cases t hr
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr h)
      (Tile.Construction.Passes.Tdm.RouteRef.route_oriented j μ p en hen),
      Tile.Construction.Passes.Tdm.RouteRef.in_some j μ p en hen⟩

end Tile.Construction.Passes.Tdm.ComponentOrient



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.ComponentOrient in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdm.Core (Pass Mode) in
open Tile.Construction.Passes.Lift.Lift1J (LL) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Tdn.StructJ (GLab spellG dirG) in
open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT) in
open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow) in
open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp) in
open Tile.Construction.Passes.Tdm.StationRef (spellM) in
open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr) in
open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP RecvM) in
open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR) in
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe) in
open Tile.Construction.Travel.TrvStationOrient (EndsBr) in
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe) in
theorem solution :
    ∀ (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock),
    ∃ i, OrientedBy RecvTdm t i ∧ (t i).isSome = true :=
  @Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented_proof
end
