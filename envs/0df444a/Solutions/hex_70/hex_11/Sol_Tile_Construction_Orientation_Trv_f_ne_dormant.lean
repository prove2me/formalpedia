-- Prove2me | solution 1 for Tile.Construction.Orientation.Trv.f_ne_dormant
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:21:19.750604+00:00
-- url     : https://prove2.me/submissions/8e5e8c92-2e4c-46ce-8002-712aaa41ecdc

import Theorems.hex_ab.hex_f6.Thm_Tile_Construction_Travel_TrvLabelDir_recvDir_functional
import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
import Definitions.hex_fa.hex_85.Def_Tile_Construction_Family_FStationCodebook
import Theorems.hex_2e.hex_c4.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_has_tilde
import Theorems.hex_ac.hex_63.Thm_Tile_Construction_Passes_Tdm_ComponentOrient_tdm_oriented
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
import Theorems.hex_93.hex_a4.Thm_Tile_Construction_Travel_TrvComponentOrient_route_cases
import Theorems.hex_c1.hex_a9.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_trv_agree
import Theorems.hex_76.hex_92.Thm_Tile_Construction_Passes_Tdm_ComponentOrient_recvTdm_functional
import Theorems.hex_49.hex_f1.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_tdn_oriented
import Theorems.hex_e3.hex_31.Thm_Tile_Construction_Family_FReceivingCompat_functional
import Theorems.hex_29.hex_0f.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_recvTdn_safe
import Theorems.hex_a8.hex_d5.Thm_Tile_Construction_Orientation_Trv_lft_ne_dormant

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Travel.TrvControl
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvKey

@[simp] theorem stateName_initial_D : stateName (initial .D) = .header .D := by decide

@[simp] theorem stateName_initial_T : stateName (initial .T) = .header .T := by decide

end Tile.Construction.Travel.TrvControl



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

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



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

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

end Tile.Construction.Family.SelectKeyedRoute



end

-- source: Tile.Construction.Travel.TrvStation
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn

open Tile.Construction.Travel.TrvGuide

theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 String) :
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

end Tile.Construction.Travel.TrvStation



end

-- source: Tile.Construction.Travel.TrvFamily
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_trvFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ trvFamily.stock ↔
      t ∈ Tile.Construction.Travel.TrvStation.stationFamily.stock ∨
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  simp only [trvFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Travel.TrvFamily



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

/-- In a list whose private receiving labels are distinct, the search for an
entry's private label finds that entry. -/
theorem find_inLab {L : List Ent} (hnd : (privLabs L).Nodup) {en : Ent} (hen : en ∈ L)
    (hp : isPriv (inLab en) = true) : L.find? (fun x => inLab x == inLab en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLab x = inLab en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_cases hxe : x = en
      · rw [hxe]
      · exfalso
        have hen' : en ∈ xs := by
          rcases List.mem_cons.mp hen with h | h
          · exact absurd h.symm hxe
          · exact h
        have hpx : isPriv (inLab x) = true := hx ▸ hp
        simp only [privLabs, List.map_cons, List.filter_cons, hpx, if_true] at hnd
        have hmem : inLab en ∈ (xs.map inLab).filter isPriv :=
          List.mem_filter.mpr ⟨List.mem_map_of_mem hen', hp⟩
        exact (List.nodup_cons.mp hnd).1 (hx ▸ hmem)
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLab h.symm) hx
        · exact h
      have hnd' : (privLabs xs).Nodup := by
        unfold privLabs at hnd ⊢
        simp only [List.map_cons, List.filter_cons] at hnd
        split_ifs at hnd
        · exact (List.nodup_cons.mp hnd).2
        · exact hnd
      exact ih hnd' hen'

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

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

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

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

theorem readerTile_eqT (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Travel.TrvReader.readerTile p s b r =
      relabel (spellT p s b) (readerTileL b (roleL r)) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Travel.TrvReader.readerTile, readerTileL, relabel, roleL] <;>
    split_ifs <;> rfl

theorem readerPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvReader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellT p s b)) := by
  simp only [Tile.Construction.Travel.TrvReader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eqT]
  cases b <;> rfl

theorem relabel_tile2T (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) =
      Tile.Construction.Travel.TrvStore.tile2 d₁ (g g₁) d₂ (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Travel.TrvStore.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStore.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  cases p <;>
  simp [Tile.Construction.Travel.TrvStore.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Travel.TrvStore.startTile, startTileL,
    Tile.Construction.Travel.TrvStore.startSecondTile, startSecondTileL,
    Tile.Construction.Travel.TrvStore.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Travel.TrvStore.northCornerTile, northCornerTileL,
    Tile.Construction.Travel.TrvStore.northRunTile, northRunTileL,
    Tile.Construction.Travel.TrvStore.evenTerminal, evenTerminalL,
    Tile.Construction.Travel.TrvStore.oddTerminal, oddTerminalL,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX,
    relabel_tile2T, spellT, spellW, baseT, baseT.storeEdgeT, Function.comp_def]

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem northShift_eqT : Tile.Construction.Travel.TrvStation.northShift =
    Tile.Construction.Passes.Lift.Lft1Station.northShift := rfl

theorem sourceStoreY_eqT : Tile.Construction.Travel.TrvStore.sourceStoreY =
    Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY := rfl

theorem storeX_eqT : Tile.Construction.Travel.TrvStore.storeX =
    Tile.Construction.Passes.Lift.Lft1Store.storeX := rfl

theorem changedStoreTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Travel.TrvStation.changedStoreTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Travel.TrvStation.changedStoreTile,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX]
  split_ifs <;> rfl

theorem storeBridge_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.storeBridge p s b =
      relabelMove (spellT p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Travel.TrvStation.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2T, Tile.Construction.Travel.TrvStore.storeX,
    Tile.Construction.Passes.Lift.Lft1Store.storeX]
  rfl

theorem nativeStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeStorePiece, rawStorePiece_eqT, nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [relabelMove, storeX_eqT, sourceStoreY_eqT, northShift_eqT]
  split_ifs with h <;>
    simp_all [relabelMove, changedStoreTile_eqT, storeBridge_eqT]

/-- The TRAVEL return path, re-indexed over the LIFT_1 return geometry.  This
is a definitional restatement: the TRAVEL and LIFT_1 return helpers have the
same bodies over the same `Tile.Construction.Passes.Delay.Return` list. -/
theorem nativeReturnPath_liftForm (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (List.finRange
          (Tile.Construction.Passes.Lift.Lft1Return.returnPoints p (written s b)).length).flatMap
        fun i =>
          let q := Tile.Construction.Passes.Lift.Lft1Return.returnPoint p (written s b) i
          let translated :=
            (Tile.Construction.Travel.TrvStation.northShift
                (Tile.Construction.Travel.TrvStore.sourceStoreY (written s b))
                (pos q.1 q.2.1 q.2.2),
              trvChangedReturnTileL p s b i)
          if Tile.Construction.Passes.Lift.Lft1Station.crossesDown p (written s b) i then
            [translated, Tile.Construction.Travel.TrvStation.returnBridge p s b]
          else [translated] := rfl

theorem nativeReturnPath_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [nativeReturnPath_liftForm, nativeReturnPathL, List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellT p s b) (changedReturnTileL p (written s b) i) =
      trvChangedReturnTileL p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL, trvChangedReturnTileL]
    split_ifs <;> rfl
  simp only [northShift_eqT, sourceStoreY_eqT]
  split_ifs with h
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Travel.TrvStation.returnBridge, relabel_tile2T,
      spellT, spellW, baseT]
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedLoTileL q t) =
      Tile.Construction.Travel.TrvStation.changedLoTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Travel.TrvStation.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eqT (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Travel.TrvReturn.oddLoTail p s b
      else Tile.Construction.Travel.TrvReturn.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellT p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Travel.TrvReturn.oddLoTail, oddLoTailL,
      Tile.Construction.Travel.TrvReturn.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2T, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeReturnPiece, nativeReturnPieceL, List.map_append,
    nativeReturnPath_eqT, loTail_eqT, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eqT]

/-- **The source TRAVEL station is the unsheared LIFT_1 local station**:
`Tile.Construction.Travel.TrvStation.stationPiece p s b` is
`Tile.Construction.Passes.Lift.Lift1J.stationPieceL` of shape `(p, b, written s b)` spelled in the
TRAVEL context `(p, s, b)`. -/
theorem stationPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.stationPiece, stationPieceL,
    Tile.Construction.Travel.TrvStation.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eqT, nativeStorePiece_eqT, nativeReturnPiece_eqT]
  congr 1
  · congr 1
    simp only [Tile.Construction.Travel.TrvGuide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Travel.TrvGuide.guideTile]
    split_ifs <;> simp_all [spellT, spellW, baseT, baseT.guidePortT,
      Tile.Construction.Travel.TrvGuide.incoming, Tile.Construction.Travel.TrvGuide.outgoing,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming,
          Tile.Construction.Passes.Lift.Lft1Guide.outgoing] <;>
      split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Travel.TrvStation.forkTile]
    split_ifs <;> rfl

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem tag'_priv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = true) : tag' p s b q l = .prv p s b l := by
  cases l <;> simp_all [isPriv, tag']

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem tag'_cur (p : Parity) (s : State) (b b' : Bool) (q q' : State) (l : LL)
    (h : isCur l = true) : tag' p s b q l = tag' p s b' q' l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, tag']
  | _ => simp_all [isCur, tag']

theorem tag'_nxt (p : Parity) (s s' : State) (b b' : Bool) (q : State) (l : LL)
    (h : isNxt l = true) : tag' p s b q l = tag' p s' b' q l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, tag']
  | _ => simp_all [isNxt, tag']

/-- Current-state labels are tagged independently of the bit and the successor. -/
theorem relabel_tag'_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (p : Parity)
    (s : State) (b b' : Bool) (q q' : State) :
    relabel (tag' p s b q) t = relabel (tag' p s b' q') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_cur p s b b' q q' l hl)

/-- Next-state labels are tagged independently of the current state and bit. -/
theorem relabel_tag'_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (p : Parity)
    (s s' : State) (b b' : Bool) (q : State) :
    relabel (tag' p s b q) t = relabel (tag' p s' b' q) t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_nxt p s s' b b' q l hl)

theorem loTile_nxt (p : Parity) (n : ℕ) (t : PhysicalTile 3 LL) (h : loTileL p n = some t) :
    allLab isNxt t = true := by
  unfold loTileL at h
  cases p <;> rcases n with _ | _ | _ | n <;>
    simp [loPieceL, evenLoTailL, oddLoTailL] at h <;> subst h <;> decide

theorem guideTile_nxt : ∀ i : Fin 63, allLab isNxt (guideTileL i) = true := by decide

theorem forkTile_nxt : allLab isNxt forkTileL = true := by decide

theorem readerTile_cur : ∀ (b : Bool) (r : Tile.Construction.Passes.Lift.Lft1Reader.Role),
    allLab isCur (readerTileL b r) = true := by decide

attribute [local irreducible] stockG

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ entsT p b w, inOK p b en = true ∧ ∀ e, FaceF (entsT p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

/-- **The receiving face of every station entry.**  In the context
`(p, s, b)`, the global label an entry receives has that entry (tagged) as
its unique receiver, on the entry's receiving face.  By cases on the label:
private labels by the search (distinct private labels); state-scoped labels
by their formula tile, whose tags agree because current-state tiles carry only
current-state labels and next-state tiles only next-state labels. -/
theorem recv_in (p : Parity) (s : State) (b : Bool) (hF : ShapeFacts p b (written s b))
    (en : Ent) (hen : en ∈ entsT p b (written s b)) :
    recvTile (tag p s b (inLab en)) = some (relabel (tag p s b) en.t) ∧
      dirG (tag p s b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag, tag'_priv _ _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp [tag]
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        have hnx : nxt = false := by simpa using hcond
        subst hnx
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', Bool.false_eq_true, if_false, recvTile, recvF, tagFor, if_true,
          Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag'_cur (readerTile_cur false .lu) _ _ _ _ _ _
      · have hnx : nxt = true := by simpa [hn] using hcond
        subst hnx
        simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', if_true, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag'_nxt (loTile_nxt p n en.t hr) p (step s b) s false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag'_cur hc p s false b (step s false) (step s b)]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      have hn : allLab isNxt en.t = true := by
        cases g with
        | entrance =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | edge i =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | fork =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact forkTile_nxt
      rw [relabel_tag'_nxt hn p (step s b) s false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

theorem dirG_tag_nonpriv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = false) : dirG (tag' p s b q l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag', dirG, dirF]
  | _ => simp_all [isPriv, tag', dirG]

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map relabel_relabel)

theorem entsT_map (p : Parity) (b w : Bool) :
    (entsT p b w).map (fun en => (P en.c, en.t)) = stationPieceL p b w := annotate_map _ _

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellT p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellT p s b := funext (spellG_tag p s b)

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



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

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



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

theorem lo3_formula (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s 3) =
      "c43-r1-north[north17[base,lo[" ++ loPayload p s ++ ",3]]]" := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell,
      Tile.Construction.Travel.TrvSpelling.northBase,loPayload]
  rw [show "c43-r1-north[north17[base,lo[" =
    "c43-r1-north[north17[base," ++ "lo[" by decide]
  rw [show ",3]]]" = "," ++ "3" ++ "]" ++ "]]" by decide]
  rw [show toString (3 : Nat) = "3" by decide]
  simp only [String.append_assoc]

theorem initial_lo3 (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) 3) =
      Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
  have hc : Tile.Construction.Travel.TrvControl.sourceStateName
      (Tile.Construction.Travel.TrvControl.initial (travelMode μ)) =
      "TRV.H" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
    cases μ with
    | D =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_D,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
    | T =>
      rw [travelMode,Tile.Construction.Travel.TrvControl.sourceStateName,
        Tile.Construction.Travel.TrvControl.stateName_initial_T,
            Tile.Construction.Travel.TrvControl.renderStateName]
      rfl
  have hp : Tile.Construction.Travel.TrvSpelling.paritySpell p =
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell p := by
    cases p <;> rfl
  rw [lo3_formula]
  unfold loPayload Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Family.F0DelayTagged.gateBase
  rw [hc,hp]
  rw [show ":kTRV.H" = ":k" ++ "TRV.H" by decide]
  simp only [String.append_assoc]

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

theorem component_stock (j : Fin 4) :
    (trvComponent j).stock = Tile.Construction.Travel.TrvFamily.trvFamily.stock.image
        (Tile.Construction.Frames.Frozen.tile j) := by
  rw [trvComponent,Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame,Tile.Construction.Family.F0Four.trvTagged,
    Tile.Construction.Family.F0TaggedCore.plainTagged,Tile.Construction.Family.Family.stock_lift,
        Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact plain_frame_tile j t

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

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem dlyComponent_mem (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (dlyComponent j).stock ↔ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock,
      dlyRenderedTile j u = t := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp h
    exact ⟨_,Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Delay.Inventory.delayFamily i,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact Tile.Construction.Family.Family.gen_mem_stock (dlyComponent j) i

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

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- Every TRAVEL launch starts `c43-r1-north`. -/
theorem trv_launch_prefix (p : Tile.Construction.Travel.J.Parity)
    (k : Tile.Construction.Travel.TrvKey.Key) :
    ∃ rest : List Char, (Tile.Construction.Travel.TrvRoute.nextLaunch p k).toList =
      'c' :: '4' :: '3' :: '-' :: 'r' :: '1' :: '-' :: 'n' :: rest := by
  cases k <;>
  (dsimp only [Tile.Construction.Travel.TrvRoute.nextLaunch, Tile.Construction.Travel.TrvRoute.trvLaunch, Tile.Construction.Travel.TrvRoute.delayLaunch, Tile.Construction.Travel.TrvRoute.tdmLaunch, Tile.Construction.Travel.TrvRoute.tdnLaunch, Tile.Construction.Travel.TrvSpelling.northPortSpell, Tile.Construction.Travel.TrvSpelling.northBase, Tile.Construction.Passes.Delay.NorthSpelling.spell, Tile.Construction.Passes.Delay.NorthSpelling.portSpell, Tile.Construction.Passes.Delay.NorthSpelling.northBase, Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab, Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.Core.modeSpell] at ⊢) <;> simp []

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

@[simp] theorem toString_str (s : String) : toString s = s := rfl

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

/-- Two lists that avoid a delimiter class and are followed by delimiters split uniquely. -/
theorem split_avoid (P : Char → Prop) : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, ¬ P a) → (∀ a ∈ y, ¬ P a) → P c → P c' →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc) (hy b (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc') (hx a (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_avoid P (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

theorem stationTags_pairwise :
    stationTags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide +kernel

/-- The bridge direction words separate. -/
theorem outIn_toList_append_inj (o o' : Bool) (r r' : List Char) :
    (if o then "out" else "in").toList ++ r = (if o' then "out" else "in").toList ++ r' ↔
      o = o' ∧ r = r' := by
  cases o <;> cases o' <;> simp

/-- The bridge direction words separate (whole word). -/
theorem outIn_toList_inj (o o' : Bool) :
    (if o then "out" else "in").toList = (if o' then "out" else "in").toList ↔ o = o' := by
  cases o <;> cases o' <;> simp

/-- **Every face label of the fixed local station blocks is in the alphabet** (eight fixed
station shapes, not a stock). -/
theorem ents_okL : ∀ (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool),
    ((ents p b w).all fun en =>
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okL l | none => true)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

theorem trv_name_avoid (n : StateName) : ∀ ch ∈ (renderStateName n).toList, ¬ Delim ch := by
  intro ch hch hd
  have hall : ∀ s : String, (s.toList.all fun c => c != ',' && c != ']') = true →
      ch ∈ s.toList → False := by
    intro s hs hm
    have := List.all_eq_true.mp hs ch hm
    rcases hd with rfl | rfl <;> simp at this
  rcases n with i | m | k
  · simp only [renderStateName, String.toList_append, List.mem_append] at hch
    rcases hch with h | h
    · exact hall "TRV.q" (by decide) h
    · have hdig := digits_isDigit i ch (by simpa using h)
      rcases hd with rfl | rfl <;> simp at hdig
  · cases m
    · exact hall _ (by decide) hch
    · exact hall _ (by decide) hch
  · rcases k with k | _
    · cases k <;> exact hall _ (by decide) hch
    · exact hall _ (by decide) hch

theorem trv_renderStateName_inj {n n' : StateName}
    (h : (renderStateName n).toList = (renderStateName n').toList) : n = n' := by
  rcases n with i | m | k <;> rcases n' with j | m' | k' <;>
  (try cases m) <;> (try cases m') <;>
  (try rcases k with k | _) <;> (try rcases k' with k' | _) <;>
  (try cases k) <;> (try cases k') <;>
  simp [renderStateName, renderFinalKey, Tile.Construction.Travel.TrvKey.keyName] at h ⊢ <;> omega

theorem trv_name_split (hN : TrvNameCodebook) (x x' : State) (c c' : Char) (r r' : List Char)
    (hc : c = ',' ∨ c = ']') (hc' : c' = ',' ∨ c' = ']') :
    (Tile.Construction.Travel.TrvControl.sourceStateName x).toList ++ c :: r =
      (Tile.Construction.Travel.TrvControl.sourceStateName x').toList ++ c' :: r' ↔
        x = x' ∧ c = c' ∧ r = r' := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rw [split_avoid Delim (trv_name_avoid _) (trv_name_avoid _) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩
    exact ⟨hN (trv_renderStateName_inj h), h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

theorem trv_name_head (x : State) : ∃ rest,
    (Tile.Construction.Travel.TrvControl.sourceStateName x).toList =
      'T' :: 'R' :: 'V' :: '.' :: rest := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  rcases stateName x with i | m | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · cases m <;> exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

theorem trv_keyName_head (k : Tile.Construction.Travel.TrvKey.Key) : ∃ rest,
    (Tile.Construction.Travel.TrvKey.keyName k).toList = 'T' :: 'R' :: 'V' :: rest := by
  cases k <;> exact ⟨_, by simp [Tile.Construction.Travel.TrvKey.keyName]; exact rfl⟩

theorem trv_resetToken_inj (hN : TrvNameCodebook) (hF : TrvFinalCodebook) (x x' : State) :
    (Tile.Construction.Travel.TrvSpelling.resetTokenSpell x).toList =
      (Tile.Construction.Travel.TrvSpelling.resetTokenSpell x').toList ↔ x = x' := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := trv_name_head x
    obtain ⟨r', hr'⟩ := trv_name_head x'
    unfold Tile.Construction.Travel.TrvSpelling.resetTokenSpell at h
    cases hk : finalKey x with
    | none =>
        cases hk' : finalKey x' with
        | none =>
            rw [hk, hk'] at h
            simp only [String.toList_append, List.append_cancel_left_eq] at h
            exact hN (trv_renderStateName_inj h)
        | some k' =>
            rw [hk, hk'] at h
            rcases k' with k' | _
            · obtain ⟨q, hq⟩ := trv_keyName_head k'
              simp [hr, hq] at h
            · simp [hr] at h
    | some k =>
        cases hk' : finalKey x' with
        | none =>
            rw [hk, hk'] at h
            rcases k with k | _
            · obtain ⟨q, hq⟩ := trv_keyName_head k
              simp [hr', hq] at h
            · simp [hr'] at h
        | some k' =>
            rw [hk, hk'] at h
            have hkk : k = k' := by
              rcases k with k | _ <;> rcases k' with k' | _ <;>
              (try cases k) <;> (try cases k') <;>
              simp [Tile.Construction.Travel.TrvKey.keyName] at h ⊢
            exact hF x x' (by rw [hk, hk', hkk]) (by rw [hk]; rfl)
  · rintro rfl; rfl

@[simp] theorem trv_bit_toList_inj (b b' : Bool) :
    (Tile.Construction.Travel.TrvSpelling.bitSpell b).toList =
      (Tile.Construction.Travel.TrvSpelling.bitSpell b').toList ↔ b = b' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Travel.TrvSpelling.bitSpell]

@[simp] theorem trv_parity_split (p p' : Tile.Construction.Travel.J.Parity) (r r' : List Char) :
    (Tile.Construction.Travel.TrvSpelling.paritySpell p).toList ++ r =
      (Tile.Construction.Travel.TrvSpelling.paritySpell p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> simp [Tile.Construction.Travel.TrvSpelling.paritySpell]

@[simp] theorem trv_bit_split (b b' : Bool) (r r' : List Char) :
    (Tile.Construction.Travel.TrvSpelling.bitSpell b).toList ++ r =
      (Tile.Construction.Travel.TrvSpelling.bitSpell b').toList ++ r' ↔ b = b' ∧ r = r' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Travel.TrvSpelling.bitSpell]

theorem codeTG_lt {a : GLab} (ha : CanonT a = true) : codeTG a < stationTags.length := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | (dsimp only [codeTG, stationTags]; decide)

/-- Every canonical TRAVEL station spelling starts with the head of its constructor. -/
theorem trv_spellG_head (a : GLab) (ha : CanonT a = true) :
    ∃ r, (spellG a).toList = stationTags[codeTG a]'(codeTG_lt ha) ++ r := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [spellG, spellT, Tile.Construction.Passes.Lift.Lift1J.spellW, baseT, codeTG,
        stationTags, baseT.guidePortT, Tile.Construction.Travel.TrvSpelling.northPortSpell, Tile.Construction.Travel.TrvSpelling.northBase, Tile.Construction.Travel.TrvSpelling.guidePortSpell,
        Tile.Construction.Travel.TrvSpelling.resetStartSpell]) <;> simp <;> exact ⟨_, rfl⟩)

theorem codeTG_eq {a a' : GLab} (ha : CanonT a = true) (ha' : CanonT a' = true)
    (h : (spellG a).toList = (spellG a').toList) : codeTG a = codeTG a' := by
  obtain ⟨r, hr⟩ := trv_spellG_head a ha
  obtain ⟨r', hr'⟩ := trv_spellG_head a' ha'
  exact sep_of_pairwise stationTags_pairwise (codeTG_lt ha) (codeTG_lt ha') (hr ▸ hr' ▸ h)

/-- **The one inversion**: a canonical TRAVEL label is rebuilt from its code and its fields. -/
theorem decompTG (a : GLab) (ha : CanonT a = true) :
    a = buildTG (codeTG a) (fieldsTG a) := by
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | rfl

/-- The TRAVEL store edge names separate. -/
theorem trv_storeEdgeSpell_toList_append_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) (r r' : List Char) :
    (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell (baseT.storeEdgeT e)).toList ++ r =
      (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell (baseT.storeEdgeT e')).toList ++ r' ↔ e = e' ∧ r = r' := by
  cases e <;> cases e' <;> dsimp only [baseT.storeEdgeT, Tile.Construction.Travel.TrvSpelling.storeEdgeSpell] <;> simp

/-- The TRAVEL store edge names separate (whole word). -/
theorem trv_storeEdgeSpell_toList_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell (baseT.storeEdgeT e)).toList =
      (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell (baseT.storeEdgeT e')).toList ↔ e = e' := by
  cases e <;> cases e' <;> dsimp only [baseT.storeEdgeT, Tile.Construction.Travel.TrvSpelling.storeEdgeSpell] <;> simp

/-- **The TRAVEL station spelling is injective on the canonical labels** (from the two table
codebooks).  Equal spellings have equal heads, so `a'` is rebuilt from the code of `a`
(`decompTG`); then one case split on `a` compares the fields. -/
theorem trv_spellG_inj (hN : TrvNameCodebook) (hF : TrvFinalCodebook) (a a' : GLab)
    (ha : CanonT a = true) (ha' : CanonT a' = true) (h : spellG a = spellG a') : a = a' := by
  have h' := congrArg String.toList h
  clear h
  have hc := codeTG_eq ha ha' h'
  have hd := decompTG a' ha'
  rw [← hc] at hd
  clear hc
  generalize fieldsTG a' = F at hd
  subst hd
  obtain ⟨p', x', b', n', e', bit', se', gi'⟩ := F
  rcases a with ⟨p, x, l⟩ | ⟨p, x, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _⟩ | (_ | _ | _) | _ | ⟨_, _⟩ | _ <;>
  first
  | ((dsimp only [CanonT, privBase, isCur] at ha) <;> simp [] at ha; done)
  | ((dsimp only [codeTG, buildTG, CanonT, privBase, isCur] at h' ha' ⊢) <;>
     (simp only [spellG, spellT, Tile.Construction.Passes.Lift.Lift1J.spellW, baseT] at h') <;>
     ((dsimp only [spellG, spellT, Tile.Construction.Passes.Lift.Lift1J.spellW, baseT, Tile.Construction.Travel.TrvSpelling.northPortSpell, Tile.Construction.Travel.TrvSpelling.northBase, Tile.Construction.Travel.TrvSpelling.guidePortSpell, Tile.Construction.Travel.TrvSpelling.resetStartSpell, Tile.Construction.Travel.TrvSpelling.transitionTuple, Tile.Construction.Travel.TrvSpelling.sourceStateName] at h' ⊢) <;> simp (disch := decide) [baseT.guidePortT, trv_name_split hN, trv_resetToken_inj hN hF, trv_storeEdgeSpell_toList_append_inj, outIn_toList_append_inj, trv_storeEdgeSpell_toList_inj, outIn_toList_inj] at h' ⊢ <;>
       (try simp_all [Fin.ext_iff]) <;> (try omega) <;> tauto))

theorem entsT_okT : ∀ (p : Tile.Construction.Travel.J.Parity) (b w : Bool),
    ((entsT p b w).all fun en =>
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okT l | none => true)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem trv_tag_canon (p : Tile.Construction.Travel.J.Parity) (s : State) (b : Bool) (l : LL)
    (hl : okT l = true) : CanonT (tag p s b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, tag', CanonT, okT, isCur, privBase]

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem F_stock (j : Fin 4) :
    (Tile.Construction.Family.F0.family j).stock =
      (((Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).stock ∪
          (dlyComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent j).stock) ∪
        (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent j).stock ∪
        (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).stock := by
  simp only [Tile.Construction.Family.F0.family,Tile.Construction.Family.F0.baseFamily,
    Tile.Construction.Family.F0.taggedFamily,Tile.Construction.Family.F0Four.family,
    Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent,dlyComponent,
        Tile.Construction.Passes.Delay.DepositLiftBoundary.lftComponent,
    Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent,
        Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent,
    Tile.Construction.Family.Family.stock_lift,Tile.Construction.Family.Family.stock_frame,
        Tile.Construction.Family.Family.stock_union,Finset.image_union]

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

-- source: Tile.Construction.Family.FStationCodebook
section

set_option autoImplicit false

namespace Tile.Construction.Family.FStationCodebook

/-- **Soundness of the mask checker**: a passing list has no repeated code and avoids the
initial mask. -/
theorem maskCheck_sound : ∀ (l : List ℕ) (m : ℕ), maskCheck l m = true →
    l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | c :: cs, m, h => by
    simp only [maskCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hc, hrest⟩ := h
    obtain ⟨hnd, hav⟩ := maskCheck_sound cs _ hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, fun c' hc' => ?_⟩
    · have := hav c hmem
      rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
      simp at this
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · have := hav c' hc'
        rw [Nat.testBit_or] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

theorem maskCheck_nodup {l : List ℕ} (h : maskCheck l 0 = true) : l.Nodup :=
  (maskCheck_sound l 0 h).1

/-- A function on a finite range is injective when the list of its codes has no repetition. -/
theorem injective_of_nodup {n : ℕ} {α : Type} (f : Fin n → α) (code : α → ℕ)
    (hcode : Function.Injective code)
    (h : ((List.finRange n).map (fun x => code (f x))).Nodup) : Function.Injective f := by
  intro x y hxy
  exact List.inj_on_of_nodup_map h (List.mem_finRange x) (List.mem_finRange y)
    (by simp only [hxy])

section Trv

open Tile.Construction.Travel.TrvControl (State StateName FinalKey stateName finalKey)

open Tile.Construction.Travel.TrvKey (Key Mode)

theorem keyIdx_injective : Function.Injective keyIdx := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [keyIdx] at h)

theorem keyIdx_lt (k : Key) : keyIdx k < 11 := by cases k <;> decide

theorem trvCode_injective : Function.Injective trvCode := by
  intro a b h
  rcases a with n | (_ | _) | (k | _) <;> rcases b with n' | (_ | _) | (k' | _) <;>
    simp only [trvCode] at h <;>
    first
    | rfl
    | (have := keyIdx_lt k; omega)
    | (have := keyIdx_lt k'; omega)
    | (have := keyIdx_lt k; have := keyIdx_lt k'; rw [keyIdx_injective h])
    | (congr 1; omega)
    | omega

/-- The one kernel run of the TRAVEL name checker. -/
theorem trvMask_true : trvMask = true := by decide +kernel

/-- **`TrvNameCodebook`**: the 649 TRAVEL state names are distinct. -/
theorem trvName : Tile.Construction.Passes.Delay.SpellFaithful2.TrvNameCodebook :=
  injective_of_nodup stateName trvCode trvCode_injective (maskCheck_nodup trvMask_true)

/-- The one kernel run of the TRAVEL final-key checker. -/
theorem trvFinal_true : trvFinalCheck = true := by decide +kernel

theorem trv_final_name (x : State) (k : FinalKey) (h : finalKey x = some k) :
    stateName x = .final k := by
  have := (List.all_eq_true.mp trvFinal_true) x (List.mem_finRange x)
  rw [h] at this
  exact beq_iff_eq.mp this

/-- **`TrvFinalCodebook`**: a TRAVEL final key is carried by one state only. -/
theorem trvFinal : Tile.Construction.Passes.Delay.SpellFaithful2.TrvFinalCodebook := by
  intro x x' h hs
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  apply trvName
  rw [trv_final_name x k hk, trv_final_name x' k (h ▸ hk)]

end Trv

section Lift

open Tile.Construction.Passes.Lift.Lft1Control (State StateName FinalKey stateName finalKey)

end Lift

end Tile.Construction.Family.FStationCodebook



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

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

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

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

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG recv_in dirG_tag_nonpriv allShapesT inFace_some spellG_comp_tag stationPiece_eqT entsT_map)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

/-- Every labelled face of an entry other than its receiving face is `(dirG γ).opposite`. -/
theorem face_out (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirG γ).opposite := by
  obtain ⟨-, hface⟩ := (allShapesT p b (written s b)).ent en hen
  simp only [relabel] at h
  cases ht : en.t e with
  | none => rw [ht] at h; cases h
  | some l =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rcases hface e with hb | hind | ⟨l', hl', hcase⟩
    · rw [ht] at hb; cases hb
    · exact absurd hind he
    · rw [ht] at hl'
      have hll := Option.some.inj hl'
      subst hll
      rcases hcase with ⟨-, n, hn, he', hln⟩ | ⟨hp, he'⟩
      · rw [hln, (recv_in p s b (allShapesT p b (written s b)) n hn).2]
        exact he'
      · rw [tag, dirG_tag_nonpriv _ _ _ _ _ hp]
        exact he'

theorem strTile_eq (p : Parity) (s : State) (b : Bool) (en : Ent) :
    strTile p s b en = relabel spellG (relabel (tag p s b) en.t) := by
  rw [relabel_relabel, spellG_comp_tag]
  rfl

/-- Every face label of a station entry is canonical. -/
theorem face_canon (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT
        γ = true := by
  simp only [relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (Tile.Construction.Passes.Delay.SpellFaithful2.entsT_okT p b
      (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact Tile.Construction.Passes.Delay.SpellFaithful2.trv_tag_canon p s b l h2

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

theorem northPort_endsBr (x : NorthPort) : EndsBr (northPortSpell x) := by
  cases x
  all_goals
    unfold northPortSpell
    try unfold northBase
    apply endsBr_append
    exact endsBr_brbr

theorem guidePort_endsBr (p : Parity) (q : State) (g : GuidePort) :
    EndsBr (guidePortSpell p q g) := by
  cases g
  all_goals
    unfold guidePortSpell
    apply endsBr_append
    exact endsBr_br

theorem reset_endsBr (p : Parity) (q : State) : EndsBr (resetStartSpell p q) := by
  unfold resetStartSpell
  apply endsBr_append
  exact endsBr_br

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Passes.Lift.Lft1StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW tag ents dirG inFace_some Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

theorem northPort_endsBr (x : NorthPort) : EndsBr (northPortSpell x) := by
  cases x
  all_goals
    unfold northPortSpell
    try unfold northBase
    apply endsBr_append
    exact endsBr_brbr

theorem guidePort_endsBr (p : Parity) (q : State) (g : GuidePort) :
    EndsBr (guidePortSpell p q g) := by
  cases g
  all_goals
    unfold guidePortSpell
    apply endsBr_append
    exact endsBr_br

theorem reset_endsBr (p : Parity) (q : State) : EndsBr (resetStartSpell p q) := by
  unfold resetStartSpell
  apply endsBr_append
  exact endsBr_br

end Tile.Construction.Passes.Lift.Lft1StationOrient



end

-- source: Tile.Construction.Travel.TrvLabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvLabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State StateName renderStateName stateName)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort paritySpell)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab spellG spellT baseT dirG portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (LL dirF)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr northPort_endsBr guidePort_endsBr reset_endsBr)

theorem char7_eq {c c' : Char} {L : String} (h : Char7 c L) (h' : Char7 c' L) : c = c' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  rw [hr] at hr'
  simp only [List.cons.injEq] at hr'
  exact hr'.2.2.2.2.2.2.2.1

theorem northPort_c7 (g : NorthPort) : Char7 'n' (northPortSpell g) := by
  cases g <;>
    (dsimp only [Char7, northPortSpell, northBase]) <;> simp []

theorem guidePort_c7 (p : Parity) (q : State) (g : GuidePort) :
    Char7 'g' (guidePortSpell p q g) ∨ Char7 'e' (guidePortSpell p q g) := by
  cases g
  · left; dsimp only [Char7, guidePortSpell]; simp []
  · right; dsimp only [Char7, guidePortSpell]; simp []
  · left; dsimp only [Char7, guidePortSpell]; simp []

theorem reset_c7 (p : Parity) (q : State) : Char7 'r' (resetStartSpell p q) := by
  dsimp only [Char7, resetStartSpell]; simp []

theorem rst_endsBr (p : Parity) (k : Key) : EndsBr
    (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  unfold Tile.Construction.Travel.TrvRoute.resetStart
  apply endsBr_append
  exact endsBr_br

theorem launch_c7 (p : Parity) (k : Key) : Char7 'n'
    (Tile.Construction.Travel.TrvRoute.nextLaunch p k) :=
  Tile.Construction.Passes.Delay.SpellFaithful2.trv_launch_prefix p k

theorem notBr_append (a c : String) (hc : NotBr c) (hne : c.toList ≠ []) : NotBr (a ++ c) := by
  unfold NotBr at hc ⊢
  rw [String.toList_append, List.getLast?_append]
  cases h : c.toList.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
  | some x => rw [h] at hc; simpa using hc

theorem keyName_notBr (k : Key) : NotBr (keyName k) ∧ (keyName k).toList ≠ [] := by
  cases k <;> exact ⟨by unfold NotBr; decide, by decide⟩

theorem keyed_notBr (k : Key) (base : String) : NotBr
    (Tile.Construction.Travel.TrvRoute.keyed k base) := by
  unfold Tile.Construction.Travel.TrvRoute.keyed
  exact notBr_append _ _ (keyName_notBr k).1 (keyName_notBr k).2

theorem not_endsBr_notBr {L : String} (h1 : EndsBr L) (h2 : NotBr L) : False := h2 h1

/-- Every non-launch port label is keyed by its route key. -/
theorem port_keyed (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    ∃ base, portSpell p k π = Tile.Construction.Travel.TrvRoute.keyed k base := by
  cases π with
  | launch => exact absurd rfl hπ
  | tailEdge i => exact ⟨_, rfl⟩
  | tailFork => exact ⟨_, rfl⟩
  | resetLower f => cases f <;> exact ⟨_, rfl⟩
  | lowerEdge f i => cases f <;> exact ⟨_, rfl⟩
  | resetWestIn => exact ⟨_, rfl⟩
  | westEdge i => exact ⟨_, rfl⟩
  | resetArrive => exact ⟨_, rfl⟩
  | resetUpper => exact ⟨_, rfl⟩
  | headEdge i => exact ⟨_, rfl⟩

theorem port_notBr (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    NotBr (portSpell p k π) := by
  obtain ⟨base, hb⟩ := port_keyed p k π hπ
  rw [hb]
  exact keyed_notBr k base

theorem stateName_trv (n : StateName) : ∃ r, renderStateName n = "TRV." ++ r := by
  rcases n with i | (_ | _) | k
  · exact ⟨"q" ++ toString i, by simp only [renderStateName]; rw [← String.append_assoc]; rfl⟩
  · exact ⟨"HD", rfl⟩
  · exact ⟨"HT", rfl⟩
  · exact ⟨"END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, by
      simp only [renderStateName]; rw [← String.append_assoc]; rfl⟩

/-- The three spelling classes of a canonical station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, baseT.guidePortT g, rfl⟩)
    | reset => exact Or.inr (Or.inr ⟨rfl, p, x, rfl⟩)
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        (baseT.storeEdgeT e), rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (Tile.Construction.Travel.TrvSpelling.transitionOf p s
        b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (Tile.Construction.Travel.TrvSpelling.transitionOf p
        s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (Tile.Construction.Travel.TrvSpelling.transitionOf p s b)
        k o, rfl⟩
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonT,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ <;> rw [hg]
  · exact northPort_endsBr g
  · exact guidePort_endsBr p x g
  · exact reset_endsBr p x

end Tile.Construction.Travel.TrvLabelDir



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute stationPiece_eqT entsT_map recv_in allShapesT inFace_some)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_out face_canon EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir recvDir_functional NotBr)

theorem station_oriented (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) : Oriented (strTile p s b en) en.ind := by
  constructor
  · intro L h
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapesT p b (written s b)).ent en hen).1
    have hγ' : γ = tag p s b (inLab en) := by
      simp only [relabel, hin, Option.map_some, Option.some.injEq] at hγ
      exact hγ.symm
    subst hγ'
    exact Or.inl ⟨_, face_canon p s b en hen en.ind _ (by simp only [relabel, hin,
      Option.map_some]), rfl, (recv_in p s b (allShapesT p b (written s b)) en hen).2⟩
  · intro e L h he
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := face_out p s b en hen e γ hγ he
    refine Or.inl ⟨γ, face_canon p s b en hen e γ hγ, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

theorem recvR_inPort (π : Port) (r : Role) (h : recvR π = .role r) : π = inPort r := by
  cases π with
  | tailEdge i => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | tailFork => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | resetLower ph => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | lowerEdge ph i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | resetWestIn => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | westEdge i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | resetArrive => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | resetUpper => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | headEdge i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | launch => simp [recvR] at h

theorem recvR_of_inPort (r : Role) : recvR (inPort r) = .role r := by
  cases r with
  | tailRest i => rfl
  | tailFork => rfl
  | lower ph i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | west i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | middleFork => rfl
  | head i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega

theorem role_in (p : Parity) (k : Key) (r : Role) :
    roleTile p k r (inR r) = some (portSpell p k (inPort r)) := by
  have h := Tile.Construction.Passes.Out.BtermLiftJ.recv_face (inPort r)
  rw [recvR_of_inPort] at h
  simp only [roleTile, relabel, inR]
  change (sourceFaces r (inDir (inPort r))).map (portSpell p k) = _
  rw [show sourceFaces r (inDir (inPort r)) = some (inPort r) from h]
  rfl

theorem role_oriented (p : Parity) (k : Key) (r : Role) : Oriented (roleTile p k r) (inR r) := by
  constructor
  · intro L h
    rw [role_in] at h
    cases h
    exact Or.inr (Or.inl ⟨p, k, inPort r, rfl, rfl⟩)
  · intro e L h he
    simp only [roleTile, relabel] at h
    obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r) e π hπ with ⟨hr, hd⟩ | hd
    · exact absurd (by rw [hd, recvR_inPort π r hr.symm]; rfl) he
    · refine Or.inr (Or.inl ⟨p, k, π, rfl, ?_⟩)
      rw [hd, Direction.opposite_opposite]

theorem tail0_ym (p : Parity) (k : Key) :
    tail0Tile p k ym = some (Tile.Construction.Travel.TrvRoute.resetStart p k) := rfl

theorem tail0_oriented (p : Parity) (k : Key) : Oriented (tail0Tile p k) ym := by
  constructor
  · intro L h
    rw [tail0_ym] at h
    cases h
    exact Or.inr (Or.inr ⟨p, k, rfl, rfl⟩)
  · intro e L h he
    simp only [tail0Tile, relabel, tail0RL] at h
    split_ifs at h with h1 h2
    · exact absurd h1 he
    · subst h2
      cases h
      refine Or.inr (Or.inl ⟨p, k, .tailEdge 0, rfl, rfl⟩)
    · cases h

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

theorem keyName_fs (k : Key) :
    (keyName k).toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ (keyName k).toList.length := by
  cases k <;> exact ⟨by decide, by decide⟩

theorem keyed_fs (k : Key) (base : String) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.keyed k base) := by
  unfold Tile.Construction.Travel.TrvRoute.keyed
  exact fs_append _ _ (keyName_fs k).1 (keyName_fs k).2

theorem tilde_fs (m : String) (hm : m = "~D" ∨ m = "~T") :
    m.toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ m.toList.length := by
  rcases hm with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem launch_fs (p : Parity) (k : Key) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
  cases k
  case contD | nextD => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case contT | nextT => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case delayD =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "D")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~D" (Or.inl (by decide))).1
        (tilde_fs "~D" (Or.inl (by decide))).2
  case delayT =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "T")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~T" (Or.inr (by decide))).1
        (tilde_fs "~T" (Or.inr (by decide))).2
  case tdmD =>
    show FrameSafe (_ ++ (if false = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  case tdmT =>
    show FrameSafe (_ ++ (if true = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  all_goals
    left
    unfold Tile.Construction.Travel.TrvRoute.nextLaunch Tile.Construction.Travel.TrvRoute.tdnLaunch
    apply endsBr_append
    unfold EndsBr; decide

theorem recvDir_fs {L : String} {d : Direction 3} (h : RecvDir L d) : FrameSafe L := by
  rcases h with ⟨γ, hγ, rfl, -⟩ | ⟨p, k, π, rfl, -⟩ | ⟨p, k, rfl, -⟩
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.station_endsBr γ hγ)
  · by_cases hπ : π = .launch
    · subst hπ; exact launch_fs p k
    · obtain ⟨base, hb⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed p k π hπ
      rw [hb]; exact keyed_fs k base
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.rst_endsBr p k)

theorem suffix_facts (j : Fin 4) (hj : j.val ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) ∧
    (Tile.Construction.Frames.Frozen.suffix j).toList.reverse[1]? = some 'F' ∧
    2 ≤ (Tile.Construction.Frames.Frozen.suffix j).toList.length := by
  fin_cases j
  · exact absurd rfl hj
  all_goals exact ⟨by decide, by decide, by decide⟩

theorem lastChar_ne (j : Fin 4) (hj : j.val ≠ 0) :
    Tile.Construction.Travel.TrvStationOrient.lastChar j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem label_last_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.getLast?_append, (suffix_facts j hj).1]
  rfl

theorem label_second_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.reverse[1]? = some 'F' := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; have := (suffix_facts j hj).2.2; omega)]
  exact (suffix_facts j hj).2.1

theorem not_fs_label (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    ¬ FrameSafe (Tile.Construction.Frames.Frozen.label j a) := by
  rintro (h | h)
  · unfold EndsBr at h
    rw [label_last_ne0 j hj a] at h
    exact lastChar_ne j hj (Option.some.inj h)
  · exact h (label_second_ne0 j hj a)

theorem label_zero_eq (j : Fin 4) (hj : j.val = 0) (a : String) :
    Tile.Construction.Frames.Frozen.label j a = a := by
  have : j = 0 := Fin.ext hj
  subst this
  exact Tile.Construction.Frames.Frozen.label_zero a

/-- A framed label whose base is frame-safe determines its frame and its base. -/
theorem frame_eq {a c : String} {j j' : Fin 4} (ha : FrameSafe a) (hc : FrameSafe c)
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' c) :
        j = j' ∧ a = c := by
  have hjj : j = j' := by
    by_cases hj : j.val = 0 <;> by_cases hj' : j'.val = 0
    · exact Fin.ext (hj.trans hj'.symm)
    · rw [label_zero_eq j hj] at h
      exact absurd (h ▸ ha) (not_fs_label j' hj' c)
    · rw [label_zero_eq j' hj'] at h
      exact absurd (h ▸ hc) (not_fs_label j hj a)
    · have h1 := label_last_ne0 j hj a
      rw [h, label_last_ne0 j' hj' c] at h1
      have h2 := Option.some.inj h1
      revert h2 hj hj'
      fin_cases j <;> fin_cases j' <;> decide
  subst hjj
  exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩

/-- **The three kinds of TRAVEL tiles.** -/
theorem mem_trv_cases (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    (∃ p s b en, en ∈ entsT p b (written s b) ∧ t = strTile p s b en) ∨
    (∃ p k r, t = roleTile p k r) ∨ (∃ p k, t = tail0Tile p k) := by
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · left
    obtain ⟨p, s, b, q, h⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp
        hs
    rw [stationPiece_eqT, ← entsT_map, List.map_map] at h
    obtain ⟨en, hen, he⟩ := List.mem_map.mp h
    exact ⟨p, s, b, en, hen, (congrArg Prod.snd he).symm⟩
  · exact Or.inr (route_cases t hr)

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Passes.Lift.Lft1LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW dirG LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR dirR spellR spellWR baseR)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq NotBr notBr_append not_endsBr_notBr)

theorem north_endsBr (g : NorthPort) : EndsBr (northPortSpell g) :=
  Tile.Construction.Passes.Lift.Lft1StationOrient.northPort_endsBr g

theorem shear_endsBr (x : String) (k : ℕ) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Shear.shearLabel
  apply endsBr_append
  exact endsBr_br

theorem rst_endsBr (p : Parity) (k : RouteKey) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.resetStart
  apply endsBr_append
  exact endsBr_br

/-- The four spelling classes of a canonical LIFT_1 station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) ∨
    (∃ g k, spellG γ = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (northPortSpell g)
        k) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, g, rfl⟩)
    | reset => exact Or.inr (Or.inr (Or.inl ⟨rfl, p, x, rfl⟩))
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (transitionOf p s b) e, rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (transitionOf p s b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (transitionOf p s b) e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (transitionOf p s b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (transitionOf p s b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (transitionOf p s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (transitionOf p s b) k o, rfl⟩
    | shear l k =>
      refine Or.inr (Or.inr (Or.inr ?_))
      cases l with
      | store e => exact ⟨.store (transitionOf p s b) e, k, rfl⟩
      | northPath n => exact ⟨.northPath (transitionOf p s b) n, k, rfl⟩
      | evenJog e => exact ⟨.evenJog (transitionOf p s b) e, k, rfl⟩
      | evenDrop e => exact ⟨.evenDrop (transitionOf p s b) e, k, rfl⟩
      | oddRepair n => exact ⟨.oddRepair (transitionOf p s b) n, k, rfl⟩
      | returnPath n => exact ⟨.returnPath (transitionOf p s b) n, k, rfl⟩
      | bridge k' o => exact ⟨.bridge (transitionOf p s b) k' o, k, rfl⟩
      | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
          Tile.Construction.Passes.Delay.SpellFaithful2.privBase])
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ | ⟨g, k, hg⟩ <;> rw [hg]
  · exact north_endsBr g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.guidePort_endsBr p x g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.reset_endsBr p x
  · exact shear_endsBr _ k

end Tile.Construction.Passes.Lift.Lft1LabelDir



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq)

theorem mono {R R' : String → Direction 3 → Prop} (h : ∀ L d, R L d → R' L d)
    {T : PhysicalTile 3 String} {i : Direction 3} (hT : OrientedBy R T i) : OrientedBy R' T i :=
  ⟨fun L hL => h _ _ (hT.1 L hL), fun e L hL he => h _ _ (hT.2 e L hL he)⟩

theorem of_trv {T : PhysicalTile 3 String} {i : Direction 3}
    (h : Tile.Construction.Travel.TrvComponentOrient.Oriented T i) :
    OrientedBy Tile.Construction.Travel.TrvLabelDir.RecvDir T i := h

theorem trv_functional : Functional Tile.Construction.Travel.TrvLabelDir.RecvDir :=
  fun _ _ _ h h' => Tile.Construction.Travel.TrvLabelDir.recvDir_functional h h'

theorem trv_safe : Safe Tile.Construction.Travel.TrvLabelDir.RecvDir :=
  fun _ _ h => Tile.Construction.Travel.TrvComponentOrient.recvDir_fs h

theorem oriented_fs {R : String → Direction 3 → Prop} (hS : Safe R) {T : PhysicalTile 3 String}
    {i : Direction 3} (hT : OrientedBy R T i) (d : Direction 3) (a : String) (h : T d = some a) :
    FrameSafe a := by
  by_cases hd : d = i
  · subst hd; exact hS _ _ (hT.1 a h)
  · exact hS _ _ (hT.2 d a h hd)

end Tile.Construction.Family.FOrientCore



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

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Lift.Lft1ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag inFace_some)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE tagR dirR inLabR spellR)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile)

open Tile.Construction.Passes.Lift.Lft1RouteOrient (rTile)

open Tile.Construction.Passes.Lift.Lft1LabelDir (RecvL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem keyed_fs (k : RouteKey) (base : String) : FrameSafe
    (Tile.Construction.Passes.Lift.Lft1Route.keyed k base) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.keyed
  cases k <;> exact fs_append _ _ (by decide) (by decide)

theorem last_append (a c : String) (ch : Char) (hc : c.toList.getLast? = some ch) :
    (a ++ c).toList.getLast? = some ch := by
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

/-- A string ending in a one-character string after a non-`F` character is frame-safe. -/
theorem fs_snoc (x y : String) (c d : Char) (hy : y.toList = [d])
    (hx : x.toList.getLast? = some c) (hc : c ≠ 'F') : FrameSafe (x ++ y) := by
  right
  rw [String.toList_append, hy, List.reverse_append]
  show (d :: x.toList.reverse)[1]? ≠ some 'F'
  have h0 : x.toList.reverse[0]? = some c := by
    rw [← hx, ← List.head?_reverse]
    generalize x.toList.reverse = r
    cases r <;> rfl
  rw [List.getElem?_cons_succ, h0]
  intro h
  exact hc (Option.some.inj h)

theorem launch_fs (p : Parity) (k : RouteKey) : FrameSafe
    (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
  cases k
  · exact fs_snoc _ _ '~' 'D' (by decide) (last_append _ _ _ (by decide)) (by decide)
  · exact fs_snoc _ _ '~' 'T' (by decide) (last_append _ _ _ (by decide)) (by decide)

theorem route_fs (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    FrameSafe (spellR p k l) := by
  cases l with
  | resetStart => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.rst_endsBr p k)
  | launch => exact launch_fs p k
  | shear l' n => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_endsBr _ n)
  | missing => exact (hl : False).elim
  | _ => exact keyed_fs k _

theorem recvL_safe : Safe RecvL := by
  rintro L d (⟨γ, hγ, rfl, -⟩ | ⟨p, k, l, hl, rfl, -⟩)
  · exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.station_endsBr γ hγ)
  · exact route_fs p k l hl

end Tile.Construction.Passes.Lift.Lft1ComponentOrient



end

-- source: Tile.Construction.Travel.TrvStationInverse
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationInverse

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvSpelling (northPortSpell guidePortSpell resetStartSpell)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Role Port)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG recvTile recv_in allShapesT ShapeFacts portSpell)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab inFace_some inOK isPriv)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_canon rot)

open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe frame_eq mem_trv_cases station_oriented role_oriented tail0_oriented roleTile tail0Tile tail0_ym inR role_in inPort)

open Tile.Construction.Travel.TrvLabelDir (RecvDir recvDir_functional station_class station_endsBr port_notBr northPort_c7 guidePort_c7 char7_eq not_endsBr_notBr)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe oriented_fs of_trv trv_functional trv_safe)

/-- An oriented candidate that carries the label `label` on the query face `rot f d`
has `label` on its own input face `i`, in the query frame. -/
theorem input_from_query {R : String → Direction 3 → Prop}
    (functional : Functional R) (safe : Safe R)
    {t : PhysicalTile 3 String} {i : Direction 3}
    (oriented : OrientedBy R t i)
    (label : String) (d : Direction 3) (receiving : R label d)
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' t (rot f d) =
        some (Tile.Construction.Frames.Frozen.label f label)) :
    f' = f ∧ d = i ∧ t i = some label := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  -- keep the two components named: a `rfl` pattern would eliminate `label`
  obtain ⟨hframe, hlabel⟩ := frame_eq
    (oriented_fs safe oriented _ a ha) (safe label d receiving) labels
  rw [hframe, hlabel] at ha
  have actual : t d = some label := by
    simpa only [rot, Equiv.symm_apply_apply] using ha
  by_cases same : d = i
  · exact ⟨hframe, same, same ▸ actual⟩
  · have output := oriented.2 d label actual same
    have impossible := functional label d d.opposite receiving output
    exact (Direction.opposite_ne_self d impossible.symm).elim

/-- `tag` reaches the normalised reset label only from the local reset label. -/
theorem eq_reset_of_tag {p : Parity} {s : State} {b : Bool} {l : LL} {p0 : Parity} {x0 : State}
    (h : tag p s b l = GLab.rdr p0 x0 .reset) : l = .reset := by
  cases l <;> simp_all [Tile.Construction.Travel.J.tag, Tile.Construction.Travel.J.tag']

end Tile.Construction.Travel.TrvStationInverse



end

-- source: Tile.Construction.Passes.Tdn.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL codeG_lt spellG_head tagsN_pairwise shp_of_code Shp shearN_form CanonN NSN)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT sep_of_pairwise)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Passes.Tdn.StationOrient (RecvN)

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR inLab_shallow)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem code_of_head {γ : GLab} {k : ℕ} (hk : k < tagsN.length) {r : List Char}
    (h : (spellG γ).toList = tagsN[k]'hk ++ r) : codeG γ = k := by
  obtain ⟨r0, hr0⟩ := spellG_head γ
  exact sep_of_pairwise tagsN_pairwise (codeG_lt γ) hk (hr0.symm.trans h)

theorem nsn_of_code {γ : GLab} (hγ : CanonN γ = true) (hc : codeG γ ≠ 19) : NSN γ = true := by
  cases hs : NSN γ
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    exact absurd rfl hc
  · rfl

end Tile.Construction.Passes.Tdn.ComponentOrient



end

-- source: Tile.Construction.Family.FReceivingCompat
section

set_option autoImplicit false

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

attribute [local irreducible] NoL

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7 launch_c7 port_keyed)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_brbr)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

theorem safe : Safe Recv := by
  rintro L d (ht | hl | hn)
  · exact Tile.Construction.Family.FOrientCore.trv_safe L d ht
  · exact Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_safe L d hl
  · exact Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe L d hn

theorem tdn_mono {T : PhysicalTile 3 String} {i : Direction 3}
    (h : OrientedBy Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn T i) :
    OrientedBy Recv T i :=
  Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr (Or.inr h)) h

end Tile.Construction.Family.FReceivingCompat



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

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT codeT_lt)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp shp_of_code shearN_form spellG_head codeG_lt)

open Tile.Construction.Passes.Tdm.StationRef (spellM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdn.RouteOrient (inLab_shallow)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

theorem final_launch (j : Pass) (μ : Mode) (p : Bool) (hj : ¬ j.val < 2) :
    spellTM j μ p .launch = delayBase p ++ modeStr μ := by
  change Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p = _
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
  rw [dif_neg hj]
  cases μ <;>
    simp [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Tdm.RouteFamily.delayMode,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell, modeStr, delayBase,
          String.append_assoc]

theorem mode_suffix_fs (μ : Mode) (base : String) : FrameSafe (base ++ modeStr μ) :=
  fs_append _ _ (by cases μ <;> decide) (by cases μ <;> decide)

theorem modeSpell_fs (μ : Mode) (base : String) :
    FrameSafe (Tile.Construction.Passes.Tdm.Core.modeSpell μ base) := mode_suffix_fs μ base

theorem spellM_fs (jm : Pass) (μ : Mode) (p b : Bool) (l : LL) (hl : l ≠ .missing) :
    FrameSafe (spellM jm μ p b l) := by
  cases l with
  | missing => exact absurd rfl hl
  | shear l k =>
      left
      dsimp only [spellM, Tile.Construction.Family.F0Tdm.shearSpelling]
      apply endsBr_append
      exact endsBr_br
  | guide g => cases g <;> exact modeSpell_fs μ _
  | _ => exact modeSpell_fs μ _

theorem spellGM_fs (jm : Pass) (μ : Mode) (γ : GLab) (hγ : CanonN γ = true) :
    FrameSafe (spellGM jm μ γ) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · by_cases hm : l = .missing
    · subst l
      exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellM_fs jm μ p false l hm
  · by_cases hm : l = .missing
    · subst l
      exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellM_fs jm μ p b l hm

theorem route_fs (jr : Pass) (ν : Mode) (p : Bool) (l : LR) (hl : Shallow l) :
    FrameSafe (spellTM jr ν p l) := by
  cases l with
  | missing => exact (hl : False).elim
  | shear a k =>
      left
      dsimp only [spellTM, Tile.Construction.Family.F0Tdm.shearSpelling]
      apply endsBr_append
      exact endsBr_br
  | launch =>
      by_cases hj : jr.val < 2
      · change FrameSafe (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch jr ν p)
        dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
        rw [dif_pos hj]
        exact modeSpell_fs ν _
      · rw [final_launch jr ν p hj]
        exact mode_suffix_fs ν _
  | _ => exact modeSpell_fs ν _

theorem recvTdm_safe : Safe RecvTdm := by
  rintro L d (⟨jm, μ, γ, hγ, rfl, -⟩ | ⟨jr, ν, p, en, hen, rfl, -⟩)
  · exact spellGM_fs jm μ γ hγ
  · exact route_fs jr ν p _ (inLab_shallow en hen)

end Tile.Construction.Passes.Tdm.ComponentOrient



end

-- source: Tile.Construction.Passes.Tdm.CrossOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.CrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab)

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm recvTdm_functional recvTdm_safe)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn recvTdn_safe)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

theorem avoid_append {c : Char} {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (a ++ b) := by
  simpa only [Avoid, String.toList_append, List.mem_append, not_or] using And.intro ha hb

theorem avoid_nat (c : Char) (hc : c.isDigit ≠ true) (n : Nat) :
    Avoid c (toString n) := by
  intro hn
  exact hc (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hn))

theorem avoid_ite (c : Char) (P : Prop) [Decidable P] {a b : String}
    (ha : Avoid c a) (hb : Avoid c b) : Avoid c (if P then a else b) := by
  split <;> assumption

attribute [local irreducible] Avoid

theorem trv_key_avoids (k : Tile.Construction.Travel.TrvKey.Key) :
    Avoid '~' (Tile.Construction.Travel.TrvKey.keyName k) := by
  cases k <;> simp [Tile.Construction.Travel.TrvKey.keyName, Avoid]

theorem trv_name_avoids (s : Tile.Construction.Travel.TrvControl.State) :
    Avoid '~' (Tile.Construction.Travel.TrvControl.sourceStateName s) := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q n =>
    dsimp only [Tile.Construction.Travel.TrvControl.renderStateName]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))
  | header mu => cases mu <;> simp [Tile.Construction.Travel.TrvControl.renderStateName, Avoid]
  | final k =>
    cases k with
    | live k =>
      change Avoid '~' ("TRV.END." ++ Tile.Construction.Travel.TrvKey.keyName k)
      exact avoid_append (by simp [Avoid]) (trv_key_avoids k)
    | dormantBad => simp [Tile.Construction.Travel.TrvControl.renderStateName,
        Tile.Construction.Travel.TrvControl.renderFinalKey, Avoid]

theorem trv_par_avoids (p : Tile.Construction.Passes.Delay.Control.Parity) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.paritySpell p) := by
  cases p <;> simp [Tile.Construction.Travel.TrvSpelling.paritySpell, Avoid]

theorem trv_bit_avoids (b : Bool) : Avoid '~'
    (Tile.Construction.Travel.TrvSpelling.bitSpell b) := by
  cases b <;> simp [Tile.Construction.Travel.TrvSpelling.bitSpell, Avoid]

theorem trv_store_avoids (e : Tile.Construction.Travel.TrvSpelling.StoreEdge) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.storeEdgeSpell e) := by
  cases e <;> simp [Tile.Construction.Travel.TrvSpelling.storeEdgeSpell, Avoid]

theorem trv_scoped_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) : Avoid '~'
        (Tile.Construction.Travel.TrvSpelling.sourceStateName p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.sourceStateName]
  exact avoid_append (avoid_append (trv_par_avoids p) (by simp [Avoid])) (trv_name_avoids s)

theorem trv_tuple_avoids (tr : Tile.Construction.Travel.TrvSpelling.Transition) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.transitionTuple tr) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.transitionTuple]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                    first
                        | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                        | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                        | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                        | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))

theorem trv_reset_token_avoids (s : Tile.Construction.Travel.TrvControl.State) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s) := by
  unfold Tile.Construction.Travel.TrvSpelling.resetTokenSpell
  cases Tile.Construction.Travel.TrvControl.finalKey s with
  | none => exact avoid_append (by simp [Avoid]) (trv_name_avoids s)
  | some k =>
    cases k with
    | live k => exact trv_key_avoids k
    | dormantBad => simp [Avoid]

theorem trv_north_base_avoids (s : String) (hs : Avoid '~' s) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.northBase s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.northBase]
  exact avoid_append (avoid_append (by simp [Avoid]) hs) (by simp [Avoid])

theorem trv_north_avoids (g : Tile.Construction.Travel.TrvSpelling.NorthPort) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.northPortSpell g) := by
  cases g
  case bridge tr n out =>
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                    | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))
  all_goals
    dsimp only [Tile.Construction.Travel.TrvSpelling.northPortSpell]
    apply trv_north_base_avoids
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
            first
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                      first
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                          | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                first
                                    | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                    | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                    | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                    | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                    | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_guide_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (g :
        Tile.Construction.Travel.TrvSpelling.GuidePort) :
    Avoid '~' (Tile.Construction.Travel.TrvSpelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Travel.TrvSpelling.guidePortSpell] <;> ((
                                                                                       repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                           first
                                                                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
                                                                                               | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
                                                                                               | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                                     first
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                                                                                                         | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                                                                                                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                                                                                                               first
                                                                                                                   | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                                                                                                   | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                                                                                                   | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                                                                                                   | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                                                                                                   | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_reset_avoids (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) : Avoid '~'
        (Tile.Construction.Travel.TrvSpelling.resetStartSpell p s) := by
  dsimp only [Tile.Construction.Travel.TrvSpelling.resetStartSpell]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
          first
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_tuple_avoids _
              | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_reset_token_avoids _
              | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                    first
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_name_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_scoped_avoids _ _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_par_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_bit_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_store_avoids _
                        | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.trv_key_avoids _
                        | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Tdm Tile.Construction.Passes.Tdm.CrossOrient Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.StructJ Tile.Construction.Family.FOrientCore Tile.Construction.Passes.Tdm.ComponentOrient Tile.Construction.Passes.Tdn.ComponentOrient Tile.Construction.Passes.Tdm.LabelDir Tile.Construction.Passes.Tdm.RouteRef Tile.Construction.Passes.Tdm.SpellInj Tile.Construction.Probe.SpellFaithful3 in (
                              first
                                  | with_reducible_and_instances apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_append
                                  | ((with_reducible apply Tile.Construction.Passes.Tdm.CrossOrient.avoid_nat); decide)
                                  | with_reducible apply @Tile.Construction.Passes.Tdm.CrossOrient.avoid_ite
                                  | with_reducible exact Tile.Construction.Passes.Tdm.CrossOrient.avoid_store _
                                  | simp [Tile.Construction.Passes.Tdm.CrossOrient.Avoid]))))))))

theorem trv_station_avoids (gamma : Tile.Construction.Travel.J.GLab)
    (hg : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT gamma = true) :
        Avoid '~' (Tile.Construction.Travel.J.spellG gamma) := by
  rcases Tile.Construction.Travel.TrvLabelDir.station_class gamma hg with
    ⟨g,he⟩ | ⟨p,s,g,he⟩ | ⟨hd,p,s,he⟩
  · rw [he]; exact trv_north_avoids g
  · rw [he]; exact trv_guide_avoids p s g
  · rw [he]; exact trv_reset_avoids p s

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

end LftClean

attribute [local irreducible] HasM

end Tile.Construction.Passes.Tdm.CrossOrient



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

namespace Z10B

end Z10B

end StationNamespace

namespace NativeReceiver

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN shearN_form)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE)

open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG codeG_lt spellG_head Shp shp_of_code)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

open Tile.Construction.Passes.Tdn.ComponentOrient (code_of_head nsn_of_code)

theorem plain_component_stock (F : Tile.Construction.Family.Family String) (j : Fin 4) :
    (((F.lift (Tile.Construction.Family.FrameAction.tag0 String)).frame
        (Tile.Construction.Family.FrameAction.standard String) j).lift
      Tile.Construction.Family.F0TaggedCore.render).stock =
          F.stock.image (Tile.Construction.Frames.Frozen.tile j) := by
  rw [Tile.Construction.Family.Family.stock_lift,Tile.Construction.Family.Family.stock_frame,
      Tile.Construction.Family.Family.stock_lift,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

end NativeReceiver

namespace SourceRoute

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Passes.Tdn.StructJ (entsN)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end SourceRoute

end Tile.Construction.Passes.Tdm.StationRegistration



end

-- source: Tile.Construction.Travel.TrvStationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationRegistration

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG allShapesT)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_canon rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr char7_eq)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Actual source membership determines the full incoming spelling. -/
theorem incoming_face (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    strTile p s b en en.ind = some (spellG (tag p s b (inLab en))) := by
  rw [strTile_eq]
  simp only [relabel, inFace_some ((allShapesT p b (written s b)).ent en hen).1,
    Option.map_some]

namespace SourceGrammar

end SourceGrammar

namespace QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

namespace Z10Source

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10Source

end QueryHeads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

namespace ResetReceiver

open Tile.Construction.Travel.TrvComponentOrient

open Tile.Construction.Family.FOrientCore

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end ResetReceiver

namespace SourceRoute

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.Lift1J (LL stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end SourceRoute

end Tile.Construction.Travel.TrvStationRegistration



end

-- source: Tile.Construction.Travel.TrvRouteAdmitted
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvRouteAdmitted

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp pos)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG allShapesT)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inLab inOK inFace_some)

open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_canon rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir station_class station_endsBr char7_eq)

open Tile.Construction.Travel.TrvComponentOrient (roleTile tail0Tile inR inPort role_in recvDir_fs frame_eq)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Family.OwnedCore

theorem tdmTrv_functional : Tile.Construction.Family.FOrientCore.Functional TdmTrv := by
  intro L d e h h'
  rcases h with hm | ht <;> rcases h' with hm' | ht'
  · exact Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_functional L d e hm hm'
  · exact Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree hm ht'
  · exact (Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree hm' ht).symm
  · exact Tile.Construction.Family.FOrientCore.trv_functional L d e ht ht'

theorem tdmTrv_safe : Tile.Construction.Family.FOrientCore.Safe TdmTrv := by
  intro L d h
  rcases h with hm | ht
  · exact Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe L d hm
  · exact Tile.Construction.Family.FOrientCore.trv_safe L d ht

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary in
theorem boundary_non_gate (g : Tile.Construction.Passes.Delay.Core.Label)
    (notGate : ∀ mu q, g ≠ .gate mu q) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
          g) := by
  have tagged : Tile.Construction.Family.F0DelayTagged.taggedSpell g =
      (Tile.Construction.Passes.Delay.Spelling.spell g, (0 : Fin 4)) := by
    cases g with
    | gate mu q => exact (notGate mu q rfl).elim
    | _ => rfl
  change Tile.Construction.Family.F0DelayTagged.render
    ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+j) = _
  rw [tagged]
  change Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Passes.Delay.Spelling.spell g, (0 : Fin 4)+j) = _
  rw [zero_add, Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

attribute [local irreducible] SourcePiece.moves

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Select.SeamLifts

end Tile.Construction.Travel.TrvRouteAdmitted



end

-- source: Tile.Construction.Orientation.Trv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedVariables false

namespace Tile.Construction.Orientation.Trv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port Role)

open Tile.Construction.Passes.Lift.Lift1J (Ent)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing)

open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell)

open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free not_headIn_of_stemIn not_headIn_of_sep)

/-- A literal head of a head list is a prefix of the list's head followed by anything. -/
theorem headIn_append {hd : String} {H : List String} (hm : hd ∈ H) (rest : String) :
    HeadIn H (hd ++ rest) :=
  ⟨hd, hm, by rw [String.toList_append]; exact List.prefix_append _ _⟩

/-- **A dormant reset spelling lies in the `dormantHeads` namespace.** -/
theorem dormant_head (p : Parity) (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) :
    HeadIn dormantHeads (resetStartSpell p q) := by
  have hbase : resetStartSpell p q = "c43-r1-reset-start[" ++ paritySpell p ++ "," ++
      resetTokenSpell q ++ "]" := rfl
  cases hf : finalKey q with
  | some k =>
      cases k with
      | live k => exact absurd hf (hq k)
      | dormantBad =>
          have htok : resetTokenSpell q = "dormant-bad" := by
            unfold resetTokenSpell
            rw [hf]
          cases p
          · have he : resetStartSpell .even q = "c43-r1-reset-start[e,dormant-bad]" ++ "" := by
              rw [hbase, htok]
              simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
            rw [he]
            exact headIn_append (List.Mem.head _) ""
          · have he : resetStartSpell .odd q = "c43-r1-reset-start[o,dormant-bad]" ++ "" := by
              rw [hbase, htok]
              simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
            rw [he]
            exact headIn_append (List.Mem.tail _ (List.Mem.head _)) ""
  | none =>
      obtain ⟨r, hr⟩ := Tile.Construction.Travel.TrvLabelDir.stateName_trv
          (Tile.Construction.Travel.TrvControl.stateName q)
      have htok : resetTokenSpell q = "dormant-TRV." ++ r := by
        unfold resetTokenSpell
        rw [hf]
        show "dormant-" ++ Tile.Construction.Travel.TrvControl.sourceStateName q = "dormant-TRV." ++
            r
        rw [show Tile.Construction.Travel.TrvControl.sourceStateName q =
          Tile.Construction.Travel.TrvControl.renderStateName
              (Tile.Construction.Travel.TrvControl.stateName q) from rfl, hr]
        simp only [← String.append_assoc, String.reduceAppend]
      cases p
      · have he : resetStartSpell .even q = "c43-r1-reset-start[e,dormant-TRV." ++ (r ++ "]") := by
          rw [hbase, htok]
          simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
        rw [he]
        exact headIn_append (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (r ++ "]")
      · have he : resetStartSpell .odd q = "c43-r1-reset-start[o,dormant-TRV." ++ (r ++ "]") := by
          rw [hbase, htok]
          simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
        rw [he]
        exact headIn_append (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          (r ++ "]")

/-- The TRAVEL dormant reset label is a receiving label, at `ym`. -/
theorem recvDormant (p : Parity) (q : State) :
    Tile.Construction.Travel.TrvLabelDir.RecvDir (resetStartSpell p q) ym :=
  Or.inl ⟨GLab.rdr p q .reset, rfl, rfl, rfl⟩

/-- A reset label carries no mode marker. -/
theorem noTildeD (p : Parity) (q : State) : '~' ∉ (resetStartSpell p q).toList :=
  Tile.Construction.Passes.Tdm.CrossOrient.trv_station_avoids (GLab.rdr p q .reset) rfl

theorem keyName_cons (k : Key) : ∃ t, (Tile.Construction.Travel.TrvKey.keyName k).toList = 'T' ::
    t := by
  obtain ⟨tail, h⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_keyName_head k
  exact ⟨'R' :: 'V' :: tail, h⟩

theorem resetTokenSpell_cons (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) :
    ∃ t, (resetTokenSpell q).toList = 'd' :: t := by
  cases hf : finalKey q with
  | some k =>
      cases k with
      | live k => exact absurd hf (hq k)
      | dormantBad =>
          have htok : resetTokenSpell q = "dormant-bad" := by
            unfold resetTokenSpell
            rw [hf]
          exact ⟨['o', 'r', 'm', 'a', 'n', 't', '-', 'b', 'a', 'd'],
            by rw [htok, show ("dormant-bad").toList =
              ['d', 'o', 'r', 'm', 'a', 'n', 't', '-', 'b', 'a', 'd'] by decide]⟩
  | none =>
      have htok : resetTokenSpell q = "dormant-" ++
          Tile.Construction.Travel.TrvControl.sourceStateName q := by
        unfold resetTokenSpell
        rw [hf]
      exact
          ⟨['o', 'r', 'm', 'a', 'n', 't', '-'] ++
          (Tile.Construction.Travel.TrvControl.sourceStateName q).toList,
        by rw [htok, String.toList_append, show ("dormant-").toList =
          ['d', 'o', 'r', 'm', 'a', 'n', 't', '-'] by decide]; rfl⟩

/-- **The live route reset label is never the dormant station label.** -/
theorem resetStart_ne_dormant (p : Parity) (k : Key) (p' : Parity) (q : State)
    (hq : ∀ j : Key, finalKey q ≠ some (.live j)) :
    Tile.Construction.Travel.TrvRoute.resetStart p k ≠ resetStartSpell p' q := by
  intro h
  have hbase : Tile.Construction.Travel.TrvRoute.resetStart p k = "c43-r1-reset-start[" ++
      Tile.Construction.Travel.TrvSpelling.paritySpell p ++ "," ++
          Tile.Construction.Travel.TrvKey.keyName k ++ "]" := rfl
  rw [hbase] at h
  have outer : "c43-r1-reset-start[" ++ Tile.Construction.Travel.TrvSpelling.paritySpell p ++ "," ++
      Tile.Construction.Travel.TrvKey.keyName k = "c43-r1-reset-start[" ++
          Tile.Construction.Travel.TrvSpelling.paritySpell p' ++
      "," ++ resetTokenSpell q := (String.append_left_inj "]").mp h
  have inner : Tile.Construction.Travel.TrvSpelling.paritySpell p ++ "," ++
      Tile.Construction.Travel.TrvKey.keyName k =
      Tile.Construction.Travel.TrvSpelling.paritySpell p' ++ "," ++ resetTokenSpell q :=
    (String.append_right_inj "c43-r1-reset-start[").mp
      (by simpa only [String.append_assoc] using outer)
  have lists := congrArg String.toList inner
  simp only [String.toList_append, show (",").toList = [','] by decide] at lists
  obtain ⟨tk, hk⟩ := keyName_cons k
  obtain ⟨tq, hq'⟩ := resetTokenSpell_cons q hq
  rw [hk, hq'] at lists
  cases p <;> cases p' <;> simp [Tile.Construction.Travel.TrvSpelling.paritySpell] at lists

/-- A reset label always ends in `]`. -/
theorem endsBr_reset (p : Parity) (q : State) :
    Tile.Construction.Travel.TrvStationOrient.EndsBr (resetStartSpell p q) := by
  have h : resetStartSpell p q = ("c43-r1-reset-start[" ++
      Tile.Construction.Travel.TrvSpelling.paritySpell p ++
      "," ++ resetTokenSpell q) ++ "]" := rfl
  rw [h]
  exact Tile.Construction.Travel.TrvStationOrient.endsBr_append _ _
    (by unfold Tile.Construction.Travel.TrvStationOrient.EndsBr; decide)

/-- **No keyed-route port label is the dormant reset label.** -/
theorem port_ne_dormant (p : Parity) (k : Key) (r : Port) (p' : Parity) (q : State) :
    Tile.Construction.Travel.J.portSpell p k r ≠ resetStartSpell p' q := by
  by_cases hr : r = .launch
  · subst hr
    intro h
    have h1 : Tile.Construction.Travel.TrvLabelDir.Char7 'n' (resetStartSpell p' q) := by
      have H := Tile.Construction.Travel.TrvLabelDir.launch_c7 p k
      rw [← show Tile.Construction.Travel.J.portSpell p k .launch =
          Tile.Construction.Travel.TrvRoute.nextLaunch p k from rfl, h]
        at H
      exact H
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
        (Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q) h1) (by decide)
  · exact fun h => Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr (h ▸ endsBr_reset p' q)
      (Tile.Construction.Travel.TrvLabelDir.port_notBr p k r hr)

/-- **The receiving label of an original station entry is never the dormant reset label.** -/
theorem spellG_tag_ne_dormant (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (p' : Parity) (q : State) :
    spellG (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en)) ≠ resetStartSpell p' q := by
  intro h
  have hF := Tile.Construction.Travel.J.allShapesT p b (written s b)
  have hin : Tile.Construction.Passes.Lift.Lift1J.inOK p b en = true := (hF.ent en hen).1
  have hlab : en.t en.ind = some (Tile.Construction.Passes.Lift.Lift1J.inLab en) :=
      Tile.Construction.Passes.Lift.Lift1J.inFace_some hin
  have hcanon : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT
      (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en)) = true :=
    Tile.Construction.Travel.TrvStationOrient.face_canon p s b en hen en.ind
        (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en))
      (by simp only [Tile.Construction.Passes.Lift.Lift1J.relabel, hlab, Option.map_some])
  rcases Tile.Construction.Travel.TrvLabelDir.station_class
      (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en)) hcanon with
    ⟨g, hg⟩ | ⟨p0, x0, g, hg⟩ | ⟨-, p0, x0, hg⟩
  · have hne : Tile.Construction.Travel.TrvSpelling.northPortSpell g = resetStartSpell p' q :=
      hg.symm.trans h
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
        (Tile.Construction.Travel.TrvLabelDir.northPort_c7 g)
      (hne ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)
  · have hne : Tile.Construction.Travel.TrvSpelling.guidePortSpell p0 x0 g = resetStartSpell p' q :=
      hg.symm.trans h
    rcases Tile.Construction.Travel.TrvLabelDir.guidePort_c7 p0 x0 g with hc | hc <;>
      exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hc
          (hne ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q))
        (by decide)
  · have hge : tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en) = GLab.rdr p0 x0 .reset :=
      Tile.Construction.Passes.Delay.SpellFaithful2.trv_spellG_inj
          Tile.Construction.Family.FStationCodebook.trvName
        Tile.Construction.Family.FStationCodebook.trvFinal
            (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en)) (GLab.rdr p0 x0 .reset)
        hcanon rfl (hg.trans (by rfl))
    have hreset : Tile.Construction.Passes.Lift.Lift1J.inLab en =
        Tile.Construction.Passes.Lift.Lift1J.LL.reset :=
      Tile.Construction.Travel.TrvStationInverse.eq_reset_of_tag hge
    simp [Tile.Construction.Passes.Lift.Lift1J.inOK, hreset,
        Tile.Construction.Passes.Lift.Lift1J.isPriv] at hin

/-- **No TRAVEL tile of any frame carries the dormant reset label on `rot f ym`.** -/
theorem trv_ne_dormant (p' : Parity) (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p' q)) := by
  intro face
  rcases Tile.Construction.Travel.TrvComponentOrient.mem_trv_cases t ht with
    ⟨p, s, b, en, hen, rfl⟩ | ⟨p, k, r, rfl⟩ | ⟨p, k, rfl⟩
  · obtain ⟨-, hdir, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
      Tile.Construction.Family.FOrientCore.trv_functional
          Tile.Construction.Family.FOrientCore.trv_safe
      (Tile.Construction.Family.FOrientCore.of_trv
          (Tile.Construction.Travel.TrvComponentOrient.station_oriented p s b en hen))
      _ ym (recvDormant p' q) f j face
    rw [Tile.Construction.Travel.TrvStationRegistration.incoming_face p s b en hen] at input
    exact spellG_tag_ne_dormant p s b en hen p' q (Option.some.inj input)
  · obtain ⟨-, hdir, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
      Tile.Construction.Family.FOrientCore.trv_functional
          Tile.Construction.Family.FOrientCore.trv_safe
      (Tile.Construction.Family.FOrientCore.of_trv
          (Tile.Construction.Travel.TrvComponentOrient.role_oriented p k r))
      _ ym (recvDormant p' q) f j face
    rw [Tile.Construction.Travel.TrvComponentOrient.role_in] at input
    exact port_ne_dormant p k (Tile.Construction.Travel.TrvComponentOrient.inPort r) p' q
        (Option.some.inj input)
  · obtain ⟨-, hdir, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
      Tile.Construction.Family.FOrientCore.trv_functional
          Tile.Construction.Family.FOrientCore.trv_safe
      (Tile.Construction.Family.FOrientCore.of_trv
          (Tile.Construction.Travel.TrvComponentOrient.tail0_oriented p k))
      _ ym (recvDormant p' q) f j face
    rw [Tile.Construction.Travel.TrvComponentOrient.tail0_ym] at input
    exact resetStart_ne_dormant p k p' q hq (Option.some.inj input)

/-- The reset label begins with the root. -/
theorem root_prefix_dormant (p : Parity) (q : State) :
    dormantRoot.toList <+: (resetStartSpell p q).toList := by
  unfold dormantRoot resetStartSpell
  simp only [String.toList_append]
  exact List.prefix_append _ _

/-- A label incomparable with the root is never a dormant reset label, in any frame. -/
theorem ne_dormant_of_sep {a : String}
    (h1 : ¬ dormantRoot.toList <+: a.toList) (h2 : ¬ a.toList <+: dormantRoot.toList)
    (j f : Fin 4) (p : Parity) (q : State) :
    a ++ Tile.Construction.Frames.Frozen.suffix j ≠ resetStartSpell p q ++
        Tile.Construction.Frames.Frozen.suffix f := by
  intro h
  have hD : dormantRoot.toList <+: (resetStartSpell p q).toList := root_prefix_dormant p q
  have ha : a.toList <+: (resetStartSpell p q ++ Tile.Construction.Frames.Frozen.suffix
      f).toList := by
    rw [← h, String.toList_append]
    exact List.prefix_append _ _
  have hD' : (resetStartSpell p q).toList <+:
      (resetStartSpell p q ++ Tile.Construction.Frames.Frozen.suffix f).toList := by
    rw [String.toList_append]
    exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix ha hD' with hc | hc
  · exact (List.prefix_or_prefix_of_prefix hc hD).elim h2 h1
  · exact h1 (hD.trans hc)

/-- The DELAY gate base is received at `zm`. -/
theorem gate_recv_base (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity) :
    Tile.Construction.Travel.TrvLabelDir.RecvDir (Tile.Construction.Family.F0DelayTagged.gateBase mu
        q) zm := by
  refine Or.inl ⟨GLab.rdr q
    (Tile.Construction.Travel.TrvControl.initial
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu))
    (.lo false 3), rfl, ?_, rfl⟩
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 mu q

theorem marker_bare (a b : String) : '~' ∈ (a ++ "~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

theorem marker_close (a b : String) : '~' ∈ (a ++ "]~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

/-- Every DELAY label except the literal gate and excursion cases carries the marker. -/
theorem mode_marker_dormant (g : Tile.Construction.Passes.Delay.Core.Label)
    (notGate : ∀ mu p, g ≠ .gate mu p)
    (notExcursion : ∀ mu p k i, g ≠ .excursion mu p k i) :
    '~' ∈ (Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  cases g with
  | north mu port => exact marker_bare _ _
  | guide mu p st port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> exact marker_close _ _
  | excursion mu p k i => exact (notExcursion mu p k i rfl).elim
  | resetStart mu p token => exact marker_close _ _
  | west g => exact marker_bare _ _
  | route mu p k port => exact marker_bare _ _
  | gate mu p => exact (notGate mu p rfl).elim

theorem tilde_frame_dormant (a : String) (h : '~' ∉ a.toList) (f : Fin 4) :
    '~' ∉ (Tile.Construction.Frames.Frozen.label f a).toList := by
  fin_cases f <;>
    simp [Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        String.toList_append, h] <;> decide

/-- **No DELAY boundary label of any frame is the dormant reset label.** -/
theorem boundary_ne_dormant (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4)
    (p : Parity) (q : State) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label f (resetStartSpell p q) := by
  intro equal
  by_cases gate : ∃ mu x, g = .gate mu x
  · obtain ⟨mu, x, rfl⟩ := gate
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
      ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] at equal
    have bases := (Tile.Construction.Travel.TrvComponentOrient.frame_eq
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (gate_recv_base mu x))
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (recvDormant p q)) equal).2
    have hc := Tile.Construction.Travel.TrvLabelDir.northPort_c7
      (.lo x (Tile.Construction.Travel.TrvControl.initial
          (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu)) 3)
    rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3, bases] at hc
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hc
        (Tile.Construction.Travel.TrvLabelDir.reset_c7 p q)) (by decide)
  have nongate : ∀ mu x, g ≠ .gate mu x := fun mu x h => gate ⟨mu, x, h⟩
  rw [Tile.Construction.Travel.TrvRouteAdmitted.boundary_non_gate g nongate j] at equal
  by_cases excursion : ∃ mu x k i, g = .excursion mu x k i
  · obtain ⟨mu, x, k, i, rfl⟩ := excursion
    have hl : Tile.Construction.Passes.Delay.Spelling.spell
        (Tile.Construction.Passes.Delay.Core.Label.excursion mu x k i) =
        "UNUSED-EXCURSION-LABEL" := rfl
    rw [hl] at equal
    exact ne_dormant_of_sep (a := "UNUSED-EXCURSION-LABEL") (by decide) (by decide) j f p q
      (by simpa only [Tile.Construction.Frames.Frozen.label] using equal)
  have nonexcursion : ∀ mu x k i, g ≠ .excursion mu x k i := fun mu x k i h =>
    excursion ⟨mu, x, k, i, h⟩
  have has : '~' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (mode_marker_dormant g nongate nonexcursion)
  exact tilde_frame_dormant _ (noTildeD p q) f (equal ▸ has)

/-- **No DELAY component tile of any frame carries the dormant reset label.** -/
theorem dly_ne_dormant (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock) (p : Parity)
        (q : State)
    (f : Fin 4) :
    t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
        some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p q)) := by
  intro equal
  obtain ⟨u, hu, rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp
      ht
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at equal
  obtain ⟨g, source, labels⟩ := Option.map_eq_some_iff.mp equal
  exact boundary_ne_dormant g j p q f labels

/-- **No TDM component tile of any frame carries the dormant reset label.** -/
theorem tdm_ne_dormant (p : Parity) (q : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p q)) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  have ho : Tile.Construction.Family.FOrientCore.OrientedBy
      Tile.Construction.Travel.TrvRouteAdmitted.TdmTrv t i :=
    Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h) hi
  obtain ⟨-, -, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Travel.TrvRouteAdmitted.tdmTrv_functional
        Tile.Construction.Travel.TrvRouteAdmitted.tdmTrv_safe ho _ ym
    (Or.inr (recvDormant p q)) f j face
  exact noTildeD p q (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde (hi.1 _ input))

theorem tdnTokens_sep : ∀ p ∈ tdnTokens, Sep p dormantHeads := by
  intro p hp
  simp only [tdnTokens, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

/-- Every TDN reset spelling begins with one of the four literal prefixes. -/
theorem tdn_reset_stem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    StemIn tdnTokens (Tile.Construction.Passes.Tdn.Core.resetStart j p) := by
  unfold Tile.Construction.Passes.Tdn.Core.resetStart Tile.Construction.Passes.Tdn.Core.keyName
  by_cases hj : j.val < 11
  · cases p
    · refine ⟨"c43-r1-reset-start[e,TDN", by decide, toString (j.val + 1) ++ "]", ?_⟩
      simp only [hj, Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, if_true,
          if_false,
        ← String.append_assoc, String.reduceAppend]
    · refine ⟨"c43-r1-reset-start[o,TDN", by decide, toString (j.val + 1) ++ "]", ?_⟩
      simp only [hj, Tile.Construction.Passes.Tdn.Core.parityName, if_true, if_false,
        ← String.append_assoc, String.reduceAppend]
  · cases p
    · refine ⟨"c43-r1-reset-start[e,Q6SER", by decide, "-land]", ?_⟩
      simp only [hj, Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, if_true,
          if_false,
        ← String.append_assoc, String.reduceAppend]
    · refine ⟨"c43-r1-reset-start[o,Q6SER", by decide, "-land]", ?_⟩
      simp only [hj, Tile.Construction.Passes.Tdn.Core.parityName, if_true, if_false,
        ← String.append_assoc, String.reduceAppend]

/-- **The TDN reset spelling is never the dormant TRAVEL label.** -/
theorem tdn_reset_ne_dormant (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (p' : Parity)
    (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) :
    Tile.Construction.Passes.Tdn.Core.resetStart j p ≠ resetStartSpell p' q :=
  fun h => not_headIn_of_stemIn tdnTokens_sep (tdn_reset_stem j p)
    (h.symm ▸ dormant_head p' q hq)

/-- A TDN station spelling that begins with the dormant root is the reset spelling. -/
theorem tdn_station_of_head {g : Tile.Construction.Passes.Tdn.StructJ.GLab}
    (hγ : Tile.Construction.Probe.SpellFaithful3.CanonN g = true) {rest : List Char}
    (h : (Tile.Construction.Passes.Tdn.StructJ.spellG g).toList = "c43-r1-reset-start[".toList ++
        rest) :
    ∃ (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool), g = .rdr j p .reset := by
  have hc : Tile.Construction.Probe.SpellFaithful3.codeG g = 18 :=
    Tile.Construction.Passes.Tdn.ComponentOrient.code_of_head (k := 18) (by decide) h
  have hs : Tile.Construction.Probe.SpellFaithful3.NSN g = true :=
    Tile.Construction.Passes.Tdn.ComponentOrient.nsn_of_code hγ (by omega)
  have hsh : Tile.Construction.Probe.SpellFaithful3.Shp 18 g := hc ▸
      Tile.Construction.Probe.SpellFaithful3.shp_of_code g hγ hs
  obtain ⟨j, p, rfl⟩ := hsh
  exact ⟨j, p, rfl⟩

/-- A TDN route spelling that begins with the dormant root is the reset spelling. -/
theorem tdn_route_of_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE) {rest : List Char}
    (h : (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
        (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)).toList =
      "c43-r1-reset-start[".toList ++ rest) :
    Tile.Construction.Passes.Tdn.RouteJ.inLabR en = .resetStart := by
  have hs := Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en hen
  obtain ⟨r, hr0⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.spellT_tag j p
      (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) hs
  have hc : Tile.Construction.Passes.Delay.SpellFaithful2.codeT
      (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) = 0 :=
    Tile.Construction.Passes.Delay.SpellFaithful2.sep_of_pairwise
        Tile.Construction.Passes.Delay.SpellFaithful2.tagsT_pairwise
      (Tile.Construction.Passes.Delay.SpellFaithful2.codeT_lt hs) (j := 0) (by decide)
          (hr0.symm.trans h)
  cases hli : Tile.Construction.Passes.Tdn.RouteJ.inLabR en <;>
    simp only [hli, Tile.Construction.Passes.Delay.SpellFaithful2.codeT] at hc <;>
    first | rfl | omega

/-- No TDN station label of a canonical label is the dormant reset label. -/
theorem tdn_station_ne (g : Tile.Construction.Passes.Tdn.StructJ.GLab)
    (hγ : Tile.Construction.Probe.SpellFaithful3.CanonN g = true)
    (p' : Parity) (q : State) (hq : ∀ k : Key, finalKey q ≠ some (.live k)) :
    Tile.Construction.Passes.Tdn.StructJ.spellG g ≠ resetStartSpell p' q := by
  intro h
  obtain ⟨hd, hmem, hpre⟩ :=
    (show HeadIn [dormantRoot] (Tile.Construction.Passes.Tdn.StructJ.spellG g) from
      ⟨dormantRoot, List.mem_singleton.mpr rfl, h.symm ▸ root_prefix_dormant p' q⟩)
  obtain rfl : hd = dormantRoot := List.mem_singleton.mp hmem
  obtain ⟨rest, hrest⟩ := hpre
  obtain ⟨j, pp, rfl⟩ := tdn_station_of_head hγ hrest.symm
  exact tdn_reset_ne_dormant j pp p' q hq h

/-- No TDN route label is the dormant reset label. -/
theorem tdn_route_ne (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE) (p' : Parity) (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) :
    Tile.Construction.Passes.Tdn.RouteJ.spellT j p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) ≠
        resetStartSpell p' q := by
  intro h
  have hroot : HeadIn [dormantRoot] (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
      (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)) :=
    ⟨dormantRoot, List.mem_singleton.mpr rfl, h.symm ▸ root_prefix_dormant p' q⟩
  obtain ⟨hd, hmem, hpre⟩ := hroot
  obtain rfl : hd = dormantRoot := List.mem_singleton.mp hmem
  obtain ⟨rest, hrest⟩ := hpre
  rw [tdn_route_of_head j p en hen hrest.symm] at h
  exact tdn_reset_ne_dormant j p p' q hq h

/-- **No TDN component tile of any frame carries the dormant reset label.** -/
theorem tdn_ne_dormant (p' : Parity) (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p' q)) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  obtain ⟨-, -, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Family.FReceivingCompat.functional
        Tile.Construction.Family.FReceivingCompat.safe
    (Tile.Construction.Family.FReceivingCompat.tdn_mono hi) _ ym (Or.inl (recvDormant p' q)) f j
        face
  rcases hi.1 _ input with ⟨g, hg, he, hd⟩ | ⟨jj, pp, en, hen, he, hd⟩
  · exact tdn_station_ne g hg p' q hq he
  · exact tdn_route_ne jj pp en hen p' q hq he

/-- **No `F` component tile answers the dormant reset label**, in any frame pair. -/
theorem f_ne_dormant_proof (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock) (p : Parity) (s : State)
    (hs : ∀ k : Key, finalKey s ≠ some (.live k)) (f : Fin 4) :
    t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p s)) := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact trv_ne_dormant p s hs u hu f j
  · exact dly_ne_dormant j t ht p s f
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact lft_ne_dormant p s u hu f j
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact tdm_ne_dormant p s u hu f j
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact tdn_ne_dormant p s hs u hu f j

end Tile.Construction.Orientation.Trv



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Trv in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvControl (State written step finalKey initial) in
open Tile.Construction.Travel.TrvKey (Key) in
open Tile.Construction.Family.SelectKeyedRoute (Port Role) in
open Tile.Construction.Passes.Lift.Lift1J (Ent) in
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank) in
open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward) in
open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing) in
open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell) in
open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free) in
theorem solution :
    ∀ (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock) (p : Parity) (s : State)
    (hs : ∀ k : Key, finalKey s ≠ some (.live k)) (f : Fin 4),
    t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p s)) :=
  @Tile.Construction.Orientation.Trv.f_ne_dormant_proof
end
