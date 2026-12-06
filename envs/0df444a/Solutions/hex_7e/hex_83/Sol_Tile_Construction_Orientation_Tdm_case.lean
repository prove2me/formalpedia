-- Prove2me | solution 1 for Tile.Construction.Orientation.Tdm.case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:30:45.778949+00:00
-- url     : https://prove2.me/submissions/29ead68e-04a3-4374-8f1b-7773e18b0044

import Theorems.hex_4a.hex_75.Thm_Tile_Construction_Passes_Tdm_RouteRegistration_star_route
import Definitions.hex_c3.hex_1b.Def_Tile_Construction_Orientation_Tdm
import Theorems.hex_f6.hex_cb.Thm_Tile_Construction_Passes_Delay_TailRegistration_star_lo3_fibre
import Definitions.hex_27.hex_b4.Def_Tile_Construction_Family_FProbeTdm_grp
import Theorems.hex_41.hex_67.Thm_Tile_Construction_Passes_Tdm_LabelDir_station_oriented
import Theorems.hex_9c.hex_14.Thm_Tile_Construction_Orientation_Tdm_StationOwner_star_component
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Theorems.hex_e4.hex_a6.Thm_Tile_Construction_Passes_Tdm_StationRegistration_NativeReceiver_star_station
import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Theorems.hex_29.hex_92.Thm_Tile_Construction_Passes_Tdn_RouteOrient_inLab_shallow
import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
import Definitions.hex_e8.hex_74.Def_Tile_Construction_Family_FProbeHeadsL
import Theorems.hex_76.hex_92.Thm_Tile_Construction_Passes_Tdm_ComponentOrient_recvTdm_functional
import Theorems.hex_5b.hex_cc.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_probe_headIn
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 100000

-- source: Tile.Checker.TreeStock
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

variable (N : ℕ)

variable {N}

namespace Stock

variable (s : Stock)

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

variable {s}

variable (s)

variable {s}

variable (s)

variable {s}

end Stock

end Tile.Checker.TreeStock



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

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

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

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.LabelOwnershipCore
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry

namespace Family

/-- A label rejected by a family's grammar on the queried face has empty fibre.
Stock membership supplies a generator witness to which the contract applies. -/
theorem fibre_eq_empty_of_faceLabelsIn
    {Label : Type} [DecidableEq Label]
    {F : Family Label} {P : Direction 3 → Label → Prop}
    (hF : F.FaceLabelsIn P) (e : Direction 3) (l : Label)
    (hl : ¬ P e l) :
    F.fibre e (some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  apply hl
  apply hF i e l
  rw [hi]
  exact he

end Family

end Tile.Construction.Family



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

-- source: Tile.Construction.Family.F0TaggedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0TaggedCore

open Tile.Checker.FiniteSingletonTrace

theorem stock_plainTagged_image (F : Family String) :
    (plainTagged F).stock =
      F.stock.image (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String)) := by
  exact Tile.Construction.Family.Family.stock_lift (FrameAction.tag0 String) F

theorem mem_plainTagged_iff (F : Family String) (t : PhysicalTile 3 FGlue) :
    t ∈ (plainTagged F).stock ↔
      ∃ s ∈ F.stock,
        Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) s = t := by
  rw [stock_plainTagged_image]
  exact Finset.mem_image

end Tile.Construction.Family.F0TaggedCore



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

theorem station_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ shearedStationFamily.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

theorem guide_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ Guide.family.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

theorem fork_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ forkFamily.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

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

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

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

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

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

-- source: Tile.Construction.Family.F0Four
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Four

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem stock :
    family.stock =
      ((trvTagged.stock ∪ dlyTagged.stock) ∪ lftTagged.stock) ∪
        tdmTagged.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_stock_iff (t : PhysicalTile 3 FGlue) :
    t ∈ family.stock ↔
      t ∈ trvTagged.stock ∨ t ∈ dlyTagged.stock ∨
      t ∈ lftTagged.stock ∨ t ∈ tdmTagged.stock := by
  simp [stock]

end Tile.Construction.Family.F0Four



end

-- source: Tile.Construction.Family.F0
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem tagged_stock :
    taggedFamily.stock =
      Tile.Construction.Family.F0Four.family.stock ∪ tdnTagged.stock := by
  simp [taggedFamily, Tile.Construction.Family.Family.stock_union]

/-- The original source-frame image is retained as a separate API. -/
theorem stock_baseFamily (j : Fin 4) :
    (baseFamily j).stock =
      (taggedFamily.stock.image
          ((FrameAction.standard String).rotateTile j)).image
        (Tile.ATAM.GlueLift.liftTile render) := by
  rw [baseFamily, Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame]

/-- Membership in an unextended source frame is exactly its generator image. -/
theorem mem_stock_baseFamily_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (baseFamily j).stock ↔
      ∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t := by
  rw [stock_baseFamily]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hut⟩
    subst u
    exact ⟨s, hs, hut⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hst⟩

/-- Every original generator is installed in its family. -/
theorem base_stock_subset (j : Fin 4) : (baseFamily j).stock ⊆ (family j).stock :=
  Finset.Subset.refl _

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Family.ApexSeamF0GuideFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Family.ApexSeamF0GuideFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The unchanged guide face of every old terminal fork (as in `P5SeamRuntimePreservation`). -/
theorem oldFork_guide (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm) =
      some (Tile.Construction.Frames.Frozen.label j (guideLabel p)) := by
  fin_cases j <;> cases p <;> decide +kernel

/-- Both guide labels end in `]`. -/
theorem guideLabel_last : ∀ p : Bool, (guideLabel p).toList.getLast? = some ']' := by
  decide +kernel

theorem frameTile_apply (s : Fin 4) (t : PhysicalTile 3 String) (d : Direction 3) :
    frameTile s t d =
      (t (((FrameAction.standard String).rotDir s).symm d)).map
          (Tile.Construction.Frames.Frozen.label s) := by
  simp only [frameTile, GlueLift.liftTile_apply, FrameAction.rotateTile_apply, Option.map_map]
  congr 1
  funext l
  simp only [Function.comp, FrameAction.tag0, FrameAction.standard_rotLabel, FrameAction.tagAdd,
    Equiv.coe_fn_mk, zero_add, Tile.Construction.Family.F0TaggedCore.render,
        Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix]
  split_ifs <;> simp [String.append_assoc]

/-- **No guide-free source tile is a deleted key in any frame.** -/
theorem frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : ∀ e l, t e = some l → GuideFree l) : ¬ Delete6 (frameTile s t) := by
  rintro ⟨side, p, _, he⟩
  have hf := congrFun he (Tile.Construction.Race.Race55Source.rot (side + 2)
      Tile.Checker.TreeStock.xm)
  rw [oldKey, oldFork_guide, frameTile_apply] at hf
  obtain ⟨l, hl, hlab⟩ := Option.map_eq_some_iff.mp hf
  exact ht _ l hl s (side + 2) p hlab

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

end Tile.Construction.Family.ApexSeamF0GuideFree



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

/-- A smaller head set has a smaller namespace. -/
theorem headIn_mono {H H' : List String} {ℓ : String} (h : HeadIn H ℓ) (hs : ∀ p ∈ H, p ∈ H') :
    HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hs p hp, hpre⟩

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem lastChar_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) :
    lastChar (label j ℓ) = some (digit j) := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_ne_rbracket {j : Fin 4} (hj : j ≠ 0) : digit j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_injective {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) (h : digit j = digit j') :
    j = j' := by
  fin_cases j <;> fin_cases j'
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hj' | exact absurd h (by decide)

/-- **A closed source label framed in any frame never equals a non-closed source label framed
in a nonzero frame.** -/
theorem label_ne_of_closed {j j' : Fin 4} (hj' : j' ≠ 0) {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' ≠ some ']') : label j ℓ ≠ label j' ℓ' := by
  intro h
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj : j = 0
  · subst hj
    rw [Tile.Construction.Frames.Frozen.label_zero] at h
    have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
    exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
  · have h1 : some (digit j) = some (digit j') := by
      rw [← lastChar_label hj, ← lastChar_label hj', h]
    have hjj := digit_injective hj hj' (Option.some.inj h1)
    subst hjj
    have hℓℓ := Tile.Construction.Frames.Frozen.label_injective j h
    subst hℓℓ
    exact hℓ' hℓ0

end Tile.Construction.Family.ProbeTailOwnStrings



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

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem old_mem_star (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (he : t ∉ E) :
    t ∈ starInventory.stock := (mem_star_iff t).mpr (Or.inl ⟨ht,he⟩)

end Tile.Construction.Passes.Delay.DepositRepairStock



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

-- source: Tile.Construction.Passes.Delay.DepositCatalogForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Family.FamiliesSmall.legKeys

theorem foreign_framed (F : Tile.Construction.Family.Family String)
    (hF : F.FaceLabelsIn (fun _ s => ∃ a k, Separated a ∧
        Tile.Construction.Labels.SourceSpell.frame a k = s)) :
    Foreign F := by
  constructor
  · intro q j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.1 q j k h.symm
  · intro μ p j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.2 μ p j k h.symm

end Tile.Construction.Passes.Delay.DepositCatalogForeign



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

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab allLab_sound tileEqB_sound recvF_eq_of loTile_nxt guideTile_nxt forkTile_nxt readerTile_cur inFace_some guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

theorem tag_priv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = true) :
    tag j p b l = .prv j p b l := by
  cases l <;> simp_all [isPriv, tag]

theorem tag_nonpriv (j : Pass) (p b b' : Bool) (l : LL) (h : isPriv l = false) :
    tag j p b l = tag j p b' l := by
  cases l <;> simp_all [isPriv, tag]

theorem isPriv_of_cur {l : LL} (h : isCur l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, isPriv]
  | _ => simp_all [isCur, isPriv]

theorem isPriv_of_nxt {l : LL} (h : isNxt l = true) : isPriv l = false := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, isPriv]
  | _ => simp_all [isNxt, isPriv]

/-- A tile carrying only non-private labels is tagged independently of the bit. -/
theorem relabel_tag_of {f : LL → Bool} (hf : ∀ l, f l = true → isPriv l = false)
    {t : PhysicalTile 3 LL} (h : allLab f t = true) (j : Pass) (p b b' : Bool) :
    relabel (tag j p b) t = relabel (tag j p b') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag_nonpriv j p b b' l (hf l hl))

theorem relabel_tag_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_cur) h j p b b'

theorem relabel_tag_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (j : Pass)
    (p b b' : Bool) : relabel (tag j p b) t = relabel (tag j p b') t :=
  relabel_tag_of (fun _ => isPriv_of_nxt) h j p b b'

theorem mem_stockG_ctx (j : Pass) (p b : Bool) (en : Ent) (h : en ∈ entsN p b) :
    relabel (tag j p b) en.t ∈ stockG := by
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(j, p, b), Finset.mem_univ _, ?_⟩)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem ShapeFacts.ent {p b : Bool} (hF : ShapeFacts p b) :
    ∀ en ∈ entsN p b, inOK (par p) b en = true ∧ ∀ e, FaceF (entsN p b) en e :=
  stationCk_ents parentC _ (hF.ck false)

/-- **The receiving face of every station entry.**  In the context `(j, p, b)`
the global label an entry receives has that entry (tagged) as its unique
receiver, on the entry's receiving face.  By cases on the label: private labels
by the search (distinct private labels); scoped labels by their formula tile,
whose tags agree because reader tiles carry only current-state labels and the
LO tail, guide and fork tiles only next-state labels. -/
theorem recv_in (j : Pass) (p b : Bool) (hF : ShapeFacts p b) (en : Ent) (hen : en ∈ entsN p b) :
    recvTile (tag j p b (inLab en)) = some (relabel (tag j p b) en.t) ∧
      dirG (tag j p b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag_priv _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, if_true, Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag_cur (readerTile_cur false .lu) _ _ _ _
      · simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag_nxt (loTile_nxt (par p) n en.t hr) j p false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag_cur hc j p false b]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag_cur (hr ▸ readerTile_cur _ _) j p false b]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, recvTile, tagFor]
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
      rw [relabel_tag_nxt hn j p false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

theorem dirG_tag_nonpriv (j : Pass) (p b : Bool) (l : LL) (h : isPriv l = false) :
    dirG (tag j p b l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag, dirG, dirF]
  | _ => simp_all [isPriv, tag, dirG]

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map relabel_relabel)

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

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS allShapesN globSys t0Tile exitTile)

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

-- source: Tile.Construction.Passes.Delay.DepositCatalogSources
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The shared grammar includes every reset token, not only its reachable
live cases; INVALID spellings remain explicit in the upstream parser. -/
theorem query_stem (q : Query) : QueryStem (querySpell q) := by
  cases q with
  | reset μ p t =>
    cases t with
    | live k => exact live_reset_query μ p k
    | dormant s => exact dormant_reset_query μ p s
  | tail μ p k => exact tail_query μ p k
  | excursion μ p ph b f z n => exact excursion_query μ p ph b f z n

theorem query_rendered_stem (q : Query) (j : Fin 4) : QueryStem (framedQuery q j) := by
  have h := query_stem q
  unfold framedQuery Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem gate_rendered_stem (μ : Mode) (p : Parity) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j)) := by
  have h := gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem head_separated (s : String) (hs : Head s) : Separated s := by
  constructor
  · intro q j k
    exact Ne.symm ((hs.frame k).ne_query (query_rendered_stem q j))
  · intro μ p j k
    exact Ne.symm ((hs.frame k).ne_query (gate_rendered_stem μ p j))

end Tile.Construction.Passes.Delay.DepositCatalogSources



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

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

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



end

-- source: Tile.Construction.Passes.Delay.DepositTdmBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTdmBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

theorem modeSpell_stem {a : String} (h : PrefixHead a) (μ : Mode) : PrefixHead (modeSpell μ a) :=
  h.append _

theorem baseLab_stem (μ : Mode) (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.baseLab μ family fields) := by
  have h := ((((hf.append (String.intercalate "," fields)).append "]").append "]]").append
    (if μ then "~T" else "~D"))
  simpa only [Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
      modeSpell,
    String.append_assoc] using h

theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  baseLab_stem _ _ _ hf

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _ hf

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.lo j μ p k) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.North.lo,
      Tile.Construction.Passes.Tdm.North.localLab,
    Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
        Tile.Construction.Passes.Tdm.North.stateName,
    parityName,passName,modeSpell]
  all_goals simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.sa j μ p b) := by
  apply localLab_stem
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : PrefixHead (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n
        o) := by
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    PrefixHead (guidePortSpell j p g) := by
  cases g <;> dsimp only [guidePortSpell] <;> (open Tile.Construction.Passes.Delay.Control in (
                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                     ← String.append_assoc, String.reduceAppend]
                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                           (by decide +kernel))) | apply PrefixHead.append))))

theorem shearSpelling_stem (c : String) (k : Nat) :
    PrefixHead (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName]
  all_goals apply modeSpell_stem
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem delay_lo_stem (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState) (n : Nat) :
    PrefixHead (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := by
  have he : (Tile.Construction.Passes.Delay.Control.Parity.even ==
      Tile.Construction.Passes.Delay.Control.Parity.even) = true := rfl
  have ho : (Tile.Construction.Passes.Delay.Control.Parity.odd ==
      Tile.Construction.Passes.Delay.Control.Parity.even) = false := rfl
  cases p <;> cases hv : s.val <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase,
          Tile.Construction.Passes.Delay.Control.sourceStateName,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
  all_goals simp only [he,ho,↓reduceIte,Tile.Construction.Passes.Delay.Control.stateName,hv]
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · exact delay_lo_stem _ _ _ _

theorem tailFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.tailFork j μ p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
      Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
    Tile.Construction.Passes.Tdm.RouteFamily.keyed,
        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName]
  all_goals simp only [String.intercalate_singleton]
  all_goals apply modeSpell_stem
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : PrefixHead g₁)
    (h₂ : PrefixHead g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : PrefixHead g₁) (h₂ : PrefixHead g₂) (h₃ : PrefixHead g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : PrefixHead g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, PrefixHead (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : PrefixHead incoming) (hedge : ∀ n, PrefixHead (edge n)) (hg : PrefixHead g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α →
    List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                              (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                             ← String.append_assoc, String.reduceAppend]
                                                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | exact bridgeLab_stem _ _ _ _ _ _
                                                                                     | exact shearSpelling_stem _ _
                                                                                     | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                          ← String.append_assoc, String.reduceAppend]
                                                                                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                               ← String.append_assoc, String.reduceAppend]
                                                                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ((
          repeat (with_reducible first
              | exact MovesStem.nil
              | apply MovesStem.cons
              | apply MovesStem.append
              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                     repeat (with_reducible first
                         | assumption
                         | apply ite_stem
                         | apply withFace_none_stem
                         | apply withFace_some_stem
                         | apply tile2_stem
                         | apply tile3_stem
                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                               with_reducible first
                       | exact lo_stem _ _ _ _
                       | exact sa_stem _ _ _ _
                       | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                          ← String.append_assoc, String.reduceAppend]
                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                (by decide +kernel))) | apply PrefixHead.append)))))
                       | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                               ← String.append_assoc, String.reduceAppend]
                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                       | exact bridgeLab_stem _ _ _ _ _ _
                       | exact shearSpelling_stem _ _
                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
    · dsimp only; ((
                      repeat (with_reducible first
                          | assumption
                          | apply ite_stem
                          | apply withFace_none_stem
                          | apply withFace_some_stem
                          | apply tile2_stem
                          | apply tile3_stem
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                with_reducible first
                        | exact lo_stem _ _ _ _
                        | exact sa_stem _ _ _ _
                        | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                        | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                ← String.append_assoc, String.reduceAppend]
                                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                      (by decide +kernel))) | apply PrefixHead.append)))))
                        | exact bridgeLab_stem _ _ _ _ _ _
                        | exact shearSpelling_stem _ _
                        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                          ← String.append_assoc, String.reduceAppend]
                                                                                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                               ← String.append_assoc, String.reduceAppend]
                                                                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · ((
        with_reducible first
            | exact lo_stem _ _ _ _
            | exact sa_stem _ _ _ _
            | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                               ← String.append_assoc, String.reduceAppend]
                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                     (by decide +kernel))) | apply PrefixHead.append)))))
            | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                    ← String.append_assoc, String.reduceAppend]
                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                          (by decide +kernel))) | apply PrefixHead.append)))))
            | exact bridgeLab_stem _ _ _ _ _ _
            | exact shearSpelling_stem _ _
            | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))
  · split <;> ((
                  with_reducible first
                      | exact lo_stem _ _ _ _
                      | exact sa_stem _ _ _ _
                      | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                         ← String.append_assoc, String.reduceAppend]
                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                               (by decide +kernel))) | apply PrefixHead.append)))))
                      | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           (try simp only [Bool.false_eq_true, ↓reduceIte,
                                              ← String.append_assoc, String.reduceAppend]
                                            repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                    (by decide +kernel))) | apply PrefixHead.append)))))
                      | exact bridgeLab_stem _ _ _ _ _ _
                      | exact shearSpelling_stem _ _
                      | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                              (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                             ← String.append_assoc, String.reduceAppend]
                                                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | exact bridgeLab_stem _ _ _ _ _ _
                                                                                     | exact shearSpelling_stem _ _
                                                                                     | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))
        | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                ← String.append_assoc, String.reduceAppend]
                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                      (by decide +kernel))) | apply PrefixHead.append)))))
        | exact bridgeLab_stem _ _ _ _ _ _
        | exact shearSpelling_stem _ _
        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; ((
                       repeat (with_reducible first
                           | assumption
                           | apply ite_stem
                           | apply withFace_none_stem
                           | apply withFace_some_stem
                           | apply tile2_stem
                           | apply tile3_stem
                           | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                 with_reducible first
                         | exact lo_stem _ _ _ _
                         | exact sa_stem _ _ _ _
                         | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                            ← String.append_assoc, String.reduceAppend]
                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                  (by decide +kernel))) | apply PrefixHead.append)))))
                         | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                 ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                       (by decide +kernel))) | apply PrefixHead.append)))))
                         | exact bridgeLab_stem _ _ _ _ _ _
                         | exact shearSpelling_stem _ _
                         | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))
        | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                ← String.append_assoc, String.reduceAppend]
                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                      (by decide +kernel))) | apply PrefixHead.append)))))
        | exact bridgeLab_stem _ _ _ _ _ _
        | exact shearSpelling_stem _ _
        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · change PrefixHead (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling i.1 i.2.1
      i.2.2)
    cases hp : i.2.2 <;> dsimp only [Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling]
    all_goals simp only [hp,parityName]
    all_goals apply modeSpell_stem
    all_goals (open Tile.Construction.Passes.Delay.Control in (
                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                     ← String.append_assoc, String.reduceAppend]
                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                           (by decide +kernel))) | apply PrefixHead.append))))

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact tailFork_stem _ _ _
                                             | with_reducible exact nextLaunch_stem _ _ _
                                             | with_reducible exact shearSpelling_stem _ _
                                             | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                         Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                         Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                         Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact tailFork_stem _ _ _
                                             | with_reducible exact nextLaunch_stem _ _ _
                                             | with_reducible exact shearSpelling_stem _ _
                                             | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                         Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                         Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                         Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact tailFork_stem _ _ _
                                             | with_reducible exact nextLaunch_stem _ _ _
                                             | with_reducible exact shearSpelling_stem _ _
                                             | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                         Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                         Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                         Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-- All physical source generators of the installed TDM component have a
literal prefix incomparable with every DELAY boundary query. -/
theorem component_head : FaceHead Tile.Construction.Passes.Tdm.PassFamily.componentFamily := by
  intro i e l h
  apply Head.of_prefix
  have hs := Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily i
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

theorem tdm_foreign (j : Fin 4) : Foreign (tdmComponent j) := by
  apply foreign_framed
  intro i e s h
  change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
        (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i))) e = some s at h
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,
      Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  refine ⟨a,j,head_separated a (component_head i _ a ha),?_⟩
  simpa only [frozen_eq_frame] using he

end Tile.Construction.Passes.Delay.DepositTdmBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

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

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys mem_stockG_ctx)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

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

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabel_relabel relabelMove)

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

theorem rot_symm_opposite (j : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e.opposite =
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e).opposite := by
  change QuarterTurn.rotateDirection _ e.opposite = (QuarterTurn.rotateDirection _ e).opposite
  exact QuarterTurn.rotateDirection_opposite _ e

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Family.InstalledTdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.InstalledTdn

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section

/-- A tagged frame-zero source tile installs in every frame once its frame image is not one of
the six deleted terminal-fork keys. The callers supply that exclusion per component
(`Tile.Construction.Family.ApexSeamF0GuideFree`). -/
theorem frame_of_plain_tagged_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : GlueLift.liftTile (FrameAction.tag0 String) t ∈
      Tile.Construction.Family.F0.taggedFamily.stock)
    (hnd : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Native.KeyParams.frameTile s t)) :
    Tile.Construction.Native.KeyParams.frameTile s t ∈ NativeStock := by
  have hb : Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Family.F0.baseFamily s).stock :=
    (Tile.Construction.Family.F0.mem_stock_baseFamily_iff s _).mpr ⟨_, ht, rfl⟩
  have hf : Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.f s)).stock := by
    change Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Family.F0.family s).stock
    exact Tile.Construction.Family.F0.base_stock_subset s hb
  have hm : Tile.Construction.Native.KeyParams.frameTile s t ∈
      Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f s,
        hf⟩
  exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _ hm hnd

end

end Tile.Construction.Family.InstalledTdn



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr endsBr_append rot rot_symm_opposite)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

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

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Family.FOrientCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.FOrientCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvStationOrient (rot rot_symm_opposite)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq)

theorem mono {R R' : String → Direction 3 → Prop} (h : ∀ L d, R L d → R' L d)
    {T : PhysicalTile 3 String} {i : Direction 3} (hT : OrientedBy R T i) : OrientedBy R' T i :=
  ⟨fun L hL => h _ _ (hT.1 L hL), fun e L hL he => h _ _ (hT.2 e L hL he)⟩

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

theorem oriented_fs {R : String → Direction 3 → Prop} (hS : Safe R) {T : PhysicalTile 3 String}
    {i : Direction 3} (hT : OrientedBy R T i) (d : Direction 3) (a : String) (h : T d = some a) :
    FrameSafe a := by
  by_cases hd : d = i
  · subst hd; exact hS _ _ (hT.1 a h)
  · exact hS _ _ (hT.2 d a h hd)

/-- **Every bond between two framed oriented tiles off the first input face is on the second
input face, and the frames agree.** -/
theorem framed {R : String → Direction 3 → Prop} (hR : Functional R) (hS : Safe R)
    {T U : PhysicalTile 3 String} {i i' : Direction 3}
    (hT : OrientedBy R T i) (hU : OrientedBy R U i') (j j' : Fin 4) (e : Direction 3) (L : String)
    (h1 : Tile.Construction.Frames.Frozen.tile j T e = some L)
        (h2 : Tile.Construction.Frames.Frozen.tile j' U e.opposite = some L)
    (he : e ≠ rot j i) : j = j' ∧ e.opposite = rot j' i' := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h1 h2
  obtain ⟨a, ha, haL⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨c, hc, hcL⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨rfl, rfl⟩ := frame_eq (oriented_fs hS hT _ a ha) (oriented_fs hS hU _ c hc)
    (haL.trans hcL.symm)
  refine ⟨rfl, ?_⟩
  rw [rot_symm_opposite] at hc
  have he' : (FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e ≠ i := by
    intro hx
    apply he
    rw [← hx]
    exact (Equiv.apply_symm_apply _ e).symm
  have hk := pair hR hT hU _ a ha hc he'
  rw [← rot_symm_opposite] at hk
  rw [← hk]
  exact (Equiv.apply_symm_apply _ e.opposite).symm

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

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Passes.Tdn.StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdn.Station (northAfter returnAfter)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN tag entsN dirG recv_in allShapesN dirG_tag_nonpriv mem_stockG_ctx stationN orderedStationN nativeStationN outerBaseMoveN bridgeTileN northBridgeMovesN returnBridgeMovesN entsN_map)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab inFace_some LL guidePieceL forkTileL MoveL)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

/-- Every labelled face of an entry other than its receiving face is `(dirG γ).opposite`. -/
theorem face_out (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) (e : Direction 3)
    (γ : GLab) (h : relabel (tag j p b) en.t e = some γ) (he : e ≠ en.ind) :
    e = (dirG γ).opposite := by
  obtain ⟨-, hface⟩ := (allShapesN p b).ent en hen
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
      · rw [hln, (recv_in j p b (allShapesN p b) n hn).2]
        exact he'
      · rw [dirG_tag_nonpriv _ _ _ _ hp]
        exact he'

theorem face_canon (j : Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) (e : Direction 3)
    (γ : GLab) (h : relabel (tag j p b) en.t e = some γ) :
        Tile.Construction.Probe.SpellFaithful3.CanonN γ = true :=
  Tile.Construction.Probe.SpellFaithful3.stockN_canon (mem_stockG_ctx j p b en hen) h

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

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel relabel_relabel inLab inFace_some)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN recv_in allShapesN)

open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem spellGM_tag (jm : Pass) (μ : Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p b : Bool) (l : LL) : spellGM jm μ (tag j p b l) = spellM jm μ p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | guide g => cases g <;> rfl
  | _ => rfl

theorem strTileM_eq (jm : Pass) (μ : Mode) (p b : Bool) (en : Ent) :
    strTileM jm μ p b en = relabel (spellGM jm μ) (relabel (tag 0 p b) en.t) := by
  rw [relabel_relabel]
  have : spellGM jm μ ∘ tag 0 p b = spellM jm μ p b := funext (spellGM_tag jm μ 0 p b)
  rw [this]
  rfl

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

theorem tdm_framed {T U : PhysicalTile 3 String} {i i' : Direction 3}
    (hT : OrientedBy RecvTdm T i) (hU : OrientedBy RecvTdm U i')
    (j j' : Fin 4) (e : Direction 3) (L : String)
    (h1 : Tile.Construction.Frames.Frozen.tile j T e = some L)
    (h2 : Tile.Construction.Frames.Frozen.tile j' U e.opposite = some L)
    (he : e ≠ Tile.Construction.Travel.TrvStationOrient.rot j i) :
    j = j' ∧ e.opposite = Tile.Construction.Travel.TrvStationOrient.rot j' i' :=
  Tile.Construction.Family.FOrientCore.framed recvTdm_functional recvTdm_safe hT hU j j' e L h1 h2
      he

end Tile.Construction.Passes.Tdm.ComponentOrient



end

-- source: Tile.Construction.Family.ProbeTailFSourceTransport
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFSourceTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (Sep HeadIn not_headIn_of_sep)

open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- Adding any suffix preserves the same separating prefix. -/
theorem SepStem.append {H : List String} {s : String} (h : SepStem H s) (t : String) :
    SepStem H (s ++ t) := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact ⟨pre, rest ++ t, hp, String.append_assoc ..⟩

/-- A separated prefix excludes the whole query class. -/
theorem SepStem.not_headIn {H : List String} {s : String} (h : SepStem H s) :
    ¬ HeadIn H s := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

end Tile.Construction.Family.ProbeTailFSourceTransport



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

-- source: Tile.Construction.Family.ProbeTailFSourceExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFSourceExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.Family.ProbeTailFSourceTransport (SepStem)

open Tile.Construction.Family.ProbeTailOwnStrings (Unframed lastChar)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- Unframed nonclosed source strings never equal a framed closed source
string, even if either normalized frame is zero. -/
theorem unframed_nonclosed_ne (s l : String) (hs : Unframed s)
    (hn : ¬ Closed s) (hl : Closed l) (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s ≠ Tile.Construction.Frames.Frozen.label k l := by
  by_cases hj : j = 0
  · subst j
    rw [Tile.Construction.Frames.Frozen.label_zero]
    by_cases hk : k = 0
    · subst k
      rw [Tile.Construction.Frames.Frozen.label_zero]
      intro he
      exact hn (by simpa only [he] using hl)
    · exact hs k hk l
  · exact Ne.symm (Tile.Construction.Family.ProbeTailOwnStrings.label_ne_of_closed hj hl hn)

/-- The mixed source invariant excludes arbitrary framed closed head queries. -/
theorem SourceOK.framed_ne {H : List String} {s : String} (hs : SourceOK H s)
    (j k : Fin 4) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    Tile.Construction.Frames.Frozen.label j s ≠ Tile.Construction.Frames.Frozen.label k l := by
  rcases hs with hs | ⟨hu, hn⟩
  · have hn := (hs.append (Tile.Construction.Frames.Frozen.suffix j)).not_headIn
    have hm : HeadIn H (Tile.Construction.Frames.Frozen.label k l) :=
      Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append hc
          (Tile.Construction.Frames.Frozen.suffix k)
    intro he
    apply hn
    change HeadIn H (Tile.Construction.Frames.Frozen.label j s)
    rw [he]
    exact hm
  · exact unframed_nonclosed_ne s l hu hn hl j k

end Tile.Construction.Family.ProbeTailFSourceExclusion



end

-- source: Tile.Construction.Passes.Tdm.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationParents

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem tdm_reader (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.reader j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.readerN b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdm.North.reader, Tile.Construction.Passes.Tdn.StructJ.readerN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile3N, tdmSpell, tdmBase,
      Tile.Construction.Passes.Tdm.North.sa] <;> rfl

theorem tdm_store (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.store j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.storeN p b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.store, Tile.Construction.Passes.Tdn.StructJ.storeN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase, Tile.Construction.Passes.Tdm.North.sa,
      Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell, Function.comp_def] <;> rfl

theorem tdm_returning (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.returning j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.returningN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Tdm.North.returning,
      Tile.Construction.Passes.Tdn.StructJ.returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq,
      true_and]
  simp only [Tile.Construction.Passes.Tdm.North.returnTile,
      Tile.Construction.Passes.Tdn.StructJ.returnTileN,
    Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N]
  congr 1
  split_ifs <;> rfl

theorem tdm_loTail (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.loTail j mu p =
      (Tile.Construction.Passes.Tdn.StructJ.loTailN p).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.loTail, Tile.Construction.Passes.Tdn.StructJ.loTailN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase] <;> rfl

theorem tdm_raw (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.rawNative j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.rawNativeN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.rawNative, Tile.Construction.Passes.Tdn.StructJ.rawNativeN,
    tdm_reader j mu p b, tdm_store j mu p b, tdm_returning j mu p b, tdm_loTail j mu p b]
  simp only [List.map_append]

theorem tdm_patch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3 Tile.Construction.Passes.Tdn.StructJ.patchLo3N
  split_ifs
  · rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace,
      Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    rfl
  · rfl

theorem tdm_withFace_bridge (j : Pass) (mu p b : Bool)
    (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) d
      (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b k o)) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (Tile.Construction.Passes.Lift.Lift1J.setFaceL t d (some (.bridge k o))) := by
  rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
  rfl

theorem tdm_nativePatch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    (let y := Tile.Construction.Passes.Tdm.North.sourceStoreY b
     let x0 := Tile.Construction.Passes.Tdm.North.storeX p
     let x1 : Int := if p then 5 else 3
     if q = pos x0 (y-1) 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
     else if q = pos x0 y 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
     else if q = pos x1 y 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
     else if q = pos x1 (y-1) 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
     else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) (nativePatchN p b q t) := by
  dsimp only [nativePatchN]
  split_ifs <;> simp only [tdm_withFace_bridge]

theorem tdm_native (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.nativeStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.nativeStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.nativeStation, tdm_raw,
    Tile.Construction.Passes.Tdn.StructJ.nativeStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  let patched :=
    if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
    else if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 3
            then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
    else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t
  have hp : patched=Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (nativePatchN p b q t) :=
    tdm_nativePatch j mu p b q t
  change
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdm.North.bridge0 j mu p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched),
              Tile.Construction.Passes.Tdm.North.bridge1 j mu p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)])=
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdn.StructJ.bridge0N p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t)),
              Tile.Construction.Passes.Tdn.StructJ.bridge1N p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b))
  simp_rw [hp,tdm_patch j mu p b q (nativePatchN p b q t)]
  by_cases h0 : q=pos (Tile.Construction.Passes.Tdm.North.storeX p)
      (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2
  · simp only [if_pos h0,List.map_cons,List.map_nil,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      Tile.Construction.Passes.Tdm.North.bridge0,Tile.Construction.Passes.Tdn.StructJ.bridge0N,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
  · by_cases h1 : q=pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3
    · simp only [if_neg h0,if_pos h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        Tile.Construction.Passes.Tdm.North.bridge1,Tile.Construction.Passes.Tdn.StructJ.bridge1N,
            Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
    · simp only [if_neg h0,if_neg h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove] <;> rfl

theorem tdm_outer (j : Pass) (mu p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mu p b
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m) =
    Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)
      (Tile.Construction.Passes.Tdn.StructJ.outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  apply Prod.ext
  · rfl
  · change
      (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) yp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) ym none) zp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 7))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) ym
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) yp none) zm
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 7))
      else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym none) zp
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 7))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp none) zm
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 7))
        else t)
    split_ifs <;> try simp only [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    all_goals rfl

theorem tdm_bridgeTile (j : Pass) (mu p b : Bool)
    (cross : Tile.Construction.Passes.Tdm.StationShear.Crossing) (k : Fin 7) :
    Tile.Construction.Passes.Tdm.StationShear.bridgeTile j mu p b cross k =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.bridgeTileN p b (asTdnCrossing cross) k) := by
  cases cross <;>
    simp only [asTdnCrossing, Tile.Construction.Passes.Tdm.StationShear.bridgeTile,
      Tile.Construction.Passes.Tdm.StationShear.crossed,
          Tile.Construction.Passes.Tdn.StructJ.bridgeTileN] <;>
    split_ifs <;>
    simp only [Tile.Construction.Passes.Tdn.StructJ.shearBridgeTileN,
      Tile.Construction.Family.F0Tdm.shearBridgeTile,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl

theorem tdm_northBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge,
      Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .north k)

theorem tdm_returnBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge,
      Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .returning k)

theorem tdm_ordered (j : Pass) (mu p b : Bool) :
    ordered j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.orderedStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [ordered, tdm_native, Tile.Construction.Passes.Tdn.StructJ.orderedStationN,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, tdm_outer]
  have hpos : (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m).1 = m.1 :=
      rfl
  rw [hpos]
  have hn : Tile.Construction.Passes.Tdn.Station.northAfter
      p=Tile.Construction.Passes.Tdm.StationShear.northAfter p := rfl
  have hr : Tile.Construction.Passes.Tdn.Station.returnAfter
      p=Tile.Construction.Passes.Tdm.StationShear.returnAfter p := rfl
  rw [hn,hr]
  split_ifs <;> simp only [tdm_northBridges j mu p b,tdm_returnBridges j mu p b,
    List.map_append,List.map_cons,List.map_nil]

theorem tdm_guide (j : Pass) (mu p b : Bool) :
    guide j mu p =
      Tile.Construction.Passes.Lift.Lift1J.guidePieceL.map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [guide, Tile.Construction.Passes.Lift.Lift1J.guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile,
    Tile.Construction.Passes.Lift.Lift1J.relabel, Tile.Construction.Passes.Lift.Lift1J.guideTileL]
  split_ifs
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · rfl

theorem tdm_fork (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
          Tile.Construction.Passes.Lift.Lift1J.forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.ForkFamily.forkTile,
    Tile.Construction.Passes.Tdm.ForkFamily.incomingDir_eq_xm,
    Tile.Construction.Passes.Tdm.North.tile3, Tile.Construction.Passes.Lift.Lift1J.relabel,
        Tile.Construction.Passes.Lift.Lift1J.forkTileL]
  split_ifs <;> rfl

/-- Exact full position-and-six-face identity with the ORIGINAL TDM order. -/
theorem actual_tdmStation_eq (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  change ordered j mu p b ++ guide j mu p ++
    [(Tile.Checker.TreeStock.pos 31 1 0,
      Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p)] = _
  rw [Tile.Construction.Passes.Tdn.StructJ.stationN, List.map_append, List.map_append,
    tdm_ordered j mu p b, tdm_guide j mu p b, tdm_fork j mu p b]
  simp [List.map_singleton, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

end Tile.Construction.Passes.Tdm.StationParents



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

-- source: Tile.Construction.Family.ProbeTailFSourceLeaves
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFSourceLeaves

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Family.ProbeTailFSourceExclusion

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- Mode-ending source labels are unframed and nonclosed, independently of
all text before the mode character. -/
theorem mode_sourceOK (H : List String) (s : String)
    (hm : lastChar s = some 'D' ∨ lastChar s = some 'T') : SourceOK H s := by
  right
  constructor
  · intro j hj l he
    have hh := congrArg lastChar he
    rw [lastChar_label hj] at hh
    rcases hm with hm | hm <;> rw [hm] at hh <;>
      fin_cases j <;> simp [digit] at hh hj
  · intro hc
    change lastChar s = some ']' at hc
    rcases hm with hm | hm <;> rw [hm] at hc <;> cases hc

end Tile.Construction.Family.ProbeTailFSourceLeaves



end

-- source: Tile.Construction.Family.ProbeTailFCombinedTransport
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFCombinedTransport

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.FrameZero.ProbeTailOwnClass (HProbe HP5)

open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads ChainCls)

open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

/-- Every PROBE label is covered by the combined query grammar. -/
theorem probe_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    HeadIn heads (Tile.Construction.Prefix.ProbeReader.labelSpell l) :=
  Tile.Construction.Family.ProbeTailOwnStrings.headIn_mono
      (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)
    (fun p hp => List.mem_append_left _ hp)

end Tile.Construction.Family.ProbeTailFCombinedTransport



end

-- source: Tile.Construction.Family.FProbeStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.OwnedCore

theorem Pre.intro {p ℓ : String} (hs : Sep p H) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

theorem Stem.lit {ℓ : String} (h : Pre ℓ) : Stem ℓ := by
  obtain ⟨p, hs, t, ht⟩ := h
  refine ⟨p, String.ofList t, hs, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem Stem.ok {ℓ : String} (h : Stem ℓ) : OK ℓ := Or.inl h

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeHeadsL
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.OwnedCore

theorem H_toList : H.map String.toList = HL := by decide +kernel

/-- Separation of a stem from the heads, read on character lists. -/
theorem sep_of_list {p : String} {a : List Char} (hp : p.toList = a) (hs : SepL a HL) :
    Sep p H := by
  intro h hh
  have hm : h.toList ∈ HL := by
    rw [← H_toList]
    exact List.mem_map_of_mem hh
  rw [hp]
  exact hs _ hm

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeDly
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

namespace FDly

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

/-- A spelling ending in the DELAY mode letter is `OK`. -/
theorem mode_ok (x : String) (μ : Mode) :
    OK (x ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  apply Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK H
  cases μ
  · exact Or.inl (by
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)
  · exact Or.inr (by
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)

end FDly

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FProbe

namespace FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- A TDM mode-suffixed spelling is `OK`. -/
theorem mode_ok (μ : Mode) (a : String) : OK (modeSpell μ a) := by
  apply Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK H
  cases μ
  · exact Or.inl (by
      unfold modeSpell
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)
  · exact Or.inr (by
      unfold modeSpell
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)

theorem localLab_ok (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String) : OK (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  mode_ok _ _

theorem transitionLab_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool) (family : String)
    (fields : List String) : OK (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family
        fields) :=
  mode_ok _ _

theorem lo_ok (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    OK (Tile.Construction.Passes.Tdm.North.lo j μ p k) := mode_ok _ _

theorem sa_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    OK (Tile.Construction.Passes.Tdm.North.sa j μ p b) := mode_ok _ _

theorem bridgeLab_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : OK (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n o) :=
        mode_ok _ _

theorem shearSpelling_ok (c : String) (k : Nat) :
    OK (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  apply Stem.ok
  repeat (first
    | exact Stem.lit (by (open Tile.Construction.Family.OwnedCore in (
                             exact Tile.Construction.Family.FProbe.Pre.intro
                                 (Tile.Construction.Family.FProbe.sep_of_list rfl (by decide +kernel))
                                 (List.prefix_refl _))))
    | apply Stem.append)

theorem routeLabel_ok (j : Pass) (μ : Mode) (family : String) (fields : List String) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j μ family fields) := mode_ok _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (tailEdge j μ p i) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailFork_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (tailFork j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerStart_ok (j : Pass) (μ : Mode) (p : Parity) (f : Bool) :
    OK (lowerStart j μ p f) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerEdge_ok (j : Pass) (μ : Mode) (p : Parity) (f : Bool) (i : Nat) :
    OK (lowerEdge j μ p f i) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westIn_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (westIn j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (westEdge j μ p i) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westArrive_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (westArrive j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem upperStart_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (upperStart j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem headEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (headEdge j μ p i) := routeLabel_ok _ _ _ _

theorem resetStart_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := mode_ok _ _

theorem resetStartFork_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j μ p) := mode_ok _ _

/-- The next TDM pass launch is mode-suffixed; the final DELAY launch ends with the DELAY mode
letter. -/
theorem nextLaunch_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_ok _ _ _ _
  · exact FDly.mode_ok _ _

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : OK g₁) (h₂ : OK g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : OK g₁) (h₂ : OK g₂) (h₃ : OK g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : OK g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_ok _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, OK (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : OK incoming) (hedge : ∀ n, OK (edge n)) (hg : OK g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α →
    List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_ok _ _ _ _
                                                                                     | exact sa_ok _ _ _ _
                                                                                     | exact localLab_ok _ _ _ _ _
                                                                                     | exact transitionLab_ok _ _ _ _ _ _
                                                                                     | exact bridgeLab_ok _ _ _ _ _ _
                                                                                     | exact shearSpelling_ok _ _
                                                                                     | exact mode_ok _ _)))))))))

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_ok _ _ _ _
                                                                                       | exact sa_ok _ _ _ _
                                                                                       | exact localLab_ok _ _ _ _ _
                                                                                       | exact transitionLab_ok _ _ _ _ _ _
                                                                                       | exact bridgeLab_ok _ _ _ _ _ _
                                                                                       | exact shearSpelling_ok _ _
                                                                                       | exact mode_ok _ _)))))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ((
          repeat (with_reducible first
              | exact MovesStem.nil
              | apply MovesStem.cons
              | apply MovesStem.append
              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                     repeat (with_reducible first
                         | assumption
                         | apply ite_stem
                         | apply withFace_none_stem
                         | apply withFace_some_stem
                         | apply tile2_stem
                         | apply tile3_stem
                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                               with_reducible first
                       | exact lo_ok _ _ _ _
                       | exact sa_ok _ _ _ _
                       | exact localLab_ok _ _ _ _ _
                       | exact transitionLab_ok _ _ _ _ _ _
                       | exact bridgeLab_ok _ _ _ _ _ _
                       | exact shearSpelling_ok _ _
                       | exact mode_ok _ _)))))))))
    · dsimp only; ((
                      repeat (with_reducible first
                          | assumption
                          | apply ite_stem
                          | apply withFace_none_stem
                          | apply withFace_some_stem
                          | apply tile2_stem
                          | apply tile3_stem
                          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                with_reducible first
                        | exact lo_ok _ _ _ _
                        | exact sa_ok _ _ _ _
                        | exact localLab_ok _ _ _ _ _
                        | exact transitionLab_ok _ _ _ _ _ _
                        | exact bridgeLab_ok _ _ _ _ _ _
                        | exact shearSpelling_ok _ _
                        | exact mode_ok _ _)))))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_ok _ _ _ _
                                                                                       | exact sa_ok _ _ _ _
                                                                                       | exact localLab_ok _ _ _ _ _
                                                                                       | exact transitionLab_ok _ _ _ _ _ _
                                                                                       | exact bridgeLab_ok _ _ _ _ _ _
                                                                                       | exact shearSpelling_ok _ _
                                                                                       | exact mode_ok _ _)))))))))

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · ((
        with_reducible first
            | exact lo_ok _ _ _ _
            | exact sa_ok _ _ _ _
            | exact localLab_ok _ _ _ _ _
            | exact transitionLab_ok _ _ _ _ _ _
            | exact bridgeLab_ok _ _ _ _ _ _
            | exact shearSpelling_ok _ _
            | exact mode_ok _ _))
  · split <;> ((
                  with_reducible first
                      | exact lo_ok _ _ _ _
                      | exact sa_ok _ _ _ _
                      | exact localLab_ok _ _ _ _ _
                      | exact transitionLab_ok _ _ _ _ _ _
                      | exact bridgeLab_ok _ _ _ _ _ _
                      | exact shearSpelling_ok _ _
                      | exact mode_ok _ _))

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_ok _ _ _ _
                                                                                     | exact sa_ok _ _ _ _
                                                                                     | exact localLab_ok _ _ _ _ _
                                                                                     | exact transitionLab_ok _ _ _ _ _ _
                                                                                     | exact bridgeLab_ok _ _ _ _ _ _
                                                                                     | exact shearSpelling_ok _ _
                                                                                     | exact mode_ok _ _)))))))))

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_ok _ _ _ _
        | exact sa_ok _ _ _ _
        | exact localLab_ok _ _ _ _ _
        | exact transitionLab_ok _ _ _ _ _ _
        | exact bridgeLab_ok _ _ _ _ _ _
        | exact shearSpelling_ok _ _
        | exact mode_ok _ _)))))

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_ok _ _ _ _ _ _) (bridgeLab_ok _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_ok _ _ _ _ _ _) (bridgeLab_ok _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; ((
                       repeat (with_reducible first
                           | assumption
                           | apply ite_stem
                           | apply withFace_none_stem
                           | apply withFace_some_stem
                           | apply tile2_stem
                           | apply tile3_stem
                           | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                 with_reducible first
                         | exact lo_ok _ _ _ _
                         | exact sa_ok _ _ _ _
                         | exact localLab_ok _ _ _ _ _
                         | exact transitionLab_ok _ _ _ _ _ _
                         | exact bridgeLab_ok _ _ _ _ _ _
                         | exact shearSpelling_ok _ _
                         | exact mode_ok _ _)))))))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_ok _ _ _ _
        | exact sa_ok _ _ _ _
        | exact localLab_ok _ _ _ _ _
        | exact transitionLab_ok _ _ _ _ _ _
        | exact bridgeLab_ok _ _ _ _ _ _
        | exact shearSpelling_ok _ _
        | exact mode_ok _ _)))))

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => mode_ok _ _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact mode_ok _ _
  · exact lo_ok _ _ _ _
  · exact resetStartFork_ok _ _ _

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_ok _ _ _
                                             | exact nextLaunch_ok _ _ _
                                             | exact shearSpelling_ok _ _
                                             | exact tailEdge_ok _ _ _ _
                                             | exact tailFork_ok _ _ _
                                             | exact lowerStart_ok _ _ _ _
                                             | exact lowerEdge_ok _ _ _ _ _
                                             | exact westIn_ok _ _ _
                                             | exact westEdge_ok _ _ _ _
                                             | exact westArrive_ok _ _ _
                                             | exact upperStart_ok _ _ _
                                             | exact headEdge_ok _ _ _ _))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_ok _ _ _
                                             | exact nextLaunch_ok _ _ _
                                             | exact shearSpelling_ok _ _
                                             | exact tailEdge_ok _ _ _ _
                                             | exact tailFork_ok _ _ _
                                             | exact lowerStart_ok _ _ _ _
                                             | exact lowerEdge_ok _ _ _ _ _
                                             | exact westIn_ok _ _ _
                                             | exact westEdge_ok _ _ _ _
                                             | exact westArrive_ok _ _ _
                                             | exact upperStart_ok _ _ _
                                             | exact headEdge_ok _ _ _ _))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_ok _ _ _
                                             | exact nextLaunch_ok _ _ _
                                             | exact shearSpelling_ok _ _
                                             | exact tailEdge_ok _ _ _ _
                                             | exact tailFork_ok _ _ _
                                             | exact lowerStart_ok _ _ _ _
                                             | exact lowerEdge_ok _ _ _ _ _
                                             | exact westIn_ok _ _ _
                                             | exact westEdge_ok _ _ _ _
                                             | exact westArrive_ok _ _ _
                                             | exact upperStart_ok _ _ _
                                             | exact headEdge_ok _ _ _ _))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_ok _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
theorem tdm_source_exclusion_aux :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => OK ℓ) := by
  intro i e l h
  have hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

end FTdm

/-- **TDM source exclusion.** Every face label of every tile of the TDM component meets the
combined PROBE/reset/CHAIN source grammar `SourceOK heads`. -/
theorem tdm_source_exclusion :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ s => Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
          Tile.Construction.Family.ProbeTailFCombinedTransport.heads s) :=
  FTdm.tdm_source_exclusion_aux

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Intake.DeliveryPrefixStock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixStock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId)

open Tile.Construction.Intake.DeliveryLinks (Move)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem native_mem_star_of_queryfree (F : Tile.Construction.Family.Family String)
    (t : PhysicalTile 3 String)
    (hnative : t ∈ Tile.Construction.Platform.TileNumbering.platform.tileSet) (ht : t ∈ F.stock)
    (hq : ∀ (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) (j : Fin 4)
        (e : Direction 3),
      F.fibre e (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q
          j)) = ∅) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star t hnative
  intro he
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx t
      he
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hq (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf)

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin)

/-- Source-order insertion of the two station bridges preserves membership
in the structural TDM component. -/
theorem tdmStation_src_mem (pass : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move) (hm : m ∈
        Tile.Construction.Passes.Out.OutgoingSource.tdmStation pass mode p b) :
    m.2 ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock := by
  have base_mem (v : Tile.Construction.Passes.Tdm.North.Move)
      (hv : v ∈ Tile.Construction.Passes.Tdm.North.nativeStation pass mode p b) :
      (Tile.Construction.Passes.Tdm.StationShear.outerBaseMove pass mode p b v).2 ∈
        Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock := by
    apply Tile.Construction.Passes.Tdm.PassFamily.station_mem_component
    rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    have hmove : Tile.Construction.Passes.Tdm.StationShear.outerBaseMove pass mode p b v ∈
        Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves pass mode p b :=
            List.mem_map_of_mem hv
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmove
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨⟨((pass,mode,p),b),i⟩,congrArg Prod.snd hi⟩
  have bridge_mem (c : Tile.Construction.Passes.Tdm.StationShear.Crossing) (k : Fin 7) :
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile pass mode p b c k ∈
        Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock := by
    apply Tile.Construction.Passes.Tdm.PassFamily.station_mem_component
    rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_right
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨(((pass,mode,p),b),c,k),rfl⟩
  unfold Tile.Construction.Passes.Out.OutgoingSource.tdmStation at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hm
      dsimp only at hm
      split_ifs at hm with hN hR
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hm
          exact bridge_mem .north k
        · have he := List.mem_singleton.mp hm
          subst m
          exact base_mem v hv
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hm
          exact bridge_mem .returning k
        · have he := List.mem_singleton.mp hm
          subst m
          exact base_mem v hv
      · have he := List.mem_singleton.mp hm
        subst m
        exact base_mem v hv
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      apply Tile.Construction.Passes.Tdm.PassFamily.guide_mem_component
      exact Tile.Construction.Family.Family.mem_stock.mpr ⟨((pass,mode,p),i),rfl⟩
  · have he := List.mem_singleton.mp hm
    subst m
    apply Tile.Construction.Passes.Tdm.PassFamily.fork_mem_component
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨(pass,mode,p),rfl⟩

theorem race_guide_is_probe (p : Bool) :
    Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p =
      Tile.Construction.Prefix.ProbeReader.labelSpell (.guide p (.done true) .fork) := by
  cases p <;> decide

/-- The existing source grammar excludes the exact deleted RACE guide,
including different physical frames. -/
theorem tdm_component_guide_free {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    ∀ e l, t e = some l → Tile.Construction.Family.ApexSeamF0GuideFree.GuideFree l := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  intro e l hl s j p
  have hs := Tile.Construction.Family.FProbe.tdm_source_exclusion i e l hl
  have hc : Tile.Construction.Prefix.EvenSourceLabels.Closed
      (Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p) :=
    Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel_last p
  have hh : Tile.Construction.Family.OwnedCore.HeadIn
      Tile.Construction.Family.ProbeTailFCombinedTransport.heads
      (Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p) := by
    rw [race_guide_is_probe]
    exact Tile.Construction.Family.ProbeTailFCombinedTransport.probe_head
        (.guide p (.done true) .fork)
  exact hs.framed_ne s j _ hc hh

/-- Both inventory repairs preserve the actual framed TDM component. -/
theorem tdm_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.plainTile turn t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent
      turn)
  · apply Tile.Construction.Family.InstalledTdn.frame_of_plain_tagged_mem
    · rw [Tile.Construction.Family.F0.tagged_stock]
      apply Finset.mem_union_left
      apply (Tile.Construction.Family.F0Four.mem_stock_iff _).mpr
      exact Or.inr (Or.inr (Or.inr
        ((Tile.Construction.Family.F0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t,ht,rfl⟩)))
    · exact Tile.Construction.Family.ApexSeamF0GuideFree.frameTile_not_delete6 turn t
        (tdm_component_guide_free ht)
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent turn) i
  · exact (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdm_foreign turn).1

end

end Tile.Construction.Intake.DeliveryPrefixStock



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

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN allShapesN recv_in)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE)

theorem role_actual (r : Tile.Construction.Passes.Tdm.RouteShear.ShearedRole) :
    ∃ en ∈ actualE, en.t = roleTileL r := by
  have role := Tile.Construction.Passes.Tdm.RouteOrder.shearedRole_mem_two r
  rw [Tile.Construction.Passes.Tdn.RouteJ.shearedRoleOrder_blocks 1] at role
  obtain ⟨hT,hLo,hW,hH⟩ := Tile.Construction.Passes.Tdn.RouteJ.blocks_roles
  have key (L : List Tile.Construction.Passes.Tdm.RouteShear.ShearedRole) (E : List EntR)
      (tiles : E.map EntR.t = L.map roleTileL)
      (sub : ∀ x ∈ E, x ∈ actualE) (member : r ∈ L) :
      ∃ en ∈ actualE, en.t = roleTileL r := by
    have mapped : roleTileL r ∈ E.map EntR.t := tiles ▸ List.mem_map_of_mem member
    obtain ⟨en,hen,equal⟩ := List.mem_map.mp mapped
    exact ⟨en,sub en hen,equal⟩
  have t : ∀ x ∈ eT, x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have lt : ∀ x ∈ eLo true, x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have lf : ∀ x ∈ eLo false, x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]
    exact Or.inl (Or.inl (Or.inr hx))
  have w : ∀ x ∈ eW, x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]
    exact Or.inl (Or.inr hx)
  have h : ∀ x ∈ eH, x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]
    exact Or.inr hx
  simp only [List.replicate_one,List.flatten_singleton,List.mem_append] at role
  rcases role with ((((hr | hr) | hr) | (hr | hr)) | hr)
  · exact key _ _ hT t hr
  · exact key _ _ (hLo true) lt hr
  · exact key _ _ hW w hr
  · exact key _ _ (hLo false) lf hr
  · exact key _ _ hW w hr
  · exact key _ _ hH h hr

theorem route_actual (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) :
    ∃ j mu p en, en ∈ actualE ∧ t = Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p en := by
  obtain ⟨⟨⟨j,mu,p⟩,r⟩,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨en,hen,equal⟩ := role_actual r
  refine ⟨j,mu,p,en,hen,?_⟩
  change Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile j mu p r = _
  rw [← Tile.Construction.Passes.Tdm.RouteRef.roleTileL_spellM,
      Tile.Construction.Passes.Tdm.RouteRef.rTileM,equal]

open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG Shp)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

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

theorem component_old (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f t ∈
        Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
  rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
  apply Finset.mem_union_left
  apply (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory)).mpr
  refine ⟨Tile.Construction.Labels.Inventory.Fam.f f,?_⟩
  change Tile.Construction.Frames.Frozen.tile f t ∈ (Tile.Construction.Family.F0.family f).stock
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock]
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  change Tile.Construction.Frames.Frozen.tile f t ∈
    (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
        (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) f).lift
          Tile.Construction.Family.F0TaggedCore.render).stock
  rw [plain_component_stock]
  exact Finset.mem_image_of_mem _ ht

end NativeReceiver

namespace SourceRoute

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Passes.Tdn.StructJ (entsN allShapesN)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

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

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

namespace ActualInput

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR setFaceR)

open Tile.Construction.Passes.Tdn.RouteJ (shiftedT crossedGlueT bridgeTileT bridgeMovesT beforeBridgeT afterBridgeT shearGoT shearMovesT)

open Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain (GoodLabel TileGood YNoLaunch AllGood RawGood)

end ActualInput

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingPassWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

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

theorem actual_all (en : EntR) (hen : en ∈ actualE) : en∈allE :=
  List.mem_append_left [Tile.Construction.Passes.Tdn.RouteJ.luE] hen

theorem route_actual (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) :
    ∃ j mu p en, en ∈ actualE ∧
      t = Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p en :=
  Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.route_actual t ht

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

open Tile.Construction.Passes.Lift.Lift1J (Ent inLab inFace_some)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN allShapesN)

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

open Tile.Construction.Prefix.Source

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

-- source: Tile.Construction.Orientation.Tdm
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Tdm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

open Tile.Construction.Orientation.Projection (positive_faces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_face (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f d) =
      (T d).map (Tile.Construction.Frames.Frozen.label f) := by
  change Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val) d) = _
  rw [Tile.Construction.Frames.Frozen.tile_apply, Equiv.symm_apply_apply]

theorem frozen_isSome (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    (Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f
        d)).isSome = (T d).isSome := by
  rw [frozen_face, Option.isSome_map]

theorem rot_opp (f : Fin 4) : ∀ d : Direction 3,
    (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f d.opposite := by
  fin_cases f <;> apply Tile.Checker.TreeStock.Stock.dir_cases <;> decide

theorem rot_zm (f : Fin 4) : Tile.Construction.Travel.TrvStationOrient.rot f zm = zm := by
  fin_cases f <;> rfl

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f j mu p b en hen _ => by
      change
          (Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM
          j mu p b en)
        (Tile.Construction.Travel.TrvStationOrient.rot f en.ind)).isSome = true
      rw [frozen_isSome]
      exact Tile.Construction.Passes.Tdm.LabelDir.in_some j mu p b en hen
  | .route f j mu p en hen _ => by
      change (Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j
          mu p en)
        (Tile.Construction.Travel.TrvStationOrient.rot f en.ind)).isSome = true
      rw [frozen_isSome]
      exact Tile.Construction.Passes.Tdm.RouteRef.in_some j mu p en
        (Tile.Construction.Passes.Tdm.RouteRegistration.actual_all en hen)

theorem component_mem_star (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    Tile.Construction.Frames.Frozen.tile f t ∈ starInventory.stock := by
  simpa only [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq] using
    Tile.Construction.Intake.DeliveryPrefixStock.tdm_mem_star f t ht

/-- Every original component tile, in every frame, has a source and its actual orientation. -/
theorem component_source (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    ∃ (s : Src) (i : Direction 3),
      tileRaw s = Tile.Construction.Frames.Frozen.tile f t ∧
      input s = Tile.Construction.Travel.TrvStationOrient.rot f i ∧
      Tile.Construction.Family.FOrientCore.OrientedBy
          Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm t i := by
  have hs := component_mem_star f t ht
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hstation | hguide) | hfork) | hroute
  · obtain ⟨j, mu, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inl hstation)
    exact ⟨.station f j mu p b en hen hs, en.ind, rfl, rfl,
      Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
        (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j mu p b en hen)⟩
  · obtain ⟨j, mu, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inr (Or.inl hguide))
    exact ⟨.station f j mu p b en hen hs, en.ind, rfl, rfl,
      Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
        (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j mu p b en hen)⟩
  · obtain ⟨j, mu, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inr (Or.inr hfork))
    exact ⟨.station f j mu p b en hen hs, en.ind, rfl, rfl,
      Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
        (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j mu p b en hen)⟩
  · obtain ⟨j, mu, p, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.RouteRegistration.route_actual t hroute
    exact ⟨.route f j mu p en hen hs, en.ind, rfl, rfl,
      Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr h)
        (Tile.Construction.Passes.Tdm.RouteRef.route_oriented j mu p en
          (Tile.Construction.Passes.Tdm.RouteRegistration.actual_all en hen))⟩

namespace StationOwner

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab inFace_some)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN allShapesN recv_in)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end StationOwner

theorem station_parent_spell (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mu p b =
      Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b := by
  funext l
  induction l with
  | shear l n ih =>
      simp only [Tile.Construction.Passes.Tdm.StationParents.tdmSpell,
          Tile.Construction.Passes.Tdm.StationRef.spellM, ih]
  | _ => rfl

theorem station_component (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b) :
    Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock := by
  apply Tile.Construction.Intake.DeliveryPrefixStock.tdmStation_src_mem j mu p b
    (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,
        Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en)
  rw [Tile.Construction.Passes.Tdm.StationParents.actual_tdmStation_eq, station_parent_spell]
  have entry : (Tile.Construction.Passes.Out.BtermLiftJ.P en.c, en.t) ∈
      Tile.Construction.Passes.Tdn.StructJ.stationN p b := by
    rw [← Tile.Construction.Passes.Tdn.StructJ.entsN_map]
    exact List.mem_map_of_mem hen
  exact List.mem_map_of_mem entry

/-- Every station, bridge, guide and fork contact closes inside TDM. -/
theorem station_case (f : Fin 4) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu p b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM
        j mu p b en) ∈
      starInventory.stock) : Case (.station f j mu p b en hen hmem) := by
  intro u e hu hpos
  by_cases hi : e = input (.station f j mu p b en hen hmem)
  · exact Or.inl hi
  obtain ⟨d, rfl⟩ : ∃ d, Tile.Construction.Travel.TrvStationOrient.rot f d = e :=
    ⟨(Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow f.val)).symm
        e, Equiv.apply_symm_apply _ _⟩
  have hdi : d ≠ en.ind := by
    intro hd
    apply hi
    rw [hd]
    rfl
  obtain ⟨L, hX, hY⟩ := positive_faces
    (Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p
        b en)) u
    (Tile.Construction.Travel.TrvStationOrient.rot f d) hpos
  have hSource := hX
  rw [frozen_face] at hX
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hX
  rw [Tile.Construction.Passes.Tdm.LabelDir.strTileM_eq] at ha
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp ha
  have hcanon := Tile.Construction.Passes.Tdn.StationOrient.face_canon 0 p b en hen d g hg
  have hout := Tile.Construction.Passes.Tdn.StationOrient.face_out 0 p b en hen d g hg hdi
  have query : u (Tile.Construction.Travel.TrvStationOrient.rot f
      (Tile.Construction.Passes.Tdn.StructJ.dirG g)) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdm.LabelDir.spellGM j
          mu g)) := by
    simpa only [rot_opp, hout, Direction.opposite_opposite] using hY
  have hold := Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.component_old
    (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en)
    (station_component j mu p b en hen) f
  obtain ⟨f', t, ht, rfl⟩ := StationOwner.star_component u hu j mu g hcanon f
    (Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p
        b en)) hold
    (Tile.Construction.Travel.TrvStationOrient.rot f d) hSource query
  obtain ⟨s, i, hs, hsi, horiented⟩ := component_source f' t ht
  have hinput := (Tile.Construction.Passes.Tdm.ComponentOrient.tdm_framed
    (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
      (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j mu p b en hen))
    horiented f f' (Tile.Construction.Travel.TrvStationOrient.rot f d)
    (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdm.LabelDir.spellGM j mu g))
    hSource hY hi).2
  exact Or.inr (Or.inl ⟨s, hs, hinput.trans hsi.symm⟩)

theorem route_all_iff (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) :
    en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE ↔
      en ∈ Tile.Construction.Passes.Tdm.RouteRegistration.actualE ∨ en =
          Tile.Construction.Passes.Tdn.RouteJ.luE := by
  simp only [Tile.Construction.Passes.Tdn.RouteJ.allE,
      Tile.Construction.Passes.Tdm.RouteRegistration.actualE,
    List.mem_append, List.mem_singleton]

theorem first_station_entry (p b : Bool) :
    ∃ en : Tile.Construction.Passes.Lift.Lift1J.Ent, en ∈
        Tile.Construction.Passes.Tdn.StructJ.entsN p b ∧
      en.ind = zm ∧ en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu := by
  obtain ⟨en, hh, hc, ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  have member : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b := by
    have hhead := hh
    rw [List.head?_eq_getElem?] at hhead
    obtain ⟨bound, chosen⟩ := List.getElem?_eq_some_iff.mp hhead
    exact chosen ▸ List.getElem_mem bound
  refine ⟨en, member, ?_, ht⟩
  cases station : Tile.Construction.Passes.Tdn.StructJ.stationN p b with
  | nil => simp [Tile.Construction.Passes.Tdn.StructJ.entsN, station,
              Tile.Construction.Passes.Lift.Lift1J.annotate] at hh
  | cons m rest =>
    simp only [Tile.Construction.Passes.Tdn.StructJ.entsN, station,
        Tile.Construction.Passes.Lift.Lift1J.annotate,
      List.head?_cons, Option.some.injEq] at hh
    subst en
    change Tile.Construction.Passes.Lift.Lift1J.dirTo (Tile.Construction.Passes.Lift.Lift1J.P3 m.1)
        Tile.Construction.Passes.Lift.Lift1J.parentC = zm
    change Tile.Construction.Passes.Lift.Lift1J.P3 m.1 = (-1, 1, 1) at hc
    rw [hc]
    rfl

theorem first_station_receiver
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
        (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (member : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b) (hin : en.ind = zm)
    (entry : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en zm =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3))
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdm.North.lo j mu p 3))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.StationRef.strTileM j
        mu p b en) := by
  have atInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind =
      some (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) := by
    change (en.t en.ind).map (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b) = _
    rw [Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).ent en member).1]
    rfl
  have oldInput : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en en.ind =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by
    rw [hin]
    exact entry
  have query : Tile.Construction.Passes.Tdm.LabelDir.spellGM j mu
      (Tile.Construction.Passes.Tdn.StructJ.tag 0 p b (Tile.Construction.Passes.Lift.Lift1J.inLab
          en)) = Tile.Construction.Passes.Tdm.North.lo j mu p 3 := by
    rw [Tile.Construction.Passes.Tdm.LabelDir.spellGM_tag]
    exact Option.some.inj (atInput.symm.trans oldInput)
  have direction : Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm := by
    rw [hin, rot_zm]
  apply Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.star_station
    u hu j mu p b en member f
  rw [direction, query]
  exact face

theorem boundary_lo3_frame (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (state : Tile.Construction.Passes.Delay.Control.DState)
    (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.north mu (.lo p state 3))
        f =
      Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
          (.lo p state 3)) := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.FrameAction.standard_rotLabel,
    Tile.Construction.Family.F0DelayTagged.taggedSpell]
  change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4) + f) = _
  rw [zero_add]
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ f

theorem route_case (f : Fin 4) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈
        Tile.Construction.Passes.Tdm.RouteRegistration.actualE)
    (hmem : Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j
        mu p en) ∈
      starInventory.stock) : Case (.route f j mu p en hen hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ : ∃ d, Tile.Construction.Travel.TrvStationOrient.rot f d = e :=
    ⟨(Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow f.val)).symm
        e, Equiv.apply_symm_apply _ _⟩
  by_cases hdi : d = en.ind
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ := positive_faces
    (Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p
        en)) u
    (Tile.Construction.Travel.TrvStationOrient.rot f d) hpos
  rw [frozen_face] at hX
  obtain ⟨a, ha, hLa⟩ := Option.map_eq_some_iff.mp hX
  rw [rot_opp, ← hLa] at hY
  have ha' : (en.t d).map (Tile.Construction.Passes.Tdm.RouteRef.spellTM j mu p) = some a := ha
  rcases (Tile.Construction.Passes.Tdn.RouteJ.faces_all en
    (Tile.Construction.Passes.Tdm.RouteRegistration.actual_all en hen)).2 d with
    hnone | hdind | ⟨n, hn, hdir, hlab⟩
  · rw [hnone] at ha'
    cases ha'
  · exact absurd hdind hdi
  · have han : a = Tile.Construction.Passes.Tdm.RouteRef.spellTM j mu p
      (Tile.Construction.Passes.Tdn.RouteJ.inLabR n) := by
      rw [hlab] at ha'
      exact (Option.some.inj ha').symm
    rw [hdir, Direction.opposite_opposite, han] at hY
    rcases (route_all_iff n).mp hn with hnA | hnL
    · have htile := Tile.Construction.Passes.Tdm.RouteRegistration.star_route n hnA j mu p f u hu hY
      have hmemA : Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Passes.Tdm.RouteRef.rTileM j mu p n) ∈
          starInventory.stock := by
        rw [← htile]
        exact hu
      refine Or.inr (Or.inl ⟨.route f j mu p n hnA hmemA, ?_, ?_⟩)
      · show Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM j
          mu p n) = u
        exact htile.symm
      · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
          Tile.Construction.Travel.TrvStationOrient.rot f n.ind
        rw [rot_opp, hdir, Direction.opposite_opposite]
    · have hind : n.ind = zm := by rw [hnL]; rfl
      have hinl : Tile.Construction.Passes.Tdn.RouteJ.inLabR n =
          Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch := by
        rw [hnL]
        rfl
      rw [hind, rot_zm, hinl] at hY
      change u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mu p)) at hY
      by_cases hj : j.val < 2
      · rw [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch, dif_pos hj] at hY
        let j' : Tile.Construction.Passes.Tdm.Core.Pass := ⟨j.val + 1, Nat.succ_lt_succ hj⟩
        obtain ⟨enLU, henLU, hindLU, htileLU⟩ := first_station_entry (!p) false
        have entry : Tile.Construction.Passes.Tdm.StationRef.strTileM j' mu (!p) false enLU zm =
            some (Tile.Construction.Passes.Tdm.North.lo j' mu (!p) 3) := by
          change (enLU.t zm).map (Tile.Construction.Passes.Tdm.StationRef.spellM j' mu (!p) false) =
              _
          rw [htileLU]
          rfl
        have htile := first_station_receiver j' mu (!p) false enLU henLU
          hindLU entry f u hu hY
        have hmemLU : Tile.Construction.Frames.Frozen.tile f
            (Tile.Construction.Passes.Tdm.StationRef.strTileM j' mu (!p) false enLU) ∈
                starInventory.stock := by
          rw [← htile]
          exact hu
        refine Or.inr (Or.inl ⟨.station f j' mu (!p) false enLU henLU hmemLU, ?_, ?_⟩)
        · show Tile.Construction.Frames.Frozen.tile f
            (Tile.Construction.Passes.Tdm.StationRef.strTileM j' mu (!p) false enLU) = u
          exact htile.symm
        · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
            Tile.Construction.Travel.TrvStationOrient.rot f enLU.ind
          rw [rot_opp, hdir, Direction.opposite_opposite, hind, hindLU]
      · rw [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch, dif_neg hj] at hY
        have member : u ∈ starInventory.fibre zm
            (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
              (.north (Tile.Construction.Passes.Tdm.RouteFamily.delayMode mu)
                (.lo (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p))
                  Tile.Construction.Passes.Delay.Control.initial 3)) f)) := by
          apply Tile.Construction.Family.Inventory.mem_fibre.mpr
          refine ⟨hu, ?_⟩
          rw [boundary_lo3_frame]
          exact hY
        rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre] at member
        refine Or.inr (Or.inr (Or.inl ⟨f,
          Tile.Construction.Passes.Tdm.RouteFamily.delayMode mu,
          Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p),
          Finset.mem_singleton.mp member, ?_⟩))
        rw [rot_opp, hdir, Direction.opposite_opposite, hind, rot_zm]

theorem case_proof : ∀ s : Src, Case s
  | .station f j mu p b en hen hmem =>
      station_case f j mu p b en hen hmem
  | .route f j mu p en hen hmem =>
      route_case f j mu p en hen hmem

end Tile.Construction.Orientation.Tdm



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Tdm in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock) in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab) in
open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN) in
open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP) in
open Tile.Construction.Passes.Tdm.StationRef (strTileM) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN) in
open Tile.Construction.Passes.Tdm.SpellInj (castP) in
theorem solution :
    ∀ s : Src, Case s :=
  @Tile.Construction.Orientation.Tdm.case_proof
end
