-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.CrossConsistent.repaired_new_slices
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:01:23.900994+00:00
-- url     : https://prove2.me/submissions/ec07ade3-d6aa-469a-9ec5-4d57e6b59034

import Definitions.hex_ff.hex_2d.Def_Tile_Construction_Passes_Delay_CrossConsistent
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

/-- Axis interpolation keeps the first coordinate between its endpoints. -/
theorem axisSegment_x_between (a b q : Pt) (hq : q ∈ axisSegment a b) :
    min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 := by
  by_cases hx0 : b.1 - a.1 = 0
  · have hab : a.1 = b.1 := by omega
    by_cases hy0 : b.2.1 - a.2.1 = 0
    · have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
          (a.1, a.2.1,
            a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * ((i + 1 : Nat) : Int))) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1,
            a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
  · by_cases hp : 0 < b.1 - a.1
    · have hablt : a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
          (a.1 + ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn : i < (b.1 - a.1).natAbs := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
      omega
    · have hneg : b.1 - a.1 < 0 := by omega
      have hablt : ¬a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun (i : Nat) =>
          (a.1 + (-1 + -(i : Int)), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [show b.1 - a.1 = -(a.1 - b.1) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)] at hn'
      omega

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

end Tile.Construction.Passes.Fan.Station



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

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

/-- Axis interpolation also stays between the endpoint y coordinates.
When x changes, y is constant; otherwise exchange x and y and reuse the
source interpolation theorem. -/
theorem axisSegment_y_between (a b q : Pt)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
    min a.2.1 b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ max a.2.1 b.2.1 := by
  by_cases hx : b.1-a.1 = 0
  · have hswap : (Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b).map swapXY =
        Tile.Construction.Passes.Fan.StructuralGuide.axisSegment (swapXY a) (swapXY b) := by
      simp [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,swapXY,hx,List.map_map,
          Function.comp_def]
      split_ifs <;> simp [List.map_map,Function.comp_def,swapXY]
    have hm := List.mem_map_of_mem (f := swapXY) hq
    rw [hswap] at hm
    exact Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between _ _ _ hm
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),
          a.2.1,a.2.2)) := by
      simpa [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨min_le_left _ _,le_max_left _ _⟩

/-- The actual controller supplies both the coordinate offset bounds and
the exceptional first/final conditions needed by stage geometry. -/
theorem keyOf_deposit_conditions (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
    (first = true → depositOffset ph = 17) ∧
    (final = true → bit = true ∧ first = false) := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hh : n.val = ph ∧ held = bit ∧ f = first ∧ (!seen) = final := by
        simpa only [DKey.deposit.injEq] using heq
      rcases hh with ⟨hph,hbit,hfirst,hfinal⟩
      subst ph; subst bit; subst first; subst final
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      have hb := depositOffset_bounds n hv.1
      refine ⟨hb.1,hb.2,?_,?_⟩
      · intro hf
        have hn : n.val = 0 := by simpa [hf] using hv.2
        simp [depositOffset,hn]
      · intro hfinal
        cases f <;> cases held <;> cases seen <;> simp_all

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.PrefixGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (cleanAfter cleanCorners)

theorem natAbs_nonpos (z : Int) (hz : z ≤ 0) :
    (z.natAbs : Int) = -z := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]

/-- A signed unit-step index lies in its source-open integer interval. -/
theorem step_mem (a b : Int) (i : Nat) (hi : i < (b-a).natAbs) :
    InSegment a b (a + (if 0 < b-a then 1 else -1) * ((i+1 : Nat) : Int)) := by
  have hiZ : (i : Int) < ((b-a).natAbs : Int) := by omega
  by_cases hp : 0 < b-a
  · rw [Int.natAbs_of_nonneg (show 0 ≤ b-a by omega)] at hiZ
    simp only [if_pos hp, one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inl ⟨by omega, by omega⟩
  · rw [natAbs_nonpos (b-a) (by omega)] at hiZ
    simp only [if_neg hp, neg_one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inr ⟨by omega, by omega⟩

/-- Membership is bounded on the varying coordinate, with the other two
coordinates fixed. The source endpoint is excluded even on descending runs. -/
theorem axisSegment_mem (a b q : Pt) (hq : q ∈ axisSegment a b) :
    if a.1 ≠ b.1 then q.2 = a.2 ∧ InSegment a.1 b.1 q.1
    else if a.2.1 ≠ b.2.1 then
      q.1 = a.1 ∧ q.2.2 = a.2.2 ∧ InSegment a.2.1 b.2.1 q.2.1
    else q.1 = a.1 ∧ q.2.1 = a.2.1 ∧ InSegment a.2.2 b.2.2 q.2.2 := by
  by_cases hx : a.1 = b.1
  · by_cases hy : a.2.1 = b.2.1
    · simp only [axisSegment, ← hx, ← hy, sub_self, ne_eq, not_true_eq_false,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.2 b.2.2 i (List.mem_range.mp hi)
    · have hy' : b.2.1 - a.2.1 ≠ 0 := by omega
      simp only [axisSegment, ← hx, sub_self, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hq
      rw [if_pos hy'] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.1 b.2.1 i (List.mem_range.mp hi)
  · have hx' : b.1 - a.1 ≠ 0 := by omega
    simp only [axisSegment, bne_iff_ne] at hq
    rw [if_pos hx'] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    simpa [hx] using step_mem a.1 b.1 i (List.mem_range.mp hi)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (prefixPoints tailPoints excursionPoints depositOffset)

end Tile.Construction.Passes.Delay.PrefixGeometry



end

-- source: Tile.Construction.Passes.Delay.DepositRepairGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners cleanCorners)

open Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Delay.PrefixAdjacency

theorem corners_aligned (v : Int) (bit first final : Bool)
    (hf : final = true → bit = true ∧ first = false) :
    List.IsChain Aligned (corners v bit first final) := by
  cases final with
  | false => cases first <;>
      simp [corners, repairedExcursionCorners, excursionCorners, translate,
        List.isChain_cons_cons, Aligned] <;> omega
  | true => obtain ⟨rfl,rfl⟩ := hf rfl
            simp [corners, repairedExcursionCorners, excursionCorners, translate,
              List.isChain_cons_cons, Aligned]
            omega

end Tile.Construction.Passes.Delay.DepositRepairGeometry



end

-- source: Tile.Construction.Return.CdCoherence
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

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

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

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

end CBP

section FUP

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

end FAN

end Tile.Construction.Dispatch.Cube



end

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

open Tile.Construction.Passes.Out.OutgoingSource

namespace RepairedLeft

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment)

open Tile.Construction.Passes.Delay.Control (DState keyOf)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned)

/-- Existing axisSegment_mem describes the varying coordinate exactly.
    Alignment is essential for the x-varying case: a diagonal
    interpolation from two good endpoints need not stay good. -/
theorem axis_left_good (a b q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hab : Aligned a b)
    (ha : LeftGood a) (hb : LeftGood b)
    (hq : q ∈ axisSegment a b) : LeftGood q := by
  have hx := Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between a b q hq
  have hy := Tile.Construction.Passes.Delay.StageGeometry.axisSegment_y_between a b q hq
  rcases ha with ⟨haX, ha31, ha32⟩
  rcases hb with ⟨hbX, hb31, hb32⟩
  by_cases hsame : a.1 = b.1
  · have hqx : q.1 = a.1 := by
      have hlo := hx.1
      have hhi := hx.2
      rw [← hsame] at hlo hhi
      simp only [min_self] at hlo
      simp only [max_self] at hhi
      omega
    have ybetween (lo hi : Int)
        (haY : lo ≤ a.2.1 ∧ a.2.1 ≤ hi)
        (hbY : lo ≤ b.2.1 ∧ b.2.1 ≤ hi) :
        lo ≤ q.2.1 ∧ q.2.1 ≤ hi := by
      exact ⟨(le_min haY.1 hbY.1).trans hy.1,
        hy.2.trans (max_le haY.2 hbY.2)⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro h31
      have hA : a.1 = 31 := by omega
      have hB : b.1 = 31 := by omega
      exact ybetween 2 5 (ha31 hA) (hb31 hB)
    · intro h32
      have hA : a.1 = 32 := by omega
      have hB : b.1 = 32 := by omega
      exact ybetween 2 8 (ha32 hA) (hb32 hB)
  · have hne : a.1 ≠ b.1 := hsame
    have hmem :=
      Tile.Construction.Passes.Delay.PrefixGeometry.axisSegment_mem a b q hq
    rw [if_pos hne] at hmem
    have hqy : q.2.1 = a.2.1 := congrArg Prod.fst hmem.1
    have hay : a.2.1 = b.2.1 := by
      rcases hab with h | h | h
      · exact h.2
      · exact False.elim (hne h.1)
      · exact h.1
    rcases le_total a.1 b.1 with horder | horder
    · have hmin : a.1 ≤ q.1 := by
        simpa only [min_eq_left horder] using hx.1
      refine ⟨by omega, ?_, ?_⟩
      · intro h31
        have hA : a.1 = 31 := by omega
        have hyA := ha31 hA
        omega
      · intro h32
        by_cases hA31 : a.1 = 31
        · have hyA := ha31 hA31
          omega
        · have hA32 : a.1 = 32 := by omega
          have hyA := ha32 hA32
          omega
    · have hmin : b.1 ≤ q.1 := by
        simpa only [min_eq_right horder] using hx.1
      refine ⟨by omega, ?_, ?_⟩
      · intro h31
        have hB : b.1 = 31 := by omega
        have hyB := hb31 hB
        omega
      · intro h32
        by_cases hB31 : b.1 = 31
        · have hyB := hb31 hB31
          omega
        · have hB32 : b.1 = 32 := by omega
          have hyB := hb32 hB32
          omega

/-- A source polyline preserves LeftGood when the
Tile.Construction.Passes.Delay.DepositRepairGeometry.corners are aligned.
    No evaluation of the interpolated path. -/
theorem polyline_left_good :
    ∀ xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt, List.IsChain Aligned xs →
      (∀ q ∈ xs, LeftGood q) →
      ∀ q ∈ polyline xs, LeftGood q
  | [], _, _, q, hq => by
      simp [polyline] at hq
  | [a], _, hc, q, hq => by
      simp only [polyline, List.mem_singleton] at hq
      subst q
      exact hc a (by simp)
  | a :: b :: rest, hal, hc, q, hq => by
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hal
      simp only [polyline, List.mem_cons, List.mem_append, or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact hc q (by simp)
      · exact axis_left_good a b q hab
          (hc a (by simp)) (hc b (by simp)) hs
      · exact polyline_left_good (b :: rest) htail
          (fun r hr => hc r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

/-- Symbolic source excursion: the only original x=31
Tile.Construction.Passes.Delay.DepositRepairGeometry.corners
    are at y=2. This uses the literal corner constructors and only
    the three Boolean flags, never any phase, state, or generated path. -/
theorem old_corner_left (v : Int) (bit first final : Bool) :
    ∀ r ∈ excursionCorners 31 0 v bit first final,
      31 ≤ r.1 ∧ (r.1 = 31 → r.2.1 = 2) := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners] <;> omega

/-- The original excursion is translated by (+1,+3,0).
    Thus it has no x=31 Tile.Construction.Passes.Delay.DepositRepairGeometry.corners and its x=32
    Tile.Construction.Passes.Delay.DepositRepairGeometry.corners have y=5. -/
theorem translated_old_good (v : Int) (bit first final : Bool) :
    ∀ r ∈ (excursionCorners 31 0 v bit first final).map
        Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,
      LeftGood r := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  have h := old_corner_left v bit first final s hs
  dsimp only [LeftGood, Tile.Construction.Passes.Delay.DepositRepairGeometry.translate]
  refine ⟨by omega, ?_, ?_⟩
  · intro hx
    omega
  · intro hx
    have hs31 : s.1 = 31 := by omega
    have hy := h.2 hs31
    omega

/-- All original repaired Tile.Construction.Passes.Delay.DepositRepairGeometry.corners satisfy the
slice constraints.
    The cut is handled by subset membership of take/drop: no
    evaluation or reordering of the detour insertion. -/
theorem repaired_corners_good (v : Int) (bit first final : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final,
        LeftGood q := by
  have hold :
      ∀ r ∈ (excursionCorners 31 0 v bit first final).map
          Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,
        LeftGood r :=
    translated_old_good v bit first final
  have hhead :
      ∀ r ∈ ([(31,2,0),(32,2,0)] : List Tile.Construction.Passes.Fan.StructuralGuide.Pt),
          LeftGood r := by
    simp [LeftGood]
  have hdet :
      ∀ r ∈
        (if final then
          [(51,v+4,3),(51,v+4+1,3),(51,v+4+1,1),(51,v+4,1)]
        else [(46,v+4+1,3),(46,v+4+1,1),(46,v+4,1)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), LeftGood r := by
    cases final <;> simp [LeftGood]
  have htl :
      ∀ r ∈
        (if final then [] else
          [(31,5,1),(31,2,1),(31,2,5),(32,2,5),(32,8,5)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), LeftGood r := by
    cases final <;> simp [LeftGood]
  intro q hq
  simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      List.mem_append] at hq
  rcases hq with (h0 | hmiddle) | hlast
  · exact hhead q h0
  · rcases hmiddle with (ht | hd) | hdr
    · exact hold q (List.mem_of_mem_take ht)
    · exact hdet q hd
    · exact hold q (List.mem_of_mem_drop hdr)
  · exact htl q hlast

/-- Main requested theorem: every actual repaired
Tile.Construction.Passes.Delay.DepositRepairStock.newPoints member,
    for every parameter from a valid deposit source, has the
    stated left-edge and adjacent-column bounds. -/
theorem repaired_left_slices (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hq : q ∈ Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a) :
    31 ≤ q.1 ∧
    (q.1 = 31 → 2 ≤ q.2.1 ∧ q.2.1 ≤ 5) ∧
    (q.1 = 32 → 2 ≤ q.2.1 ∧ q.2.1 ≤ 8) := by
  obtain ⟨ph, bit, first, final, hk⟩ :=
      Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  have hs : keyOf a.2.2.val = .deposit ph bit first final := hk
  have hf : final = true → bit = true ∧ first = false :=
    (Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
      a.2.2.val ph bit first final hs).2.2.2
  have hq' : q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final := by
    simpa only [Tile.Construction.Passes.Delay.DepositRepairStock.newPoints, hk] using hq
  rw [Tile.Construction.Passes.Delay.DepositRepairGeometry.points,
      Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners] at hq'
  exact polyline_left_good
    (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners (depositOffset ph) bit first
        final)
    (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners_aligned (depositOffset ph) bit
        first final hf)
    (repaired_corners_good (depositOffset ph) bit first final)
    q hq'

end RepairedLeft

/-- The symbolic repaired boundary transported to the actual emitted new
piece, including its real last-column offset and unchanged full tiles. -/
theorem repaired_new_slices_proof (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) (hL : 0 < run.word.bits.length) (r : StringMove)
    (hr : r ∈ (SourcePiece.delayNew run deposit).moves turn) :
    32*(run.word.bits.length:Int)-1 ≤ r.1 0 ∧
    (r.1 0 = 32*(run.word.bits.length:Int)-1 → 2 ≤ r.1 1 ∧ r.1 1 ≤ 5) ∧
    (r.1 0 = 32*(run.word.bits.length:Int) → 2 ≤ r.1 1 ∧ r.1 1 ≤ 8) := by
  simp only [SourcePiece.moves] at hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have hs := RepairedLeft.repaired_left_slices (depositParams run deposit)
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
      (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints (depositParams run deposit)) i)
    (List.getElem_mem i.isLt)
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
  simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,Position.translate_apply,pos]
      at hs ⊢
  refine ⟨by omega,?_,?_⟩ <;> intro h <;> constructor <;> omega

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
    ∀ (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) (hL : 0 < run.word.bits.length) (r : StringMove)
    (hr : r ∈ (SourcePiece.delayNew run deposit).moves turn),
    32*(run.word.bits.length:Int)-1 ≤ r.1 0 ∧
    (r.1 0 = 32*(run.word.bits.length:Int)-1 → 2 ≤ r.1 1 ∧ r.1 1 ≤ 5) ∧
    (r.1 0 = 32*(run.word.bits.length:Int) → 2 ≤ r.1 1 ∧ r.1 1 ≤ 8) :=
  @Tile.Construction.Passes.Delay.CrossConsistent.repaired_new_slices_proof
end
