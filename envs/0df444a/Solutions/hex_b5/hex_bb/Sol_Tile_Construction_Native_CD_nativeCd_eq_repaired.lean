-- Prove2me | solution 1 for Tile.Construction.Native.CD.nativeCd_eq_repaired
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:16:31.435701+00:00
-- url     : https://prove2.me/submissions/1d89c747-06aa-4c32-aaaa-557e31e4dba8

import Definitions.hex_db.hex_eb.Def_Tile_Construction_Native_ExecutableCompiler_part2_grp
import Definitions.hex_87.hex_08.Def_Tile_Construction_Return_CdInstalledRepair
import Definitions.hex_80.hex_a8.Def_Tile_Construction_Return_RetRows

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

open Tile.Geometry.Segments (polyline)

/-- **The installed templates are their rules**: the one comparison with the generated entries
(cells of the seven templates, the RET_START rows, the claim and C' entry cells, and the first
entries of the four continuation templates), as one Boolean of equality tests. -/
theorem templates_rule_check :
    (startT.map Entry.cell == polyline startCorners && startT.map Entry.row == startRows &&
      ainFork.map Entry.cell == polyline ainCorners &&
      acontT.map Entry.cell == polyline acontCorners &&
      astopT.map Entry.cell == polyline astopCorners &&
      binFork.map Entry.cell == polyline binCorners &&
      bcontT.map Entry.cell == polyline bcontCorners &&
      bstopT.map Entry.cell == polyline bstopCorners &&
      claimEntry.cell == ((49, 39, 0) : Cell) && cprimeIn.cell == ((-3, -4, 12) : Cell) &&
      acontT.head? == some (atE (32, 0, 0) aContExit) && astopT.head? == some aStopExit &&
      bcontT.head? == some (atE (0, 17, 0) bContExit) && bstopT.head? == some bStopExit) =
      true := by
  decide +kernel

/-- The rule comparison as propositions. -/
theorem templates_rule :
    startT.map Entry.cell = polyline startCorners ∧ startT.map Entry.row = startRows ∧
    ainFork.map Entry.cell = polyline ainCorners ∧
    acontT.map Entry.cell = polyline acontCorners ∧
    astopT.map Entry.cell = polyline astopCorners ∧
    binFork.map Entry.cell = polyline binCorners ∧
    bcontT.map Entry.cell = polyline bcontCorners ∧
    bstopT.map Entry.cell = polyline bstopCorners ∧
    claimEntry.cell = (49, 39, 0) ∧ cprimeIn.cell = (-3, -4, 12) ∧
    acontT.head? = some (atE (32, 0, 0) aContExit) ∧ astopT.head? = some aStopExit ∧
    bcontT.head? = some (atE (0, 17, 0) bContExit) ∧ bstopT.head? = some bStopExit := by
  have h := templates_rule_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- The stock rows of the installed RET_START are `startRows`. -/
theorem startT_rows : startT.map Entry.row = startRows := templates_rule.2.1

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Return.CdInstalledRepair
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdInstalledRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime (Port Role sourceFaces xp xm yp ym zp zm)

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn startT)

open Tile.Construction.Return.RetNativeJ (fN sideImg sideName rotD)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.CdNativeJ (RT tileOf konnTile gateTile refSys refStock)

open Tile.Construction.Return.CdCoherence (portName spellCD)

open Tile.Construction.Family.AlphabetPresenter (ZStem)

noncomputable section

theorem fCS'_off (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String)
    (t : PhysicalTile 3 Port) (h : t ≠ konnTile) :
    fCS' s g t = Tile.Construction.Family.GateFibre3.fCS s g t := by
  classical
  simp only [fCS', if_neg h]

theorem fCS'_konn (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String) :
    fCS' s g konnTile = konnCarrier s := by
  classical
  simp [fCS']

section StartSearch

attribute [local irreducible] Tile.Construction.Return.Generated.startT

end StartSearch

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end TextCertificates

end

end Tile.Construction.Return.CdInstalledRepair



end

-- source: Tile.Construction.Native.BoardS
section

set_option autoImplicit false

set_option quotPrecheck false

namespace Tile.Construction.Native.BoardS

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Labels.CDprime (Port sourceFaces)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Model.ServiceInstallLayout (Payload opp)

open Tile.Construction.Chain.Footprint (ChainTemplates)

noncomputable section

theorem konn_ne_c0 : Tile.Construction.Return.CdNativeJ.konnTile ≠ sourceFaces (.c 0) := by
  intro h
  have he := congrFun h Tile.Construction.Labels.CDprime.xp
  change none = some Port.konn at he
  cases he

theorem konn_ne_gate : Tile.Construction.Return.CdNativeJ.konnTile ≠
    Tile.Construction.Return.CdNativeJ.gateTile := by
  intro h
  have he := congrFun h Tile.Construction.Labels.CDprime.xm
  change some Port.konn = none at he
  cases he

theorem fCS'_konn (s : Side) (g : CTile → Tile3 String) :
    fCS' s g Tile.Construction.Return.CdNativeJ.konnTile = nativeKonn s := by
  classical
  simp [fCS', Tile.Construction.Family.GateFibre3.fCS, konnPatch, konn_ne_c0, konn_ne_gate]

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))

local notation "D₀" => nD code hcode hseed scalePred decoder

local notation "sel₀" => nativeSelT code hcode hseed scalePred decoder 2

local notation "DA" => DArgs code hcode hseed scalePred decoder

end Native

end

end Tile.Construction.Native.BoardS



end

-- source: Tile.Construction.Return.RetLabels
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetLabels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label)

open Tile.Construction.Return.RoleData (labelName)

open Tile.Construction.Return.SourceDecomposition (stripDriver sourceName repairName)

open Tile.Construction.Return.RetNativeJ (sideName)

/-- A map on `Fin n` whose image list has no repeat is injective. -/
theorem injective_of_nodup_map {n : ℕ} {α : Type} (f : Fin n → α)
    (h : ((List.finRange n).map f).Nodup) : Function.Injective f := by
  intro i j hij
  have hlen : ((List.finRange n).map f).length = n := by simp
  have hi : i.val < ((List.finRange n).map f).length := by rw [hlen]; exact i.isLt
  have hj : j.val < ((List.finRange n).map f).length := by rw [hlen]; exact j.isLt
  have hfi : ((List.finRange n).map f)[i.val]'hi = f i := by simp
  have hfj : ((List.finRange n).map f)[j.val]'hj = f j := by simp
  have key : ((List.finRange n).map f)[i.val]'hi = ((List.finRange n).map f)[j.val]'hj := by
    rw [hfi, hfj, hij]
  exact Fin.ext ((List.getElem_inj h).mp key)

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end TextCertificates

end Tile.Construction.Return.RetLabels



end

-- source: Tile.Construction.Return.RetRows
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label inventoryTileAt tileRows startT faceCode xm xp ym yp zm zp Entry)

open Tile.Construction.Return.WinnerReturnForced (startHead)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- **The 305 rows are pairwise distinct six-face keys** (one kernel evaluation). -/
theorem rowKeys_nodup :
    ((List.finRange 305).map (fun i : Fin 305 => rowKey (inventoryTileAt i.val))).Nodup := by
  decide +kernel

theorem inventoryTileAt_inj {i j : ℕ} (hi : i < 305) (hj : j < 305)
    (h : inventoryTileAt i = inventoryTileAt j) : i = j := by
  have key : (⟨i, hi⟩ : Fin 305) = ⟨j, hj⟩ :=
    injective_of_nodup_map (fun i : Fin 305 => rowKey (inventoryTileAt i.val)) rowKeys_nodup
      (show rowKey (inventoryTileAt i) = rowKey (inventoryTileAt j) by rw [h])
  exact congrArg Fin.val key

theorem start_row_lt : ∀ e ∈ startT, e.row < 305 := by
  intro e he
  have hr : e.row ∈ Tile.Construction.Return.WinnerReturnForced.startRows := by
    rw [← Tile.Construction.Return.WinnerReturnForced.startT_rows]
    exact List.mem_map_of_mem he
  have h : ∀ r ∈ Tile.Construction.Return.WinnerReturnForced.startRows, r < 305 := by decide +kernel
  exact h _ hr

theorem repair_not_start : ∀ i ∈ w11 ++ realC ++ realD, i.val ∉ startT.map Entry.row := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : ∀ i ∈ w11 ++ realC ++ realD, i.val ∉
      Tile.Construction.Return.WinnerReturnForced.startRows := by
    decide +kernel
  exact h

end Tile.Construction.Return.RetRows



end

-- source: Tile.Construction.Native.CD
section

set_option autoImplicit false

namespace Tile.Construction.Native.CD

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime (xm sourceFaces)

open Tile.Construction.Return.Generated (inventoryTileAt startT)

open Tile.Construction.Return.CdNativeJ (konnTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The KONN row `299` is a repaired walk row, hence not a RET_START row. -/
theorem row299_not_start_row :
    Tile.Construction.Return.CdInstalledRepair.row299.val ∉
        startT.map Tile.Construction.Return.Generated.Entry.row := by
  apply Tile.Construction.Return.RetRows.repair_not_start
  have hr : Tile.Construction.Return.CdInstalledRepair.row299 ∈
      Tile.Construction.Return.RoleData.walk11Continuation := by
    simp [Tile.Construction.Return.CdInstalledRepair.row299,
        Tile.Construction.Return.RoleData.walk11Continuation,
      Tile.Construction.Return.RoleData.emitRepair, Tile.Construction.Return.RoleData.walkSpans,
          Tile.Construction.Return.RoleData.RepairSpan.rows]
  exact List.mem_append_left _ (List.mem_append_left _ hr)

/-- No RET_START row is the KONN tile: the stock rows are distinct tiles
(`Tile.Construction.Return.RetRows.inventoryTileAt_inj`) and `299` is not a start row. -/
theorem start_ne_299
    (e : Tile.Construction.Return.Generated.Entry) (he : e ∈ startT) :
    inventoryTileAt e.row ≠
      inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val := by
  intro h
  have hrow : e.row = Tile.Construction.Return.CdInstalledRepair.row299.val :=
    Tile.Construction.Return.RetRows.inventoryTileAt_inj
        (Tile.Construction.Return.RetRows.start_row_lt e he)
        Tile.Construction.Return.CdInstalledRepair.row299.isLt h
  have hm : e.row ∈ startT.map Tile.Construction.Return.Generated.Entry.row :=
      List.mem_map_of_mem he
  rw [hrow] at hm
  exact row299_not_start_row hm

/-- Source-map equality does not require enumerating 305 tile functions. -/
theorem findIdx_none_of_false {α : Type*} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = false) →
      xs.findIdx? p = none
  | [], _ => rfl
  | x :: xs, h => by
      have hx : p x = false := h x List.mem_cons_self
      have ht : xs.findIdx? p = none :=
        findIdx_none_of_false p xs
          (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.findIdx?_cons, hx, ht, Bool.false_eq_true,
        if_false, Option.map_none]

theorem row299_not_start :
    startT.findIdx?
      (fun e => decide (inventoryTileAt e.row =
        inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val)) = none := by
  apply findIdx_none_of_false
  intro e he
  simp only [start_ne_299 e he, decide_false]

theorem row299_ne_ain0 :
    inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val ≠
      inventoryTileAt Tile.Construction.Return.RoleData.ain0.val := by
  intro h
  have he := congrArg
    (fun t : Tile.Construction.Return.CdInstalledRepair.RawTile => t xm) h
  have hleft : inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val xm =
      some (288 : Fin 290) := by decide +kernel
  have hright : inventoryTileAt Tile.Construction.Return.RoleData.ain0.val xm =
      some (41 : Fin 290) := by decide +kernel
  rw [hleft, hright] at he
  cases he

theorem fS299_eq_fN (s : Fin 4) :
    Tile.Construction.Return.RetResidue.fS 2 s
      (inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val) =
    Tile.Construction.Return.RetNativeJ.fN 2 s
      (inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val) := by
  unfold Tile.Construction.Return.RetResidue.fS
  rw [row299_not_start]
  exact if_neg row299_ne_ain0

theorem nativeKonn_eq_carrier (s : Fin 4) :
    Tile.Construction.Native.BoardS.nativeKonn s =
      Tile.Construction.Return.CdInstalledRepair.konnCarrier s := by
  change Tile.Construction.Return.RetResidue.fS 2 s
      (inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val) =
    Tile.Construction.Return.RetNativeJ.fN 2 s
      (inventoryTileAt Tile.Construction.Return.CdInstalledRepair.row299.val)
  exact fS299_eq_fN s

theorem nativeCd_eq_repaired_proof (s : Fin 4) :
    Tile.Construction.Native.BoardS.nativeCd s =
      Tile.Construction.Return.CdInstalledRepair.fCS' s
          (Tile.Construction.Return.CdCoherence.spellCD 2 s) := by
  funext t
  change Tile.Construction.Native.BoardS.fCS' s (Tile.Construction.Return.CdCoherence.spellCD 2 s)
      t =
    Tile.Construction.Return.CdInstalledRepair.fCS' s (Tile.Construction.Return.CdCoherence.spellCD
        2 s) t
  by_cases hk : t = konnTile
  · subst t
    rw [Tile.Construction.Native.BoardS.fCS'_konn,
      Tile.Construction.Return.CdInstalledRepair.fCS'_konn]
    exact nativeKonn_eq_carrier s
  · rw [Tile.Construction.Return.CdInstalledRepair.fCS'_off s _ t hk]
    unfold Tile.Construction.Native.BoardS.fCS' Tile.Construction.Family.GateFibre3.fCS
    split_ifs <;> simp [Tile.Construction.Native.BoardS.konnPatch, hk]

end

end Tile.Construction.Native.CD



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Native in
open Tile.Construction.Native.CD in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.CDprime (xm sourceFaces) in
open Tile.Construction.Return.Generated (inventoryTileAt startT) in
open Tile.Construction.Return.CdNativeJ (konnTile) in
theorem solution :
    ∀ (s : Fin 4),
    Tile.Construction.Native.BoardS.nativeCd s =
      Tile.Construction.Return.CdInstalledRepair.fCS' s
          (Tile.Construction.Return.CdCoherence.spellCD 2 s) :=
  @Tile.Construction.Native.CD.nativeCd_eq_repaired_proof
end
