-- Prove2me | solution 1 for Tile.Construction.Select.EntryRecipeCover.select_family_cover
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:11:00.607705+00:00
-- url     : https://prove2.me/submissions/755a8f9f-0226-4ac6-a704-f1931c0b4e87

import Definitions.hex_45.hex_5f.Def_Tile_Construction_Select_ReadCover_grp
import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.StoreRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers

/-- The dependent run length ends exactly one cell below the source crossing. -/
theorem northRun_height (b w : Bool) :
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w := by
  cases b <;> cases w <;> decide

end Tile.Construction.Prefix.StoreRoute



end

-- source: Tile.Construction.Prefix.StoreSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.ResetReceivers

/-- Source order of the entire native odd store summand. The crossing inserts
bridge before topDrop, while every dependent north-run index occurs once. -/
theorem store_source_schedule (s : State) (b : Bool) :
    (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) =
      initialRoles.map (initialCell s b) ++
      (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
      [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
  let rawRun := fun (i : Fin (northRunCount b (step s b).1)) =>
    rawStoreRoleCell ⟨(s,b),Sum.inr (Sum.inl i)⟩
  let trans := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    let y := sourceStoreY (step s b).1
    let shifted := (northShift y qt.1,shiftedStoreTile true s b qt.1 qt.2)
    if qt.1=pos (storeX true) y 2 then [storeBridge true s b,shifted] else [shifted]
  let native := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    (qt.1,nativeStoreTile true s b qt.1 qt.2)
  have hraw : rawStorePiece true s b = initialRoles.map (storeInitialCell (s,b)) ++
      (List.finRange (northRunCount b (step s b).1)).map rawRun ++
      terminalRoles.map (storeTerminalCell (s,b)) := by
    simp [rawStorePiece,initialRoles,terminalRoles,storeInitialCell,storeTerminalCell,
      storeTerminalIndex,oddTerminal,rawRun,rawStoreRoleCell,storeX,List.append_assoc]
  have hn (k : StoreInitialRole) : (storeInitialCell (s,b) k).1 ≠
      pos (storeX true) (sourceStoreY (step s b).1) 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    have hqy : (storeInitialCell (s,b) k).1 1=sourceStartY b := by cases k <;> rfl
    change (storeInitialCell (s,b) k).1 1=sourceStoreY (step s b).1 at hy
    rw [hqy] at hy
    have hlt : ∀ x w : Bool,sourceStartY x<sourceStoreY w := by decide
    exact (ne_of_lt (hlt b (step s b).1)) hy
  have hinit : ((initialRoles.map (storeInitialCell (s,b))).flatMap trans).map native =
      initialRoles.map (initialCell s b) := by
    simp [initialRoles,trans,native,hn .start,hn .second,hn .bridgeStart,hn .northCorner,
        initialCell]
  have hrunCell (i : Fin (northRunCount b (step s b).1)) :
      (trans (rawRun i)).map native=[northCell s b i] := by
    have hn : (rawRun i).1 ≠ pos (storeX true) (sourceStoreY (step s b).1) 2 := by
      intro he
      have hy := congrArg (fun p : Position 3 => p 1) he
      change sourceStartY b+1+(i.val : Int)=sourceStoreY (step s b).1 at hy
      have hh := northRun_height b (step s b).1
      have hi := i.isLt
      omega
    simp [trans,hn,native,northCell,rawRun]
  have hrun : (((List.finRange (northRunCount b (step s b).1)).map rawRun).flatMap trans).map
      native =
      (List.finRange (northRunCount b (step s b).1)).map (northCell s b) := by
    simp only [List.flatMap_map,List.map_flatMap,hrunCell]
    generalize List.finRange (northRunCount b (step s b).1)=xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simpa using congrArg (List.cons (northCell s b i)) ih
  have hterminal : ((terminalRoles.map (storeTerminalCell (s,b))).flatMap trans).map native =
      [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
    simp [terminalRoles,trans,native,storeTerminalCell,storeTerminalIndex,oddTerminal,
      terminalCell,bridgeCell,storeX,pos]
  change ((rawStorePiece true s b).flatMap trans).map native = _
  rw [hraw,List.flatMap_append,List.flatMap_append,List.map_append,List.map_append]
  rw [hinit,hrun,hterminal]
  simp [List.append_assoc]

end Tile.Construction.Prefix.StoreSchedule



end

-- source: Tile.Construction.Prefix.DoubleComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.DoubleSchedule

theorem terminal_position (s : State) (b : Bool) (r : StoreTerminalRole) :
    (terminalCell s b r).1=terminalPos (step s b).1 r := by
  cases r <;> simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
    terminalPos,Tile.Construction.Prefix.StationShift.northShift,pos]

end Tile.Construction.Prefix.DoubleComposition



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Return.RetResidue
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Race (Race55Source.zp)

open Tile.Construction.Native.QT (rhoPow)

section Spelling

end Spelling

section Lane

open Tile.Construction.Family.FamNativeIntake (AffineFrame laneFrame)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem rotSide_vertical (d : Side) : rotSide d ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) =
    (0, 0, -14) := by
  fin_cases d <;> rfl

/-- The lane's linear part for side `s` is the tile rotation of frame `2`. -/
theorem lane_rotP (s : Side) :
    (rhoPow ((opp s : Fin 4) : ℕ)).rotatePosition = rotP 2 s := by
  funext p
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [rotP, rhoPow, Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
        QuarterTurn.rotatePosition, opp]

end Lane

section Readers

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

end Readers

end Tile.Construction.Return.RetResidue



end

-- source: Tile.Construction.Passes.Cbp.Adm0
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Adm0

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Prefix.Source

universe u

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

namespace SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

/-- The normalized store move is genuinely in the same column's source
list, without an assumed history, future DONE, or material factory. -/
theorem selectStoreMove_mem {code : CanonicalTargetCode 2} (context : ReceiverContext code)
    (column : Fin context.original.bits.length) :
    selectStoreMove context column ∈ context.q6Moves column := by
  let state := q6StateBefore context.original.bits column.val
  let bit := context.original.bits.get column
  have terminal : Tile.Construction.Prefix.StoreRoute.terminalCell state bit .returnPort ∈
      (Tile.Construction.Prefix.StationShift.shiftedStorePiece true state bit).map
        (fun move => (move.1,Tile.Construction.Prefix.Station.nativeStoreTile true state bit move.1
                        move.2)) := by
    rw [Tile.Construction.Prefix.StoreSchedule.store_source_schedule]
    have listed : Tile.Construction.Prefix.StoreRoute.terminalCell state bit .returnPort ∈
        Tile.Construction.Prefix.StoreSchedule.terminalRoles.map
            (Tile.Construction.Prefix.StoreRoute.terminalCell state bit) :=
      List.mem_map.mpr ⟨.returnPort,by simp [Tile.Construction.Prefix.StoreSchedule.terminalRoles],
          rfl⟩
    simp only [List.mem_append]
    tauto
  have station : Tile.Construction.Prefix.StoreRoute.terminalCell state bit .returnPort ∈
      Tile.Construction.Prefix.Station.stationPiece true state bit := by
    simp only [Tile.Construction.Prefix.Station.stationPiece,
        Tile.Construction.Prefix.Station.nativePiece,List.mem_append]
    tauto
  have spelled : ((Tile.Construction.Prefix.StoreRoute.terminalCell state bit .returnPort).1,
      Tile.Construction.Prefix.Spelling.physicalSpell
          (Tile.Construction.Prefix.StoreRoute.terminalCell state bit .returnPort).2) ∈
      q6SourcePiece true state bit := by
    simp only [q6SourcePiece,↓reduceIte]
    exact List.mem_map.mpr ⟨_,station,rfl⟩
  unfold ReceiverContext.q6Moves selectStoreMove
  exact List.mem_map.mpr ⟨_,spelled,rfl⟩

/-- The Q6 source store's native site is precisely the normalized output
height 17/19, before the existing source origin and lane frame. -/
theorem selectStoreMove_position {code : CanonicalTargetCode 2} (context : ReceiverContext code)
    (column : Fin context.original.bits.length) :
    (selectStoreMove context column).1 = context.place
      (Position.translate (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
          context.original.bits.length column.val)
        (Tile.Checker.TreeStock.pos 2
          (if (Tile.Construction.Prefix.Transition.step
            (q6StateBefore context.original.bits column.val)
            (context.original.bits.get column)).1 then 17 else 19) 0)) := by
  dsimp only [selectStoreMove]
  rw [Tile.Construction.Prefix.DoubleComposition.terminal_position]
  cases written : (Tile.Construction.Prefix.Transition.step
    (q6StateBefore context.original.bits column.val) (context.original.bits.get column)).1 <;>
    rfl

end SourceMaterial

namespace CertificateTransport

open Tile.Construction.Passes.Out.OutgoingSource

end CertificateTransport

end

end Tile.Construction.Passes.Cbp.Adm0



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

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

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
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- `Tile.Construction.Return.RetResidue.retLane_claim` with the explicit race centre. -/
theorem retLane_claim_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n) (hm : (m : ℤ) = hz n)
    (b : Position 2) (s : Fin 4) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ (claimPos (M + 1) m) =
      at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14) := by
  show Tile.Construction.Intake.Lane.laneCell n (incoming b s) _ = _
  unfold Tile.Construction.Intake.Lane.laneCell Tile.Construction.Intake.Lane.lanePt
  rw [(destination_incoming b s).1]
  congr 1
  rw [← Tile.Construction.Return.RetResidue.rotSide_vertical (incoming b s).2]
  congr 1
  simp only [claimPos, retBase, Position.translate, cellPos, addCell, aAnchor, claimCell,
    claimEntry, Entry.cell, gX, gY, Pi.add_apply, Tile.Construction.Return.Generated.pos,
    Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; push_cast; linarith
  · simp only; linarith
  · simp only; norm_num

/-- `Tile.Construction.Return.RetResidue.retLane_eq_retFrame` with the explicit race centre. -/
theorem retLane_eq_retFrame_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n)
    (hm : (m : ℤ) = hz n) (b : Position 2) (s : Fin 4) (p : Position 3) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ p =
      (retFrame (at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14)) 2 s
          (M + 1) m).ρ p := by
  have hp : p = Position.translate (p - claimPos (M + 1) m) (claimPos (M + 1) m) := by
    simp [Position.translate]
  conv_lhs => rw [hp, (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).lin,
      retLane_claim_at n hC hm b s]
  show Position.translate ((Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L
      (p - claimPos (M + 1) m)) _ =
    Position.translate _ (rotP 2 s p - rotP 2 s (claimPos (M + 1) m))
  have hL : (Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L = rotP 2 s :=
      Tile.Construction.Return.RetResidue.lane_rotP s
  rw [hL]
  have hadd := rotP_add 2 s (p - claimPos (M + 1) m) (claimPos (M + 1) m)
  rw [sub_add_cancel] at hadd
  rw [hadd]
  simp only [Position.translate]
  abel

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Invariant.FirstDecodeChronology
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeChronology

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Native.CommitLegal

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Invariant.FirstDecodeLocal

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

theorem q6Run_length (state : Tile.Construction.Prefix.State.State) (v : List Bool) :
    (q6Run state v).1.length = v.length := by
  induction v generalizing state with
  | nil => rfl
  | cons b v ih => simp [q6Run, ih]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Invariant.FirstDecodeChronology



end

-- source: Tile.Construction.Passes.Cbp.MaterialStep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.MaterialStep

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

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

theorem stage_dispatch (r : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    stage (code := code) (hcode := hcode) (hseed := hseed) (.dispatch r) =
        some (dStage r.source) := by
  rcases r with ⟨ref, parent, source, index, choice, ce⟩
  cases source <;> rfl

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Cbp.MaterialStep



end

-- source: Tile.Construction.Select.OwnClearance
section

set_option autoImplicit false

namespace Tile.Construction.Select.OwnClearance

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The written bit at a column is the bit of the complete output at that column. -/
theorem q6Run_getD : ∀ (word : List Bool) (state : Tile.Construction.Prefix.State.State)
    (j : Nat) (hj : j < word.length),
    (q6Run state word).1.getD j false =
      (Tile.Construction.Prefix.Transition.step (q6Run state (word.take j)).2
        (word.getD j false)).1
  | [], _, _, hj => by simp at hj
  | b :: word, state, 0, _ => by simp [q6Run]
  | b :: word, state, j + 1, hj => by
    simpa [q6Run] using q6Run_getD word (Tile.Construction.Prefix.Transition.step state b).2 j (by
      simp only [List.length_cons] at hj; omega)

end

end Tile.Construction.Select.OwnClearance



end

-- source: Tile.Construction.Select.StopCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.ChainSourceWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The existing source ordinal is at least two exactly after CHAIN.
A source edge into this range either starts at its completed CHAIN or
already starts inside the same range. -/
theorem receiver_after_chain_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (edge : ReceiverEdge before after)
    (past : 2 ≤ (SourceTransport.receiverIndex after).1) :
    (∃ i : Fin context.chainMoves.length,
      before = .chain i ∧ i.val + 1 = context.chainMoves.length) ∨
      2 ≤ (SourceTransport.receiverIndex before).1 := by
  cases edge <;> simp_all [SourceTransport.receiverIndex]

/-- Every actual later receiver role has an actual strictly earlier
completed CHAIN of the identical whole context. This is rank descent
through the real tower, not a source-list membership-to-birth shortcut. -/
theorem completed_chain_ancestor {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      (T.1 p hp).source = .receiver context role →
      2 ≤ (SourceTransport.receiverIndex role).1 →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
        (i : Fin context.chainMoves.length),
        (T.1 a (lt_trans ha hp)).source = .receiver context (.chain i) ∧
        i.val + 1 = context.chainMoves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk context role hsource past
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have hi := hseedC a href
      rw [hsource] at hi
      cases role <;> simp_all [AuthSource.Initial, SourceTransport.receiverIndex]
    | birth m =>
      obtain ⟨par, hpp, _, he⟩ := hbirthC m href
      rw [hsource] at he
      generalize hps : (restrict T.1 p hp par hpp).source = ps at he
      cases he with
      | receiver _ before _ edge =>
        rcases receiver_after_chain_step edge past with completed | beforePast
        · obtain ⟨i, rfl, last⟩ := completed
          exact ⟨par, hpp, i, hps, last⟩
        · obtain ⟨a, ha, i, hs, last⟩ :=
            ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl
              context before hps beforePast
          exact ⟨a, lt_trans ha hpp, i, hs, last⟩
      | outgoingReceiver =>
        simp only [SourceTransport.receiverIndex] at past
        omega

/-- Every literal index already traversed by an actual CHAIN role is
registered at or before that role, with the exact same source index. -/
theorem chain_index_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (context : ReceiverContext code) (index : Fin context.chainMoves.length),
      (T.1 p hp).source = .receiver context (.chain index) →
      ∀ target : Fin context.chainMoves.length, target.val ≤ index.val →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .receiver context (.chain target) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk context index hsource target le
    by_cases eq : target = index
    · subst target
      exact ⟨p, le_rfl, hsource⟩
    have earlier : target.val < index.val := by
      have ne : target.val ≠ index.val := fun h => eq (Fin.ext h)
      omega
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have hi := hseedC a href
      rw [hsource] at hi
      exact (hi : False).elim
    | birth m =>
      obtain ⟨par, hpp, _, he⟩ := hbirthC m href
      rw [hsource] at he
      generalize hps : (restrict T.1 p hp par hpp).source = ps at he
      cases he with
      | receiver _ before _ edge =>
        cases edge with
        | q6Chain column old current lastColumn last first => omega
        | chain old current next =>
          obtain ⟨a, ha, hs⟩ :=
            ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl
              context old hps target (by omega)
          exact ⟨a, le_trans ha (le_of_lt hpp), hs⟩

/-- All exact CHAIN source indices have actual earlier writers before
any later registered receiver role. Whole context and index are retained. -/
theorem chain_writer_before_receiver {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (context : ReceiverContext code) (role : ReceiverRole hcode hseed context)
    (hsource : (T.1 p hp).source = .receiver context role)
    (past : 2 ≤ (SourceTransport.receiverIndex role).1)
    (target : Fin context.chainMoves.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p),
      (T.1 a (lt_trans ha hp)).source = .receiver context (.chain target) := by
  obtain ⟨terminal, ht, index, hs, last⟩ :=
    completed_chain_ancestor T _ p hp rfl context role hsource past
  obtain ⟨a, ha, hsourceA⟩ :=
    chain_index_writer T _ terminal (lt_trans ht hp) rfl context index hs target
      (by have bound := target.isLt; omega)
  exact ⟨a, lt_of_le_of_lt ha ht, hsourceA⟩

/-- The actual CD stage needed by SELECT has all of this same receiver's
CHAIN source indices strictly earlier, without any prospective completion. -/
theorem chain_writer_before_cd {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (context : ReceiverContext code) (index : Fin (context.cdMoves hcode hseed).length)
    (hsource : (T.1 p hp).source = .receiver context (.cd index))
    (target : Fin context.chainMoves.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p),
      (T.1 a (lt_trans ha hp)).source = .receiver context (.chain target) :=
  chain_writer_before_receiver T p hp context (.cd index) hsource (by change (2 : Nat) ≤ 7; decide)
      target

end Tile.Construction.Select.ChainSourceWriters

set_option autoImplicit false

namespace Tile.Construction.Select.ChainGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- SELECT's existing affine frame is the original receiver lane frame
shifted up by seventeen. The RET and CD horizontal offsets cancel using
only the source's fixed width inequality. -/
theorem select_frame_place (context : ReceiverContext code) (point : Position 3) :
    (context.selectFrame hcode hseed).place point =
      context.place (Position.translate (pos 0 17 0) point) := by
  rw [← Tile.Construction.Tower.PredSeams.cdPlace_eq_select]
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, Tile.Construction.Intake.ReceiverCube.receiverC_eq,
    Tile.Construction.Intake.ReceiverCube.receiverM_eq,
        Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
  rw [Tile.Construction.Intake.ReceiverCube.context_centre_at,
    ← Tile.Construction.Intake.ReceiverCube.retLane_eq_retFrame_at code.tiles.length
      (Tile.Construction.Intake.ReceiverCube.hC_r5 code.tiles.length) rfl]
  change context.place (Position.translate
      (Tile.Construction.Prefix.ReaderRetFrame.retBase (Tile.Construction.Model.PayloadScale.r5C
          code.tiles.length)
        (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
      (Position.translate
        (Tile.Construction.Return.CdNativeJ.cdOff (Tile.Construction.Model.PayloadScale.r5C
            code.tiles.length -
          Tile.Construction.Model.PayloadScale.r5M code.tiles.length)) point)) = _
  congr 1
  have widths := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  funext axis
  fin_cases axis <;>
    simp [Tile.Construction.Prefix.ReaderRetFrame.retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Position.translate,
      pos, Nat.cast_sub widths, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Exact source concatenation, without assuming any placement occurred. -/
theorem route_append (side : Fin 4) (before after :
    List (Tile.Construction.Prefix.Q6serGen.CKind × Int)) :
    Tile.Construction.Prefix.ProbeTailDrivers.routeS side (before ++ after) =
      Tile.Construction.Prefix.ProbeTailDrivers.routeS side before ++
          Tile.Construction.Prefix.ProbeTailDrivers.routeS side after := by
  induction before with
  | nil => rfl
  | cons piece before ih =>
    simp only [List.cons_append, Tile.Construction.Prefix.ProbeTailDrivers.routeS, ih,
        List.append_assoc]

/-- A literal component split and local ordinal determine an actual index
in the unchanged receiver CHAIN source list, retaining the entire move. -/
theorem chain_component_index (context : ReceiverContext code)
    (kind : Tile.Construction.Prefix.Q6serGen.CKind) (column : Int) (ordinal : Nat)
    (before after : List (Tile.Construction.Prefix.Q6serGen.CKind × Int))
    (pieces : receiverChainPieces context = before ++ (kind, column) :: after)
    (move : StringMove)
    (slot : (Tile.Construction.Prefix.ProbeTailDrivers.pmS context.side (kind, column))[ordinal]? =
        some move) :
    ∃ index : Fin context.chainMoves.length,
      chainPieceWriter context kind column ordinal index ∧
        context.chainMoves.get index = (context.place move.1, move.2) := by
  have bound := (List.getElem?_eq_some_iff.mp slot).1
  have atIndex : context.chainMoves[(Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side
      before).length +
      ordinal]? = some (context.place move.1, move.2) := by
    unfold ReceiverContext.chainMoves Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS
    change ((Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side
        (receiverChainPieces context)).map
      (fun m => (context.place m.1, m.2)))[
        (Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side before).length + ordinal]? =
            _
    rw [pieces, route_append]
    simp only [Tile.Construction.Prefix.ProbeTailDrivers.routeS, List.getElem?_map]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left bound, slot]
    rfl
  have fullBound := (List.getElem?_eq_some_iff.mp atIndex).1
  let index : Fin context.chainMoves.length :=
    ⟨(Tile.Construction.Prefix.ProbeTailDrivers.routeS context.side before).length + ordinal,
        fullBound⟩
  have moveEq : context.chainMoves.get index = (context.place move.1, move.2) := by
    rw [List.get_eq_getElem, List.getElem_eq_iff]
    exact atIndex
  exact ⟨index, ⟨before, after, pieces, rfl, move, slot, moveEq⟩, moveEq⟩

/-- The existing CHAIN recursion includes its unique HE component after
all M components. No source-position census is used. -/
theorem mtail_head (n : Nat) :
    ∃ before : List (Tile.Construction.Prefix.Q6serGen.CKind × Int),
      Tile.Construction.Chain.Chain.mtail n = before ++ [(.HE, 1)] := by
  induction n with
  | zero => exact ⟨[(.M, 0)], rfl⟩
  | succ n ih =>
    obtain ⟨before, hbefore⟩ := ih
    exact ⟨(.M, ((n+1 : Nat) : Int)) :: before, by
      simp only [Tile.Construction.Chain.Chain.mtail, hbefore, List.cons_append]⟩

/-- The literal HE component's retained source ordinal 33 is the stop
at (-1,25,4). This is one projection of the existing component list. -/
theorem head_stop_get (side : Fin 4) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.pmS side (.HE, 1)).map Prod.fst)[33]? =
      some (pos (-1) 25 4) := by
  rfl

/-- The exact HE33 writer index and site demanded by SELECT's stop recipe.
No source-word or output-length assumption is needed for this component. -/
theorem select_stop_component (context : ReceiverContext code) :
    ∃ index : Fin context.chainMoves.length,
      chainPieceWriter context .HE 1 33 index ∧
        (context.chainMoves.get index).1 =
          (context.selectFrame hcode hseed).place (pos (-1) 8 4) := by
  obtain ⟨pre, hpre⟩ := mtail_head context.C
  let before : List (Tile.Construction.Prefix.Q6serGen.CKind × Int) :=
    [(.P, (context.C : Int) + 2), (.F, (context.C : Int) + 1)] ++ pre
  let after := Tile.Construction.Chain.Chain.qtail 2 context.C ++
      Tile.Construction.Chain.Chain.wtail context.C context.M
  have pieces : receiverChainPieces context = before ++ (.HE, 1) :: after := by
    dsimp only [receiverChainPieces, before, after]
    rw [hpre]
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  have slot := head_stop_get context.side
  rw [List.getElem?_map] at slot
  cases hslot : (Tile.Construction.Prefix.ProbeTailDrivers.pmS context.side (.HE, 1))[33]? with
  | none => simp only [hslot, Option.map_none, reduceCtorEq] at slot
  | some move =>
    have position : move.1 = pos (-1) 25 4 := by
      simpa only [hslot, Option.map_some, Option.some.injEq] using slot
    obtain ⟨index, writer, moveEq⟩ :=
      chain_component_index context .HE 1 33 before after pieces move hslot
    refine ⟨index, writer, ?_⟩
    rw [moveEq, select_frame_place]
    simp only [position]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

end Tile.Construction.Select.ChainGeometry

namespace Tile.Construction.Select.StopCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Exact SELECT stop material: actual CHAIN HE33 is strictly before the
actual CD parent of the current SELECT entry. -/
theorem select_stop_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
      ⟨.stop, after.frame.place (pos (-1) 8 4)⟩) := by
  have first : after.column.val = 0 ∧ after.slot.val = 0 := by
    simpa only [registered, IsEntry] using entry
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := edgeData.2.1 a href
    rw [registered] at hi
    exact (hi : False).elim
  | birth m =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 m href
    rw [registered] at edge
    generalize hps : (prevOf T c hc parent hp).source = ps at edge
    cases edge with
    | receiverSelect context cdIndex _ last word side parity frame column slot =>
      obtain ⟨target, component, site⟩ :=
        Tile.Construction.Select.ChainGeometry.select_stop_component
          (hcode := hcode) (hseed := hseed) context
      obtain ⟨a, ha, hsource⟩ :=
        Tile.Construction.Select.ChainSourceWriters.chain_writer_before_cd
          T parent (hc ▸ hp) context cdIndex hps target
      have earlier : history.rank a < history.rank c := lt_trans ha hp
      have targetSite : (context.chainMoves.get target).1 =
          after.frame.place (pos (-1) 8 4) := by
        rw [frame]
        exact site
      let recipe : Recipe code hcode hseed
          (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
          ⟨.stop, after.frame.place (pos (-1) 8 4)⟩ :=
        .selectReceiver context _ _ (.chain target) component word side parity frame targetSite
      refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
      · intro source eq
        change some (AuthSource.receiver context (.chain target)) = some source at eq
        cases eq
        exact ⟨a, earlier, hsource⟩
      · intro source member
        change source ∈ [] at member
        simp only [List.not_mem_nil] at member
    | selectStation before _ oldChoice newChoice edge choiceStep =>
      obtain ⟨_, _, _, _, advance⟩ := Tile.Construction.Invariant.SourceAncestry.stationEdge_facts
          edge
      rcases advance with ⟨slot, _⟩ | ⟨_, nextColumn, _⟩ <;> omega

theorem strip_stop_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (kind : need.kind = .stop) :
    need = ⟨.stop, frame.place (pos (-1) 8 4)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · rfl
    · cases kind

/-- The exact requested stop-tagged index of the unchanged SELECT needs. -/
theorem select_stop_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).length)
    (kind : ((needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get
          i).kind = .stop) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
      ((needs hcode hseed
        (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i)) := by
  have member : (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i ∈
      needs hcode hseed
        (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i ∈
      strip after.word after.frame := by
    simpa only [needs] using member
  rw [strip_stop_eq _ _ inStrip kind]
  exact select_stop_cover T c hc reg edgeData after choice registered entry

end Tile.Construction.Select.StopCover



end

-- source: Tile.Construction.Select.PhaseZeroParentCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.PhaseZeroParentCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A parent-tagged member of the existing strip is its literal parent
need. The read/exit pairs and cap/stop entries cannot have that tag. -/
theorem strip_parent_eq (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (frame : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame) {need : Need}
    (member : need ∈ strip word frame) (kind : need.kind = .parent) :
    need = ⟨.parent, frame.place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · cases kind
    · rfl

end

end Tile.Construction.Select.PhaseZeroParentCover



end

-- source: Tile.Construction.Select.ReadCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.Q6IndexedWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The sole edge from Q6 into the later receiver roles is q6Chain,
which retains the actual final column and final source index. -/
theorem receiver_after_q6_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (edge : ReceiverEdge before after)
    (past : 1 ≤ (SourceTransport.receiverIndex after).1) :
    (∃ (column : Fin context.original.bits.length)
        (index : Fin (context.q6Moves column).length),
      before = .q6 column index ∧ column.val + 1 = context.original.bits.length ∧
      index.val + 1 = (context.q6Moves column).length) ∨
      1 ≤ (SourceTransport.receiverIndex before).1 := by
  cases edge
  case q6Chain column old current lastColumn last first =>
    exact Or.inl ⟨column, old, rfl, lastColumn, last⟩
  all_goals simp_all [SourceTransport.receiverIndex]

/-- Any actual later receiver role has a real strictly earlier completed
Q6 role of the same whole context. -/
theorem completed_q6_ancestor {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      (T.1 p hp).source = .receiver context role →
      1 ≤ (SourceTransport.receiverIndex role).1 →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
        (column : Fin context.original.bits.length)
        (index : Fin (context.q6Moves column).length),
        (T.1 a (lt_trans ha hp)).source = .receiver context (.q6 column index) ∧
        column.val + 1 = context.original.bits.length ∧
        index.val + 1 = (context.q6Moves column).length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk context role hsource past
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have hi := hseedC a href
      rw [hsource] at hi
      cases role <;> simp only [AuthSource.Initial] at hi
      change (1 : Nat) ≤ 0 at past
      omega
    | birth m =>
      obtain ⟨par, hpp, _, he⟩ := hbirthC m href
      rw [hsource] at he
      generalize hps : (restrict T.1 p hp par hpp).source = ps at he
      cases he with
      | receiver _ before _ edge =>
        rcases receiver_after_q6_step edge past with completed | beforePast
        · obtain ⟨column, index, rfl, lastColumn, last⟩ := completed
          exact ⟨par, hpp, column, index, hps, lastColumn, last⟩
        · obtain ⟨a, ha, column, index, hs, lastColumn, last⟩ :=
            ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl
              context before hps beforePast
          exact ⟨a, lt_trans ha hpp, column, index, hs, lastColumn, last⟩
      | outgoingReceiver =>
        simp_all [SourceTransport.receiverIndex]

/-- Source column/index order is lifted to actual tower registrations,
retaining the exact requested source role rather than only its position. -/
theorem q6_index_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (context : ReceiverContext code) (column : Fin context.original.bits.length)
        (index : Fin (context.q6Moves column).length),
      (T.1 p hp).source = .receiver context (.q6 column index) →
      ∀ (targetColumn : Fin context.original.bits.length)
        (targetIndex : Fin (context.q6Moves targetColumn).length),
      (targetColumn.val < column.val ∨
        (targetColumn.val = column.val ∧ targetIndex.val ≤ index.val)) →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p),
        (T.1 a (lt_of_le_of_lt ha hp)).source =
          .receiver context (.q6 targetColumn targetIndex) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk context column index hsource targetColumn targetIndex bound
    by_cases same : targetColumn.val = column.val ∧ targetIndex.val = index.val
    · have equalColumn : targetColumn = column := Fin.ext same.1
      subst targetColumn
      have equalIndex : targetIndex = index := Fin.ext same.2
      subst targetIndex
      exact ⟨p, le_rfl, hsource⟩
    have earlier : targetColumn.val < column.val ∨
        (targetColumn.val = column.val ∧ targetIndex.val < index.val) := by omega
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have hi := hseedC a href
      rw [hsource] at hi
      obtain ⟨_, _, _, _, _, _, _, _, firstColumn, first⟩ := hi
      rcases earlier with before | ⟨sameColumn, before⟩ <;> omega
    | birth m =>
      obtain ⟨par, hpp, _, he⟩ := hbirthC m href
      rw [hsource] at he
      generalize hps : (restrict T.1 p hp par hpp).source = ps at he
      cases he with
      | receiver _ before _ edge =>
        cases edge with
        | q6 col old current next =>
          have previousBound : targetColumn.val < column.val ∨
              (targetColumn.val = column.val ∧ targetIndex.val ≤ old.val) := by omega
          obtain ⟨a, ha, hs⟩ :=
            ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl
              context column old hps targetColumn targetIndex previousBound
          exact ⟨a, le_trans ha (le_of_lt hpp), hs⟩
        | q6Column oldColumn currentColumn old current next last first =>
          have previousBound : targetColumn.val < oldColumn.val ∨
              (targetColumn.val = oldColumn.val ∧ targetIndex.val ≤ old.val) := by
            by_cases less : targetColumn.val < oldColumn.val
            · exact Or.inl less
            · have equal : targetColumn = oldColumn := Fin.ext (by omega)
              subst targetColumn
              exact Or.inr ⟨rfl, by have h := targetIndex.isLt; omega⟩
          obtain ⟨a, ha, hs⟩ :=
            ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl
              context oldColumn old hps targetColumn targetIndex previousBound
          exact ⟨a, le_trans ha (le_of_lt hpp), hs⟩
      | outgoingReceiver gate _ _ _ target last gateRef firstColumn first =>
        rcases earlier with before | ⟨sameColumn, before⟩ <;> omega

/-- Every exact Q6 source role has a genuine earlier registration before
an actual later receiver role, without position injectivity or completion
of a prospective source path. -/
theorem q6_writer_before_receiver {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (context : ReceiverContext code) (role : ReceiverRole hcode hseed context)
    (hsource : (T.1 p hp).source = .receiver context role)
    (past : 1 ≤ (SourceTransport.receiverIndex role).1)
    (targetColumn : Fin context.original.bits.length)
    (targetIndex : Fin (context.q6Moves targetColumn).length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p),
      (T.1 a (lt_trans ha hp)).source =
        .receiver context (.q6 targetColumn targetIndex) := by
  obtain ⟨terminal, ht, column, index, hs, lastColumn, last⟩ :=
    completed_q6_ancestor T _ p hp rfl context role hsource past
  have bound : targetColumn.val < column.val ∨
      (targetColumn.val = column.val ∧ targetIndex.val ≤ index.val) := by
    by_cases less : targetColumn.val < column.val
    · exact Or.inl less
    · have equal : targetColumn = column := Fin.ext (by have h := targetColumn.isLt; omega)
      subst targetColumn
      exact Or.inr ⟨rfl, by have h := targetIndex.isLt; omega⟩
  obtain ⟨a, ha, source⟩ :=
    q6_index_writer T _ terminal (lt_trans ht hp) rfl context column index hs
      targetColumn targetIndex bound
  exact ⟨a, lt_of_le_of_lt ha ht, source⟩

/-- Exact Q6 writers strictly precede the actual CD source retained by a
current SELECT entry. -/
theorem q6_writer_before_cd {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (context : ReceiverContext code) (index : Fin (context.cdMoves hcode hseed).length)
    (hsource : (T.1 p hp).source = .receiver context (.cd index))
    (targetColumn : Fin context.original.bits.length)
    (targetIndex : Fin (context.q6Moves targetColumn).length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p),
      (T.1 a (lt_trans ha hp)).source =
        .receiver context (.q6 targetColumn targetIndex) :=
  q6_writer_before_receiver T p hp context (.cd index) hsource (by change (1 : Nat) ≤ 7; decide)
    targetColumn targetIndex

end Tile.Construction.Select.Q6IndexedWriters

namespace Tile.Construction.Select.ReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The exact normalized read bit is the actual Q6 transition's written bit. -/
theorem selectWord_get (context : ReceiverContext code)
    (column : Fin context.selectWord.bits.length) :
    context.selectWord.bits.get column =
      (Tile.Construction.Prefix.Transition.step (q6StateBefore context.original.bits column.val)
        (context.original.bits.get (originalColumn context column))).1 := by
  have h := Tile.Construction.Select.OwnClearance.q6Run_getD context.original.bits .head
    column.val (originalColumn context column).isLt
  change context.selectWord.bits.getD column.val false =
    (Tile.Construction.Prefix.Transition.step (q6StateBefore context.original.bits column.val)
      (context.original.bits.getD column.val false)).1 at h
  have originalLt : column.val < context.original.bits.length :=
    (originalColumn context column).isLt
  rw [List.getD_eq_getElem _ _ column.isLt,
    List.getD_eq_getElem _ _ originalLt] at h
  simpa only [List.get_eq_getElem, originalColumn] using h

/-- Both actual driver origins recurse with the same literal -32 shift.
This is independent of control, word contents and valid-column arithmetic. -/
theorem q6_driver_origin_eq (n : Nat) :
    Tile.Construction.Prefix.PrefixReader.q6serDriver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Position.translate (pos (-32) 0 0)
        (Tile.Construction.Prefix.PrefixReader.q6serDriver.origin n) =
      Position.translate (pos (-32) 0 0)
        ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
    exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem q6_stationOrigin_eq_columnOrigin (length column : Nat) :
    stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver length column =
        columnOrigin length column := by
  simp only [columnOrigin, stationOrigin, q6_driver_origin_eq]

/-- The existing full Q6 store move is at the exact SELECT read-strip site. -/
theorem store_read_site (context : ReceiverContext code)
    (column : Fin context.selectWord.bits.length) :
    (selectStoreMove context (originalColumn context column)).1 =
      (context.selectFrame hcode hseed).place
        (Position.translate (columnOrigin context.selectWord.bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard (context.selectWord.bits.get
              column))) := by
  have origins : stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
      context.original.bits.length
      (originalColumn context column).val = columnOrigin context.selectWord.bits.length
          column.val := by
    rw [q6_stationOrigin_eq_columnOrigin]
    simpa only [originalColumn] using
      (congrArg (fun length => columnOrigin length column.val)
        (selectWord_length_eq_original context)).symm
  let output : Bool := (Tile.Construction.Prefix.Transition.step
    (q6StateBefore context.original.bits (originalColumn context column).val)
    (context.original.bits.get (originalColumn context column))).1
  have hbit : output = context.selectWord.bits.get column := by
    exact (selectWord_get context column).symm
  calc
    (selectStoreMove context (originalColumn context column)).1 =
        context.place (Position.translate
          (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
              context.original.bits.length
            (originalColumn context column).val)
          (pos 2 (if output then 17 else 19) 0)) :=
      selectStoreMove_position context (originalColumn context column)
    _ = context.place (Position.translate
          (columnOrigin context.selectWord.bits.length column.val)
          (pos 2 (if output then 17 else 19) 0)) :=
      congrArg (fun origin : Position 3 => context.place
        (Position.translate origin (pos 2 (if output then 17 else 19) 0))) origins
    _ = context.place (Position.translate
          (columnOrigin context.selectWord.bits.length column.val)
          (pos 2 (if context.selectWord.bits.get column then 17 else 19) 0)) :=
      congrArg (fun bit : Bool => context.place (Position.translate
        (columnOrigin context.selectWord.bits.length column.val)
        (pos 2 (if bit then 17 else 19) 0))) hbit
    _ = (context.selectFrame hcode hseed).place
          (Position.translate (columnOrigin context.selectWord.bits.length column.val)
            (Tile.Construction.Passes.Delay.Driver.readGuard (context.selectWord.bits.get
                column))) := by
      rw [Tile.Construction.Select.ChainGeometry.select_frame_place]
      congr 1
      cases written : context.selectWord.bits.get column <;>
        funext axis <;> fin_cases axis <;>
        simp [Position.translate, Tile.Construction.Passes.Delay.Driver.readGuard, pos,
          Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Exact source index, whole-move lookup and site for that literal SELECT
read. This asserts source membership only; actual earlier registration must
still be supplied by the independent Q6-index chronology theorem. -/
theorem read_source_index (context : ReceiverContext code)
    (column : Fin context.selectWord.bits.length) :
    ∃ index : Fin (context.q6Moves (originalColumn context column)).length,
      selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
        (readNeed context.selectWord (context.selectFrame hcode hseed) column)
        (.q6 (originalColumn context column) index) ∧
      (context.q6Moves (originalColumn context column)).get index =
        selectStoreMove context (originalColumn context column) ∧
      ((context.q6Moves (originalColumn context column)).get index).1 =
        (readNeed context.selectWord (context.selectFrame hcode hseed) column).position := by
  obtain ⟨index, same⟩ := List.mem_iff_get.mp
    (selectStoreMove_mem context (originalColumn context column))
  refine ⟨index, ?_, same, ?_⟩
  · exact ⟨rfl, selectWord_get context column, same⟩
  · rw [same]
    exact store_read_site context column

/-- Assembly-facing form: the exact source column/index with its existing
writer permission and position. Actual earlier registration is not assumed. -/
theorem select_read_source (context : ReceiverContext code)
    (column : Fin context.selectWord.bits.length) :
    ∃ sourceColumn : Fin context.original.bits.length,
      ∃ index : Fin (context.q6Moves sourceColumn).length,
        selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
          (readNeed context.selectWord (context.selectFrame hcode hseed) column)
          (.q6 sourceColumn index) ∧
        ((context.q6Moves sourceColumn).get index).1 =
          (readNeed context.selectWord (context.selectFrame hcode hseed) column).position := by
  obtain ⟨index, allowed, _, site⟩ :=
    read_source_index (hcode := hcode) (hseed := hseed) context column
  exact ⟨originalColumn context column, index, allowed, site⟩

end Tile.Construction.Select.ReadGeometry

namespace Tile.Construction.Select.ReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Select.ReadGeometry

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Transport the literal source lookup by the actual receiverSelect
word/frame equations; no different read site or bit is substituted. -/
theorem select_read_source_transport (context : ReceiverContext code)
    (word : WordVersion) (frame : NativeFrame)
    (word_eq : word = context.selectWord)
    (frame_eq : frame = context.selectFrame hcode hseed)
    (column : Fin word.bits.length) :
    ∃ (sourceColumn : Fin context.original.bits.length)
      (index : Fin (context.q6Moves sourceColumn).length),
      selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
        (readNeed word frame column) (.q6 sourceColumn index) ∧
      ((context.q6Moves sourceColumn).get index).1 = (readNeed word frame column).position := by
  subst word frame
  exact select_read_source (hcode := hcode) (hseed := hseed) context column

/-- Every literal current SELECT read has its exact source store role
registered strictly before the actual CD parent retained by EdgeData. -/
theorem select_read_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source) (column : Fin after.word.bits.length) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
      (readNeed after.word after.frame column)) := by
  have first : after.column.val = 0 ∧ after.slot.val = 0 := by
    simpa only [registered, IsEntry] using entry
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := edgeData.2.1 a href
    rw [registered] at hi
    exact (hi : False).elim
  | birth m =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 m href
    rw [registered] at edge
    generalize hps : (prevOf T c hc parent hp).source = ps at edge
    cases edge with
    | receiverSelect context cdIndex _ last word side parity frame firstColumn firstSlot =>
      obtain ⟨sourceColumn, index, allowed, site⟩ :=
        select_read_source_transport context after.word after.frame word frame column
      obtain ⟨a, ha, hsource⟩ :=
        Tile.Construction.Select.Q6IndexedWriters.q6_writer_before_cd
          T parent (hc ▸ hp) context cdIndex hps sourceColumn index
      have earlier : history.rank a < history.rank c := lt_trans ha hp
      let recipe : Recipe code hcode hseed
          (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
          (readNeed after.word after.frame column) :=
        .selectReceiver context _ _ (.q6 sourceColumn index) allowed
          word side parity frame site
      refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
      · intro source eq
        change some (AuthSource.receiver context (.q6 sourceColumn index)) = some source at eq
        cases eq
        exact ⟨a, earlier, hsource⟩
      · intro source member
        change source ∈ [] at member
        simp only [List.not_mem_nil] at member
    | selectStation before _ oldChoice newChoice edge choiceStep =>
      obtain ⟨_, _, _, _, advance⟩ := Tile.Construction.Invariant.SourceAncestry.stationEdge_facts
          edge
      rcases advance with ⟨slot, _⟩ | ⟨_, nextColumn, _⟩ <;> omega

/-- A read-tagged member is exactly its literal unchanged strip element. -/
theorem strip_read_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (column : Nat) (bit : Bool)
    (kind : need.kind = .read column bit) :
    ∃ sourceColumn : Fin word.bits.length, need = readNeed word frame sourceColumn := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨sourceColumn, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact ⟨sourceColumn, rfl⟩
    · cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> cases kind

/-- The exact requested read-tagged index of the unchanged SELECT needs. -/
theorem select_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).length)
    (column : Nat) (bit : Bool)
    (kind : ((needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i).kind =
      .read column bit) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
      ((needs hcode hseed
        (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i)) := by
  have member : (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i ∈
      needs hcode hseed
        (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i ∈
      strip after.word after.frame := by
    simpa only [needs] using member
  obtain ⟨sourceColumn, same⟩ := strip_read_eq _ _ inStrip column bit kind
  rw [same]
  exact select_read_cover T c hc reg edgeData after choice registered entry sourceColumn

end Tile.Construction.Select.ReadCover



end

-- source: Tile.Construction.Select.PhaseZeroReturnCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Select.PhaseZeroReturnCover

namespace Tile.Construction.Select.ReturnGuardGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.BtermLiftJ

noncomputable section

/-- Literal source-origin arithmetic, with the valid-column bound retained. -/
theorem columnOrigin_eq (length column : Nat) (hcol : column < length) :
    columnOrigin length column = pos (32 * (column : Int)) 0 0 := by
  have hsub : (length - 1 - column : Nat) + column = length - 1 :=
    Nat.sub_add_cancel (by omega)
  have hi : ((length - 1 - column : Nat) : Int) + (column : Int) =
      ((length - 1 : Nat) : Int) := by exact_mod_cast hsub
  funext axis
  fin_cases axis <;>
    simp [columnOrigin, stationOrigin, Position.translate,
      Tile.Construction.Passes.Driver.Driver.origin_apply,
          Tile.Construction.Passes.Delay.Driver.driver, pos] <;> omega

end

end Tile.Construction.Select.ReturnGuardGeometry

namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Select.PhaseZeroReturnCover



end

-- source: Tile.Construction.Select.ExitCapCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitCapGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Select.ChainGeometry

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The actual normalized word retains the actual delivered length. -/
theorem working_length (context : ReceiverContext code) :
    context.workingWord.length = context.C + 2 := by
  unfold ReceiverContext.workingWord
  rw [Tile.Construction.Invariant.FirstDecodeChronology.q6Run_length, context.word_eq]
  exact context.fields.full_length

/-- A demanded existing M component is retained in the original recursion. -/
theorem mtail_middle : ∀ (n column : Nat), column ≤ n →
    ∃ before after : List (Tile.Construction.Prefix.Q6serGen.CKind × Int),
      Tile.Construction.Chain.Chain.mtail n = before ++ (.M, (column : Int)) :: after
  | 0, column, bound => by
      have zero : column = 0 := by omega
      subst column
      exact ⟨[], [(.HE, 1)], rfl⟩
  | n+1, column, bound => by
      by_cases last : column = n+1
      · subst column
        exact ⟨[], Tile.Construction.Chain.Chain.mtail n, rfl⟩
      · obtain ⟨before, after, pieces⟩ := mtail_middle n column (by omega)
        exact ⟨(.M, ((n+1 : Nat) : Int)) :: before, after, by
          simp only [Tile.Construction.Chain.Chain.mtail, pieces, List.cons_append]⟩

/-- Two fixed projections of existing source components, without stock search. -/
theorem middle_exit_get (side : Fin 4) (column : Int) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.pmS side (.M, column)).map Prod.fst)[27]? =
      some (pos (32 * column + 31) 19 0) := by rfl

theorem first_cap_get (side : Fin 4) (column : Int) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.pmS side (.F, column)).map Prod.fst)[25]? =
      some (pos (32 * column + 31) 18 1) := by rfl

/-- Exact M27 source index, full move and position at the demanded column. -/
theorem middle_component (context : ReceiverContext code) (column : Nat)
    (bound : column ≤ context.C) :
    ∃ index : Fin context.chainMoves.length,
      chainPieceWriter context .M (column : Int) 27 index ∧
        (context.chainMoves.get index).1 =
          context.place (pos (32 * (column : Int) + 31) 19 0) := by
  obtain ⟨pre, post, split⟩ := mtail_middle context.C column bound
  let before : List (Tile.Construction.Prefix.Q6serGen.CKind × Int) :=
    [(.P, (context.C : Int)+2), (.F, (context.C : Int)+1)] ++ pre
  let after := post ++
    (Tile.Construction.Chain.Chain.qtail 2 context.C ++
        Tile.Construction.Chain.Chain.wtail context.C context.M)
  have pieces : receiverChainPieces context = before ++ (.M, (column : Int)) :: after := by
    dsimp only [receiverChainPieces, before, after]
    rw [split]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have slot := middle_exit_get context.side (column : Int)
  rw [List.getElem?_map] at slot
  cases hslot : (Tile.Construction.Prefix.ProbeTailDrivers.pmS context.side
      (.M, (column : Int)))[27]? with
  | none => simp only [hslot, Option.map_none, reduceCtorEq] at slot
  | some move =>
    have position : move.1 = pos (32 * (column : Int)+31) 19 0 := by
      simpa only [hslot, Option.map_some, Option.some.injEq] using slot
    obtain ⟨index, writer, moveEq⟩ :=
      chain_component_index context .M (column : Int) 27 before after pieces move hslot
    exact ⟨index, writer, by rw [moveEq]; exact congrArg context.place position⟩

/-- Exact F25 source index, with its original C+1 component column. -/
theorem first_component (context : ReceiverContext code) :
    ∃ index : Fin context.chainMoves.length,
      chainPieceWriter context .F ((context.C : Int)+1) 25 index ∧
        (context.chainMoves.get index).1 =
          context.place (pos (32 * ((context.C : Int)+1) + 31) 18 1) := by
  let before : List (Tile.Construction.Prefix.Q6serGen.CKind × Int) := [(.P, (context.C : Int)+2)]
  let after := Tile.Construction.Chain.Chain.mtail context.C ++
    (Tile.Construction.Chain.Chain.qtail 2 context.C ++
        Tile.Construction.Chain.Chain.wtail context.C context.M)
  have pieces : receiverChainPieces context =
      before ++ (.F, (context.C : Int)+1) :: after := rfl
  have slot := first_cap_get context.side ((context.C : Int)+1)
  rw [List.getElem?_map] at slot
  cases hslot : (Tile.Construction.Prefix.ProbeTailDrivers.pmS context.side
      (.F, (context.C : Int)+1))[25]? with
  | none => simp only [hslot, Option.map_none, reduceCtorEq] at slot
  | some move =>
    have position : move.1 = pos (32 * ((context.C : Int)+1)+31) 18 1 := by
      simpa only [hslot, Option.map_some, Option.some.injEq] using slot
    obtain ⟨index, writer, moveEq⟩ :=
      chain_component_index context .F ((context.C : Int)+1) 25 before after pieces move hslot
    exact ⟨index, writer, by rw [moveEq]; exact congrArg context.place position⟩

/-- Every literal SELECT exit has the exact allowed CHAIN component and site. -/
theorem select_exit_component (context : ReceiverContext code)
    (column : Fin context.workingWord.length) :
    ∃ index : Fin context.chainMoves.length,
      selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
        ⟨.exit column.val (decide (column.val+1 = context.workingWord.length)),
          (context.selectFrame hcode hseed).place
            (Position.translate (columnOrigin context.workingWord.length column.val)
              (Tile.Construction.Passes.Delay.Driver.exitGuard
                (decide (column.val+1 = context.workingWord.length))))⟩ (.chain index) ∧
        (context.chainMoves.get index).1 =
          (context.selectFrame hcode hseed).place
            (Position.translate (columnOrigin context.workingWord.length column.val)
              (Tile.Construction.Passes.Delay.Driver.exitGuard
                (decide (column.val+1 = context.workingWord.length)))) := by
  have length := working_length context
  by_cases final : column.val+1 = context.workingWord.length
  · have col : column.val = context.C+1 := by omega
    obtain ⟨index, writer, position⟩ := first_component context
    refine ⟨index, ?_, ?_⟩
    · simpa only [final, decide_true, selectReceiverWriter] using
        (show column.val+1 = context.workingWord.length ∧ column.val = context.C+1 ∧
          chainPieceWriter context .F ((context.C : Int)+1) 25 index from ⟨final, col, writer⟩)
    · rw [position, select_frame_place,
        Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ column.isLt]
      simp only [final, decide_true]
      congr 1
      rw [col]
      funext axis
      fin_cases axis <;>
        simp [Position.translate, pos, Tile.Construction.Passes.Delay.Driver.exitGuard,
          Matrix.vecHead, Matrix.vecTail] <;> ring
  · have bound : column.val ≤ context.C := by omega
    obtain ⟨index, writer, position⟩ := middle_component context column.val bound
    refine ⟨index, ?_, ?_⟩
    · simpa only [final, decide_false, selectReceiverWriter] using
        (show column.val+1 < context.workingWord.length ∧
          chainPieceWriter context .M (column.val : Int) 27 index from ⟨by omega, writer⟩)
    · rw [position, select_frame_place,
        Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ column.isLt]
      simp only [final, decide_false]
      congr 1
      funext axis
      fin_cases axis <;>
        simp [Position.translate, pos, Tile.Construction.Passes.Delay.Driver.exitGuard,
          Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The literal SELECT cap uses the same retained F25 component as the final exit. -/
theorem select_cap_component (context : ReceiverContext code) :
    ∃ index : Fin context.chainMoves.length,
      selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
        ⟨.cap, (context.selectFrame hcode hseed).place
          (Position.translate
            (columnOrigin context.workingWord.length (context.workingWord.length-1))
            (pos 31 1 1))⟩ (.chain index) ∧
        (context.chainMoves.get index).1 =
          (context.selectFrame hcode hseed).place
            (Position.translate
              (columnOrigin context.workingWord.length (context.workingWord.length-1))
              (pos 31 1 1)) := by
  have length := working_length context
  have bound : context.workingWord.length-1 < context.workingWord.length := by omega
  have col : context.workingWord.length-1 = context.C+1 := by omega
  obtain ⟨index, writer, position⟩ := first_component context
  refine ⟨index, writer, ?_⟩
  rw [position, select_frame_place,
    Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq _ _ bound, col]
  congr 1
  funext axis
  fin_cases axis <;>
    simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail] <;> ring

end Tile.Construction.Select.ExitCapGeometry

namespace Tile.Construction.Select.ExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every exit/cap member of the actual SELECT strip has its own actual
strictly earlier M27/F25 registration, with the exact unchanged need. -/
theorem select_exit_cap_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source)
    (need : Need) (member : need ∈ strip after.word after.frame)
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩) need) := by
  have first : after.column.val = 0 ∧ after.slot.val = 0 := by
    simpa only [registered, IsEntry] using entry
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := edgeData.2.1 a href
    rw [registered] at hi
    exact (hi : False).elim
  | birth m =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 m href
    rw [registered] at edge
    generalize hps : (prevOf T c hc parent hp).source = ps at edge
    cases edge with
    | receiverSelect context cdIndex _ last word side parity frame column slot =>
      have cover : ∀ (need : Need) (index : Fin context.chainMoves.length),
          selectReceiverWriter (context := context) (hcode := hcode) (hseed := hseed)
            need (.chain index) →
          (context.chainMoves.get index).1 = need.position →
          Nonempty (SourceCover (prevOf T c hc)
            (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩) need) := by
        intro need index allowed site
        obtain ⟨a, ha, hsource⟩ :=
          Tile.Construction.Select.ChainSourceWriters.chain_writer_before_cd
            T parent (hc ▸ hp) context cdIndex hps index
        have earlier : history.rank a < history.rank c := lt_trans ha hp
        let recipe : Recipe code hcode hseed
            (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩) need :=
          .selectReceiver context _ need (.chain index) allowed word side parity frame site
        refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
        · intro source eq
          change some (AuthSource.receiver context (.chain index)) = some source at eq
          cases eq
          exact ⟨a, earlier, hsource⟩
        · intro source member
          change source ∈ [] at member
          simp only [List.not_mem_nil] at member
      rw [word, frame] at member
      unfold strip at member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
        rcases atColumn with rfl | rfl
        · exact kind.elim
        · obtain ⟨index, allowed, site⟩ :=
            Tile.Construction.Select.ExitCapGeometry.select_exit_component
              (hcode := hcode) (hseed := hseed) context column
          exact cover _ index allowed site
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · obtain ⟨index, allowed, site⟩ :=
            Tile.Construction.Select.ExitCapGeometry.select_cap_component
              (hcode := hcode) (hseed := hseed) context
          exact cover _ index allowed site
        · exact kind.elim
        · exact kind.elim
    | selectStation before _ oldChoice newChoice edge choiceStep =>
      obtain ⟨_, _, _, _, advance⟩ := Tile.Construction.Invariant.SourceAncestry.stationEdge_facts
          edge
      rcases advance with ⟨slot, _⟩ | ⟨_, nextColumn, _⟩ <;> omega

/-- Exact indexed interface for any exit/cap branch of unchanged SELECT needs. -/
theorem select_exit_cap_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source = .selectStation after choice)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).length)
    (kind : match ((needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i).kind with
      | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)
      ((needs hcode hseed
        (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i)) := by
  have member : (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i ∈
      needs hcode hseed
        (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed
      (.select ⟨after.word, after.side, after.odd, after.frame, after.frame_eq⟩)).get i ∈
      strip after.word after.frame := by
    simpa only [needs] using member
  exact select_exit_cap_mem_cover T c hc reg edgeData after choice registered entry _ inStrip kind

end Tile.Construction.Select.ExitCapCover



end

-- source: Tile.Construction.Select.EntryRecipeCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.EntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length=1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The immediate raw predecessor of an actual SELECT entry is its
literal last CD move; that exact earlier registration is the writer. -/
theorem select_parent_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source=.selectStation after choice)
    (entry : IsEntry reg.source) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)
      ⟨.parent,after.frame.place (pos (-1) 1 0)⟩) := by
  have first : after.column.val=0 ∧ after.slot.val=0 := by
    simpa only [registered,IsEntry] using entry
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := hedge.2.1 a href
    rw [registered] at hi
    exact (hi : False).elim
  | birth m =>
    obtain ⟨parent,hp,_,edge⟩ := hedge.2.2 m href
    rw [registered] at edge
    generalize hps : (prevOf T c hc parent hp).source=ps at edge
    cases edge with
    | receiverSelect context index _ last word side parity frame column slot =>
      have site : ((context.cdMoves hcode hseed).get index).1 =
          after.frame.place (pos (-1) 1 0) := by
        rw [frame]
        exact Tile.Construction.Tower.PredSeams.cdSelectSeam context index last
      let recipe : Recipe code hcode hseed
          (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)
          ⟨.parent,after.frame.place (pos (-1) 1 0)⟩ :=
        .selectReceiver context _ _ (.cd index) last word side parity frame site
      refine ⟨{recipe := recipe,writer := ?_,auxiliary := ?_}⟩
      · intro source eq
        change some (AuthSource.receiver context (.cd index))=some source at eq
        cases eq
        exact ⟨parent,hp,hps⟩
      · intro source member
        change source∈[] at member
        simp only [List.not_mem_nil] at member
    | selectStation before _ oldChoice newChoice edge choiceStep =>
      obtain ⟨_,_,_,_,advance⟩ := Tile.Construction.Invariant.SourceAncestry.stationEdge_facts edge
      rcases advance with ⟨slot,_⟩ | ⟨_,nextColumn,_⟩ <;> omega

/-- The exact indexed parent need of the unchanged SELECT strip. -/
theorem select_parent_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source=.selectStation after choice)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).length)
    (kind : ((needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i).kind=.parent) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)
      ((needs hcode hseed
        (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i)) := by
  have member := List.get_mem (needs hcode hseed
    (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)) i
  have inStrip : (needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i ∈
        strip after.word after.frame := by simpa only [needs] using member
  rw [Tile.Construction.Select.PhaseZeroParentCover.strip_parent_eq _ _ inStrip kind]
  exact select_parent_cover T c hc reg hedge after choice registered entry

/-- The five original strip tags exclude receiver-cut needs. -/
theorem strip_not_cut (word : WordVersion) (frame : NativeFrame) {need : Need}
    (member : need∈strip word frame) : need.kind≠.cut := by
  intro kind
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column,_,here⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl <;> cases kind
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> cases kind

/-- All five needs of every actual SELECT entry have exact earlier
source recipes, with no writer or completion premise. -/
theorem select_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : SelectStationRole) (choice : Option EntryRef)
    (registered : reg.source=.selectStation after choice)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).length) :
    Nonempty (SourceCover (prevOf T c hc)
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)
      ((needs hcode hseed
        (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i)) := by
  cases kind : ((needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i).kind with
  | read column bit =>
    exact Tile.Construction.Select.ReadCover.select_read_branch T c hc reg hedge after choice
        registered entry i
      column bit kind
  | exit column final =>
    exact Tile.Construction.Select.ExitCapCover.select_exit_cap_branch T c hc reg hedge after choice
      registered entry i (by rw [kind]; trivial)
  | cap =>
    exact Tile.Construction.Select.ExitCapCover.select_exit_cap_branch T c hc reg hedge after choice
      registered entry i (by rw [kind]; trivial)
  | stop =>
    exact Tile.Construction.Select.StopCover.select_stop_branch T c hc reg hedge after choice
        registered entry i kind
  | parent => exact select_parent_branch T c hc reg hedge after choice registered entry i kind
  | cut =>
    have member := List.get_mem (needs hcode hseed
      (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)) i
    have inStrip : (needs hcode hseed
        (.select ⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩)).get i ∈
          strip after.word after.frame := by simpa only [needs] using member
    exact False.elim (strip_not_cut _ _ inStrip kind)

/-- The complete SELECT family in the original EntryRecipeCover binders.
The source role is recovered from the actual stage and entry proofs. -/
theorem select_family_cover_proof {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source) (data : SelectStage)
    (hstage : stage reg.source=some (.select data))
    (i : Fin (needs hcode hseed (.select data)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.select data)
      ((needs hcode hseed (.select data)).get i)) := by
  cases registered : reg.source with
  | selectStation after choice =>
    have hd : (⟨after.word,after.side,after.odd,after.frame,after.frame_eq⟩ :
        SelectStage)=data := by
      simpa only [registered,stage,Option.some.injEq,Stage.select.injEq] using hstage
    subst data
    exact select_entry_cover T c hc reg hedge after choice registered entry i
  | selectReturn after choice => simp only [registered,IsEntry] at entry
  | receiver context role => cases role <;> simp [registered,stage] at hstage
  | dispatch after =>
    rw [registered,stage_dispatch] at hstage
    cases hs : after.source <;> simp [hs,dStage] at hstage
  | outgoing after => simp [registered,stage] at hstage

end

end Tile.Construction.Select.EntryRecipeCover



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.EntryRecipeCover in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Cbp.MaterialStep in
open Tile.Construction.Passes.Out.OutgoingSource in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (entry : IsEntry reg.source) (data : SelectStage)
    (hstage : stage reg.source=some (.select data))
    (i : Fin (needs hcode hseed (.select data)).length),
    Nonempty (SourceCover (prevOf T c hc) (.select data)
      ((needs hcode hseed (.select data)).get i)) :=
  @Tile.Construction.Select.EntryRecipeCover.select_family_cover_proof
end
