-- Prove2me | solution 1 for Tile.Construction.Tower.Sites.TowerData.cneed_lvl
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T15:25:39.353891+00:00
-- url     : https://prove2.me/submissions/5c5a9bac-c91a-45cf-8b10-57768e104cf7

import Definitions.hex_ce.hex_46.Def_Tile_Construction_Tower_HseExtraction_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

/-- **Every registered SELECT station has a receiver C′/D′ ancestor** whose SELECT data it
carries. -/
theorem select_station_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        Anc raw src child ∧ (ancestry.registration src).source = .receiver context (.cd index) ∧
        role.word = context.selectWord ∧ role.side = context.selectSide ∧ role.odd = false ∧
        role.frame = context.selectFrame hcode hseed := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, Relation.ReflTransGen.single hpc, hps, word, side,
          parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := stationEdge_facts edge
        obtain ⟨src, context, index, hanc, hreg, hw', hs', ho', hf'⟩ :=
          ih _ hlt parent rfl before oldChoice hps
        exact ⟨src, context, index, hanc.tail hpc, hreg, hw.symm.trans hw', hs.symm.trans hs',
          ho.symm.trans ho', hf.symm.trans hf'⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Tower.Height
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Classical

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

namespace TowerData

variable (T : TowerData code hcode hseed)

theorem lvl_receiver (c : ReceiverContext code) (r : ReceiverRole hcode hseed c) :
    T.lvl (.receiver c r) = T.recvLvl c := rfl

end TowerData

end

end Tile.Construction.Tower.Sites



end

-- source: Tile.Construction.Tower.Levels
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.ReferenceOwner

open Classical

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

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- A registered SELECT entry descends from a C′/D′ record whose context
reached its claim; the SELECT receiver writer belongs to that context. -/
theorem selectReceiver_lvl {N : ℕ} {e v : T.Occ N} {context : ReceiverContext code}
    {data : SourceMaterial.SelectStage} {writer : ReceiverRole hcode hseed context}
    (hword : data.word = context.selectWord)
    (hstage : SourceMaterial.stage (T.reg N e) = some (.select data))
    (hentry : SourceMaterial.IsEntry (T.reg N e))
    (hv : T.reg N v = .receiver context writer) :
    T.recvLvl context ≤ T.hgt context.receiver := by
  rcases he : T.reg N e with _ | ⟨role,ch⟩ | ⟨role,ch⟩ | _ | _
  · rw [he] at hstage
    rename_i c r
    cases r <;> simp [SourceMaterial.stage] at hstage
  · rw [he] at hstage
    simp only [SourceMaterial.stage,Option.some.injEq,SourceMaterial.Stage.select.injEq] at hstage
    have hrw : role.word = context.selectWord := by rw [← hword,← hstage]
    obtain ⟨src,c',index,-,hsrc,hw',-⟩ :=
      Tile.Construction.Invariant.SourceAncestry.select_station_ancestor (T.cs N).ancestry e role ch
          he
    have hsrc' : T.reg N src = .receiver c' (.cd index) := hsrc
    have hsel : context.selectWord = c'.selectWord := hrw.symm.trans hw'
    have hhead : context.head = c'.head := congrArg WordVersion.anchor hsel
    obtain ⟨h1,-,⟨col1,idx1,hq1,-⟩,hh1,-⟩ :=
      Tile.Construction.Progress.ReceiverIdentity.receiver_head_root (T.cs N).ancestry (show
        ((T.cs N).ancestry.registration v).source = .receiver context writer from hv)
    obtain ⟨h2,-,⟨col2,idx2,hq2,-⟩,hh2,-⟩ :=
      Tile.Construction.Progress.ReceiverIdentity.receiver_head_root (T.cs N).ancestry hsrc
    have h12 : h1 = h2 := T.rk_injective (by
      have := (hh1.symm.trans hhead).trans hh2
      injection this)
    subst h12
    rw [hq1] at hq2
    simp only [AuthSource.receiver.injEq] at hq2
    obtain ⟨rfl,-⟩ := hq2
    have := T.sender_le_of_afterClaim src hsrc' trivial
    rw [T.lvl_receiver] at this
    rw [this]
  · rw [he] at hentry
    exact hentry.elim
  · rw [he] at hstage
    rename_i role
    rcases role with ⟨ref,parent,source,index,choice,choiceEq⟩
    cases source <;> simp [SourceMaterial.stage] at hstage
  · rw [he] at hstage
    simp [SourceMaterial.stage] at hstage

theorem realized_writer_lvl {N : ℕ} {e : T.Occ N} {own : Position 2}
    {Tg : SourceMaterial.Stage code} {need : SourceMaterial.Need}
    (q : SourceMaterial.Recipe code hcode hseed Tg need)
    (z : SourceMaterial.Realized (T.cs N).ancestry e own q)
    (hstage : SourceMaterial.stage (T.reg N e) = some Tg)
    (hentry : SourceMaterial.IsEntry (T.reg N e))
    {src : AuthSource code hcode hseed} (hs : q.writer = some src) :
    T.lvl src ≤ T.stageLvl Tg := by
  cases q with
  | receiver context phase need writer allowed site =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    exact le_refl _
  | selectReceiver context data need writer allowed word side parity frame site =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    have hv := (z.writer _ rfl).source_eq
    change T.reg N (z.writer _ rfl).occurrence = _ at hv
    rw [T.lvl_receiver]
    change T.recvLvl context ≤ T.hgt data.word.sender
    rw [word]
    exact T.selectReceiver_lvl word hstage hentry hv
  | incoming context phase need allowed gate writer target last gateRef sameSource =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    have hreg := z.auxiliary (.outgoing gate) (List.mem_singleton_self _)
    have hcb := ((T.cs N).ancestry.registration hreg.occurrence).choice_bound
    change (T.reg N hreg.occurrence).ChoiceBound _ _ at hcb
    have hsrc : T.reg N hreg.occurrence = .outgoing gate := hreg.source_eq
    rw [hsrc] at hcb
    obtain ⟨href,-,-⟩ := hcb
    change T.hgt writer.source.context.word.sender ≤ T.recvLvl context
    rw [T.recvLvl_birth (gateRef.trans href),sameSource,← handoff_q6_sender target]
    exact le_max_right _ _
  | seed => simp [SourceMaterial.Recipe.writer] at hs
  | dispatchPrevious root phase need writer previous site =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    change T.hgt writer.owner ≤ T.hgt root.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.dispatch_owner_root]
    rcases writer with ⟨ref,parent,source,index,choice,choiceEq⟩
    cases phase <;> cases source <;> simp only [SourceMaterial.DispatchPrecedes] at previous <;>
      first | exact previous.elim | (obtain ⟨rfl,-⟩ := previous; exact le_refl
                                      _) | (obtain ⟨rfl,-,-⟩ := previous; exact le_refl _)
  | selectPhaseZero root phase need zero final choice writer allowed word owner =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    change _ ≤ T.hgt root.word.sender
    cases writer with
    | selectStation role ch =>
      obtain ⟨hw,-⟩ := allowed
      change T.hgt role.word.sender ≤ _
      rw [hw,owner]
    | selectReturn role ch =>
      obtain ⟨hw,-⟩ := allowed
      change T.hgt role.word.sender ≤ _
      rw [hw,owner]
    | _ => exact allowed.elim
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame
      allowed =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    change T.hgt writer.owner ≤ T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.dispatch_owner_root,word]
    rcases writer with ⟨ref,parent,source,index,choice,choiceEq⟩
    cases source <;> simp only [SourceMaterial.FanWriter] at allowed <;>
      first | exact allowed.elim | (subst allowed; exact le_refl _)
  | outgoing context frame need gate writer target last sameSource =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    change T.hgt writer.source.context.word.sender ≤ T.hgt context.word.sender
    rw [sameSource,Tile.Construction.Progress.OwnerDescent.handoff_sender target]
  | delayFinal context frame need gate writer run deposit source target last allowed =>
    simp only [SourceMaterial.Recipe.writer,Option.some.injEq] at hs
    subst hs
    change T.hgt writer.source.context.word.sender ≤ T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.handoff_sender target,source]
    rcases writer with ⟨ref,parent,wsource,frame',fe,nw,idx,ch,ce⟩
    cases wsource <;> simp only [SourceMaterial.DelayWriter] at allowed <;>
      first | exact allowed.elim | (obtain ⟨h,-⟩ := allowed; simp only
                                      [SourcePiece.context,DelayRun.word,h,le_refl])

theorem realized_aux_lvl {N : ℕ} {e : T.Occ N} {own : Position 2}
    {Tg : SourceMaterial.Stage code} {need : SourceMaterial.Need}
    (q : SourceMaterial.Recipe code hcode hseed Tg need)
    (z : SourceMaterial.Realized (T.cs N).ancestry e own q)
    {src : AuthSource code hcode hseed} (hs : src ∈ q.auxiliary) :
    T.lvl src ≤ T.stageLvl Tg := by
  cases q with
  | incoming context phase need allowed gate writer target last gateRef sameSource =>
    simp only [SourceMaterial.Recipe.auxiliary,List.mem_singleton] at hs
    subst hs
    have hreg := z.auxiliary (.outgoing gate) (List.mem_singleton_self _)
    have hcb := ((T.cs N).ancestry.registration hreg.occurrence).choice_bound
    change (T.reg N hreg.occurrence).ChoiceBound _ _ at hcb
    have hsrc : T.reg N hreg.occurrence = .outgoing gate := hreg.source_eq
    rw [hsrc] at hcb
    obtain ⟨href,-,-⟩ := hcb
    change T.hgt gate.source.context.word.sender ≤ T.recvLvl context
    rw [T.recvLvl_birth (gateRef.trans href),← handoff_q6_sender target]
    exact le_max_right _ _
  | selectPhaseZero root phase need zero final choice writer allowed word owner =>
    simp only [SourceMaterial.Recipe.auxiliary,List.mem_singleton] at hs
    subst hs
    change T.hgt final.word.sender ≤ T.hgt root.word.sender
    rw [owner]
  | fanOutgoing context frame need gate writer root live bay source word =>
    simp only [SourceMaterial.Recipe.auxiliary,List.mem_singleton] at hs
    subst hs
    change T.hgt gate.owner ≤ T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.dispatch_owner_root,source,word]
    rfl
  | outgoing context frame need gate writer target =>
    simp only [SourceMaterial.Recipe.auxiliary,List.mem_singleton] at hs
    subst hs
    change T.hgt gate.source.context.word.sender ≤ T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.handoff_sender target]
  | delayFinal context frame need gate writer run deposit source target =>
    simp only [SourceMaterial.Recipe.auxiliary,List.mem_singleton] at hs
    subst hs
    change T.hgt gate.source.context.word.sender ≤ T.hgt context.word.sender
    rw [Tile.Construction.Progress.OwnerDescent.handoff_sender target]
  | _ => simp [SourceMaterial.Recipe.auxiliary] at hs

theorem regNeed_lvl {N : ℕ} {e : T.Occ N} {own : Position 2} {s : AuthSource code hcode hseed}
    {v : SourceMaterial.RegisteredEarlier (T.cs N).ancestry e own s} {z : T.Occ N}
    (h : T.RegNeed v z) : T.lvl (T.reg N z) ≤ T.lvl s := by
  rcases h with rfl | ⟨dc,cell,mem,-,h⟩
  · have : T.reg N v.occurrence = s := v.source_eq
    rw [this]
  · exact le_trans (T.atom_lvl dc cell mem h) (T.hgt_owner_le_lvl s)

theorem cneed_lvl_proof {N : ℕ} {w z e : T.Occ N} (h : T.CNeed N w z e) :
    T.lvl (T.reg N z) ≤ T.lvl (T.reg N e) ∧ T.lvl (T.reg N e) = T.lvl (T.reg N w) := by
  obtain ⟨Tg,hT,he,i,hh⟩ := h
  set m := (T.cs N).materials.material w Tg hT
  have hent : T.lvl (T.reg N e) = T.lvl (T.reg N w) := by rw [← he]; exact T.entry_lvl hT
  refine ⟨?_,hent⟩
  have hstage : SourceMaterial.stage (T.reg N m.entry) = some Tg := m.sameStage
  have hlvlE : T.lvl (T.reg N m.entry) = T.stageLvl Tg := T.lvl_of_stage hstage
  rw [← he,hlvlE]
  rcases hh with ⟨src,hs,h⟩ | ⟨src,hs,h⟩
  · exact le_trans (T.regNeed_lvl h)
      (T.realized_writer_lvl (m.recipe i) (m.realized i) hstage m.first hs)
  · exact le_trans (T.regNeed_lvl h) (T.realized_aux_lvl (m.recipe i) (m.realized i) hs)

end TowerData

end

end Tile.Construction.Tower.Sites



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Tower in
open Tile.Construction.Tower.Sites in
open Tile.Construction.Tower.Sites.TowerData in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Prefix.DecoderWitness in
open Tile.Construction.Tower.ReferenceOwner in
open Classical in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (T : TowerData code hcode hseed) {N : ℕ} {w z e : T.Occ N} (h : T.CNeed N w z e),
    T.lvl (T.reg N z) ≤ T.lvl (T.reg N e) ∧ T.lvl (T.reg N e) = T.lvl (T.reg N w) :=
  @Tile.Construction.Tower.Sites.TowerData.cneed_lvl_proof
end
