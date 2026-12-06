-- Prove2me | solution 1 for Tile.Construction.Tower.Sites.TowerData.material_cocone
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:07:34.623338+00:00
-- url     : https://prove2.me/submissions/c2b09a28-b5ae-4918-b0cc-d28d49c30671

import Definitions.hex_3a.hex_86.Def_Tile_Construction_Tower_EmbeddingEarly
import Theorems.hex_d8.hex_ce.Thm_Tile_Construction_Tower_Sites_TowerData_decoration_cocone
import Definitions.hex_0f.hex_de.Def_Tile_Construction_Tower_PullbackAncestry

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem WordVersion.reindex_comp (f g : Nat → Nat) (word : WordVersion) :
    word.reindex (g ∘ f) = (word.reindex f).reindex g := by
  cases word with
  | mk sender anchor job version bits => cases anchor <;> rfl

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

-- source: Tile.Construction.Tower.LineageTransport
section

set_option autoImplicit false

namespace Tile.Construction.Tower.LineageTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

open Tile.Construction.Prefix.Source.SourceTransport

/-- Reindexing only changes the two rooted references, not native moves. -/
theorem dispatchRoot_comp (f g : Nat → Nat) (root : Dispatch.Root) :
    dispatchRoot (g ∘ f) root = dispatchRoot g (dispatchRoot f root) := by
  cases root <;> cases_type* WordVersion <;> cases_type* EntryRef <;> rfl

theorem outgoingPiece_comp (f g : Nat → Nat) (piece :
    Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) :
    outgoingPiece (g ∘ f) piece = outgoingPiece g (outgoingPiece f piece) := by
  cases piece <;> (try cases_type* DelayRun) <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem dispatchPiece_comp (f g : Nat → Nat) (piece : Dispatch.SourcePiece) :
    dispatchPiece (g ∘ f) piece = dispatchPiece g (dispatchPiece f piece) := by
  cases piece <;> cases_type* Dispatch.Root <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem pendingOut_iff (f : Nat → Nat)
    (a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) :
    PendingOutgoing f a b ↔
      (∃ v : OutView,
        outView a.source = some v ∧
        outView b.source = some (outViewReindex f v)) ∧
      a.choice = none ∧ b.choice = none ∧
      (a.source.moves a.frame.turn).take (a.index.val + 1) =
        (b.source.moves b.frame.turn).take (b.index.val + 1) := by
  rcases a with ⟨ar, ap, sa, fa, fca, nwa, ia, cha, cea⟩
  rcases b with ⟨br, bp, sb, fb, fcb, nwb, ib, chb, ceb⟩
  -- Eliminate non-station sources before splitting the other source.
  -- Only the station/station leaf needs tuple injectivity.
  cases sa <;> try (solve | simp only [PendingOutgoing,outView,reduceCtorEq,
    false_and,and_false,exists_false])
  all_goals cases sb <;>
    simp [PendingOutgoing, outView, outViewReindex,
      Prod.mk.injEq, eq_comm, and_assoc, and_left_comm, and_comm]

theorem pendingDisp_iff (f : Nat → Nat)
    (a b : Dispatch.Occurrence) :
    PendingDispatch f a b ↔
      (∃ v : DispView,
        dispView a.source = some v ∧
        dispView b.source = some (dispViewReindex f v)) ∧
      a.choice = none ∧ b.choice = none ∧
      a.source.moves.take (a.index.val + 1) =
        b.source.moves.take (b.index.val + 1) := by
  rcases a with ⟨ar, ap, sa, ia, cha, cea⟩
  rcases b with ⟨br, bp, sb, ib, chb, ceb⟩
  cases sa <;> cases sb <;>
    simp [PendingDispatch, dispView, dispViewReindex,
      Prod.mk.injEq, eq_comm, and_assoc, and_left_comm, and_comm]

theorem outView_piece (f : Nat → Nat)
    (p : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) :
    outView (outgoingPiece f p) =
      (outView p).map (outViewReindex f) := by
  cases p <;> rfl

theorem dispView_piece (f : Nat → Nat) (p : Dispatch.SourcePiece) :
    dispView (dispatchPiece f p) =
      (dispView p).map (dispViewReindex f) := by
  cases p <;> rfl

theorem outViewReindex_comp (f g : Nat → Nat) (v : OutView) :
    outViewReindex (g ∘ f) v = outViewReindex g (outViewReindex f v) := by
  rcases v with ⟨word,rest⟩
  simp only [outViewReindex, WordVersion.reindex_comp]

theorem dispViewReindex_comp (f g : Nat → Nat) (v : DispView) :
    dispViewReindex (g ∘ f) v = dispViewReindex g (dispViewReindex f v) := by
  rcases v with ⟨root,rest⟩
  simp only [dispViewReindex, dispatchRoot_comp]

theorem ref_option_comp (f g : Nat → Nat) (o : Option EntryRef) :
    (o.map (EntryRef.reindex f)).map (EntryRef.reindex g) =
      o.map (EntryRef.reindex (g ∘ f)) := by
  cases o with
  | none => rfl
  | some r => simp [EntryRef.reindex_comp]

theorem out_step_view (f : Nat → Nat) {a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Outgoing f a b) :
    outView b.source = (outView a.source).map (outViewReindex f) := by
  rcases h with ⟨_, _, _, _, hs | hp⟩
  · exact (by simpa [hs.1] using outView_piece f a.source)
  · rcases (pendingOut_iff f a b).mp hp with
      ⟨⟨v, ha, hb⟩, _, _, _⟩
    simp [ha, hb]

theorem out_step_choice (f : Nat → Nat)
    {a b : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (h : Outgoing f a b) :
    b.choice = a.choice.map (EntryRef.reindex f) := by
  rcases h with ⟨_, _, _, _, hs | hp⟩
  · exact hs.2
  · rcases (pendingOut_iff f a b).mp hp with
      ⟨_, ha, hb, _⟩
    simp [ha, hb]

theorem disp_step_view (f : Nat → Nat)
    {a b : Dispatch.Occurrence} (h : Dispatching f a b) :
    dispView b.source = (dispView a.source).map (dispViewReindex f) := by
  rcases h with ⟨_, _, _, hs | hp⟩
  · simpa [hs.1] using dispView_piece f a.source
  · rcases (pendingDisp_iff f a b).mp hp with
      ⟨⟨v, ha, hb⟩, _, _, _⟩
    simp [ha, hb]

theorem disp_step_choice (f : Nat → Nat)
    {a b : Dispatch.Occurrence} (h : Dispatching f a b) :
    b.choice = a.choice.map (EntryRef.reindex f) := by
  rcases h with ⟨_, _, _, hs | hp⟩
  · exact hs.2
  · rcases (pendingDisp_iff f a b).mp hp with ⟨_, ha, hb, _⟩
    simp [ha, hb]

section RecordTransport

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancestryA : AuthenticatedAncestry rawA} {ancestryB : AuthenticatedAncestry rawB}
  {ancestryC : AuthenticatedAncestry rawC}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence} {ownerA ownerB ownerC : Position 2}

end RecordTransport

end

end Tile.Construction.Tower.LineageTransport



end

-- source: Tile.Construction.Tower.PointedReindex
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PointedReindex

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex Tile.Construction.Prefix.DecoderWitness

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

section MapA

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))

include hlook hlt hy

end MapA

section Registration

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))

include hlook hlt hy

end Registration

section Deco

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))

include hlook hlt hy

theorem commit_reindex_rel {owner : Position 2} (c : DecoratedCommit old x owner)
    (hg : ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood Good
        (commitAtom c cell member).ref) :
    CertificateTransport.Commit rk c (commit_reindex hlook hlt hy c hg) := by
  unfold CertificateTransport.Commit
  refine ⟨rfl,rfl,Tile.Construction.Tower.WitnessTransfer.transfer_selection _ _,
    Tile.Construction.Tower.WitnessTransfer.transfer_cells _ _,?_⟩
  intro cell oldMember newMember
  with_unfolding_all exact ⟨rfl,rfl,rfl⟩

theorem decoration_reindex_rel {parentOwner childOwner : Position 2}
    (d : ParentDecoration old x parentOwner childOwner)
    (hg : ∀ c, d = .represented c → ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood
        Good (commitAtom c cell member).ref) :
    CertificateTransport.Decoration rk d (decoration_reindex hlook hlt hy d hg) := by
  cases d with
  | same e => exact ⟨rfl,rfl,trivial⟩
  | represented c => exact ⟨rfl,rfl,commit_reindex_rel hlook hlt hy c (hg c rfl)⟩

end Deco

end

end Tile.Construction.Tower.PointedReindex



end

-- source: Tile.Construction.Tower.Rigid
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.PullbackAncestry Tile.Construction.Tower.LineageTransport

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

theorem isOutStation_of_view {p : SourcePiece} (h : (outView p).isSome = true) :
    IsOutStation p := by
  cases p <;> first | trivial | (simp [outView] at h)

theorem isCbpStation_of_view {p : Dispatch.SourcePiece} (h : (dispView p).isSome = true) :
    IsCbpStation p := by
  cases p <;> first | trivial | (simp [dispView] at h)

theorem view_of_isOutStation {p : SourcePiece} (h : IsOutStation p) : (outView p).isSome =
    true := by
  cases p <;> first | rfl | exact h.elim

theorem view_of_isCbpStation {p : Dispatch.SourcePiece} (h : IsCbpStation p) :
    (dispView p).isSome = true := by
  cases p <;> first | rfl | exact h.elim

theorem pendingOutgoing_unbound {f : ℕ → ℕ} {r r' : Occurrence}
    (h : SourceTransport.PendingOutgoing f r r') :
    (r.choice = none ∧ IsOutStation r.source) ∧ (r'.choice = none ∧ IsOutStation r'.source) := by
  obtain ⟨⟨v,ha,hb⟩,hc,hc',-⟩ := (pendingOut_iff f r r').mp h
  exact ⟨⟨hc,isOutStation_of_view (by rw [ha]; rfl)⟩,⟨hc',isOutStation_of_view (by rw [hb]; rfl)⟩⟩

theorem pendingDispatch_unbound {f : ℕ → ℕ} {r r' : Dispatch.Occurrence}
    (h : SourceTransport.PendingDispatch f r r') :
    (r.choice = none ∧ IsCbpStation r.source) ∧ (r'.choice = none ∧ IsCbpStation r'.source) := by
  obtain ⟨⟨v,ha,hb⟩,hc,hc',-⟩ := (pendingDisp_iff f r r').mp h
  exact ⟨⟨hc,isCbpStation_of_view (by rw [ha]; rfl)⟩,⟨hc',isCbpStation_of_view (by rw [hb]; rfl)⟩⟩

theorem selectStationRole_ext {r s : SelectStationRole} (hw : r.word = s.word)
    (hs : r.side = s.side)
    (ho : r.odd = s.odd) (hf : r.frame = s.frame) (hc : r.column.val = s.column.val)
    (hsl : r.slot.val = s.slot.val) (hst : r.trace.state = s.trace.state)
    (hwp : r.trace.writtenPrefix = s.trace.writtenPrefix) (hrow : r.trace.row = s.trace.row) :
    r = s := by
  rcases r with ⟨w,sd,od,c,⟨wp,st,path,row,rm,se,re⟩,sl,fr,fe⟩
  rcases s with ⟨w',sd',od',c',⟨wp',st',path',row',rm',se',re'⟩,sl',fr',fe'⟩
  simp only at hw hs ho hf hc hsl hst hwp hrow
  subst hw hs ho hf hst hwp hrow
  have e : c = c' := Fin.ext hc
  subst e
  have e2 : sl = sl' := Fin.ext hsl
  subst e2
  rfl

theorem selectReturnRole_ext {r s : SelectReturnRole} (hw : r.word = s.word) (hs : r.side = s.side)
    (ho : r.odd = s.odd) (hf : r.frame = s.frame) (he : r.extra = s.extra)
    (hi : r.index.val = s.index.val) (hc : r.exit.column.val = s.exit.column.val)
    (hk : r.exit.key = s.exit.key) (hst : r.exit.trace.state = s.exit.trace.state)
    (hwp : r.exit.trace.writtenPrefix = s.exit.trace.writtenPrefix)
    (hrow : r.exit.trace.row = s.exit.trace.row) : r = s := by
  rcases r with ⟨w,sd,od,fr,fe,⟨c,fin,⟨wp,st,path,row,rm,se,re⟩,key,live⟩,ex,idx⟩
  rcases s with ⟨w',sd',od',fr',fe',⟨c',fin',⟨wp',st',path',row',rm',se',re'⟩,key',live'⟩,ex',idx'⟩
  simp only at hw hs ho hf he hi hc hk hst hwp hrow
  subst hw hs ho hf he hk hst hwp hrow
  have e : c = c' := Fin.ext hc
  subst e
  have e2 : idx = idx' := Fin.ext hi
  subst e2
  rfl

theorem receiverIndex_inj {context : ReceiverContext code} {r s : ReceiverRole hcode hseed context}
    (h : SourceTransport.receiverIndex r = SourceTransport.receiverIndex s) : r = s := by
  cases r <;> cases s <;> simp only [SourceTransport.receiverIndex,Prod.mk.injEq] at h
  all_goals first
    | rfl
    | (obtain ⟨-,h1,h2⟩ := h
       have e := Fin.ext h1
       subst e
       rw [Fin.ext h2])
    | (obtain ⟨-,-,h2⟩ := h
       rw [Fin.ext h2])
    | (simp at h)

theorem strict {f : ℕ → ℕ} {a b : AuthSource code hcode hseed} (hu : ¬ Unbound a)
    (h : SourceTransport.Source f a b) : b = AuthSource.reindex f a := by
  cases a with
  | receiver c r =>
    cases b with
    | receiver c' r' =>
      obtain ⟨hc,hi⟩ := h
      subst hc
      exact congrArg _ (receiverIndex_inj (hi.trans (ReceiverRole.reindex_index f c r).symm))
    | _ => exact h.elim
  | selectStation role choice =>
    cases b with
    | selectStation role' choice' =>
      obtain ⟨hw,hs,ho,hf,hc,hsl,hst,hwp,hrest⟩ := h
      cases choice with
      | none => exact (hu rfl).elim
      | some ref =>
        obtain ⟨hnc,hrow⟩ := hrest
        subst hnc
        change _ = AuthSource.selectStation (SelectStationRole.reindex f role)
            (some (ref.reindex f))
        rw [selectStationRole_ext (r := role') (s := SelectStationRole.reindex f role)
          hw hs ho hf hc hsl hst hwp hrow]
    | _ => exact h.elim
  | selectReturn role choice =>
    cases b with
    | selectReturn role' choice' =>
      obtain ⟨⟨hw,hs,ho,hf,he,hi,hc,hk,hst,hwp,hrow⟩,hch⟩ := h
      subst hch
      change _ = AuthSource.selectReturn (SelectReturnRole.reindex f role) (choice.reindex f)
      rw [selectReturnRole_ext (r := role') (s := SelectReturnRole.reindex f role)
        hw hs ho hf he hi hc hk hst hwp hrow]
    | _ => exact h.elim
  | dispatch r =>
    cases b with
    | dispatch r' =>
      obtain ⟨href,hpar,hidx,hst | hp⟩ := h
      · exact congrArg AuthSource.dispatch (dispatchOccurrence_ext href hpar hst.1 hidx hst.2)
      · exact (hu (pendingDispatch_unbound hp).1).elim
    | _ => exact h.elim
  | outgoing r =>
    cases b with
    | outgoing r' =>
      obtain ⟨href,hpar,hfr,hidx,hst | hp⟩ := h
      · exact congrArg AuthSource.outgoing (outgoingOccurrence_ext href hpar hst.1 hfr hidx hst.2)
      · exact (hu (pendingOutgoing_unbound hp).1).elim
    | _ => exact h.elim

theorem unbound_forward {f : ℕ → ℕ} {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) (hu : Unbound a) : Unbound b := by
  cases a with
  | outgoing r =>
    cases b with
    | outgoing r' =>
      have hv := out_step_view f h
      have hc := out_step_choice f h
      refine ⟨by rw [hc,hu.1]; rfl,isOutStation_of_view ?_⟩
      rw [hv]
      have := view_of_isOutStation hu.2
      cases hw : outView r.source with
      | none => rw [hw] at this; cases this
      | some v => rfl
    | _ => exact h.elim
  | dispatch r =>
    cases b with
    | dispatch r' =>
      have hv := disp_step_view f h
      have hc := disp_step_choice f h
      refine ⟨by rw [hc,hu.1]; rfl,isCbpStation_of_view ?_⟩
      rw [hv]
      have := view_of_isCbpStation hu.2
      cases hw : dispView r.source with
      | none => rw [hw] at this; cases this
      | some v => rfl
    | _ => exact h.elim
  | selectStation role choice =>
    cases b with
    | selectStation role' choice' =>
      change choice = none at hu
      subst hu
      exact h.2.2.2.2.2.2.2.2.1
    | _ => exact h.elim
  | _ => exact hu.elim

theorem reindex_comp_bound (f g : ℕ → ℕ) {a : AuthSource code hcode hseed} (hu : ¬ Unbound a) :
    AuthSource.reindex g (AuthSource.reindex f a) = AuthSource.reindex (g ∘ f) a :=
  strict hu (source_comp f g a _ _ (source_reindex f a) (source_reindex g _))

theorem outgoing_factor {f g : ℕ → ℕ} {a b : Occurrence} (h : SourceTransport.Outgoing f a b) :
    SourceTransport.Outgoing g b (outgoingReindex (g ∘ f) a) := by
  obtain ⟨href,hpar,hfr,hidx,hst | hp⟩ := h
  · refine ⟨?_,?_,hfr.symm,hidx.symm,Or.inl ⟨?_,?_⟩⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change SourceTransport.outgoingPiece (g ∘ f) a.source = _
      rw [hst.1,outgoingPiece_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = _
      rw [hst.2,ref_option_comp]
  · obtain ⟨⟨v,ha,hb⟩,hc,hc',hseen⟩ := (pendingOut_iff f a b).mp hp
    refine ⟨?_,?_,hfr.symm,hidx.symm,Or.inr ((pendingOut_iff g b _).mpr
        ⟨⟨outViewReindex f v,hb,?_⟩,hc',?_,?_⟩)⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change outView (SourceTransport.outgoingPiece (g ∘ f) a.source) = _
      rw [outView_piece,ha,Option.map_some,outViewReindex_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = none
      rw [hc]
      rfl
    · rw [← hseen]
      change _ = ((SourceTransport.outgoingPiece (g ∘ f) a.source).moves a.frame.turn).take
        (a.index.val+1)
      rw [outgoing_moves_reindex]

theorem dispatching_factor {f g : ℕ → ℕ} {a b : Dispatch.Occurrence}
    (h : SourceTransport.Dispatching f a b) :
    SourceTransport.Dispatching g b (dispatchReindex (g ∘ f) a) := by
  obtain ⟨href,hpar,hidx,hst | hp⟩ := h
  · refine ⟨?_,?_,hidx.symm,Or.inl ⟨?_,?_⟩⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change SourceTransport.dispatchPiece (g ∘ f) a.source = _
      rw [hst.1,dispatchPiece_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = _
      rw [hst.2,ref_option_comp]
  · obtain ⟨⟨v,ha,hb⟩,hc,hc',hseen⟩ := (pendingDisp_iff f a b).mp hp
    refine ⟨?_,?_,hidx.symm,Or.inr ((pendingDisp_iff g b _).mpr
        ⟨⟨dispViewReindex f v,hb,?_⟩,hc',?_,?_⟩)⟩
    · change a.ref.reindex (g ∘ f) = _
      rw [href,EntryRef.reindex_comp]
    · change a.parent.reindex (g ∘ f) = _
      rw [hpar,EntryRef.reindex_comp]
    · change dispView (SourceTransport.dispatchPiece (g ∘ f) a.source) = _
      rw [dispView_piece,ha,Option.map_some,dispViewReindex_comp]
    · change a.choice.map (EntryRef.reindex (g ∘ f)) = none
      rw [hc]
      rfl
    · rw [← hseen]
      change _ = (SourceTransport.dispatchPiece (g ∘ f) a.source).moves.take (a.index.val+1)
      rw [dispatch_moves_reindex]

theorem selecting_factor {f g : ℕ → ℕ} {a b : SelectStationRole} {c0 c1 : Option EntryRef}
    (h : SourceTransport.Selecting f a b c0 c1) :
    SourceTransport.Selecting g b (SelectStationRole.reindex (g ∘ f) a) c1
      (c0.map (EntryRef.reindex (g ∘ f))) := by
  obtain ⟨hw,hs,ho,hf,hc,hsl,hst,hwp,hrest⟩ := h
  refine ⟨?_,hs.symm,ho.symm,hf.symm,hc.symm,hsl.symm,hst.symm,hwp.symm,?_⟩
  · change a.word.reindex (g ∘ f) = _
    rw [hw,WordVersion.reindex_comp]
  · cases c0 with
    | none =>
      obtain ⟨rfl,hp⟩ := hrest
      exact ⟨rfl,hp.symm⟩
    | some ref =>
      obtain ⟨rfl,hrow⟩ := hrest
      exact ⟨by rw [Option.map_some,EntryRef.reindex_comp],hrow.symm⟩

/-- Every transport step factors through the reindex of its source. -/
theorem factor {f g : ℕ → ℕ} {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) :
    SourceTransport.Source g b (AuthSource.reindex (g ∘ f) a) := by
  cases a with
  | outgoing r =>
    cases b with
    | outgoing r' => exact outgoing_factor h
    | _ => exact h.elim
  | dispatch r =>
    cases b with
    | dispatch r' => exact dispatching_factor h
    | _ => exact h.elim
  | selectStation role choice =>
    cases b with
    | selectStation role' choice' => exact selecting_factor h
    | _ => exact h.elim
  | receiver c r =>
    have hu : ¬ Unbound (AuthSource.receiver c r : AuthSource code hcode hseed) := id
    rw [strict hu h,← reindex_comp_bound f g hu]
    exact source_reindex g _
  | selectReturn role choice =>
    have hu : ¬ Unbound (AuthSource.selectReturn role choice : AuthSource code hcode hseed) := id
    rw [strict hu h,← reindex_comp_bound f g hu]
    exact source_reindex g _

namespace TowerData

variable (T : TowerData code hcode hseed)

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms strict

open Tile.Construction.Tower.Sites in
#print axioms factor

open Tile.Construction.Tower.Sites in
#print axioms reindex_comp_bound

open Tile.Construction.Tower.Sites in
#print axioms TowerData.lvl_edge_unbound



end

-- source: Tile.Construction.Tower.Records
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.AuthEdgeReindex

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

theorem occL_eq {n : ℕ} (p : T.Occ n) {y : T.LH.NonseedOccurrence} (h : T.site n p = T.lsite y) :
    T.occL n p = y := by
  unfold occL
  rw [h]
  exact T.limitHistory.occ_site y

section Good

variable {p : Position 3} (hp : T.Present p)

end Good

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms TowerData.rawL

open Tile.Construction.Tower.Sites in
#print axioms TowerData.ancL



end

-- source: Tile.Construction.Tower.Embedding
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.RecordReindex Tile.Construction.Tower.RecipeReindex

open Tile.Construction.Tower.HseKeptMaterials

open Tile.Construction.Tower.LineageTransport SourceMaterial Classical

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

section Factor

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence}

theorem commit_factor {ownerA ownerB ownerC : Position 2}
    {oldCommit : DecoratedCommit before a ownerA}
    {midCommit : DecoratedCommit intermediate b ownerB}
    {newCommit : DecoratedCommit after c ownerC} (f g : Nat → Nat)
    (leading : CertificateTransport.Commit f oldCommit midCommit)
    (canonical : CertificateTransport.Commit (g ∘ f) oldCommit newCommit) :
    CertificateTransport.Commit g midCommit newCommit := by
  unfold CertificateTransport.Commit at leading canonical ⊢
  obtain ⟨oa,ta,sa,ca,aa⟩ := leading
  obtain ⟨oc,tc,sc,cc,ac⟩ := canonical
  refine ⟨oc.trans oa.symm,tc.trans ta.symm,sc.trans sa.symm,cc.trans ca.symm,?_⟩
  intro cell hm hn
  have ho : oldCommit.commit.witness.ContainsCell cell := by
    simpa only [ExactDecoderWitness.ContainsCell,ca] using hm
  exact atom_factor f g (aa cell ho hm) (ac cell ho hn)

theorem decoration_factor {parentA childA parentB childB parentC childC : Position 2}
    {oldDecoration : ParentDecoration before a parentA childA}
    {midDecoration : ParentDecoration intermediate b parentB childB}
    {newDecoration : ParentDecoration after c parentC childC} (f g : Nat → Nat)
    (leading : CertificateTransport.Decoration f oldDecoration midDecoration)
    (canonical : CertificateTransport.Decoration (g ∘ f) oldDecoration newDecoration) :
    CertificateTransport.Decoration g midDecoration newDecoration := by
  unfold CertificateTransport.Decoration at leading canonical ⊢
  obtain ⟨pa,ca,leading⟩ := leading
  obtain ⟨pc,cc,canonical⟩ := canonical
  refine ⟨pc.trans pa.symm,cc.trans ca.symm,?_⟩
  cases oldDecoration <;> cases midDecoration <;> cases newDecoration <;>
    first | trivial | exact leading.elim | exact canonical.elim |
      exact commit_factor f g leading canonical

variable {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancA : AuthenticatedAncestry rawA} {ancB : AuthenticatedAncestry rawB}
  {ancC : AuthenticatedAncestry rawC}

theorem registered_factor {ownerA ownerB ownerC : Position 2}
    {srcA srcB srcC : AuthSource code hcode hseed}
    {ra : RegisteredEarlier ancA a ownerA srcA} {rb : RegisteredEarlier ancB b ownerB srcB}
    {rc : RegisteredEarlier ancC c ownerC srcC} (f g : Nat → Nat)
    (ab : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (ac : before.NonseedOccurrence → after.NonseedOccurrence)
    (bc : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (hm : ∀ x, ac x = bc (ab x))
    (hs : srcC = AuthSource.reindex (g ∘ f) srcA)
    (leading : CertificateTransport.Registered f ab ra rb)
    (canonical : CertificateTransport.Registered (g ∘ f) ac ra rc) :
    CertificateTransport.Registered g bc rb rc := by
  refine ⟨canonical.1.trans ((hm _).trans (congrArg bc leading.1.symm)),?_,
    decoration_factor f g leading.2.2 canonical.2.2⟩
  rw [hs]
  exact factor leading.2.1

theorem source_list_factor (f g : Nat → Nat)
    {xs ys : List (AuthSource code hcode hseed)}
    (h : List.Forall₂ (SourceTransport.Source f) xs ys) :
    List.Forall₂ (SourceTransport.Source g) ys (xs.map (AuthSource.reindex (g ∘ f))) := by
  induction h with
  | nil => exact .nil
  | cons hs rest ih => exact .cons (factor hs) ih

theorem forall₂_mem_left {α β : Type*} {rel : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ rel xs ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, rel x y := by
  induction h with
  | nil => cases hy
  | @cons x z xs zs hx rest ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x,by simp,hx⟩
    · obtain ⟨x',hm,hr⟩ := ih hy
      exact ⟨x',List.mem_cons_of_mem _ hm,hr⟩

/-- Reverse transport is valid towards the strict canonical source list.
The endpoint writer/list equations are essential; two arbitrary refinements
of a pending source do not admit this factorization. -/
theorem realized_factor {ownerA ownerB ownerC : Position 2}
    {targetA targetB targetC : Stage code} {needA needB needC : Need}
    {recipeA : Recipe code hcode hseed targetA needA}
    {recipeB : Recipe code hcode hseed targetB needB}
    {recipeC : Recipe code hcode hseed targetC needC}
    {ra : Realized ancA a ownerA recipeA} {rb : Realized ancB b ownerB recipeB}
    {rc : Realized ancC c ownerC recipeC} (f g : Nat → Nat)
    (ab : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (ac : before.NonseedOccurrence → after.NonseedOccurrence)
    (bc : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (hm : ∀ x, ac x = bc (ab x))
    (hw : recipeC.writer = recipeA.writer.map (AuthSource.reindex (g ∘ f)))
    (ha : recipeC.auxiliary = recipeA.auxiliary.map (AuthSource.reindex (g ∘ f)))
    (leading : CertificateTransport.Realized f ab ra rb)
    (canonical : CertificateTransport.Realized (g ∘ f) ac ra rc) :
    CertificateTransport.Realized g bc rb rc := by
  obtain ⟨wab,aab,rab,xab⟩ := leading
  obtain ⟨wac,aac,rac,xac⟩ := canonical
  refine ⟨?_,?_,?_,?_⟩
  · rw [hw]
    cases hwa : recipeA.writer <;> cases hwb : recipeB.writer
    all_goals simp only [hwa,hwb,Option.map_none,Option.map_some] at wab ⊢
    all_goals first | trivial | exact wab.elim | exact factor wab
  · rw [ha]
    exact source_list_factor f g aab
  · intro srcB hb srcC hc
    cases hwa : recipeA.writer with
    | none => simp only [hwa,hb] at wab
    | some srcA =>
      have hca : recipeC.writer = some (AuthSource.reindex (g ∘ f) srcA) := by
        rw [hw,hwa]; rfl
      have he : srcC = AuthSource.reindex (g ∘ f) srcA := Option.some.inj (hc.symm.trans hca)
      exact registered_factor f g ab ac bc hm he (rab srcA hwa srcB hb) (rac srcA hwa srcC hc)
  · intro srcB hb
    obtain ⟨srcA,hmA,-⟩ := forall₂_mem_left aab hb
    obtain ⟨mid,hmB,hAB⟩ := xab srcA hmA
    have heB : mid = srcB := auxiliary_subsingleton recipeB _ hmB _ hb
    subst heB
    obtain ⟨srcC,hmC,hAC⟩ := xac srcA hmA
    have heC : srcC = AuthSource.reindex (g ∘ f) srcA := by
      have hmem := hmC
      rw [ha] at hmem
      obtain ⟨srcA',hmA',he⟩ := List.mem_map.mp hmem
      have hsame : srcA' = srcA := auxiliary_subsingleton recipeA _ hmA' _ hmA
      exact he.symm.trans (congrArg _ hsame)
    exact ⟨srcC,hmC,registered_factor f g ab ac bc hm heC hAB hAC⟩

/-- Material factorization retains the canonical recipes' exact source shapes. -/
theorem material_factor {targetA targetB targetC : Stage code}
    {ma : EntryMaterial ancA a targetA} {mb : EntryMaterial ancB b targetB}
    {mc : EntryMaterial ancC c targetC} (f g : Nat → Nat)
    (ab : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (ac : before.NonseedOccurrence → after.NonseedOccurrence)
    (bc : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (hm : ∀ x, ac x = bc (ab x))
    (hw : ∀ i j, j.val = i.val → (mc.recipe j).writer =
      (ma.recipe i).writer.map (AuthSource.reindex (g ∘ f)))
    (ha : ∀ i j, j.val = i.val → (mc.recipe j).auxiliary =
      (ma.recipe i).auxiliary.map (AuthSource.reindex (g ∘ f)))
    (leading : CertificateTransport.Material f ab ma mb)
    (canonical : CertificateTransport.Material (g ∘ f) ac ma mc) :
    CertificateTransport.Material g bc mb mc := by
  refine ⟨canonical.1.trans ((hm _).trans (congrArg bc leading.1.symm)),
    canonical.2.1.trans leading.2.1.symm,?_⟩
  intro i j hij
  let ia : Fin (needs hcode hseed targetA).length :=
    ⟨i.val,by rw [← leading.2.1]; exact i.isLt⟩
  exact realized_factor f g ab ac bc hm (hw ia j hij) (ha ia j hij)
    (leading.2.2 ia i rfl) (canonical.2.2 ia j hij)

end Factor

theorem writer_castNeed {target : Stage code} {need need' : Need} (he : need = need')
    (recipe : Recipe code hcode hseed target need) :
    (castNeed he recipe).writer = recipe.writer := by
  subst he
  rfl

theorem auxiliary_castNeed {target : Stage code} {need need' : Need} (he : need = need')
    (recipe : Recipe code hcode hseed target need) :
    (castNeed he recipe).auxiliary = recipe.auxiliary := by
  subst he
  rfl

theorem unbound_stage_isSome {a : AuthSource code hcode hseed} (ha : Unbound a) :
    (stage a).isSome = true := by
  cases a with
  | receiver => exact ha.elim
  | selectReturn => exact ha.elim
  | selectStation => rfl
  | outgoing => rfl
  | dispatch r => rcases r with ⟨ref,par,src,idx,ch,ce⟩; cases src <;> rfl

theorem stage_isSome_transport {f : Nat → Nat} {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) : (stage b).isSome = (stage a).isSome := by
  by_cases hu : Unbound a
  · rw [unbound_stage_isSome hu,unbound_stage_isSome (unbound_forward h hu)]
  · rw [strict hu h,stage_reindex]
    cases stage a <;> rfl

/-- Compute an option eliminator while retaining its original equality witness. -/
theorem option_rec_eq_some {α : Type*} {β : Sort*} {o : Option α}
    (x : α) (hx : o = some x) (noneCase : o = none → β)
    (someCase : ∀ a, o = some a → β) :
    Option.rec (motive := fun z => o = z → β) noneCase someCase o rfl = someCase x hx := by
  cases hx
  rfl

theorem eq_rec_prop_apply {α : Sort*} {β : Sort*} {a b : α} {P : α → Prop}
    (he : a = b) (f : P a → β) (p : P b) :
    (Eq.rec (motive := fun x _ => P x → β) f he) p = f (he.symm ▸ p) := by
  cases he
  rfl

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- The same physical occurrence has one image in the limit history. -/
theorem occL_of_pos {n s : Nat} {o : T.Occ n} {q : T.Occ s}
    (hp : T.pos s q = T.pos n o) : T.occL s q = T.occL n o := by
  apply T.occL_eq
  rw [T.lsite_occL]
  exact Subtype.ext hp

theorem occL_iter (n k : Nat) (o : T.Occ n) :
    T.occL (n+k) ((T.iter n k).occurrence o) = T.occL n o :=
  T.occL_of_pos (T.iter_pos n k o)

/-- The canonical limit material is related to the exact chosen snapshot. -/
theorem entryMaterialL_rel (y : T.LH.NonseedOccurrence) {target : Stage code}
    (ht : stage (T.reg (T.NY y) (T.XY y)) = some target) :
    CertificateTransport.Material (T.g (T.NY y)) (T.occL (T.NY y))
      ((T.cs (T.NY y)).materials.material (T.XY y) target ht) (T.entryMaterialL y ht) := by
  refine ⟨rfl,needs_reindex _ _,?_⟩
  intro oldIndex newIndex heq
  have e : Fin.cast (congrArg List.length (needs_reindex (T.g (T.NY y)) target)) newIndex =
      oldIndex :=
    Fin.ext heq
  subst e
  apply (realized_castNeed _ _ _).mpr
  let m := (T.cs (T.NY y)).materials.material (T.XY y) target ht
  let r := m.recipe (Fin.cast (congrArg List.length (needs_reindex (T.g (T.NY y)) target)) newIndex)
  let rr := m.realized (Fin.cast (congrArg List.length (needs_reindex (T.g (T.NY y)) target))
      newIndex)
  unfold CertificateTransport.Realized
  refine ⟨?_,?_,?_,?_⟩
  · change (match r.writer,(Recipe.reindex (T.g (T.NY y)) r).writer with
      | none,none => True | some a,some b => SourceTransport.Source _ a b | _,_ => False)
    rw [Recipe.writer_reindex]
    cases r.writer with
    | none => trivial
    | some src => exact source_reindex _ src
  · change List.Forall₂ (SourceTransport.Source _) r.auxiliary
      (Recipe.reindex (T.g (T.NY y)) r).auxiliary
    rw [Recipe.auxiliary_reindex]
    exact forall₂_map _ _
  · intro oldSource oldWriter newSource newWriter
    have e : r.writer.get (writer_isSome newWriter) = oldSource :=
      Option.some.inj ((Option.some_get _).trans oldWriter)
    apply registered_heq e _ _ (writer_heq rr _ _ e) _
    refine ⟨rfl,?_,?_⟩
    · exact (congrArg (fun z => SourceTransport.Source (T.g (T.NY y))
        (r.writer.get (writer_isSome newWriter)) z) (writer_get_eq newWriter)).mp
        (source_reindex _ _)
    · exact Tile.Construction.Tower.HseKeptAncestry.decoration_cast_rel _ _ _ _
        (Tile.Construction.Tower.PointedReindex.decoration_reindex_rel _ _ _ _ _)
  · intro oldSource oldMember
    have newMember : AuthSource.reindex (T.g (T.NY y)) oldSource ∈
        (Recipe.reindex (T.g (T.NY y)) r).auxiliary := by
      rw [Recipe.auxiliary_reindex]
      exact List.mem_map_of_mem oldMember
    refine ⟨AuthSource.reindex (T.g (T.NY y)) oldSource,newMember,?_⟩
    have e : choose (aux_exists newMember) = oldSource :=
      auxiliary_subsingleton r _ (choose_spec (aux_exists newMember)).1 _ oldMember
    apply registered_heq e _ _ (aux_heq rr _ _ e) _
    refine ⟨rfl,?_,?_⟩
    · exact (congrArg (fun z => SourceTransport.Source (T.g (T.NY y))
        (choose (aux_exists newMember)) z) (choose_spec (aux_exists newMember)).2).mp
        (source_reindex _ _)
    · exact Tile.Construction.Tower.HseKeptAncestry.decoration_cast_rel _ _ _ _
        (Tile.Construction.Tower.PointedReindex.decoration_reindex_rel _ _ _ _ _)

theorem materialsL_eq (y : T.LH.NonseedOccurrence) (target : Stage code)
    (ht : stage (T.reg (T.NY y) (T.XY y)) = some target)
    (htL : stage (T.ancL.registration y).source = some (Stage.reindex (T.g (T.NY y)) target)) :
    T.materialsL.material y (Stage.reindex (T.g (T.NY y)) target) htL = T.entryMaterialL y ht := by
  unfold materialsL
  dsimp only [id]
  rw [option_rec_eq_some _ ht,eq_rec_prop_apply]
  rfl

/-- Stage presence is kept when its actual record is read at its snapshot. -/
theorem snapshot_stage_isSome (n : Nat) (o : T.Occ n) {target : Stage code}
    (ht : stage (T.reg n o) = some target) :
    (stage (T.reg (T.NY (T.occL n o)) (T.XY (T.occL n o)))).isSome := by
  have h := stage_isSome_transport (T.source_cocone n o)
  change (stage (AuthSource.reindex (T.g (T.NY (T.occL n o)))
    (T.reg _ (T.XY (T.occL n o))))).isSome = _ at h
  rw [stage_reindex,ht] at h
  cases hs : stage (T.reg (T.NY (T.occL n o)) (T.XY (T.occL n o))) with
  | none => rw [hs] at h; cases h
  | some _ => rfl

/-- Forward transport uses the actual iterated embedding and its chosen material. -/
theorem material_forward_span {n s : Nat} (hle : n ≤ s) (o : T.Occ n) (q : T.Occ s)
    (hp : T.pos s q = T.pos n o) (target : Stage code)
    (ht : stage (T.reg n o) = some target) (targetS : Stage code)
    (hs : stage (T.reg s q) = some targetS)
    {y : T.LH.NonseedOccurrence} {targetL : Stage code} (mL : EntryMaterial T.ancL y targetL)
    (canonical : CertificateTransport.Material (T.g s) (T.occL s)
      ((T.cs s).materials.material q targetS hs) mL) :
    CertificateTransport.Material (T.g n) (T.occL n)
      ((T.cs n).materials.material o target ht) mL := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hq := T.iter_occ_of_pos n k hp
  cases hq
  obtain ⟨midTarget,hmid,leading⟩ := (T.iter n k).material o target ht
  have he : midTarget = targetS := Option.some.inj (hmid.symm.trans hs)
  cases he
  have hc := material_comp (T.iter n k).history.rankMap (T.g (n+k))
    (T.iter n k).occurrence (T.occL (n+k)) leading canonical
  have hoc : T.occL (n+k) ∘ (T.iter n k).occurrence = T.occL n :=
    funext (T.occL_iter n k)
  rw [T.g_iter,hoc] at hc
  exact hc

theorem entryMaterialL_writer (y : T.LH.NonseedOccurrence) {target : Stage code}
    (ht : stage (T.reg (T.NY y) (T.XY y)) = some target)
    (i : Fin (needs hcode hseed target).length)
    (j : Fin (needs hcode hseed (Stage.reindex (T.g (T.NY y)) target)).length)
    (hij : j.val = i.val) :
    ((T.entryMaterialL y ht).recipe j).writer =
      (((T.cs (T.NY y)).materials.material (T.XY y) target ht).recipe i).writer.map
        (AuthSource.reindex (T.g (T.NY y))) := by
  have he : Fin.cast (congrArg List.length (needs_reindex (T.g (T.NY y)) target)) j = i :=
      Fin.ext hij
  cases he
  change (castNeed _ (Recipe.reindex _ _)).writer = _
  rw [writer_castNeed,Recipe.writer_reindex]

theorem entryMaterialL_auxiliary (y : T.LH.NonseedOccurrence) {target : Stage code}
    (ht : stage (T.reg (T.NY y) (T.XY y)) = some target)
    (i : Fin (needs hcode hseed target).length)
    (j : Fin (needs hcode hseed (Stage.reindex (T.g (T.NY y)) target)).length)
    (hij : j.val = i.val) :
    ((T.entryMaterialL y ht).recipe j).auxiliary =
      (((T.cs (T.NY y)).materials.material (T.XY y) target ht).recipe i).auxiliary.map
        (AuthSource.reindex (T.g (T.NY y))) := by
  have he : Fin.cast (congrArg List.length (needs_reindex (T.g (T.NY y)) target)) j = i :=
      Fin.ext hij
  cases he
  change (castNeed _ (Recipe.reindex _ _)).auxiliary = _
  rw [auxiliary_castNeed,Recipe.auxiliary_reindex]

/-- A later stage factors to the snapshot's actual chosen limit material. -/
theorem material_reverse_span (n : Nat) (o : T.Occ n) (target : Stage code)
    (ht : stage (T.reg n o) = some target) (snapshot : Stage code)
    (hs : stage (T.reg (T.NY (T.occL n o)) (T.XY (T.occL n o))) = some snapshot)
    (hle : T.NY (T.occL n o) ≤ n) :
    CertificateTransport.Material (T.g n) (T.occL n)
      ((T.cs n).materials.material o target ht) (T.entryMaterialL (T.occL n o) hs) := by
  generalize hy : T.occL n o = y at hs hle ⊢
  have hp : T.pos (T.NY y) (T.XY y) = T.pos n o := by
    change T.pos _ (T.snapOcc (T.lsite y).2) = _
    rw [T.snapOcc_pos,← hy,T.lsite_occL]
    rfl
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle
  subst n
  have ho := T.iter_occ_of_pos (T.NY y) k hp.symm
  cases ho
  obtain ⟨nextTarget,hnext,leading⟩ := (T.iter (T.NY y) k).material (T.XY y) snapshot hs
  have he : nextTarget = target := Option.some.inj (hnext.symm.trans ht)
  cases he
  refine material_factor (T.iter (T.NY y) k).history.rankMap (T.g (T.NY y+k))
    (T.iter (T.NY y) k).occurrence (T.occL (T.NY y)) (T.occL (T.NY y+k))
    (fun x => (T.occL_iter _ _ x).symm) ?_ ?_ leading ?_
  · intro i j hij
    rw [T.g_iter]
    exact T.entryMaterialL_writer y hs i j hij
  · intro i j hij
    rw [T.g_iter]
    exact T.entryMaterialL_auxiliary y hs i j hij
  · rw [T.g_iter]
    exact T.entryMaterialL_rel y hs

/-- Every stage's actual material reaches the limit's chosen snapshot material. -/
theorem material_cocone_proof (n : Nat) (o : T.Occ n) (target : Stage code)
    (ht : stage (T.reg n o) = some target) :
    ∃ (targetL : Stage code)
      (htL : stage (T.ancL.registration (T.occL n o)).source = some targetL),
      CertificateTransport.Material (T.g n) (T.occL n)
        ((T.cs n).materials.material o target ht)
        (T.materialsL.material (T.occL n o) targetL htL) := by
  let y := T.occL n o
  let snapshot := (stage (T.reg (T.NY y) (T.XY y))).get (T.snapshot_stage_isSome n o ht)
  have hs : stage (T.reg (T.NY y) (T.XY y)) = some snapshot := (Option.some_get _).symm
  have hl : stage (T.ancL.registration y).source = some
      (Stage.reindex (T.g (T.NY y)) snapshot) := by
    change stage (AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.XY y))) = _
    rw [stage_reindex,hs]
    rfl
  refine ⟨Stage.reindex (T.g (T.NY y)) snapshot,hl,?_⟩
  rw [T.materialsL_eq y snapshot hs hl]
  rcases le_total n (T.NY y) with h | h
  · apply T.material_forward_span h o (T.XY y) _ target ht snapshot hs
      (T.entryMaterialL y hs) (T.entryMaterialL_rel y hs)
    change T.pos _ (T.snapOcc (T.lsite y).2) = _
    rw [T.snapOcc_pos]
    change (T.lsite (T.occL n o)).1 = _
    rw [T.lsite_occL]
    rfl
  · exact T.material_reverse_span n o target ht snapshot hs h

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms atom_factor

open Tile.Construction.Tower.Sites in
#print axioms commit_factor

open Tile.Construction.Tower.Sites in
#print axioms decoration_factor

open Tile.Construction.Tower.Sites in
#print axioms TowerData.source_cocone

open Tile.Construction.Tower.Sites in
#print axioms TowerData.parent_cocone

open Tile.Construction.Tower.Sites in
#print axioms TowerData.direction_cocone

open Tile.Construction.Tower.Sites in
#print axioms TowerData.entryMaterialL_rel

open Tile.Construction.Tower.Sites in
#print axioms TowerData.material_forward_span

open Tile.Construction.Tower.Sites in
#print axioms realized_factor

open Tile.Construction.Tower.Sites in
#print axioms TowerData.material_reverse_span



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
open Tile.Construction.Tower.RecordReindex in
open Tile.Construction.Tower.RecipeReindex in
open Tile.Construction.Tower.HseKeptMaterials in
open Tile.Construction.Tower.LineageTransport in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Classical in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (T : TowerData code hcode hseed) (n : Nat) (o : T.Occ n) (target : Stage code)
    (ht : stage (T.reg n o) = some target),
    ∃ (targetL : Stage code)
      (htL : stage (T.ancL.registration (T.occL n o)).source = some targetL),
      CertificateTransport.Material (T.g n) (T.occL n)
        ((T.cs n).materials.material o target ht)
        (T.materialsL.material (T.occL n o) targetL htL) :=
  @Tile.Construction.Tower.Sites.TowerData.material_cocone_proof
end
