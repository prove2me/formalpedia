-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_update_publication_specifications
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-17T00:29:23.104167+00:00
-- url     : https://prove2.me/submissions/843b320a-f58f-41bd-bbc8-1b7f1d570323
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_89.hex_50.Def_AdaptiveRefresh_Main_Reduction_SchedulerUpdatePublication
import Theorems.hex_21.hex_6b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_later_frame_specifications
import Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

namespace AdaptiveRefresh.Main.Reduction



set_option linter.defProp false in
private abbrev bernstein59_after_publication_carry := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_published_boundary_specifications := @scheduler_dense_boundaries_specifications.2.2.2

set_option linter.defProp false in
private abbrev BernsteinReplayExit.publish_update := @scheduler_published_boundary_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_publish_checkpoint_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_lifetime_accounting_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_sampler_geometry_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_source_checkpoint_specifications := @scheduler_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev BernsteinPublicObservations.advance_publication := @scheduler_publish_checkpoint_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinLifetimeAccounts.transport := @scheduler_lifetime_accounting_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerInput.transport_memory := @scheduler_sampler_geometry_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLiveLedger.retained_input_registers := @scheduler_sampler_geometry_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinRootBuffers.input_registers_agree := @scheduler_source_checkpoint_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_quiet_control_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev BernsteinCheckpointTime.extend := @scheduler_quiet_control_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinCheckpointTime.publish := @scheduler_quiet_control_specifications.2.2.2.2.2.2.2

private theorem frame_accounts_reindex
    {birthRate eraseRate baseRecords baseWork records records' work nextSlot : ℕ}
    (same : records = records')
    (frame : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork records work nextSlot) :
    (same ▸ frame : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork records' work
      nextSlot).charge.accounts = frame.charge.accounts := by
  subst records'
  rfl

/-- The update publication retains the first public snapshot as its work
origin, and counts the event in the same absolute trace as the prior frame. -/
private theorem bernstein59_publish_update
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate birthRate eraseRate absolute elapsed : ℕ} {ε C φ A : ℝ} {samplerBounds : ResourceBounds}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {oldState s root : InteractionState}
    {full oldUnread tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {first prior sourceFrame : Snapshot}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior oldState oldUnread authority)
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC s tapes authority)
    (memory : BernsteinReplayMemory false limit origin s.machine) (tag : s.machine.nr 63 = 2)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (rootMatches : ready.root = root.machine) (graphMatches : root.G = s.G)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (unitPrefix : ∀ i ≤ rootYield.tick,
      UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (reported : root.outputs = old.publication.root.outputs++[sourceFrame])
    (unchanged : s.outputs = oldState.outputs) (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (rootFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (position : BernsteinCheckpointTime P slots n m T ε G S full absolute (oldState,oldUnread))
    (replayed : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (oldState,oldUnread) = (s,tapes))
    {editCount retired nativeTicks rootTicks scanTicks childTicks : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum sourceFrame.H.length childTicks (s.machine.nr 59))
    (allocated : s.machine.nr 59 ≤ oldState.machine.nr 59+sourceFrame.H.length)
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : root.work = old.publication.root.work+nativeTicks)
    (preWork : oldState.work ≤ s.work)
    (preBudget : s.work ≤ oldState.work+rootTicks+scanTicks+childTicks+2)
    (bitPositive : 0 < bits) (edits : editCount ≤ sourceFrame.H.length) (retire : retired ≤ sourceFrame.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25)) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = oldState.outputs++[frame] ∧
      out.1.work = frame.work ∧ out.1.work = s.work+(ticks+1) ∧ out.1.machine.nr 59 = s.machine.nr 59 ∧
      SchedulerRootRestoreFrame s.machine out.1.machine ∧
      BernsteinCheckpointTime P slots n m T ε G S full (ticks+(elapsed+absolute)+1) out ∧
      ∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth strength limit
        rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = accounts.charge.accounts := by
  obtain ⟨outputs,work,total,allocation,registers,current⟩ := ready.publish_update old ω replay gate restore publish memory tag
    rootYield rootMatches graphMatches source unitPrefix reported unchanged nonnegative beforeRoot rootFrame metadata
    replayed accounts allocated nativeBefore nativeWork preWork preBudget bitPositive edits retire rootCharge scans
  exact ⟨outputs,work,total,allocation,registers,(position.extend replayed).publish (bernsteinReplayExitTicks s.machine),current⟩

private theorem bernstein59_finish_update : Bernstein59FinishUpdate := by
  intro h c decomposer C K kappa exponent d confidence samplingK sizeRate nativeRate child entry regs targets coord loc rate B
  intro n m T ε G S slots root φ η A program full pieceEntry strength samplerBounds maxBirth limit bits floor
  intro rootStrategy authority rootRate birthRate eraseRate carry callbackRate Authorized Lifetime ω nonnegative
  intro scanPre replayPre replayPost replayPC birthPre erasePre publishPre publishPost gatePre gatePost
  intro restorePre restorePost replayShape gateShape restoreShape publishShape «protected» publicationProtected
  intro publicationQuiet widthPositive restoredMarks first previous state old absolute position room
  intro rootLead rootMetadata frameBudget step nativeTicks rootTicks edits sourceFrame
  intro rootState startNative nativeAt nextRoot nativeReported rootReads rootTapes savedRoot yieldedRoot
  intro rootControls passState rootUnitPrefix entered enteredTape Calibrated ObserveLater
  intro rootFloor baseRecords baseWork oldRows inputBase established reportRecords width adminBudget replayTicks
  intro finished exit exitRoot exitTag exitTape exitMemory scanTicks childTicks scanCharge accounts exitLifetime
  intro exitObserved exitCalibration phases exactOutput exactGraph stagedWork parkedTime saved remaining
  intro retiredBound editCount actualAllocations nativeStartBound totalRootWork rootCharge
  let beforeRoot := saved.saved
  have metadataRoom : metadataHead (atContext rootState.1.machine 1)+9 ≤ rootState.1.machine.nr 56 := by
    have descriptor : rootState.1.machine.nr 57 = state.1.machine.nr 57 :=
      rootControls 57 (by decide)
    simpa only [metadataHead,atContext,Function.update_self,
      Function.update_of_ne (by decide : 57 ≠ 1),descriptor,rootFloor] using rootMetadata
  have preWork : state.1.work ≤ finished.1.work := by
    rw [stagedWork]
    exact (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have preBudget : finished.1.work ≤ state.1.work+rootTicks+scanTicks+childTicks+2 := by
    apply Nat.le_of_eq
    rw [stagedWork]
    ac_rfl
  let publicationAccounts : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork
      sourceFrame.H.length childTicks (finished.1.machine.nr 59) := reportRecords ▸ accounts.charge
  have publicationAccounts_eq : publicationAccounts.charge.accounts = accounts.charge.charge.accounts :=
    frame_accounts_reindex reportRecords accounts.charge
  have publishedAgain := bernstein59_publish_update (sourceFrame := sourceFrame)
    (elapsed := replayTicks+(2+rootTicks)) (editCount := edits.length) (retired := entered.pieces.retirementRows edits)
    (nativeTicks := nativeTicks+1) (rootTicks := rootTicks) (scanTicks := scanTicks) (childTicks := childTicks)
    old ω replayShape gateShape restoreShape publishShape exit exitMemory exitTag yieldedRoot exitRoot exactGraph
    remaining rootUnitPrefix nativeReported exactOutput nonnegative beforeRoot saved.rootFrame metadataRoom
    position phases publicationAccounts
    actualAllocations nativeStartBound totalRootWork preWork preBudget
    widthPositive editCount retiredBound rootCharge scanCharge
  dsimp only at publishedAgain
  obtain ⟨publishedOutputs,publishedWork,publishedClock,allocations,registers,publicTime,
    ⟨current,rootSame,buffersSame,matching,accountMatch⟩⟩ := publishedAgain
  let leaving := bernsteinReplayExitTicks finished.1.machine
  let atSnapshot := step^[leaving] finished
  let output := step atSnapshot
  have budget := frameBudget current publishedOutputs publishedWork
  have quiet := publicationQuiet exit
  have final := bernstein59_after_publication_carry saved.reach quiet (by simp [publicationProtected])
    (by rw [Function.iterate_succ_apply',allocations])
    (by rw [Function.iterate_succ_apply']; exact ⟨current⟩)
  have publicationObservation : BernsteinPublicObservations program slots coord loc.child loc.resume n m T ε G S full
      output.1 current.publication.ledger output.2 root current.publication.root.history := by
    have setup : BernsteinQuiet program slots n m T ε G S finished (leaving+1) «protected» :=
      ⟨quiet.noread,by
        intro i bound
        dsimp only
        intro inside
        exact quiet.avoid i bound (List.mem_cons_of_mem pieceEntry inside)⟩
    have advance := BernsteinPublicObservations.advance_publication (ticks := leaving+1)
      (after := current.publication.samplers) exitObserved.1
    rw [Function.iterate_succ_apply'] at advance
    have transported := advance current.publication.ledger matching allocations setup
    simpa only [rootSame,Function.iterate_succ_apply'] using transported
  have rootStreamAfter : output.2 root = fun i => full root (current.publication.root.history.2.2.length+i) := by
    have publicTape := congrFun (quiet.noread _ le_rfl).1 root
    rw [Function.iterate_succ_apply'] at publicTape
    rw [rootSame]
    apply publicTape.trans
    rw [exitTape,enteredTape,rootTapes,Function.update_self,rootReads]
  refine ⟨room,replayTicks+(2+rootTicks),nextRoot.machine.pc,?_⟩
  dsimp only
  rw [phases]
  have finalReach := final.2
  simp only [Function.iterate_succ_apply'] at finalReach
  refine ⟨⟨by simpa only [replayPC] using exit⟩,exactOutput,?_,current,finalReach,rootStreamAfter,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,publicationObservation,?_,?_,?_,?_⟩
  · have snapshotClock : (publicationSnapshot atSnapshot.1).work = finished.1.work+(leaving+1) :=
      publishedWork.symm.trans publishedClock
    change (↑(publicationSnapshot atSnapshot.1).work : ℝ) - ↑first.work ≤
      updateBudget B m state.1.outputs.length ε at budget
    simpa only [snapshotClock,Nat.add_assoc] using budget
  · exact registers.width.trans exit.cursor.cursor.width
  · exact registers.floor.trans exit.cursor.cursor.offset
  · exact registers.metadata.trans saved.parameters.registers.descriptor
  · exact (registers.registers 41 (by decide)).trans saved.parameters.registers.logStride
  · exact restoredMarks exit.cursor registers
  · intro j lower upper
    rw [buffersSame]
    exact saved.inputAbove j lower upper
  · exact (registers.registers 38 (by decide)).trans exitCalibration.1
  · exact (registers.registers 61 (by decide)).trans exitCalibration.2.1
  · exact registers.strength.trans exitCalibration.2.2
  · rw [registers.metadata]
    have below : finished.1.machine.nr 57 < finished.1.machine.nr 56 := by
      rw [saved.parameters.registers.descriptor,saved.parameters.registers.floor]
      omega
    exact (registers.arrays _ below).2.trans saved.parameters.tolerance
  · intro b member
    have earlier : b ∈ exit.samplers := matching.batches ▸ member
    obtain ⟨slot,paused⟩ := matching.parked b earlier
    exact (exitObserved.2.1 b earlier).transport_memory earlier member slot paused exit.cursor.cursor.offset
      registers.floor registers.metadata (registers.registers 58 (by decide)).ge
      (exit.metadataRoom b earlier) registers.arrays
  · obtain ⟨arena⟩ := exitObserved.2.2
    have rebase := arena.retain (next := current.publication.ledger)
      (by rw [registers.registers 58 (by decide)]) (by
        intro b member
        have earlier : b ∈ exit.samplers := matching.batches ▸ member
        obtain ⟨slot,_⟩ := matching.parked b earlier
        refine ⟨b,earlier,rfl,slot,rfl,exit.cursor.pieces.retained_input_registers b b earlier member slot
          registers.metadata ?_⟩
        intro i bound
        exact (registers.arrays _ (by have fits := exit.metadataRoom b earlier; omega)).1)
    exact ⟨rebase.rebind_root_ranges (fun j lo hi =>
      (congrFun buffersSame j).trans (saved.saved.input_registers_agree savedRoot j lo hi))⟩

  · apply BernsteinLifetimeAccounts.transport exitLifetime
    · intro b member
      have prior : b ∈ exit.samplers := matching.batches ▸ member
      obtain ⟨slot,paused⟩ := matching.parked b prior
      exact ⟨prior,slot,paused⟩
    · intro b member
      have prior : b ∈ exit.samplers := matching.batches ▸ member
      obtain ⟨slot,_⟩ := matching.parked b prior
      rw [slot,allocations,accountMatch,publicationAccounts_eq]

  · rw [registers.registers 58 (by decide),rootSame,nativeReported,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton]
    have bounds := accounts.inputCursor
    dsimp [inputBase,oldRows] at bounds established ⊢
    rw [reportRecords] at bounds
    omega

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction



theorem solution :
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate birthRate eraseRate absolute elapsed : ℕ} {ε C φ A : ℝ} {samplerBounds : ResourceBounds}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {oldState s root : InteractionState}
    {full oldUnread tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {first prior sourceFrame : Snapshot}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior oldState oldUnread authority)
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC s tapes authority)
    (memory : BernsteinReplayMemory false limit origin s.machine) (tag : s.machine.nr 63 = 2)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (rootMatches : ready.root = root.machine) (graphMatches : root.G = s.G)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (unitPrefix : ∀ i ≤ rootYield.tick,
      UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (reported : root.outputs = old.publication.root.outputs++[sourceFrame])
    (unchanged : s.outputs = oldState.outputs) (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (rootFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (position : BernsteinCheckpointTime P slots n m T ε G S full absolute (oldState,oldUnread))
    (replayed : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (oldState,oldUnread) = (s,tapes))
    {editCount retired nativeTicks rootTicks scanTicks childTicks : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum sourceFrame.H.length childTicks (s.machine.nr 59))
    (allocated : s.machine.nr 59 ≤ oldState.machine.nr 59+sourceFrame.H.length)
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : root.work = old.publication.root.work+nativeTicks)
    (preWork : oldState.work ≤ s.work)
    (preBudget : s.work ≤ oldState.work+rootTicks+scanTicks+childTicks+2)
    (bitPositive : 0 < bits) (edits : editCount ≤ sourceFrame.H.length) (retire : retired ≤ sourceFrame.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25)),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = oldState.outputs++[frame] ∧
      out.1.work = frame.work ∧ out.1.work = s.work+(ticks+1) ∧ out.1.machine.nr 59 = s.machine.nr 59 ∧
      SchedulerRootRestoreFrame s.machine out.1.machine ∧
      BernsteinCheckpointTime P slots n m T ε G S full (ticks+(elapsed+absolute)+1) out ∧
      ∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth strength limit
        rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = accounts.charge.accounts) ∧
  (Bernstein59FinishUpdate) :=
  ⟨@bernstein59_publish_update,
    @bernstein59_finish_update⟩

#print axioms solution
