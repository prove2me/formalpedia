-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sampler_lifetime_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T13:04:01.650476+00:00
-- url     : https://prove2.me/submissions/823ae066-8e8c-4033-add9-c619bd3bb30d

import Definitions.hex_db.hex_0a.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerLifetime
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_65.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_cost_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1150000
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

private theorem onlineStep_eq_resume_pausedYield : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    resumeYield n m b T dec paused (S paused.history) =
      onlineStep P n m b T ε G dec S ω s) :=
  scheduler_yield_guard_specifications.2.1

private theorem pausedYield_visible_frame : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2) :=
  scheduler_yield_guard_specifications.2.2.1

private theorem samplerLifetime_yield_outputs : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield),
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem successful_child_work_from_birth : (∀ {P : OnlineProgram} {B : ResourceBounds}
    {n m T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    {accuracy : Graph → Graph → Prop}
    (success : Successful P B n m 0 T η G true S accuracy ω)
    {birthTick tick index : ℕ} {birth current : Snapshot}
    (birthSeen : (interaction P n m 0 T η G true S ω birthTick).outputs[0]? = some birth)
    (currentSeen : (interaction P n m 0 T η G true S ω tick).outputs[index]? = some current),
    (birth.work : ℝ) ≤ initBudget B n m η ∧
      (current.work : ℝ)-birth.work ≤ updateBudget B m index η) :=
  scheduler_child_checkpoint_specifications.2.1

private theorem samplerLifetime_checkpoint_live_sublist : (∀ (batch : PieceBatch),
    batch.checkpoint.live.Sublist batch.start.live) :=
  piece_batch_specifications.2.1

private theorem ChildDeletionCharge.toWorkAccount_bounds : (∀ {callbackRate virtualRate loadRate : ℕ}
    (account : ChildDeletionCharge callbackRate) (creationRecords startupWork : ℕ)
    (startup : startupWork ≤ loadRate*creationRecords)
    (samplerBudget : account.virtual ≤ virtualRate*(account.deletions+1)),
    let a := account.toWorkAccount creationRecords startupWork
    a.startupWork ≤ loadRate*a.creationRecords ∧ (a.deletions = 0 → a.deletionWork = 0) ∧
      a.deletionWork ≤ (callbackRate*(3*virtualRate+1))*(a.deletions+1)) :=
  scheduler_cost_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem SchedulerSamplerCheckpoint.resume {strength : ℕ} {η : ℝ} {b : PieceBatch}
    {S : Strategy} {ω : BucketTape} {paused : InteractionState}
    (saved : SchedulerSamplerCheckpoint strength η b S ω paused)
    (msg : EncodedUpdate) (reply : S paused.history = msg) :
    resumeYield b.start.parent.length b.start.live.length 0 b.start.live.length true paused msg =
      supplyRealParameter 2000 (10000*strength : ℕ)
        (supplyRealParameter 2001 0 (interaction (sampledRefreshProgram strength) b.start.parent.length b.start.live.length 0
          b.start.live.length η b.start.live true S ω (saved.tick+1))) := by
  let P := sampledRefreshProgram strength
  let v := interaction P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω saved.tick
  let stopped := pausedYield P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true ω v
  have delivery := onlineStep_eq_resume_pausedYield (n := b.start.parent.length) (m := b.start.live.length)
    (b := 0) (T := b.start.live.length) (ε := η) (G := b.start.live) (dec := true)
    (S := S) (ω := ω) saved.live.1 saved.live.2.1 saved.live.2.2
  change resumeYield _ _ 0 _ true stopped (S stopped.history) = _ at delivery
  let supplied := supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0 stopped)
  have atPause : paused = supplied := saved.saved
  have response : S stopped.history = msg := by
    have eq := congrArg (fun state : InteractionState => S state.history) atPause
    exact eq.symm.trans reply
  have resumed := congrArg (fun state => resumeYield b.start.parent.length b.start.live.length 0
    b.start.live.length true state msg) atPause
  refine resumed.trans ?_
  change resumeYield _ _ 0 _ true supplied msg = _
  rw [← response,interaction,Function.iterate_succ_apply']
  change resumeYield _ _ 0 _ true supplied (S stopped.history) =
    supplyRealParameter 2000 (10000*strength : ℕ) (supplyRealParameter 2001 0
      (onlineStep P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω v))
  have next : resumeYield b.start.parent.length b.start.live.length 0 b.start.live.length true stopped (S stopped.history) =
      onlineStep P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω v := delivery
  rw [← next]
  by_cases horizon : b.start.live.length+1 ≤ stopped.outputs.length
  · simp [supplied,resumeYield,supplyRealParameter,horizon]
  · cases delivered : deliver b.start.parent.length b.start.live.length 0 true stopped.G (S stopped.history) <;>
      simp [supplied,resumeYield,supplyRealParameter,horizon,delivered]

private theorem BernsteinLiveSampler.current_snapshot {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η batch paused) :
    let P := sampledRefreshProgram strength
    let n := batch.start.parent.length
    let m := batch.start.live.length
    ∃ snapshot, snapshot.work = paused.work ∧
      (interaction P n m 0 m η batch.start.live true actual.strategy actual.tape (actual.saved.tick+1)).outputs[
        paused.outputs.length-1]? = some snapshot := by
  let P := sampledRefreshProgram strength
  let n := batch.start.parent.length
  let m := batch.start.live.length
  let v := interaction P n m 0 m η batch.start.live true actual.strategy actual.tape actual.saved.tick
  let current : Snapshot := ⟨v.G,readOutput v.machine,v.work+1⟩
  have snap := pausedYield_visible_frame (ω := actual.tape) (b := 0) (T := m) (n := n) (m := m) (ε := η)
    (G := batch.start.live) (dec := true) actual.saved.live.1 actual.saved.live.2.1 actual.saved.live.2.2
  have work : paused.work = current.work := by
    rw [actual.saved.saved]
    exact snap.2.2.1
  have index : paused.outputs.length-1 = v.outputs.length := by
    rw [actual.saved.saved]
    change (pausedYield P n m 0 m η batch.start.live true actual.tape v).outputs.length-1 = v.outputs.length
    have outputs : (pausedYield P n m 0 m η batch.start.live true actual.tape v).outputs =
        v.outputs ++ [current] := snap.1
    rw [outputs,List.length_append]
    simp
  have seen : (interaction P n m 0 m η batch.start.live true actual.strategy actual.tape (actual.saved.tick+1)).outputs[
      v.outputs.length]? = some current := by
    rw [interaction,Function.iterate_succ_apply']
    change (onlineStep P n m 0 m η batch.start.live true actual.strategy actual.tape v).outputs[
      v.outputs.length]? = some current
    rw [samplerLifetime_yield_outputs P n m 0 m η batch.start.live true actual.strategy actual.tape v
      actual.saved.live.1 actual.saved.live.2.1 actual.saved.live.2.2]
    simp [current,List.getElem?_append_right]
  refine ⟨current,work.symm,?_⟩
  rwa [index]

private theorem BernsteinLiveSampler.prefix_work {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η batch paused)
    {birthTick : ℕ} {birth : Snapshot}
    (birthSeen : (interaction (sampledRefreshProgram strength) batch.start.parent.length batch.start.live.length
      0 batch.start.live.length η batch.start.live true actual.strategy actual.tape birthTick).outputs[0]? = some birth) :
    (birth.work : ℝ) ≤ initBudget B batch.start.parent.length batch.start.live.length η ∧
      (paused.work : ℝ)-birth.work ≤ updateBudget B batch.start.live.length (paused.outputs.length-1) η := by
  obtain ⟨current,work,seen⟩ := actual.current_snapshot
  simpa only [work] using successful_child_work_from_birth actual.success birthSeen seen

private theorem BernsteinLiveSampler.erase_count {strength maxBirth id : ℕ} {B : ResourceBounds} {η : ℝ}
    {b : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η b paused)
    (present : ∃ e ∈ b.checkpoint.live, e.id = id) :
    ({b with erasedRev := id::b.erasedRev} : PieceBatch).checkpoint.live.length+1 = b.checkpoint.live.length := by
  have sublist := samplerLifetime_checkpoint_live_sublist b
  have unique := (sublist.map Edge.id).nodup actual.validBirth.1
  change (b.checkpoint.live.filter fun e => e.id != id).length+1 = b.checkpoint.live.length
  generalize b.checkpoint.live = edges at unique present ⊢
  induction edges with
  | nil => simp at present
  | cons e tail ih =>
    have distinct := (List.nodup_cons.mp unique).1
    have tailUnique := (List.nodup_cons.mp unique).2
    by_cases here : e.id = id
    · have all (f : Edge) (member : f ∈ tail) : f.id ≠ id := by
        intro same
        exact distinct (List.mem_map.mpr ⟨f,member,same.trans here.symm⟩)
      have kept : tail.filter (fun f => f.id != id) = tail :=
        List.filter_eq_self.mpr (fun f member => by simp [all f member])
      simp [here,kept]
    · have tailPresent : ∃ f ∈ tail, f.id = id := by
        obtain ⟨f,member,hid⟩ := present
        rcases List.mem_cons.mp member with rfl | after
        · exact (here hid).elim
        · exact ⟨f,after,hid⟩
      have removed := ih tailUnique tailPresent
      simp [here]
      omega

private theorem BernsteinLiveSampler.has_deletion_room {strength maxBirth id : ℕ} {B : ResourceBounds} {η : ℝ}
    {b : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η b paused)
    (present : ∃ e ∈ b.checkpoint.live, e.id = id) :
    paused.outputs.length ≤ b.start.live.length := by
  obtain ⟨e,member,_⟩ := present
  have nonempty : 0 < b.checkpoint.live.length := List.length_pos_of_mem member
  have count := actual.remaining
  rw [actual.ordinal]
  omega

private theorem BernsteinSamplerWork.at_birth {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState} {callbackRate : ℕ}
    (actual : BernsteinLiveSampler strength maxBirth B η batch paused)
    (first : paused.outputs.length = 1) : Nonempty (BernsteinSamplerWork actual callbackRate) := by
  obtain ⟨birth,same,seen⟩ := actual.current_snapshot
  refine ⟨⟨birth,actual.saved.tick+1,?_,ChildDeletionCharge.empty _,?_,first⟩⟩
  · simpa only [first,Nat.sub_self] using seen
  · simpa [ChildDeletionCharge.empty] using same.symm

private theorem BernsteinSamplerWork.bounds {strength maxBirth callbackRate : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    {actual : BernsteinLiveSampler strength maxBirth B η batch paused}
    (work : BernsteinSamplerWork actual callbackRate) :
    (work.birth.work : ℝ) ≤ initBudget B batch.start.parent.length batch.start.live.length η ∧
      (work.updates.virtual : ℝ) ≤ updateBudget B batch.start.live.length work.updates.deletions η := by
  have measured := actual.prefix_work work.firstOutput
  rw [work.elapsed,Nat.cast_add,work.count,Nat.add_sub_cancel,add_sub_cancel_left] at measured
  exact measured

private theorem BernsteinSamplerWork.erase_account
    {strength maxBirth callbackRate virtualRate loadRate id : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused next : InteractionState}
    {actual : BernsteinLiveSampler strength maxBirth B η batch paused}
    {later : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (prior : BernsteinSamplerWork actual callbackRate)
    (sameStrategy : later.strategy = actual.strategy) (sameTape : later.tape = actual.tape)
    (virtualTicks physicalTicks records startup : ℕ)
    (elapsed : next.work = paused.work+(virtualTicks+1)) (published : next.outputs.length = paused.outputs.length+1)
    (growth : next.machine.nm 0 ≤ paused.machine.nm 0+virtualTicks)
    (shrink : paused.machine.nm 0 ≤ next.machine.nm 0+2*(virtualTicks+1))
    (callback : physicalTicks ≤ callbackRate*(virtualTicks+
      (max (paused.machine.nm 0) (next.machine.nm 0)-min (paused.machine.nm 0) (next.machine.nm 0))+1))
    (startupBound : startup ≤ loadRate*records)
    (rate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)) :
    ∃ charge : BernsteinSamplerWork later callbackRate,
      charge.updates.deletions = prior.updates.deletions+1 ∧
      charge.updates.physical = prior.updates.physical+physicalTicks ∧
      let account := charge.updates.toWorkAccount records startup
      account.startupWork ≤ loadRate*account.creationRecords ∧ (account.deletions = 0 → account.deletionWork = 0) ∧
        account.deletionWork ≤ (callbackRate*(3*virtualRate+1))*(account.deletions+1) := by
  let charge := prior.erase sameStrategy sameTape (virtualTicks+1) physicalTicks elapsed published
    (by omega) shrink (callback.trans (Nat.mul_le_mul_left _ (by omega)))
  have measured := charge.bounds.2.trans (rate charge.updates.deletions)
  have virtualBound : charge.updates.virtual ≤ virtualRate*(charge.updates.deletions+1) := by
    exact_mod_cast measured
  exact ⟨charge,rfl,rfl,charge.updates.toWorkAccount_bounds records startup startupBound virtualBound⟩

private theorem deliver_empty_message : (∀ (n m b : ℕ) (dec : Bool) (G : Graph),
    deliver n m b dec G ([], []) = none) :=
  scheduler_yield_guard_specifications.1

private theorem sampler_pause_machine (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (ω : BucketTape) (s : InteractionState) (running : s.done = false) (live : s.machine.halted = false)
    (fetch : P[s.machine.pc]? = some .yield) :
    (pausedYield P n m 0 T η G true ω s).machine = {s.machine with pc := s.machine.pc+1} := by
  simp [pausedYield,onlineStep,running,live,fetch,deliver_empty_message]

private noncomputable def visibleCheckpointWitness {strength maxBirth : ℕ} {η : ℝ} {b : PieceBatch}
    {S : Strategy} {ω : BucketTape} {paused : InteractionState} {B : ResourceBounds}
    (saved : SchedulerSamplerCheckpoint strength η b S ω paused)
    (born : b.start.live = b.checkpoint.birth) (labels : b.start.parent = b.checkpoint.parent)
    (current : paused.G = b.checkpoint.live) (capacity : b.start.live.length ≤ maxBirth)
    (success : Successful (sampledRefreshProgram strength) B b.start.parent.length b.start.live.length 0
      b.start.live.length η b.start.live true S
      (fun live H => opNorm (laplacian b.start.parent.length H-laplacian b.start.parent.length live) ≤
        η*initialMaxDegree b.start.parent.length b.start.live) ω) :
    ChildCheckpoint (sampledRefreshProgram strength) B maxBirth η b.checkpoint (readOutput paused.machine) := by
  let P := sampledRefreshProgram strength
  let v := interaction P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω saved.tick
  have pausedFrame := pausedYield_visible_frame (ω := ω) (b := 0) (T := b.start.live.length)
    (n := b.start.parent.length) (m := b.start.live.length) (ε := η) (G := b.start.live) (dec := true)
    saved.live.1 saved.live.2.1 saved.live.2.2
  have graph : v.G = b.checkpoint.live := by
    rw [saved.saved] at current
    exact pausedFrame.2.1.symm.trans current
  have output : readOutput paused.machine = readOutput v.machine := by
    have savedOut := congrArg (fun s : InteractionState => readOutput s.machine) saved.saved
    have machine := sampler_pause_machine P b.start.parent.length b.start.live.length b.start.live.length η b.start.live ω
      v saved.live.1 saved.live.2.1 saved.live.2.2
    have same := congrArg readOutput machine
    exact savedOut.trans same
  refine ⟨b.start.live.length,capacity,b.start.live.length,S,ω,by rwa [← born,← labels],?_⟩
  refine ⟨saved.tick+1,v.outputs.length,v.work+1,?_⟩
  rw [← born,← labels,interaction,Function.iterate_succ_apply']
  change (onlineStep P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω v).outputs[
    v.outputs.length]? = _
  rw [samplerLifetime_yield_outputs P b.start.parent.length b.start.live.length 0 b.start.live.length η b.start.live true S ω v
    saved.live.1 saved.live.2.1 saved.live.2.2,graph,output]
  simp [List.getElem?_append_right]

private theorem samplerLifetime_visibleCheckpoint : (∀ {strength maxBirth : ℕ} {η : ℝ} {b : PieceBatch}
    {S : Strategy} {ω : BucketTape} {paused : InteractionState} {B : ResourceBounds}
    (saved : SchedulerSamplerCheckpoint strength η b S ω paused)
    (born : b.start.live = b.checkpoint.birth) (labels : b.start.parent = b.checkpoint.parent)
    (current : paused.G = b.checkpoint.live) (capacity : b.start.live.length ≤ maxBirth)
    (success : Successful (sampledRefreshProgram strength) B b.start.parent.length b.start.live.length 0
      b.start.live.length η b.start.live true S
      (fun live H => opNorm (laplacian b.start.parent.length H-laplacian b.start.parent.length live) ≤
        η*initialMaxDegree b.start.parent.length b.start.live) ω),
    Nonempty (ChildCheckpoint (sampledRefreshProgram strength) B maxBirth η b.checkpoint (readOutput paused.machine))) := by
  intro strength maxBirth η b S ω paused B saved born labels current capacity success
  exact ⟨visibleCheckpointWitness saved born labels current capacity success⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {strength : ℕ} {η : ℝ} {b : PieceBatch}
    {S : Strategy} {ω : BucketTape} {paused : InteractionState}
    (saved : SchedulerSamplerCheckpoint strength η b S ω paused)
    (msg : EncodedUpdate) (reply : S paused.history = msg),
    resumeYield b.start.parent.length b.start.live.length 0 b.start.live.length true paused msg =
      supplyRealParameter 2000 (10000*strength : ℕ)
        (supplyRealParameter 2001 0 (interaction (sampledRefreshProgram strength) b.start.parent.length b.start.live.length 0
          b.start.live.length η b.start.live true S ω (saved.tick+1)))) ∧
  (∀ {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η batch paused),
    let P := sampledRefreshProgram strength
    let n := batch.start.parent.length
    let m := batch.start.live.length
    ∃ snapshot, snapshot.work = paused.work ∧
      (interaction P n m 0 m η batch.start.live true actual.strategy actual.tape (actual.saved.tick+1)).outputs[
        paused.outputs.length-1]? = some snapshot) ∧
  (∀ {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η batch paused)
    {birthTick : ℕ} {birth : Snapshot}
    (birthSeen : (interaction (sampledRefreshProgram strength) batch.start.parent.length batch.start.live.length
      0 batch.start.live.length η batch.start.live true actual.strategy actual.tape birthTick).outputs[0]? = some birth),
    (birth.work : ℝ) ≤ initBudget B batch.start.parent.length batch.start.live.length η ∧
      (paused.work : ℝ)-birth.work ≤ updateBudget B batch.start.live.length (paused.outputs.length-1) η) ∧
  (∀ {strength maxBirth id : ℕ} {B : ResourceBounds} {η : ℝ}
    {b : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η b paused)
    (present : ∃ e ∈ b.checkpoint.live, e.id = id),
    ({b with erasedRev := id::b.erasedRev} : PieceBatch).checkpoint.live.length+1 = b.checkpoint.live.length) ∧
  (∀ {strength maxBirth id : ℕ} {B : ResourceBounds} {η : ℝ}
    {b : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η b paused)
    (present : ∃ e ∈ b.checkpoint.live, e.id = id),
    paused.outputs.length ≤ b.start.live.length) ∧
  (∀ {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState} {callbackRate : ℕ}
    (actual : BernsteinLiveSampler strength maxBirth B η batch paused)
    (first : paused.outputs.length = 1),
    Nonempty (BernsteinSamplerWork actual callbackRate)) ∧
  (∀ {strength maxBirth callbackRate : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    {actual : BernsteinLiveSampler strength maxBirth B η batch paused}
    (work : BernsteinSamplerWork actual callbackRate),
    (work.birth.work : ℝ) ≤ initBudget B batch.start.parent.length batch.start.live.length η ∧
      (work.updates.virtual : ℝ) ≤ updateBudget B batch.start.live.length work.updates.deletions η) ∧
  (∀ {strength maxBirth callbackRate virtualRate loadRate id : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused next : InteractionState}
    {actual : BernsteinLiveSampler strength maxBirth B η batch paused}
    {later : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (prior : BernsteinSamplerWork actual callbackRate)
    (sameStrategy : later.strategy = actual.strategy) (sameTape : later.tape = actual.tape)
    (virtualTicks physicalTicks records startup : ℕ)
    (elapsed : next.work = paused.work+(virtualTicks+1)) (published : next.outputs.length = paused.outputs.length+1)
    (growth : next.machine.nm 0 ≤ paused.machine.nm 0+virtualTicks)
    (shrink : paused.machine.nm 0 ≤ next.machine.nm 0+2*(virtualTicks+1))
    (callback : physicalTicks ≤ callbackRate*(virtualTicks+
      (max (paused.machine.nm 0) (next.machine.nm 0)-min (paused.machine.nm 0) (next.machine.nm 0))+1))
    (startupBound : startup ≤ loadRate*records)
    (rate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)),
    ∃ charge : BernsteinSamplerWork later callbackRate,
      charge.updates.deletions = prior.updates.deletions+1 ∧
      charge.updates.physical = prior.updates.physical+physicalTicks ∧
      let account := charge.updates.toWorkAccount records startup
      account.startupWork ≤ loadRate*account.creationRecords ∧ (account.deletions = 0 → account.deletionWork = 0) ∧
        account.deletionWork ≤ (callbackRate*(3*virtualRate+1))*(account.deletions+1)) ∧
  (∀ {strength maxBirth : ℕ} {η : ℝ} {b : PieceBatch}
    {S : Strategy} {ω : BucketTape} {paused : InteractionState} {B : ResourceBounds}
    (saved : SchedulerSamplerCheckpoint strength η b S ω paused)
    (born : b.start.live = b.checkpoint.birth) (labels : b.start.parent = b.checkpoint.parent)
    (current : paused.G = b.checkpoint.live) (capacity : b.start.live.length ≤ maxBirth)
    (success : Successful (sampledRefreshProgram strength) B b.start.parent.length b.start.live.length 0
      b.start.live.length η b.start.live true S
      (fun live H => opNorm (laplacian b.start.parent.length H-laplacian b.start.parent.length live) ≤
        η*initialMaxDegree b.start.parent.length b.start.live) ω),
    Nonempty (ChildCheckpoint (sampledRefreshProgram strength) B maxBirth η b.checkpoint (readOutput paused.machine))) :=
  ⟨@SchedulerSamplerCheckpoint.resume, @BernsteinLiveSampler.current_snapshot, @BernsteinLiveSampler.prefix_work, @BernsteinLiveSampler.erase_count, @BernsteinLiveSampler.has_deletion_room, @BernsteinSamplerWork.at_birth, @BernsteinSamplerWork.bounds, @BernsteinSamplerWork.erase_account, @samplerLifetime_visibleCheckpoint⟩

#print axioms solution
