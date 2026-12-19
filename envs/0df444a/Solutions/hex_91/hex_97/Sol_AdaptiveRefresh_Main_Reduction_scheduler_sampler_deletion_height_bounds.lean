-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sampler_deletion_height_bounds
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T17:19:34.991145+00:00
-- url     : https://prove2.me/submissions/8da0713a-1f7b-4c7f-8a65-b7d2a9f069a4

import Definitions.hex_f7.hex_e7.Def_AdaptiveRefresh_Main_RAMProgram
import Theorems.hex_07.hex_d9.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_exact_trace
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_e0.hex_41.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_height_initialization
import Theorems.hex_bc.hex_ad.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_loop_height_charge
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications

set_option autoImplicit false
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation
namespace AdaptiveRefresh.Main.Reduction

set_option linter.defProp false in
private abbrev sampledLoop_step_with_charge := @scheduler_sampler_loop_height_charge

set_option linter.defProp false in
private abbrev sampledRefreshProgram_init := @scheduler_sampler_height_initialization


private theorem heightBounds_onlineStep_outputs_prefix : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    s.outputs <+: (onlineStep P n m b T ε G dec S ω s).outputs) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem interaction_previous_yield : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (ticks : ℕ)
    (hasOutput : 0 < (interaction P n m b T ε G dec S ω ticks).outputs.length),
    ∃ i < ticks,
      let v := interaction P n m b T ε G dec S ω i
      v.done = false ∧ v.machine.halted = false ∧ P[v.machine.pc]? = some .yield ∧
      (interaction P n m b T ε G dec S ω (i+1)).outputs = (interaction P n m b T ε G dec S ω ticks).outputs) :=
  scheduler_yield_guard_specifications.2.2.2.2.2.2.2.1

private theorem schedulerDrawCount_mono : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    Monotone (fun ticks =>
      ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.1

private theorem new_output_is_live_yield {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hNew : s.outputs.length < (onlineStep P n m b T ε G dec S ω s).outputs.length) :
    s.done = false ∧ s.machine.halted = false ∧ P[s.machine.pc]? = some .yield := by
  have hStop : ¬(s.done = true ∨ s.machine.halted = true) := by
    intro h
    simp [onlineStep, h] at hNew
  refine ⟨Bool.eq_false_iff.mpr (fun h => hStop (Or.inl h)),
    Bool.eq_false_iff.mpr (fun h => hStop (Or.inr h)), ?_⟩
  cases hGet : P[s.machine.pc]? with
  | none => simp [onlineStep, hStop, hGet] at hNew
  | some op =>
    cases op <;> simp [onlineStep, hStop, hGet] at hNew ⊢

private theorem deletionHeight_onlineStep_yield_outputs : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield),
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem deletionHeight_interaction_outputs_prefix : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j),
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem deletionHeight_interaction_after_inactive : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hinactive : (interaction P n m b T ε G dec S ω i).done = true ∨
      (interaction P n m b T ε G dec S ω i).machine.halted = true),
    interaction P n m b T ε G dec S ω j = interaction P n m b T ε G dec S ω i) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem deletionHeight_onlineRun_same_outputs_graph : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).outputs = s.outputs),
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).G = s.G) :=
  scheduler_yield_guard_specifications.2.2.2.2.2.1

private theorem deletionHeight_onlineStep_eq_resume_pausedYield : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    resumeYield n m b T dec paused (S paused.history) =
      onlineStep P n m b T ε G dec S ω s) :=
  scheduler_yield_guard_specifications.2.1

private theorem deletionHeight_pausedYield_visible_frame : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2) :=
  scheduler_yield_guard_specifications.2.2.1

private theorem sampler_interaction_add (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (tape : ℕ → ℝ) (a b : ℕ) :
    (onlineStep P n m 0 T η G true S tape)^[b] (interaction P n m 0 T η G true S tape a) =
      interaction P n m 0 T η G true S tape (b+a) := by
  simp only [interaction,Function.iterate_add_apply]

private theorem deliver_dec_some {n m b : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m b true G msg = some G') :
    ∃ id, msg = ([1, id], []) ∧ (∃ e ∈ G, e.id = id) ∧
      G' = G.filter (fun e => e.id ≠ id) := by
  unfold deliver at h
  split at h
  · simp at h
  · rename_i id
    split at h
    · exact ⟨id, rfl, ‹_›, (Option.some.inj h).symm⟩
    · contradiction
  · contradiction

private theorem sampler_accepted_deletion (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (tape : ℕ → ℝ) (before : InteractionState)
    (running : before.done = false) (live : before.machine.halted = false)
    (atYield : P[before.machine.pc]? = some .yield)
    (accepted : (onlineStep P n m 0 T η G true S tape before).done = false) :
    let next := onlineStep P n m 0 T η G true S tape before
    (∃ id, next.G = before.G.filter (fun e => decide (e.id ≠ id))) ∧ next.history.2.2 = before.history.2.2 := by
  let next := onlineStep P n m 0 T η G true S tape before
  let paused := pausedYield P n m 0 T η G true tape before
  have real : resumeYield n m 0 T true paused (S paused.history) = next :=
    deletionHeight_onlineStep_eq_resume_pausedYield running live atYield
  have visible := deletionHeight_pausedYield_visible_frame (n := n) (m := m) (b := 0) (T := T) (ε := η)
    (G := G) (dec := true) (ω := tape) running live atYield
  have done : paused.done = true := visible.2.2.2.1
  have graph : paused.G = before.G := visible.2.1
  have reads : paused.history.2.2 = before.history.2.2 := visible.2.2.2.2
  have resumed : (resumeYield n m 0 T true paused (S paused.history)).done = false := by rw [real]; exact accepted
  by_cases horizon : T+1 ≤ paused.outputs.length
  · simp only [resumeYield,if_pos horizon,done,Bool.true_eq_false] at resumed
  · cases delivered : deliver n m 0 true paused.G (S paused.history) with
    | none => simp only [resumeYield,if_neg horizon,delivered,done,Bool.true_eq_false] at resumed
    | some nextGraph =>
      obtain ⟨id,_,_,filtered⟩ := deliver_dec_some delivered
      change (∃ id, next.G = before.G.filter (fun e => decide (e.id ≠ id))) ∧ next.history.2.2 = before.history.2.2
      rw [← real]
      simp only [resumeYield,if_neg horizon,delivered]
      rw [filtered,graph]
      exact ⟨⟨id,rfl⟩,reads⟩

theorem exactSampler_yield_height (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (tape : ℕ → ℝ)
    (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1) (positive : 0 < η)
    (exactMode : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1) (ticks : ℕ) :
    let P := RAMImplementation.sampledRefreshProgram K
    let v := interaction P n m 0 T η G true S tape ticks
    v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.machine.nm 0 = v.G.length := by
  dsimp only
  intro running alive fetch
  let P := RAMImplementation.sampledRefreshProgram K
  let run := onlineStep P n m 0 T η G true S tape
  let v := interaction P n m 0 T η G true S tape ticks
  let snapshot : Snapshot := ⟨v.G,readOutput v.machine,v.work+1⟩
  obtain ⟨first,_,finish,done,_,all⟩ := RAMImplementation.ram_exact_trace K n m T η G S tape valid capacity unit positive exactMode
  have target : (interaction P n m 0 T η G true S tape (ticks+1)).outputs[v.outputs.length]? = some snapshot := by
    rw [interaction,Function.iterate_succ_apply']
    change (run v).outputs[v.outputs.length]? = some snapshot
    rw [deletionHeight_onlineStep_yield_outputs P n m 0 T η G true S tape v running alive fetch]
    simp [List.getElem?_append_right,snapshot]
  have found : (interaction P n m 0 T η G true S tape finish).outputs[v.outputs.length]? = some snapshot := by
    rcases le_total (ticks+1) finish with earlier | later
    · have pre := deletionHeight_interaction_outputs_prefix P n m 0 T η G true S tape earlier
      have ix := (List.getElem?_eq_some_iff.mp target).1
      have matchAt := List.prefix_iff_getElem?.mp pre v.outputs.length ix
      rw [List.getElem?_eq_getElem ix] at target
      exact matchAt.trans target
    · rwa [deletionHeight_interaction_after_inactive P n m 0 T η G true S tape later (Or.inl done)] at target
  simpa only [snapshot,readOutput,List.length_map,List.length_range] using (all _ _ found).2.1.length_eq

private theorem filter_one_id_length (G : Graph) (id : ℕ) (unique : (G.map Edge.id).Nodup) :
    G.length ≤ (G.filter fun e => decide (e.id ≠ id)).length+1 := by
  induction G with
  | nil => simp
  | cons edge rest ih =>
    obtain ⟨different,tail⟩ := List.nodup_cons.mp unique
    by_cases equals : edge.id = id
    · have keep : rest.filter (fun e => decide (e.id ≠ id)) = rest := by
        apply List.filter_eq_self.mpr
        intro e member
        apply decide_eq_true
        intro bad
        exact different (List.mem_map.mpr ⟨e,member,bad.trans equals.symm⟩)
      rw [List.filter_cons,if_neg (by simp [equals]),keep]
      simp
    · have bound := ih tail
      rw [List.filter_cons,if_pos (by simp [equals])]
      simp only [List.length_cons]
      omega

theorem exactSampler_deletion_shrink (K n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (tape : ℕ → ℝ)
    (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η)
    (exactMode : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1) (start ticks : ℕ) :
    let P := RAMImplementation.sampledRefreshProgram K
    let run := onlineStep P n m 0 T η G true S tape
    let before := interaction P n m 0 T η G true S tape start
    let ch := run before
    let v := run^[ticks] ch
    (before.G.map Edge.id).Nodup →
    before.done = false → before.machine.halted = false → P[before.machine.pc]? = some .yield →
    ch.done = false → v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield →
    v.outputs = ch.outputs → before.machine.nm 0 ≤ v.machine.nm 0+1 := by
  dsimp only
  intro unique running live atYield accepted nextRunning nextLive nextYield sameOutputs
  let P := RAMImplementation.sampledRefreshProgram K
  let run := onlineStep P n m 0 T η G true S tape
  let before := interaction P n m 0 T η G true S tape start
  let ch := run before
  let v := run^[ticks] ch
  have beforeHeight := exactSampler_yield_height K n m T η G S tape valid capacity unit positive exactMode
    start running live atYield
  have atNext : v = interaction P n m 0 T η G true S tape (ticks+(start+1)) := by
    have next : ch = interaction P n m 0 T η G true S tape (start+1) := by
      simp only [ch,before,run,interaction,Function.iterate_succ_apply']
    change run^[ticks] ch = _
    rw [next]
    exact sampler_interaction_add P n m T η G S tape (start+1) ticks
  have afterHeight := exactSampler_yield_height K n m T η G S tape valid capacity unit positive exactMode
    (ticks+(start+1)) (by rwa [← atNext]) (by rwa [← atNext]) (by rwa [← atNext])
  rw [← atNext] at afterHeight
  have held := deletionHeight_onlineRun_same_outputs_graph ch ticks sameOutputs
  obtain ⟨⟨id,filtered⟩,_⟩ := sampler_accepted_deletion P n m T η G S tape before running live atYield accepted
  change ch.G = _ at filtered
  change before.machine.nm 0 ≤ v.machine.nm 0+1
  rw [show before.machine.nm 0 = before.G.length from beforeHeight,afterHeight,show v.G = ch.G from held,filtered]
  exact filter_one_id_length before.G id unique

private theorem gapSelection_length_le_draws (q : ℝ) (tape : ℕ → ℝ) (start offset count : ℕ) :
    (RAMImplementation.gapSelect q tape start offset count).length ≤ RAMImplementation.GuardedGapCollector.draws q tape start count := by
  induction count using Nat.strong_induction_on generalizing start offset with
  | h count smaller =>
    rw [RAMImplementation.gapSelect,RAMImplementation.GuardedGapCollector.draws]
    by_cases empty : count = 0
    · subst count
      simp
    · by_cases good : RAMImplementation.geometricGap q (tape start) count < count
      · simp only [empty,good,dif_neg,dif_pos,if_pos,List.length_cons,not_false_eq_true]
        have tail := smaller (count-RAMImplementation.geometricGap q (tape start) count-1) (by omega)
          (start+1) (offset+RAMImplementation.geometricGap q (tape start) count+1)
        omega
      · simp [empty,good]

private theorem sampledRepair_grows_by_draws {H H' remaining added : List ℕ} {keep : ℕ → Bool}
    (shape : H'.Perm (remaining++added)) (surviving : remaining.Perm (H.filter keep))
    {q : ℝ} {tape : ℕ → ℝ} {start length : ℕ}
    (selected : added.length = (RAMImplementation.gapSelect q tape start 0 length).length) :
    H'.length ≤ H.length+RAMImplementation.GuardedGapCollector.draws q tape start length := by
  rw [shape.length_eq,List.length_append,surviving.length_eq,selected]
  exact Nat.add_le_add (List.length_filter_le _ _) (gapSelection_length_le_draws q tape start 0 length)

/-- One repair can add at most one output row per draw. Derive the
bound from the sampler's existing block simulation and selected ranks. -/
theorem sampledLoop_repair_grows_by_draws (K n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (tape : ℕ → ℝ) (s : InteractionState) (H : List ℕ)
    (halves : ℕ → List ℕ) (weights : ℕ → ℝ) (live : ℕ → Bool) (ref : RefreshState n)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (dense : n < G.length) (sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (ready : RAMImplementation.SampledLoopInv K n m T η G s H halves weights live ref) (outputs : s.outputs.length = ref.deletions)
    (repairs : (counterChoice (initialMaxDegree n G) false ref).isSome = true ∨
      (degreeChoice η (initialMaxDegree n G) ref).isSome = true) :
    ∃ ticks H' halves' weights' ref', 0 < ticks ∧
      let t := (onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S tape)^[ticks] s
      RAMImplementation.SampledLoopInv K n m T η G t H' halves' weights' live ref' ∧
      t.outputs = s.outputs ∧ t.work = s.work+ticks ∧ ref'.deletions = ref.deletions ∧
      t.machine.nm 0+s.history.2.2.length ≤ s.machine.nm 0+t.history.2.2.length ∧
      s.machine.nm 0 ≤ t.machine.nm 0+2*ticks := by
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  let run := onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S tape
  have branch := sampledLoop_step_with_charge true false K n m T η G S tape s H halves weights live ref
    strength valid capacity unit positive dense sampled draws ready outputs
  have charge (u : Fin n) (ticks : ℕ) (H' : List ℕ) (halves' : ℕ → List ℕ) (weights' : ℕ → ℝ)
      (estimate : Fin n → ℝ) (remaining added : List ℕ)
      (inv : RAMImplementation.SampledLoopInv K n m T η G (run^[ticks] s) H' halves' weights' live
        {ref with H := readOutput (run^[ticks] s).machine,estimated := estimate})
      (work : (run^[ticks] s).work = s.work+ticks) (same : (run^[ticks] s).outputs = s.outputs)
      (used : (run^[ticks] s).history.2.2.length = s.history.2.2.length+
        (1+RAMImplementation.GuardedGapCollector.draws (1-p) tape (s.history.2.2.length+1) (incident ref.live u.val).length))
      (after : H'.Perm (remaining++added))
      (kept : remaining.Perm (H.filter fun idx =>
        let edge := G.getD idx ⟨0,0,0,0⟩; edge.u ≠ u.val ∧ edge.v ≠ u.val))
      (selected : sampledBatchPost true G (incident ref.live u.val) added
        (RAMImplementation.gapSelect (1-p) tape (s.history.2.2.length+1) 0 (incident ref.live u.val).length)) :
      0 < ticks ∧ (run^[ticks] s).machine.nm 0+s.history.2.2.length ≤ s.machine.nm 0+(run^[ticks] s).history.2.2.length := by
    have positive : 0 < ticks := by
      by_contra! zero
      have hz : ticks = 0 := by omega
      simp [hz] at used
    refine ⟨positive,?_⟩
    have growing := sampledRepair_grows_by_draws after kept selected.1
    rw [inv.inv.len_eq,ready.inv.len_eq,used]
    omega
  cases counter : counterChoice Δ false ref with
  | some u =>
    simp only [counter,Δ,p] at branch
    obtain ⟨ticks,_,H',halves',weights',estimate,remaining,added,inv,work,same,_,_,_,used,after,kept,selected,_,_,shrink⟩ := branch
    obtain ⟨spent,bound⟩ := charge u ticks H' halves' weights' estimate remaining added inv work same used after kept selected
    exact ⟨ticks,H',halves',weights',_,spent,inv,same,work,rfl,bound,by rw [ready.inv.len_eq]; exact shrink⟩
  | none =>
    cases degree : degreeChoice η Δ ref with
    | none => simp [counter,degree,Δ] at repairs
    | some u =>
      simp only [counter,degree,Δ,p] at branch
      obtain ⟨ticks,_,H',halves',weights',estimate,remaining,added,inv,work,same,_,_,_,used,after,kept,selected,_,_,shrink⟩ := branch
      obtain ⟨spent,bound⟩ := charge u ticks H' halves' weights' estimate remaining added inv work same used after kept selected
      exact ⟨ticks,H',halves',weights',_,spent,inv,same,work,rfl,bound,by rw [ready.inv.len_eq]; exact shrink⟩


/-- When a child yields, its output height is unchanged by the yield
itself. An accepted deletion leads to the next loop boundary with the
same growth bound as a repair. -/
theorem sampledLoop_yield_grows_by_draws (K n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (tape : ℕ → ℝ) (s : InteractionState) (H : List ℕ)
    (halves : ℕ → List ℕ) (weights : ℕ → ℝ) (live : ℕ → Bool) (ref : RefreshState n)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (dense : n < G.length) (sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (ready : RAMImplementation.SampledLoopInv K n m T η G s H halves weights live ref) (outputs : s.outputs.length = ref.deletions)
    (counter : counterChoice (initialMaxDegree n G) false ref = none) (degree : degreeChoice η (initialMaxDegree n G) ref = none) :
    ∃ ky ≤ 8,
      let P := RAMImplementation.sampledRefreshProgram K
      let run := onlineStep P n m 0 T η G true S tape
      let y := run^[ky] s
      let next := run y
      y.outputs = s.outputs ∧ y.machine.nm 0 = s.machine.nm 0 ∧ y.history = s.history ∧
      y.done = false ∧ y.machine.halted = false ∧ P[y.machine.pc]? = some .yield ∧
      (next.done = false → ∃ ticks H' halves' weights' live' ref',
        let t := run^[ticks] next
        RAMImplementation.SampledLoopInv K n m T η G t H' halves' weights' live' ref' ∧ t.outputs.length = ref'.deletions ∧
        t.outputs = next.outputs ∧ t.machine.nm 0+s.history.2.2.length ≤ s.machine.nm 0+t.history.2.2.length ∧
        s.machine.nm 0 ≤ t.machine.nm 0+2*ticks) := by
  have branch := sampledLoop_step_with_charge true false K n m T η G S tape s H halves weights live ref
    strength valid capacity unit positive dense sampled draws ready outputs
  simp only [counter,degree] at branch
  obtain ⟨ky,bound,details⟩ := branch
  let P := RAMImplementation.sampledRefreshProgram K
  let run := onlineStep P n m 0 T η G true S tape
  let y := run^[ky] s
  let next := run y
  obtain ⟨_,history,_,prior,_,snap,advance⟩ := details
  have more : y.outputs.length < next.outputs.length := by rw [snap,prior,List.length_append]; simp
  obtain ⟨running,alive,fetch⟩ := new_output_is_live_yield more
  have shape := deletionHeight_onlineStep_yield_outputs P n m 0 T η G true S tape y running alive fetch
  rw [snap,prior] at shape
  have page := List.singleton_inj.mp (List.append_cancel_left shape)
  have height : y.machine.nm 0 = s.machine.nm 0 := by
    have graphs := congrArg Snapshot.H page
    simpa only [readOutput,List.length_map,List.length_range] using congrArg List.length (graphs.symm.trans ready.ro_eq.symm)
  refine ⟨ky,bound,prior,height,history,running,alive,fetch,?_⟩
  intro continues
  split at advance
  · simp_all
  · obtain ⟨id,idx,edge,hu,_,_,_,hidx,_,_,ticks,_,H',halves',weights',estimate,remaining,added,inv,_,same,used,after,
      kept,selected,_,_,shrink⟩ := advance
    have growth := sampledRepair_grows_by_draws after kept selected.1
    refine ⟨ticks,H',halves',weights',_,_,inv,?_,same,?_,by rwa [ready.inv.len_eq]⟩
    · rw [same,snap,List.length_append,List.length_singleton,outputs]
    · rw [inv.inv.len_eq,ready.inv.len_eq,used]
      omega

structure SampledYieldBoundary (K n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (tape : ℕ → ℝ) (before : InteractionState) where
  head : InteractionState
  H : List ℕ
  halves : ℕ → List ℕ
  weights : ℕ → ℝ
  active : ℕ → Bool
  model : RefreshState n
  ticks : ℕ
  ready : RAMImplementation.SampledLoopInv K n m T η G head H halves weights active model
  outputs : head.outputs.length = model.deletions
  counter : counterChoice (initialMaxDegree n G) false model = none
  degree : degreeChoice η (initialMaxDegree n G) model = none
  same : before.outputs = head.outputs
  actual : before = (onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S tape)^[ticks] head

/-- Accumulate growth bounds through the repairs between the loop
head and the next private yield. -/
theorem sampledLoop_next_yield_growth (K n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (tape : ℕ → ℝ)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (dense : n < G.length) (sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (s : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (weights : ℕ → ℝ) (live : ℕ → Bool) (ref : RefreshState n)
    (ready : RAMImplementation.SampledLoopInv K n m T η G s H halves weights live ref) (outputs : s.outputs.length = ref.deletions)
    (steps : ℕ) :
    let P := RAMImplementation.sampledRefreshProgram K
    let run := onlineStep P n m 0 T η G true S tape
    let v := run^[steps] s
    v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = s.outputs →
    v.machine.nm 0+s.history.2.2.length ≤ s.machine.nm 0+v.history.2.2.length ∧
      Nonempty (SampledYieldBoundary K n m T η G S tape v) ∧ s.machine.nm 0 ≤ v.machine.nm 0+2*steps := by
  let P := RAMImplementation.sampledRefreshProgram K
  let run := onlineStep P n m 0 T η G true S tape
  have monotone (q : InteractionState) : Monotone (fun k => (run^[k] q).outputs.length) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Function.iterate_succ_apply']
    exact List.IsPrefix.length_le (heightBounds_onlineStep_outputs_prefix P n m 0 T η G true S tape _)
  induction steps using Nat.strong_induction_on generalizing s H halves weights live ref with
  | h steps prior =>
    dsimp only
    intro running alive fetch same
    let v := run^[steps] s
    have grows (i : ℕ) (ready : (run^[i] s).done = false) (live : (run^[i] s).machine.halted = false)
        (atYield : P[(run^[i] s).machine.pc]? = some .yield) : (run^[i] s).outputs.length < (run^[i+1] s).outputs.length := by
      rw [Function.iterate_succ_apply',deletionHeight_onlineStep_yield_outputs P n m 0 T η G true S tape _ ready live atYield,List.length_append]
      simp
    have atNext := grows steps running alive fetch
    rw [same] at atNext
    let Δ := initialMaxDegree n G
    by_cases repairs : (counterChoice Δ false ref).isSome = true ∨ (degreeChoice η Δ ref).isSome = true
    · obtain ⟨k,H',halves',weights',ref',time,inv,unchanged,_,deletions,growth,shrink⟩ :=
        sampledLoop_repair_grows_by_draws K n m T η G S tape s H halves weights live ref
          strength valid capacity unit positive dense sampled draws ready outputs repairs
      let next := run^[k] s
      have before : k ≤ steps := by
        by_contra! late
        have f := monotone s (show steps+1 ≤ k by omega)
        change (run^[steps+1] s).outputs.length ≤ next.outputs.length at f
        rw [show next.outputs = s.outputs from unchanged] at f
        omega
      have there : run^[steps-k] next = v := by
        simp only [next,v,← Function.iterate_add_apply run (steps-k) k,Nat.sub_add_cancel before]
      have source : next.outputs.length = ref'.deletions := by
        rw [show next.outputs = s.outputs from unchanged,outputs,deletions]
      have endBound := prior (steps-k) (by omega) next H' halves' weights' live ref' inv source
        (by rwa [there]) (by rwa [there]) (by rwa [there]) (by rwa [there,unchanged])
      rw [there] at endBound
      change next.machine.nm 0+s.history.2.2.length ≤ s.machine.nm 0+next.history.2.2.length at growth
      change s.machine.nm 0 ≤ next.machine.nm 0+2*k at shrink
      change v.machine.nm 0+s.history.2.2.length ≤ s.machine.nm 0+v.history.2.2.length ∧
        Nonempty (SampledYieldBoundary K n m T η G S tape v) ∧ s.machine.nm 0 ≤ v.machine.nm 0+2*steps
      exact ⟨by have := endBound.1; omega,endBound.2.1,by have := endBound.2.2; omega⟩
    · have noCounter : counterChoice Δ false ref = none := by
        cases h : counterChoice Δ false ref <;> simp_all
      have noDegree : degreeChoice η Δ ref = none := by
        cases h : degreeChoice η Δ ref <;> simp_all
      obtain ⟨ky,_,atYield⟩ := sampledLoop_yield_grows_by_draws K n m T η G S tape s H halves weights live ref
        strength valid capacity unit positive dense sampled draws ready outputs noCounter noDegree
      obtain ⟨old,height,hist,yRunning,yLive,yFetch,_⟩ := atYield
      have later := grows ky yRunning yLive yFetch
      rw [old] at later
      have time : ky = steps := by
        rcases lt_trichotomy ky steps with early | eq | late
        · have bad := monotone s (show ky+1 ≤ steps by omega)
          change (run^[ky+1] s).outputs.length ≤ (run^[steps] s).outputs.length at bad
          rw [same] at bad
          omega
        · exact eq
        · have bad := monotone s (show steps+1 ≤ ky by omega)
          change (run^[steps+1] s).outputs.length ≤ (run^[ky] s).outputs.length at bad
          rw [old] at bad
          omega
      rw [time] at height hist
      exact ⟨by rw [height,hist],Nonempty.intro
        ⟨s,H,halves,weights,live,ref,steps,ready,outputs,noCounter,noDegree,same,rfl⟩,by rw [height]; omega⟩

theorem SampledYieldBoundary.after_deletion {K n m T : ℕ} {η : ℝ} {G : Graph}
    {S : Strategy} {tape : ℕ → ℝ} {before : InteractionState} (saved : SampledYieldBoundary K n m T η G S tape before)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (dense : n < G.length) (sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (live : before.done = false) (alive : before.machine.halted = false)
    (yielding : (RAMImplementation.sampledRefreshProgram K)[before.machine.pc]? = some .yield) (ticks : ℕ) :
    let P := RAMImplementation.sampledRefreshProgram K
    let run := onlineStep P n m 0 T η G true S tape
    let ch := run before
    let v := run^[ticks] ch
    ch.done = false → v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
    v.machine.nm 0+before.history.2.2.length ≤ before.machine.nm 0+v.history.2.2.length ∧
      Nonempty (SampledYieldBoundary K n m T η G S tape v) ∧
      before.machine.nm 0 ≤ v.machine.nm 0+2*ticks := by
  dsimp only
  intro chRunning running still fetch prior
  let P := RAMImplementation.sampledRefreshProgram K
  let run := onlineStep P n m 0 T η G true S tape
  let ch := run before
  let v := run^[ticks] ch
  have mono (q : InteractionState) : Monotone (fun i => (run^[i] q).outputs.length) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Function.iterate_succ_apply']
    exact List.IsPrefix.length_le (heightBounds_onlineStep_outputs_prefix P n m 0 T η G true S tape _)
  obtain ⟨ky,_,same,height,history,oldRun,oldAlive,oldFetch,after⟩ :=
    sampledLoop_yield_grows_by_draws K n m T η G S tape saved.head saved.H saved.halves saved.weights saved.active saved.model
      strength valid capacity unit positive dense sampled draws saved.ready saved.outputs saved.counter saved.degree
  let y := run^[ky] saved.head
  have yGrows : saved.head.outputs.length < (run^[ky+1] saved.head).outputs.length := by
    rw [Function.iterate_succ_apply',deletionHeight_onlineStep_yield_outputs P n m 0 T η G true S tape y oldRun oldAlive oldFetch,
      same,List.length_append]
    simp
  have beforeGrows : saved.head.outputs.length < (run^[saved.ticks+1] saved.head).outputs.length := by
    rw [Function.iterate_succ_apply',← saved.actual,deletionHeight_onlineStep_yield_outputs P n m 0 T η G true S tape before live alive yielding,
      saved.same,List.length_append]
    simp
  have found : ky = saved.ticks := by
    rcases lt_trichotomy ky saved.ticks with early | same | late
    · have absurd := mono saved.head (show ky+1 ≤ saved.ticks by omega)
      change (run^[ky+1] saved.head).outputs.length ≤ (run^[saved.ticks] saved.head).outputs.length at absurd
      rw [← saved.actual,saved.same] at absurd
      omega
    · exact same
    · have absurd := mono saved.head (show saved.ticks+1 ≤ ky by omega)
      change (run^[saved.ticks+1] saved.head).outputs.length ≤ y.outputs.length at absurd
      rw [show y.outputs = saved.head.outputs from same] at absurd
      omega
  have atBefore : (onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S tape)^[ky] saved.head = before := by
    rw [found,← saved.actual]
  rw [atBefore] at height history after
  obtain ⟨k,H',halves',weights',active,model,inv,counts,unchanged,growth,shrink⟩ := after chRunning
  let t := run^[k] ch
  have unchangedOut : t.outputs = ch.outputs := unchanged
  have sameOut : v.outputs = ch.outputs := prior
  have nextGrows : ch.outputs.length < (run^[ticks+1] ch).outputs.length := by
    rw [Function.iterate_succ_apply',deletionHeight_onlineStep_yield_outputs P n m 0 T η G true S tape v running still fetch,
      sameOut,List.length_append]
    simp
  have fits : k ≤ ticks := by
    by_contra! past
    have bad := mono ch (show ticks+1 ≤ k by omega)
    change (run^[ticks+1] ch).outputs.length ≤ t.outputs.length at bad
    rw [unchangedOut] at bad
    omega
  have there : run^[ticks-k] t = v := by simp only [t,v,← Function.iterate_add_apply run (ticks-k) k,Nat.sub_add_cancel fits]
  have ⟨bound,checkpoint,remainingShrink⟩ := sampledLoop_next_yield_growth K n m T η G S tape strength valid capacity unit positive dense
    sampled draws t H' halves' weights' active model inv counts (ticks-k)
    (by rwa [there]) (by rwa [there]) (by rwa [there]) (by rwa [there,unchanged])
  rw [there] at bound checkpoint remainingShrink
  change t.machine.nm 0+saved.head.history.2.2.length ≤ saved.head.machine.nm 0+t.history.2.2.length at growth
  change saved.head.machine.nm 0 ≤ t.machine.nm 0+2*k at shrink
  have previousReads : before.history.2.2.length = saved.head.history.2.2.length :=
    congrArg (fun trace : History => trace.2.2.length) history
  rw [← previousReads] at growth
  change v.machine.nm 0+before.history.2.2.length ≤ before.machine.nm 0+v.history.2.2.length ∧
    Nonempty (SampledYieldBoundary K n m T η G S tape v) ∧ before.machine.nm 0 ≤ v.machine.nm 0+2*ticks
  exact ⟨by omega,checkpoint,by omega⟩

theorem sampledLoop_first_yield_boundary (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (tape : ℕ → ℝ)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (dense : n < G.length) (sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1) (ticks : ℕ) :
    let P := RAMImplementation.sampledRefreshProgram K
    let v := interaction P n m 0 T η G true S tape ticks
    v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = [] →
    Nonempty (SampledYieldBoundary K n m T η G S tape v) := by
  dsimp only
  intro running alive fetch noEarlier
  let P := RAMImplementation.sampledRefreshProgram K
  let run := onlineStep P n m 0 T η G true S tape
  let v := interaction P n m 0 T η G true S tape ticks
  obtain ⟨start,_,halves,weights,_,_,noOutput,_,_,_,_,_,deletions,_,invariant⟩ :=
    sampledRefreshProgram_init K n m T η G S S tape strength valid capacity unit positive dense sampled
  let q := interaction P n m 0 T η G true S tape start
  have before : start ≤ ticks := by
    by_contra! after
    have has := deletionHeight_onlineStep_yield_outputs P n m 0 T η G true S tape v running alive fetch
    have earlier := deletionHeight_interaction_outputs_prefix P n m 0 T η G true S tape (show ticks+1 ≤ start by omega)
    have result := List.IsPrefix.length_le earlier
    rw [interaction,Function.iterate_succ_apply',← show v = run^[ticks] {G := G} from rfl,has,noEarlier,noOutput] at result
    simp at result
  have join : run^[ticks-start] q = v := by
    have suffix := sampler_interaction_add P n m T η G S tape start (ticks-start)
    rw [Nat.sub_add_cancel before] at suffix
    exact suffix
  have count : q.outputs.length = (budgetRefreshRun K m n G η T false S tape G.length).deletions := by
    rw [noOutput,deletions,List.length_nil]
  obtain ⟨_,frame,_⟩ := sampledLoop_next_yield_growth K n m T η G S tape strength valid capacity unit positive dense sampled draws
    q _ halves weights _ _ invariant count (ticks-start) (by rwa [join]) (by rwa [join]) (by rwa [join])
    (by rw [join,noEarlier,noOutput])
  rwa [join] at frame

/-- Recover the sampler's loop boundary from its standard run, so the
scheduler need only remember the ordinary paused yield. -/
theorem sampledLoop_yield_boundary (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (tape : ℕ → ℝ)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (dense : n < G.length) (sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1) (ticks : ℕ) :
    let P := RAMImplementation.sampledRefreshProgram K
    let v := interaction P n m 0 T η G true S tape ticks
    v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield →
    Nonempty (SampledYieldBoundary K n m T η G S tape v) := by
  let P := RAMImplementation.sampledRefreshProgram K
  let step := onlineStep P n m 0 T η G true S tape
  let run := interaction P n m 0 T η G true S tape
  induction ticks using Nat.strong_induction_on with
  | h ticks ih =>
    dsimp only
    intro running alive fetch
    by_cases first : (run ticks).outputs = []
    · exact sampledLoop_first_yield_boundary K n m T η G S tape strength valid capacity unit positive dense sampled draws
        ticks running alive fetch first
    · have nonempty : 0 < (run ticks).outputs.length := by
        by_contra! empty
        exact first (List.length_eq_zero_iff.mp (by omega))
      obtain ⟨i,early,oldRunning,oldLive,oldYield,same⟩ := interaction_previous_yield P n m 0 T η G true S tape ticks nonempty
      obtain ⟨saved⟩ := ih i early oldRunning oldLive oldYield
      have stepAt : step (run i) = run (i+1) := by simp [step,run,interaction,Function.iterate_succ_apply']
      have continues : (step (run i)).done = false := by
        cases hd : (step (run i)).done
        · rfl
        · have ended : (run (i+1)).done = true := by rwa [← stepAt]
          have stable : run ticks = run (i+1) := deletionHeight_interaction_after_inactive P n m 0 T η G true S tape
            (show i+1 ≤ ticks by omega) (Or.inl ended)
          change (run ticks).done = false at running
          rw [stable,← stepAt,hd] at running
          contradiction
      have resume : step^[ticks-(i+1)] (step (run i)) = run ticks := by
        rw [stepAt]
        have suffix := sampler_interaction_add P n m T η G S tape (i+1) (ticks-(i+1))
        rw [Nat.sub_add_cancel (by omega : i+1 ≤ ticks)] at suffix
        exact suffix
      have equalOutputs : (run ticks).outputs = (step (run i)).outputs := by
        rw [stepAt]
        exact same.symm
      obtain ⟨_,checkpoint,_⟩ := saved.after_deletion strength valid capacity unit positive dense sampled draws oldRunning oldLive
        oldYield (ticks-(i+1)) continues (by rwa [resume]) (by rwa [resume]) (by rwa [resume]) (by rw [resume]; exact equalOutputs)
      rwa [resume] at checkpoint

theorem sampler_deletion_height_growth (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (tape : ℕ → ℝ)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1) (start ticks : ℕ) :
    let P := RAMImplementation.sampledRefreshProgram K
    let step := onlineStep P n m 0 T η G true S tape
    let before := interaction P n m 0 T η G true S tape start
    let ch := step before
    let v := step^[ticks] ch
    before.done = false → before.machine.halted = false → P[before.machine.pc]? = some .yield →
    ch.done = false → v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
    v.machine.nm 0+before.history.2.2.length ≤ before.machine.nm 0+v.history.2.2.length := by
  dsimp only
  intro wasRunning wasAlive oldYield chRunning running alive fetch same
  let P := RAMImplementation.sampledRefreshProgram K
  let step := onlineStep P n m 0 T η G true S tape
  let before := interaction P n m 0 T η G true S tape start
  let ch := step before
  let v := step^[ticks] ch
  by_cases exactMode : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1
  · have old := exactSampler_yield_height K n m T η G S tape valid capacity unit positive exactMode start wasRunning wasAlive oldYield
    have cursor : v = interaction P n m 0 T η G true S tape (ticks+(start+1)) := by
      have next : ch = interaction P n m 0 T η G true S tape (start+1) := by
        simp only [ch,before,step,interaction,Function.iterate_succ_apply']
      change step^[ticks] ch = _
      rw [next]
      exact sampler_interaction_add P n m T η G S tape (start+1) ticks
    have new := exactSampler_yield_height K n m T η G S tape valid capacity unit positive exactMode (ticks+(start+1))
      (by rwa [← cursor]) (by rwa [← cursor]) (by rwa [← cursor])
    rw [← cursor] at new
    have graph : v.G = ch.G := deletionHeight_onlineRun_same_outputs_graph ch ticks same
    obtain ⟨⟨id,filtered⟩,reads⟩ := sampler_accepted_deletion P n m T η G S tape before wasRunning wasAlive oldYield chRunning
    have fewer : ch.G.length ≤ before.G.length := by
      change ch.G = _ at filtered
      rw [filtered]
      exact List.length_filter_le _ _
    have monotone := schedulerDrawCount_mono P n m 0 T η G true S tape ch (Nat.zero_le ticks)
    change ch.history.2.2.length ≤ v.history.2.2.length at monotone
    rw [show ch.history.2.2 = before.history.2.2 from reads] at monotone
    change v.machine.nm 0+before.history.2.2.length ≤ before.machine.nm 0+v.history.2.2.length
    rw [show before.machine.nm 0 = before.G.length from old,new,graph]
    omega
  · have dense : n < G.length := lt_of_not_ge (fun h => exactMode (Or.inl h))
    have sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1 := fun h => exactMode (Or.inr h)
    obtain ⟨boundary⟩ := sampledLoop_yield_boundary K n m T η G S tape strength valid capacity unit positive dense sampled draws
      start wasRunning wasAlive oldYield
    exact (boundary.after_deletion strength valid capacity unit positive dense sampled draws wasRunning wasAlive oldYield ticks
      chRunning running alive fetch same).1

theorem sampler_deletion_height_shrink (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (tape : ℕ → ℝ)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1) (start ticks : ℕ) :
    let P := RAMImplementation.sampledRefreshProgram K
    let run := onlineStep P n m 0 T η G true S tape
    let before := interaction P n m 0 T η G true S tape start
    let ch := run before
    let v := run^[ticks] ch
    (before.G.map Edge.id).Nodup →
    before.done = false → before.machine.halted = false → P[before.machine.pc]? = some .yield →
    ch.done = false → v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
    before.machine.nm 0 ≤ v.machine.nm 0+2*(ticks+1) := by
  dsimp only
  intro unique running live oldYield accepted nextRunning nextLive nextYield same
  by_cases exactMode : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1
  · have lower := exactSampler_deletion_shrink K n m T η G S tape valid capacity unit positive exactMode start ticks
      unique running live oldYield accepted nextRunning nextLive nextYield same
    omega
  · have dense : n < G.length := lt_of_not_ge (fun h => exactMode (Or.inl h))
    have sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1 := fun h => exactMode (Or.inr h)
    obtain ⟨boundary⟩ := sampledLoop_yield_boundary K n m T η G S tape strength valid capacity unit positive dense sampled draws
      start running live oldYield
    have lower := (boundary.after_deletion strength valid capacity unit positive dense sampled draws
      running live oldYield ticks accepted nextRunning nextLive nextYield same).2.2
    omega

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (tape : ℕ → ℝ)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1) (start ticks : ℕ),
    let P := RAMImplementation.sampledRefreshProgram K
    let step := onlineStep P n m 0 T η G true S tape
    let before := interaction P n m 0 T η G true S tape start
    let ch := step before
    let v := step^[ticks] ch
    before.done = false → before.machine.halted = false → P[before.machine.pc]? = some .yield →
    ch.done = false → v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
    v.machine.nm 0+before.history.2.2.length ≤ before.machine.nm 0+v.history.2.2.length) ∧
  (∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (tape : ℕ → ℝ)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1) (start ticks : ℕ),
    let P := RAMImplementation.sampledRefreshProgram K
    let run := onlineStep P n m 0 T η G true S tape
    let before := interaction P n m 0 T η G true S tape start
    let ch := run before
    let v := run^[ticks] ch
    (before.G.map Edge.id).Nodup →
    before.done = false → before.machine.halted = false → P[before.machine.pc]? = some .yield →
    ch.done = false → v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
    before.machine.nm 0 ≤ v.machine.nm 0+2*(ticks+1)) :=
  ⟨@sampler_deletion_height_growth, @sampler_deletion_height_shrink⟩

#print axioms solution
