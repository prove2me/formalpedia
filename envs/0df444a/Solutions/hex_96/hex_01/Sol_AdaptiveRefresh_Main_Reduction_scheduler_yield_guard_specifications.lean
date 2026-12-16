-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_yield_guard_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T22:56:06.337937+00:00
-- url     : https://prove2.me/submissions/1210fca9-9c92-4254-9304-4ed4d78234d2

import Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards
import Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem replay_onlineStep_yield_outputs : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield),
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.1

theorem replay_onlineStep_outputs_prefix : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    s.outputs <+: (onlineStep P n m b T ε G dec S ω s).outputs) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem replay_interaction_outputs_prefix : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j),
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem deliver_empty_message (n m b : ℕ) (dec : Bool) (G : Graph) :
    deliver n m b dec G ([], []) = none := by simp [deliver]

theorem onlineStep_eq_resume_pausedYield {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield) :
    let paused := pausedYield P n m b T ε G dec ω s
    resumeYield n m b T dec paused (S paused.history) =
      onlineStep P n m b T ε G dec S ω s := by
  by_cases hFinal : T ≤ s.outputs.length
  · simp [pausedYield, onlineStep, hd, hh, hYield, resumeYield, hFinal]
  · simp [pausedYield, onlineStep, hd, hh, hYield, resumeYield,
      hFinal, deliver_empty_message, List.append_assoc]
    split <;> rename_i hDelivery <;> simp [hDelivery]

theorem pausedYield_visible_frame {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield) :
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2 := by
  simp [pausedYield, onlineStep, hd, hh, hYield, deliver_empty_message]

theorem resumeYield_no_charge (n m b T : ℕ) (dec : Bool)
    (paused : InteractionState) (msg : EncodedUpdate) :
    let resumed := resumeYield n m b T dec paused msg
    resumed.work = paused.work ∧ resumed.outputs = paused.outputs ∧
      resumed.history.2.2 = paused.history.2.2 ∧ resumed.machine = paused.machine := by
  unfold resumeYield
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem resumeYield_accepts {n m b T : ℕ} {dec : Bool}
    {paused : InteractionState} {msg : EncodedUpdate} {next : Graph}
    (hHorizon : paused.outputs.length ≤ T) (hDeliver : deliver n m b dec paused.G msg = some next) :
    let resumed := resumeYield n m b T dec paused msg
    resumed.G = next ∧ resumed.done = false ∧ resumed.message = msg ∧
      resumed.outputs = paused.outputs ∧ resumed.machine = paused.machine := by
  have h : ¬T + 1 ≤ paused.outputs.length := by omega
  simp [resumeYield, h, hDeliver]

theorem onlineRun_same_outputs_graph {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).outputs = s.outputs) :
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).G = s.G := by
  let f := onlineStep P n m b T ε G dec S ω
  induction ticks with
  | zero => rfl
  | succ k ih =>
    let q := f^[k] s
    have after : (f q).outputs = s.outputs := by
      simpa only [q,f,Function.iterate_succ_apply'] using same
    have before : s.outputs <+: q.outputs := by
      clear same after ih
      induction k with
      | zero => exact List.prefix_rfl
      | succ i step =>
        rw [show q = f (f^[i] s) by simp [q,Function.iterate_succ_apply']]
        exact step.trans (replay_onlineStep_outputs_prefix P n m b T ε G dec S ω _)
    have noNew : q.outputs = s.outputs :=
      (List.IsPrefix.eq_of_length_le before (by
        have bound := List.IsPrefix.length_le (replay_onlineStep_outputs_prefix P n m b T ε G dec S ω q)
        simpa [f,after] using bound)).symm
    have quiet : (f q).G = q.G := by
      by_cases stopped : q.done = true ∨ q.machine.halted = true
      · simp [f,onlineStep,stopped]
      · cases h : P[q.machine.pc]? with
        | none => simp [f,onlineStep,stopped,h]
        | some instruction =>
          cases instruction <;> try simp [f,onlineStep,stopped,h]
          have d : q.done = false := by cases e : q.done <;> simp_all
          have l : q.machine.halted = false := by cases e : q.machine.halted <;> simp_all
          have out := replay_onlineStep_yield_outputs P n m b T ε G dec S ω q d l h
          rw [show (f q).outputs = _ from out,noNew] at after
          have length := congrArg List.length after
          simp at length
    rw [Function.iterate_succ_apply']
    exact quiet.trans (ih noNew)

private theorem step_eq_without_new_output {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hNo : (onlineStep P n m b T ε G dec S ω s).outputs.length ≤ s.outputs.length) :
    pausedYield P n m b T ε G dec ω s = onlineStep P n m b T ε G dec S ω s := by
  by_cases hStop : s.done = true ∨ s.machine.halted = true
  · simp [pausedYield, onlineStep, hStop]
  · cases hGet : P[s.machine.pc]? with
    | none => simp [pausedYield, onlineStep, hStop, hGet]
    | some op =>
      cases op <;> try simp [pausedYield, onlineStep, hStop, hGet]
      simp only [onlineStep, if_neg hStop, hGet] at hNo
      split at hNo
      · simp at hNo
      · split at hNo <;> simp at hNo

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

theorem onlineRun_next_output_of_done {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} (s : InteractionState)
    (running : s.done = false) (ticks : ℕ)
    (done : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).done = true) :
    ∃ k, s.outputs.length < ((onlineStep P n m b T ε G dec S ω)^[k] s).outputs.length := by
  classical
  let step := onlineStep P n m b T ε G dec S ω
  have ends : ∃ k, (step^[k] s).done = true := ⟨ticks,done⟩
  let stop := Nat.find ends
  have positive : stop ≠ 0 := by
    intro zero
    have terminal := Nat.find_spec ends
    change (step^[stop] s).done = true at terminal
    simp [zero,running] at terminal
  obtain ⟨last,before⟩ := Nat.exists_eq_succ_of_ne_zero positive
  let q := step^[last] s
  have active : q.done = false := Bool.eq_false_iff.mpr (Nat.find_min ends (by omega : last < stop))
  have terminal : (step q).done = true := by
    have result := Nat.find_spec ends
    change (step^[stop] s).done = true at result
    simpa only [before,Function.iterate_succ_apply',q] using result
  have alive : q.machine.halted = false := by
    cases h : q.machine.halted
    · rfl
    · simp [step,onlineStep,h,active] at terminal
  have atYield : P[q.machine.pc]? = some .yield := by
    cases found : P[q.machine.pc]? with
    | none => simp [step,onlineStep,active,alive,found] at terminal
    | some op => cases op <;> simp [step,onlineStep,active,alive,found] at terminal ⊢
  have grows (i : ℕ) : s.outputs <+: (step^[i] s).outputs := by
    induction i with
    | zero => exact List.prefix_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (replay_onlineStep_outputs_prefix P n m b T ε G dec S ω _)
  refine ⟨last+1,?_⟩
  rw [Function.iterate_succ_apply']
  change s.outputs.length < (step q).outputs.length
  rw [replay_onlineStep_yield_outputs P n m b T ε G dec S ω q active alive atYield,List.length_append,List.length_singleton]
  have length := List.IsPrefix.length_le (grows last)
  change s.outputs.length ≤ q.outputs.length at length
  omega

theorem interaction_previous_yield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (ticks : ℕ)
    (hasOutput : 0 < (interaction P n m b T ε G dec S ω ticks).outputs.length) :
    ∃ i < ticks,
      let v := interaction P n m b T ε G dec S ω i
      v.done = false ∧ v.machine.halted = false ∧ P[v.machine.pc]? = some .yield ∧
      (interaction P n m b T ε G dec S ω (i+1)).outputs = (interaction P n m b T ε G dec S ω ticks).outputs := by
  classical
  let run := interaction P n m b T ε G dec S ω
  let amount := (run ticks).outputs.length
  let reaches i := amount ≤ (run i).outputs.length
  have known : ∃ i, reaches i := ⟨ticks,le_rfl⟩
  let first := Nat.find known
  have pos : first ≠ 0 := by
    intro zero
    have reached := Nat.find_spec known
    change reaches first at reached
    rw [zero] at reached
    have vacant : amount ≤ 0 := by simpa [reaches,run,interaction] using reached
    change 0 < amount at hasOutput
    omega
  obtain ⟨i,early⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have atFirst : first ≤ ticks := Nat.find_min' known le_rfl
  have old : (run i).outputs.length < amount := lt_of_not_ge (Nat.find_min known (by omega : i < first))
  have newer : amount ≤ (run (i+1)).outputs.length := by
    have reached := Nat.find_spec known
    change reaches first at reached
    rw [early] at reached
    exact reached
  have step : run (i+1) = onlineStep P n m b T ε G dec S ω (run i) := by
    simp only [run,interaction,Function.iterate_succ_apply']
  obtain ⟨active,alive,fetch⟩ := new_output_is_live_yield (by rw [← step]; exact old.trans_le newer)
  have «prefix» := replay_interaction_outputs_prefix P n m b T ε G dec S ω (show i+1 ≤ ticks by omega)
  exact ⟨i,by omega,active,alive,fetch,List.IsPrefix.eq_of_length_le «prefix» newer⟩

theorem scheduler_reaches_next_yield {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hEventually : ∃ t : ℕ, s.outputs.length <
      ((onlineStep P n m b T ε G dec S ω)^[t] s).outputs.length) :
    ∃ k : ℕ,
      let before := (onlineStep P n m b T ε G dec S ω)^[k] s
      let paused := (pausedYield P n m b T ε G dec ω)^[k + 1] s
      before.outputs = s.outputs ∧ before.done = false ∧ before.machine.halted = false ∧
      P[before.machine.pc]? = some .yield ∧
      paused = pausedYield P n m b T ε G dec ω before ∧
      ∀ i < k, let c := (onlineStep P n m b T ε G dec S ω)^[i] s
        c.done = false ∧ c.machine.halted = false ∧ ∃ op, P[c.machine.pc]? = some op ∧ op ≠ .yield := by
  classical
  let f := onlineStep P n m b T ε G dec S ω
  let g := pausedYield P n m b T ε G dec ω
  let t := Nat.find hEventually
  have hLarge : s.outputs.length < (f^[t] s).outputs.length := Nat.find_spec hEventually
  have hNonzero : t ≠ 0 := by
    intro h
    simp [h] at hLarge
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hNonzero
  have hBefore (i : ℕ) (hi : i ≤ k) : (f^[i] s).outputs.length ≤ s.outputs.length :=
    le_of_not_gt (Nat.find_min hEventually (by omega : i < t))
  have hPrefix (i : ℕ) : s.outputs <+: (f^[i] s).outputs := by
    induction i with
    | zero => exact List.prefix_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (replay_onlineStep_outputs_prefix P n m b T ε G dec S ω _)
  have hUnchanged (i : ℕ) (hi : i ≤ k) : (f^[i] s).outputs = s.outputs :=
    (List.IsPrefix.eq_of_length_le (hPrefix i) (hBefore i hi)).symm
  have hSame (i : ℕ) (hi : i ≤ k) : g^[i] s = f^[i] s := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      apply step_eq_without_new_output
      change (f (f^[i] s)).outputs.length ≤ (f^[i] s).outputs.length
      rw [← Function.iterate_succ_apply' (f := f) i s,
        hUnchanged (i + 1) hi, hUnchanged i (by omega)]
  rw [hk, Function.iterate_succ_apply'] at hLarge
  have hNew : (f^[k] s).outputs.length < (f (f^[k] s)).outputs.length := by
    rwa [hUnchanged k le_rfl]
  obtain ⟨hd, hh, hGet⟩ := new_output_is_live_yield hNew
  refine ⟨k, hUnchanged k le_rfl, hd, hh, hGet, ?_, ?_⟩
  · change g^[k + 1] s = g (f^[k] s)
    rw [Function.iterate_succ_apply', hSame k le_rfl]
  · have active (i : ℕ) (hi : i ≤ k) : (f^[i] s).done = false ∧ (f^[i] s).machine.halted = false := by
      by_contra! bad
      have stop : (f^[i] s).done = true ∨ (f^[i] s).machine.halted = true := by
        cases h₁ : (f^[i] s).done <;> cases h₂ : (f^[i] s).machine.halted <;> simp_all
      have fixed : f (f^[i] s) = f^[i] s := by simp [f,onlineStep,stop]
      have frozen : f^[k] s = f^[i] s := by
        conv_lhs => rw [← Nat.sub_add_cancel hi,Function.iterate_add_apply]
        exact Function.iterate_fixed fixed _
      rw [← frozen,hd,hh] at stop
      simp at stop
    intro i hi
    obtain ⟨did,live⟩ := active i hi.le
    refine ⟨did,live,?_⟩
    cases fetch : P[(f^[i] s).machine.pc]? with
    | none =>
      have stops : (f^[i+1] s).machine.halted = true := by
        rw [Function.iterate_succ_apply']; simp [f,onlineStep,did,live,fetch]
      rw [(active (i+1) hi).2] at stops
      contradiction
    | some op =>
      refine ⟨op,rfl,?_⟩
      rintro rfl
      have out := replay_onlineStep_yield_outputs P n m b T ε G dec S ω _ did live fetch
      change (f (f^[i] s)).outputs = _ at out
      rw [← Function.iterate_succ_apply' (f := f) i s,hUnchanged (i+1) hi,hUnchanged i hi.le] at out
      have impossible := congrArg List.length out
      simp at impossible

theorem replay_onlineStep_draws : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let l := s.history.2.2
    let l' := (onlineStep P n m b T ε G dec S ω s).history.2.2
    l' = l ∨ l' = l ++ [ω l.length]) :=
  tape_replay_specifications.2.2.2.1

private theorem bernsteinOnlineStep_fetch {P Q : OnlineProgram} {n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : (ℕ → ℝ)} {s : InteractionState}
    (fetch : P[s.machine.pc]? = Q[s.machine.pc]?) :
    onlineStep P n m 0 T ε G false S ω s = onlineStep Q n m 0 T ε G false S ω s := by
  classical
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, stopped]
  cases hQ : Q[s.machine.pc]? with
  | none =>
    have hP : P[s.machine.pc]? = none := fetch.trans hQ
    simp [onlineStep, stopped, hP, hQ]
  | some op =>
    have hP : P[s.machine.pc]? = some op := fetch.trans hQ
    cases op <;> simp [onlineStep, stopped, hP, hQ, arithmeticStep, List.getElem?_map]

private theorem bernsteinStopped_at_later
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {i ticks : ℕ} (before : i ≤ ticks)
    (stopped : let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      q.done = true ∨ q.machine.halted = true) :
    (onlineStep P n m 0 T ε G false S ω)^[ticks] s =
      (onlineStep P n m 0 T ε G false S ω)^[i] s := by
  let step := onlineStep P n m 0 T ε G false S ω
  let q := step^[i] s
  have idle : q.done = true ∨ q.machine.halted = true := stopped
  have fixed : step q = q := by simp [step, onlineStep, idle]
  change step^[ticks] s = q
  rw [show ticks = (ticks-i)+i by omega, Function.iterate_add_apply]
  exact Function.iterate_fixed fixed _

private theorem bernsteinGuardedBlock_fetch
    (pre code post : OnlineProgram) (pc : ℕ)
    (lower : pre.length ≤ pc) (upper : pc < pre.length+code.length) :
    (pre++code++post)[pc]? = (bernsteinGuardedBlock pre.length code)[pc]? := by
  calc
    (pre++code++post)[pc]? = (code++post)[pc-pre.length]? := by
      rw [List.append_assoc]
      exact List.getElem?_append_right lower
    _ = code[pc-pre.length]? :=
      List.getElem?_append_left (show pc-pre.length < code.length by omega)
    _ = (bernsteinGuardedBlock pre.length code)[pc]? := by
      symm
      unfold bernsteinGuardedBlock
      have fits : (List.replicate pre.length (OnlineInstruction.core .halt)).length ≤ pc := by
        simpa only [List.length_replicate] using lower
      simpa only [List.length_replicate] using (List.getElem?_append_right (l₂ := code) fits)

private theorem bernsteinGuardedBlock_stops_outside
    (code : OnlineProgram) (address n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : (ℕ → ℝ)) (s : InteractionState)
    (running : s.done = false) (live : s.machine.halted = false)
    (outside : s.machine.pc < address ∨ address+code.length ≤ s.machine.pc) :
    (onlineStep (bernsteinGuardedBlock address code) n m 0 T ε G false S ω s).machine.halted = true := by
  rcases outside with below | above
  · have guarded : (bernsteinGuardedBlock address code)[s.machine.pc]? =
        some (.core .halt) := by
      unfold bernsteinGuardedBlock
      rw [List.getElem?_append_left (by simpa using below)]
      simp [List.getElem?_replicate, below]
    simp [onlineStep, running, live, guarded, arithmeticStep, List.getElem?_map]
  · have guarded : (bernsteinGuardedBlock address code)[s.machine.pc]? = none := by
      apply List.getElem?_eq_none
      simpa [bernsteinGuardedBlock] using above
    simp [onlineStep, running, live, guarded]

theorem bernsteinGuardedBlock_transfer
    (pre code post : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : (ℕ → ℝ)) (s : InteractionState) (ticks : ℕ) :
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let installed := onlineStep (pre++code++post) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    endpoint.done = false → endpoint.machine.halted = false →
      (∀ i ≤ ticks, installed^[i] s = guarded^[i] s) ∧
      ∀ i < ticks, let q := installed^[i] s
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length := by
  dsimp only
  let P := bernsteinGuardedBlock pre.length code
  let guarded := onlineStep P n m 0 T ε G false S ω
  let installed := onlineStep (pre++code++post) n m 0 T ε G false S ω
  intro terminalRunning terminalLive
  change (guarded^[ticks] s).done = false at terminalRunning
  change (guarded^[ticks] s).machine.halted = false at terminalLive
  have active (i : ℕ) (bound : i ≤ ticks) :
      (guarded^[i] s).done = false ∧ (guarded^[i] s).machine.halted = false := by
    by_contra! idle
    have stopped : (guarded^[i] s).done = true ∨ (guarded^[i] s).machine.halted = true := by
      cases hd : (guarded^[i] s).done <;> cases hh : (guarded^[i] s).machine.halted <;> simp_all
    have equal := bernsteinStopped_at_later P n m T ε G S ω s bound stopped
    change guarded^[ticks] s = guarded^[i] s at equal
    rw [← equal, terminalRunning, terminalLive] at stopped
    simp at stopped
  have inside (i : ℕ) (before : i < ticks) :
      pre.length ≤ (guarded^[i] s).machine.pc ∧
        (guarded^[i] s).machine.pc < pre.length+code.length := by
    by_contra h
    let q := guarded^[i] s
    obtain ⟨running, live⟩ := active i before.le
    have outside : q.machine.pc < pre.length ∨ pre.length+code.length ≤ q.machine.pc := by
      change ¬(pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length) at h
      omega
    have halted := bernsteinGuardedBlock_stops_outside code pre.length n m T ε G S ω q running live outside
    have next := (active (i+1) (by omega)).2
    rw [Function.iterate_succ_apply'] at next
    change (guarded q).machine.halted = true at halted
    change (guarded q).machine.halted = false at next
    rw [next] at halted
    contradiction
  have equal (i : ℕ) (bound : i ≤ ticks) : installed^[i] s = guarded^[i] s := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨lower, upper⟩ := inside i (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      exact bernsteinOnlineStep_fetch (bernsteinGuardedBlock_fetch pre code post _ lower upper)
  refine ⟨equal, fun i h => ?_⟩
  change pre.length ≤ (installed^[i] s).machine.pc ∧
    (installed^[i] s).machine.pc < pre.length+code.length
  rw [equal i h.le]
  exact inside i h

private theorem bernstein_history_prefix
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {i ticks : ℕ} (bound : i ≤ ticks) :
    ((onlineStep P n m 0 T ε G false S ω)^[i] s).history.2.2 <+:
      ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 := by
  induction ticks, bound using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    rcases replay_onlineStep_draws P n m 0 T ε G false S ω
      ((onlineStep P n m 0 T ε G false S ω)^[j] s) with same | draw
    · simpa only [same] using ih
    · exact ih.trans ⟨_,draw.symm⟩

theorem bernstein_no_draw_prefix
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {ticks : ℕ}
    (closed : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2) :
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).history.2.2 = s.history.2.2 := by
  intro i bound
  obtain ⟨extra, hextra⟩ := bernstein_history_prefix P n m T ε G S ω s (Nat.zero_le i)
  have upper := (bernstein_history_prefix P n m T ε G S ω s bound).length_le
  let seen := ((onlineStep P n m 0 T ε G false S ω)^[i] s).history.2.2
  change s.history.2.2 ++ extra = seen at hextra
  change seen.length ≤ _ at upper
  rw [closed, ← hextra, List.length_append] at upper
  have nil : extra = [] := List.eq_nil_of_length_eq_zero (by omega)
  change seen = _
  simpa [nil] using hextra.symm

theorem bernsteinProtectBefore_length {cut : ℕ} {P : OnlineProgram} (fits : cut ≤ P.length) :
    (bernsteinProtectBefore cut P).length = P.length := by
  simp only [bernsteinProtectBefore,bernsteinGuardedBlock,List.length_append,List.length_replicate,List.length_drop]
  omega

theorem bernsteinProtectBefore_append {cut : ℕ} {pre : OnlineProgram}
    (fits : cut ≤ pre.length) (post : OnlineProgram) :
    bernsteinProtectBefore cut (pre++post) = bernsteinProtectBefore cut pre++post := by
  have dropEq : (pre++post).drop cut = pre.drop cut++post := by
    induction cut generalizing pre with
    | zero => rfl
    | succ cut ih =>
      cases pre with
      | nil => simp at fits
      | cons op rest =>
        change (rest++post).drop cut = rest.drop cut++post
        exact ih (by simpa using fits)
  simp only [bernsteinProtectBefore,bernsteinGuardedBlock,dropEq,List.append_assoc]

theorem bernsteinProtectBefore_transfer
    (P : OnlineProgram) {cut : ℕ} (fits : cut ≤ P.length)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (ticks : ℕ) :
    let guarded := onlineStep (bernsteinProtectBefore cut P) n m 0 T ε G false S ω
    let installed := onlineStep P n m 0 T ε G false S ω
    (guarded^[ticks] s).done = false → (guarded^[ticks] s).machine.halted = false →
    installed^[ticks] s = guarded^[ticks] s ∧
      ∀ i < ticks, cut ≤ (installed^[i] s).machine.pc := by
  have length : (P.take cut).length = cut := by simp [List.length_take,Nat.min_eq_left fits]
  have checked := bernsteinGuardedBlock_transfer (P.take cut) (P.drop cut) [] n m T ε G S ω s ticks
  simp only [length,List.append_nil,List.take_append_drop] at checked
  dsimp only
  intro running live
  obtain ⟨endpoints,inside⟩ := checked running live
  exact ⟨endpoints ticks le_rfl,fun i hi => (inside i hi).1⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (n m b : ℕ) (dec : Bool) (G : Graph),
    deliver n m b dec G ([], []) = none) ∧
  (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    resumeYield n m b T dec paused (S paused.history) =
      onlineStep P n m b T ε G dec S ω s) ∧
  (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2) ∧
  (∀ (n m b T : ℕ) (dec : Bool)
    (paused : InteractionState) (msg : EncodedUpdate),
    let resumed := resumeYield n m b T dec paused msg
    resumed.work = paused.work ∧ resumed.outputs = paused.outputs ∧
      resumed.history.2.2 = paused.history.2.2 ∧ resumed.machine = paused.machine) ∧
  (∀ {n m b T : ℕ} {dec : Bool}
    {paused : InteractionState} {msg : EncodedUpdate} {next : Graph}
    (hHorizon : paused.outputs.length ≤ T) (hDeliver : deliver n m b dec paused.G msg = some next),
    let resumed := resumeYield n m b T dec paused msg
    resumed.G = next ∧ resumed.done = false ∧ resumed.message = msg ∧
      resumed.outputs = paused.outputs ∧ resumed.machine = paused.machine) ∧
  (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).outputs = s.outputs),
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).G = s.G) ∧
  (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} (s : InteractionState)
    (running : s.done = false) (ticks : ℕ)
    (done : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).done = true),
    ∃ k, s.outputs.length < ((onlineStep P n m b T ε G dec S ω)^[k] s).outputs.length) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (ticks : ℕ)
    (hasOutput : 0 < (interaction P n m b T ε G dec S ω ticks).outputs.length),
    ∃ i < ticks,
      let v := interaction P n m b T ε G dec S ω i
      v.done = false ∧ v.machine.halted = false ∧ P[v.machine.pc]? = some .yield ∧
      (interaction P n m b T ε G dec S ω (i+1)).outputs = (interaction P n m b T ε G dec S ω ticks).outputs) ∧
  (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hEventually : ∃ t : ℕ, s.outputs.length <
      ((onlineStep P n m b T ε G dec S ω)^[t] s).outputs.length),
    ∃ k : ℕ,
      let before := (onlineStep P n m b T ε G dec S ω)^[k] s
      let paused := (pausedYield P n m b T ε G dec ω)^[k + 1] s
      before.outputs = s.outputs ∧ before.done = false ∧ before.machine.halted = false ∧
      P[before.machine.pc]? = some .yield ∧
      paused = pausedYield P n m b T ε G dec ω before ∧
      ∀ i < k, let c := (onlineStep P n m b T ε G dec S ω)^[i] s
        c.done = false ∧ c.machine.halted = false ∧ ∃ op, P[c.machine.pc]? = some op ∧ op ≠ .yield) ∧
  (∀ (pre code post : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : (ℕ → ℝ)) (s : InteractionState) (ticks : ℕ),
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let installed := onlineStep (pre++code++post) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    endpoint.done = false → endpoint.machine.halted = false →
      (∀ i ≤ ticks, installed^[i] s = guarded^[i] s) ∧
      ∀ i < ticks, let q := installed^[i] s
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {i ticks : ℕ} (bound : i ≤ ticks),
    ((onlineStep P n m 0 T ε G false S ω)^[i] s).history.2.2 <+:
      ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {ticks : ℕ}
    (closed : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).history.2.2 = s.history.2.2) ∧
  (∀ {cut : ℕ} {P : OnlineProgram} (fits : cut ≤ P.length),
    (bernsteinProtectBefore cut P).length = P.length) ∧
  (∀ {cut : ℕ} {pre : OnlineProgram}
    (fits : cut ≤ pre.length) (post : OnlineProgram),
    bernsteinProtectBefore cut (pre++post) = bernsteinProtectBefore cut pre++post) ∧
  (∀ (P : OnlineProgram) {cut : ℕ} (fits : cut ≤ P.length)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (ticks : ℕ),
    let guarded := onlineStep (bernsteinProtectBefore cut P) n m 0 T ε G false S ω
    let installed := onlineStep P n m 0 T ε G false S ω
    (guarded^[ticks] s).done = false → (guarded^[ticks] s).machine.halted = false →
    installed^[ticks] s = guarded^[ticks] s ∧
      ∀ i < ticks, cut ≤ (installed^[i] s).machine.pc) :=
  ⟨@deliver_empty_message,
    @onlineStep_eq_resume_pausedYield,
    @pausedYield_visible_frame,
    @resumeYield_no_charge,
    @resumeYield_accepts,
    @onlineRun_same_outputs_graph,
    @onlineRun_next_output_of_done,
    @interaction_previous_yield,
    @scheduler_reaches_next_yield,
    @bernsteinGuardedBlock_transfer,
    @bernstein_history_prefix,
    @bernstein_no_draw_prefix,
    @bernsteinProtectBefore_length,
    @bernsteinProtectBefore_append,
    @bernsteinProtectBefore_transfer⟩

#print axioms solution
