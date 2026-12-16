-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_online_block_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T08:07:45.114693+00:00
-- url     : https://prove2.me/submissions/a16a6f29-8107-495e-81a5-c9379a659a6e

import Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
import Definitions.hex_ea.hex_82.Def_AdaptiveRefresh_Main_Reduction_SchedulerActivationLaw
import Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

namespace AdaptiveRefresh.Main.Reduction

private theorem onlineBlockImported_arithmeticRun_live_prefix : (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false),
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false) :=
  instruction_block_specifications.2.2.2.2.2.1

private theorem onlineBlockImported_arithmeticRun_live_addresses : (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false),
    ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length) :=
  instruction_block_specifications.2.2.2.2.2.2.1

private theorem onlineBlockImported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

private theorem onlineBlockImported_onlineStep_core_fetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  child_compiler_specifications.2.2.2.2.2.2

private theorem onlineBlockImported_schedulerEditDispatch_empty : (∀ (pre post : List ArithmeticInstruction)
    (finish remove erase birth : ℕ) (s : ArithmeticState)
    (hp : s.pc = pre.length) (hl : s.halted = false) (empty : s.nr 60 = 0),
    let P := pre ++ schedulerEditDispatchCode pre.length finish remove erase birth ++ post
    (arithmeticStep P)^[2] s = {s with pc := finish,nr := Function.update s.nr 8 0}) :=
  scheduler_edit_dispatch_specifications.2.2.2.1

private theorem onlineBlockImported_schedulerEditDispatch_edit : (∀ (pre post : List ArithmeticInstruction)
    (finish remove erase birth : ℕ) (s : ArithmeticState) (pc i : ℕ)
    (hp : s.pc = pre.length) (hl : s.halted = false) (more : 0 < s.nr 60)
    (cursor : s.nr 28 = physicalChildCell s (3*i+1)) (step : s.nr 12 = 2*2^s.nr 2)
    {e : Edge} (row : (readOutput (activeChildState s pc))[i]? = some e)
    (tag : e.id ≤ 2)
    (hasBirth : e.id = 2 → ∃ dims, (readOutput (activeChildState s pc))[i+1]? = some dims),
    let P := pre ++ schedulerEditDispatchCode pre.length finish remove erase birth ++ post
    let ticks := 2 + (if e.id = 2 then 14 else 8) + (if e.id = 0 then 4 else if e.id = 1 then 6 else 10)
    let t := (arithmeticStep P)^[ticks] s
    t.pc = (if e.id = 0 then remove else if e.id = 1 then erase else birth) ∧ t.halted = false ∧
      t.nr 27 = e.u ∧ t.nr 15 = e.v ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      (e.id < 2 → t.nr 60 = s.nr 60-1 ∧ t.nr 28 = physicalChildCell s (3*(i+1)+1)) ∧
      (∀ dims, (readOutput (activeChildState s pc))[i+1]? = some dims → e.id = 2 →
        t.nr 10 = dims.id ∧ t.nr 11 = dims.u ∧ t.nr 60 = s.nr 60-2-dims.id-dims.u ∧
        t.nr 28 = physicalChildCell s (3*(i+2)+1))) :=
  scheduler_edit_dispatch_specifications.2.2.2.2.1

private theorem onlineBlockImported_schedulerEditDispatch_preserves : (∀ (base finish remove erase birth : ℕ)
    (s : ArithmeticState) (ticks j : ℕ) (safe : j ∉ ([8,10,11,13,15,27,28,60] : List ℕ)),
    let t := (arithmeticStep (List.replicate base .halt ++ schedulerEditDispatchCode base finish remove erase birth))^[ticks] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j) :=
  scheduler_edit_dispatch_specifications.2.2.1

private theorem schedulerAbsoluteCore_run (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false) :
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks} := by
  let code := List.replicate leading.length ArithmeticInstruction.halt ++ block
  let P := leading ++ block.map OnlineInstruction.core ++ trailing
  let f := arithmeticStep code
  let advance := onlineStep P n m 0 T ε G false S ω
  change (f^[ticks] s.machine).halted = false at live
  have extendRun (i : ℕ) (hi : i < ticks) :
      advance^[i] s = {s with machine := f^[i] s.machine, work := s.work + i} →
        advance^[i+1] s = {s with machine := f^[i+1] s.machine, work := s.work + (i+1)} := by
    let q := f^[i] s.machine
    have qLive : q.halted = false := onlineBlockImported_arithmeticRun_live_prefix code s.machine ticks live i hi.le
    have nextLive : (f q).halted = false := by
      simpa only [Function.iterate_succ_apply'] using
        onlineBlockImported_arithmeticRun_live_prefix code s.machine ticks live (i+1) hi
    have inside := onlineBlockImported_arithmeticRun_live_addresses code s.machine ticks live i hi
    change q.pc < code.length at inside
    have after : leading.length ≤ q.pc := by
      by_contra! before
      have hit : code[q.pc]? = some .halt := by
        unfold code
        rw [List.getElem?_append_left (by simpa using before)]
        exact List.getElem?_replicate_of_lt before
      simp [f,arithmeticStep,qLive,hit] at nextLive
    have localIndex : q.pc-leading.length < block.length := by
      simp only [code,List.length_append,List.length_replicate] at inside
      omega
    let op := block[q.pc-leading.length]
    have localHit : code[q.pc]? = some op := by
      unfold code
      rw [List.getElem?_append_right (by simpa using after)]
      simpa only [List.length_replicate] using List.getElem?_eq_getElem localIndex
    have onlineHit : P[q.pc]? = some (.core op) := by
      unfold P
      rw [List.append_assoc,List.getElem?_append_right after,
        List.getElem?_append_left (by simpa using localIndex),List.getElem?_map,
        List.getElem?_eq_getElem localIndex]
      rfl
    have coreHit : (onlineCoreCode P)[q.pc]? = some op := by
      rw [onlineCoreCode,List.getElem?_map,onlineHit]
      rfl
    have step : advance {s with machine := q, work := s.work+i} =
        {s with machine := f q, work := s.work+(i+1)} := by
      have equal : arithmeticStep (onlineCoreCode P) q = f q := by
        simp only [f,arithmeticStep,qLive,if_false,Bool.false_eq_true,localHit,coreHit]
      have direct := onlineBlockImported_onlineStep_core_fetch P n m 0 T ε G false S ω
        ({s with machine := q, work := s.work+i} : InteractionState) op running qLive onlineHit
      simpa only [advance,equal,Nat.add_assoc] using direct
    intro previous
    rw [Function.iterate_succ_apply',previous,step,Function.iterate_succ_apply']
  have run : ∀ i ≤ ticks,
      advance^[i] s = {s with machine := f^[i] s.machine, work := s.work+i} := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      exact extendRun i hi (ih (by omega))
  exact run ticks le_rfl

/-- Before its final jump, a live arithmetic handler visits only its
own block. This also excludes private return events during replay. -/
private theorem schedulerAbsoluteCore_pc_interval (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false) (i : ℕ) (hi : i < ticks) :
    let t := (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[i] s
    leading.length ≤ t.machine.pc ∧ t.machine.pc < leading.length+block.length := by
  let code := List.replicate leading.length ArithmeticInstruction.halt ++ block
  let q := (arithmeticStep code)^[i] s.machine
  have here : q.halted = false := onlineBlockImported_arithmeticRun_live_prefix code s.machine ticks live i hi.le
  have next : (arithmeticStep code q).halted = false := by
    simpa only [q,Function.iterate_succ_apply'] using
      onlineBlockImported_arithmeticRun_live_prefix code s.machine ticks live (i+1) hi
  have upper : q.pc < leading.length+block.length := by
    simpa only [code,List.length_append,List.length_replicate] using
      onlineBlockImported_arithmeticRun_live_addresses code s.machine ticks live i hi
  have lower : leading.length ≤ q.pc := by
    by_contra! before
    have trap : code[q.pc]? = some .halt := by
      unfold code
      rw [List.getElem?_append_left (by simpa using before)]
      exact List.getElem?_replicate_of_lt before
    simp [arithmeticStep,here,trap] at next
  rw [schedulerAbsoluteCore_run _ _ _ n m T ε G S ω s i running here]
  exact ⟨lower,upper⟩

private theorem schedulerEditDispatch_empty_online (pre post : OnlineProgram) (finish remove erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0) :
    let code := schedulerEditDispatchCode pre.length finish remove erase birth
    let machine := {s.machine with pc := finish, nr := Function.update s.machine.nr 8 0}
    (onlineStep (pre ++ code.map OnlineInstruction.core ++ post) n m 0 T ε G false S ω)^[2] s =
      {s with machine := machine, work := s.work+2} := by
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  have length : pad.length = pre.length := List.length_replicate
  have decode := onlineBlockImported_schedulerEditDispatch_empty pad [] finish remove erase birth s.machine (hp.trans length.symm) live empty
  simp only [List.append_nil,length] at decode
  have stillLive : ((arithmeticStep (pad ++ schedulerEditDispatchCode pre.length finish remove erase birth))^[2]
      s.machine).halted = false := by rw [decode]; exact live
  have step := schedulerAbsoluteCore_run pre post _ n m T ε G S ω s 2 running stillLive
  dsimp only at step ⊢
  rw [step,decode]

/-- Read one nonempty edit in the physical program. -/
private theorem schedulerEditDispatch_online (pre post : OnlineProgram) (finish remove erase birth pc i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (step : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine pc))[i]? = some e) (tag : e.id ≤ 2)
    (hasBirth : e.id = 2 → ∃ dims, (readOutput (activeChildState s.machine pc))[i+1]? = some dims) :
    let code := schedulerEditDispatchCode pre.length finish remove erase birth
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let ticks := 2 + (if e.id = 2 then 14 else 8) + (if e.id = 0 then 4 else if e.id = 1 then 6 else 10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = (if e.id = 0 then remove else if e.id = 1 then erase else birth) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (e.id < 2 → t.machine.nr 60 = s.machine.nr 60-1 ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)) ∧
    (∀ dims, (readOutput (activeChildState s.machine pc))[i+1]? = some dims → e.id = 2 →
      t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
      t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)) ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,60] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  let preCore := List.replicate pre.length ArithmeticInstruction.halt
  have preLen : preCore.length = pre.length := List.length_replicate
  have entry : s.machine.pc = preCore.length := hp.trans preLen.symm
  have decode := onlineBlockImported_schedulerEditDispatch_edit preCore [] finish remove erase birth s.machine pc i entry live
    more cursor step row tag hasBirth
  simp only [List.append_nil,preLen] at decode
  obtain ⟨pos,stillLive,key,edge,nat,real,short,birthHeader⟩ := decode
  dsimp only
  rw [schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running stillLive]
  exact ⟨rfl,pos,stillLive,key,edge,nat,real,short,birthHeader,
    fun j h => (onlineBlockImported_schedulerEditDispatch_preserves pre.length finish remove erase birth s.machine _ j h).1⟩

private theorem schedulerResetJump_online (P pre post : OnlineProgram) (jump n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ resetStoreLogCode.map .core ++ [.core (.jump jump)] ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    (onlineStep P n m 0 T ε G false S ω)^[3] s =
      {s with
        machine := {s.machine with
          pc := jump
          nr := Function.update (Function.update s.machine.nr 8 0) 40 (s.machine.nr 38)}
        work := s.work+3} := by
  let code := resetStoreLogCode ++ [.jump jump]
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  let placed := pad ++ code
  have fetch (i : ℕ) : placed[pre.length+i]? = code[i]? := by
    rw [List.getElem?_append_right (by simp [placed,pad]),List.length_replicate,Nat.add_sub_cancel_left]
  have a : placed[pre.length]? = some (.natConst 8 0) := by simpa using (fetch 0).trans (by rfl)
  have b : placed[pre.length+1]? = some (.natAdd 40 38 8) := (fetch 1).trans rfl
  have c : placed[pre.length+2]? = some (.jump jump) := (fetch 2).trans rfl
  have reset : (arithmeticStep placed)^[3] s.machine =
      {s.machine with pc := jump,nr := Function.update (Function.update s.machine.nr 8 0) 40 (s.machine.nr 38)} := by
    simp [arithmeticStep,pc,live,a,b,c,Function.iterate_succ_apply',Nat.add_assoc]
  have coreLive : ((arithmeticStep placed)^[3] s.machine).halted = false := by rw [reset]; exact live
  have shape : P = pre ++ code.map .core ++ post := by simpa [code,List.map_append,List.append_assoc] using layout
  rw [shape,schedulerAbsoluteCore_run pre post code n m T ε G S ω s 3 running coreLive,reset]

private theorem birthRunBlocks (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false) :
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u) := by
  let afterSetup := (arithmeticStep setup)^[setupTicks] s
  let u := {afterSetup with pc := 0}
  let rest := next.map (relocateBranch setup.length) ++ tail
  let code := setup ++ next.map (relocateBranch setup.length) ++ tail
  let f := arithmeticStep code
  have atSetup : shiftPC setup.length u = afterSetup := by
    change {afterSetup with pc := setup.length+0} = afterSetup
    rw [Nat.add_zero,← reaches]
  have relocateZero (ops : List ArithmeticInstruction) : ops.map (relocateBranch 0) = ops := by
    induction ops with
    | nil => rfl
    | cons op ops ih => cases op <;> simp [relocateBranch,ih]
  have shiftZero (q : ArithmeticState) : shiftPC 0 q = q := by
    cases q
    simp [shiftPC,Nat.zero_add]
  have first : f^[setupTicks] s = shiftPC setup.length u := by
    rw [atSetup]
    have linked := onlineBlockImported_relocateBranch_liveRun [] setup rest s setupTicks live
    simpa only [List.length_nil,List.nil_append,relocateZero,shiftZero,f,code,rest,afterSetup,
      List.append_assoc] using linked
  change f^[nextTicks+setupTicks] s = _
  rw [Function.iterate_add_apply f nextTicks setupTicks,first]
  exact onlineBlockImported_relocateBranch_liveRun setup next tail u nextTicks nextLive

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false),
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks}) ∧
  (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false) (i : ℕ) (hi : i < ticks),
    let t := (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[i] s
    leading.length ≤ t.machine.pc ∧ t.machine.pc < leading.length+block.length) ∧
  (∀ (pre post : OnlineProgram) (finish remove erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    let code := schedulerEditDispatchCode pre.length finish remove erase birth
    let machine := {s.machine with pc := finish, nr := Function.update s.machine.nr 8 0}
    (onlineStep (pre ++ code.map OnlineInstruction.core ++ post) n m 0 T ε G false S ω)^[2] s =
      {s with machine := machine, work := s.work+2}) ∧
  (∀ (pre post : OnlineProgram) (finish remove erase birth pc i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (step : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine pc))[i]? = some e) (tag : e.id ≤ 2)
    (hasBirth : e.id = 2 → ∃ dims, (readOutput (activeChildState s.machine pc))[i+1]? = some dims),
    let code := schedulerEditDispatchCode pre.length finish remove erase birth
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let ticks := 2 + (if e.id = 2 then 14 else 8) + (if e.id = 0 then 4 else if e.id = 1 then 6 else 10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = (if e.id = 0 then remove else if e.id = 1 then erase else birth) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (e.id < 2 → t.machine.nr 60 = s.machine.nr 60-1 ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)) ∧
    (∀ dims, (readOutput (activeChildState s.machine pc))[i+1]? = some dims → e.id = 2 →
      t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
      t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)) ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,60] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (jump n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ resetStoreLogCode.map .core ++ [.core (.jump jump)] ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    (onlineStep P n m 0 T ε G false S ω)^[3] s =
      {s with
        machine := {s.machine with
          pc := jump
          nr := Function.update (Function.update s.machine.nr 8 0) 40 (s.machine.nr 38)}
        work := s.work+3}) ∧
  (∀ (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false),
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u)) :=
  ⟨@schedulerAbsoluteCore_run,
    @schedulerAbsoluteCore_pc_interval,
    @schedulerEditDispatch_empty_online,
    @schedulerEditDispatch_online,
    @schedulerResetJump_online,
    @birthRunBlocks⟩

#print axioms solution
