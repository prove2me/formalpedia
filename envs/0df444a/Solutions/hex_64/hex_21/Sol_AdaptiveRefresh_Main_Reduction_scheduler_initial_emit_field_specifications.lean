-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_emit_field_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T11:47:54.42483+00:00
-- url     : https://prove2.me/submissions/ed5251e9-aa89-4838-ad75-934c0a80972f

import Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
import Theorems.hex_71.hex_9f.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_filter_specifications
import Theorems.hex_fa.hex_60.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_install_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialWriteEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialOutputSetup readInitialFields from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialLabels from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialEdges from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialRow from Definitions.hex_65.hex_c3.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialFilter
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

private theorem initialEmitFieldsImported_schedulerInitialFilterRow_correct : (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (one : s.nr 9 = 1),
    let keep := schedulerInitialFlag s = 0
    let ticks := 4*s.nr 2+11+(if keep then 9 else 2)
    let t := (arithmeticStep schedulerInitialFilterRow)^[ticks] s
    t.pc = schedulerInitialFilterRow.length ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧
      t.nr 30 = (if keep then s.nr 30+3*s.nr 12 else s.nr 30) ∧
      t.nr 47 = (if keep then s.nr 47+1 else s.nr 47) ∧
      t.nm = (if keep then writeInitialRow s else s.nm) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ (∀ j, j = 2 ∨ 9 ≤ j → j ≠ 30 → j ≠ 47 → j ≠ 48 → t.nr j = s.nr j)) :=
  scheduler_initial_filter_specifications.1

private theorem initialEmitFieldsImported_schedulerInitialCopyFields_correct : (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (positive : 0 < s.nr 12)
    (separate : ∀ i < s.nr 30, ∀ j < s.nr 30, s.nr 28+s.nr 12*i ≠ s.nr 25+s.nr 12*j),
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*s.nr 30+3] s
    t.pc = 9 ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*s.nr 30 ∧ t.nr 25 = s.nr 25+s.nr 12*s.nr 30 ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ a, a ≠ 8 → a ≠ 9 → a ≠ 13 → a ≠ 25 → a ≠ 28 → a ≠ 30 → t.nr a = s.nr a) ∧
      (∀ i < s.nr 30, t.nm (s.nr 25+s.nr 12*i) = s.nm (s.nr 28+s.nr 12*i)) ∧
      (∀ a, (∀ i < s.nr 30, a ≠ s.nr 25+s.nr 12*i) → t.nm a = s.nm a) ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1) :=
  scheduler_initial_filter_specifications.2

private theorem initialEmitFieldsImported_birthRunBlocks : (∀ (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false),
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u)) :=
  scheduler_birth_install_specifications.2.1

private theorem initialEmitFieldsImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps}) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.1

private theorem three_mul (n : ℕ) : 3*n = n+n+n := by omega

private theorem initialOutputSetup_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (one : s.nr 9 = 1) :
    let t := (arithmeticStep initialOutputSetup)^[7] s
    t = {s with
      pc := initialOutputSetup.length
      nr := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s.nr 8 0) 53 (s.nr 52-1)) 60 (s.nr 55)) 28 (s.nr 51+s.nr 12))
        30 (s.nr 54+s.nr 12)) 62 0) 1 (s.nr 52+1)} := by
  simp [initialOutputSetup,arithmeticStep,Function.iterate_succ_apply',pc,live,one]

private theorem initialOutputSetup_online (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre initialOutputSetup post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (one : s.machine.nr 9 = 1) :
    let r := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update s.machine.nr 8 0) 53 (s.machine.nr 52-1)) 60 (s.machine.nr 55))
      28 (s.machine.nr 51+s.machine.nr 12)) 30 (s.machine.nr 54+s.machine.nr 12)) 62 0) 1 (s.machine.nr 52+1)
    (onlineStep P n m 0 T ε G false S ω)^[7] s =
      {s with machine := {s.machine with pc := pre.length+initialOutputSetup.length,nr := r},work := s.work+7} := by
  let u : InteractionState := {s with machine := {s.machine with pc := 0}}
  have setup := initialOutputSetup_correct u.machine rfl live one
  have executes := initialEmitFieldsImported_embedCoreBlock_liveRun pre initialOutputSetup post n m 0 T ε G false S ω u 7 running
    (by rw [setup]; exact live)
  have start : ({u with machine := shiftPC pre.length u.machine} : InteractionState) = s := by
    change {s with machine := {s.machine with pc := pre.length+0}} = s
    rw [Nat.add_zero,← pc]
  rw [← layout,start,setup] at executes
  simpa only [shiftPC,u] using executes

private theorem writeInitialLabels_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 8 = 0)
    (stride : 0 < s.nr 12)
    (separate : ∀ i < 3*s.nr 50, ∀ j < 3*s.nr 50, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j) :
    let ticks := 21*s.nr 50+7
    let t := (arithmeticStep (writeInitialLabels 0))^[ticks] s
    t.pc = (writeInitialLabels 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*s.nr 50) ∧ t.nr 30 = s.nr 30+s.nr 12*(3*s.nr 50) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i < 3*s.nr 50, t.nm (s.nr 30+s.nr 12*i) = s.nm (s.nr 28+s.nr 12*i)) ∧
      (∀ a, (∀ i < 3*s.nr 50, a ≠ s.nr 30+s.nr 12*i) → t.nm a = s.nm a) ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 ∧ (∀ j, j ∉ ([8,9,13,25,28,30] : List ℕ) → t.nr j = s.nr j) := by
  let start : List ArithmeticInstruction := [.natAdd 25 30 8,.natAdd 30 50 50,.natAdd 30 30 50]
  let tail : List ArithmeticInstruction := [.natAdd 30 25 8]
  let u : ArithmeticState := {s with
    pc := 0
    nr := Function.update (Function.update s.nr 25 (s.nr 30)) 30 (3*s.nr 50)}
  have setup : (arithmeticStep start)^[3] s = shiftPC start.length u := by
    simp [start,u,shiftPC,Function.iterate_succ_apply',arithmeticStep,pc,live,zero,three_mul,Nat.add_assoc]
  let k := 7*(3*s.nr 50)+3
  let q := (arithmeticStep schedulerInitialCopyFields)^[k] u
  have copy := initialEmitFieldsImported_schedulerInitialCopyFields_correct u rfl live (by simpa [u] using stride)
    (by simpa [u] using separate)
  simp only [show u.nr 30 = 3*s.nr 50 by simp [u],show u.nr 25 = s.nr 30 by simp [u],
    show u.nr 28 = s.nr 28 by simp [u],show u.nr 12 = s.nr 12 by simp [u]] at copy
  obtain ⟨position,alive,source,target,real,regs,keep,contents,framed,qZero,qOne⟩ := copy
  have qLive : q.halted = false := alive
  have linked : (arithmeticStep (writeInitialLabels 0))^[k+3] s = shiftPC start.length q := by
    have h := initialEmitFieldsImported_birthRunBlocks start schedulerInitialCopyFields tail s 3 k (by rw [setup]; exact live)
      (by rw [setup]; rfl) (by rw [setup]; exact qLive)
    simpa [writeInitialLabels,start,tail,setup,shiftPC,u,q] using h
  have word : (writeInitialLabels 0)[12]? = some (.natAdd 30 25 8) := rfl
  dsimp only
  rw [show 21*s.nr 50+7 = (k+3)+1 by dsimp [k]; ring,Function.iterate_succ_apply',linked]
  have atWord : (shiftPC start.length q).pc = 12 := by
    change 3+q.pc = 12
    rw [show q.pc = 9 from position]
  have finalStep : arithmeticStep (writeInitialLabels 0) (shiftPC start.length q) =
      {q with pc := 13,nr := Function.update q.nr 30 (q.nr 25)} := by
    have liveAt : (shiftPC start.length q).halted = false := qLive
    have zeroAt : (shiftPC start.length q).nr 8 = 0 := qZero
    simp only [arithmeticStep,liveAt,Bool.false_eq_true,if_false,atWord,word,zeroAt,Nat.add_zero]
    change {q with pc := 13,nr := Function.update q.nr 30 (q.nr 25),halted := false} = _
    rw [qLive]
  rw [finalStep]
  refine ⟨rfl,qLive,?_,?_,real,regs,contents,framed,?_,?_,?_⟩
  · exact source
  · change Function.update q.nr 30 (q.nr 25) 30 = _
    rw [Function.update_self]
    exact target
  · simpa only [Function.update_of_ne (by decide : (8 : ℕ) ≠ 30)] using qZero
  · simpa only [Function.update_of_ne (by decide : (9 : ℕ) ≠ 30)] using qOne
  · intro j safe
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    change Function.update q.nr 30 (q.nr 25) j = _
    rw [show (Function.update q.nr 30 (q.nr 25)) j = q.nr j from Function.update_of_ne safe.2.2.2.2.2 _ _]
    have h : q.nr j = u.nr j :=
      keep j safe.1 safe.2.1 safe.2.2.1 safe.2.2.2.1 safe.2.2.2.2.1 safe.2.2.2.2.2
    rw [h]
    simp only [u,Function.update_of_ne safe.2.2.2.1,Function.update_of_ne safe.2.2.2.2.2]

private theorem writeInitialEdges_one (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (someLeft : 0 < s.nr 50)
    (zero : s.nr 8 = 0) (one : s.nr 9 = 1) :
    let row := initialReadEdge s.nm (s.nr 28) (s.nr 12)
    let keep := s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+row.id)) = 0
    let ticks := 4*s.nr 2+(if keep then 29 else 22)
    let t := (arithmeticStep (writeInitialEdges 0))^[ticks] s
    t.pc = 0 ∧ t.halted = false ∧ t.nr 28 = s.nr 28+3*s.nr 12 ∧ t.nr 50 = s.nr 50-1 ∧
      t.nr 30 = (if keep then s.nr 30+3*s.nr 12 else s.nr 30) ∧
      t.nr 47 = (if keep then s.nr 47+1 else s.nr 47) ∧
      t.nm = (if keep then initialWriteEdge s.nm (s.nr 30) (s.nr 12) row else s.nm) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 1 = s.nr 1 ∧ t.nr 8 = 0 ∧
      (∀ j, j = 2 ∨ 9 ≤ j →
        j ∉ ([13,14,15,28,30,47,48,50] : List ℕ) → t.nr j = s.nr j) := by
  let head : List ArithmeticInstruction :=
    .natBranch 50 8 (writeInitialEdges 0).length 1 :: readInitialFields
  let tail : List ArithmeticInstruction := [.natSub 50 50 9,.jump 0]
  let row := initialReadEdge s.nm (s.nr 28) (s.nr 12)
  let keep := s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+row.id)) = 0
  let u : ArithmeticState := {s with
    pc := 0
    nr := Function.update (Function.update (Function.update (Function.update s.nr 13 row.id) 14 row.u) 15 row.v)
      28 (s.nr 28+3*s.nr 12)}
  have preserveRead (j : ℕ) (safe : j ∉ ([13,14,15,28] : List ℕ)) : u.nr j = s.nr j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    simp [u,safe.1,safe.2.1,safe.2.2.1,safe.2.2.2]
  have initial : (arithmeticStep head)^[7] s = shiftPC 7 u := by
    simp [head,readInitialFields,initialReadEdge,row,u,shiftPC,arithmeticStep,Function.iterate_succ_apply',
    pc,live,zero,show ¬s.nr 50 ≤ 0 by omega,two_mul,three_mul,Nat.add_assoc]
    funext r
    by_cases same : r = 28 <;> simp [Function.update_apply,same]
  let k := 4*s.nr 2+11+(if keep then 9 else 2)
  let q := (arithmeticStep schedulerInitialFilterRow)^[k] u
  have readFlag : schedulerInitialFlag u = s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+row.id)) := by
    simp [schedulerInitialFlag,u]
  have filtered := initialEmitFieldsImported_schedulerInitialFilterRow_correct u rfl live
    ((preserveRead 9 (by decide)).trans one)
  simp only [readFlag,show u.nr 2 = s.nr 2 from preserveRead 2 (by decide)] at filtered
  obtain ⟨pos,alive,slot,dst,tally,mem,real,regs,qZero,control⟩ := filtered
  have before : ((arithmeticStep head)^[7] s).pc = head.length := by
    rw [initial]
    rfl
  have joined : (arithmeticStep (writeInitialEdges 0))^[k+7] s = shiftPC 7 q := by
    have shape : writeInitialEdges 0 = head ++ schedulerInitialFilterRow.map (relocateBranch head.length) ++ tail := rfl
    rw [shape]
    have h := initialEmitFieldsImported_birthRunBlocks head schedulerInitialFilterRow tail s 7 k
      (by rw [initial]; exact live) before (by rw [initial]; exact alive)
    rw [initial] at h
    exact h
  have fields : writeInitialRow u = initialWriteEdge s.nm (s.nr 30) (s.nr 12) row := by
    simp [writeInitialRow,initialWriteEdge,u]
  have unchanged (j : ℕ) (safe : j = 2 ∨ 9 ≤ j)
      (untouched : j ∉ ([13,14,15,28,30,47,48] : List ℕ)) : q.nr j = s.nr j := by
    have ne (r : ℕ) (h : r ∈ ([13,14,15,28,30,47,48] : List ℕ)) : j ≠ r :=
      fun equal => untouched (equal.symm ▸ h)
    exact (control j safe (ne 30 (by decide)) (ne 47 (by decide)) (ne 48 (by decide))).trans
      (preserveRead j (by simp [ne 13 (by decide),ne 14 (by decide),ne 15 (by decide),ne 28 (by decide)]))
  have ptr : q.nr 28 = s.nr 28+3*s.nr 12 := by
    rw [control 28 (by decide) (by decide) (by decide) (by decide)]
    simp [u]
  have sub : (writeInitialEdges 0)[30]? = some (.natSub 50 50 9) := rfl
  have jump : (writeInitialEdges 0)[31]? = some (.jump 0) := rfl
  have endPos : q.pc = 23 := pos
  let stopped := {q with pc := 0,nr := Function.update q.nr 50 (s.nr 50-1)}
  have liveAt : (shiftPC 7 q).halted = false := alive
  have atSub : (shiftPC 7 q).pc = 30 := by change 7+q.pc = 30; rw [endPos]
  have qCount : (shiftPC 7 q).nr 50 = s.nr 50 := unchanged 50 (by decide) (by decide)
  have qOne : (shiftPC 7 q).nr 9 = 1 := (unchanged 9 (by decide) (by decide)).trans one
  have tailRun : (arithmeticStep (writeInitialEdges 0))^[2] (shiftPC 7 q) = stopped := by
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,arithmeticStep,liveAt,
      Bool.false_eq_true,if_false,atSub,sub,qCount,qOne,jump]
    change {q with pc := 0,nr := Function.update q.nr 50 (s.nr 50-1),halted := false} = stopped
    simp only [stopped,show q.halted = false from alive]
  dsimp only
  rw [show 4*s.nr 2+(if keep then 29 else 22) = 2+(k+7) by dsimp [k]; split <;> omega,
    Function.iterate_add_apply,joined,tailRun]
  have stay (j : ℕ) (outside : j ≠ 50) : stopped.nr j = q.nr j := Function.update_of_ne outside _ _
  refine ⟨rfl,alive,(stay 28 (by decide)).trans ptr,by simp [stopped],?_,?_,?_,real,regs,?_,?_,?_⟩
  · rw [stay 30 (by decide)]
    exact dst
  · rw [stay 47 (by decide)]
    exact tally
  · change q.nm = _
    rw [← fields]
    exact mem
  · rw [stay 1 (by decide)]
    exact slot
  · rw [stay 8 (by decide)]
    exact qZero
  · intro j safe distinct
    have notCount : j ≠ 50 := fun eq => distinct (eq.symm ▸ (by decide : (50 : ℕ) ∈ _))
    rw [stay j notCount]
    exact unchanged j safe
      (fun h => distinct (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢; tauto))

private theorem initialWriteEdge_preserves (bank : ℕ → ℕ) (dst stride : ℕ) (row : Edge) (address : ℕ)
    (separate : ∀ k < 3, address ≠ dst+stride*k) :
    initialWriteEdge bank dst stride row address = bank address := by
  have first : address ≠ dst := by simpa using separate 0 (by decide)
  have second : address ≠ dst+stride := by simpa using separate 1 (by decide)
  have third : address ≠ dst+2*stride := by simpa [Nat.mul_comm] using separate 2 (by decide)
  simp only [initialWriteEdge,Function.update_of_ne first,Function.update_of_ne second,Function.update_of_ne third]

private theorem initialWriteEdge_load (bank : ℕ → ℕ) (dst stride : ℕ)
    (positive : 0 < stride) (row : Edge) (unit : row.weight = 1) :
    initialReadEdge (initialWriteEdge bank dst stride row) dst stride = row := by
  rcases row with ⟨id,u,v,w⟩
  simp only at unit
  subst w
  simp [initialReadEdge,initialWriteEdge,Function.update_of_ne (show dst ≠ dst+2*stride by omega),
    Function.update_of_ne (show dst ≠ dst+stride by omega),
    Function.update_of_ne (show dst+stride ≠ dst+2*stride by omega)]

private theorem writeInitialEdges_filter (s : ArithmeticState) (rows : Graph) (good : Edge → Bool)
    (pc : s.pc = 0) (live : s.halted = false) (count : s.nr 50 = rows.length)
    (zero : s.nr 8 = 0) (one : s.nr 9 = 1) (stride : 0 < s.nr 12)
    (source : ∀ i e, rows[i]? = some e → initialReadEdge s.nm (s.nr 28+s.nr 12*(3*i)) (s.nr 12) = e)
    (flags : ∀ e ∈ rows, good e = true ↔ s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id)) = 0)
    (sourceSeparate : ∀ i j, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j)
    (flagSeparate : ∀ e ∈ rows, ∀ j, contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id) ≠ s.nr 30+s.nr 12*j) :
    ∃ ticks ≤ (4*s.nr 2+29)*rows.length+1,
      let t := (arithmeticStep (writeInitialEdges 0))^[ticks] s
      let kept := rows.filter good
      t.pc = (writeInitialEdges 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*rows.length) ∧ t.nr 30 = s.nr 30+s.nr 12*(3*kept.length) ∧
      t.nr 47 = s.nr 47+kept.length ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i e, kept[i]? = some e → initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e) ∧
      (∀ address, (∀ j < 3*kept.length, address ≠ s.nr 30+s.nr 12*j) → t.nm address = s.nm address) ∧
      t.nr 1 = s.nr 1 ∧ t.nr 8 = 0 ∧
      (∀ j, j = 2 ∨ 9 ≤ j →
        j ∉ ([13,14,15,28,30,47,48,50] : List ℕ) → t.nr j = s.nr j) := by
  let run := arithmeticStep (writeInitialEdges 0)
  induction rows generalizing s with
  | nil =>
    have expect : run s = {s with pc := (writeInitialEdges 0).length} := by
      have fetch : (writeInitialEdges 0)[s.pc]? =
          some (.natBranch 50 8 (writeInitialEdges 0).length 1) := by rw [pc]; rfl
      simp [run,arithmeticStep,live,count,zero,fetch]
    refine ⟨1,by simp,?_⟩
    have atEnd : arithmeticStep (writeInitialEdges 0) s = _ := expect
    simp [Function.iterate_one,atEnd,live,zero]
  | cons e rest ih =>
    have first : initialReadEdge s.nm (s.nr 28) (s.nr 12) = e := by simpa using source 0 e rfl
    have unit : e.weight = 1 := by rw [← first]; rfl
    have flag := (flags e (by simp)).symm
    let increment := if good e then 1 else 0
    let k := 4*s.nr 2+(if good e then 29 else 22)
    let q := run^[k] s
    have step := writeInitialEdges_one s pc live (by simp [count]) zero one
    simp only [first,flag] at step
    obtain ⟨qPC,qLive,qSrc,qLeft,qDst,qCount,qMem,qReal,qRegs,qSlot,qZero,qKeep⟩ := step
    have flagCtx : q.nr 46 = s.nr 46 := qKeep 46 (by decide) (by decide)
    have width : q.nr 2 = s.nr 2 := qKeep 2 (by decide) (by decide)
    have floor : q.nr 56 = s.nr 56 := qKeep 56 (by decide) (by decide)
    have widthStride : q.nr 12 = s.nr 12 := qKeep 12 (by decide) (by decide)
    have positive : 0 < q.nr 12 := widthStride.symm ▸ stride
    have qDstAt : q.nr 30 = if good e then s.nr 30+3*s.nr 12 else s.nr 30 := qDst
    have qCountAt : q.nr 47 = if good e then s.nr 47+1 else s.nr 47 := qCount
    have qMemAt : q.nm = if good e then initialWriteEdge s.nm (s.nr 30) (s.nr 12) e else s.nm := qMem
    have dst : q.nr 30 = s.nr 30+s.nr 12*(3*increment) := by
      cases b : good e <;> simp [qDstAt,increment,b,Nat.mul_comm]
    have tally : q.nr 47 = s.nr 47+increment := by cases b : good e <;> simp [qCountAt,increment,b]
    have unaffected (a : ℕ) (apart : ∀ k < 3*increment, a ≠ s.nr 30+s.nr 12*k) : q.nm a = s.nm a := by
      cases b : good e
      · simp [qMemAt,b]
      · rw [qMemAt,if_pos b]
        exact initialWriteEdge_preserves _ _ _ _ _ (by simpa [increment,b] using apart)
    have src (i : ℕ) : q.nr 28+q.nr 12*i = s.nr 28+s.nr 12*(i+3) := by
      rw [qSrc,widthStride]
      ring
    have dest (i : ℕ) : q.nr 30+q.nr 12*i = s.nr 30+s.nr 12*(i+3*increment) := by
      rw [dst,widthStride]
      ring
    have aligned (a : ℕ) : initialReadEdge q.nm (q.nr 28+q.nr 12*(3*a)) (q.nr 12) =
        initialReadEdge s.nm (s.nr 28+s.nr 12*(3*(a+1))) (s.nr 12) := by
      have word (j : ℕ) : q.nm (q.nr 28+q.nr 12*(3*a)+j*q.nr 12) =
          s.nm (s.nr 28+s.nr 12*(3*(a+1))+j*s.nr 12) := by
        have atSource : q.nr 28+q.nr 12*(3*a)+j*q.nr 12 = s.nr 28+s.nr 12*(3*(a+1)+j) := by
          rw [qSrc,widthStride]; ring
        rw [atSource,unaffected _ (fun k _ => sourceSeparate _ k)]
        congr 1
        ring
      unfold initialReadEdge
      rw [← word 2]
      have oneWord := word 1
      have zeroWord := word 0
      simp only [Nat.one_mul,Nat.zero_mul,Nat.add_zero] at oneWord zeroWord
      rw [oneWord,zeroWord]
    obtain ⟨remaining,budget,position,alive,sourceEnd,destEnd,countEnd,real,regs,stored,preserved,slot,endZero,kept⟩ :=
      ih q qPC qLive (by rw [qLeft,count,List.length_cons]; omega) qZero
        ((qKeep 9 (by decide) (by decide)).trans one) positive
        (fun i row h => (aligned i).trans (source (i+1) row h))
        (by
          intro row member
          rw [width,flagCtx,floor,unaffected _ (fun j _ => flagSeparate row (List.mem_cons_of_mem _ member) j)]
          exact flags row (List.mem_cons_of_mem _ member))
        (fun i j => by rw [src,dest]; exact sourceSeparate _ _)
        (by
          intro row member j
          rw [width,flagCtx,floor,dest]
          exact flagSeparate row (List.mem_cons_of_mem _ member) _)
    refine ⟨remaining+k,?_,?_⟩
    · rw [widthStride] at positive
      have maximum : k ≤ 4*s.nr 2+29 := by dsimp [k]; split <;> omega
      rw [width] at budget
      simp only [List.length_cons,Nat.mul_succ]
      omega
    · dsimp only
      rw [Function.iterate_add_apply]
      have keptLen : ((e::rest).filter good).length = (rest.filter good).length+increment := by
        cases b : good e <;> simp [List.filter_cons,b,increment]
      refine ⟨position,alive,?_,?_,?_,real.trans qReal,regs.trans qRegs,?_,?_,slot.trans qSlot,
        endZero,fun j safe distinct => (kept j safe distinct).trans (qKeep j safe distinct)⟩
      · rw [sourceEnd,src,List.length_cons]
        congr 2 <;> omega
      · rw [destEnd,dest,keptLen]
        congr 2 <;> omega
      · rw [countEnd,tally,keptLen]
        omega
      · intro i row seen
        cases b : good e with
        | false =>
          have eq := stored i row (by simpa [List.filter_cons,b] using seen)
          simpa [dst,increment,b,widthStride] using eq
        | true =>
          simp only [List.filter_cons,b,if_true] at seen
          cases i with
          | zero =>
            have same : e = row := by simpa using seen
            subst row
            have unchanged (j : ℕ) (hj : j < 3) :
                (run^[remaining] q).nm (s.nr 30+s.nr 12*j) = q.nm (s.nr 30+s.nr 12*j) := by
              apply preserved
              intro i hi equal
              rw [dest,show increment = 1 by simp [increment,b]] at equal
              have same := Nat.eq_of_mul_eq_mul_left stride (Nat.add_left_cancel equal)
              omega
            have same0 : (run^[remaining] q).nm (s.nr 30) = q.nm (s.nr 30) := by simpa using unchanged 0 (by decide)
            have same1 : (run^[remaining] q).nm (s.nr 30+s.nr 12) = q.nm (s.nr 30+s.nr 12) := by
              simpa using unchanged 1 (by decide)
            have same2 : (run^[remaining] q).nm (s.nr 30+2*s.nr 12) = q.nm (s.nr 30+2*s.nr 12) := by
              simpa [Nat.mul_comm] using unchanged 2 (by decide)
            change initialReadEdge (run^[remaining] q).nm (s.nr 30) (s.nr 12) = e
            simp only [initialReadEdge,same0,same1,same2,qMemAt,if_pos b]
            exact initialWriteEdge_load s.nm (s.nr 30) (s.nr 12) stride e unit
          | succ i =>
            have next := stored i row (by simpa using seen)
            rw [dest,widthStride,show increment = 1 by simp [increment,b]] at next
            simpa [Nat.mul_succ,Nat.add_comm] using next
      · intro a excluded
        rw [preserved a (fun i hi => by
          rw [dest]; exact excluded _ (by rw [keptLen]; omega))]
        exact unaffected _ (fun i hi => excluded _ (by rw [keptLen]; omega))

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialWriteEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialOutputSetup from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialLabels from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialEdges from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem solution :
  (∀ (n : ℕ),
    3*n = n+n+n) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre initialOutputSetup post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (one : s.machine.nr 9 = 1),
    let r := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update s.machine.nr 8 0) 53 (s.machine.nr 52-1)) 60 (s.machine.nr 55))
      28 (s.machine.nr 51+s.machine.nr 12)) 30 (s.machine.nr 54+s.machine.nr 12)) 62 0) 1 (s.machine.nr 52+1)
    (onlineStep P n m 0 T ε G false S ω)^[7] s =
      {s with machine := {s.machine with pc := pre.length+initialOutputSetup.length,nr := r},work := s.work+7}) ∧
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 8 = 0)
    (stride : 0 < s.nr 12)
    (separate : ∀ i < 3*s.nr 50, ∀ j < 3*s.nr 50, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j),
    let ticks := 21*s.nr 50+7
    let t := (arithmeticStep (writeInitialLabels 0))^[ticks] s
    t.pc = (writeInitialLabels 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*s.nr 50) ∧ t.nr 30 = s.nr 30+s.nr 12*(3*s.nr 50) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i < 3*s.nr 50, t.nm (s.nr 30+s.nr 12*i) = s.nm (s.nr 28+s.nr 12*i)) ∧
      (∀ a, (∀ i < 3*s.nr 50, a ≠ s.nr 30+s.nr 12*i) → t.nm a = s.nm a) ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 ∧ (∀ j, j ∉ ([8,9,13,25,28,30] : List ℕ) → t.nr j = s.nr j)) ∧
  (∀ (bank : ℕ → ℕ) (dst stride : ℕ) (row : Edge) (address : ℕ)
    (separate : ∀ k < 3, address ≠ dst+stride*k),
    initialWriteEdge bank dst stride row address = bank address) ∧
  (∀ (bank : ℕ → ℕ) (dst stride : ℕ)
    (positive : 0 < stride) (row : Edge) (unit : row.weight = 1),
    initialReadEdge (initialWriteEdge bank dst stride row) dst stride = row) ∧
  (∀ (s : ArithmeticState) (rows : Graph) (good : Edge → Bool)
    (pc : s.pc = 0) (live : s.halted = false) (count : s.nr 50 = rows.length)
    (zero : s.nr 8 = 0) (one : s.nr 9 = 1) (stride : 0 < s.nr 12)
    (source : ∀ i e, rows[i]? = some e → initialReadEdge s.nm (s.nr 28+s.nr 12*(3*i)) (s.nr 12) = e)
    (flags : ∀ e ∈ rows, good e = true ↔ s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id)) = 0)
    (sourceSeparate : ∀ i j, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j)
    (flagSeparate : ∀ e ∈ rows, ∀ j, contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id) ≠ s.nr 30+s.nr 12*j),
    ∃ ticks ≤ (4*s.nr 2+29)*rows.length+1,
      let t := (arithmeticStep (writeInitialEdges 0))^[ticks] s
      let kept := rows.filter good
      t.pc = (writeInitialEdges 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*rows.length) ∧ t.nr 30 = s.nr 30+s.nr 12*(3*kept.length) ∧
      t.nr 47 = s.nr 47+kept.length ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i e, kept[i]? = some e → initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e) ∧
      (∀ address, (∀ j < 3*kept.length, address ≠ s.nr 30+s.nr 12*j) → t.nm address = s.nm address) ∧
      t.nr 1 = s.nr 1 ∧ t.nr 8 = 0 ∧
      (∀ j, j = 2 ∨ 9 ≤ j →
        j ∉ ([13,14,15,28,30,47,48,50] : List ℕ) → t.nr j = s.nr j)) :=
  ⟨@three_mul, @initialOutputSetup_online, @writeInitialLabels_correct, @initialWriteEdge_preserves, @initialWriteEdge_load, @writeInitialEdges_filter⟩

#print axioms solution
