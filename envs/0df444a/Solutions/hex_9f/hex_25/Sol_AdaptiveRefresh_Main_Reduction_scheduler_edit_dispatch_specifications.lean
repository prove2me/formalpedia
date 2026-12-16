-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_edit_dispatch_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T07:41:19.072534+00:00
-- url     : https://prove2.me/submissions/dc485c7e-f538-48fd-86cd-3758590b866f

import Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
import Theorems.hex_5d.hex_5c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_packed_row_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private frameAddressSetup frameStrideSetup frameCursorFinish from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch

open private naturalDestination realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

private theorem editDispatchImported_readContextOutput_fields : (∀ (s : ArithmeticState) (pc i : ℕ) {edge : Edge}
    (h : (readOutput (activeChildState s pc))[i]? = some edge),
    s.nm (physicalChildCell s (3*i+1)) = edge.id ∧
      s.nm (physicalChildCell s (3*i+2)) = edge.u ∧
      s.nm (physicalChildCell s (3*i+3)) = edge.v ∧
      s.rm (physicalChildCell s i) = edge.weight) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem editDispatchImported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

private theorem editDispatchImported_contextAddressCode_correct : (∀ (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.1

private theorem editDispatchImported_contextAddressCode_registers : (∀ (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg),
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.1

private theorem arithmeticRun_preserves_register {p : List ArithmeticInstruction}
    {s : ArithmeticState} {r : ℕ} (ticks : ℕ)
    (hN : ∀ ins ∈ p, naturalDestination ins ≠ some r)
    (hR : ∀ ins ∈ p, realDestination ins ≠ some r) :
    let t := (arithmeticStep p)^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r := by
  have hStep (q : ArithmeticState) :
      (arithmeticStep p q).nr r = q.nr r ∧ (arithmeticStep p q).rr r = q.rr r := by
    by_cases hh : q.halted = true
    · simp [arithmeticStep, hh]
    · cases hp : p[q.pc]? with
      | none => simp [arithmeticStep, hh, hp]
      | some ins =>
        have hm := List.mem_of_getElem? hp
        have hn := hN ins hm
        have hr := hR ins hm
        cases ins <;> simp [naturalDestination, realDestination] at hn hr <;>
          simp [arithmeticStep, hh, hp, Function.update_apply, Ne.symm]
        all_goals aesop
  induction ticks with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(hStep _).1.trans ih.1, (hStep _).2.trans ih.2⟩

private theorem contextCell_add (s : ArithmeticState) (i j : ℕ) :
    physicalChildCell s (i+j) = physicalChildCell s i + j*(2*2^s.nr 2) := by
  simp only [physicalChildCell,contextAddress,childDataCell]
  ring

private theorem contextEditHeader_correct (s : ArithmeticState) (pc i : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (cursor : s.nr 28 = physicalChildCell s (3*i+1)) (step : s.nr 12 = 2*2^s.nr 2)
    {e : Edge} (row : (readOutput (activeChildState s pc))[i]? = some e)
    (tag : e.id ≤ 2)
    (birth : e.id = 2 → ∃ dims, (readOutput (activeChildState s pc))[i+1]? = some dims) :
    let t := (arithmeticStep contextEditHeaderCode)^[if e.id = 2 then 14 else 8] s
    t.pc = 14 ∧ t.halted = false ∧ t.nr 13 = e.id ∧ t.nr 27 = e.u ∧ t.nr 15 = e.v ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 60 = s.nr 60 ∧
      (e.id < 2 → t.nr 28 = physicalChildCell s (3*(i+1)+1)) ∧
      (∀ dims, (readOutput (activeChildState s pc))[i+1]? = some dims → e.id = 2 →
        t.nr 10 = dims.id ∧ t.nr 11 = dims.u ∧ t.nr 28 = physicalChildCell s (3*(i+2)+1)) := by
  have reads (j : ℕ) (r : Edge) (h : (readOutput (activeChildState s pc))[j]? = some r) :
      s.nm (physicalChildCell s (3*j+1)) = r.id ∧
        s.nm (physicalChildCell s (3*j+2)) = r.u ∧ s.nm (physicalChildCell s (3*j+3)) = r.v := by
    obtain ⟨id,u,v,_⟩ := editDispatchImported_readContextOutput_fields s pc j h
    exact ⟨id,u,v⟩
  have ⟨a,b,c⟩ := reads i e row
  let addr := physicalChildCell s (3*i+1)
  let stride := 2*2^s.nr 2
  have shift (j : ℕ) : physicalChildCell s (3*i+1+j) = addr+j*stride := contextCell_add s _ _
  have cell2 : addr+stride = physicalChildCell s (3*i+2) := by simpa [Nat.add_assoc] using (shift 1).symm
  have cell3 : addr+stride+stride = physicalChildCell s (3*i+3) := by
    rw [show 3*i+3 = 3*i+1+2 by omega,shift]; omega
  have cell4 : addr+stride+stride+stride = physicalChildCell s (3*(i+1)+1) := by
    rw [show 3*(i+1)+1 = 3*i+1+3 by omega,shift]; omega
  change s.nm addr = e.id at a
  rw [← cell2] at b
  rw [← cell3] at c
  by_cases h : e.id = 2
  · obtain ⟨dims,hDims⟩ := birth h
    obtain ⟨d,f,_⟩ := reads (i+1) dims hDims
    have cell5 : addr+stride+stride+stride+stride = physicalChildCell s (3*(i+1)+2) := by
      rw [show 3*(i+1)+2 = 3*i+1+4 by omega,shift]; omega
    have cell7 : addr+stride+stride+stride+stride+stride+stride = physicalChildCell s (3*(i+2)+1) := by
      rw [show 3*(i+2)+1 = 3*i+1+6 by omega,shift]; omega
    rw [← cell4] at d
    rw [← cell5] at f
    simp [contextEditHeaderCode,Function.iterate_succ_apply',arithmeticStep,hp,hl,
      show s.nr 28 = addr from cursor,show s.nr 12 = stride from step,a,b,c,d,f,cell7,h,hDims]
  · have small : ¬ 2 ≤ e.id := by omega
    simp [contextEditHeaderCode,Function.iterate_succ_apply',arithmeticStep,hp,hl,
      show s.nr 28 = addr from cursor,show s.nr 12 = stride from step,a,b,c,cell4,h,small]

private theorem contextFrameStart_correct (s : ArithmeticState) (pc : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) :
    let ticks := 4*s.nr 2+6
    let t := (arithmeticStep contextFrameStartCode)^[2*ticks+8] s
    t.pc = 26 ∧ t.halted = false ∧ t.nr 60 = (readOutput (activeChildState s pc)).length ∧
      t.nr 28 = physicalChildCell s 1 ∧ t.nr 12 = 2*2^s.nr 2 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.nr j = s.nr j) := by
  let f := arithmeticStep contextFrameStartCode
  let ticks := 4*s.nr 2+6
  let a : ArithmeticState := {s with
    pc := 0
    nr := Function.update (Function.update s.nr 3 1) 0 (s.nr 56+1)}
  have setup : f^[2] s = shiftPC frameAddressSetup.length a := by
    simp [f,contextFrameStartCode,frameAddressSetup,a,shiftPC,arithmeticStep,
      Function.iterate_succ_apply',hp,hl]
  let v := (arithmeticStep contextAddressCode)^[ticks] a
  obtain ⟨vp,vl,addr,b1,b2,_,rr⟩ := editDispatchImported_contextAddressCode_correct [] a rfl hl
  change v.pc = 9 at vp
  change v.halted = false at vl
  have address : v.nr 4 = physicalChildCell s 0 := by
    change v.nr 4 = _ at addr
    simpa [a,physicalChildCell,childDataCell] using addr
  have reg (j : ℕ) (safe : j < 3 ∨ 7 ≤ j) : v.nr j = a.nr j := (editDispatchImported_contextAddressCode_registers a ticks j safe).1
  have first := editDispatchImported_relocateBranch_liveRun frameAddressSetup contextAddressCode
    (frameStrideSetup ++ contextAddressCode.map (relocateBranch 15) ++ frameCursorFinish) a ticks vl
  have prefixLen : frameAddressSetup.length = 2 := rfl
  have beforeLen :
      (frameAddressSetup ++ contextAddressCode.map (relocateBranch 2) ++ frameStrideSetup).length = 15 := rfl
  have beforeLen' :
      (frameAddressSetup ++ (contextAddressCode.map (relocateBranch 2) ++ frameStrideSetup)).length = 15 := rfl
  have shape1 : f^[ticks] (shiftPC frameAddressSetup.length a) = shiftPC frameAddressSetup.length v := by
    simpa only [f,contextFrameStartCode,beforeLen,beforeLen',prefixLen,List.append_assoc] using first
  let u : ArithmeticState := {v with
    pc := 0
    nr := Function.update (Function.update (Function.update (Function.update
      v.nr 60 (s.nm (physicalChildCell s 0))) 8 0) 28 (physicalChildCell s 0)) 0 2}
  change v.nm = s.nm at b1
  change v.rm = s.rm at b2
  change v.rr = s.rr at rr
  have mid : f^[4] (shiftPC frameAddressSetup.length v) = shiftPC 15 u := by
    simp [f,contextFrameStartCode,frameAddressSetup,frameStrideSetup,u,shiftPC,vp,vl,address,b1,
      arithmeticStep,Function.iterate_succ_apply',contextAddressCode]
  let w := (arithmeticStep contextAddressCode)^[ticks] u
  have strideRun := editDispatchImported_contextAddressCode_correct [] u rfl vl
  have bits : u.nr 2 = s.nr 2 := by simp [u,reg 2 (by decide),a]
  simp only [bits] at strideRun
  obtain ⟨wp,wl,stride,wn,wr,_,wrr⟩ := strideRun
  let before := frameAddressSetup ++ contextAddressCode.map (relocateBranch 2) ++ frameStrideSetup
  have second := editDispatchImported_relocateBranch_liveRun before contextAddressCode frameCursorFinish u ticks wl
  have shape2 : f^[ticks] (shiftPC 15 u) = shiftPC 15 w := by
    exact second
  have keep (j : ℕ) (safe : j < 3 ∨ 7 ≤ j) : w.nr j = u.nr j := (editDispatchImported_contextAddressCode_registers u ticks j safe).1
  have cell : w.nr 4-w.nr 1 = 2*2^s.nr 2 := by
    change w.nr 4 = _ at stride
    rw [stride,keep 1 (by decide)]
    simp [contextAddress,u]
  have run : f^[2*ticks+8] s = f^[2] (shiftPC 15 w) := by
    rw [show 2*ticks+8 = 2+(ticks+(4+(ticks+2))) by omega,
      Function.iterate_add_apply f 2 (ticks+(4+(ticks+2))),
      Function.iterate_add_apply f ticks (4+(ticks+2)),
      Function.iterate_add_apply f 4 (ticks+2), Function.iterate_add_apply f ticks 2,
      setup,shape1,mid,shape2]
  dsimp only
  rw [show (arithmeticStep contextFrameStartCode)^[2*(4*s.nr 2+6)+8] s = _ from run]
  have next : physicalChildCell s 0 + 2*2^s.nr 2 = physicalChildCell s 1 := by
    simpa using (contextCell_add s 0 1).symm
  have length : (readOutput (activeChildState s pc)).length = s.nm (physicalChildCell s 0) := by
    simp [readOutput,activeChildState,contextBankView,physicalChildCell]
  change w.pc = 9 at wp
  change w.halted = false at wl
  have n : w.nm = s.nm := wn.trans b1
  have r : w.rm = s.rm := wr.trans b2
  have re : w.rr = s.rr := wrr.trans rr
  simp [f,contextFrameStartCode,frameAddressSetup,frameStrideSetup,frameCursorFinish,shiftPC,wp,wl,
    contextAddressCode,arithmeticStep,Function.iterate_succ_apply',cell,keep 60 (by decide),keep 28 (by decide),
    u,n,r,re,length,next]
  have preserve (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 16 ≤ j) (noCursor : j ≠ 28) (noCount : j ≠ 60) :
      w.nr j = s.nr j := by
    rw [keep j (by omega)]
    simp [u,a,reg j (by omega),noCursor,noCount,Function.update_of_ne (by omega : j ≠ 0),
      Function.update_of_ne (by omega : j ≠ 3),Function.update_of_ne (by omega : j ≠ 8)]
  refine ⟨preserve 1 (by simp) (by decide) (by decide),preserve 2 (by simp) (by decide) (by decide),?_⟩
  intro j safe noCursor noCount
  simp [noCursor,Function.update_of_ne (by omega : j ≠ 12),preserve j (by omega) noCursor noCount]

private theorem schedulerEditDispatch_preserves (base finish remove erase birth : ℕ)
    (s : ArithmeticState) (ticks j : ℕ) (safe : j ∉ ([8,10,11,13,15,27,28,60] : List ℕ)) :
    let t := (arithmeticStep (List.replicate base .halt ++ schedulerEditDispatchCode base finish remove erase birth))^[ticks] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j := by
  apply arithmeticRun_preserves_register
  · rw [List.forall_mem_append]
    constructor
    · intro op h
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      simp [naturalDestination]
    · simp [schedulerEditDispatchCode,contextEditHeaderCode,List.forall_mem_append,List.forall_mem_map,
        naturalDestination,relocateBranch] at * <;> tauto
  · rw [List.forall_mem_append]
    constructor
    · intro op h
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      simp [realDestination]
    · simp [schedulerEditDispatchCode,contextEditHeaderCode,List.forall_mem_append,List.forall_mem_map,
        realDestination,relocateBranch]

private theorem schedulerEditDispatch_empty (pre post : List ArithmeticInstruction)
    (finish remove erase birth : ℕ) (s : ArithmeticState)
    (hp : s.pc = pre.length) (hl : s.halted = false) (empty : s.nr 60 = 0) :
    let P := pre ++ schedulerEditDispatchCode pre.length finish remove erase birth ++ post
    (arithmeticStep P)^[2] s = {s with pc := finish,nr := Function.update s.nr 8 0} := by
  let P := pre ++ schedulerEditDispatchCode pre.length finish remove erase birth ++ post
  have p0 : P[pre.length]? = some (.natConst 8 0) := by
    simp [P,schedulerEditDispatchCode,List.append_assoc,List.getElem?_append_right]
  have p1 : P[pre.length+1]? = some (.natBranch 60 8 finish (pre.length+2)) := by
    simp [P,schedulerEditDispatchCode,List.append_assoc,List.getElem?_append_right]
  change (arithmeticStep P)^[2] s = _
  simp [Function.iterate_succ_apply',arithmeticStep,hp,hl,p0,p1,empty]


private theorem schedulerEditDispatch_edit (pre post : List ArithmeticInstruction)
    (finish remove erase birth : ℕ) (s : ArithmeticState) (pc i : ℕ)
    (hp : s.pc = pre.length) (hl : s.halted = false) (more : 0 < s.nr 60)
    (cursor : s.nr 28 = physicalChildCell s (3*i+1)) (step : s.nr 12 = 2*2^s.nr 2)
    {e : Edge} (row : (readOutput (activeChildState s pc))[i]? = some e)
    (tag : e.id ≤ 2)
    (hasBirth : e.id = 2 → ∃ dims, (readOutput (activeChildState s pc))[i+1]? = some dims) :
    let P := pre ++ schedulerEditDispatchCode pre.length finish remove erase birth ++ post
    let ticks := 2 + (if e.id = 2 then 14 else 8) + (if e.id = 0 then 4 else if e.id = 1 then 6 else 10)
    let t := (arithmeticStep P)^[ticks] s
    t.pc = (if e.id = 0 then remove else if e.id = 1 then erase else birth) ∧ t.halted = false ∧
      t.nr 27 = e.u ∧ t.nr 15 = e.v ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      (e.id < 2 → t.nr 60 = s.nr 60-1 ∧ t.nr 28 = physicalChildCell s (3*(i+1)+1)) ∧
      (∀ dims, (readOutput (activeChildState s pc))[i+1]? = some dims → e.id = 2 →
        t.nr 10 = dims.id ∧ t.nr 11 = dims.u ∧ t.nr 60 = s.nr 60-2-dims.id-dims.u ∧
        t.nr 28 = physicalChildCell s (3*(i+2)+1)) := by
  let base := pre.length
  let front := pre ++ [.natConst 8 0,.natBranch 60 8 finish (base+2)]
  let tail := [.natConst 8 1,.natSub 60 60 8,.natConst 8 0,.natBranch 13 8 remove (base+20),
     .natConst 8 1,.natBranch 13 8 erase (base+22),.natSub 60 60 8,
     .natSub 60 60 10,.natSub 60 60 11,.jump birth] ++ post
  let P := pre ++ schedulerEditDispatchCode base finish remove erase birth ++ post
  let f := arithmeticStep P
  have frontLength : front.length = base+2 := by simp [front,base]
  have layout : P = front ++ contextEditHeaderCode.map (relocateBranch front.length) ++ tail := by
    simp [P,front,tail,frontLength,schedulerEditDispatchCode,List.append_assoc]
  let u : ArithmeticState := {s with pc := 0,nr := Function.update s.nr 8 0}
  have start : f^[2] s = shiftPC front.length u := by
    have g0 : P[base]? = some (.natConst 8 0) := by
      simp [P,base,schedulerEditDispatchCode,List.append_assoc,List.getElem?_append_right]
    have g1 : P[base+1]? = some (.natBranch 60 8 finish (base+2)) := by
      simp [P,base,schedulerEditDispatchCode,List.append_assoc,List.getElem?_append_right]
    simp [f,u,shiftPC,frontLength,Function.iterate_succ_apply',arithmeticStep,
      show s.pc = base from hp,hl,g0,g1,show ¬ s.nr 60 ≤ 0 by omega,base]
  have rowEq : readOutput (activeChildState u pc) = readOutput (activeChildState s pc) := rfl
  let k := if e.id = 2 then 14 else 8
  let v := (arithmeticStep contextEditHeaderCode)^[k] u
  have r := contextEditHeader_correct u pc i rfl hl cursor step
    (by simpa [rowEq] using row) tag (by simpa [rowEq] using hasBirth)
  obtain ⟨pos,live,tagReg,key,edge,nat,real,_,count,short,long⟩ := r
  have run := editDispatchImported_relocateBranch_liveRun front contextEditHeaderCode tail u k live
  rw [← layout] at run
  have tailFetch (j : ℕ) (hj : j < 10) :
      P[base+16+j]? = tail[j]? := by
    rw [layout,List.append_assoc,List.getElem?_append_right (by simp [frontLength] <;> omega)]
    rw [List.getElem?_append_right (by simp [frontLength,contextEditHeaderCode] <;> omega)]
    congr 1
    simp [frontLength,contextEditHeaderCode] <;> omega
  have g0 := tailFetch 0 (by decide); have g1 := tailFetch 1 (by decide)
  have g2 := tailFetch 2 (by decide); have g3 := tailFetch 3 (by decide)
  have g4 := tailFetch 4 (by decide); have g5 := tailFetch 5 (by decide)
  have g6 := tailFetch 6 (by decide); have g7 := tailFetch 7 (by decide)
  have g8 := tailFetch 8 (by decide); have g9 := tailFetch 9 (by decide)
  simp only [Nat.add_zero] at g0
  change v.pc = 14 at pos
  change v.halted = false at live
  change v.nr 13 = e.id at tagReg
  change v.nr 60 = s.nr 60 at count
  change v.nr 27 = e.u at key
  change v.nr 15 = e.v at edge
  change v.nm = s.nm at nat
  change v.rm = s.rm at real
  let time := if e.id = 0 then 4 else if e.id = 1 then 6 else 10
  have full : f^[2+k+time] s = f^[time] (shiftPC front.length v) := by
    rw [show 2+k+time = time+(k+2) by omega,Function.iterate_add_apply f time (k+2),
      Function.iterate_add_apply f k 2,start]
    exact congrArg (f^[time]) run
  dsimp only
  rw [show (arithmeticStep P)^[2+k+time] s = _ from full]
  interval_cases idTag : e.id
  · have done : v.nr 28 = physicalChildCell s (3*(i+1)+1) := by
      simpa [v,k,idTag,physicalChildCell,u] using short (by decide)
    simp [f,time,idTag,shiftPC,frontLength,pos,live,tagReg,count,key,edge,nat,real,u,
      Function.iterate_succ_apply',arithmeticStep,tail,g0,g1,g2,g3,Nat.add_assoc,done]
  · have done : v.nr 28 = physicalChildCell s (3*(i+1)+1) := by
      simpa [v,k,idTag,physicalChildCell,u] using short (by decide)
    simp [f,time,idTag,shiftPC,frontLength,pos,live,tagReg,count,key,edge,nat,real,u,
      Function.iterate_succ_apply',arithmeticStep,tail,g0,g1,g2,g3,g4,g5,Nat.add_assoc,done]
  · obtain ⟨dims,hDims⟩ := hasBirth rfl
    have payload : v.nr 10 = dims.id ∧ v.nr 11 = dims.u ∧
        v.nr 28 = physicalChildCell s (3*(i+2)+1) := by
      simpa [v,k,idTag,physicalChildCell,u] using long dims (by simpa [rowEq] using hDims) rfl
    simp [f,time,idTag,shiftPC,frontLength,pos,live,tagReg,count,key,edge,nat,real,u,rowEq,hDims,
      Function.iterate_succ_apply',arithmeticStep,tail,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,
      Nat.add_assoc,payload.1,payload.2.1,payload.2.2,Nat.sub_sub]


/-- Describe exactly the prefix read by the dispatcher for the first
edit in a valid frame. The remaining rows encode the remaining edits. -/
private theorem decodeEdits_frame_head {fuel : ℕ} {rows : Graph} {edit : PieceEdit} {rest : List PieceEdit}
    (decodes : decodeEdits (fuel+1) rows = some (edit::rest)) :
    ∃ tag suffix : Graph,
      rows = tag ++ suffix ∧ decodeEdits fuel suffix = some rest ∧
      match edit with
      | .remove key => ∃ row, tag = [row] ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, tag = [row] ∧ row.id = 1 ∧ row.u = key ∧ row.v = edgeId
      | .create key parents edges =>
          ∃ row dims payload,
            tag = row::dims::payload ∧ row.id = 2 ∧ row.u = key ∧
              payload.length = dims.id+dims.u ∧ parents = (payload.take dims.id).map Edge.id ∧
              edges = ((payload.drop dims.id).take dims.u).map (fun e => {e with weight := 1}) := by
  cases rows with
  | nil => simp [decodeEdits] at decodes
  | cons row rows =>
    cases idTag : row.id with
    | zero =>
      cases tail : decodeEdits fuel rows with
      | none => simp [decodeEdits,idTag,tail] at decodes
      | some edits =>
        simp [decodeEdits,idTag,tail] at decodes
        obtain ⟨rfl,rfl⟩ := decodes
        exact ⟨[row],rows,rfl,tail,row,rfl,idTag,rfl⟩
    | succ i =>
      cases i with
      | zero =>
        cases tail : decodeEdits fuel rows with
        | none => simp [decodeEdits,idTag,tail] at decodes
        | some edits =>
          simp [decodeEdits,idTag,tail] at decodes
          obtain ⟨rfl,rfl⟩ := decodes
          exact ⟨[row],rows,rfl,tail,row,rfl,idTag,rfl,rfl⟩
      | succ i =>
        cases i with
        | succ i => simp [decodeEdits,idTag] at decodes
        | zero =>
          cases rows with
          | nil => simp [decodeEdits,idTag] at decodes
          | cons dims records =>
            by_cases fits : dims.id+dims.u ≤ records.length
            · cases tail : decodeEdits fuel (records.drop (dims.id+dims.u)) with
              | none => simp [decodeEdits,idTag,fits,tail] at decodes
              | some edits =>
                simp [decodeEdits,idTag,fits,tail] at decodes
                obtain ⟨rfl,rfl⟩ := decodes
                let payload := records.take (dims.id+dims.u)
                refine ⟨row::dims::payload,records.drop (dims.id+dims.u),by simp [payload],tail,
                  row,dims,payload,rfl,idTag,rfl,?_,?_,?_⟩
                · simp [payload,Nat.min_eq_left fits]
                · simp [payload,List.take_take,Nat.min_eq_left (by omega : dims.id ≤ dims.id+dims.u)]
                · simp [payload,List.drop_take,List.take_take]
            · simp [decodeEdits,idTag,fits] at decodes


/-- A decoded edit gives the absolute positions of its header and next
record, regardless of how many records the earlier edits used. -/
private theorem decodeEdits_frame_at {fuel i : ℕ} {rows : Graph} {edit : PieceEdit}
    {rest : List PieceEdit} (decodes : decodeEdits (fuel+1) (rows.drop i) = some (edit::rest)) :
    decodeEdits fuel (rows.drop (i+pieceEditRecords edit)) = some rest ∧
      match edit with
      | .remove key => ∃ row, rows[i]? = some row ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, rows[i]? = some row ∧ row.id = 1 ∧
          row.u = key ∧ row.v = edgeId
      | .create key parents edges => ∃ row dims,
          rows[i]? = some row ∧ rows[i+1]? = some dims ∧ row.id = 2 ∧ row.u = key ∧
          dims.id = parents.length ∧ dims.u = edges.length := by
  obtain ⟨header,suffix,raw,tail,fields⟩ := decodeEdits_frame_head decodes
  have suffixAt (count : ℕ) (length : header.length = count) :
      rows.drop (i+count) = suffix := by
    rw [← length,← List.drop_drop,raw]
    simp
  cases edit with
  | remove key =>
    obtain ⟨row,rfl,tag,keyAt⟩ := fields
    refine ⟨?_,row,?_,tag,keyAt⟩
    · rwa [pieceEditRecords,suffixAt 1 rfl]
    · simpa only [List.getElem?_drop,Nat.add_zero,Nat.zero_add] using
        (show (rows.drop i)[0]? = some row by rw [raw]; rfl)
  | eraseEdge key edgeId =>
    obtain ⟨row,rfl,tag,keyAt,idAt⟩ := fields
    refine ⟨?_,row,?_,tag,keyAt,idAt⟩
    · rwa [pieceEditRecords,suffixAt 1 rfl]
    · simpa only [List.getElem?_drop,Nat.add_zero,Nat.zero_add] using
        (show (rows.drop i)[0]? = some row by rw [raw]; rfl)
  | create key parents edges =>
    obtain ⟨row,dims,payload,rfl,tag,keyAt,size,parentRows,edgeRows⟩ := fields
    have labelCount : parents.length = dims.id := by
      rw [parentRows,List.length_map,List.length_take,size,Nat.min_eq_left (by omega)]
    have edgeCount : edges.length = dims.u := by
      rw [edgeRows,List.length_map,List.length_take,List.length_drop,size]
      simp
    refine ⟨?_,row,dims,?_,?_,tag,keyAt,labelCount.symm,edgeCount.symm⟩
    · rw [pieceEditRecords,labelCount,edgeCount,suffixAt _ (by simp [size]; omega)]
      exact tail
    · simpa only [List.getElem?_drop,Nat.add_zero,Nat.zero_add] using
        (show (rows.drop i)[0]? = some row by rw [raw]; rfl)
    · simpa only [List.getElem?_drop,Nat.add_comm] using
        (show (rows.drop i)[1]? = some dims by rw [raw]; rfl)


private theorem childDeletionCode_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (separate : s.nr 17 + s.nr 21 ≤ s.nr 19) (room : s.nr 19+2 ≤ s.nr 56) :
    let t := (arithmeticStep childDeletionCode)^[6] s
    ChildInputArrays t n m η G ([1,s.nr 15],[]) ∧ t.pc = 6 ∧ t.halted = false ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i, i < s.nr 19 ∨ s.nr 19+2 ≤ i → t.nm i = s.nm i) ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 23 → j ≠ 24 → t.nr j = s.nr j) := by
  let t := (arithmeticStep childDeletionCode)^[6] s
  have mem : t.nm = Function.update (Function.update s.nm (s.nr 19) 1) (s.nr 19+1) (s.nr 15) := by
    simp [t,childDeletionCode,Function.iterate_succ_apply',arithmeticStep,hp,hl]
  have ctl (j : ℕ) (h₁ : j ≠ 8) (h₂ : j ≠ 9) (h₃ : j ≠ 23) (h₄ : j ≠ 24) : t.nr j = s.nr j := by
    simp [t,childDeletionCode,Function.iterate_succ_apply',arithmeticStep,hp,hl,h₁,h₂,h₃,h₄]
  have intact (i : ℕ) (hi : i < s.nr 19 ∨ s.nr 19+2 ≤ i) : t.nm i = s.nm i := by
    rw [mem]; simp (disch := omega) only [Function.update_of_ne]
  have facts : t.pc = 6 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 23 = 2 ∧ t.nr 24 = 0 := by
    simp [t,childDeletionCode,Function.iterate_succ_apply',arithmeticStep,hp,hl]
  obtain ⟨pos,live,rm,rr,ln,lr⟩ := facts
  change ChildInputArrays t n m η G ([1,s.nr 15],[]) ∧ _
  refine ⟨⟨?_,?_,?_,?_,?_⟩,pos,live,rm,rr,intact,ctl⟩
  · rw [ctl 17 (by decide) (by decide) (by decide) (by decide),ctl 21 (by decide) (by decide) (by decide) (by decide)]
    refine ⟨a.initN.length_eq,fun i hi => (intact _ (Or.inl ?_)).trans (a.initN.cells i hi)⟩
    have len := a.initN.length_eq
    omega
  · simpa only [rm,ctl 18 (by decide) (by decide) (by decide) (by decide),
      ctl 22 (by decide) (by decide) (by decide) (by decide)] using a.initR
  · refine ⟨ln,?_⟩
    intro i hi
    change i < 2 at hi
    rw [ctl 19 (by decide) (by decide) (by decide) (by decide),mem]
    interval_cases i <;> simp
  · exact ⟨lr,by intro i hi; simp at hi⟩
  · intro j hj hk
    interval_cases j <;> simp (disch := decide) only [ctl,ln,lr,Nat.reduceAdd,Nat.add_zero]
    all_goals first | exact room | exact a.reserved _ (by decide) (by decide) |
      exact (Nat.le_add_right _ _).trans (a.reserved 20 (by decide) (by decide))

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (s : ArithmeticState) (pc i : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (cursor : s.nr 28 = physicalChildCell s (3*i+1)) (step : s.nr 12 = 2*2^s.nr 2)
    {e : Edge} (row : (readOutput (activeChildState s pc))[i]? = some e)
    (tag : e.id ≤ 2)
    (birth : e.id = 2 → ∃ dims, (readOutput (activeChildState s pc))[i+1]? = some dims),
    let t := (arithmeticStep contextEditHeaderCode)^[if e.id = 2 then 14 else 8] s
    t.pc = 14 ∧ t.halted = false ∧ t.nr 13 = e.id ∧ t.nr 27 = e.u ∧ t.nr 15 = e.v ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 60 = s.nr 60 ∧
      (e.id < 2 → t.nr 28 = physicalChildCell s (3*(i+1)+1)) ∧
      (∀ dims, (readOutput (activeChildState s pc))[i+1]? = some dims → e.id = 2 →
        t.nr 10 = dims.id ∧ t.nr 11 = dims.u ∧ t.nr 28 = physicalChildCell s (3*(i+2)+1))) ∧
  (∀ (s : ArithmeticState) (pc : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false),
    let ticks := 4*s.nr 2+6
    let t := (arithmeticStep contextFrameStartCode)^[2*ticks+8] s
    t.pc = 26 ∧ t.halted = false ∧ t.nr 60 = (readOutput (activeChildState s pc)).length ∧
      t.nr 28 = physicalChildCell s 1 ∧ t.nr 12 = 2*2^s.nr 2 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.nr j = s.nr j)) ∧
  (∀ (base finish remove erase birth : ℕ)
    (s : ArithmeticState) (ticks j : ℕ) (safe : j ∉ ([8,10,11,13,15,27,28,60] : List ℕ)),
    let t := (arithmeticStep (List.replicate base .halt ++ schedulerEditDispatchCode base finish remove erase birth))^[ticks] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j) ∧
  (∀ (pre post : List ArithmeticInstruction)
    (finish remove erase birth : ℕ) (s : ArithmeticState)
    (hp : s.pc = pre.length) (hl : s.halted = false) (empty : s.nr 60 = 0),
    let P := pre ++ schedulerEditDispatchCode pre.length finish remove erase birth ++ post
    (arithmeticStep P)^[2] s = {s with pc := finish,nr := Function.update s.nr 8 0}) ∧
  (∀ (pre post : List ArithmeticInstruction)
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
        t.nr 28 = physicalChildCell s (3*(i+2)+1))) ∧
  (∀ {fuel : ℕ} {rows : Graph} {edit : PieceEdit} {rest : List PieceEdit}
    (decodes : decodeEdits (fuel+1) rows = some (edit::rest)),
    ∃ tag suffix : Graph,
      rows = tag ++ suffix ∧ decodeEdits fuel suffix = some rest ∧
      match edit with
      | .remove key => ∃ row, tag = [row] ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, tag = [row] ∧ row.id = 1 ∧ row.u = key ∧ row.v = edgeId
      | .create key parents edges =>
          ∃ row dims payload,
            tag = row::dims::payload ∧ row.id = 2 ∧ row.u = key ∧
              payload.length = dims.id+dims.u ∧ parents = (payload.take dims.id).map Edge.id ∧
              edges = ((payload.drop dims.id).take dims.u).map (fun e => {e with weight := 1})) ∧
  (∀ {fuel i : ℕ} {rows : Graph} {edit : PieceEdit}
    {rest : List PieceEdit} (decodes : decodeEdits (fuel+1) (rows.drop i) = some (edit::rest)),
    decodeEdits fuel (rows.drop (i+pieceEditRecords edit)) = some rest ∧
      match edit with
      | .remove key => ∃ row, rows[i]? = some row ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, rows[i]? = some row ∧ row.id = 1 ∧
          row.u = key ∧ row.v = edgeId
      | .create key parents edges => ∃ row dims,
          rows[i]? = some row ∧ rows[i+1]? = some dims ∧ row.id = 2 ∧ row.u = key ∧
          dims.id = parents.length ∧ dims.u = edges.length) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (separate : s.nr 17 + s.nr 21 ≤ s.nr 19) (room : s.nr 19+2 ≤ s.nr 56),
    let t := (arithmeticStep childDeletionCode)^[6] s
    ChildInputArrays t n m η G ([1,s.nr 15],[]) ∧ t.pc = 6 ∧ t.halted = false ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i, i < s.nr 19 ∨ s.nr 19+2 ≤ i → t.nm i = s.nm i) ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 23 → j ≠ 24 → t.nr j = s.nr j)) :=
  ⟨@contextEditHeader_correct,
    @contextFrameStart_correct,
    @schedulerEditDispatch_preserves,
    @schedulerEditDispatch_empty,
    @schedulerEditDispatch_edit,
    @decodeEdits_frame_head,
    @decodeEdits_frame_at,
    @childDeletionCode_correct⟩

#print axioms solution
