-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_arena_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T22:01:21.022913+00:00
-- url     : https://prove2.me/submissions/93dc0da3-d04f-4b65-b63c-ea2911614ad8

import Definitions.hex_4b.hex_7f.Def_AdaptiveRefresh_Main_Reduction_SchedulerArena
import Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private scalePrefix arenaTail from Definitions.hex_4b.hex_7f.Def_AdaptiveRefresh_Main_Reduction_SchedulerArena

namespace AdaptiveRefresh.Main.Reduction

theorem imported_contextAddressCode_correct : (∀ (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.1

theorem imported_contextAddressCode_registers : (∀ (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg),
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.1

theorem imported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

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

theorem schedulerArena_high_registers (d ticks j : ℕ) (s : ArithmeticState) (high : 63 ≤ j) :
    let t := (arithmeticStep (schedulerArenaCode d))^[ticks] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j := by
  have natRelocate (base : ℕ) (op : ArithmeticInstruction) :
      naturalDestination (relocateBranch base op) = naturalDestination op := by cases op <;> rfl
  have realRelocate (base : ℕ) (op : ArithmeticInstruction) :
      realDestination (relocateBranch base op) = realDestination op := by cases op <;> rfl
  have copied : ∀ op ∈ List.replicate d (.natAdd 2 2 60 : ArithmeticInstruction),
      naturalDestination op ≠ some j ∧ realDestination op ≠ some j := by
    intro op mem
    have eq : op = .natAdd 2 2 60 := (List.mem_replicate.mp mem).2
    subst op
    simp [naturalDestination,realDestination] <;> omega
  have first : ∀ op ∈ scalePrefix d, naturalDestination op ≠ some j ∧ realDestination op ≠ some j := by
    simp only [scalePrefix,List.forall_mem_append]
    exact ⟨⟨by simp [naturalDestination,realDestination] <;> omega,copied⟩,
      by simp [naturalDestination,realDestination] <;> omega⟩
  have middle : ∀ op ∈ contextAddressCode.map (relocateBranch (scalePrefix d).length),
      naturalDestination op ≠ some j ∧ realDestination op ≠ some j := by
    have kernel : ∀ op ∈ contextAddressCode, naturalDestination op ≠ some j ∧ realDestination op ≠ some j := by
      simp [contextAddressCode,naturalDestination,realDestination] <;> omega
    intro op mem
    obtain ⟨ins,present,rfl⟩ := List.mem_map.mp mem
    simpa only [natRelocate,realRelocate] using kernel ins present
  have final : ∀ op ∈ arenaTail, naturalDestination op ≠ some j ∧ realDestination op ≠ some j := by
    simp [arenaTail,naturalDestination,realDestination] <;> omega
  have destinations : ∀ op ∈ schedulerArenaCode d,
      naturalDestination op ≠ some j ∧ realDestination op ≠ some j := by
    simp only [schedulerArenaCode,List.forall_mem_append]
    exact ⟨⟨first,middle⟩,final⟩
  exact arithmeticRun_preserves_register ticks (fun op h => (destinations op h).1)
    (fun op h => (destinations op h).2)

private theorem scale_adds (pre tail : List ArithmeticInstruction) (n : ℕ) (s : ArithmeticState)
    (hp : s.pc = pre.length) (hl : s.halted = false) :
    let p := pre ++ List.replicate n (.natAdd 2 2 60) ++ tail
    (arithmeticStep p)^[n] s =
      {s with pc := pre.length+n,nr := Function.update s.nr 2 (s.nr 2+n*s.nr 60)} := by
  induction n generalizing pre s with
  | zero => simp [← hp]
  | succ n ih =>
    let ins := ArithmeticInstruction.natAdd 2 2 60
    let next := pre ++ [ins]
    let p := next ++ List.replicate n ins ++ tail
    have one : arithmeticStep p s =
        {s with pc := pre.length+1,nr := Function.update s.nr 2 (s.nr 2+s.nr 60)} := by
      simp [p,next,ins,arithmeticStep,hp,hl,List.append_assoc,List.getElem?_append_right]
    have shape : pre ++ List.replicate (n+1) ins ++ tail = p := by
      simp [p,next,List.replicate_succ,List.append_assoc]
    dsimp only
    rw [shape,Function.iterate_succ_apply,one]
    rw [ih next ({s with pc := pre.length+1,nr := Function.update s.nr 2 (s.nr 2+s.nr 60)})
      (by simp [next]) hl]
    simp [next,Nat.succ_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

set_option maxHeartbeats 1500000 in
theorem schedulerArenaCode_correct (d : ℕ) (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let bits := (d+1)*s.nr 2
    let stride := 2^bits
    let t := (arithmeticStep (schedulerArenaCode d))^[d+4+(4*bits+6)+8] s
    t.pc = (schedulerArenaCode d).length ∧ t.halted = false ∧
      t.nr 1 = 1 ∧ t.nr 2 = bits ∧ t.nr 59 = 2 ∧ t.nr 57 = 8*stride ∧
      t.nr 58 = 18*stride ∧ t.nr 56 = 32*stride ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr := by
  let pre := scalePrefix d
  let p := schedulerArenaCode d
  let f := arithmeticStep p
  let bits := (d+1)*s.nr 2
  let start : ArithmeticState := {s with
    pc := 2
    nr := Function.update (Function.update s.nr 0 0) 60 (s.nr 2)}
  let afterAdds : ArithmeticState := {start with pc := 2+d,nr := Function.update start.nr 2 bits}
  let ready : ArithmeticState := {afterAdds with pc := 0,nr := Function.update (Function.update afterAdds.nr 0 1) 1 0}
  have first : f^[2] s = start := by
    simp [f,p,schedulerArenaCode,scalePrefix,Function.iterate_succ_apply',arithmeticStep,hp,hl,start]
  have adds : f^[d] start = afterAdds := by
    have run := scale_adds [.natConst 0 0,.natAdd 60 2 0]
      ([.natConst 0 1,.natConst 1 0] ++ contextAddressCode.map (relocateBranch pre.length) ++ arenaTail) d start rfl hl
    simpa [f,p,schedulerArenaCode,scalePrefix,List.append_assoc,start,afterAdds,pre,bits,Nat.succ_mul,
      Nat.add_comm] using run
  have len : pre.length = 4+d := by simp [pre,scalePrefix]; omega
  have last : f^[2] afterAdds = shiftPC pre.length ready := by
    have get (j : Fin 2) : p[2+d+j.val]? = ([.natConst 0 1,.natConst 1 0] : List ArithmeticInstruction)[j.val]? := by
      fin_cases j <;> simp [p,schedulerArenaCode,scalePrefix,List.append_assoc,List.getElem?_append_right,
        List.getElem?_replicate,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    have g0 := get 0
    have g1 := get 1
    change p[2+d+0]? = some (.natConst 0 1) at g0
    change p[2+d+1]? = some (.natConst 1 0) at g1
    simp only [Nat.add_zero] at g0
    simp [f,Function.iterate_succ_apply',arithmeticStep,afterAdds,start,hl,g0,g1,shiftPC,ready,len]
    omega
  let ticks := 4*bits+6
  let u := (arithmeticStep contextAddressCode)^[ticks] ready
  have nr2 : ready.nr 2 = bits := by simp [ready,afterAdds]
  have core := imported_contextAddressCode_correct [] ready rfl hl
  simp only [List.append_nil,nr2,show ready.nr 0 = 1 by simp [ready],
    show ready.nr 1 = 0 by simp [ready],contextAddress,Nat.one_mul,Nat.add_zero] at core
  obtain ⟨pc,live,addr,nat,real,_,rr⟩ := core
  have keep : u.nr 2 = bits := (imported_contextAddressCode_registers ready ticks 2 (by decide)).1.trans nr2
  have relocate := imported_relocateBranch_liveRun pre contextAddressCode arenaTail ready ticks live
  have full : f^[(ticks+(2+(d+2)))] s = shiftPC pre.length u := by
    rw [Function.iterate_add_apply f ticks (2+(d+2)),Function.iterate_add_apply f 2 (d+2),
      Function.iterate_add_apply f d 2,first,adds,last]
    exact relocate
  change u.pc = 9 at pc
  change u.halted = false at live
  change u.nr 4 = _ at addr
  have endpc : (shiftPC pre.length u).pc = (pre ++ contextAddressCode.map (relocateBranch pre.length)).length := by
    simp [shiftPC,pc,contextAddressCode]
  let headCode := pre ++ contextAddressCode.map (relocateBranch pre.length)
  let v := {u with pc := 0}
  let z := (arithmeticStep arenaTail)^[8] v
  have finish : z.pc = 8 ∧ z.halted = false ∧ z.nr 1 = 1 ∧ z.nr 2 = bits ∧ z.nr 59 = 2 ∧
      z.nr 57 = 8*2^bits ∧ z.nr 58 = 18*2^bits ∧ z.nr 56 = 32*2^bits ∧
      z.nm = s.nm ∧ z.rm = s.rm ∧ z.rr = s.rr := by
    change u.nm = s.nm at nat
    change u.rm = s.rm at real
    change u.rr = s.rr at rr
    simp [z,v,arenaTail,Function.iterate_succ_apply',arithmeticStep,live,addr,keep,nat,real,rr] <;> ring_nf <;> simp
  have finalRun := imported_relocateBranch_liveRun headCode arenaTail [] v 8 finish.2.1
  have startFinal : shiftPC headCode.length v = shiftPC pre.length u := by
    simp [headCode,shiftPC,v,pc,contextAddressCode]
  change (arithmeticStep (headCode ++ arenaTail.map (relocateBranch headCode.length) ++ []))^[8]
    (shiftPC headCode.length v) = shiftPC headCode.length z at finalRun
  rw [startFinal, List.append_nil,show arenaTail.map (relocateBranch headCode.length) = arenaTail from rfl] at finalRun
  change (arithmeticStep (schedulerArenaCode d))^[8] (shiftPC pre.length u) = shiftPC headCode.length z at finalRun
  dsimp only
  rw [show d+4+(4*((d+1)*s.nr 2)+6)+8 = 8+(ticks+(2+(d+2))) by dsimp [ticks,bits]; omega,
    Function.iterate_add_apply,full,finalRun]
  refine ⟨?_,finish.2⟩
  change headCode.length + z.pc = (headCode ++ arenaTail).length
  simp [finish.1,arenaTail]

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (d ticks j : ℕ) (s : ArithmeticState) (high : 63 ≤ j),
    let t := (arithmeticStep (schedulerArenaCode d))^[ticks] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j) ∧
  (∀ (d : ℕ) (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let bits := (d+1)*s.nr 2
    let stride := 2^bits
    let t := (arithmeticStep (schedulerArenaCode d))^[d+4+(4*bits+6)+8] s
    t.pc = (schedulerArenaCode d).length ∧ t.halted = false ∧
      t.nr 1 = 1 ∧ t.nr 2 = bits ∧ t.nr 59 = 2 ∧ t.nr 57 = 8*stride ∧
      t.nr 58 = 18*stride ∧ t.nr 56 = 32*stride ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr) :=
  ⟨@schedulerArena_high_registers,
    @schedulerArenaCode_correct⟩

#print axioms solution
