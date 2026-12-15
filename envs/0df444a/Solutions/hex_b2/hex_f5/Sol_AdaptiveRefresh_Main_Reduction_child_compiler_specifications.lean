-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.child_compiler_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T21:04:11.391068+00:00
-- url     : https://prove2.me/submissions/bbcc796b-ba3d-4d82-b12f-fc671540d6e1

import Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

namespace AdaptiveRefresh.Main.Reduction

theorem blocks_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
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

theorem virtualReadCode_correct (realField : Bool) (base len dst address : ℕ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let i := s.nr (childReg address)
    let inside := i < s.nr len
    let f := (arithmeticStep (virtualReadCode realField 0 base len dst address))^[if inside then 4 else 2] s
    f.pc = 5 ∧ f.halted = false ∧ f.nm = s.nm ∧ f.rm = s.rm ∧
      (if realField then f.rr (childReg dst) = (if inside then s.rm (s.nr base + i) else 0)
       else f.nr (childReg dst) = (if inside then s.nm (s.nr base + i) else 0)) := by
  dsimp only
  by_cases h : s.nr (childReg address) < s.nr len
  · have h' := not_le.mpr h
    cases realField <;> simp [h,h',virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh]
  · have h' := le_of_not_gt h
    cases realField <;> simp [h,h',virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh]

private theorem virtualReadCode_registers (field : Bool) (base len dst address : ℕ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let cost := if s.nr (childReg address) < s.nr len then 4 else 2
    let u := (arithmeticStep (virtualReadCode field 0 base len dst address))^[cost] s
    (∀ j < 64, j ≠ 31 → u.nr j = s.nr j) ∧ (∀ j < 64, u.rr j = s.rr j) := by
  have hbranch : s.nr len ≤ s.nr (childReg address) ↔ ¬s.nr (childReg address) < s.nr len := by omega
  constructor
  · intro j hj h31
    have hj' : j ≠ childReg dst := by unfold childReg; omega
    by_cases hi : s.nr (childReg address) < s.nr len <;> cases field <;>
      simp [hi,hbranch,virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh,
        Function.update_of_ne h31,Function.update_of_ne hj']
  · intro j hj
    have hj' : j ≠ childReg dst := by unfold childReg; omega
    by_cases hi : s.nr (childReg address) < s.nr len <;> cases field <;>
      simp [hi,hbranch,virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh,
        Function.update_of_ne hj']

theorem virtualReadCode_simulates (field : Bool) (base len dst address pc : ℕ)
    (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false) :
    let i := s.nr (childReg address)
    let valid := i < s.nr len
    let u := (arithmeticStep (virtualReadCode field 0 base len dst address))^[if valid then 4 else 2] s
    let q := virtualState s (pc+1)
    virtualState u (pc+1) =
      if field then {q with rr := Function.update q.rr dst (if valid then s.rm (s.nr base+i) else 0)}
      else {q with nr := Function.update q.nr dst (if valid then s.nm (s.nr base+i) else 0)} := by
  have h16 (r : ℕ) : (16 : ℕ) ≠ 64+r := by omega
  have h31 (r : ℕ) : 64+r ≠ 31 := by omega
  dsimp only
  by_cases hin : s.nr (childReg address) < s.nr len <;>
    have hbranch : (s.nr len ≤ s.nr (childReg address)) ↔ ¬s.nr (childReg address) < s.nr len := by omega
  all_goals
    unfold childReg at hin hbranch
    cases field <;>
      simp [virtualReadCode, virtualState, hin, hbranch, Function.iterate_succ_apply',
        arithmeticStep, hp, hh, Function.update_apply, childReg, h16, h31] <;>
      funext i <;> simp [Function.update_apply]

theorem virtualReadCode_relocate (field : Bool) (start base len dst address : ℕ) :
    (virtualReadCode field 0 base len dst address).map (relocateBranch start) =
      virtualReadCode field start base len dst address := by
  cases field <;> rfl

theorem embeddedVirtualRead_simulates (leading trailing : OnlineProgram) (field : Bool)
    (base len dst address pc : ℕ) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = leading.length) (hh : s.machine.halted = false) (hd : s.done = false) :
    let i := s.machine.nr (childReg address)
    let inside := i < s.machine.nr len
    let cost := if inside then 4 else 2
    let u := (onlineStep (leading ++ (virtualReadCode field leading.length base len dst address).map .core ++ trailing)
      n m b T ε G dec S ω)^[cost] s
    let q := virtualState s.machine (pc+1)
    u.machine.pc = leading.length+5 ∧ u.work = s.work+cost ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.history = s.history ∧
    u.G = s.G ∧ u.message = s.message ∧ u.outputs = s.outputs ∧ u.done = false ∧
    (virtualState u.machine (pc+1) =
      if field then
        {q with
          rr := Function.update q.rr dst (if inside then s.machine.rm (s.machine.nr base+i) else 0)}
      else
        {q with
          nr := Function.update q.nr dst (if inside then s.machine.nm (s.machine.nr base+i) else 0)}) ∧
    (∀ j < 64, j ≠ 31 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j < 64, u.machine.rr j = s.machine.rr j) := by
  let ops := virtualReadCode field 0 base len dst address
  let cost := if s.machine.nr (childReg address) < s.machine.nr len then 4 else 2
  let localState := {s with machine := {s.machine with pc := 0}}
  let localResult := (arithmeticStep ops)^[cost] localState.machine
  obtain ⟨hpc,hl,hn,hr,_⟩ := virtualReadCode_correct field base len dst address localState.machine rfl hh
  obtain ⟨hnr,hrr⟩ := virtualReadCode_registers field base len dst address localState.machine rfl hh
  have hsim := virtualReadCode_simulates field base len dst address pc localState.machine rfl hh
  have run := blocks_embedCoreBlock_liveRun leading ops trailing n m b T ε G dec S ω localState cost hd hl
  have hembed : embedCoreBlock leading ops trailing =
      leading ++ (virtualReadCode field leading.length base len dst address).map .core ++ trailing := by
    unfold embedCoreBlock
    change leading ++ ops.map (fun op => .core (relocateBranch leading.length op)) ++ trailing = _
    rw [← virtualReadCode_relocate, List.map_map]
    all_goals rfl
  rw [hembed] at run
  change _^[cost] {s with machine := {s.machine with pc := leading.length+0}} =
    {s with
      machine := {localResult with pc := leading.length+localResult.pc}
      work := s.work+cost} at run
  have hstart : {s with machine := {s.machine with pc := leading.length+0}} = s := by
    rw [Nat.add_zero, ← hp]
  rw [hstart] at run
  dsimp only
  rw [run]
  refine ⟨?_,rfl,hn,hr,rfl,rfl,rfl,rfl,hd,hsim,hnr,hrr⟩
  change leading.length+localResult.pc = leading.length+5
  rw [hpc]

private theorem arithmeticRegister_frame (program : List ArithmeticInstruction) (field : Bool)
    (reg : ℕ) (h : ∀ op ∈ program, writtenRegister op ≠ some (field,reg))
    (s : ArithmeticState) (ticks : ℕ) :
    let u := (arithmeticStep program)^[ticks] s
    if field then u.rr reg = s.rr reg else u.nr reg = s.nr reg := by
  have hStep (a : ArithmeticState) :
      if field then (arithmeticStep program a).rr reg = a.rr reg
      else (arithmeticStep program a).nr reg = a.nr reg := by
    by_cases hh : a.halted = true
    · cases field <;> simp [arithmeticStep,hh]
    have hh' : a.halted = false := Bool.eq_false_iff.mpr hh
    cases hp : program[a.pc]? with
    | none => cases field <;> simp [arithmeticStep,hh',hp]
    | some op =>
      have hOp := h op (List.mem_of_getElem? hp)
      cases field <;> cases op <;>
        simp [writtenRegister,arithmeticStep,hh',hp,Function.update_apply] at hOp ⊢ <;>
        intro he <;> exact (hOp he.symm).elim
  induction ticks with
  | zero => cases field <;> rfl
  | succ ticks ih =>
    have hNext := hStep ((arithmeticStep program)^[ticks] s)
    cases field <;>
      simp only [Bool.false_eq_true,if_false,if_true,Function.iterate_succ_apply'] at hNext ih ⊢ <;>
      exact hNext.trans ih

theorem onlineStep_uniform_fetch (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (dst : ℕ)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h : P[s.machine.pc]? = some (.uniform dst)) :
    let x := ω s.history.2.2.length
    onlineStep P n m b T ε G d S ω s = {s with
      machine := {s.machine with
        pc := s.machine.pc+1
        rr := Function.update s.machine.rr dst x}
      work := s.work+1
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])} := by
  simp [onlineStep, hd, hh, h]

theorem onlineStep_core_fetch (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)) :
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1} := by
  simp [onlineStep, onlineCoreCode, hd, hh, hf]
  congr 1

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (realField : Bool) (base len dst address : ℕ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let i := s.nr (childReg address)
    let inside := i < s.nr len
    let f := (arithmeticStep (virtualReadCode realField 0 base len dst address))^[if inside then 4 else 2] s
    f.pc = 5 ∧ f.halted = false ∧ f.nm = s.nm ∧ f.rm = s.rm ∧
      (if realField then f.rr (childReg dst) = (if inside then s.rm (s.nr base + i) else 0)
       else f.nr (childReg dst) = (if inside then s.nm (s.nr base + i) else 0))) ∧
  (∀ (field : Bool) (base len dst address pc : ℕ)
    (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false),
    let i := s.nr (childReg address)
    let valid := i < s.nr len
    let u := (arithmeticStep (virtualReadCode field 0 base len dst address))^[if valid then 4 else 2] s
    let q := virtualState s (pc+1)
    virtualState u (pc+1) =
      if field then {q with rr := Function.update q.rr dst (if valid then s.rm (s.nr base+i) else 0)}
      else {q with nr := Function.update q.nr dst (if valid then s.nm (s.nr base+i) else 0)}) ∧
  (∀ (field : Bool) (start base len dst address : ℕ),
    (virtualReadCode field 0 base len dst address).map (relocateBranch start) =
      virtualReadCode field start base len dst address) ∧
  (∀ (leading trailing : OnlineProgram) (field : Bool)
    (base len dst address pc : ℕ) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = leading.length) (hh : s.machine.halted = false) (hd : s.done = false),
    let i := s.machine.nr (childReg address)
    let inside := i < s.machine.nr len
    let cost := if inside then 4 else 2
    let u := (onlineStep (leading ++ (virtualReadCode field leading.length base len dst address).map .core ++ trailing)
      n m b T ε G dec S ω)^[cost] s
    let q := virtualState s.machine (pc+1)
    u.machine.pc = leading.length+5 ∧ u.work = s.work+cost ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.history = s.history ∧
    u.G = s.G ∧ u.message = s.message ∧ u.outputs = s.outputs ∧ u.done = false ∧
    (virtualState u.machine (pc+1) =
      if field then
        {q with
          rr := Function.update q.rr dst (if inside then s.machine.rm (s.machine.nr base+i) else 0)}
      else
        {q with
          nr := Function.update q.nr dst (if inside then s.machine.nm (s.machine.nr base+i) else 0)}) ∧
    (∀ j < 64, j ≠ 31 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j < 64, u.machine.rr j = s.machine.rr j)) ∧
  (∀ (program : List ArithmeticInstruction) (field : Bool)
    (reg : ℕ) (h : ∀ op ∈ program, writtenRegister op ≠ some (field,reg))
    (s : ArithmeticState) (ticks : ℕ),
    let u := (arithmeticStep program)^[ticks] s
    if field then u.rr reg = s.rr reg else u.nr reg = s.nr reg) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (dst : ℕ)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h : P[s.machine.pc]? = some (.uniform dst)),
    let x := ω s.history.2.2.length
    onlineStep P n m b T ε G d S ω s = {s with
      machine := {s.machine with
        pc := s.machine.pc+1
        rr := Function.update s.machine.rr dst x}
      work := s.work+1
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])}) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  ⟨@virtualReadCode_correct,
    @virtualReadCode_simulates,
    @virtualReadCode_relocate,
    @embeddedVirtualRead_simulates,
    @arithmeticRegister_frame,
    @onlineStep_uniform_fetch,
    @onlineStep_core_fetch⟩

#print axioms solution
