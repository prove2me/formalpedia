-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_decomposer_input_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T00:00:25.107543+00:00
-- url     : https://prove2.me/submissions/7d316be8-99b4-4b4d-af9a-9458e09e6102

import Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Theorems.hex_d3.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_metadata_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private decomposerDimensions writeUnitWeights from Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

namespace AdaptiveRefresh.Main.Reduction

private theorem exactOutputHead_eq (i : ℕ) : exactOutputHead i = 3 * i + 1 := by
  unfold exactOutputHead
  omega

private def inputEdgeField (n m : ℕ) (G : Graph) (i field : ℕ) : ℕ :=
  ((initialNatInput n m G)[exactOutputHead i + 2 + field]?).getD 0

private theorem edge_field_cells (G : Graph) (i : ℕ) :
    let cells := G.flatMap (fun e => [e.id, e.u, e.v])
    cells[3*i]? = G[i]?.map Edge.id ∧
      cells[3*i+1]? = G[i]?.map Edge.u ∧
      cells[3*i+2]? = G[i]?.map Edge.v := by
  induction G generalizing i with
  | nil => simp
  | cons e es ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h0 : 3*(i+1) = (3*i).succ.succ.succ := by omega
      have h1 : 3*(i+1)+1 = (3*i+1).succ.succ.succ := by omega
      have h2 : 3*(i+1)+2 = (3*i+2).succ.succ.succ := by omega
      simpa [h0,h1,h2] using ih i

private theorem exactInputEdgeFields (n m : ℕ) (G : Graph) (i : Fin G.length) :
    inputEdgeField n m G i.val 0 = G[i].id ∧
    inputEdgeField n m G i.val 1 = G[i].u ∧
    inputEdgeField n m G i.val 2 = G[i].v := by
  obtain ⟨h0,h1,h2⟩ := edge_field_cells G i.val
  have ha₀ : exactOutputHead i.val + 2 + 0 = (3*i.val).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₁ : exactOutputHead i.val + 2 + 1 = (3*i.val+1).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₂ : exactOutputHead i.val + 2 + 2 = (3*i.val+2).succ.succ.succ := by simp [exactOutputHead_eq]
  simp [inputEdgeField, initialNatInput, ha₀, ha₁, ha₂, h0,h1,h2,
    List.getElem?_eq_getElem i.isLt]

private theorem weighted_input_fields (n m : ℕ) (ε : ℝ) (G : Graph) (i : Fin G.length) :
    let ns := initialNatInput n m G
    let rs := initialRealInput ε G
    ns[3*i.val+3]?.getD 0 = G[i].id ∧ ns[3*i.val+4]?.getD 0 = G[i].u ∧
    ns[3*i.val+5]?.getD 0 = G[i].v ∧ rs[i.val+1]?.getD 0 = G[i].weight := by
  obtain ⟨hid,hu,hv⟩ := exactInputEdgeFields n m G i
  simp only [inputEdgeField, exactOutputHead_eq] at hid hu hv
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero, Nat.add_assoc] using hid
  · simpa only [Nat.add_assoc] using hu
  · simpa only [Nat.add_assoc] using hv
  · simp [initialRealInput]

private theorem decompInput_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

private theorem decompInput_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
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

private theorem decompInput_childBirthArrays : (∀ (s : ArithmeticState) (n m : ℕ) (η : ℝ) (G : Graph)
    (hnLen : s.nr 21 = 3*G.length+3) (hrLen : s.nr 22 = G.length+1)
    (hn : s.nm (s.nr 17) = n) (hm : s.nm (s.nr 17+1) = m)
    (hg : s.nm (s.nr 17+2) = G.length) (hη : s.rm (s.nr 18) = η)
    (rows : ∀ j : Fin G.length,
      s.nm (s.nr 17+(3*j.val+3)) = G[j].id ∧
      s.nm (s.nr 17+(3*j.val+4)) = G[j].u ∧
      s.nm (s.nr 17+(3*j.val+5)) = G[j].v ∧ s.rm (s.nr 18+(j.val+1)) = G[j].weight)
    (emptyN : s.nr 23 = 0) (emptyR : s.nr 24 = 0)
    (space : ∀ j, 17 ≤ j → j ≤ 20 → s.nr j + s.nr (j+4) ≤ s.nr 56),
    ChildInputArrays s n m η G ([],[])) :=
  scheduler_child_input_specifications.{0, 0}.2.2.2.2.2.2.2.2.2.1

private theorem decompInput_allocateChildInputCode_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let a := s.nr 58
    let L := s.nr 10
    let E := s.nr 11
    let t := (arithmeticStep allocateChildInputCode)^[20] s
    t.pc = 20 ∧ t.halted = false ∧ t.nr 17 = a ∧ t.nr 18 = a ∧
      t.nr 19 = a+(3+3*E) ∧ t.nr 20 = t.nr 19 ∧ t.nr 21 = 3+3*E ∧ t.nr 22 = 1+E ∧
      t.nr 23 = 0 ∧ t.nr 24 = 0 ∧ t.nr 58 = a+childInputCells L E ∧
      t.nm = Function.update (Function.update (Function.update s.nm a L) (a+1) (s.nr 14)) (a+2) E ∧
      t.rm = Function.update s.rm a (s.rr 14) ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58 → t.nr j = s.nr j)) :=
  scheduler_child_metadata_specifications.2.2.1

private theorem decomposerDimensions_correct (pre post : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false) :
    let P := pre ++ decomposerDimensions ++ post
    let t := (onlineStep P n m 0 T ε G false S ω)^[9] s
    t = {s with machine := t.machine,work := s.work+9} ∧ t.machine.pc = pre.length+9 ∧
      t.machine.halted = false ∧ t.machine.nr 10 = n ∧ t.machine.nr 11 = G.length ∧
      t.machine.nr 14 = m ∧ t.machine.rr 14 = s.machine.rr 6 ∧
      t.machine.nm = s.machine.nm ∧
      t.machine.rm = Function.update s.machine.rm (s.machine.nr 57) (s.machine.rr 7) ∧
      (∀ j, j ∉ [8,9,10,11,14] → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, j ≠ 8 → j ≠ 14 → t.machine.rr j = s.machine.rr j) := by
  let P := pre ++ decomposerDimensions ++ post
  have get (i : ℕ) (hi : i < 9) : P[pre.length+i]? = decomposerDimensions[i]? := by
    unfold P
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [decomposerDimensions] using hi)]
  have g0 := get 0 (by decide); have g1 := get 1 (by decide); have g2 := get 2 (by decide)
  have g3 := get 3 (by decide); have g4 := get 4 (by decide); have g5 := get 5 (by decide)
  have g6 := get 6 (by decide); have g7 := get 7 (by decide); have g8 := get 8 (by decide)
  simp only [Nat.add_zero] at g0
  change let t := (onlineStep P n m 0 T ε G false S ω)^[9] s; _
  simp [decomposerDimensions,Function.iterate_succ_apply',onlineStep,arithmeticStep,List.getElem?_map,
    hd,hl,hp,g0,g1,g2,g3,g4,g5,g6,g7,g8,initialNatInput,Nat.add_assoc]
  constructor
  · intro j absent
    simp_all [Function.update_apply]
  · intro j h8 h14
    simp [h8,h14]

theorem unweightedUpdateGuard_stops (pre post : OnlineProgram) (continuation n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    (id u v : ℕ) (w : ℝ) (msg : s.message = ([0,id,u,v],[w])) (nonunit : w ≠ 1) :
    let P := pre ++ unweightedUpdateGuard pre.length continuation ++ post
    let ticks := if w ≤ 1 then 8 else 7
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t.machine.halted = true ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.history.2.2 = s.history.2.2 := by
  let P := pre ++ unweightedUpdateGuard pre.length continuation ++ post
  have get (i : ℕ) (hi : i < 8) : P[pre.length+i]? = (unweightedUpdateGuard pre.length continuation)[i]? := by
    unfold P
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [unweightedUpdateGuard] using hi)]
  have g0 := get 0 (by decide); have g1 := get 1 (by decide); have g2 := get 2 (by decide)
  have g3 := get 3 (by decide); have g4 := get 4 (by decide); have g5 := get 5 (by decide)
  have g6 := get 6 (by decide); have g7 := get 7 (by decide)
  simp only [Nat.add_zero] at g0
  change let t := (onlineStep P n m 0 T ε G false S ω)^[if w ≤ 1 then 8 else 7] s; _
  by_cases below : w ≤ 1
  · have notAbove : ¬ 1 ≤ w := fun h => nonunit (le_antisymm below h)
    simp [unweightedUpdateGuard,Function.iterate_succ_apply',onlineStep,arithmeticStep,List.getElem?_map,
      hd,hl,hp,g0,g1,g2,g3,g4,g5,g6,g7,msg,below,notAbove,Nat.add_assoc]
  · simp [unweightedUpdateGuard,Function.iterate_succ_apply',onlineStep,arithmeticStep,List.getElem?_map,
      hd,hl,hp,g0,g1,g2,g3,g4,g5,g7,msg,below,Nat.add_assoc]


theorem unweightedUpdateGuard_accepts (P pre post : OnlineProgram) (continuation n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (layout : P = pre ++ unweightedUpdateGuard pre.length continuation ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = (if add then ([0,id,u,v],[1]) else ([1,id],[]))) :
    let ticks := if add then 7 else 3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = continuation ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ≠ 8 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 13 → j ≠ 14 → t.machine.rr j = s.machine.rr j) := by
  subst P
  let code := pre ++ unweightedUpdateGuard pre.length continuation ++ post
  have fetch (i : ℕ) (inside : i < 8) : code[pre.length+i]? = (unweightedUpdateGuard pre.length continuation)[i]? := by
    unfold code
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [unweightedUpdateGuard] using inside)]
  have a := fetch 0 (by decide); have b := fetch 1 (by decide); have c := fetch 2 (by decide)
  have d := fetch 3 (by decide); have e := fetch 4 (by decide); have f := fetch 5 (by decide)
  have g := fetch 6 (by decide)
  simp only [Nat.add_zero] at a
  cases add <;> simp [code,unweightedUpdateGuard,Function.iterate_succ_apply',onlineStep,arithmeticStep,
    List.getElem?_map,pc,live,running,message,a,b,c,d,e,f,g,Nat.add_assoc] <;>
    intros <;> simp_all [Function.update_apply]

/-- The source and destination pointers advance together. The scheduler
writes only the target interval and never consults the outer strategy. -/
theorem copyDecomposerNat_correct (pre post : OnlineProgram) (update : Bool)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (count : ℕ) (hp : s.machine.pc = pre.length)
    (hl : s.machine.halted = false) (hd : s.done = false)
    (remaining : s.machine.nr 11 = count) (zero : s.machine.nr 8 = 0) (one : s.machine.nr 9 = 1) :
    let P := pre ++ copyDecomposerNatCode pre.length update ++ post
    let t := (onlineStep P n m b T ε G dec S ω)^[7*count+1] s
    let source := if update then s.message.1 else initialNatInput n m G
    let start := s.machine.nr 10
    let dst := s.machine.nr 12
    t = {s with machine := t.machine, work := s.work+7*count+1} ∧
      t.machine.pc = pre.length+7 ∧ t.machine.halted = false ∧ t.machine.rm = s.machine.rm ∧
      t.machine.rr = s.machine.rr ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
      ∀ i, t.machine.nm i =
        if dst ≤ i ∧ i < dst+count then source[start+(i-dst)]?.getD 0 else s.machine.nm i := by
  let base := pre.length
  let P := pre ++ copyDecomposerNatCode base update ++ post
  let f := onlineStep P n m b T ε G dec S ω
  have fetched (i : ℕ) (hi : i < 7) :
      P[base+i]? = (copyDecomposerNatCode base update)[i]? := by
    dsimp only [P,base]
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [copyDecomposerNatCode] using hi)]
  induction count generalizing s with
  | zero =>
    have step : f s = {s with machine := {s.machine with pc := base+7},work := s.work+1} := by
      have get := fetched 0 (by decide)
      simp [f,onlineStep,arithmeticStep,List.getElem?_map,hd,hl,hp,
        show P[pre.length]? = _ from get,copyDecomposerNatCode,remaining,zero]
    dsimp only
    rw [show 7*0+1 = 1 by decide,Function.iterate_one,show onlineStep _ n m b T ε G dec S ω s = f s from rfl,step]
    simp [base,hl,show ∀ i, ¬(s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12) from fun i => by omega]
  | succ count ih =>
    let input := if update then s.message.1 else initialNatInput n m G
    let value := input[s.machine.nr 10]?.getD 0
    let u : InteractionState := {s with work := s.work+7, machine := {s.machine with
      pc := base
      nr := Function.update (Function.update (Function.update (Function.update s.machine.nr 13 value)
        10 (s.machine.nr 10+1)) 12 (s.machine.nr 12+1)) 11 count
      nm := Function.update s.machine.nm (s.machine.nr 12) value}}
    have steps : f^[7] s = u := by
      have g0 := fetched 0 (by decide); have g1 := fetched 1 (by decide)
      have g2 := fetched 2 (by decide); have g3 := fetched 3 (by decide)
      have g4 := fetched 4 (by decide); have g5 := fetched 5 (by decide); have g6 := fetched 6 (by decide)
      simp only [Nat.add_zero] at g0
      cases update <;> simp [f,u,input,value,copyDecomposerNatCode,Function.iterate_succ_apply',
        onlineStep,arithmeticStep,List.getElem?_map,hd,hl,hp,show pre.length = base from rfl,
        g0,g1,g2,g3,g4,g5,g6,remaining,zero,one,Nat.add_assoc]
    have tail := ih u rfl hl hd (by simp [u]) (by simpa [u] using zero) (by simpa [u] using one)
    dsimp only at tail ⊢
    rw [show 7*(count+1)+1 = (7*count+1)+7 by omega,Function.iterate_add_apply,
      show f^[7] s = u from steps]
    obtain ⟨eq,pos,live,rm,rr,regs,mem⟩ := tail
    refine ⟨?_,pos,live,rm,rr,?_,?_⟩
    · rw [eq]
      simp [u,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega
    · intro j a hb c d
      exact (regs j a hb c d).trans (by simp [u,a,hb,c,d])
    · intro i
      rw [mem]
      by_cases atStart : i = s.machine.nr 12
      · subst i
        simp [u,value,input]
      · have inside : s.machine.nr 12+1 ≤ i ∧ i < s.machine.nr 12+1+count ↔
            s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12+(count+1) := by omega
        have ix : s.machine.nr 12+1 ≤ i →
            s.machine.nr 10+1+(i-(s.machine.nr 12+1)) = s.machine.nr 10+(i-s.machine.nr 12) := by omega
        simp only [u,Function.update_self,Function.update_of_ne (by decide : (12 : ℕ) ≠ 11),
          Function.update_of_ne (by decide : (10 : ℕ) ≠ 11),
          Function.update_of_ne (by decide : (10 : ℕ) ≠ 12),inside,Function.update_of_ne atStart]
        by_cases h : s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12+(count+1)
        · rw [if_pos h,if_pos h,ix (by omega)]
        · rw [if_neg h,if_neg h]


private theorem writeUnitWeights_correct (pre post : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (count : ℕ) (hp : s.machine.pc = pre.length)
    (hl : s.machine.halted = false) (hd : s.done = false)
    (left : s.machine.nr 11 = count) (hz : s.machine.nr 8 = 0)
    (ho : s.machine.nr 9 = 1) (unit : s.machine.rr 13 = 1) :
    let P := pre ++ writeUnitWeights pre.length ++ post
    let t := (onlineStep P n m b T ε G dec S ω)^[5*count+1] s
    let dst := s.machine.nr 12
    t = {s with machine := t.machine,work := s.work+5*count+1} ∧
      t.machine.pc = pre.length+5 ∧ t.machine.halted = false ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rr = s.machine.rr ∧
      (∀ j, j ≠ 11 → j ≠ 12 → t.machine.nr j = s.machine.nr j) ∧
      ∀ i, t.machine.rm i = if dst ≤ i ∧ i < dst+count then 1 else s.machine.rm i := by
  let P := pre ++ writeUnitWeights pre.length ++ post
  let f := onlineStep P n m b T ε G dec S ω
  have fetched (i : ℕ) (hi : i < 5) : P[pre.length+i]? = (writeUnitWeights pre.length)[i]? := by
    dsimp only [P]
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [writeUnitWeights] using hi)]
  have g0 := fetched 0 (by decide)
  simp only [Nat.add_zero] at g0
  induction count generalizing s with
  | zero =>
    change let t := f^[1] s; _
    simp [f,onlineStep,arithmeticStep,List.getElem?_map,hd,hl,hp,g0,writeUnitWeights,left,hz,
      show ∀ i, ¬(s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12) from fun i => by omega]
  | succ count ih =>
    let u : InteractionState := {s with work := s.work+5, machine := {s.machine with
      pc := pre.length
      nr := Function.update (Function.update s.machine.nr 12 (s.machine.nr 12+1)) 11 count
      rm := Function.update s.machine.rm (s.machine.nr 12) 1}}
    have steps : f^[5] s = u := by
      have g1 := fetched 1 (by decide); have g2 := fetched 2 (by decide)
      have g3 := fetched 3 (by decide); have g4 := fetched 4 (by decide)
      simp [f,u,writeUnitWeights,Function.iterate_succ_apply',onlineStep,arithmeticStep,List.getElem?_map,
        hd,hl,hp,g0,g1,g2,g3,g4,left,hz,ho,unit,Nat.add_assoc]
    have tail := ih u rfl hl hd (by simp [u]) (by simpa [u] using hz) (by simpa [u] using ho) unit
    dsimp only at tail ⊢
    rw [show 5*(count+1)+1 = (5*count+1)+5 by omega,Function.iterate_add_apply,
      show f^[5] s = u from steps]
    obtain ⟨eq,pos,live,nm,rr,regs,mem⟩ := tail
    refine ⟨?_,pos,live,nm,rr,?_,?_⟩
    · rw [eq]
      simp [u,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega
    · intro j a c
      exact (regs j a c).trans (by simp [u,a,c])
    · intro i
      rw [mem]
      by_cases atStart : i = s.machine.nr 12
      · subst i
        simp [u]
      · have inside : s.machine.nr 12+1 ≤ i ∧ i < s.machine.nr 12+1+count ↔
            s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12+(count+1) := by omega
        simp only [u,Function.update_of_ne (by decide : (12 : ℕ) ≠ 11),Function.update_self,
          inside,Function.update_of_ne atStart]


theorem DecomposerInputLayout.preserve {base edges : ℕ} {s t : ArithmeticState}
    (layout : DecomposerInputLayout base edges s)
    (registers : ∀ j, 17 ≤ j → j ≤ 22 → t.nr j = s.nr j) : DecomposerInputLayout base edges t :=
  ⟨(registers 17 (by decide) (by decide)).trans layout.initialNat,
    (registers 18 (by decide) (by decide)).trans layout.initialReal,
    (registers 19 (by decide) (by decide)).trans layout.updateNat,
    (registers 20 (by decide) (by decide)).trans layout.updateReal,
    (registers 21 (by decide) (by decide)).trans layout.lengthNat,
    (registers 22 (by decide) (by decide)).trans layout.lengthReal⟩

theorem decomposerInputSetup_correct (pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (openRun : s.done = false)
    (unit : UnweightedInput G) (space : s.machine.nr 58+childInputCells n G.length ≤ s.machine.nr 56) :
    let P := pre ++ decomposerInputSetup pre.length ++ post
    let ticks := 37+26*G.length
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = pre.length+(decomposerInputSetup pre.length).length ∧
    ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[]) ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells n G.length ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, 15 ≤ j → t.machine.rr j = s.machine.rr j) ∧
    (∀ i, i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ i, (i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i) → i ≠ s.machine.nr 57 →
        t.machine.rm i = s.machine.rm i) ∧ DecomposerInputLayout (s.machine.nr 58) G.length t.machine ∧
    (s.machine.nr 57 < s.machine.nr 58 → t.machine.rm (s.machine.nr 57) = s.machine.rr 7) := by
  let ns : List ArithmeticInstruction := [.natConst 10 3,.natAdd 12 17 10,.natSub 11 21 10]
  let rs : List ArithmeticInstruction := [.natAdd 12 18 9,.natSub 11 22 9,.realConst 13 1]
  let dpre := pre ++ decomposerDimensions
  let aCode := allocateChildInputCode ++ ns
  let npre := embedCoreBlock dpre aCode []
  let ncopy := copyDecomposerNatCode npre.length false
  let rpre := npre ++ ncopy
  let wpre := embedCoreBlock rpre rs []
  let wcopy := writeUnitWeights wpre.length
  let P := pre ++ decomposerInputSetup pre.length ++ post
  let f := onlineStep P n m 0 T ε G false S ω
  have npreLen : npre.length = pre.length+32 := by
    simp [npre,embedCoreBlock,dpre,aCode,ns,decomposerDimensions,allocateChildInputCode] <;> omega
  have wpreLen : wpre.length = pre.length+42 := by
    simp [wpre,embedCoreBlock,rpre,ncopy,npreLen,copyDecomposerNatCode,rs] <;> omega
  have shape : P = wpre ++ wcopy ++ post := by
    simp [P,decomposerInputSetup,wpre,wcopy,rpre,ncopy,npre,npreLen,wpreLen,embedCoreBlock,dpre,
      aCode,ns,rs,decomposerDimensions,allocateChildInputCode,copyDecomposerNatCode,writeUnitWeights,
      relocateBranch,List.append_assoc,Nat.add_assoc]
  let dpost := (aCode.map (fun op => OnlineInstruction.core (relocateBranch dpre.length op))) ++
    ncopy ++ rs.map OnlineInstruction.core ++ wcopy ++ post
  have dshape : P = pre ++ decomposerDimensions ++ dpost := by
    rw [shape]
    simp [wpre,rpre,npre,dpre,dpost,embedCoreBlock,rs,relocateBranch,List.append_assoc]
  let d := f^[9] s
  have dims := decomposerDimensions_correct pre dpost n m T ε G S ω s pc live openRun
  dsimp only at dims
  rw [← dshape] at dims
  obtain ⟨stateD,pcD,liveD,nD,edgesD,capD,accD,natD,realD,keepD,keepDRR⟩ := dims
  change d = {s with machine := d.machine,work := s.work+9} at stateD
  change d.machine.pc = pre.length+9 at pcD
  have atAlloc : d.machine.pc = dpre.length := by simpa [dpre,decomposerDimensions] using pcD
  have hdD : d.done = false := by change d.done = false; rw [stateD]; exact openRun
  let q : InteractionState := {d with machine := {d.machine with pc := 0}}
  let a := s.machine.nr 58
  let e := G.length
  let natHead := Function.update (Function.update (Function.update d.machine.nm a n) (a+1) m) (a+2) e
  have cursorD : d.machine.nr 58 = a := keepD 58 (by decide)
  have reservedD : d.machine.nr 56 = s.machine.nr 56 := keepD 56 (by decide)
  let u := (arithmeticStep allocateChildInputCode)^[20] q.machine
  obtain ⟨pcU,liveU,nBase,rBase,upN,upR,nLen,rLen,mLen,wLen,cursorU,natU,realU,rrU,zeroU,oneU,keepU⟩ :=
    decompInput_allocateChildInputCode_correct q.machine rfl liveD
  change u.pc = 20 at pcU
  change u.halted = false at liveU
  change d.machine.nr 10 = n at nD
  change d.machine.nr 11 = e at edgesD
  change d.machine.nr 14 = m at capD
  change d.machine.rr 14 = s.machine.rr 6 at accD
  change u.nr 17 = d.machine.nr 58 at nBase
  change u.nr 18 = d.machine.nr 58 at rBase
  change u.nr 19 = d.machine.nr 58+(3+3*d.machine.nr 11) at upN
  change u.nr 20 = u.nr 19 at upR
  change u.nr 21 = 3+3*d.machine.nr 11 at nLen
  change u.nr 22 = 1+d.machine.nr 11 at rLen
  change u.nr 23 = 0 at mLen
  change u.nr 24 = 0 at wLen
  change u.nr 8 = 0 at zeroU
  change u.nr 9 = 1 at oneU
  change u.nr 58 = d.machine.nr 58+childInputCells (d.machine.nr 10) (d.machine.nr 11) at cursorU
  change u.nm = Function.update (Function.update (Function.update d.machine.nm (d.machine.nr 58)
    (d.machine.nr 10)) (d.machine.nr 58+1) (d.machine.nr 14)) (d.machine.nr 58+2) (d.machine.nr 11) at natU
  change u.rm = Function.update d.machine.rm (d.machine.nr 58) (d.machine.rr 14) at realU
  rw [cursorD] at nBase rBase upN cursorU natU realU
  rw [edgesD] at upN nLen rLen cursorU natU
  rw [nD] at cursorU natU
  rw [capD] at natU
  rw [accD] at realU
  let v := (arithmeticStep aCode)^[23] q.machine
  have aRun : (arithmeticStep aCode)^[20] q.machine = u := by
    simpa only [aCode,shiftPC,List.nil_append,List.length_nil,Nat.zero_add,
      show allocateChildInputCode.map (relocateBranch 0) = allocateChildInputCode from rfl] using
      decompInput_relocateBranch_liveRun [] allocateChildInputCode ns q.machine 20 liveU
  let naturalRegisters := Function.update (Function.update (Function.update u.nr 10 3) 12 (a+3)) 11 (3*e)
  have vShape : v = {u with pc := 23,nr := naturalRegisters} := by
    have fetch0 : aCode[20]? = some (.natConst 10 3) := rfl
    have fetch1 : aCode[21]? = some (.natAdd 12 17 10) := rfl
    have fetch2 : aCode[22]? = some (.natSub 11 21 10) := rfl
    change (arithmeticStep aCode)^[23] q.machine = _
    rw [show (23 : ℕ) = 3+20 by decide,Function.iterate_add_apply,aRun]
    simp [naturalRegisters,Function.iterate_succ_apply',arithmeticStep,pcU,liveU,fetch0,fetch1,fetch2,nBase,nLen] <;> omega
  let aPost := ncopy ++ rs.map OnlineInstruction.core ++ wcopy ++ post
  have compilerShape : embedCoreBlock dpre aCode aPost = P := by
    rw [dshape]
    simp [embedCoreBlock,dpre,aPost,dpost,List.append_assoc]
  have vLive : v.halted = false := by rw [vShape]; exact liveU
  have aExec := decompInput_embedCoreBlock_liveRun dpre aCode aPost n m 0 T ε G false S ω q 23 hdD vLive
  rw [compilerShape,show ({q with machine := shiftPC dpre.length q.machine} : InteractionState) = d by
    simp [q,shiftPC,← atAlloc]] at aExec
  let v' : InteractionState := {q with machine := shiftPC dpre.length v,work := d.work+23}
  have atNat : v'.machine.pc = npre.length := by
    simp [v',vShape,shiftPC,npreLen,dpre,decomposerDimensions]
  have naturalRun := copyDecomposerNat_correct npre (rs.map OnlineInstruction.core ++ wcopy ++ post)
    false n m 0 T ε G false S ω v' (3*e) atNat vLive hdD
    (by simp [v',vShape,naturalRegisters,shiftPC]) (by simp [v',vShape,naturalRegisters,shiftPC,zeroU])
    (by simp [v',vShape,naturalRegisters,shiftPC,oneU])
  dsimp only at naturalRun
  have nshape : npre ++ ncopy ++ (rs.map OnlineInstruction.core ++ wcopy ++ post) = P := by
    rw [shape]
    simp [wpre,rpre,embedCoreBlock,rs,relocateBranch,List.append_assoc]
  rw [show npre ++ copyDecomposerNatCode npre.length false ++ _ = P from nshape] at naturalRun
  let mid := f^[7*(3*e)+1] v'
  obtain ⟨midState,midPc,midLive,midReal,midRR,midReg,midNat⟩ := naturalRun
  change mid = {v' with machine := mid.machine,work := v'.work+7*(3*e)+1} at midState
  change mid.machine.pc = npre.length+7 at midPc
  change mid.machine.halted = false at midLive
  change mid.machine.rm = v.rm at midReal
  rw [vShape] at midReal
  change mid.machine.rm = u.rm at midReal
  have midRegisters (j : ℕ) (safe : j ≤ 9 ∨ 14 ≤ j) : mid.machine.nr j = u.nr j := by
    exact (midReg j (by omega) (by omega) (by omega) (by omega)).trans
      (by simp [v',vShape,naturalRegisters,shiftPC,Function.update_of_ne (by omega : j ≠ 10),
        Function.update_of_ne (by omega : j ≠ 11),Function.update_of_ne (by omega : j ≠ 12)])
  have constant (j : ℕ) (h : j = 8 ∨ j = 9) : mid.machine.nr j = u.nr j := midRegisters j (by omega)
  let ready : InteractionState := {mid with work := mid.work+3,machine := {mid.machine with
    pc := wpre.length
    nr := Function.update (Function.update mid.machine.nr 12 (a+1)) 11 e
    rr := Function.update mid.machine.rr 13 1}}
  have move : f^[3] mid = ready := by
    have g0 : P[rpre.length]? = some (.core (.natAdd 12 18 9)) := by
      rw [shape]; simp [wpre,embedCoreBlock,rs,relocateBranch,List.append_assoc,List.getElem?_append_right]
    have g1 : P[rpre.length+1]? = some (.core (.natSub 11 22 9)) := by
      rw [shape]; simp [wpre,embedCoreBlock,rs,relocateBranch,List.append_assoc,List.getElem?_append_right]
    have g2 : P[rpre.length+2]? = some (.core (.realConst 13 1)) := by
      rw [shape]; simp [wpre,embedCoreBlock,rs,relocateBranch,List.append_assoc,List.getElem?_append_right]
    have hpc : mid.machine.pc = rpre.length := by simpa [rpre,ncopy,copyDecomposerNatCode] using midPc
    have hd : mid.done = false := by change mid.done = false; rw [midState]; exact hdD
    simp [f,ready,Function.iterate_succ_apply',onlineStep,arithmeticStep,midLive,hd,hpc,g0,g1,g2,
      midRegisters 18 (by decide),midRegisters 22 (by decide),rBase,rLen,constant 9 (by simp),
      oneU,wpre,embedCoreBlock,rs,List.getElem?_map,Nat.add_assoc]
  have finish := writeUnitWeights_correct wpre post n m 0 T ε G false S ω ready e rfl midLive
    (by change mid.done = false; rw [midState]; exact hdD) (by simp [ready])
    (by change mid.machine.nr 8 = 0; exact (constant 8 (by simp)).trans zeroU)
    (by change mid.machine.nr 9 = 1; exact (constant 9 (by simp)).trans oneU)
    (by simp [ready])
  dsimp only at finish
  rw [← shape] at finish
  let t := f^[5*e+1] ready
  obtain ⟨endState,endPc,endLive,endNat,endRR,endReg,endReal⟩ := finish
  change t = {ready with machine := t.machine,work := ready.work+5*e+1} at endState
  change t.machine.pc = wpre.length+5 at endPc
  change t.machine.halted = false at endLive
  have splitTime : 37+26*e = (5*e+1)+(3+((7*(3*e)+1)+(23+9))) := by omega
  change let t := f^[37+26*e] s; _
  dsimp only
  rw [splitTime,Function.iterate_add_apply,Function.iterate_add_apply f 3,
    Function.iterate_add_apply f (7*(3*e)+1),Function.iterate_add_apply f 23,aExec,move]
  change t = _ ∧ t.machine.halted = false ∧ _
  have keep (j : ℕ) (hj : j ≤ 9 ∨ 14 ≤ j) : t.machine.nr j = u.nr j := by
    exact (endReg j (by omega) (by omega)).trans (by
      simp [ready,midRegisters j hj,Function.update_of_ne (by omega : j ≠ 11),
        Function.update_of_ne (by omega : j ≠ 12)])
  have nat (i : ℕ) : t.machine.nm i =
      if a+3 ≤ i ∧ i < a+3+3*e then (initialNatInput n m G)[3+(i-(a+3))]?.getD 0 else natHead i := by
    rw [endNat]
    have values := midNat i
    change mid.machine.nm i = _ at values
    change mid.machine.nm i = _
    simpa [v',vShape,naturalRegisters,shiftPC,natHead,natU] using values
  have real (i : ℕ) : t.machine.rm i =
      if a+1 ≤ i ∧ i < a+1+e then 1 else Function.update d.machine.rm a (s.machine.rr 6) i := by
    have values := endReal i
    change t.machine.rm i = _ at values
    simpa only [ready,midReal,realU,Function.update_self,Function.update_of_ne (by decide : (12 : ℕ) ≠ 11)] using values
  have endCursor : t.machine.nr 58 = a+childInputCells n e := (keep 58 (by decide)).trans cursorU
  have frameNaturals (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58) : t.machine.nr j = s.machine.nr j :=
    (keep j (by omega)).trans ((keepU j safe).trans (keepD j (by simp; omega)))
  have frameReals (j : ℕ) (safe : 15 ≤ j) : t.machine.rr j = s.machine.rr j := by
    change t.machine.rr = ready.machine.rr at endRR
    change mid.machine.rr = v.rr at midRR
    change u.rr = d.machine.rr at rrU
    rw [vShape] at midRR
    rw [endRR]
    change Function.update mid.machine.rr 13 1 j = _
    rw [Function.update_of_ne (by omega : j ≠ 13),midRR,rrU]
    exact keepDRR j (by omega) (by omega)
  have beyond : a+3+3*e ≤ a+childInputCells n e := by unfold childInputCells; omega
  have frameNatMem (i : ℕ) (outside : i < a ∨ t.machine.nr 58 ≤ i) : t.machine.nm i = s.machine.nm i := by
    rw [endCursor] at outside
    change d.machine.nm = s.machine.nm at natD
    rw [nat,if_neg (by omega)]
    simp (disch := omega) only [natHead,natD,Function.update_of_ne]
  have frameRealMem (i : ℕ) (outside : i < a ∨ t.machine.nr 58 ≤ i) (metadata : i ≠ s.machine.nr 57) :
      t.machine.rm i = s.machine.rm i := by
    rw [endCursor] at outside
    change d.machine.rm = Function.update s.machine.rm (s.machine.nr 57) (s.machine.rr 7) at realD
    rw [real,if_neg (by omega),Function.update_of_ne (by omega : i ≠ a),realD,Function.update_of_ne metadata]
  have geometry : DecomposerInputLayout a e t.machine :=
    ⟨(keep 17 (by decide)).trans nBase,(keep 18 (by decide)).trans rBase,
      (keep 19 (by decide)).trans upN,(keep 20 (by decide)).trans (upR.trans upN),
      (keep 21 (by decide)).trans nLen,(keep 22 (by decide)).trans rLen⟩
  have samplerAccuracy (before : s.machine.nr 57 < s.machine.nr 58) :
      t.machine.rm (s.machine.nr 57) = s.machine.rr 7 := by
    change s.machine.nr 57 < a at before
    change d.machine.rm = Function.update s.machine.rm (s.machine.nr 57) (s.machine.rr 7) at realD
    rw [real, if_neg (by omega), Function.update_of_ne before.ne, realD, Function.update_self]
  refine ⟨?_,endLive,?_,?_,endCursor,frameNaturals,frameReals,frameNatMem,frameRealMem,geometry,samplerAccuracy⟩
  · rw [endState]
    change {mid with machine := t.machine,work := mid.work+3+5*e+1} = _
    rw [midState]
    change {d with machine := t.machine,work := d.work+23+7*(3*e)+1+3+5*e+1} = _
    rw [stateD]
    congr 1 <;> simp <;> omega
  · rw [endPc,wpreLen]
    simp [decomposerInputSetup,decomposerDimensions,allocateChildInputCode,copyDecomposerNatCode,writeUnitWeights] <;> omega
  change ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[])
  refine decompInput_childBirthArrays t.machine n m (s.machine.rr 6) G ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [keep 21 (by decide),nLen]
    change 3+3*e = 3*e+3
    omega
  · rw [keep 22 (by decide),rLen]
    change 1+e = e+1
    omega
  · rw [keep 17 (by decide),nBase,nat,if_neg (by omega)]
    simp [natHead,Function.update_of_ne (by omega : a ≠ a+1),Function.update_of_ne (by omega : a ≠ a+2)]
  · rw [keep 17 (by decide),nBase,nat,if_neg (by omega)]
    simp [natHead,Function.update_of_ne (by omega : a+1 ≠ a+2)]
  · rw [keep 17 (by decide),nBase,nat,if_neg (by omega)]
    simp [natHead,e]
  · rw [keep 18 (by decide),rBase,real,if_neg (by omega)]
    simp
  · intro j
    obtain ⟨id,labelU,labelV,_⟩ := weighted_input_fields n m (s.machine.rr 6) G j
    have jlt : j.val < e := j.isLt
    have one : G[j].weight = 1 := unit _ (List.getElem_mem _)
    have nb : t.machine.nr 17 = a := (keep 17 (by decide)).trans nBase
    have rb : t.machine.nr 18 = a := (keep 18 (by decide)).trans rBase
    refine ⟨(congrArg (fun x => t.machine.nm (x+(3*j.val+3))) nb).trans ?_,
      (congrArg (fun x => t.machine.nm (x+(3*j.val+4))) nb).trans ?_,
      (congrArg (fun x => t.machine.nm (x+(3*j.val+5))) nb).trans ?_,
      (congrArg (fun x => t.machine.rm (x+(j.val+1))) rb).trans ?_⟩
    · rw [nat,if_pos (by omega),show 3+(a+(3*j.val+3)-(a+3)) = 3*j.val+3 by omega]
      exact id
    · rw [nat,if_pos (by omega),show 3+(a+(3*j.val+4)-(a+3)) = 3*j.val+4 by omega]
      exact labelU
    · rw [nat,if_pos (by omega),show 3+(a+(3*j.val+5)-(a+3)) = 3*j.val+5 by omega]
      exact labelV
    · rw [real,if_pos (by omega),one]
  · exact (keep 23 (by decide)).trans mLen
  · exact (keep 24 (by decide)).trans wLen
  · intro j lo hi
    have r56 : u.nr 56 = s.machine.nr 56 := (keepU 56 (by decide)).trans reservedD
    rw [keep j (by omega),keep (j+4) (by omega),keep 56 (by decide),r56]
    change a+childInputCells n e ≤ _ at space
    interval_cases j <;> simp [nBase,rBase,upN,upR,nLen,rLen,mLen,wLen] <;>
      unfold childInputCells at space <;> omega

#print axioms decomposerInputSetup_correct

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (pre post : OnlineProgram) (continuation n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    (id u v : ℕ) (w : ℝ) (msg : s.message = ([0,id,u,v],[w])) (nonunit : w ≠ 1),
    let P := pre ++ unweightedUpdateGuard pre.length continuation ++ post
    let ticks := if w ≤ 1 then 8 else 7
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t.machine.halted = true ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.history.2.2 = s.history.2.2) ∧
  (∀ (P pre post : OnlineProgram) (continuation n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (layout : P = pre ++ unweightedUpdateGuard pre.length continuation ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = (if add then ([0,id,u,v],[1]) else ([1,id],[]))),
    let ticks := if add then 7 else 3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = continuation ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ≠ 8 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 13 → j ≠ 14 → t.machine.rr j = s.machine.rr j)) ∧
  (∀ (pre post : OnlineProgram) (update : Bool)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (count : ℕ) (hp : s.machine.pc = pre.length)
    (hl : s.machine.halted = false) (hd : s.done = false)
    (remaining : s.machine.nr 11 = count) (zero : s.machine.nr 8 = 0) (one : s.machine.nr 9 = 1),
    let P := pre ++ copyDecomposerNatCode pre.length update ++ post
    let t := (onlineStep P n m b T ε G dec S ω)^[7*count+1] s
    let source := if update then s.message.1 else initialNatInput n m G
    let start := s.machine.nr 10
    let dst := s.machine.nr 12
    t = {s with machine := t.machine, work := s.work+7*count+1} ∧
      t.machine.pc = pre.length+7 ∧ t.machine.halted = false ∧ t.machine.rm = s.machine.rm ∧
      t.machine.rr = s.machine.rr ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
      ∀ i, t.machine.nm i =
        if dst ≤ i ∧ i < dst+count then source[start+(i-dst)]?.getD 0 else s.machine.nm i) ∧
  (∀ {base edges : ℕ} {s t : ArithmeticState}
    (layout : DecomposerInputLayout base edges s)
    (registers : ∀ j, 17 ≤ j → j ≤ 22 → t.nr j = s.nr j),
    DecomposerInputLayout base edges t) ∧
  (∀ (pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (openRun : s.done = false)
    (unit : UnweightedInput G) (space : s.machine.nr 58+childInputCells n G.length ≤ s.machine.nr 56),
    let P := pre ++ decomposerInputSetup pre.length ++ post
    let ticks := 37+26*G.length
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = pre.length+(decomposerInputSetup pre.length).length ∧
    ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[]) ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells n G.length ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, 15 ≤ j → t.machine.rr j = s.machine.rr j) ∧
    (∀ i, i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ i, (i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i) → i ≠ s.machine.nr 57 →
        t.machine.rm i = s.machine.rm i) ∧ DecomposerInputLayout (s.machine.nr 58) G.length t.machine ∧
    (s.machine.nr 57 < s.machine.nr 58 → t.machine.rm (s.machine.nr 57) = s.machine.rr 7)) :=
  ⟨@unweightedUpdateGuard_stops,
    @unweightedUpdateGuard_accepts,
    @copyDecomposerNat_correct,
    @DecomposerInputLayout.preserve,
    @decomposerInputSetup_correct⟩

#print axioms solution
