-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_packed_row_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T22:38:44.63675+00:00
-- url     : https://prove2.me/submissions/6998d666-a57d-48b5-97b4-6b1897909c6e

import Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation

open private packedView scratchPackedInstruction supportedPacked from Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows

namespace AdaptiveRefresh.Main.Reduction

private theorem exactOutputHead_eq (i : ℕ) : exactOutputHead i = 3 * i + 1 := by
  unfold exactOutputHead
  omega

theorem schedulerPackedInsert_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1) :
    let t := (arithmeticStep schedulerPackedInsert)^[14] s
    let count := s.nm 0
    let row := exactOutputHead count
    t.pc = 14 ∧ t.halted = false ∧
      t.nm = Function.update (Function.update (Function.update (Function.update
        (Function.update s.nm row (s.nr 3)) (row+1) (s.nr 8)) (row+1+1) (s.nr 9))
        (s.nr 30) (count+1)) 0 (count+1) ∧
      t.rm = Function.update s.rm count (s.rr 0) := by
  simp [schedulerPackedInsert,packedWeightedInsert,arithmeticStep,Function.iterate_succ_apply',
    pc,live,zero,one,exactOutputHead]

theorem schedulerPackedDelete_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1) :
    let t := (arithmeticStep schedulerPackedDelete)^[28] s
    let tail := s.nm 0-1
    let pos := s.nm (s.nr 30)
    let tailHead := exactOutputHead tail
    let dest := exactOutputHead (pos-1)
    t.pc = 28 ∧ t.halted = false ∧
      t.nm = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s.nm dest (s.nm tailHead)) (dest+1) (s.nm (tailHead+1)))
        (dest+1+1) (s.nm (tailHead+1+1))) (s.nr 32) pos) 0 tail) (s.nr 30) 0 ∧
      t.rm = Function.update s.rm (pos-1) (s.rm tail) := by
  simp [schedulerPackedDelete,packedWeightedDelete,exactDeleteKernel,arithmeticStep,
    Function.iterate_succ_apply',pc,live,zero,one,exactOutputHead]

theorem schedulerPackedInsert_readOutput (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1)
    (outside : 3*(s.nm 0+1) < s.nr 30) :
    readOutput ((arithmeticStep schedulerPackedInsert)^[14] s) =
      readOutput s ++ [⟨s.nr 3,s.nr 8,s.nr 9,s.rr 0⟩] := by
  let t := (arithmeticStep schedulerPackedInsert)^[14] s
  obtain ⟨_,_,nat,real⟩ := schedulerPackedInsert_correct s pc live zero one
  change t.rm = Function.update s.rm (s.nm 0) (s.rr 0) at real
  have len : t.nm 0 = s.nm 0+1 := by rw [nat]; simp
  have old (i : ℕ) (hi : i < s.nm 0) (j : ℕ) (hj : j < 3) :
      t.nm (3*i+1+j) = s.nm (3*i+1+j) := by
    rw [nat,exactOutputHead_eq]
    repeat rw [Function.update_of_ne (by omega)]
  have new : t.nm (3*s.nm 0+1) = s.nr 3 ∧ t.nm (3*s.nm 0+2) = s.nr 8 ∧
      t.nm (3*s.nm 0+3) = s.nr 9 := by
    rw [nat,exactOutputHead_eq]
    simp [Function.update_apply]
    omega
  apply List.ext_getElem?
  intro i
  change (readOutput t)[i]? = (readOutput s ++ [_])[i]?
  by_cases hi : i < s.nm 0
  · have small : i < (readOutput s).length := by simpa [readOutput]
    rw [List.getElem?_append_left small]
    have remains : i < s.nm 0+1 := by omega
    have h0 := old i hi 0 (by decide)
    have h1 := old i hi 1 (by decide)
    have h2 := old i hi 2 (by decide)
    simp only [Nat.add_zero,show 3*i+1+1 = 3*i+2 by omega,show 3*i+1+2 = 3*i+3 by omega] at h0 h1 h2
    simp [readOutput,len,hi,remains,h0,h1,h2,real,Function.update_of_ne (by omega : i ≠ s.nm 0)]
  · rw [List.getElem?_append_right (by simp [readOutput]; omega)]
    by_cases last : i = s.nm 0
    · subst i
      simp [readOutput,len,new.1,new.2.1,new.2.2,real]
    · have ix : 1 ≤ i - s.nm 0 := by omega
      have no : ¬ i < s.nm 0+1 := by omega
      simp [readOutput,len,no,List.getElem?_eq_none (l := [_]) (by simpa using ix)]

theorem schedulerPackedDelete_readOutput (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1)
    (slot : ℕ) (pos : s.nm (s.nr 30) = slot+1) (inside : slot < s.nm 0)
    (outsideVictim : 3*s.nm 0 < s.nr 30) (outsideTail : 3*s.nm 0 < s.nr 32) :
    let t := (arithmeticStep schedulerPackedDelete)^[28] s
    (readOutput t).length = s.nm 0-1 ∧
      ∀ i < s.nm 0-1,
        (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]? := by
  let t := (arithmeticStep schedulerPackedDelete)^[28] s
  obtain ⟨_,_,nat,real⟩ := schedulerPackedDelete_correct s pc live zero one
  rw [pos,Nat.add_sub_cancel] at nat real
  simp only [exactOutputHead_eq] at nat
  have len : t.nm 0 = s.nm 0-1 := by
    rw [nat,Function.update_of_ne (by omega : 0 ≠ s.nr 30),Function.update_self]
  change (readOutput t).length = _ ∧ _
  refine ⟨by simp [readOutput,len],?_⟩
  intro i small
  let q := if i = slot then s.nm 0-1 else i
  have within : q < s.nm 0 := by dsimp [q]; split <;> omega
  have field (j : ℕ) (hj : j < 3) : t.nm (3*i+1+j) = s.nm (3*q+1+j) := by
    rw [nat]
    repeat rw [Function.update_of_ne (by omega)]
    by_cases move : i = slot
    · subst i
      interval_cases j <;>
        simp [q,Function.update_apply,show 3*slot+2 = 3*slot+1+1 by omega,
          show 3*slot+3 = 3*slot+1+1+1 by omega] <;> omega
    · have ne (a b : ℕ) (ha : a < 3) (hb : b < 3) : 3*i+1+a ≠ 3*slot+1+b := by omega
      simp only [Function.update_of_ne (ne j 0 hj (by decide)),
        Function.update_of_ne (ne j 1 hj (by decide)),
        Function.update_of_ne (show 3*i+1+j ≠ 3*slot+1+1+1 by omega),q,if_neg move]
  have h0 := field 0 (by decide)
  have h1 := field 1 (by decide)
  have h2 := field 2 (by decide)
  simp only [Nat.add_zero,show 3*i+1+1 = 3*i+2 by omega,show 3*i+1+2 = 3*i+3 by omega,
    show 3*q+1+1 = 3*q+2 by omega,show 3*q+1+2 = 3*q+3 by omega] at h0 h1 h2
  have hw : t.rm i = s.rm q := by rw [real]; by_cases move : i = slot <;> simp [q,move]
  change (readOutput t)[i]? = (readOutput s)[q]?
  simp [readOutput,len,small,within,h0,h1,h2,hw]

private theorem packedView_update {α : Type*} (regs : ℕ → α) (r : ℕ) (value : α) :
    (fun j => Function.update regs (64+r) value (64+j)) =
      Function.update (fun j => regs (64+j)) r value := by
  funext i
  simp [Function.update_apply]

private theorem scratchPacked_step (P : List ArithmeticInstruction) (s : ArithmeticState)
    (safe : ∀ op ∈ P, supportedPacked op = true) :
    packedView (arithmeticStep (P.map scratchPackedInstruction) s) = arithmeticStep P (packedView s) := by
  by_cases stop : s.halted = true
  · simp [arithmeticStep,packedView,stop]
  cases fetch : P[s.pc]? with
  | none => simp [arithmeticStep,packedView,stop,fetch]
  | some op =>
    have allowed := safe op (List.mem_of_getElem? fetch)
    cases op <;> simp_all [supportedPacked,scratchPackedInstruction,arithmeticStep,packedView,packedView_update]

private theorem scratchPacked_run (P : List ArithmeticInstruction) (s : ArithmeticState) (ticks : ℕ)
    (safe : ∀ op ∈ P, supportedPacked op = true) :
    packedView ((arithmeticStep (P.map scratchPackedInstruction))^[ticks] s) =
      (arithmeticStep P)^[ticks] (packedView s) := by
  induction ticks with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',scratchPacked_step _ _ safe,ih]

private theorem scratchPacked_preservesControl (P : List ArithmeticInstruction) (s : ArithmeticState)
    (ticks j : ℕ) (reserved : j < 64) :
    let t := (arithmeticStep (P.map scratchPackedInstruction))^[ticks] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j := by
  let f := arithmeticStep (P.map scratchPackedInstruction)
  have step (u : ArithmeticState) : (f u).nr j = u.nr j ∧ (f u).rr j = u.rr j := by
    have ne (r : ℕ) : j ≠ 64+r := by omega
    by_cases halted : u.halted = true
    · simp [f,arithmeticStep,halted]
    cases lookup : P[u.pc]? with
    | none => simp [f,arithmeticStep,halted,lookup]
    | some op =>
      cases op <;> simp [f,arithmeticStep,halted,lookup,scratchPackedInstruction,Function.update_of_ne (ne _)]
  induction ticks with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(step _).1.trans ih.1,(step _).2.trans ih.2⟩

theorem scratchPackedInsert_projects (s : ArithmeticState) :
    packedView ((arithmeticStep scratchPackedInsert)^[14] s) =
       (arithmeticStep schedulerPackedInsert)^[14] (packedView s) := by
  apply scratchPacked_run
  exact List.all_eq_true.mp (by decide)

theorem scratchPackedDelete_projects (s : ArithmeticState) :
    packedView ((arithmeticStep scratchPackedDelete)^[28] s) =
       (arithmeticStep schedulerPackedDelete)^[28] (packedView s) := by
  apply scratchPacked_run
  exact List.all_eq_true.mp (by decide)

theorem scratchPackedInsert_readOutput (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 64 = 0) (one : s.nr 65 = 1)
    (outside : 3*(s.nm 0+1) < s.nr 94) :
    readOutput ((arithmeticStep scratchPackedInsert)^[14] s) =
      readOutput s ++ [⟨s.nr 67,s.nr 72,s.nr 73,s.rr 64⟩] := by
  exact (congrArg readOutput (scratchPackedInsert_projects s)).trans
    (schedulerPackedInsert_readOutput (packedView s) pc live zero one outside)

theorem scratchPackedDelete_readOutput (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 64 = 0) (one : s.nr 65 = 1)
    (slot : ℕ) (pos : s.nm (s.nr 94) = slot+1) (inside : slot < s.nm 0)
    (outsideVictim : 3*s.nm 0 < s.nr 94) (outsideTail : 3*s.nm 0 < s.nr 96) :
    let t := (arithmeticStep scratchPackedDelete)^[28] s
    (readOutput t).length = s.nm 0-1 ∧
      ∀ i < s.nm 0-1,
        (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]? := by
  have proof := schedulerPackedDelete_readOutput (packedView s) pc live zero one slot pos inside
    outsideVictim outsideTail
  have eq := congrArg readOutput (scratchPackedDelete_projects s)
  change readOutput ((arithmeticStep scratchPackedDelete)^[28] s) =
    readOutput ((arithmeticStep schedulerPackedDelete)^[28] (packedView s)) at eq
  dsimp only
  rw [eq]
  exact proof

theorem scratchPacked_preservesCoordinator (s : ArithmeticState) (delete : Bool) (j : ℕ) (h : j < 64) :
    let code := if delete then scratchPackedDelete else scratchPackedInsert
    let t := (arithmeticStep code)^[if delete then 28 else 14] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j := by
  cases delete
  · exact scratchPacked_preservesControl schedulerPackedInsert s 14 j h
  · exact scratchPacked_preservesControl schedulerPackedDelete s 28 j h

theorem recordChildStore_correct (s : ArithmeticState) (bank : Bool) (address : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep (recordChildStoreCode bank address))^[5] s
    t.pc = 5 ∧ t.halted = false ∧ t.nr 40 = s.nr 40+2*s.nr 41 ∧
      t.nm = Function.update (Function.update s.nm (s.nr 40) (s.nr (64+address)))
        (s.nr 40+s.nr 41) (if bank then 1 else 0) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧ (∀ j, j ≠ 40 → j ≠ 42 → t.nr j = s.nr j) := by
  simp [recordChildStoreCode,arithmeticStep,Function.iterate_succ_apply',hp,hl]
  constructor
  · omega
  · intro j h40 h42
    simp [h40,h42]

theorem readContextOutput_fields (s : ArithmeticState) (pc i : ℕ) {edge : Edge}
    (h : (readOutput (activeChildState s pc))[i]? = some edge) :
    s.nm (physicalChildCell s (3*i+1)) = edge.id ∧
      s.nm (physicalChildCell s (3*i+2)) = edge.u ∧
      s.nm (physicalChildCell s (3*i+3)) = edge.v ∧
      s.rm (physicalChildCell s i) = edge.weight := by
  obtain ⟨inside,he⟩ := List.getElem?_eq_some_iff.mp h
  rw [← he]
  simp [readOutput,activeChildState,contextBankView,physicalChildCell]

private theorem physicalChildCell_succ (s : ArithmeticState) (i : ℕ) :
    physicalChildCell s (i+1) = physicalChildCell s i + 2*2^s.nr 2 := by
  simp only [physicalChildCell,contextAddress,childDataCell]
  ring

theorem physicalChildCell_add (s : ArithmeticState) (i k : ℕ) :
    physicalChildCell s (i+k) = physicalChildCell s i + k*(2*2^s.nr 2) := by
  simp only [physicalChildCell,contextAddress,childDataCell]
  ring

theorem readContextRow_correct (s : ArithmeticState) (pc row : ℕ) (hp : s.pc = 0)
    (hl : s.halted = false) (ncur : s.nr 10 = physicalChildCell s (3*row+1))
    (rcur : s.nr 11 = physicalChildCell s row) (stride : s.nr 12 = 2*2^s.nr 2)
    (inside : row < (readOutput (activeChildState s pc)).length) :
    let t := (arithmeticStep readContextRowCode)^[8] s
    cachedRow t = (readOutput (activeChildState s pc))[row] ∧ t.pc = 8 ∧ t.halted = false ∧
      t.nr 10 = physicalChildCell s (3*(row+1)+1) ∧ t.nr 11 = physicalChildCell s (row+1) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, j < 10 ∨ 15 < j → t.nr j = s.nr j) ∧ (∀ j ≠ 13, t.rr j = s.rr j) := by
  let q := activeChildState s pc
  have valid : row < q.nm 0 := by simpa [q,readOutput] using inside
  have lookup : (readOutput q)[row]'inside =
      ⟨s.nm (physicalChildCell s (3*row+1)),s.nm (physicalChildCell s (3*row+2)),
       s.nm (physicalChildCell s (3*row+3)),s.rm (physicalChildCell s row)⟩ := by
    simp [q,readOutput,activeChildState,contextBankView,physicalChildCell]
  change _ = (readOutput q)[row]'inside ∧ _
  rw [lookup]
  have two := physicalChildCell_succ s (3*row+1)
  have three := physicalChildCell_succ s (3*row+2)
  have four := physicalChildCell_succ s (3*row+3)
  simp [cachedRow,readContextRowCode,Function.iterate_succ_apply',arithmeticStep,hp,hl,ncur,rcur,stride,
    ← two,← three,← four,← physicalChildCell_succ s row,show 3*(row+1)+1 = 3*row+4 by omega]
  constructor
  · intro j hj; simp [Function.update_apply] <;> split_ifs <;> omega
  · intro j hj; simp [Function.update_apply,hj]

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1),
    let t := (arithmeticStep schedulerPackedInsert)^[14] s
    let count := s.nm 0
    let row := exactOutputHead count
    t.pc = 14 ∧ t.halted = false ∧
      t.nm = Function.update (Function.update (Function.update (Function.update
        (Function.update s.nm row (s.nr 3)) (row+1) (s.nr 8)) (row+1+1) (s.nr 9))
        (s.nr 30) (count+1)) 0 (count+1) ∧
      t.rm = Function.update s.rm count (s.rr 0)) ∧
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1),
    let t := (arithmeticStep schedulerPackedDelete)^[28] s
    let tail := s.nm 0-1
    let pos := s.nm (s.nr 30)
    let tailHead := exactOutputHead tail
    let dest := exactOutputHead (pos-1)
    t.pc = 28 ∧ t.halted = false ∧
      t.nm = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s.nm dest (s.nm tailHead)) (dest+1) (s.nm (tailHead+1)))
        (dest+1+1) (s.nm (tailHead+1+1))) (s.nr 32) pos) 0 tail) (s.nr 30) 0 ∧
      t.rm = Function.update s.rm (pos-1) (s.rm tail)) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1)
    (outside : 3*(s.nm 0+1) < s.nr 30),
    readOutput ((arithmeticStep schedulerPackedInsert)^[14] s) =
      readOutput s ++ [⟨s.nr 3,s.nr 8,s.nr 9,s.rr 0⟩]) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1)
    (slot : ℕ) (pos : s.nm (s.nr 30) = slot+1) (inside : slot < s.nm 0)
    (outsideVictim : 3*s.nm 0 < s.nr 30) (outsideTail : 3*s.nm 0 < s.nr 32),
    let t := (arithmeticStep schedulerPackedDelete)^[28] s
    (readOutput t).length = s.nm 0-1 ∧
      ∀ i < s.nm 0-1,
        (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) ∧
  (∀ (s : ArithmeticState),
    packedView ((arithmeticStep scratchPackedInsert)^[14] s) =
       (arithmeticStep schedulerPackedInsert)^[14] (packedView s)) ∧
  (∀ (s : ArithmeticState),
    packedView ((arithmeticStep scratchPackedDelete)^[28] s) =
       (arithmeticStep schedulerPackedDelete)^[28] (packedView s)) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 64 = 0) (one : s.nr 65 = 1)
    (outside : 3*(s.nm 0+1) < s.nr 94),
    readOutput ((arithmeticStep scratchPackedInsert)^[14] s) =
      readOutput s ++ [⟨s.nr 67,s.nr 72,s.nr 73,s.rr 64⟩]) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 64 = 0) (one : s.nr 65 = 1)
    (slot : ℕ) (pos : s.nm (s.nr 94) = slot+1) (inside : slot < s.nm 0)
    (outsideVictim : 3*s.nm 0 < s.nr 94) (outsideTail : 3*s.nm 0 < s.nr 96),
    let t := (arithmeticStep scratchPackedDelete)^[28] s
    (readOutput t).length = s.nm 0-1 ∧
      ∀ i < s.nm 0-1,
        (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) ∧
  (∀ (s : ArithmeticState) (delete : Bool) (j : ℕ) (h : j < 64),
    let code := if delete then scratchPackedDelete else scratchPackedInsert
    let t := (arithmeticStep code)^[if delete then 28 else 14] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j) ∧
  (∀ (s : ArithmeticState) (bank : Bool) (address : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep (recordChildStoreCode bank address))^[5] s
    t.pc = 5 ∧ t.halted = false ∧ t.nr 40 = s.nr 40+2*s.nr 41 ∧
      t.nm = Function.update (Function.update s.nm (s.nr 40) (s.nr (64+address)))
        (s.nr 40+s.nr 41) (if bank then 1 else 0) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧ (∀ j, j ≠ 40 → j ≠ 42 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (pc i : ℕ) {edge : Edge}
    (h : (readOutput (activeChildState s pc))[i]? = some edge),
    s.nm (physicalChildCell s (3*i+1)) = edge.id ∧
      s.nm (physicalChildCell s (3*i+2)) = edge.u ∧
      s.nm (physicalChildCell s (3*i+3)) = edge.v ∧
      s.rm (physicalChildCell s i) = edge.weight) ∧
  (∀ (s : ArithmeticState) (i k : ℕ),
    physicalChildCell s (i+k) = physicalChildCell s i + k*(2*2^s.nr 2)) ∧
  (∀ (s : ArithmeticState) (pc row : ℕ) (hp : s.pc = 0)
    (hl : s.halted = false) (ncur : s.nr 10 = physicalChildCell s (3*row+1))
    (rcur : s.nr 11 = physicalChildCell s row) (stride : s.nr 12 = 2*2^s.nr 2)
    (inside : row < (readOutput (activeChildState s pc)).length),
    let t := (arithmeticStep readContextRowCode)^[8] s
    cachedRow t = (readOutput (activeChildState s pc))[row] ∧ t.pc = 8 ∧ t.halted = false ∧
      t.nr 10 = physicalChildCell s (3*(row+1)+1) ∧ t.nr 11 = physicalChildCell s (row+1) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, j < 10 ∨ 15 < j → t.nr j = s.nr j) ∧ (∀ j ≠ 13, t.rr j = s.rr j)) :=
  ⟨@schedulerPackedInsert_correct,
    @schedulerPackedDelete_correct,
    @schedulerPackedInsert_readOutput,
    @schedulerPackedDelete_readOutput,
    @scratchPackedInsert_projects,
    @scratchPackedDelete_projects,
    @scratchPackedInsert_readOutput,
    @scratchPackedDelete_readOutput,
    @scratchPacked_preservesCoordinator,
    @recordChildStore_correct,
    @readContextOutput_fields,
    @physicalChildCell_add,
    @readContextRow_correct⟩

#print axioms solution
