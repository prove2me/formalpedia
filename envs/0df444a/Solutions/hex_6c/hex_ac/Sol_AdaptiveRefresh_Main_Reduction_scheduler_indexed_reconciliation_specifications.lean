-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_indexed_reconciliation_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T23:56:23.25648+00:00
-- url     : https://prove2.me/submissions/628af027-c2ba-4696-8d47-5e8fd20c9fff

import Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_5d.hex_5c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_packed_row_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Theorems.hex_d3.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_metadata_specifications
import Theorems.hex_74.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_store_log_specifications
import Theorems.hex_20.hex_a8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_output_specifications

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open VehicleRoutingSurvey.Routing
open private relocateKernel readIndexedRow reconcileRowInit reconcileRowSelect reconcileRowPointer readReconcileHead from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

namespace AdaptiveRefresh.Main.Reduction

private theorem ledgerRowPointer_length : ledgerRowPointerCode.length = 27 := rfl

private theorem indexedProof_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

private theorem indexedProof_relocateBranch_add : (∀ (x y : ℕ) (op : ArithmeticInstruction),
    relocateBranch x (relocateBranch y op) = relocateBranch (x+y) op) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem indexedProof_contextAddressCode_correct : (∀ (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.1

private theorem indexedProof_contextAddressCode_registers : (∀ (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg),
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.1

private theorem indexedProof_readContextRow_correct : (∀ (s : ArithmeticState) (pc row : ℕ) (hp : s.pc = 0)
    (hl : s.halted = false) (ncur : s.nr 10 = physicalChildCell s (3*row+1))
    (rcur : s.nr 11 = physicalChildCell s row) (stride : s.nr 12 = 2*2^s.nr 2)
    (inside : row < (readOutput (activeChildState s pc)).length),
    let t := (arithmeticStep readContextRowCode)^[8] s
    cachedRow t = (readOutput (activeChildState s pc))[row] ∧ t.pc = 8 ∧ t.halted = false ∧
      t.nr 10 = physicalChildCell s (3*(row+1)+1) ∧ t.nr 11 = physicalChildCell s (row+1) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, j < 10 ∨ 15 < j → t.nr j = s.nr j) ∧ (∀ j ≠ 13, t.rr j = s.rr j)) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.2.2.2.2.2

private theorem indexedProof_ledgerRowPointer_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let ticks := 2*(4*s.nr 2+6)+9
    let t := (arithmeticStep ledgerRowPointerCode)^[ticks] s
    t.pc = 27 ∧ t.halted = false ∧
      t.nr 4 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 0) 0 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → t.nr j = s.nr j)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem indexedProof_projectCachedRow_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (parents : List ℕ) (a : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (hu : s.nr 14 < parents.length) (hv : s.nr 15 < parents.length),
    let t := (arithmeticStep projectCachedRowCode)^[6] s
    let u := parents[s.nr 14]
    let v := parents[s.nr 15]
    cachedRow t = {cachedRow s with u := u,v := v} ∧ t.pc = 6 ∧ t.halted = false ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → t.nr j = s.nr j)) :=
  scheduler_child_input_specifications.{0, 0}.2.2.2.2.2.2.2.2.2.2.1

private theorem indexedProof_schedulerQuotientCode_length : (∀ (three : Bool),
    (schedulerQuotientCode three).length = 14) :=
  scheduler_child_metadata_specifications.2.2.2.2.1

private theorem ChildStoreTrace.indexedProof_replay_projected_rows : (∀ {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (trace : ChildStoreTrace s log t) (project : Edge → Option Edge),
    let rows := changedChildRows (s.nm 0) (t.nm 0) log
    let old i := (readOutput s)[i]?.bind project
    let next i := (readOutput t)[i]?.bind project
    rows.foldl (fun state row => Function.update state row (next row)) old = next) :=
  scheduler_store_log_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem indexedProof_appendLedgerOutputCode_length : (∀ (base : ℕ),
    (appendLedgerOutputCode base).length = 50) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.1

private theorem indexedProof_eraseLedgerOutputCode_length : (∀ (base : ℕ),
    (eraseLedgerOutputCode base).length = 77) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.2.2.1

theorem schedulerChildHeight_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (pc : ℕ) :
    let t := (arithmeticStep (schedulerChildHeightCode 0))^[4*s.nr 2+9] s
    t.pc = 12 ∧ t.halted = false ∧
      t.nr 36 = (readOutput (activeChildState s pc)).length ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 6 < j) → j ≠ 36 → t.nr j = s.nr j) := by
  let f := arithmeticStep (schedulerChildHeightCode 0)
  let ticks := 4*s.nr 2+6
  let start : List ArithmeticInstruction := [.natConst 0 1,.natAdd 0 56 0]
  let u : ArithmeticState := {s with pc := 0,nr := Function.update s.nr 0 (s.nr 56+1)}
  have init : f^[2] s = shiftPC 2 u := by
    have g0 : (schedulerChildHeightCode 0)[0]? = some (.natConst 0 1) := rfl
    have g1 : (schedulerChildHeightCode 0)[1]? = some (.natAdd 0 56 0) := rfl
    simp [f,u,shiftPC,hp,hl,g0,g1,arithmeticStep,Function.iterate_succ_apply']
  let v := (arithmeticStep contextAddressCode)^[ticks] u
  have bits : u.nr 2 = s.nr 2 := by simp [u]
  obtain ⟨pos,live,address,nat,real,_,rr⟩ := indexedProof_contextAddressCode_correct [] u rfl hl
  simp only [List.append_nil,bits] at pos live address nat real rr
  change v.pc = 9 at pos
  change v.halted = false at live
  have source : v.nr 4 = physicalChildCell s 0 := by
    change v.nr 4 = _ at address
    rw [address]
    simp [u,physicalChildCell,childDataCell]
  have calcCell := indexedProof_relocateBranch_liveRun start contextAddressCode [.natLoad 36 4] u ticks live
  change f^[ticks] (shiftPC 2 u) = shiftPC 2 v at calcCell
  have preserved (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 6 < j) : v.nr j = s.nr j := by
    have ne : j ≠ 0 := by omega
    simpa only [u,Function.update_of_ne ne] using (indexedProof_contextAddressCode_registers u ticks j (by omega)).1
  let size := (readOutput (activeChildState s pc)).length
  have sizeAt : v.nm (v.nr 4) = size := by
    change v.nm = s.nm at nat
    rw [source,nat]
    simp [size,readOutput,activeChildState,contextBankView,physicalChildCell]
  have finish : f (shiftPC 2 v) =
      {v with pc := 12,nr := Function.update v.nr 36 size} := by
    have g : (schedulerChildHeightCode 0)[11]? = some (.natLoad 36 4) := rfl
    simp [f,shiftPC,arithmeticStep,pos,live,g,sizeAt]
  change let t := f^[4*s.nr 2+9] s; _
  dsimp only
  rw [show 4*s.nr 2+9 = 1+(ticks+2) by omega,Function.iterate_add_apply f 1 (ticks+2),
    Function.iterate_add_apply f ticks 2,Function.iterate_one,init,calcCell,finish]
  refine ⟨rfl,live,by simp [size],nat,real,rr,?_⟩
  intro j h ne
  simpa [Function.update_of_ne ne] using preserved j h

set_option maxHeartbeats 850000 in
private theorem readIndexedRow_correct (s : ArithmeticState) (childPC : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (stride : s.nr 61 = 2*2^s.nr 2)
    (row : s.nr 34 < (readOutput (activeChildState s childPC)).length) :
    let t := (arithmeticStep (readIndexedRow 0))^[8*s.nr 2+36] s
    t.pc = 42 ∧ t.halted = false ∧ cachedRow t = (readOutput (activeChildState s childPC))[s.nr 34]'row ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ (∀ j, j = 1 ∨ j = 2 ∨ 16 ≤ j → t.nr j = s.nr j) := by
  let f := arithmeticStep (readIndexedRow 0)
  let i := s.nr 34
  let ticks := 4*s.nr 2+6
  let pre : List ArithmeticInstruction := [.natConst 8 1,.natAdd 0 34 34,.natAdd 0 0 8,.natAdd 0 56 0]
  let middle : List ArithmeticInstruction :=
    [.natConst 8 0,.natAdd 11 4 8,.natConst 8 1,.natAdd 0 34 34,.natAdd 0 0 34,.natAdd 0 0 8,
      .natAdd 0 0 0,.natAdd 0 0 8,.natAdd 0 56 0]
  let tail : List ArithmeticInstruction := [.natConst 8 0,.natAdd 10 4 8,.natAdd 12 61 8]
  let qRegs := Function.update (Function.update s.nr 8 1) 0 (s.nr 56+childDataCell i)
  let q : ArithmeticState := {s with pc := 0, nr := qRegs}
  have first : f^[4] s = shiftPC 4 q := by
    simp [f,readIndexedRow,q,qRegs,i,childDataCell,shiftPC,hp,hl,arithmeticStep,Function.iterate_succ_apply',Nat.two_mul]
  let r := (arithmeticStep contextAddressCode)^[ticks] q
  obtain ⟨rc,rl,ra,rn,rr,_,_⟩ := indexedProof_contextAddressCode_correct [] q rfl hl
  simp only [List.append_nil,show q.nr 2 = s.nr 2 from rfl] at rc rl ra rn rr
  change r.pc = 9 at rc
  change r.halted = false at rl
  have realAddress : r.nr 4 = physicalChildCell s i := by
    change r.nr 4 = _ at ra
    rw [ra]
    simp [q,qRegs,physicalChildCell]
  have rReg (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 7 ≤ j) (diff : j ≠ 8) : r.nr j = s.nr j := by
    have keep := (indexedProof_contextAddressCode_registers q ticks j (by omega)).1
    change r.nr j = q.nr j at keep
    rw [keep]
    simp [q,qRegs,diff,Function.update_of_ne (by omega : j ≠ 0)]
  let preNat := pre ++ relocateKernel 4 contextAddressCode ++ middle
  let final := tail ++ readContextRowCode
  have atReal := indexedProof_relocateBranch_liveRun pre contextAddressCode
    (middle ++ relocateKernel 22 contextAddressCode ++ final) q ticks rl
  have realShape : pre ++ contextAddressCode.map (relocateBranch pre.length) ++
      (middle ++ relocateKernel 22 contextAddressCode ++ final) = readIndexedRow 0 := rfl
  rw [realShape] at atReal
  change f^[ticks] (shiftPC 4 q) = shiftPC 4 r at atReal
  let vRegs := Function.update (Function.update (Function.update r.nr 11 (physicalChildCell s i)) 8 1) 0
    (s.nr 56+childDataCell (3*i+1))
  let v := {r with pc := 0,nr := vRegs}
  have prepareNat : f^[9] (shiftPC 4 r) = shiftPC 22 v := by
    let code := readIndexedRow 0
    have g0 : code[13]? = some (.natConst 8 0) := rfl
    have g1 : code[14]? = some (.natAdd 11 4 8) := rfl
    have g2 : code[15]? = some (.natConst 8 1) := rfl
    have g3 : code[16]? = some (.natAdd 0 34 34) := rfl
    have g4 : code[17]? = some (.natAdd 0 0 34) := rfl
    have g5 : code[18]? = some (.natAdd 0 0 8) := rfl
    have g6 : code[19]? = some (.natAdd 0 0 0) := rfl
    have g7 : code[20]? = some (.natAdd 0 0 8) := rfl
    have g8 : code[21]? = some (.natAdd 0 56 0) := rfl
    change (arithmeticStep code)^[9] (shiftPC 4 r) = _
    simp [v,vRegs,arithmeticStep,shiftPC,rc,rl,g0,g1,g2,g3,g4,g5,g6,g7,g8,rReg 34 (by omega) (by decide),
      rReg 56 (by omega) (by decide),realAddress,Function.iterate_succ_apply',childDataCell,i] <;>
      (funext j; simp [Function.update_apply]; split_ifs <;> omega)
  have vReg (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 16 ≤ j) : v.nr j = s.nr j := by
    simp [v,vRegs,rReg j (by omega) (by omega),Function.update_of_ne (by omega : j ≠ 0),
      Function.update_of_ne (by omega : j ≠ 8),Function.update_of_ne (by omega : j ≠ 11)]
  let w := (arithmeticStep contextAddressCode)^[ticks] v
  obtain ⟨wc,wl,wa,wn,wr,_,_⟩ := indexedProof_contextAddressCode_correct [] v rfl rl
  simp only [List.append_nil,vReg 2 (by omega)] at wc wl wa wn wr
  change w.pc = 9 at wc
  change w.halted = false at wl
  have wReg (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 7 ≤ j) : w.nr j = v.nr j := by
    simpa only [vReg 2 (by omega)] using (indexedProof_contextAddressCode_registers v (4*v.nr 2+6) j (by omega)).1
  have natAddress : w.nr 4 = physicalChildCell s (3*i+1) := by
    change w.nr 4 = _ at wa
    rw [wa,vReg 1 (by omega)]
    simp [v,vRegs,physicalChildCell]
  have atNat := indexedProof_relocateBranch_liveRun preNat contextAddressCode final v ticks wl
  have natShape : preNat ++ contextAddressCode.map (relocateBranch preNat.length) ++ final = readIndexedRow 0 := rfl
  rw [natShape] at atNat
  change f^[ticks] (shiftPC 22 v) = shiftPC 22 w at atNat
  let readyRegs := Function.update (Function.update (Function.update w.nr 8 0) 10 (physicalChildCell s (3*i+1)))
    12 (s.nr 61)
  let ready := {w with pc := 0,nr := readyRegs}
  have setPointers : f^[3] (shiftPC 22 w) = shiftPC 34 ready := by
    let code := readIndexedRow 0
    have g0 : code[31]? = some (.natConst 8 0) := rfl
    have g1 : code[32]? = some (.natAdd 10 4 8) := rfl
    have g2 : code[33]? = some (.natAdd 12 61 8) := rfl
    change (arithmeticStep code)^[3] (shiftPC 22 w) = _
    simp [ready,readyRegs,arithmeticStep,shiftPC,wc,wl,g0,g1,g2,natAddress,wReg 61 (by omega),vReg 61 (by omega),
      Function.iterate_succ_apply']
  have readyN : ready.nm = s.nm := wn.trans rn
  have readyR : ready.rm = s.rm := wr.trans rr
  have readyReg (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 16 ≤ j) : ready.nr j = s.nr j := by
    simp [ready,readyRegs,wReg j (by omega),vReg j h,Function.update_of_ne (by omega : j ≠ 8),
      Function.update_of_ne (by omega : j ≠ 10),Function.update_of_ne (by omega : j ≠ 12)]
  have sameOutput : readOutput (activeChildState ready childPC) = readOutput (activeChildState s childPC) := by
    simp [readOutput,activeChildState,contextBankView,readyN,readyR,readyReg 1 (by omega),readyReg 2 (by omega),
      readyReg 56 (by omega)]
  have ptrN : ready.nr 10 = physicalChildCell ready (3*i+1) := by
    unfold physicalChildCell
    rw [readyReg 1 (by omega),readyReg 2 (by omega),readyReg 56 (by omega)]
    simp [ready,readyRegs,physicalChildCell]
  have ptrR : ready.nr 11 = physicalChildCell ready i := by
    change w.nr 11 = _
    rw [wReg 11 (by omega)]
    unfold physicalChildCell
    rw [readyReg 1 (by omega),readyReg 2 (by omega),readyReg 56 (by omega)]
    simp [v,vRegs,physicalChildCell]
  obtain ⟨output,readPC,readLive,_,_,memN,memR,regs,_⟩ := indexedProof_readContextRow_correct ready childPC i rfl wl
    ptrN ptrR (by rw [readyReg 2 (by omega)]; exact stride) (by simpa only [sameOutput] using row)
  let beforeRead := preNat ++ relocateKernel 22 contextAddressCode ++ tail
  have readRun := indexedProof_relocateBranch_liveRun beforeRead readContextRowCode [] ready 8 readLive
  change f^[8] (shiftPC 34 ready) = shiftPC 34 ((arithmeticStep readContextRowCode)^[8] ready) at readRun
  change let t := f^[8*s.nr 2+36] s; _
  dsimp only
  rw [show 8*s.nr 2+36 = 8+(3+(ticks+(9+(ticks+4)))) by omega,
    Function.iterate_add_apply f 8,Function.iterate_add_apply f 3,
    Function.iterate_add_apply f ticks,Function.iterate_add_apply f 9,Function.iterate_add_apply f ticks,
    first,atReal,prepareNat,atNat,setPointers,readRun]
  refine ⟨congrArg (34+·) readPC,readLive,?_,memN.trans readyN,memR.trans readyR,
    fun j hj => (regs j (by omega)).trans (readyReg j hj)⟩
  change cachedRow ((arithmeticStep readContextRowCode)^[8] ready) = _
  simpa only [sameOutput] using output

/-- Resolve the row's dictionary entry and read its old packed position. -/
private theorem reconcileRowPointer_correct (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false) :
    let t := (arithmeticStep (reconcileRowPointer 0))^[8*s.nr 2+26] s
    let address := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 34+1) 0
    t.pc = 32 ∧ t.halted = false ∧ t.nr 44 = address ∧ t.nr 46 = s.nm address ∧ t.nr 8 = 0 ∧
    t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 8 < j → j ≠ 44 → j ≠ 46 → t.nr j = s.nr j) := by
  let f := arithmeticStep (reconcileRowPointer 0)
  let localRegs := Function.update (Function.update s.nr 8 1) 0 (s.nr 34+1)
  let v := {s with pc := 0, nr := localRegs}
  let ticks := 2*(4*s.nr 2+6)+9
  let address := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 34+1) 0
  have setup : f^[2] s = shiftPC 2 v := by
    simp [f,reconcileRowPointer,reconcileRowInit,v,localRegs,arithmeticStep,
      Function.iterate_succ_apply',hp,live,shiftPC]
  let w := (arithmeticStep ledgerRowPointerCode)^[ticks] v
  obtain ⟨pos,alive,pointer,memNat,memReal,regsReal,preserve⟩ := indexedProof_ledgerRowPointer_correct v rfl live
  have bits : v.nr 2 = s.nr 2 := rfl
  simp only [bits] at pos alive pointer memNat memReal regsReal preserve
  have location : w.nr 4 = address := by
    change w.nr 4 = ledgerRowAddress (s.nr 2) (v.nr 56) (v.nr 1) (v.nr 0) 0 at pointer
    exact pointer
  have locate := indexedProof_relocateBranch_liveRun reconcileRowInit ledgerRowPointerCode reconcileRowSelect v ticks alive
  change f^[ticks] (shiftPC 2 v) = shiftPC 2 w at locate
  have word0 : (reconcileRowPointer 0)[29]? = some (.natConst 8 0) := rfl
  have word1 : (reconcileRowPointer 0)[30]? = some (.natAdd 44 4 8) := rfl
  have word2 : (reconcileRowPointer 0)[31]? = some (.natLoad 46 44) := rfl
  have exit : w.pc = 27 := pos
  have running : w.halted = false := alive
  have keep (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 8 < j) : w.nr j = s.nr j :=
    (preserve j safe).trans (by simp [v,localRegs,Function.update_of_ne (by omega : j ≠ 0),
      Function.update_of_ne (by omega : j ≠ 8)])
  change let result := f^[8*s.nr 2+26] s; _
  dsimp only
  rw [show 8*s.nr 2+26 = 3+(ticks+2) by omega,Function.iterate_add_apply f 3 (ticks+2),
    Function.iterate_add_apply f ticks 2,setup,locate]
  have hn : w.nm = s.nm := memNat
  have hr : w.rm = s.rm := memReal
  have hrr : w.rr = s.rr := regsReal
  simp [f,arithmeticStep,shiftPC,exit,running,location,word0,word1,word2,Function.iterate_succ_apply',hn,hr,hrr,address]
  refine ⟨keep 1 (by simp),keep 2 (by simp),?_⟩
  intro j hj h44 h46
  simp [h44,h46,Function.update_of_ne (by omega : j ≠ 8),keep j (by omega)]

private theorem readIndexedRow_relocate (base : ℕ) :
    (readIndexedRow 0).map (relocateBranch base) = readIndexedRow base := by
  simp only [readIndexedRow,relocateKernel,List.map_append,List.map_map,Function.comp_def,indexedProof_relocateBranch_add,
    readContextRowCode,List.map_cons,List.map_nil,Nat.zero_add]
  simp only [relocateBranch]
  rfl

private theorem reconcileRowPointer_relocate (base : ℕ) :
    (reconcileRowPointer 0).map (relocateBranch base) = reconcileRowPointer base := by
  simp only [reconcileRowPointer,reconcileRowInit,reconcileRowSelect,relocateKernel,List.map_append,List.map_map,
    Function.comp_def,indexedProof_relocateBranch_add,List.map_cons,List.map_nil,Nat.zero_add]
  simp only [relocateBranch]
  rfl

/-- The first 32 words resolve the ledger position while leaving the
packed output and all child banks untouched. -/
theorem reconcileIndexedRow_lookup (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length) (live : s.halted = false) :
    let f := arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post)
    let t := f^[8*s.nr 2+26] s
    let address := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 34+1) 0
    t.pc = pre.length+32 ∧ t.halted = false ∧ t.nr 44 = address ∧
    t.nr 46 = s.nm address ∧ t.nr 8 = 0 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 8 < j → j ≠ 44 → j ≠ 46 → t.nr j = s.nr j) := by
  let u := {s with pc := 0}
  let ticks := 8*s.nr 2+26
  have entered : shiftPC pre.length u = s := by
    cases s
    simp_all [u,shiftPC]
  obtain ⟨pos,alive,address,packed,zero,nat,real,reals,keep⟩ := reconcileRowPointer_correct u rfl live
  let block := reconcileIndexedRowCode pre.length next
  let lookup := reconcileRowPointer pre.length
  have drop : block = lookup ++ block.drop lookup.length := by
    simp [block,reconcileIndexedRowCode,lookup,List.append_assoc]
  have execution := indexedProof_relocateBranch_liveRun pre (reconcileRowPointer 0) (block.drop lookup.length++post) u ticks alive
  have joined : pre ++ lookup ++ (block.drop lookup.length++post) = pre ++ block ++ post := by
    conv_rhs => rw [drop]
    simp only [List.append_assoc]
  rw [entered,reconcileRowPointer_relocate,show reconcileRowPointer pre.length = lookup from rfl,joined] at execution
  dsimp only
  rw [show (arithmeticStep (pre ++ block ++ post))^[ticks] s = _ from
    by simpa only [List.append_assoc] using execution]
  exact ⟨congrArg (pre.length+·) pos,alive,address,packed,zero,nat,real,reals,keep⟩

/-- Read and contract the new row. The program following this block
only needs to test endpoint equality and append a non-loop row. -/
theorem reconcileIndexedRow_project (pre post : List ArithmeticInstruction) (s : ArithmeticState) (childPC : ℕ)
    (pc : s.pc = pre.length) (live : s.halted = false) (stride : s.nr 61 = 2*2^s.nr 2)
    (row : s.nr 34 < (readOutput (activeChildState s childPC)).length)
    (parents : List ℕ) (a : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (hu : ((readOutput (activeChildState s childPC))[s.nr 34]'row).u < parents.length)
    (hv : ((readOutput (activeChildState s childPC))[s.nr 34]'row).v < parents.length) :
    let f := arithmeticStep (pre ++ readIndexedRow pre.length ++ projectCachedRowCode ++ post)
    let t := f^[8*s.nr 2+42] s
    let edge := (readOutput (activeChildState s childPC))[s.nr 34]'row
    cachedRow t = {edge with u := parents[edge.u]'hu,v := parents[edge.v]'hv} ∧
    t.pc = pre.length+48 ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 16 ≤ j → t.nr j = s.nr j) := by
  let initial := {s with pc := 0}
  let ticks := 8*s.nr 2+36
  let q := (arithmeticStep (readIndexedRow 0))^[ticks] initial
  let front := pre ++ readIndexedRow pre.length
  let code := front ++ projectCachedRowCode ++ post
  let f := arithmeticStep code
  have frontLength : front.length = pre.length+42 := by
    simp [front,readIndexedRow,relocateKernel,contextAddressCode,readContextRowCode]
  obtain ⟨qPos,qLive,qRow,qNat,qReal,qKeep⟩ := readIndexedRow_correct initial childPC rfl live stride row
  have entered : shiftPC pre.length initial = s := by
    cases s
    simp_all [initial,shiftPC]
  have read := indexedProof_relocateBranch_liveRun pre (readIndexedRow 0) (projectCachedRowCode++post) initial ticks qLive
  rw [entered,readIndexedRow_relocate] at read
  let u := {q with pc := 0}
  have first : f^[ticks] s = shiftPC front.length u := by
    have address : shiftPC pre.length q = shiftPC front.length u := by
      simp [u,shiftPC,frontLength,show q.pc = 42 from qPos]
    rw [← address]
    simpa only [f,code,front,List.append_assoc] using read
  have parentInput : ChildArray u.nm (u.nr 19+4) parents.length parents := by
    change ChildArray q.nm (q.nr 19+4) parents.length parents
    rw [show q.nm = s.nm from qNat,show q.nr 19 = s.nr 19 from qKeep 19 (by omega)]
    exact a
  have hu' : u.nr 14 < parents.length := by
    have label := congrArg Edge.u qRow
    change u.nr 14 = ((readOutput (activeChildState s childPC))[s.nr 34]'row).u at label
    rwa [label]
  have hv' : u.nr 15 < parents.length := by
    have label := congrArg Edge.v qRow
    change u.nr 15 = ((readOutput (activeChildState s childPC))[s.nr 34]'row).v at label
    rwa [label]
  obtain ⟨projected,target,alive,nat,real,_,keep⟩ := indexedProof_projectCachedRow_correct u rfl qLive parents parentInput hu' hv'
  have unmoved : projectCachedRowCode.map (relocateBranch front.length) = projectCachedRowCode := rfl
  have last := indexedProof_relocateBranch_liveRun front projectCachedRowCode post u 6 alive
  rw [unmoved] at last
  have composed : f^[8*s.nr 2+42] s = shiftPC front.length ((arithmeticStep projectCachedRowCode)^[6] u) := by
    rw [show 8*s.nr 2+42 = 6+ticks by dsimp [ticks]; omega,Function.iterate_add_apply f,first]
    exact last
  dsimp only
  rw [show (arithmeticStep (pre ++ readIndexedRow pre.length ++ projectCachedRowCode ++ post))^[8*s.nr 2+42] s = _
    from composed]
  refine ⟨?_,by rw [show (shiftPC front.length ((arithmeticStep projectCachedRowCode)^[6] u)).pc =
      front.length+((arithmeticStep projectCachedRowCode)^[6] u).pc from rfl,target,frontLength],
    alive,nat.trans qNat,real.trans qReal,?_⟩
  · change cachedRow ((arithmeticStep projectCachedRowCode)^[6] u) = _
    have prior : cachedRow u = (readOutput (activeChildState s childPC))[s.nr 34]'row := qRow
    have fromU : u.nr 14 = ((readOutput (activeChildState s childPC))[s.nr 34]'row).u :=
      congrArg Edge.u prior
    have fromV : u.nr 15 = ((readOutput (activeChildState s childPC))[s.nr 34]'row).v :=
      congrArg Edge.v prior
    simpa only [prior,fromU,fromV] using projected
  · intro j safe
    exact (keep j (by omega) (by omega) (by omega) (by omega)).trans (qKeep j safe)

theorem reconcileLogRow_correct (height : ℕ) (bank : Bool) (address : ℕ) :
    reconcileLogRow height (2*address+(if bank then 1 else 0)) =
      (markedChildRow (bank,address)).filter (fun i => decide (i < height)) := by
  cases bank with
  | false =>
    have half : (2*address)/2 = address := by omega
    by_cases small : 2*address ≤ 6*height
    · simp [reconcileLogRow,markedChildRow,Option.filter,half,small]
      split <;> simp_all
    · have positive : address ≠ 0 := by omega
      have past : ¬ (address-1)/3 < height := by omega
      simp [reconcileLogRow,markedChildRow,Option.filter,half,small,positive,past]
  | true =>
    have half : (2*address+1)/2 = address := by omega
    by_cases small : 2*address+1 ≤ 6*height
    · simp [reconcileLogRow,markedChildRow,Option.filter,half,small,show ¬ 2*address+1 ≤ 2*address by omega]
    · have past : ¬ address < height := by omega
      simp [reconcileLogRow,markedChildRow,Option.filter,half,small,past]

/-- Records that decode beyond both heights are inert for every
intermediate row table in the reconciliation. -/
theorem replay_projected_rows_filtered {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (trace : ChildStoreTrace s log t) (project : Edge → Option Edge) :
    let height := max (s.nm 0) (t.nm 0)
    let rows := List.range' (min (s.nm 0) (t.nm 0)) (height-min (s.nm 0) (t.nm 0)) ++
      log.filterMap (fun raw => reconcileLogRow height (2*raw.2+(if raw.1 then 1 else 0)))
    let old i := (readOutput s)[i]?.bind project
    let next i := (readOutput t)[i]?.bind project
    rows.foldl (fun state row => Function.update state row (next row)) old = next := by
  dsimp only
  let height := max (s.nm 0) (t.nm 0)
  let rows := changedChildRows (s.nm 0) (t.nm 0) log
  let filtered := List.range' (min (s.nm 0) (t.nm 0)) (height-min (s.nm 0) (t.nm 0)) ++
    log.filterMap (fun raw => reconcileLogRow height (2*raw.2+(if raw.1 then 1 else 0)))
  have mem (i : ℕ) (inside : i < height) : i ∈ filtered ↔ i ∈ rows := by
    simp only [filtered,rows,changedChildRows,List.mem_append,List.mem_filterMap]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨⟨bank,address⟩,member,lookup⟩
      refine ⟨(bank,address),member,?_⟩
      rw [reconcileLogRow_correct] at lookup
      cases h : markedChildRow (bank,address) <;> simp_all
    · rintro ⟨⟨bank,address⟩,member,lookup⟩
      exact ⟨(bank,address),member,by simp [reconcileLogRow_correct,lookup,inside]⟩
  have value {α : Type} (before after : ℕ → Option α) (indices : List ℕ) (i : ℕ) :
      (indices.foldl (fun acc j => Function.update acc j (after j)) before) i =
        if i ∈ indices then after i else before i := by
    induction indices generalizing before with
    | nil => simp
    | cons j rest ih =>
      simp only [List.foldl_cons,ih,List.mem_cons,Function.update_apply]
      by_cases same : i = j <;> simp [same]
  change filtered.foldl _ _ = _
  funext i
  have selected := @value Edge (fun j => (readOutput s)[j]?.bind project)
    (fun j => (readOutput t)[j]?.bind project) filtered i
  refine selected.trans ?_
  by_cases inside : i < height
  · by_cases included : i ∈ rows
    · rw [if_pos ((mem i inside).mpr included)]
    · have resolved := congrFun (trace.indexedProof_replay_projected_rows project) i
      have selectedRows := @value Edge (fun j => (readOutput s)[j]?.bind project)
        (fun j => (readOutput t)[j]?.bind project) rows i
      rw [if_neg (fun h => included ((mem i inside).mp h))]
      simpa only [if_neg included] using selectedRows.symm.trans resolved
  · have outS : ¬ i < (readOutput s).length := by simp [readOutput]; dsimp [height] at inside; omega
    have outT : ¬ i < (readOutput t).length := by simp [readOutput]; dsimp [height] at inside; omega
    simp [List.getElem?_eq_none (Nat.le_of_not_gt outS),List.getElem?_eq_none (Nat.le_of_not_gt outT)]

theorem reconcileIndexedRow_length (base next : ℕ) : (reconcileIndexedRowCode base next).length = 213 := by
  simp [reconcileIndexedRowCode,reconcileRowPointer,reconcileRowInit,reconcileRowSelect,
    relocateKernel,readIndexedRow,ledgerRowPointer_length,
    indexedProof_eraseLedgerOutputCode_length,indexedProof_appendLedgerOutputCode_length,contextAddressCode,readContextRowCode,
    projectCachedRowCode]

theorem reconcileIndexedRow_select (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+32) (live : s.halted = false) (zero : s.nr 8 = 0) :
    arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post) s =
      {s with pc := if s.nr 46 = 0 then pre.length+110 else pre.length+33} := by
  let block := reconcileIndexedRowCode pre.length next
  have g : (pre ++ block ++ post)[s.pc]? = some (.natBranch 46 8 (pre.length+110) (pre.length+33)) := by
    rw [pc,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [block,reconcileIndexedRow_length])]
    simp only [block]
    rfl
  change arithmeticStep (pre ++ block ++ post) s = _
  simp only [arithmeticStep,g,live,Bool.false_eq_true,if_false,zero,Nat.le_zero]

theorem reconcileIndexedRow_afterErase (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+110) (live : s.halted = false) :
    (arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post))^[2] s =
      {s with
        pc := if s.nr 36 ≤ s.nr 34 then next else pre.length+112
        nr := Function.update s.nr 8 1} := by
  let block := reconcileIndexedRowCode pre.length next
  have fetch {i : ℕ} (hi : i < 213) : (pre ++ block ++ post)[pre.length+i]? = block[i]? := by
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [block,reconcileIndexedRow_length] using hi)]
  have a : (pre ++ block ++ post)[pre.length+110]? = some (.natConst 8 1) :=
    (fetch (i := 110) (by decide)).trans rfl
  have b : (pre ++ block ++ post)[pre.length+111]? = some (.natBranch 36 34 next (pre.length+112)) :=
    (fetch (i := 111) (by decide)).trans rfl
  change (arithmeticStep (pre ++ block ++ post))^[2] s = _
  simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,arithmeticStep,
    pc,live,Bool.false_eq_true,if_false,a,b,Function.update_of_ne (by decide : 36 ≠ 8),
    Function.update_of_ne (by decide : 34 ≠ 8)]

theorem reconcileIndexedRow_afterProject (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+160) (live : s.halted = false) :
    let ticks := if s.nr 14 ≤ s.nr 15 then 2 else 1
    (arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post))^[ticks] s =
      {s with pc := if s.nr 14 = s.nr 15 then next else pre.length+162} := by
  let block := reconcileIndexedRowCode pre.length next
  have fetch {i : ℕ} (hi : i < 213) : (pre ++ block ++ post)[pre.length+i]? = block[i]? := by
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [block,reconcileIndexedRow_length] using hi)]
  have a : (pre ++ block ++ post)[pre.length+160]? = some (.natBranch 14 15 (pre.length+161) (pre.length+162)) :=
    (fetch (i := 160) (by decide)).trans rfl
  have b : (pre ++ block ++ post)[pre.length+161]? = some (.natBranch 15 14 next (pre.length+162)) :=
    (fetch (i := 161) (by decide)).trans rfl
  change (arithmeticStep (pre ++ block ++ post))^[if s.nr 14 ≤ s.nr 15 then 2 else 1] s = _
  by_cases order : s.nr 14 ≤ s.nr 15
  · have same : s.nr 15 ≤ s.nr 14 ↔ s.nr 14 = s.nr 15 := by omega
    simp only [if_pos order,Function.iterate_succ_apply',Function.iterate_zero,id_eq,arithmeticStep,
      pc,live,Bool.false_eq_true,if_false,if_true,a,b,order,same]
  · have different : s.nr 14 ≠ s.nr 15 := by omega
    simp only [if_neg order,if_neg different,Function.iterate_succ_apply',Function.iterate_zero,
      id_eq,arithmeticStep,pc,live,Bool.false_eq_true,if_false,a,order]

theorem schedulerReconcileCode_length (base dispatch : ℕ) : (schedulerReconcileCode base dispatch).length = 330 := by
  simp [schedulerReconcileCode,schedulerChildHeightCode,readReconcileHead,relocateKernel,contextAddressCode,
    ledgerRowPointer_length,indexedProof_schedulerQuotientCode_length,reconcileIndexedRow_length]

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (pc : ℕ),
    let t := (arithmeticStep (schedulerChildHeightCode 0))^[4*s.nr 2+9] s
    t.pc = 12 ∧ t.halted = false ∧
      t.nr 36 = (readOutput (activeChildState s pc)).length ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 6 < j) → j ≠ 36 → t.nr j = s.nr j)) ∧
  (∀ (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length) (live : s.halted = false),
    let f := arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post)
    let t := f^[8*s.nr 2+26] s
    let address := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 34+1) 0
    t.pc = pre.length+32 ∧ t.halted = false ∧ t.nr 44 = address ∧
    t.nr 46 = s.nm address ∧ t.nr 8 = 0 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 8 < j → j ≠ 44 → j ≠ 46 → t.nr j = s.nr j)) ∧
  (∀ (pre post : List ArithmeticInstruction) (s : ArithmeticState) (childPC : ℕ)
    (pc : s.pc = pre.length) (live : s.halted = false) (stride : s.nr 61 = 2*2^s.nr 2)
    (row : s.nr 34 < (readOutput (activeChildState s childPC)).length)
    (parents : List ℕ) (a : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (hu : ((readOutput (activeChildState s childPC))[s.nr 34]'row).u < parents.length)
    (hv : ((readOutput (activeChildState s childPC))[s.nr 34]'row).v < parents.length),
    let f := arithmeticStep (pre ++ readIndexedRow pre.length ++ projectCachedRowCode ++ post)
    let t := f^[8*s.nr 2+42] s
    let edge := (readOutput (activeChildState s childPC))[s.nr 34]'row
    cachedRow t = {edge with u := parents[edge.u]'hu,v := parents[edge.v]'hv} ∧
    t.pc = pre.length+48 ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 16 ≤ j → t.nr j = s.nr j)) ∧
  (∀ (height : ℕ) (bank : Bool) (address : ℕ),
    reconcileLogRow height (2*address+(if bank then 1 else 0)) =
      (markedChildRow (bank,address)).filter (fun i => decide (i < height))) ∧
  (∀ {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (trace : ChildStoreTrace s log t) (project : Edge → Option Edge),
    let height := max (s.nm 0) (t.nm 0)
    let rows := List.range' (min (s.nm 0) (t.nm 0)) (height-min (s.nm 0) (t.nm 0)) ++
      log.filterMap (fun raw => reconcileLogRow height (2*raw.2+(if raw.1 then 1 else 0)))
    let old i := (readOutput s)[i]?.bind project
    let next i := (readOutput t)[i]?.bind project
    rows.foldl (fun state row => Function.update state row (next row)) old = next) ∧
  (∀ (base next : ℕ),
    (reconcileIndexedRowCode base next).length = 213) ∧
  (∀ (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+32) (live : s.halted = false) (zero : s.nr 8 = 0),
    arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post) s =
      {s with pc := if s.nr 46 = 0 then pre.length+110 else pre.length+33}) ∧
  (∀ (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+110) (live : s.halted = false),
    (arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post))^[2] s =
      {s with
        pc := if s.nr 36 ≤ s.nr 34 then next else pre.length+112
        nr := Function.update s.nr 8 1}) ∧
  (∀ (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+160) (live : s.halted = false),
    let ticks := if s.nr 14 ≤ s.nr 15 then 2 else 1
    (arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post))^[ticks] s =
      {s with pc := if s.nr 14 = s.nr 15 then next else pre.length+162}) ∧
  (∀ (base dispatch : ℕ),
    (schedulerReconcileCode base dispatch).length = 330) :=
  ⟨@schedulerChildHeight_correct,
    @reconcileIndexedRow_lookup,
    @reconcileIndexedRow_project,
    @reconcileLogRow_correct,
    @replay_projected_rows_filtered,
    @reconcileIndexedRow_length,
    @reconcileIndexedRow_select,
    @reconcileIndexedRow_afterErase,
    @reconcileIndexedRow_afterProject,
    @schedulerReconcileCode_length⟩

#print axioms solution
