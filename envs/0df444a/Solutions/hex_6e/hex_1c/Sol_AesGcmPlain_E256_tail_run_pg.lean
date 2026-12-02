-- Prove2me | solution 1 for AesGcmPlain.E256.tail_run_pg
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:00:20.654712+00:00
-- url     : https://prove2.me/submissions/728f39a9-4bb1-4219-8bca-580e931ab20d

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_16.hex_24.Def_PlnG000
import Theorems.hex_b7.hex_93.Thm_AesGcmDebian_montReduce_clmul_twist_eq_mul
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_57.hex_b3.Thm_AesGcmAllFw_Reach_done_pg
import Theorems.hex_8d.hex_cf.Thm_AesGcmAllFw_add_add_ofNat_pg
import Theorems.hex_8c.hex_aa.Thm_AesGcmPlain_E256_c1_step_pg
import Theorems.hex_73.hex_e5.Thm_AesGcmPlain_E256_c2_step_pg
import Theorems.hex_e2.hex_e0.Thm_AesGcmPlain_E256_c3_step_pg
import Theorems.hex_2d.hex_0c.Thm_AesGcmPlain_E256_spAligned_of_sp_pg
import Theorems.hex_9c.hex_3f.Thm_AesGcmPlain_E256_tail_start_pg
import Theorems.hex_7d.hex_c0.Thm_AesGcmPlain_acc_step_pg
import Theorems.hex_7f.hex_c9.Thm_AesGcmPlain_end_mem_pg
import Theorems.hex_ca.hex_2d.Thm_AesGcmPlain_ext8_self_pg

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.Pieces
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

/-! ## Memory facts about `write8` -/

namespace Memory

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

end Arm64
end

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.MkS
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.Exec
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

theorem fetchMem_of_v1' {prog : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : prog.fetchMem m pc = some i) : V2.fetchMem V2.isa prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold V2.fetchMem V2.decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

theorem v2_step_of_gate {cpu : V2.Cpu} {p : Program} {s : State} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i) :
    V2.Step V2.isa cpu p s (p.evalInst i s) := by
  have hx : V2.execDecoded cpu p (V2.Decoded.base (E := V2.isa) i) s = p.evalInst i s := by
    have hall : cpu.hasAll (V2.Decoded.base (E := V2.isa) i).reqs = true := hg.1
    simp only [V2.execDecoded, hall, if_true, V2.execBase]
    split
    · rename_i sysreg rt
      split
      · rename_i hm
        subst hm
        exact absurd rfl (hg.2 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, hq⟩

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, h⟩ := h; exact Reach.steps hst2 (hq _ h)

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.Program
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmAllLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmAllText.align = 32 := by unfold opensslDebianAesGcmAllText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (opensslDebianAesGcmAllLib.text.patched pl).length = 79792 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmAllLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    opensslDebianAesGcmAllText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat + 79792 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmAllText.externs) : 79792 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmAllText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmAllText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 79792) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmAllLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 79792 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmAllLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmAllLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmAllText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 79792 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : opensslDebianAesGcmAllText.relocAt? off = none) :
    opensslDebianAesGcmAllText.patchedWord pl off = opensslDebianAesGcmAllText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : opensslDebianAesGcmAllText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmAllText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.Int
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.Vec
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Run
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem gate_of_ok {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {is : List Instr}
    (h : gateOk is = true) : ∀ i ∈ is, Gate cpu i := by
  intro i hi
  simp only [gateOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i hi
  refine Gate.of_has hcpu (fun b hb => ?_) (fun rt hrt => ?_)
  · simpa using h1 b hb
  · subst hrt; simp [noMidr] at h2

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

theorem good_ldr (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.ldrSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_str (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.strSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem good_ldp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.ldpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_stp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.stpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem simdLoadRegs_status_pc (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).status = s.status ∧ (simdLoadRegs sz m n vt ea s).pc = s.pc
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    have := simdLoadRegs_status_pc sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact this

theorem writeReg64_status (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).status = s.status := by
  have := wbk_status s (some (r, x)); exact this
theorem writeReg64_pc (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).pc = s.pc := by
  have := wbk_pc s (some (r, x)); exact this

theorem good_ldpx (a b : Reg) (addr : AddrMode) : Good (.ldp .W64 false a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, h3, wbk, Memory.readSized, State.writeReg] <;> rfl
  · simp only [eff, State.advancePC, writeReg64_status, wbk_status]
  · simp only [eff, State.advancePC, writeReg64_pc, wbk_pc]

theorem good_stpx (a b : Reg) (addr : AddrMode) : Good (.stp .W64 a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, h3, wbk, Memory.writeSized] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem good_strw (t : Reg) (addr : AddrMode) : Good (.str .W32 t addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem good_multi (l q : Bool) (size : BitVec 2) (n : Nat) (rn : Reg) (post : Bool) (rm vt : BitVec 5) :
    Good (.simdLdSt1Multi l q size n rn post rm vt) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · cases l <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 <;>
      simp [execInstWithSvc, eff, h1, h2]
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_status, hp.1] <;> rfl
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_pc, hp.2] <;> rfl

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 79792 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : opensslDebianAesGcmAllText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

theorem mono_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : Mono m (m.write8 x v) := by
  have hp : ∀ (f : Option Perm → Bool) (n : Nat) (a : BitVec 64),
      (m.write8 x v).allPerm f a n = m.allPerm f a n := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; simp only [Memory.allPerm, Memory.perm_write8', ih]
  have hz : ∀ (n : Nat) (a : BitVec 64), m.allNoLazyFree a n = true →
      (m.write8 x v).allNoLazyFree a n = true := by
    intro n
    induction n with
    | zero => intro a _; rfl
    | succ n ih =>
      intro a h
      simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      by_cases hx : a = x
      · subst hx; rw [Memory.isLazyFree_write8_same']; rfl
      · rw [Memory.isLazyFree_write8_ne' _ _ hx]; exact h.1
  intro a n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hp]; exact h.1, hz _ _ h.2⟩
  · simpa only [Memory.canWrite, hp] using h

theorem mono_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : Mono m (m.write64 x v) := by
  unfold Memory.write64
  repeat' first
    | exact Mono.refl _
    | refine Mono.trans ?_ (mono_write8 _ _ _)

theorem mono_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : Mono m (m.write128 x v) :=
  Mono.trans (mono_write64 m x _) (mono_write64 _ _ _)

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Sim.nil (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

theorem Sim.cons {B : List (BitVec 5)} {i : Instr} {is : List Instr} {d d1 d' : BitVec 5 → Nat}
    {a1 a2 : List Acc} (h : One B i d d1 a1) (t : Sim B is d1 d' a2) :
    Sim B (i :: is) d d' (a1 ++ a2) := ⟨d1, a1, a2, h, t, rfl⟩

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  | [], d, d', acc, s, h, _, hr, hq => by
    obtain ⟨rfl, -⟩ := h; exact hq hr
  | i :: is, d, d', acc, s, h, hp, hr, hq => by
    obtain ⟨d1, a1, a2, h1, h2, rfl⟩ := h
    obtain ⟨hok, hr1⟩ := h1 s0 s hr (fun a ha => hp a (List.mem_append_left _ ha))
    exact ⟨hok, sim_chain is d1 d' a2 (eff i s) h2 (fun a ha => hp a (List.mem_append_right _ ha))
      hr1 hq⟩

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

theorem addr_off {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (off : BitVec 64) :
    s.readReg64 (.gpr n) + off = baseVal s0 (some n) + BitVec.ofNat 64 (d n + off.toNat) := by
  rw [AesGcmAllFw.readGpr_eq s n hn31, r.regs n hn, BitVec.add_assoc, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem readGpr_base {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) :
    s.readReg64 (.gpr n) = baseVal s0 (some n) + BitVec.ofNat 64 (d n) := by
  rw [AesGcmAllFw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Changing only vector registers, `pc` and memory (monotonically). -/
theorem rel_of {B : List (BitVec 5)} {s0 s s' : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    (hr : s'.regs = s.regs) (hs : s'.sp = s.sp) (hm : Mono s.mem s'.mem) : Rel B s0 d s' := by
  refine ⟨fun n hn => by rw [hr]; exact r.regs n hn, hs.trans r.sp, ?_, r.mono.trans hm⟩
  have := r.al; unfold State.spAligned at this ⊢; rw [hs]; exact this

theorem perm_rd {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, false⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canRead a len = true := by
  subst e; exact (r.mono _ _).1 h

theorem perm_wr {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, true⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canWrite a len = true := by
  subst e; exact (r.mono _ _).2 h

theorem one_ld1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_st1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_write128 _ _ _)

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem Wr.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

/-! ## The plain kernels' extra shapes -/

theorem mono_write32 (m : Memory) (x : BitVec 64) (v : BitVec 32) : Mono m (m.write32 x v) := by
  unfold Memory.write32
  repeat' first
    | exact Mono.refl _
    | refine Mono.trans ?_ (mono_write8 _ _ _)

theorem mono_writeW32 (m : Memory) (x : BitVec 64) (v : BitVec 64) : Mono m (m.writeSized .W32 x v) :=
  mono_write32 m x _

theorem one_strw_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (t n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.str .W32 (.gpr t) (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 4, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_writeW32 _ _ _)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.Run2
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

/-- `reach_chain`, handing the continuation the status, `pc` and the loaded code. -/
theorem reach_chain' {cpu : V2.Cpu} {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → (∀ i ∈ is, Gate cpu i) →
      s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) →
        p.CodeLoaded s'.mem → Reach cpu p s' Q) is s → Reach cpu p s Q
  | [], s, _, _, hrun, hCL, _, hc => hc hrun (by simp) hCL
  | i :: is, s, hg, hgt, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_steps (Steps.step hstep (Steps.refl _)) hCL
    refine Reach.exec hrun h0 (hgt i (List.mem_cons_self ..)) ?_
    rw [he]
    have e : ∀ k, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) = s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine reach_chain' is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (fun j hj => hgt j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, e]
      simpa using this
    · rw [hpc, e]
      exact hc

/-- Run the block at offset `F` and continue. -/
theorem reach_block' {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (hc : chain (fun s' => s'.status = .Running →
      s'.pc = pl.base + BitVec.ofNat 64 (F + 4 * is.length) →
      (P pl ex).CodeLoaded s'.mem → Reach cpu (P pl ex) s' Q) is s)
    (hgk : gateOk is = true := by decide +kernel) : Reach cpu (P pl ex) s Q := by
  refine reach_chain' is s hg (gate_of_ok hcpu hgk) hrun hCL
    (fun m k h hm => hpc ▸ fetch_block hP S hd hF hlen hrel m k h hm) ?_
  have e : s.pc + BitVec.ofNat 64 (4 * is.length) =
      pl.base + BitVec.ofNat 64 (F + 4 * is.length) := by rw [hpc, pc_add]
  rw [e]
  exact hc

/-! ## The signed conditions after `cmp a, b` -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.E256F1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `E256F1`, function
offsets 0xa84 to 0xaf4 of `aes_gcm_enc_256_kernel` (text offset 28756). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sE256F1 : Slice 28756 wE256F1 := by unfold Slice wE256F1; decide +kernel
theorem dE256F1 : wE256F1.map decode = iE256F1.map some := by decide +kernel
theorem gE256F1 : ∀ i ∈ iE256F1, Good i := by
  unfold iE256F1
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_strw _ _
theorem chainE256F1 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hO : Rd s.mem (baseVal s (some 2#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [2#5] s d (runI iE256F1 s) → d 2#5 = 0 → Q (runI iE256F1 s)) :
    chain Q iE256F1 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [2#5] iE256F1 (fun _ => 0) d acc ∧ (d 2#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iE256F1
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_ld1 0x0#2 0x00#5 0x12#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hO.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachE256F1 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 28756) (hal : s.spAligned = true)
    (hO : Rd s.mem (baseVal s (some 2#5)) 16)
    (h : (runI iE256F1 s).status = .Running →
      (runI iE256F1 s).pc = pl.base + BitVec.ofNat 64 28868 →
      (P pl ex).CodeLoaded (runI iE256F1 s).mem → (runI iE256F1 s).sp = s.sp →
      Mono s.mem (runI iE256F1 s).mem → Reach cpu (P pl ex) (runI iE256F1 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sE256F1 dE256F1 gE256F1 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainE256F1 s _ hal hO (fun _ r _ => fun a b c => h a b c r.sp r.mono)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 AesGcmAllFw

theorem pmull_eq (a b : BitVec 128) : pmull a b = pm (lo a) (lo b) := by
  simp only [pmull, evalPmull, trunc64_eq_lo, pm]; rfl
theorem pmull2_eq (a b : BitVec 128) : pmull2 a b = pm (hi a) (hi b) := by
  simp only [pmull2, evalPmull, pm, hi]; rfl

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.Sym
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmPlain.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmPlain

namespace T

open Arm64 AesGcmAllFw

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl, rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f,
    hs.trans h.sp⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmAllFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmAllFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl rfl

/-- An integer instruction that writes one register and moves `pc`. -/
theorem agree_int {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0)
    (e : s' = (s.writeReg64 (.gpr n) x).advancePC) : Agree s0 s' (σ.setX n a) := by
  subst e
  exact agree_same (agree_writeX h n hn a x hx) rfl rfl rfl rfl rfl

theorem eff_int (i : Instr) (s : State) (hi : isMem i = false) : eff i s = execInstWithSvc id i s := by
  cases i <;> first | rfl | (simp [isMem] at hi)

theorem eff_mk (i : Instr) (s : State) (hi : isMem i = false) :
    eff i s = execInstWithSvc id i (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
  rw [AesGcmAllFw.mkS_self, eff_int i s hi]

theorem mk_int (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    mkS s (s.pc + 4#64) (upd s.regs.regs n x) s.sp s.pstate s.mem s.vregs.regs =
      (s.writeReg64 (.gpr n) x).advancePC := by
  rw [writeGpr s n hn]; rfl

theorem sound1A {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstepA i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstepA at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 24#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 8#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d
    have e : eff (.simdInsDup true true 8#5 8#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (getSimdLane (s.vregs.regs n) 64 1))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i n d
    have e : eff (.simdInsDup true true 24#5 0#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (getSimdLane (s.vregs.regs n) 64 0))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]
  · rename_i t n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show ((s.writeVReg128 a (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).writeVReg128 c
      (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off + 16#64))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i a c n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 a (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) c (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine agree_same (agree_write h t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i _ n t hn
    have h0 : Agree s0 (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs t)))
        { σ with m := .w128 σ.m (σ.x n) (σ.v t) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + (s.regs.regs k >>> 3)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift d n k hd hn hk]; exact mk_int s d hd _

theorem sound1B {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstepB i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstepB at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (0#64 - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
      AesGcmAllFw.awc_sub, hd, hk]
  · rename_i n imm hn
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_imm n hn]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~(imm.zeroExtend 64)) true).2
    rw [← h.x]; rfl
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d imm hd
    refine agree_int h d hd _ (s.sp + imm.zeroExtend 64) (by simp only [A.den, h.sp]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_gpr_sp d hd]; exact mk_int s d hd _
  · rename_i d n mask hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& mask) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_and_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs k) (by simp only [← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_mov d k hd hk]; exact mk_int s d hd _
  · rename_i d hd
    refine agree_int h d hd _ (~~~(0#64)) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
      shift64, hd]
  · rename_i d imm k hd
    refine agree_int h d hd _ ((imm.zeroExtend 64) <<< k) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execMoveWide, State.writeReg, hd]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> ((s.regs.regs k).toNat % 64))
      (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64, hd, hn, hk]
  · rename_i d n k c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else s.regs.regs k)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    exact AesGcmAllFw.ex_csel c d n k hd hn hk
  · rename_i d n c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else 0#64)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    by_cases hc : ConditionHolds c s.pstate = true <;>
      simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hc]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n ^^^ s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& ~~~(s.regs.regs k)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]
  · rename_i d n k a hg
    simp only [not_or, Nat.not_le] at hg
    obtain ⟨hd, hn, hk, ha⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n ||| (s.regs.regs k <<< a)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk,
      Nat.mod_eq_of_lt ha]
  · rename_i d n k hg
    simp only [not_or, not_not] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    subst hk
    refine agree_int h d hd _ (zw (s.regs.regs k)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.readReg32,
      shiftVal, shift32, hd, hn, zw]
  · rename_i d n hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (revW (s.regs.regs n)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, State.readReg, State.writeReg, State.readReg32, hd, hn, revW, zw]
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (addW (s.regs.regs n) imm) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hd, hn, addW, zw]
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (subW (s.regs.regs n) imm) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hd, hn, subW, zw]
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d n r hg
    simp only [not_or, Nat.not_le] at hg
    obtain ⟨hd, hn, hr⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> r) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_bitfield .UBFM d n hd hn r 63, ← mk_int s d hd]
    simp +decide [evalBitfield, Nat.mod_eq_of_lt hr]
  · rename_i n d hn
    have e : eff (.fmovGprVec true 1#2 0#2 7#3 n d) s =
        (s.writeVReg128 d ((s.readReg64 (.gpr n)).zeroExtend 128)).advancePC := by
      simp [eff, execInstWithSvc, State.writeVReg64, Reg.fromZRBits, hn]
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, A.den, ← hx n hn]
  · rename_i n d hn
    have e : eff (.fmovGprVec true 2#2 1#2 7#3 n d) s =
        (s.writeVReg128 d (s.readReg64 (.gpr n) ++ (s.vregs.regs d).truncate 64)).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read, Reg.fromZRBits, hn]
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, A.den, ← hx n hn, ← h.v]
  · rename_i n d
    have e : eff (.simdDupScalar 24#5 n d) s =
        (s.writeVReg128 d (evalSimdDupScalar 24#5 (s.vregs.regs n))).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read]
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i d
    have e : eff (.simdImmShift false false 0#4 6#3 28#5 2#5 d) s = (s.writeVReg128 d c2c2).advancePC := by
      simp [eff, execInstWithSvc, c2c2]
    rw [e]
    exact agree_same (agree_write h d _ _ rfl) rfl rfl rfl rfl rfl
  · rename_i n d hd
    have e : eff (.simdInsDup true false 8#5 7#4 n d) s =
        (s.writeReg64 (.gpr d) ((getSimdLane (s.vregs.regs n) 64 0).truncate 64)).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read, State.writeReg, Reg.fromZRBits, hd]
    rw [e]
    exact agree_same (agree_writeX h d hd _ _ (by simp only [A.den, ← h.v])) rfl rfl rfl rfl rfl
  · rename_i n d hd
    have e : eff (.simdInsDup true false 24#5 7#4 n d) s =
        (s.writeReg64 (.gpr d) ((getSimdLane (s.vregs.regs n) 64 1).truncate 64)).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read, State.writeReg, Reg.fromZRBits, hd]
    rw [e]
    exact agree_same (agree_writeX h d hd _ _ (by simp only [A.den, ← h.v])) rfl rfl rfl rfl rfl
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    have e : eff (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off)) s =
        ((s.writeReg64 (.gpr a) (s.mem.read64 (s.readReg64 (.gpr n) + off))).writeReg64 (.gpr b)
          (s.mem.read64 (s.readReg64 (.gpr n) + off + 8#64))).advancePC := rfl
    rw [e]
    refine agree_same (agree_writeX (agree_writeX h a ha _ _ ?_) b hb _ _ ?_) rfl rfl rfl rfl rfl
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    have e : eff (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex (.gpr n) off)) s =
        (((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 (.gpr a)
          (s.mem.read64 (s.readReg64 (.gpr n)))).writeReg64 (.gpr b)
          (s.mem.read64 (s.readReg64 (.gpr n) + 8#64))).advancePC := rfl
    rw [e]
    refine agree_same (agree_writeX (agree_writeX (agree_writeX h n hn _ _ ?_) a ha _ _ ?_) b hb _ _ ?_)
      rfl rfl rfl rfl rfl
    · simp only [A.den, ← hx n hn]
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← hx n hn, ← hx a ha, ← hx b hb]; rfl
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    have h0 : Agree s0 (s.setMem ((s.mem.write64 (s.readReg64 (.gpr n)) (s.readReg64 (.gpr a))).write64
        (s.readReg64 (.gpr n) + 8#64) (s.readReg64 (.gpr b))))
        { σ with m := .w64 (.w64 σ.m (σ.x n) (σ.x a)) (.add (σ.x n) 8#64) (σ.x b) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← hx n hn, ← hx a ha, ← hx b hb]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ht⟩ := hg
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← hx n hn, ← hx t ht]; rfl
  · rename_i _ n t hn
    have h1 := agree_writeX h n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n t hn
    have h1 := agree_writeX h n hn (.add (σ.x n) 32#64) (s.readReg64 (.gpr n) + 32#64)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) (t + 1#5) (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  unfold sstep at hs
  cases hA : sstepA i σ with
  | some r => simp only [hA, Option.some.injEq] at hs; subst hs; exact sound1A hA h
  | none =>
    simp only [hA] at hs
    exact sound1B hs h

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end T
end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.E256F1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `E256F1`
(function offsets 0xa84 to 0xaf4 of `aes_gcm_enc_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.E256F1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

theorem sym_ok : (T.run iE256F1 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iE256F1 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iE256F1 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.fmovHi (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.fmovD (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))))) := by decide +kernel
theorem out_v0 (s : State) : (runI iE256F1 s).vregs.regs 0#5 =
    ((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64)) ++ ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128)).truncate 64) := by
  rw [(agree s).v, sym_v0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.xor (.xor (.v 11#5) (.pmull (.xor (.rev64 (.and (.v 5#5) (.fmovHi (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.fmovD (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))))))) (.v 8#5)) (.v 12#5))) (.xor (.v 9#5) (.pmull2 (.xor (.rev64 (.and (.v 5#5) (.fmovHi (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.fmovD (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))))))) (.v 8#5)) (.v 12#5)))) := by decide +kernel
theorem out_v4 (s : State) : (runI iE256F1 s).vregs.regs 4#5 =
    (((s.vregs.regs 11#5) ^^^ (pmull ((AesGcmAllFw.rev64 ((s.vregs.regs 5#5) &&& ((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64)) ++ ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128)).truncate 64))) ^^^ (s.vregs.regs 8#5)) (s.vregs.regs 12#5))) ^^^ ((s.vregs.regs 9#5) ^^^ (pmull2 ((AesGcmAllFw.rev64 ((s.vregs.regs 5#5) &&& ((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64)) ++ ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128)).truncate 64))) ^^^ (s.vregs.regs 8#5)) (s.vregs.regs 12#5)))) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.bif (.and (.v 5#5) (.fmovHi (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.fmovD (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))))))) (.q .init (.reg 2#5)) (.fmovHi (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.fmovD (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))))))) := by decide +kernel
theorem out_v5 (s : State) : (runI iE256F1 s).vregs.regs 5#5 =
    (vbif ((s.vregs.regs 5#5) &&& ((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64)) ++ ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128)).truncate 64)) (Memory.read128 s.mem (s.regs.regs 2#5)) ((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64)) ++ ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128)).truncate 64)) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v8 : sym.v 8#5 = (.lit c2c2) := by decide +kernel
theorem out_v8 (s : State) : (runI iE256F1 s).vregs.regs 8#5 =
    (c2c2) := by
  rw [(agree s).v, sym_v8]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.xor (.v 9#5) (.pmull2 (.xor (.rev64 (.and (.v 5#5) (.fmovHi (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.fmovD (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))))))) (.v 8#5)) (.v 12#5))) := by decide +kernel
theorem out_v9 (s : State) : (runI iE256F1 s).vregs.regs 9#5 =
    ((s.vregs.regs 9#5) ^^^ (pmull2 ((AesGcmAllFw.rev64 ((s.vregs.regs 5#5) &&& ((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64)) ++ ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128)).truncate 64))) ^^^ (s.vregs.regs 8#5)) (s.vregs.regs 12#5))) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v10 : sym.v 10#5 = (.xor (.v 10#5) (.pmull (.xor8 (.dupHi (.xor (.rev64 (.and (.v 5#5) (.fmovHi (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.fmovD (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))))))) (.v 8#5))) (.xor (.rev64 (.and (.v 5#5) (.fmovHi (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.fmovD (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))))))) (.v 8#5))) (.v 16#5))) := by decide +kernel
theorem out_v10 (s : State) : (runI iE256F1 s).vregs.regs 10#5 =
    ((s.vregs.regs 10#5) ^^^ (pmull (xor8 (evalSimdDupScalar 24#5 ((AesGcmAllFw.rev64 ((s.vregs.regs 5#5) &&& ((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64)) ++ ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128)).truncate 64))) ^^^ (s.vregs.regs 8#5))) ((AesGcmAllFw.rev64 ((s.vregs.regs 5#5) &&& ((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64)) ++ ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128)).truncate 64))) ^^^ (s.vregs.regs 8#5))) (s.vregs.regs 16#5))) := by
  rw [(agree s).v, sym_v10]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v11 : sym.v 11#5 = (.xor (.v 11#5) (.pmull (.xor (.rev64 (.and (.v 5#5) (.fmovHi (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.fmovD (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))))))) (.v 8#5)) (.v 12#5))) := by decide +kernel
theorem out_v11 (s : State) : (runI iE256F1 s).vregs.regs 11#5 =
    ((s.vregs.regs 11#5) ^^^ (pmull ((AesGcmAllFw.rev64 ((s.vregs.regs 5#5) &&& ((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64)) ++ ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128)).truncate 64))) ^^^ (s.vregs.regs 8#5)) (s.vregs.regs 12#5))) := by
  rw [(agree s).v, sym_v11]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.q .init (.reg 2#5)) := by decide +kernel
theorem out_v18 (s : State) : (runI iE256F1 s).vregs.regs 18#5 =
    (Memory.read128 s.mem (s.regs.regs 2#5)) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iE256F1 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x2 : sym.x 2#5 = (.reg 2#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iE256F1 s).regs.regs 2#5 =
    (s.regs.regs 2#5) := by
  rw [(agree s).x, sym_x2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iE256F1 s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x9 : sym.x 9#5 = (.revw (.reg 12#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x9 (s : State) : (runI iE256F1 s).regs.regs 9#5 =
    (revW (s.regs.regs 12#5)) := by
  rw [(agree s).x, sym_x9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x15 : sym.x 15#5 = (.reg 15#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x15 (s : State) : (runI iE256F1 s).regs.regs 15#5 =
    (s.regs.regs 15#5) := by
  rw [(agree s).x, sym_x15]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x16 : sym.x 16#5 = (.reg 16#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x16 (s : State) : (runI iE256F1 s).regs.regs 16#5 =
    (s.regs.regs 16#5) := by
  rw [(agree s).x, sym_x16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

/-- The general registers the segment writes are among `[1#5, 6#5, 7#5, 9#5, 13#5, 14#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([1#5, 6#5, 7#5, 9#5, 13#5, 14#5] : List (BitVec 5))) :
    (runI iE256F1 s).regs.regs r = s.regs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([1#5, 6#5, 7#5, 9#5, 13#5, 14#5] : List (BitVec 5)) → decide (sym.x r = .reg r) = true := by
    decide +kernel
  rw [(agree s).x, of_decide_eq_true (h' r h)]; simp only [T.A.den]

theorem sym_m : sym.m = .init := by decide +kernel
theorem out_mem (s : State) : (runI iE256F1 s).mem =
    s.mem := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmPlain.E256F1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.E256F2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `E256F2`, function
offsets 0xaf8 to 0xb34 of `aes_gcm_enc_256_kernel` (text offset 28872). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sE256F2 : Slice 28872 wE256F2 := by unfold Slice wE256F2; decide +kernel
theorem dE256F2 : wE256F2.map decode = iE256F2.map some := by decide +kernel
theorem gE256F2 : ∀ i ∈ iE256F2, Good i := by
  unfold iE256F2
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_strw _ _
theorem chainE256F2 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hX : Wr s.mem (baseVal s (some 16#5)) 16)
    (hT : Wr s.mem (baseVal s (some 3#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [2#5, 16#5, 3#5] s d (runI iE256F2 s) → d 2#5 = 0 → d 16#5 = 0 → d 3#5 = 0 → Q (runI iE256F2 s)) :
    chain Q iE256F2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [2#5, 16#5, 3#5] iE256F2 (fun _ => 0) d acc ∧ (d 2#5 = 0 ∧ d 16#5 = 0 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iE256F2
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_strw_off 0x09#5 0x10#5 0x000000000000000c#64 (by decide) (by decide)) <|
      (Sim.cons (one_st1 0x0#2 0x00#5 0x05#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_st1 0x0#2 0x00#5 0x0b#5 0x03#5 (by decide) (by decide)) <|
      Sim.nil _ _)))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hO.perm (by decide) | exact hX.perm (by decide) | exact hT.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachE256F2 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 28872) (hal : s.spAligned = true)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hX : Wr s.mem (baseVal s (some 16#5)) 16)
    (hT : Wr s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iE256F2 s).status = .Running →
      (runI iE256F2 s).pc = pl.base + BitVec.ofNat 64 28932 →
      (P pl ex).CodeLoaded (runI iE256F2 s).mem → (runI iE256F2 s).sp = s.sp →
      Mono s.mem (runI iE256F2 s).mem → Reach cpu (P pl ex) (runI iE256F2 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sE256F2 dE256F2 gE256F2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainE256F2 s _ hal hO hX hT (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.E256F2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `E256F2`
(function offsets 0xaf8 to 0xb34 of `aes_gcm_enc_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.E256F2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

theorem sym_ok : (T.run iE256F2 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iE256F2 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iE256F2 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v11 : sym.v 11#5 = (.rev64 (.ext8 (.xor (.xor (.v 11#5) (.pmull (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5))) (.v 8#5))) (.ext8 (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5))) (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5))))) (.xor (.xor (.v 11#5) (.pmull (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5))) (.v 8#5))) (.ext8 (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5))) (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5))))))) := by decide +kernel
theorem out_v11 (s : State) : (runI iE256F2 s).vregs.regs 11#5 =
    (AesGcmAllFw.rev64 (ext8 (((s.vregs.regs 11#5) ^^^ (pmull ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5))) (s.vregs.regs 8#5))) ^^^ (ext8 ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5))) ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5))))) (((s.vregs.regs 11#5) ^^^ (pmull ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5))) (s.vregs.regs 8#5))) ^^^ (ext8 ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5))) ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5))))))) := by
  rw [(agree s).v, sym_v11]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.reg 15#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iE256F2 s).regs.regs 0#5 =
    (s.regs.regs 15#5) := by
  rw [(agree s).x, sym_x0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

/-- The general registers the segment writes are among `[0#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5] : List (BitVec 5))) :
    (runI iE256F2 s).regs.regs r = s.regs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([0#5] : List (BitVec 5)) → decide (sym.x r = .reg r) = true := by
    decide +kernel
  rw [(agree s).x, of_decide_eq_true (h' r h)]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 (.w128 (.w32 .init (.add (.reg 16#5) 0x000000000000000c#64) (.reg 9#5)) (.reg 2#5) (.v 5#5)) (.reg 3#5) (.rev64 (.ext8 (.xor (.xor (.v 11#5) (.pmull (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5))) (.v 8#5))) (.ext8 (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5))) (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5))))) (.xor (.xor (.v 11#5) (.pmull (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5))) (.v 8#5))) (.ext8 (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5))) (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.pmull (.v 9#5) (.v 8#5))) (.ext8 (.v 9#5) (.v 9#5)))))))) := by decide +kernel
theorem out_mem (s : State) : (runI iE256F2 s).mem =
    (Memory.write128 (Memory.write128 (Memory.writeSized s.mem .W32 ((s.regs.regs 16#5) + 0x000000000000000c#64) (s.regs.regs 9#5)) (s.regs.regs 2#5) (s.vregs.regs 5#5)) (s.regs.regs 3#5) (AesGcmAllFw.rev64 (ext8 (((s.vregs.regs 11#5) ^^^ (pmull ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5))) (s.vregs.regs 8#5))) ^^^ (ext8 ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5))) ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5))))) (((s.vregs.regs 11#5) ^^^ (pmull ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5))) (s.vregs.regs 8#5))) ^^^ (ext8 ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5))) ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5))) ^^^ (ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5)))))))) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmPlain.E256F2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainF.Ghash.Field
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # GHASH math for Debian OpenSSL `ghashv8-armx` (field facts ported from our AES-GCM pilot) -/

namespace AesGcmGh

open AesGcmDebian AesGcmAllFw
open Polynomial


theorem polyOf_succ (f : ℕ → Bool) (n : ℕ) :
    polyOf f (n + 1) = polyOf f n + if f n then X ^ n else 0 := by
  simp [polyOf, Finset.sum_range_succ]

theorem coeff_polyOf (f : ℕ → Bool) (n j : ℕ) :
    (polyOf f n).coeff j = if j < n ∧ f j then 1 else 0 := by
  simp only [polyOf, finsetSum_coeff]
  have e : ∀ x, (if f x = true then (X ^ x : (ZMod 2)[X]).coeff j else 0) =
      if j = x then (if f j then 1 else 0) else 0 := by
    intro x; by_cases h : j = x <;> simp [h, coeff_X_pow]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff j), coeff_zero, e, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases h : j < n <;> simp [h]

theorem coeff_poly {n : ℕ} (v : BitVec n) (j : ℕ) : (poly v).coeff j = if v.getLsbD j then 1 else 0 := by
  rw [poly, coeff_polyOf]
  by_cases h : j < n
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge v j (by omega)]

theorem poly_xor {n : ℕ} (a b : BitVec n) : poly (a ^^^ b) = poly a + poly b := by
  ext j; simp only [coeff_poly, coeff_add, BitVec.getLsbD_xor]
  cases a.getLsbD j <;> cases b.getLsbD j <;> decide

theorem poly_zero {n : ℕ} : poly (0#n) = 0 := by
  ext j; simp [coeff_poly]

theorem poly_shift (b : BitVec 64) (i : ℕ) (hi : i < 65) :
    poly ((b.zeroExtend 128) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 128
    · have : ¬ j < i := by omega
      have h3 : j - i < 128 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_polyMul (a b : BitVec 64) : poly (Arm64.polyMul 64 a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 64 → poly ((List.range k).foldl (fun res i =>
      if a.getLsbD i then res ^^^ ((b.zeroExtend 128) <<< i) else res) 0#128) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; simp [polyOf, poly_zero]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shift b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 64 le_rfl

theorem two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

theorem coeff_phi (v : BitVec 128) (j : ℕ) : (phi v).coeff j = if v.getMsbD j then 1 else 0 := by
  rw [phi, coeff_polyOf]
  by_cases h : j < 128
  · simp [h]
  · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    simp [h, this]

theorem phi_xor (a b : BitVec 128) : phi (a ^^^ b) = phi a + phi b := by
  ext j; simp only [coeff_phi, coeff_add, BitVec.getMsbD_xor]
  cases a.getMsbD j <;> cases b.getMsbD j <;> decide

theorem phi_zero : phi 0#128 = 0 := by ext j; simp [coeff_phi]

theorem Pgcm_eq : Pgcm = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 := by unfold Pgcm; rfl

theorem phi_shr (v : BitVec 128) :
    phi (v >>> 1) + (if v.getLsbD 0 then X ^ 128 else 0) = X * phi v := by
  ext j
  rcases j with _ | j
  · have e0 : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff 0 = 0 := by
      split <;> simp [coeff_X_pow]
    rw [coeff_add, e0]
    simp [coeff_phi, BitVec.getMsbD_ushiftRight]
  · rw [coeff_add, coeff_X_mul, coeff_phi, coeff_phi]
    simp only [BitVec.getMsbD_ushiftRight]
    by_cases h : j + 1 = 128
    · have hj : j = 127 := by omega
      subst hj
      have : v.getMsbD 127 = v.getLsbD 0 := by simp [BitVec.getMsbD_eq_getLsbD]
      rw [this]; cases hv : v.getLsbD 0 <;> simp [coeff_X_pow]
    · have e : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff (j + 1) = 0 := by
        split <;> simp [coeff_X_pow, h]
      rw [e, add_zero]
      by_cases h2 : j + 1 < 128
      · simp [h2]
      · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
        simp [this]

theorem Rc_bits : ∀ j < 128, Rc.getMsbD j = (j == 0 || j == 1 || j == 2 || j == 7) := by decide

theorem phi_R : phi Rc = 1 + X + X ^ 2 + X ^ 7 := by
  ext j
  rw [coeff_phi]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : j < 128
  · rw [Rc_bits j h]
    by_cases h0 : j = 0
    · subst h0; decide
    by_cases h1 : j = 1
    · subst h1; decide
    by_cases h2 : j = 2
    · subst h2; decide
    by_cases h7 : j = 7
    · subst h7; decide
    simp [h0, h1, h2, h7, Ne.symm h1]
  · have : Rc.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    have h' : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 7 ∧ 1 ≠ j := by omega
    rw [this]; simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2]

theorem Rc_eq : Rc = Sp80038D.R := rfl

theorem phi_vstep (v : BitVec 128) : phi (vstep v) = X * phi v + if v.getLsbD 0 then Pgcm else 0 := by
  have h := phi_shr v
  unfold vstep
  cases hv : v.getLsbD 0
  · simp only [hv] at h ⊢; simpa using h
  · simp only [hv, if_true] at h ⊢
    rw [phi_xor, phi_R, Pgcm_eq]
    generalize phi (v >>> 1) = a at h ⊢
    generalize phi v = b at h ⊢
    linear_combination h + (-X ^ 128) * two_eq_zero'

theorem ι_P : ι Pgcm = 0 := AdjoinRoot.mk_self

theorem ι_vstep (v : BitVec 128) : ι (phi (vstep v)) = ι X * ι (phi v) := by
  rw [phi_vstep]; split <;> simp [ι_P]

theorem gmul_inv (A Y : BitVec 128) : ∀ k, k ≤ 128 →
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).1) =
      ι (polyOf A.getMsbD k) * ι (phi Y) ∧
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).2) =
      ι X ^ k * ι (phi Y) := by
  intro k
  induction k with
  | zero => intro; simp [polyOf, phi_zero]
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ _ (List.range k) = r at ih1 ih2 ⊢
    obtain ⟨z, v⟩ := r
    simp only at ih1 ih2 ⊢
    constructor
    · rw [polyOf_succ]
      split
      · rw [phi_xor, map_add, ih1, ih2, map_add, map_pow]; ring
      · rw [ih1, add_zero]
    · have := ι_vstep v
      unfold vstep at this; rw [← Rc_eq, this, ih2]; ring

theorem ι_mul (A Y : BitVec 128) :
    ι (phi (Sp80038D.mul A Y)) = ι (phi A) * ι (phi Y) :=
  (gmul_inv A Y 128 le_rfl).1

/-! ## twist -/


/-! ## injectivity -/

theorem natDegree_phi (v : BitVec 128) : (phi v).natDegree ≤ 127 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [coeff_phi]
  have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
  simp [this]

theorem natDegree_Pgcm : Pgcm.natDegree = 128 := by
  rw [Pgcm_eq]; compute_degree!

theorem phi_inj {a b : BitVec 128} (h : phi a = phi b) : a = b := by
  apply BitVec.eq_of_getMsbD_eq; intro j hj
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_phi] at this
  cases ha : a.getMsbD j <;> cases hb : b.getMsbD j <;> simp_all

set_option maxRecDepth 20000 in
theorem eq_of_ι_phi {a b : BitVec 128} (h : ι (phi a) = ι (phi b)) : a = b := by
  apply phi_inj
  rw [AdjoinRoot.mk_eq_mk] at h
  have h128 : Pgcm.natDegree = 128 := natDegree_Pgcm
  have h1 : (phi a - phi b).natDegree ≤ max (phi a).natDegree (phi b).natDegree := natDegree_sub_le _ _
  have h2 := natDegree_phi a
  have h3 := natDegree_phi b
  have hlt : (phi a - phi b).natDegree < Pgcm.natDegree := by omega
  have h0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h hlt
  exact sub_eq_zero.mp h0


/-! ## The code side -/


theorem lo_xor (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]
theorem hi_xor (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmAllFw.hi, hi']

theorem poly_split (v : BitVec 128) : poly v = poly (lo v) + X ^ 64 * poly (hi v) := by
  ext j
  rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly, coeff_poly]
  simp only [lo, hi, BitVec.getLsbD_extractLsb']
  by_cases h1 : j < 64
  · have : ¬ 64 ≤ j := by omega
    simp [h1, this]
  · have h64 : 64 ≤ j := by omega
    by_cases h3 : j < 128
    · have : j - 64 < 64 := by omega
      have e : 64 + (j - 64) = j := by omega
      simp [h1, h64, this, e]
    · have : ¬ j - 64 < 64 := by omega
      simp [h1, h64, this, BitVec.getLsbD_of_ge v j (by omega)]


end AesGcmGh
end

section
-- module Solutions.AesGcmDebianAllPlainF.Ghash.Math
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmAllFw

theorem poly_inj {n : ℕ} {a b : BitVec n} (h : poly a = poly b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro j _
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_poly] at this
  cases ha : a.getLsbD j <;> cases hb : b.getLsbD j <;> simp_all

/-! ## `polyMul` -/

theorem pm_xor_left (a b c : BitVec 64) : pm (a ^^^ b) c = pm a c ^^^ pm b c := by
  apply poly_inj; simp only [pm, poly_polyMul, poly_xor, add_mul]

/-! ## `montReduce` is linear -/

theorem extract_xor {w : ℕ} (a b : BitVec w) (s n : ℕ) :
    (a ^^^ b).extractLsb' s n = a.extractLsb' s n ^^^ b.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem append_xor_append {n m : ℕ} (a b : BitVec n) (c d : BitVec m) :
    (a ^^^ b) ++ (c ^^^ d) = (a ++ c) ^^^ (b ++ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl

theorem montReduce_xor (P Q : BitVec 256) : montReduce (P ^^^ Q) = montReduce P ^^^ montReduce Q := by
  have p : ∀ a b c, Arm64.polyMul 64 (a ^^^ b) c = Arm64.polyMul 64 a c ^^^ Arm64.polyMul 64 b c :=
    pm_xor_left
  simp only [montReduce, extract_xor, append_xor_append, p]
  ac_rfl

/-! ## The Karatsuba form of a 256-bit product -/

theorem app_congr {n m : ℕ} {a a' : BitVec n} {b b' : BitVec m} (h : a = a') (h' : b = b') :
    a ++ b = a' ++ b' := by rw [h, h']

theorem K_xor (a b c a' b' c' : BitVec 128) :
    K (a ^^^ a') (b ^^^ b') (c ^^^ c') = K a b c ^^^ K a' b' c' := by
  unfold K
  rw [← append_xor_append, ← append_xor_append, ← append_xor_append]
  simp only [lo_xor, hi_xor]
  refine app_congr (app_congr ?_ ?_) (app_congr ?_ ?_) <;> ac_rfl

theorem poly_split256 (a b c d : BitVec 64) :
    poly ((a ++ b) ++ (c ++ d)) =
      poly d + X ^ 64 * poly c + X ^ 128 * poly b + X ^ 192 * poly a := by
  have key : ∀ (n m : ℕ) (u : BitVec n) (v : BitVec m), poly (u ++ v) = poly v + X ^ m * poly u := by
    intro n m u v
    ext j
    rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly]
    simp only [BitVec.getLsbD_append]
    by_cases h : j < m
    · have : ¬ m ≤ j := by omega
      simp [h, this]
    · have h' : m ≤ j := by omega
      simp [h, h', coeff_poly, BitVec.getLsbD_of_ge v j (by omega)]
  rw [key, key, key]
  ring

theorem poly_shiftL (b : BitVec 128) (i : ℕ) (hi : i < 128) :
    poly ((b.zeroExtend 256) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 256
    · have : ¬ j < i := by omega
      have h3 : j - i < 256 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_clmul (a b : BitVec 128) : poly (clmul a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 128 → poly ((List.range k).foldl (fun acc i =>
      if a.getLsbD i then acc ^^^ (b.zeroExtend 256 <<< i) else acc) (0 : BitVec 256)) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; rw [List.range_zero, List.foldl_nil, show (0 : BitVec 256) = 0#256 from rfl,
                poly_zero]; simp [polyOf]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shiftL b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 128 le_rfl

theorem clmul_comm (a b : BitVec 128) : clmul a b = clmul b a := by
  apply poly_inj; rw [poly_clmul, poly_clmul, mul_comm]

/-- Karatsuba: the three 64-bit products of `t` and `x` make up `clmul x t`. -/
theorem K_kara (x t : BitVec 128) (a b : BitVec 64) (ha : a = lo t ^^^ hi t) (hb : b = lo x ^^^ hi x) :
    K (pm (lo t) (lo x)) (pm (hi t) (hi x)) (pm a b) = clmul x t := by
  apply poly_inj
  subst ha hb
  rw [poly_clmul, K, poly_split256, poly_split x, poly_split t]
  have h1 := congrArg poly (rfl : pm (lo t) (lo x) = pm (lo t) (lo x))
  have eA : poly (pm (lo t) (lo x)) = poly (lo t) * poly (lo x) := poly_polyMul _ _
  have eB : poly (pm (hi t) (hi x)) = poly (hi t) * poly (hi x) := poly_polyMul _ _
  have eM : poly (pm (lo t ^^^ hi t) (lo x ^^^ hi x)) =
      (poly (lo t) + poly (hi t)) * (poly (lo x) + poly (hi x)) := by
    rw [pm, poly_polyMul, poly_xor, poly_xor]
  generalize pm (lo t) (lo x) = A at *
  generalize pm (hi t) (hi x) = B at *
  generalize pm (lo t ^^^ hi t) (lo x ^^^ hi x) = M at *
  rw [poly_split A] at eA
  rw [poly_split B] at eB
  rw [poly_split M] at eM
  simp only [poly_xor, lo_xor, hi_xor]
  generalize poly (lo A) = a0 at *
  generalize poly (hi A) = a1 at *
  generalize poly (lo B) = b0 at *
  generalize poly (hi B) = b1 at *
  generalize poly (lo M) = m0 at *
  generalize poly (hi M) = m1 at *
  generalize poly (lo x) = x0 at *
  generalize poly (hi x) = x1 at *
  generalize poly (lo t) = t0 at *
  generalize poly (hi t) = t1 at *
  linear_combination (norm := skip) eA * (1 + X ^ 64) + eB * (X ^ 128 + X ^ 64) + eM * X ^ 64
  ring_nf
  simp only [two_eq_zero', mul_zero, neg_zero, sub_zero, add_zero, zero_add, zero_sub]

/-! ## The field -/

theorem gm_comm (a b : BitVec 128) : Sp80038D.mul a b = Sp80038D.mul b a :=
  eq_of_ι_phi (by rw [ι_mul, ι_mul, mul_comm])

theorem gm_assoc (a b c : BitVec 128) :
    Sp80038D.mul (Sp80038D.mul a b) c = Sp80038D.mul a (Sp80038D.mul b c) :=
  eq_of_ι_phi (by rw [ι_mul, ι_mul, ι_mul, ι_mul, mul_assoc])

theorem gm_xor_left (a b c : BitVec 128) :
    Sp80038D.mul (a ^^^ b) c = Sp80038D.mul a c ^^^ Sp80038D.mul b c :=
  eq_of_ι_phi (by rw [phi_xor, map_add, ι_mul, ι_mul, ι_mul, phi_xor, map_add, add_mul])

theorem hpow_succ (H : BitVec 128) (k : ℕ) (hk : 1 ≤ k) :
    hpow H (k + 1) = Sp80038D.mul (hpow H k) H := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rfl

/-! ## Products against the twisted table -/

/-- One block against a twisted power. -/
theorem mont_pow (x H : BitVec 128) :
    montReduce (clmul x (twist H)) = Sp80038D.mul x H :=
  AesGcmDebian.montReduce_clmul_twist_eq_mul x H

/-! ## GHASH -/

end AesGcmGh
end

section
-- module Solutions.AesGcmDebianAllPlainF.Kdec.Base.Ctr
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-- The block (SP 800-38D) held by the 16 bytes of the register value `v` is `v` with its bytes
reversed. -/
theorem blockOfBytes_leBytes (v : BitVec 128) :
    blockOfBytes (leBytes 16 v) =
      v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++
      v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8 ++
      v.extractLsb' 64 8 ++ v.extractLsb' 72 8 ++ v.extractLsb' 80 8 ++ v.extractLsb' 88 8 ++
      v.extractLsb' 96 8 ++ v.extractLsb' 104 8 ++ v.extractLsb' 112 8 ++ v.extractLsb' 120 8 := by
  have h : leBytes 16 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8,
      v.extractLsb' 56 8, v.extractLsb' 64 8, v.extractLsb' 72 8, v.extractLsb' 80 8,
      v.extractLsb' 88 8, v.extractLsb' 96 8, v.extractLsb' 104 8, v.extractLsb' 112 8,
      v.extractLsb' 120 8] := rfl
  rw [h]
  generalize v.extractLsb' 0 8 = a0, v.extractLsb' 8 8 = a1, v.extractLsb' 16 8 = a2,
    v.extractLsb' 24 8 = a3, v.extractLsb' 32 8 = a4, v.extractLsb' 40 8 = a5,
    v.extractLsb' 48 8 = a6, v.extractLsb' 56 8 = a7, v.extractLsb' 64 8 = a8,
    v.extractLsb' 72 8 = a9, v.extractLsb' 80 8 = a10, v.extractLsb' 88 8 = a11,
    v.extractLsb' 96 8 = a12, v.extractLsb' 104 8 = a13, v.extractLsb' 112 8 = a14,
    v.extractLsb' 120 8 = a15
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases i <;> simp

/-! ## GHASH over byte strings -/

theorem bytesOfBlock_blockOfBytes (bs : List (BitVec 8)) (h : bs.length = 16) :
    bytesOfBlock (blockOfBytes bs) = bs := by
  match bs, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    unfold bytesOfBlock
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hk : k < 16 := by simpa using hk2
    rw [List.getElem_map, List.getElem_range]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', blockOfBytes, List.foldl_cons, List.foldl_nil,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    interval_cases k <;> interval_cases j <;> simp

/-! ## Aggregated GHASH -/

theorem G_agg (H Y a : BitVec 128) (cs : List (BitVec 128)) :
    G H Y (a :: cs) = aggSum H ((Y ^^^ a) :: cs) := by
  induction cs generalizing Y a with
  | nil => simp [G, aggSum, hpow]
  | cons b cs ih =>
    have e : G H Y (a :: b :: cs) = G H (Sp80038D.mul (Y ^^^ a) H) (b :: cs) := rfl
    rw [e, ih]
    simp only [aggSum, List.length_cons]
    rw [gm_xor_left, show hpow H (cs.length + 1 + 1) = Sp80038D.mul H (hpow H (cs.length + 1)) by
      rw [gm_comm]; exact hpow_succ H (cs.length + 1) (by omega), ← gm_assoc, BitVec.xor_assoc]

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainF.Kdec.Base.Agg
/-! # The eight-block GHASH of the unroll8 kernels

The kernels hold a block in a vector register with the halves swapped relative to `blockOfBytes`;
their three accumulators are, in terms of the blocks `x_j` and twisted powers `t_j`, `L = ⊕ lo x_j ⊗ lo t_j`
(register `v17`), `H = ⊕ hi x_j ⊗ hi t_j` (`v19`) and `M = ⊕ (kara x_j) ⊗ (kara t_j)` (`v18`).
`red8` is the reduction at `+0xad8 … +0xbbc` of the 128-bit kernel (and its copies). -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open AesGcmAllFw AesGcmGh Sp80038D

theorem red8_eq (L H M : BitVec 128) : red8 L H M = montReduce (K L H M) := by
  have hz : ∀ i : Nat, (K L H M).extractLsb' (64 * i) 64 = (K L H M).extractLsb' (64 * i) 64 := fun _ => rfl
  generalize hN : M ^^^ L ^^^ H = N
  have e4 : ∀ a b c d : BitVec 64,
      ((a ++ b) ++ (c ++ d)).extractLsb' 0 64 = d ∧ ((a ++ b) ++ (c ++ d)).extractLsb' 64 64 = c ∧
      ((a ++ b) ++ (c ++ d)).extractLsb' 128 64 = b ∧ ((a ++ b) ++ (c ++ d)).extractLsb' 192 64 = a := by
    intro a b c d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and] <;>
      simp only [BitVec.getLsbD_append]
    · rw [if_pos (by omega), if_pos (by omega), Nat.zero_add]
    · rw [if_pos (by omega), if_neg (by omega), show 64 + i - 64 = i by omega]
    · rw [if_neg (by omega), if_pos (by omega), show 128 + i - (64 + 64) = i by omega]
    · rw [if_neg (by omega), if_neg (by omega), show 192 + i - (64 + 64) - 64 = i by omega]
  have zz := e4 (hi H) (lo H ^^^ hi N) (hi L ^^^ lo N) (lo L)
  have hKdef : K L H M = (hi H ++ (lo H ^^^ hi N)) ++ ((hi L ^^^ lo N) ++ lo L) := by
    unfold K; rw [hN]
  rw [← hKdef] at zz
  obtain ⟨z0, z1, z2, z3⟩ := zz
  unfold red8 montReduce
  simp only [Nat.mul_zero, Nat.mul_one, show 64 * 2 = 128 from rfl, show 64 * 3 = 192 from rfl,
    z0, z1, z2, z3, hN]
  show _ = _
  set P := pm (lo L) c64 with hP
  have hP' : Arm64.polyMul 64 (lo L) 0xc200000000000000#64 = P := rfl
  simp only [hP']
  have hT : N ^^^ P ^^^ swap64 L =
      ((lo L ++ (hi L ^^^ lo N)) ^^^ P) ^^^ (hi N ++ 0#64) := by
    unfold swap64
    rw [← hi_lo_self P]
    conv_lhs => rw [← hi_lo_self N]
    have e2 : ∀ a b c d e f : BitVec 64,
        (a ++ b) ^^^ (c ++ d) ^^^ (e ++ f) = (a ^^^ c ^^^ e) ++ (b ^^^ d ^^^ f) := by
      intro a b c d e f
      rw [append_xor_append (a ^^^ c), append_xor_append a]
    refine (e2 _ _ _ _ _ _).trans (Eq.trans ?_ (e2 _ _ _ _ _ _).symm)
    refine app_congr ?_ ?_
    · ac_rfl
    · rw [BitVec.xor_zero]; ac_rfl
  rw [hT]
  generalize (lo L ++ (hi L ^^^ lo N)) ^^^ P = T
  have hlo : lo (T ^^^ (hi N ++ 0#64)) = lo T := by
    rw [lo_xor, lo_append, BitVec.xor_zero]
  have hsw : swap64 (T ^^^ (hi N ++ 0#64)) = swap64 T ^^^ (0#64 ++ hi N) := by
    unfold swap64
    rw [hlo, hi_xor, hi_append, ← append_xor_append, BitVec.xor_zero]
  rw [hlo, hsw]
  have hH : H ^^^ (0#64 ++ hi N) = hi H ++ (lo H ^^^ hi N) := by
    conv_lhs => rw [← hi_lo_self H]
    rw [← append_xor_append, BitVec.xor_zero]
  show H ^^^ pm (lo T) c64 ^^^ (swap64 T ^^^ (0#64 ++ hi N)) =
    pm (lo T) c64 ^^^ swap64 T ^^^ (hi H ++ (lo H ^^^ hi N))
  rw [← hH]
  ac_rfl

theorem montReduce_acc (H : BitVec 128) (cs : List (BitVec 128)) :
    montReduce (K (accL H cs) (accH H cs) (accM H cs)) = aggSum H cs := by
  induction cs with
  | nil =>
    simp only [accL, accH, accM, aggSum]
    have hK : K (0 : BitVec 128) 0 0 = 0#256 := by
      have h := K_xor (0 : BitVec 128) 0 0 0 0 0
      rw [BitVec.xor_self, BitVec.xor_self] at h
      exact h
    rw [hK]
    have h := montReduce_xor 0#256 0#256
    rw [BitVec.xor_self, BitVec.xor_self] at h
    exact h
  | cons c cs ih =>
    simp only [accL, accH, accM, aggSum]
    refine (congrArg montReduce (K_xor _ _ _ _ _ _)).trans ((montReduce_xor _ _).trans ?_)
    refine congrArg₂ (· ^^^ ·) ?_ ih
    have h := K_kara (twist (hpow H (cs.length + 1))) c
      (lo c ^^^ hi c)
      (lo (twist (hpow H (cs.length + 1))) ^^^ hi (twist (hpow H (cs.length + 1)))) rfl rfl
    exact (congrArg montReduce h).trans
      ((congrArg montReduce (clmul_comm _ _)).trans (mont_pow c (hpow H (cs.length + 1))))

/-- **The kernels' aggregated GHASH.** Reducing the accumulators of the blocks `(Y ⊕ c) :: cs` (with
the powers `H^n … H^1`) gives GHASH continued from `Y` over `c :: cs`. -/
theorem red8_ghash (H Y c : BitVec 128) (cs : List (BitVec 128)) :
    red8 (accL H ((Y ^^^ c) :: cs)) (accH H ((Y ^^^ c) :: cs)) (accM H ((Y ^^^ c) :: cs)) =
      G H Y (c :: cs) := by
  rw [red8_eq, montReduce_acc, G_agg]

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainF.Lanes
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Lane algebra of the plain kernels' GHASH (after `AesGcmDebianAllKdec/TRunLem.lean`)

The 64-bit halves of `pmull`/`pmull2` operands, `ext #8`, `dup d, v.d[1]`, `ins`, `eor .8b`,
and the reduction constant `0xc2 << 56` produced by `movi v8.8b, #0xc2; shl d8, d8, #56`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain

open Arm64 AesGcmAllFw AesGcmKdec

theorem lo_x (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']
theorem hi_x (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']
theorem app_x (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = ((a ^^^ c) ++ (b ^^^ d) : BitVec 128) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]; split <;> rfl

theorem lo_swap (v : BitVec 128) : lo (swap64 v) = hi v := by
  unfold swap64; rw [lo_append]
theorem hi_swap (v : BitVec 128) : hi (swap64 v) = lo v := by
  unfold swap64; rw [hi_append]

theorem cst1 (i : Nat) : (18446744073709551615#128).getLsbD i = decide (i < 64) := by
  by_cases h : i < 128
  · interval_cases i <;> rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega
theorem cst2 (i : Nat) :
    (340282366920938463444927863358058659840#128).getLsbD i = decide (64 ≤ i ∧ i < 128) := by
  by_cases h : i < 128
  · interval_cases i <;> rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega

theorem lo_setLane0 (d e : BitVec 128) : lo (setLane d 0 e) = lo e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, setLane, hi', show i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem hi_setLane1 (d e : BitVec 128) : hi (setLane d 1 e) = lo e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, hi, setLane, hi', show 64 + i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem lo_setLane1 (d e : BitVec 128) : lo (setLane d 1 e) = lo d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, setLane, hi', show i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem lo_lane1 (v : BitVec 128) : lo (getSimdLane v 64 1) = hi v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, hi, getSimdLane, hi', show i < 128 by omega, show 64 + i < 128 by omega, cst1, cst2,
    -BitVec.getLsbD_eq_getElem]
theorem lo_lane0 (v : BitVec 128) : lo (getSimdLane v 64 0) = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, getSimdLane, hi', show i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem lo_xor8 (a b : BitVec 128) : lo (xor8 a b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, xor8, hi', show i < 128 by omega, -BitVec.getLsbD_eq_getElem]
theorem hi_xor8 (a b : BitVec 128) : hi (xor8 a b) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [hi, xor8, hi', -BitVec.getLsbD_eq_getElem]

/-- `dup d, v.d[1]`. -/
theorem dupHi_eq (v : BitVec 128) : evalSimdDupScalar 24#5 v = getSimdLane v 64 1 := by
  simp [evalSimdDupScalar]
theorem lo_dupHi (v : BitVec 128) : lo (evalSimdDupScalar 24#5 v) = hi v := by
  rw [dupHi_eq, lo_lane1]
theorem hi_lane1 (v : BitVec 128) : hi (getSimdLane v 64 1) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [hi, getSimdLane, hi', show 64 + i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem hi_dupHi (v : BitVec 128) : hi (evalSimdDupScalar 24#5 v) = 0#64 := by
  rw [dupHi_eq, hi_lane1]

/-- The reduction constant: `movi v8.8b, #0xc2` then `shl d8, d8, #56`. -/
theorem shl_c2c2 : lo ((0#64 ++ (lo c2c2 <<< 56)) : BitVec 128) = AesGcmGh.c64 := by
  rw [lo_append]; decide

theorem c2c2_shl : lo c2c2 <<< 56 = AesGcmGh.c64 := by decide
theorem lo_zero128 : lo (0 : BitVec 128) = 0#64 := by decide
theorem hi_zero128 : hi (0 : BitVec 128) = 0#64 := by decide

theorem eq_of_lo_hi {x y : BitVec 128} (h1 : lo x = lo y) (h2 : hi x = hi y) : x = y := by
  rw [← hi_lo_self x, ← hi_lo_self y, h1, h2]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.EGen
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Definitions shared by the three plain encrypt kernels

The block a ciphertext register holds (`blkOf`), the hash-key registers `v12 … v17` (`HRegs`, the
same in all three kernels), the AES state before the last round key (`aesPre`), and the inputs
named by register (`rkv`, `pin`, `kx`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec

theorem rev64_swap (v : BitVec 128) : AesGcmAllFw.rev64 v = swap64 (blkOf v) := by
  unfold blkOf swap64; rw [lo_append, hi_append, hi_lo_self]

theorem revD_eq (d : BitVec 64) : AesGcmAllFw.revD d = byteRev64 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmAllFw.revD, List.range', -BitVec.getLsbD_eq_getElem]
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-- The block a register holds is the GCM block of its bytes. -/
theorem blkOf_bytes (v : BitVec 128) : blkOf v = blockOfBytes (leBytes 16 v) := by
  rw [blkOf, AesGcmKdec.blockOfBytes_leBytes]
  unfold swap64 AesGcmAllFw.rev64
  rw [lo_append, hi_append, revD_eq, revD_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.V2Step
attribute [-simp] _root_.AesGcmPlain.shlS_vregs
/-! # Stepping the v2 extension word `shl d8, d8, #56` (0x5f785508) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

/-- Fetch at an aligned offset of the block, v2: decode of the relocated word by the v2 decoder. -/
theorem fetch_word_v2 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) :
    V2.fetchMem V2.isa (P pl ex) m (pl.base + BitVec.ofNat 64 off) =
      V2.decode V2.isa (opensslDebianAesGcmAllText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [V2.fetchMem, hook_none_in hP ex (show off < 79792 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

/-- v2 fetch of the unrelocated word `i` of a slice (the extension's instruction `d`). -/
theorem fetch_slice_v2 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {d : V2.Decoded V2.isa}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? off = none) (hd : V2.decode V2.isa w = some d) :
    V2.fetchMem V2.isa (P pl ex) m (pl.base + BitVec.ofNat 64 off) = some d := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word_v2 hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

end AesGcmAllFw

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (P lo hi)

theorem decode_shl : V2.decode V2.isa 0x5f785508#32 = some (.ext shlI) := by
  rfl

theorem reqs_shl : V2.isa.reqs shlI = [V2.Hwcap.FP, V2.Hwcap.ASIMD] := by
  rfl

theorem lowBits_shl (v : BitVec 128) :
    V2.SimdScalar.lowBits 64 (V2.SimdScalar.lowBits 64 v <<< 56) = 0#64 ++ (lo v <<< 56) := by
  have hm : (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [V2.SimdScalar.lowBits, hm, lo, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem exec_shl (s : State) : V2.isa.exec shlI s =
    ((s.writeVReg128 8#5 (0#64 ++ (lo (s.readVReg128 8#5) <<< 56))).orFpsr 0#32).advancePC := by
  have h : V2.SimdScalar.execShiftImm false 0xf#4 0#3 0xa#5 8#5 8#5 s =
      V2.SimdScalar.finish s 8#5 (V2.SimdScalar.lowBits 64
        (V2.SimdScalar.lowBits 64 (s.readVReg128 8#5) <<< 56)) 0#32 := rfl
  show V2.SimdScalar.execShiftImm false 0xf#4 0#3 0xa#5 8#5 8#5 s = _
  rw [h, lowBits_shl]
  rfl

/-- One step of `shl d8, d8, #56` on a CPU with FP and Advanced SIMD. -/
theorem r_shl_d8 {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop}
    {s0 : State} {pc : BitVec 64} {m : Memory} {ps : PState} {rf : RegFile} {vf : VRegFile}
    (hrun : s0.status = .Running)
    (hf : V2.fetchMem V2.isa (P pl ex) m pc = some (.ext shlI))
    (hcpu : AesGcmAllFw.CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write 8#5 (0#64 ++ (lo (vf.read 8#5) <<< 56))))) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) := by
  obtain ⟨sf, h1, h2⟩ := h
  have hg : cpu.hasAll (V2.isa.reqs shlI) = true := by
    rw [reqs_shl]
    simp only [V2.Cpu.hasAll, List.all_eq_true]
    intro b hb
    exact hcpu b hb
  have hs := V2.Step.exec (E := V2.isa) (cpu := cpu) (prog := P pl ex) (s := mkS s0 pc m ps rf vf)
    (d := .ext shlI) (by simpa using hrun) (by simpa using hf)
  have e : V2.execDecoded cpu (P pl ex) (V2.Decoded.ext (E := V2.isa) shlI) (mkS s0 pc m ps rf vf) =
      mkS s0 (pc + 4#64) m ps rf (vf.write 8#5 (0#64 ++ (lo (vf.read 8#5) <<< 56))) := by
    have hg' : cpu.hasAll (V2.Decoded.ext (E := V2.isa) shlI).reqs = true := hg
    simp only [V2.execDecoded, hg', if_true]
    rw [exec_shl]
    simp only [State.readVReg128, State.writeVReg128, State.orFpsr, State.advancePC, mkS]
    rw [BitVec.or_zero]
  rw [e] at hs
  exact ⟨sf, V2.Steps.step hs h1, h2⟩

end AesGcmPort
end

section
-- module Solutions.AesGcmDebianAllPlainF.Shl
/-! # The one v2 word of the plain kernels, `shl d8, d8, #56`, as a step of a run -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem reach_shl {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement}
    {ex : String → Option (State → State)} (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat}
    (S : Slice F [0x5f785508#32]) (hF : F % 4 = 0) (hlen : F + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? F = none) {s : State} {Q : State → Prop}
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (h : Reach cpu (P pl ex) (shlS s (pl.base + BitVec.ofNat 64 (F + 4))) Q) :
    Reach cpu (P pl ex) s Q := by
  have hf : V2.fetchMem V2.isa (P pl ex) s.mem s.pc = some (.ext AesGcmPort.shlI) := by
    rw [hpc]
    exact fetch_slice_v2 hP hCL S 0 F rfl ⟨by simp, hF, hlen⟩ hr AesGcmPort.decode_shl
  have hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := fun b hb => hcpu b (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl <;> simp)
  have e : AesGcmPort.mkS s s.pc s.mem s.pstate s.regs s.vregs = s := rfl
  rw [← e]
  refine AesGcmPort.r_shl_d8 hrun hf hc ?_
  have e2 : AesGcmPort.mkS s (s.pc + 4#64) s.mem s.pstate s.regs
      (s.vregs.write 8#5 (0#64 ++ (lo (s.vregs.read 8#5) <<< 56))) =
      shlS s (pl.base + BitVec.ofNat 64 (F + 4)) := by
    rw [hpc, pc_add]; rfl
  rw [e2]; exact h

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.PBase
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Generic memory, table and key facts for the plain kernels (from Kdec `LoopMem`/`LoopMath`) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-! ## Stores -/

theorem w128_cells (m : Memory) (a b : BitVec 64) (v : BitVec 128)
    (h : ∀ j, j < 16 → b ≠ a + BitVec.ofNat 64 j) : (m.write128 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  have h4 : b ≠ a + 4#64 := h 4 (by omega)
  have h5 : b ≠ a + 5#64 := h 5 (by omega)
  have h6 : b ≠ a + 6#64 := h 6 (by omega)
  have h7 : b ≠ a + 7#64 := h 7 (by omega)
  have h8 : b ≠ a + 8#64 := h 8 (by omega)
  have h9 : b ≠ a + 9#64 := h 9 (by omega)
  have h10 : b ≠ a + 10#64 := h 10 (by omega)
  have h11 : b ≠ a + 11#64 := h 11 (by omega)
  have h12 : b ≠ a + 12#64 := h 12 (by omega)
  have h13 : b ≠ a + 13#64 := h 13 (by omega)
  have h14 : b ≠ a + 14#64 := h 14 (by omega)
  have h15 : b ≠ a + 15#64 := h 15 (by omega)
  simp only [Memory.write128, Memory.write64, Memory.write8, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, if_false]

/-! ## Reads -/

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.PAes
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The plain kernels' AES terms against FIPS 197 and SP 800-38D

`aesPre nr K p` (the state before the last round key, which the kernels XOR in from `x13`/`x14`)
with round keys `K` holding the key schedule gives `encrypt`; on the counter block `ctrW c0 j` it
gives block `j` of `GCTR`. -/

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

/-! ## Byte order of the GHASH blocks -/

theorem byteRev64_byteRev64 (d : BitVec 64) : byteRev64 (byteRev64 d) = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

theorem rev64_rev64 (v : BitVec 128) : AesGcmAllFw.rev64 (AesGcmAllFw.rev64 v) = v := by
  have e : ∀ w : BitVec 128, AesGcmAllFw.rev64 w = byteRev64 (hi w) ++ byteRev64 (lo w) := by
    intro w; unfold AesGcmAllFw.rev64; rw [revD_eq, revD_eq]; rfl
  rw [e, e, hi_append, lo_append, byteRev64_byteRev64, byteRev64_byteRev64, hi_lo_self]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.PCtrW
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The plain kernels' counter registers, in the generated terms' shape

The generated segment terms build counter block `j` as
`(zw h ||| (revW c <<< 32)) ++ (l.zeroExtend 128).truncate 64`, where `h = read64 (iv + 8)`,
`l = read64 iv` and `c` is `revW (h >>> 32)` advanced by `addW · 0x001#12` (`subW` in the tail).
`cnt h j` is that counter word after `j` increments; `blk_ctrW` identifies the block with
`ctrW (h ++ l) j` (`PMath`), and `wb_word` gives the word stored by `str w9, [x16, #12]`. -/

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmKdec (bswap32)

theorem revW_eq (x : BitVec 64) : revW x = (bswap32 (x.truncate 32)).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [revW, zw, Arm64.rev32_64, bswap32, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    interval_cases i <;> simp
  · simp only [h32, decide_false, Bool.false_and]
    split_ifs <;>
      (simp only [Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
       first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)))

theorem revW_cnt (h : BitVec 64) (j : Nat) :
    revW (cnt h j) = (bswap32 (bswap32 (h.extractLsb' 32 32) + BitVec.ofNat 32 j)).zeroExtend 64 := by
  rw [revW_eq, cnt, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_eq]

/-- The word stored by `str w9, [x16, #12]` with `x9 = revW (cnt h j)`. -/
theorem wb_word (h : BitVec 64) (j : Nat) :
    (revW (cnt h j)).truncate 32 = bswap32 (bswap32 (h.extractLsb' 32 32) + BitVec.ofNat 32 j) := by
  rw [revW_cnt]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.Loop
/-! # The main loop of the enc-128 kernel (`+0x300 … +0x5bc`)

`loop_step`: one iteration (four blocks encrypted and written, the previous four hashed), the back
branch included; `loop_run`: from the loop head to the last batch `+0x5c0` with `4 B` blocks
written. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

theorem shlS_al (s : State) (pc : BitVec 64) : (shlS s pc).spAligned = s.spAligned := rfl

end

end AesGcmPlain.E256
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.TailAcc
/-! # The GHASH accumulators of the enc-128 tail (`+0x820 … +0x8f0`)

The tail hashes its `r ≤ 4` blocks with the powers `H^r … H^1`; after some of them, with `m` still to
come, the three Karatsuba sums are `accLp H m cs`, `accHp H m cs`, `accMp H m cs` (as `accL` etc.,
each power raised by `m`). Each of `C3`, `C2`, `C1` adds one block, with the power `4`, `3`, `2`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem accLp_zero (H : BitVec 128) : ∀ cs, accLp H 0 cs = accL H cs
  | [] => rfl
  | c :: cs => by simp only [accLp, accL, tw, Nat.add_zero, accLp_zero H cs]
theorem accHp_zero (H : BitVec 128) : ∀ cs, accHp H 0 cs = accH H cs
  | [] => rfl
  | c :: cs => by simp only [accHp, accH, tw, Nat.add_zero, accHp_zero H cs]
theorem accMp_zero (H : BitVec 128) : ∀ cs, accMp H 0 cs = accM H cs
  | [] => rfl
  | c :: cs => by simp only [accMp, accM, tw, Nat.add_zero, accMp_zero H cs]

theorem accLp_snoc (H : BitVec 128) (m : Nat) (c : BitVec 128) : ∀ cs,
    accLp H m (cs ++ [c]) = accLp H (m + 1) cs ^^^ pm (lo c) (lo (tw H (m + 1)))
  | [] => by simp only [List.nil_append, accLp, List.length_nil, BitVec.xor_zero, BitVec.zero_xor,
      Nat.zero_add, Nat.add_comm 1 m]; exact BitVec.xor_comm _ _
  | d :: cs => by
    simp only [List.cons_append, accLp, List.length_append, List.length_cons, List.length_nil,
      accLp_snoc H m c cs, BitVec.xor_assoc]
    rw [show cs.length + (0 + 1) + 1 + m = cs.length + 1 + (m + 1) by omega]
theorem accHp_snoc (H : BitVec 128) (m : Nat) (c : BitVec 128) : ∀ cs,
    accHp H m (cs ++ [c]) = accHp H (m + 1) cs ^^^ pm (hi c) (hi (tw H (m + 1)))
  | [] => by simp only [List.nil_append, accHp, List.length_nil, BitVec.xor_zero, BitVec.zero_xor,
      Nat.zero_add, Nat.add_comm 1 m]; exact BitVec.xor_comm _ _
  | d :: cs => by
    simp only [List.cons_append, accHp, List.length_append, List.length_cons, List.length_nil,
      accHp_snoc H m c cs, BitVec.xor_assoc]
    rw [show cs.length + (0 + 1) + 1 + m = cs.length + 1 + (m + 1) by omega]
theorem accMp_snoc (H : BitVec 128) (m : Nat) (c : BitVec 128) : ∀ cs,
    accMp H m (cs ++ [c]) = accMp H (m + 1) cs ^^^
      pm (lo c ^^^ hi c) (lo (tw H (m + 1)) ^^^ hi (tw H (m + 1)))
  | [] => by simp only [List.nil_append, accMp, List.length_nil, BitVec.xor_zero, BitVec.zero_xor,
      Nat.zero_add, Nat.add_comm 1 m]; exact BitVec.xor_comm _ _
  | d :: cs => by
    simp only [List.cons_append, accMp, List.length_append, List.length_cons, List.length_nil,
      accMp_snoc H m c cs, BitVec.xor_assoc]
    rw [show cs.length + (0 + 1) + 1 + m = cs.length + 1 + (m + 1) by omega]

theorem xorHead_snoc (Y b : BitVec 128) (bs : List (BitVec 128)) :
    xorHead Y (bs ++ [b]) = xorHead Y bs ++ [(if bs = [] then Y else 0) ^^^ b] := by
  cases bs with
  | nil => simp [xorHead]
  | cons d bs => simp [xorHead]

/-- The block a tail segment hashes: `rev64 v5 ⊕ v8`, with `v8 = swap64 w`. -/
theorem tail_X (v w : BitVec 128) :
    AesGcmAllFw.rev64 v ^^^ swap64 w = swap64 (blkOf v ^^^ w) := by
  rw [rev64_swap]; unfold swap64; rw [lo_x, hi_x, app_x]

end AesGcmPlain.E256
end

section
-- module Solutions.AesGcmDebianAllPlainF.EFin
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The final stores of a plain kernel (shared by the encrypt and decrypt kernels)

The last segment stores the last output block at `out + 16 (N - 1)`, the counter word of `ivec`
(`str w12, [x16, #12]`) and `Xi`. From `MemAt (N - 1)`, `end_mem` gives every memory field of
`AtEnd`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D

theorem w32_cells (m : Memory) (a b : BitVec 64) (v : BitVec 32)
    (h : ∀ j, j < 4 → b ≠ a + BitVec.ofNat 64 j) : (m.write32 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  simp only [Memory.write32, Memory.write8, BitVec.add_zero, h0, h1, h2, h3, if_false]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.TailFin
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

theorem mask_x6 (x : BitVec 64) (h : x &&& 0x000000000000007f#64 = 0#64) :
    T.csel64 .LT (mAmt x) ((0x040#12).zeroExtend 64) (~~~(0#64))
      ((~~~(0#64)) >>> ((mAmt x).toNat % 64)) = ~~~(0#64) := by
  unfold mAmt; rw [h]; decide

theorem mask_x7 (x : BitVec 64) (h : x &&& 0x000000000000007f#64 = 0#64) :
    T.csel64 .LT (mAmt x) ((0x040#12).zeroExtend 64)
      ((~~~(0#64)) >>> ((mAmt x).toNat % 64)) (0#64) = ~~~(0#64) := by
  unfold mAmt; rw [h]; decide

theorem ones_app : ((~~~(0#64)) ++ (((~~~(0#64)).zeroExtend 128).truncate 64) : BitVec 128) =
    BitVec.allOnes 128 := by decide

/-! ## Memory: the counter word and the output block commute (lemmas from q677's `D256/TailFin.lean`) -/

theorem w8_congr {m m' : Memory} {b : BitVec 64} (h : m.cells b = m'.cells b) (x : BitVec 64)
    (v : BitVec 8) : (m.write8 x v).cells b = (m'.write8 x v).cells b := by
  unfold Memory.write8
  dsimp only
  by_cases e : b = x
  · subst e; simp only [if_true, Memory.rawPerm, h]
  · simp only [e, if_false, h]

theorem w64_congr {m m' : Memory} {b : BitVec 64} (h : m.cells b = m'.cells b) (x : BitVec 64)
    (v : BitVec 64) : (m.write64 x v).cells b = (m'.write64 x v).cells b := by
  unfold Memory.write64
  dsimp only
  exact w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr h _ _)
    _ _) _ _) _ _) _ _) _ _) _ _) _ _

theorem w128_congr {m m' : Memory} {b : BitVec 64} (h : m.cells b = m'.cells b) (x : BitVec 64)
    (v : BitVec 128) : (m.write128 x v).cells b = (m'.write128 x v).cells b := by
  unfold Memory.write128
  dsimp only
  exact w64_congr (w64_congr h _ _) _ _

theorem w32_congr {m m' : Memory} {b : BitVec 64} (h : m.cells b = m'.cells b) (x : BitVec 64)
    (v : BitVec 32) : (m.write32 x v).cells b = (m'.write32 x v).cells b := by
  unfold Memory.write32
  dsimp only
  exact w8_congr (w8_congr (w8_congr (w8_congr h _ _) _ _) _ _) _ _

theorem w128_w32_comm (m : Memory) (a b : BitVec 64) (v : BitVec 128) (w : BitVec 32)
    (h : ∀ i, i < 16 → ∀ j, j < 4 → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.write32 b w).write128 a v = (m.write128 a v).write32 b w := by
  apply Memory.ext
  funext c
  by_cases ha : ∃ i, i < 16 ∧ c = a + BitVec.ofNat 64 i
  · obtain ⟨i, hi, rfl⟩ := ha
    rw [w32_cells _ _ _ _ fun j hj => h i hi j hj]
    exact w128_congr (w32_cells _ _ _ _ fun j hj => h i hi j hj) _ _
  · have hc : ∀ j, j < 16 → c ≠ a + BitVec.ofNat 64 j := fun j hj e => ha ⟨j, hj, e⟩
    rw [w128_cells _ _ _ _ hc]
    exact w32_congr (w128_cells _ _ _ _ hc).symm _ _

theorem vbif_ones (d n : BitVec 128) : vbif d n (BitVec.allOnes 128) = d := by
  unfold vbif; rw [BitVec.not_allOnes, BitVec.and_zero, BitVec.xor_zero]

/-- The last block of the tail: hashed with `H^1`, reduced, stored. -/
theorem fin_ghash (H L M Hh w : BitVec 128) (s : State) (pc : BitVec 64)
    (h1 : s.regs.regs 1#5 &&& 0x000000000000007f#64 = 0#64)
    (hH : HRegs H s.vregs.regs) (h8 : s.vregs.regs 8#5 = swap64 w)
    (h9 : s.vregs.regs 9#5 = L) (h10 : s.vregs.regs 10#5 = M) (h11 : s.vregs.regs 11#5 = Hh) :
    let u := runI iE256F2 (shlS (runI iE256F1 s) pc)
    let c := blkOf (s.vregs.regs 5#5) ^^^ w
    u.vregs.regs 11#5 = AesGcmAllFw.rev64 (swap64 (red8 (L ^^^ pm (lo c) (lo (tw H 1)))
      (Hh ^^^ pm (hi c) (hi (tw H 1))) (M ^^^ pm (lo c ^^^ hi c) (lo (tw H 1) ^^^ hi (tw H 1))))) := by
  intro u c
  have h6 := mask_x6 _ h1
  have h7 := mask_x7 _ h1
  unfold mAmt at h6 h7
  simp only [u, E256F2Seg.out_v11, shlS_vregs, shlS_regs, shlS_mem]
  simp (config := { decide := true }) only [if_true, if_false, E256F1Seg.out_v8,
    E256F1Seg.out_v9, E256F1Seg.out_v10, E256F1Seg.out_v11, E256F1Seg.out_v30, E256F1Seg.out_v4, h6, h7, ones_app,
    BitVec.and_allOnes, h8, h9, h10, h11, tail_X, hH.h1, hH.m12]
  refine congrArg AesGcmAllFw.rev64 ?_
  rw [ext8_self_pg]
  refine congrArg swap64 ?_
  apply eq_of_lo_hi <;>
  simp only [red8, pmull_eq, pmull2_eq, ext8_self_pg, lo_x, hi_x, lo_swap, hi_swap, lo_append,
    hi_append, shl_c2c2, c2c2_shl, lo_zero128, hi_zero128, BitVec.xor_zero, BitVec.zero_xor, tw, c,
    lo_xor8, hi_xor8, lo_dupHi, hi_dupHi, lo_setLane0, lo_setLane1, hi_setLane1, lo_lane0,
    lo_lane1] <;>
  (ac_nf; try ac_nf)

theorem fin_rest (s : State) (pc : BitVec 64)
    (h1 : s.regs.regs 1#5 &&& 0x000000000000007f#64 = 0#64)
    (hd : ∀ i, i < 16 → ∀ j, j < 4 → s.regs.regs 2#5 + BitVec.ofNat 64 i ≠
      s.regs.regs 16#5 + 0x000000000000000c#64 + BitVec.ofNat 64 j) :
    let u := runI iE256F2 (shlS (runI iE256F1 s) pc)
    u.mem = Memory.write128 (Memory.writeSized (Memory.write128 s.mem (s.regs.regs 2#5)
      (s.vregs.regs 5#5)) .W32 (s.regs.regs 16#5 + 0x000000000000000c#64)
      (revW (s.regs.regs 12#5))) (s.regs.regs 3#5) (u.vregs.regs 11#5) ∧
    u.regs.regs 0#5 = s.regs.regs 15#5 ∧ u.sp = s.sp ∧
    (∀ r, r ∉ [0#5, 1#5, 6#5, 7#5, 9#5, 13#5, 14#5] → u.regs.regs r = s.regs.regs r) := by
  intro u
  have h6 := mask_x6 _ h1
  have h7 := mask_x7 _ h1
  unfold mAmt at h6 h7
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [u, E256F2Seg.out_mem, E256F2Seg.out_v11, shlS_vregs, shlS_regs, shlS_mem]
    simp (config := { decide := true }) only [if_true, if_false, E256F1Seg.out_v5,
      E256F1Seg.out_v0, E256F1Seg.out_v18, E256F1Seg.out_mem, E256F1Seg.out_x2, E256F1Seg.out_x16,
      E256F1Seg.out_x3, E256F1Seg.out_x9, h6, h7, ones_app, BitVec.and_allOnes, vbif_ones]
    simp only [Memory.writeSized]
    rw [w128_w32_comm _ _ _ _ _ hd]
  · simp only [u, E256F2Seg.out_x0, shlS_regs, E256F1Seg.out_x15]
  · simp only [u, (E256F2Seg.agree _).sp, shlS_sp, (E256F1Seg.agree _).sp]
  · intro r hr
    have hr0 : r ≠ 0#5 := fun e => hr (by rw [e]; simp)
    simp only [u]
    have hr1 : r ∉ [1#5, 6#5, 7#5, 9#5, 13#5, 14#5] := by
      intro hm; apply hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      tauto
    rw [E256F2Seg.x_keep _ r (by simp [hr0]), shlS_regs, E256F1Seg.x_keep _ r hr1]

end AesGcmPlain.E256
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.Tail
/-! # The tail of the enc-128 kernel: invariant between its segments

`TC k m`: `m ∈ {1,…,4}` tail blocks still to be stored (the `k` blocks before the tail written
and hashed), at the segment hashing block `N - m` (`C3`, `C2`, `C1` or `F1`): that block in `v5`,
the AES states of the later ones in `v(4 - m + i)`, `v8` the accumulator for the first tail block
(else `0`), the Karatsuba sums of the tail blocks before it in `v9`, `v10`, `v11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

theorem hl_succ (g : LG) (k j : Nat) (hkj : k ≤ j) :
    hl g k (j + 1) = hl g k j ++ [(if j = k then g.acc true k else 0) ^^^ yb g j] := by
  unfold hl
  rw [show j + 1 - k = (j - k) + 1 by omega, List.range_succ, List.map_append, List.map_cons,
    List.map_nil, xorHead_snoc, show k + (j - k) = j by omega]
  congr 3
  by_cases h : j = k
  · subst h; simp
  · have h' : j - k ≠ 0 := by omega
    simp [h, h']

end

end AesGcmPlain.E256
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.TailEnd
/-! # The last block of the enc-128 tail (`F1`, `shl`, `F2`): from `TC k 1` to the epilogue -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem sl_shlaf4 : Slice 28868 [0x5f785508#32] := by unfold Slice; decide +kernel
theorem rel_shlaf4 : opensslDebianAesGcmAllText.relocAt? 28868 = none := by decide +kernel

theorem and_7f' (N : Nat) (h : 128 * N < 2 ^ 64) :
    BitVec.ofNat 64 (128 * N) &&& 0x000000000000007f#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x000000000000007f#64 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  simp

theorem swap_swap' (Y : BitVec 128) : swap64 (swap64 Y) = Y := by
  simp only [swap64, lo_append, hi_append, hi_lo_self]

theorem xi_bytes' (Y : BitVec 128) :
    leBytes 16 (AesGcmAllFw.rev64 (swap64 Y)) = bytesOfBlock Y := by
  have h := blkOf_bytes (AesGcmAllFw.rev64 (swap64 Y))
  rw [blkOf, rev64_rev64, swap_swap'] at h
  conv_rhs => rw [h]
  rw [bytesOfBlock_blockOfBytes _ (by simp [leBytes])]

theorem hi_top (c : BitVec 128) : (hi c).extractLsb' 32 32 = c.extractLsb' 96 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and]
  rw [show 64 + (32 + i) = 96 + i by omega]
  simp; omega

theorem notin_25 {r : BitVec 5} (h : 25 ≤ r.toNat) (l : List (BitVec 5))
    (hl : ∀ x ∈ l, x.toNat < 25) : r ∉ l :=
  fun hm => by have := hl r hm; omega

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

/-- The reduced sums of all tail blocks are GHASH over the whole message. -/
theorem hl_ghash (L : Layout g m0) (k : Nat) (hk : k < g.N) :
    red8 (accL g.H (hl g k g.N)) (accH g.H (hl g k g.N)) (accM g.H (hl g k g.N)) =
      g.acc true g.N := by
  obtain ⟨n, hn⟩ : ∃ n, g.N - k = n + 1 := ⟨g.N - k - 1, by omega⟩
  have e : (List.range (n + 1)).map (fun i => yb g (k + i)) =
      yb g (k + 0) :: (List.range n).map (fun i => yb g (k + (i + 1))) := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  unfold hl
  rw [hn, e]
  simp only [xorHead]
  rw [red8_ghash, ← e]
  have := acc_step_pg L true k (n + 1) (by omega) (fun i => yb g (k + i)) (fun i _ => by
    simp only [yb, LG.hx, if_true])
  rw [this, show k + (n + 1) = g.N by omega]

/-- **The last block**: `F1`, the `shl`, `F2`, up to the epilogue. -/
theorem fin_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (E : REnv g m0 R) (houtR : Rd m0 g.out (16 * g.N)) {s : State} {k : Nat}
    (T : TC pl ex g m0 k 1 s) (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (AtEnd pl ex g m0 28932 true R) := by
  have hb := L.bound
  have hkN := T.kN
  have hkm := T.km
  have xo : ∀ r, r ∉ scr → r ≠ 5#5 → s.regs.regs r = g.r0 r := T.xo
  have e1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N) :=
    (xo _ (by decide) (by decide)).trans E.r1
  have e3 : s.regs.regs 3#5 = g.xiP := (xo _ (by decide) (by decide)).trans E.r3
  have e15 : s.regs.regs 15#5 = BitVec.ofNat 64 (16 * g.N) :=
    (xo _ (by decide) (by decide)).trans E.r15
  have e16 : s.regs.regs 16#5 = g.ivP := (xo _ (by decide) (by decide)).trans E.r16
  have h1 : s.regs.regs 1#5 &&& 0x000000000000007f#64 = 0#64 := by
    rw [e1]; exact and_7f' _ (by omega)
  have e2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (g.N - 1)) := T.x2
  refine reachE256F1 hP s _ T.run T.code (by rw [T.pc]; rfl) T.al ?_
    fun hrun1 hpc1 hCL1 hsp1 hmono1 => ?_
  · rw [baseVal.eq_1]; intro a len hl; rw [e2, add_add_ofNat_pg]
    exact (T.mem.mono _ _).1 (houtR _ _ (by omega))
  refine reach_shl hcpu hP sl_shlaf4 (by decide) (by decide) rel_shlaf4 hrun1 hCL1 hpc1 ?_
  have k2 : (runI iE256F1 s).regs.regs 2#5 = s.regs.regs 2#5 :=
    E256F1Seg.x_keep _ 2#5 (by decide)
  have k3 : (runI iE256F1 s).regs.regs 3#5 = s.regs.regs 3#5 :=
    E256F1Seg.x_keep _ 3#5 (by decide)
  have k16 : (runI iE256F1 s).regs.regs 16#5 = s.regs.regs 16#5 :=
    E256F1Seg.x_keep _ 16#5 (by decide)
  refine reachE256F2 hP _ _ (by rw [shlS_status]; exact hrun1) (by rw [shlS_mem]; exact hCL1)
    (shlS_pc _ _) (by rw [shlS_al, spAligned_of_sp_pg hsp1]; exact T.al) ?_ ?_ ?_
    fun hrun2 hpc2 hCL2 hsp2 hmono2 => ?_
  · rw [baseVal.eq_1]; intro a len hl
    rw [shlS_mem, shlS_regs, k2, e2, add_add_ofNat_pg]
    exact (hmono1 _ _).2 ((T.mem.mono _ _).2 (L.outW _ _ (by omega)))
  · rw [baseVal.eq_1]; intro a len hl
    rw [shlS_mem, shlS_regs, k16, e16]
    exact (hmono1 _ _).2 ((T.mem.mono _ _).2 (L.ivW _ _ hl))
  · rw [baseVal.eq_1]; intro a len hl
    rw [shlS_mem, shlS_regs, k3, e3]
    exact (hmono1 _ _).2 ((T.mem.mono _ _).2 (L.xiW _ _ hl))
  obtain ⟨a9, a10, a11⟩ := T.acc (by decide)
  have hg := fin_ghash g.H _ _ _ _ s (pl.base + BitVec.ofNat 64 (28868 + 4)) h1 T.h T.v8 a9 a10 a11
  have hd : ∀ i, i < 16 → ∀ j, j < 4 → s.regs.regs 2#5 + BitVec.ofNat 64 i ≠
      s.regs.regs 16#5 + 0x000000000000000c#64 + BitVec.ofNat 64 j := by
    intro i hi j hj e
    rw [e2, e16, add_add_ofNat_pg, show (0x000000000000000c#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
      add_add_ofNat_pg] at e
    exact L.ivD (12 + j) (by omega) (16 * (g.N - 1) + i) (by omega) e.symm
  have hr := fin_rest s (pl.base + BitVec.ofNat 64 (28868 + 4)) h1 hd
  simp only at hg hr
  generalize hu : runI iE256F2 (shlS (runI iE256F1 s) (pl.base + BitVec.ofNat 64 (28868 + 4))) = u
    at hrun2 hpc2 hCL2 hsp2 hmono2 hg hr ⊢
  obtain ⟨rm, r0, rsp, rk⟩ := hr
  -- the accumulator
  have hs := hl_succ g k (g.N - 1) (by omega)
  rw [show g.N - 1 + 1 = g.N by omega] at hs
  have hc : blkOf (s.vregs.regs 5#5) ^^^ (if g.N - 1 = k then g.acc true k else 0) =
      (if g.N - 1 = k then g.acc true k else 0) ^^^ yb g (g.N - 1) := by
    rw [blkOf_bytes, T.ct, BitVec.xor_comm]; rfl
  rw [hc] at hg
  have hX : leBytes 16 (u.vregs.regs 11#5) = bytesOfBlock (g.acc true g.N) := by
    rw [hg, xi_bytes', ← hl_ghash L k hkN, ← accLp_zero, ← accHp_zero, ← accMp_zero, hs,
      accLp_snoc, accHp_snoc, accMp_snoc, Nat.zero_add]
  have hw : (revW (s.regs.regs 12#5)).truncate 32 = AesGcmKdec.bswap32
      (AesGcmKdec.bswap32 (g.c0.extractLsb' 96 32) + BitVec.ofNat 32 g.N) := by
    rw [T.x12, wb_word, hi_top]
  obtain ⟨mf, mp, mw, mo, mx, mi⟩ := end_mem_pg L T.mem (by omega) true _ _ _ T.ct hw hX u.mem
    (by rw [rm, e2, e16, e3])
  refine Reach.done_pg
    { pc := hpc2, run := hrun2, code := hCL2
      al := by rw [spAligned_of_sp_pg hsp2, shlS_al, spAligned_of_sp_pg hsp1]; exact T.al
      sp := by rw [rsp]; exact T.sp
      x0 := by rw [r0, e15]
      hi := fun r hr => by
        rw [rk r (notin_25 hr _ (by decide)), xo r (notin_25 hr _ (by decide))
          (fun e => by rw [e] at hr; simp at hr)]
        exact E.keep r (Or.inr (Or.inr hr))
      frame := mf, perm := mp, wok := mw, out := mo, xi := mx, iv := mi }

/-- **The tail**: from `TailIn k` to the epilogue. -/
theorem tail_run_pg_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (E : REnv g m0 R) (houtR : Rd m0 g.out (16 * g.N)) {s : State} {k : Nat}
    (I : TailIn pl ex g m0 k s) (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (AtEnd pl ex g m0 28932 true R) := by
  have kN := I.kN
  have Nk := I.Nk
  refine (tail_start_pg hP L E I).trans fun t T => ?_
  obtain h | h | h | h : g.N - k = 1 ∨ g.N - k = 2 ∨ g.N - k = 3 ∨ g.N - k = 4 := by omega
  · rw [h] at T; exact fin_step hP L E houtR T
  · rw [h] at T
    exact (c1_step_pg hP L E T).trans fun t T => fin_step hP L E houtR T
  · rw [h] at T
    exact ((c2_step_pg hP L E T).trans fun t T => c1_step_pg hP L E T).trans
      fun t T => fin_step hP L E houtR T
  · rw [h] at T
    exact (((c3_step_pg hP L E T).trans fun t T => c2_step_pg hP L E T).trans
      fun t T => c1_step_pg hP L E T).trans fun t T => fin_step hP L E houtR T

end

end AesGcmPlain.E256
end

theorem solution : type_of% @AesGcmPlain.E256.tail_run_pg_oai := @AesGcmPlain.E256.tail_run_pg_oai
