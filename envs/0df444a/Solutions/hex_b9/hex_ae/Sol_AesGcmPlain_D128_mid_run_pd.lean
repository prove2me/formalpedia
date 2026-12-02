-- Prove2me | solution 1 for AesGcmPlain.D128.mid_run_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:03:48.657816+00:00
-- url     : https://prove2.me/submissions/407a63cd-4025-48c6-be95-69241976e179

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
import Definitions.hex_cb.hex_7b.Def_PlnD000
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_f5.hex_18.Thm_AesGcmAllFw_Reach_done_pd
import Theorems.hex_f4.hex_4a.Thm_AesGcmAllFw_add_add_ofNat_pd
import Theorems.hex_1d.hex_e8.Thm_AesGcmAllFw_canRead_slice_pd
import Theorems.hex_4a.hex_33.Thm_AesGcmAllFw_hi_append_pd
import Theorems.hex_d4.hex_4d.Thm_AesGcmAllFw_hi_lo_self_pd
import Theorems.hex_c7.hex_30.Thm_AesGcmAllFw_lo_append_pd
import Theorems.hex_c6.hex_34.Thm_AesGcmPlain_D128_fb_step_pd
import Theorems.hex_6f.hex_28.Thm_AesGcmPlain_D128_lane0_x_pd
import Theorems.hex_73.hex_43.Thm_AesGcmPlain_D128_lane1_x_pd
import Theorems.hex_38.hex_f4.Thm_AesGcmPlain_D128_lb_step_pd
import Theorems.hex_73.hex_cc.Thm_AesGcmPlain_D128_loop_ghash_pd
import Theorems.hex_55.hex_6f.Thm_AesGcmPlain_D128_out_blk_pd
import Theorems.hex_35.hex_80.Thm_AesGcmPlain_D128_shlS_al_pd
import Theorems.hex_04.hex_d8.Thm_AesGcmPlain_acc_step_pd
import Theorems.hex_30.hex_80.Thm_AesGcmPlain_blkOf_bytes_pd
import Theorems.hex_26.hex_e5.Thm_AesGcmPlain_memAt_wb_pd
import Theorems.hex_15.hex_7a.Thm_AesGcmPlain_reach_shl_pd
import Theorems.hex_a5.hex_9d.Thm_AesGcmPlain_rev64_rev64_pd

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Pieces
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
-- module Solutions.AesGcmDebianAllPlainD.Fw.MkS
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Exec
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

/-- One instruction on an abstract state: fetch `i`, compute `execInstWithSvc` (rewrite it with
the `ex_*` lemmas). The gate is discharged from the proof's `CpuHas` hypothesis (or, for an
instruction that needs no capability, from `cpuHas_nil`). -/
theorem Reach.mk {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg h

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
-- module Solutions.AesGcmDebianAllPlainD.Fw.Program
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
-- module Solutions.AesGcmDebianAllPlainD.Fw.Int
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

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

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
-- module Solutions.AesGcmDebianAllPlainD.Run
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

theorem readGpr_base {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) :
    s.readReg64 (.gpr n) = baseVal s0 (some n) + BitVec.ofNat 64 (d n) := by
  rw [AesGcmAllFw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Writing a base register `n` with its old value plus `inc`. -/
theorem rel_write {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (inc : BitVec 64) :
    Rel B s0 (upd d n (d n + inc.toNat)) (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc)) := by
  have e : s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc) =
      { s with regs := ⟨upd s.regs.regs n (s.readReg64 (.gpr n) + inc)⟩ } := by
    have := AesGcmAllFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n
      (s.readReg64 (.gpr n) + inc)
    rw [AesGcmAllFw.mkS_self, if_neg hn31] at this
    exact this
  rw [e]
  refine ⟨fun k hk => ?_, r.sp, r.al, r.mono⟩
  show upd s.regs.regs n _ k = s0.regs.regs k + BitVec.ofNat 64 (upd d n _ k)
  by_cases h : k = n
  · subst h
    simp only [upd_same]
    rw [AesGcmAllFw.readGpr_eq s k hn31, r.regs k hk, BitVec.add_assoc, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [upd_ne _ _ h, upd_ne _ _ h]; exact r.regs k hk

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

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem Wr.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

/-! ## The plain kernels' extra shapes -/

theorem simdLoadRegs_rest (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).regs = s.regs ∧ (simdLoadRegs sz m n vt ea s).sp = s.sp ∧
        (simdLoadRegs sz m n vt ea s).mem = s.mem
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    exact simdLoadRegs_rest sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))

theorem one_stpx_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.stp .W64 (.gpr a) (.gpr b) (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 8, true⟩, ⟨some n, d n + 8, 8, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_cons_self ..)) (readGpr_base r hn h31),
    perm_wr r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + 8#64 = _
    rw [readGpr_base r hn h31, BitVec.add_assoc, BitVec.ofNat_add (d n) 8]
  · have r1 : Rel B s0 d (s.setMem ((s.mem.write64 (s.readReg64 (.gpr n)) (s.readReg64 (.gpr a))).write64
        (s.readReg64 (.gpr n) + 8#64) (s.readReg64 (.gpr b)))) :=
      rel_of r rfl rfl (Mono.trans (mono_write64 _ _ _) (mono_write64 _ _ _))
    exact rel_of (rel_write r1 hn h31 off) rfl rfl (Mono.refl _)

theorem one_ld1_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz 1 (.gpr n) true 31#5 vt) d (upd d n (d n + (16#64).toNat))
      [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have hl := simdLoadRegs_rest (SimdMemSize.ofQ true) s.mem 1 vt (s.readReg64 (.gpr n)) s
  have r1 := rel_of r hl.1 hl.2.1 (by rw [hl.2.2]; exact Mono.refl _)
  have r2 := rel_write r1 hn h31 16#64
  have e2 : ∀ ea : BitVec 64, (simdLoadRegs (SimdMemSize.ofQ true) s.mem 1 vt ea s).readReg64 (.gpr n) =
      s.readReg64 (.gpr n) := fun ea => by
    have := (simdLoadRegs_rest (SimdMemSize.ofQ true) s.mem 1 vt ea s).1
    rw [AesGcmAllFw.readGpr_eq _ n h31, AesGcmAllFw.readGpr_eq _ n h31, this]
  rw [e2] at r2
  exact rel_of r2 rfl rfl (Mono.refl _)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.Run2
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

/-- One instruction fetched from the text at offset `F`. -/
theorem fetch1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

/-- A conditional branch. -/
theorem reach_bcond {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {c : CondCode} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.bCond c off))
    (k : Reach cpu p { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } Q) :
    Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_bcond]
  exact k

/-! ## The signed conditions after `cmp a, b` -/

theorem cond_ge (a b : BitVec 64) :
    ConditionHolds .GE (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt ≤ a.toInt) := by
  have h : (AddWithCarry64 a (~~~b) true).2.n = (a - b).msb := by
    show (AddWithCarry64 a (~~~b) true).1.msb = _
    rw [awc_sub]
  have hv : (AddWithCarry64 a (~~~b) true).2.v =
      ((1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).msb != (a - b).msb) := by
    show (_ != (AddWithCarry64 a (~~~b) true).1.msb) = _
    rw [awc_sub]; rfl
  have hs : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)) =
      a.signExtend 65 - b.signExtend 65 := by
    rw [BitVec.signExtend_not (by omega : 0 < 64), BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  have hw : (a.signExtend 65 - b.signExtend 65).toInt = a.toInt - b.toInt := by
    have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
    have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
    rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega)]
    apply Int.bmod_eq_of_le <;> omega
  show ((AddWithCarry64 a (~~~b) true).2.n == (AddWithCarry64 a (~~~b) true).2.v) = _
  rw [h, hv, hs]
  have m65 : (a.signExtend 65 - b.signExtend 65).msb = decide (a.toInt - b.toInt < 0) := by
    rw [BitVec.msb_eq_toInt, hw]
  have m64 : (a - b).msb = decide ((a - b).toInt < 0) := BitVec.msb_eq_toInt
  rw [m65, m64, BitVec.toInt_sub]
  have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
  have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
  have key : (decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) ==
      (decide (a.toInt - b.toInt < 0) != decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0))) =
      !(decide (a.toInt - b.toInt < 0)) := by
    cases decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) <;>
      cases decide (a.toInt - b.toInt < 0) <;> rfl
  rw [key, ← decide_not, decide_eq_decide]
  omega

theorem cond_lt (a b : BitVec 64) :
    ConditionHolds .LT (AddWithCarry64 a (~~~b) true).2 = decide (a.toInt < b.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .LT ps = !(ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, ← decide_not, decide_eq_decide]
  omega

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.Branches
/-! Generated by `proofs/plain_tools/branches.py`: the branches of `aes_gcm_dec_128_kernel`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain.D128
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmPlain

theorem sl_23c : Slice 18668 [1409297354#32] := by unfold Slice; decide +kernel
theorem br_23c {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 18668)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt ≤ a.toInt then 20068 else 18672) } Q) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_23c (i := .bCond (Arm64.CondCode.GE) 0x0000000000000578#64) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GE s.pstate then s.pc + 0x0000000000000578#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt ≤ a.toInt then 20068 else 18672) := by
    rw [hf, cond_ge, hpc]
    by_cases h : b.toInt ≤ a.toInt
    · simp only [h, decide_true, if_true]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 18668 + 0x0000000000000578#64 = BitVec.ofNat 64 20068 by decide]
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

theorem sl_57c : Slice 19500 [1426057803#32] := by unfold Slice; decide +kernel
theorem br_57c {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 19500)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if a.toInt < b.toInt then 18804 else 19504) } Q) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_57c (i := .bCond (Arm64.CondCode.LT) 0xfffffffffffffd48#64) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .LT s.pstate then s.pc + 0xfffffffffffffd48#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if a.toInt < b.toInt then 18804 else 19504) := by
    rw [hf, cond_lt, hpc]
    by_cases h : a.toInt < b.toInt
    · simp only [h, decide_true, if_true]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 19500 + 0xfffffffffffffd48#64 = BitVec.ofNat 64 18804 by decide]
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.Sym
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
-- module Solutions.AesGcmDebianAllPlainD.Lanes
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

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.PCtrW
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

theorem addW_one (x : BitVec 64) : addW x 0x001#12 = (x.truncate 32 + 1#32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [addW, zw, Arm64.AddWithCarry32, BitVec.toNat_add]
  omega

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

theorem cnt_succ (h : BitVec 64) (j : Nat) : addW (cnt h j) 0x001#12 = cnt h (j + 1) := by
  rw [addW_one, cnt, cnt]
  congr 1
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq,
    BitVec.ofNat_add, BitVec.add_assoc]

theorem revW_cnt (h : BitVec 64) (j : Nat) :
    revW (cnt h j) = (bswap32 (bswap32 (h.extractLsb' 32 32) + BitVec.ofNat 32 j)).zeroExtend 64 := by
  rw [revW_eq, cnt, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_eq]

/-- **Counter block `j`** as the generated terms build it from `h = read64 (iv + 8)` and
`l = read64 iv`. -/
theorem blk_ctrW (h l : BitVec 64) (j : Nat) :
    (zw h ||| (revW (cnt h j) <<< 32)) ++ (l.zeroExtend 128).truncate 64 = ctrW (h ++ l) j := by
  have e1 : (h ++ l).extractLsb' 96 32 = h.extractLsb' 32 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬ 96 + i < 64 by omega, show 96 + i - 64 = 32 + i by omega]
  rw [revW_cnt, ctrW, e1]
  generalize bswap32 (bswap32 (h.extractLsb' 32 32) + BitVec.ofNat 32 j) = t
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [zw, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth]
  by_cases h1 : i < 64
  · simp [h1, hi]
  · by_cases h2 : i - 64 < 32
    · simp [h1, h2, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
    · simp [h1, h2, show i - 64 < 64 by omega, show i - 64 - 32 = i - 96 by omega, show i - 96 < 64 by omega]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128L1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128L1`, function
offsets 0x2c4 to 0x458 of `aes_gcm_dec_128_kernel` (text offset 18804). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sD128L1 : Slice 18804 wD128L1 := by unfold Slice wD128L1; decide +kernel
theorem dD128L1 : wD128L1.map decode = iD128L1.map some := by decide +kernel
theorem gD128L1 : ∀ i ∈ iD128L1, Good i := by
  unfold iD128L1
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
theorem chainD128L1 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5] s d (runI iD128L1 s) → d 0#5 = 16 → d 2#5 = 16 → Q (runI iD128L1 s)) :
    chain Q iD128L1 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5] iD128L1 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iD128L1
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_stpx_post 0x15#5 0x16#5 0x02#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_ld1_post 0x0#2 0x04#5 0x00#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      Sim.nil _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachD128L1 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 18804) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (h : (runI iD128L1 s).status = .Running →
      (runI iD128L1 s).pc = pl.base + BitVec.ofNat 64 19208 →
      (P pl ex).CodeLoaded (runI iD128L1 s).mem → (runI iD128L1 s).sp = s.sp →
      Mono s.mem (runI iD128L1 s).mem → Reach cpu (P pl ex) (runI iD128L1 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sD128L1 dD128L1 gD128L1 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainD128L1 s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128L1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128L1`
(function offsets 0x2c4 to 0x458 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128L1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

theorem sym_ok : (T.run iD128L1 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iD128L1 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iD128L1 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.mc (.aese (.v 23#5) (.mc (.aese (.v 22#5) (.mc (.aese (.v 21#5) (.mc (.aese (.v 20#5) (.mc (.aese (.v 19#5) (.mc (.aese (.v 18#5) (.v 0#5))))))))))))))))) := by decide +kernel
theorem out_v0 (s : State) : (runI iD128L1 s).vregs.regs 0#5 =
    (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (rnd (s.vregs.regs 23#5) (rnd (s.vregs.regs 22#5) (rnd (s.vregs.regs 21#5) (rnd (s.vregs.regs 20#5) (rnd (s.vregs.regs 19#5) (rnd (s.vregs.regs 18#5) (s.vregs.regs 0#5))))))))) := by
  rw [(agree s).v, sym_v0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v1 : sym.v 1#5 = (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.mc (.aese (.v 23#5) (.mc (.aese (.v 22#5) (.mc (.aese (.v 21#5) (.mc (.aese (.v 20#5) (.mc (.aese (.v 19#5) (.mc (.aese (.v 18#5) (.v 1#5))))))))))))))))) := by decide +kernel
theorem out_v1 (s : State) : (runI iD128L1 s).vregs.regs 1#5 =
    (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (rnd (s.vregs.regs 23#5) (rnd (s.vregs.regs 22#5) (rnd (s.vregs.regs 21#5) (rnd (s.vregs.regs 20#5) (rnd (s.vregs.regs 19#5) (rnd (s.vregs.regs 18#5) (s.vregs.regs 1#5))))))))) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v2 : sym.v 2#5 = (.mc (.aese (.v 22#5) (.mc (.aese (.v 21#5) (.mc (.aese (.v 20#5) (.mc (.aese (.v 19#5) (.mc (.aese (.v 18#5) (.fmovHi (.reg 9#5) (.fmovD (.reg 10#5))))))))))))) := by decide +kernel
theorem out_v2 (s : State) : (runI iD128L1 s).vregs.regs 2#5 =
    (rnd (s.vregs.regs 22#5) (rnd (s.vregs.regs 21#5) (rnd (s.vregs.regs 20#5) (rnd (s.vregs.regs 19#5) (rnd (s.vregs.regs 18#5) ((s.regs.regs 9#5) ++ ((((s.regs.regs 10#5)).zeroExtend 128)).truncate 64)))))) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.mc (.aese (.v 20#5) (.mc (.aese (.v 19#5) (.mc (.aese (.v 18#5) (.fmovHi (.orl (.reg 11#5) (.revw (.reg 12#5)) 32) (.fmovD (.reg 10#5))))))))) := by decide +kernel
theorem out_v3 (s : State) : (runI iD128L1 s).vregs.regs 3#5 =
    (rnd (s.vregs.regs 20#5) (rnd (s.vregs.regs 19#5) (rnd (s.vregs.regs 18#5) (((s.regs.regs 11#5) ||| ((revW (s.regs.regs 12#5)) <<< 32)) ++ ((((s.regs.regs 10#5)).zeroExtend 128)).truncate 64)))) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.q (.w64 (.w64 .init (.reg 2#5) (.xor (.lane (.v 2#5) 0) (.reg 13#5))) (.add (.reg 2#5) 8#64) (.xor (.lane (.v 2#5) 1) (.reg 14#5))) (.reg 0#5)) := by decide +kernel
theorem out_v4 (s : State) : (runI iD128L1 s).vregs.regs 4#5 =
    (Memory.read128 (Memory.write64 (Memory.write64 s.mem (s.regs.regs 2#5) (((getSimdLane (s.vregs.regs 2#5) 64 0).truncate 64) ^^^ (s.regs.regs 13#5))) ((s.regs.regs 2#5) + 8#64) (((getSimdLane (s.vregs.regs 2#5) 64 1).truncate 64) ^^^ (s.regs.regs 14#5))) (s.regs.regs 0#5)) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.v 12#5) := by decide +kernel
theorem out_v12 (s : State) : (runI iD128L1 s).vregs.regs 12#5 =
    (s.vregs.regs 12#5) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v13 : sym.v 13#5 = (.v 13#5) := by decide +kernel
theorem out_v13 (s : State) : (runI iD128L1 s).vregs.regs 13#5 =
    (s.vregs.regs 13#5) := by
  rw [(agree s).v, sym_v13]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v14 : sym.v 14#5 = (.v 14#5) := by decide +kernel
theorem out_v14 (s : State) : (runI iD128L1 s).vregs.regs 14#5 =
    (s.vregs.regs 14#5) := by
  rw [(agree s).v, sym_v14]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v15 : sym.v 15#5 = (.v 15#5) := by decide +kernel
theorem out_v15 (s : State) : (runI iD128L1 s).vregs.regs 15#5 =
    (s.vregs.regs 15#5) := by
  rw [(agree s).v, sym_v15]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = (.v 16#5) := by decide +kernel
theorem out_v16 (s : State) : (runI iD128L1 s).vregs.regs 16#5 =
    (s.vregs.regs 16#5) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.v 17#5) := by decide +kernel
theorem out_v17 (s : State) : (runI iD128L1 s).vregs.regs 17#5 =
    (s.vregs.regs 17#5) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.v 18#5) := by decide +kernel
theorem out_v18 (s : State) : (runI iD128L1 s).vregs.regs 18#5 =
    (s.vregs.regs 18#5) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.v 19#5) := by decide +kernel
theorem out_v19 (s : State) : (runI iD128L1 s).vregs.regs 19#5 =
    (s.vregs.regs 19#5) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iD128L1 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iD128L1 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.v 22#5) := by decide +kernel
theorem out_v22 (s : State) : (runI iD128L1 s).vregs.regs 22#5 =
    (s.vregs.regs 22#5) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v23 : sym.v 23#5 = (.v 23#5) := by decide +kernel
theorem out_v23 (s : State) : (runI iD128L1 s).vregs.regs 23#5 =
    (s.vregs.regs 23#5) := by
  rw [(agree s).v, sym_v23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.v 24#5) := by decide +kernel
theorem out_v24 (s : State) : (runI iD128L1 s).vregs.regs 24#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v25 : sym.v 25#5 = (.v 25#5) := by decide +kernel
theorem out_v25 (s : State) : (runI iD128L1 s).vregs.regs 25#5 =
    (s.vregs.regs 25#5) := by
  rw [(agree s).v, sym_v25]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v26 : sym.v 26#5 = (.v 26#5) := by decide +kernel
theorem out_v26 (s : State) : (runI iD128L1 s).vregs.regs 26#5 =
    (s.vregs.regs 26#5) := by
  rw [(agree s).v, sym_v26]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v27 : sym.v 27#5 = (.v 27#5) := by decide +kernel
theorem out_v27 (s : State) : (runI iD128L1 s).vregs.regs 27#5 =
    (s.vregs.regs 27#5) := by
  rw [(agree s).v, sym_v27]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iD128L1 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 16#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iD128L1 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x5 : sym.x 5#5 = (.reg 5#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x5 (s : State) : (runI iD128L1 s).regs.regs 5#5 =
    (s.regs.regs 5#5) := by
  rw [(agree s).x, sym_x5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iD128L1 s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x11 : sym.x 11#5 = (.reg 11#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x11 (s : State) : (runI iD128L1 s).regs.regs 11#5 =
    (s.regs.regs 11#5) := by
  rw [(agree s).x, sym_x11]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x12 : sym.x 12#5 = (.addw (.reg 12#5) 0x001#12) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x12 (s : State) : (runI iD128L1 s).regs.regs 12#5 =
    (addW (s.regs.regs 12#5) 0x001#12) := by
  rw [(agree s).x, sym_x12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x13 : sym.x 13#5 = (.reg 13#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x13 (s : State) : (runI iD128L1 s).regs.regs 13#5 =
    (s.regs.regs 13#5) := by
  rw [(agree s).x, sym_x13]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x14 : sym.x 14#5 = (.reg 14#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x14 (s : State) : (runI iD128L1 s).regs.regs 14#5 =
    (s.regs.regs 14#5) := by
  rw [(agree s).x, sym_x14]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x23 : sym.x 23#5 = (.xor (.lane (.xor (.v 7#5) (.v 3#5)) 0) (.reg 13#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x23 (s : State) : (runI iD128L1 s).regs.regs 23#5 =
    (((getSimdLane ((s.vregs.regs 7#5) ^^^ (s.vregs.regs 3#5)) 64 0).truncate 64) ^^^ (s.regs.regs 13#5)) := by
  rw [(agree s).x, sym_x23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x24 : sym.x 24#5 = (.xor (.lane (.xor (.v 7#5) (.v 3#5)) 1) (.reg 14#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x24 (s : State) : (runI iD128L1 s).regs.regs 24#5 =
    (((getSimdLane ((s.vregs.regs 7#5) ^^^ (s.vregs.regs 3#5)) 64 1).truncate 64) ^^^ (s.regs.regs 14#5)) := by
  rw [(agree s).x, sym_x24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

/-- The general registers the segment writes are among `[0#5, 2#5, 9#5, 12#5, 21#5, 22#5, 23#5, 24#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 2#5, 9#5, 12#5, 21#5, 22#5, 23#5, 24#5] : List (BitVec 5))) :
    (runI iD128L1 s).regs.regs r = s.regs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([0#5, 2#5, 9#5, 12#5, 21#5, 22#5, 23#5, 24#5] : List (BitVec 5)) → decide (sym.x r = .reg r) = true := by
    decide +kernel
  rw [(agree s).x, of_decide_eq_true (h' r h)]; simp only [T.A.den]

theorem sym_m : sym.m = (.w64 (.w64 .init (.reg 2#5) (.xor (.lane (.v 2#5) 0) (.reg 13#5))) (.add (.reg 2#5) 8#64) (.xor (.lane (.v 2#5) 1) (.reg 14#5))) := by decide +kernel
theorem out_mem (s : State) : (runI iD128L1 s).mem =
    (Memory.write64 (Memory.write64 s.mem (s.regs.regs 2#5) (((getSimdLane (s.vregs.regs 2#5) 64 0).truncate 64) ^^^ (s.regs.regs 13#5))) ((s.regs.regs 2#5) + 8#64) (((getSimdLane (s.vregs.regs 2#5) 64 1).truncate 64) ^^^ (s.regs.regs 14#5))) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmPlain.D128L1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128L2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128L2`, function
offsets 0x45c to 0x57c of `aes_gcm_dec_128_kernel` (text offset 19212). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sD128L2 : Slice 19212 wD128L2 := by unfold Slice wD128L2; decide +kernel
theorem dD128L2 : wD128L2.map decode = iD128L2.map some := by decide +kernel
theorem gD128L2 : ∀ i ∈ iD128L2, Good i := by
  unfold iD128L2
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
theorem chainD128L2 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 48)
    (hO : Wr s.mem (baseVal s (some 2#5)) 48)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5] s d (runI iD128L2 s) → d 0#5 = 48 → d 2#5 = 48 → Q (runI iD128L2 s)) :
    chain Q iD128L2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5] iD128L2 (fun _ => 0) d acc ∧ (d 0#5 = 48 ∧ d 2#5 = 48) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iD128L2
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_stpx_post 0x17#5 0x18#5 0x02#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_ld1_post 0x0#2 0x05#5 0x00#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_ld1_post 0x0#2 0x06#5 0x00#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_ld1_post 0x0#2 0x07#5 0x00#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_stpx_post 0x06#5 0x07#5 0x02#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_stpx_post 0x13#5 0x14#5 0x02#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachD128L2 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 19212) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 48)
    (hO : Wr s.mem (baseVal s (some 2#5)) 48)
    (h : (runI iD128L2 s).status = .Running →
      (runI iD128L2 s).pc = pl.base + BitVec.ofNat 64 19500 →
      (P pl ex).CodeLoaded (runI iD128L2 s).mem → (runI iD128L2 s).sp = s.sp →
      Mono s.mem (runI iD128L2 s).mem → Reach cpu (P pl ex) (runI iD128L2 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sD128L2 dD128L2 gD128L2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainD128L2 s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128L2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128L2`
(function offsets 0x45c to 0x57c of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128L2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

theorem sym_ok : (T.run iD128L2 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iD128L2 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iD128L2 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.fmovHi (.orl (.reg 11#5) (.revw (.reg 12#5)) 32) (.fmovD (.reg 10#5))) := by decide +kernel
theorem out_v0 (s : State) : (runI iD128L2 s).vregs.regs 0#5 =
    (((s.regs.regs 11#5) ||| ((revW (s.regs.regs 12#5)) <<< 32)) ++ ((((s.regs.regs 10#5)).zeroExtend 128)).truncate 64) := by
  rw [(agree s).v, sym_v0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v1 : sym.v 1#5 = (.fmovHi (.orl (.reg 11#5) (.revw (.addw (.reg 12#5) 0x001#12)) 32) (.fmovD (.reg 10#5))) := by decide +kernel
theorem out_v1 (s : State) : (runI iD128L2 s).vregs.regs 1#5 =
    (((s.regs.regs 11#5) ||| ((revW (addW (s.regs.regs 12#5) 0x001#12)) <<< 32)) ++ ((((s.regs.regs 10#5)).zeroExtend 128)).truncate 64) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v2 : sym.v 2#5 = (.xor (.q (.w64 (.w64 .init (.reg 2#5) (.reg 23#5)) (.add (.reg 2#5) 8#64) (.reg 24#5)) (.add (.reg 0#5) 16#64)) (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.mc (.aese (.v 23#5) (.v 2#5))))))))))) := by decide +kernel
theorem out_v2 (s : State) : (runI iD128L2 s).vregs.regs 2#5 =
    ((Memory.read128 (Memory.write64 (Memory.write64 s.mem (s.regs.regs 2#5) (s.regs.regs 23#5)) ((s.regs.regs 2#5) + 8#64) (s.regs.regs 24#5)) ((s.regs.regs 0#5) + 16#64)) ^^^ (aese (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (rnd (s.vregs.regs 23#5) (s.vregs.regs 2#5))))))) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.mc (.aese (.v 23#5) (.mc (.aese (.v 22#5) (.mc (.aese (.v 21#5) (.v 3#5)))))))))))))) := by decide +kernel
theorem out_v3 (s : State) : (runI iD128L2 s).vregs.regs 3#5 =
    (aese (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (rnd (s.vregs.regs 23#5) (rnd (s.vregs.regs 22#5) (rnd (s.vregs.regs 21#5) (s.vregs.regs 3#5)))))))) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.rev64 (.v 4#5)) := by decide +kernel
theorem out_v4 (s : State) : (runI iD128L2 s).vregs.regs 4#5 =
    (AesGcmAllFw.rev64 (s.vregs.regs 4#5)) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.rev64 (.q (.w64 (.w64 .init (.reg 2#5) (.reg 23#5)) (.add (.reg 2#5) 8#64) (.reg 24#5)) (.reg 0#5))) := by decide +kernel
theorem out_v5 (s : State) : (runI iD128L2 s).vregs.regs 5#5 =
    (AesGcmAllFw.rev64 (Memory.read128 (Memory.write64 (Memory.write64 s.mem (s.regs.regs 2#5) (s.regs.regs 23#5)) ((s.regs.regs 2#5) + 8#64) (s.regs.regs 24#5)) (s.regs.regs 0#5))) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.q (.w64 (.w64 .init (.reg 2#5) (.reg 23#5)) (.add (.reg 2#5) 8#64) (.reg 24#5)) (.add (.reg 0#5) 16#64)) := by decide +kernel
theorem out_v6 (s : State) : (runI iD128L2 s).vregs.regs 6#5 =
    (Memory.read128 (Memory.write64 (Memory.write64 s.mem (s.regs.regs 2#5) (s.regs.regs 23#5)) ((s.regs.regs 2#5) + 8#64) (s.regs.regs 24#5)) ((s.regs.regs 0#5) + 16#64)) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.q (.w64 (.w64 .init (.reg 2#5) (.reg 23#5)) (.add (.reg 2#5) 8#64) (.reg 24#5)) (.add (.add (.reg 0#5) 16#64) 16#64)) := by decide +kernel
theorem out_v7 (s : State) : (runI iD128L2 s).vregs.regs 7#5 =
    (Memory.read128 (Memory.write64 (Memory.write64 s.mem (s.regs.regs 2#5) (s.regs.regs 23#5)) ((s.regs.regs 2#5) + 8#64) (s.regs.regs 24#5)) (((s.regs.regs 0#5) + 16#64) + 16#64)) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.v 12#5) := by decide +kernel
theorem out_v12 (s : State) : (runI iD128L2 s).vregs.regs 12#5 =
    (s.vregs.regs 12#5) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v13 : sym.v 13#5 = (.v 13#5) := by decide +kernel
theorem out_v13 (s : State) : (runI iD128L2 s).vregs.regs 13#5 =
    (s.vregs.regs 13#5) := by
  rw [(agree s).v, sym_v13]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v14 : sym.v 14#5 = (.v 14#5) := by decide +kernel
theorem out_v14 (s : State) : (runI iD128L2 s).vregs.regs 14#5 =
    (s.vregs.regs 14#5) := by
  rw [(agree s).v, sym_v14]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v15 : sym.v 15#5 = (.v 15#5) := by decide +kernel
theorem out_v15 (s : State) : (runI iD128L2 s).vregs.regs 15#5 =
    (s.vregs.regs 15#5) := by
  rw [(agree s).v, sym_v15]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = (.v 16#5) := by decide +kernel
theorem out_v16 (s : State) : (runI iD128L2 s).vregs.regs 16#5 =
    (s.vregs.regs 16#5) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.v 17#5) := by decide +kernel
theorem out_v17 (s : State) : (runI iD128L2 s).vregs.regs 17#5 =
    (s.vregs.regs 17#5) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.v 18#5) := by decide +kernel
theorem out_v18 (s : State) : (runI iD128L2 s).vregs.regs 18#5 =
    (s.vregs.regs 18#5) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.v 19#5) := by decide +kernel
theorem out_v19 (s : State) : (runI iD128L2 s).vregs.regs 19#5 =
    (s.vregs.regs 19#5) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iD128L2 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iD128L2 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.v 22#5) := by decide +kernel
theorem out_v22 (s : State) : (runI iD128L2 s).vregs.regs 22#5 =
    (s.vregs.regs 22#5) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v23 : sym.v 23#5 = (.v 23#5) := by decide +kernel
theorem out_v23 (s : State) : (runI iD128L2 s).vregs.regs 23#5 =
    (s.vregs.regs 23#5) := by
  rw [(agree s).v, sym_v23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.v 24#5) := by decide +kernel
theorem out_v24 (s : State) : (runI iD128L2 s).vregs.regs 24#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v25 : sym.v 25#5 = (.v 25#5) := by decide +kernel
theorem out_v25 (s : State) : (runI iD128L2 s).vregs.regs 25#5 =
    (s.vregs.regs 25#5) := by
  rw [(agree s).v, sym_v25]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v26 : sym.v 26#5 = (.v 26#5) := by decide +kernel
theorem out_v26 (s : State) : (runI iD128L2 s).vregs.regs 26#5 =
    (s.vregs.regs 26#5) := by
  rw [(agree s).v, sym_v26]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v27 : sym.v 27#5 = (.v 27#5) := by decide +kernel
theorem out_v27 (s : State) : (runI iD128L2 s).vregs.regs 27#5 =
    (s.vregs.regs 27#5) := by
  rw [(agree s).v, sym_v27]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.add (.add (.reg 0#5) 16#64) 16#64) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iD128L2 s).regs.regs 0#5 =
    ((((s.regs.regs 0#5) + 16#64) + 16#64) + 16#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x2 : sym.x 2#5 = (.add (.add (.add (.reg 2#5) 0x0000000000000010#64) 0x0000000000000010#64) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iD128L2 s).regs.regs 2#5 =
    ((((s.regs.regs 2#5) + 0x0000000000000010#64) + 0x0000000000000010#64) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x9 : sym.x 9#5 = (.orl (.reg 11#5) (.revw (.addw (.addw (.reg 12#5) 0x001#12) 0x001#12)) 32) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x9 (s : State) : (runI iD128L2 s).regs.regs 9#5 =
    ((s.regs.regs 11#5) ||| ((revW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12)) <<< 32)) := by
  rw [(agree s).x, sym_x9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x12 : sym.x 12#5 = (.addw (.addw (.addw (.reg 12#5) 0x001#12) 0x001#12) 0x001#12) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x12 (s : State) : (runI iD128L2 s).regs.regs 12#5 =
    (addW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12) 0x001#12) := by
  rw [(agree s).x, sym_x12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

/-- The general registers the segment writes are among `[0#5, 2#5, 6#5, 7#5, 9#5, 12#5, 19#5, 20#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 2#5, 6#5, 7#5, 9#5, 12#5, 19#5, 20#5] : List (BitVec 5))) :
    (runI iD128L2 s).regs.regs r = s.regs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([0#5, 2#5, 6#5, 7#5, 9#5, 12#5, 19#5, 20#5] : List (BitVec 5)) → decide (sym.x r = .reg r) = true := by
    decide +kernel
  rw [(agree s).x, of_decide_eq_true (h' r h)]; simp only [T.A.den]

theorem sym_m : sym.m = (.w64 (.w64 (.w64 (.w64 (.w64 (.w64 .init (.reg 2#5) (.reg 23#5)) (.add (.reg 2#5) 8#64) (.reg 24#5)) (.add (.reg 2#5) 0x0000000000000010#64) (.xor (.lane (.xor (.v 4#5) (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.v 0#5))))) 0) (.reg 13#5))) (.add (.add (.reg 2#5) 0x0000000000000010#64) 8#64) (.xor (.lane (.xor (.v 4#5) (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.v 0#5))))) 1) (.reg 14#5))) (.add (.add (.reg 2#5) 0x0000000000000010#64) 0x0000000000000010#64) (.xor (.lane (.xor (.q (.w64 (.w64 .init (.reg 2#5) (.reg 23#5)) (.add (.reg 2#5) 8#64) (.reg 24#5)) (.reg 0#5)) (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.v 1#5))))) 0) (.reg 13#5))) (.add (.add (.add (.reg 2#5) 0x0000000000000010#64) 0x0000000000000010#64) 8#64) (.xor (.lane (.xor (.q (.w64 (.w64 .init (.reg 2#5) (.reg 23#5)) (.add (.reg 2#5) 8#64) (.reg 24#5)) (.reg 0#5)) (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.v 1#5))))) 1) (.reg 14#5))) := by decide +kernel
theorem out_mem (s : State) : (runI iD128L2 s).mem =
    (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem (s.regs.regs 2#5) (s.regs.regs 23#5)) ((s.regs.regs 2#5) + 8#64) (s.regs.regs 24#5)) ((s.regs.regs 2#5) + 0x0000000000000010#64) (((getSimdLane ((s.vregs.regs 4#5) ^^^ (aese (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (s.vregs.regs 0#5)))) 64 0).truncate 64) ^^^ (s.regs.regs 13#5))) (((s.regs.regs 2#5) + 0x0000000000000010#64) + 8#64) (((getSimdLane ((s.vregs.regs 4#5) ^^^ (aese (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (s.vregs.regs 0#5)))) 64 1).truncate 64) ^^^ (s.regs.regs 14#5))) (((s.regs.regs 2#5) + 0x0000000000000010#64) + 0x0000000000000010#64) (((getSimdLane ((Memory.read128 (Memory.write64 (Memory.write64 s.mem (s.regs.regs 2#5) (s.regs.regs 23#5)) ((s.regs.regs 2#5) + 8#64) (s.regs.regs 24#5)) (s.regs.regs 0#5)) ^^^ (aese (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (s.vregs.regs 1#5)))) 64 0).truncate 64) ^^^ (s.regs.regs 13#5))) ((((s.regs.regs 2#5) + 0x0000000000000010#64) + 0x0000000000000010#64) + 8#64) (((getSimdLane ((Memory.read128 (Memory.write64 (Memory.write64 s.mem (s.regs.regs 2#5) (s.regs.regs 23#5)) ((s.regs.regs 2#5) + 8#64) (s.regs.regs 24#5)) (s.regs.regs 0#5)) ^^^ (aese (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (s.vregs.regs 1#5)))) 64 1).truncate 64) ^^^ (s.regs.regs 14#5))) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.add (.add (.add (.reg 0#5) 16#64) 16#64) 16#64) ∧ p.2 = (.reg 5#5))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.add (.add (.add (.reg 0#5) 16#64) 16#64) 16#64), (.reg 5#5)) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iD128L2 s).pstate =
    (AddWithCarry64 ((((s.regs.regs 0#5) + 16#64) + 16#64) + 16#64) (~~~(s.regs.regs 5#5)) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmPlain.D128L2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Mem
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat_pd,
      show 8 + (j - 8) = j by omega]

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat_pd]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainD.PEnds
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The ends of the plain kernels: entry branch, prologue, epilogue

All six `aes_gcm_{enc,dec}_*_kernel` functions share
* `+0x0 bti c; +0x4 cbz x1, …` (`reach_entry`);
* the prologue `+0x8 … +0x28` (nine words, `prologue_run`): `stp x19, x20, [sp, #-0x70]!`,
  `mov x16, x4`, `mov x8, x5`, `stp x21, x22 / x23, x24` at `sp + 0x10 / 0x20`, and
  `stp d8 … d15` at `sp + 0x30 … 0x60`;
* the epilogue (eight words, `reach_epilogue`): `ldp x21, x22 / x23, x24`, `ldp d8 … d15`,
  `ldp x19, x20, [sp], #0x70`, `ret`.

The frame is the 112 bytes below the entry `sp`; byte `8 j` of it holds saved register `j`
(`savedVal`: `x19 … x24`, then the low halves of `v8 … v15`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-! ## Stores keep the anonymous bit and never set `lazyFree` -/

/-! ## Bytes -/

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]

theorem fp_w64_cells (m : Memory) (a b : BitVec 64) (v : BitVec 64)
    (h : ∀ j, j < 8 → b ≠ a + BitVec.ofNat 64 j) : (m.write64 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  have h4 : b ≠ a + 4#64 := h 4 (by omega)
  have h5 : b ≠ a + 5#64 := h 5 (by omega)
  have h6 : b ≠ a + 6#64 := h 6 (by omega)
  have h7 : b ≠ a + 7#64 := h 7 (by omega)
  simp only [Memory.write64, Memory.write8, BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7,
    if_false]


/-! ## Entry -/

/-! ## Prologue -/

/-! ## Epilogue -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.PBase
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

/-! ## Reads -/

theorem ext_bytes16 (v w : BitVec 128)
    (h : ∀ j, j < 16 → v.extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8) : v = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have := congrArg (fun b => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
    -BitVec.getLsbD_eq_getElem] using this

theorem read128_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read128 a = m.read128 a :=
  ext_bytes16 _ _ fun j hj => by
    rw [read128_byte _ _ _ hj, read128_byte _ _ _ hj, read8_cells (h j hj)]

/-- A 128-bit read of bytes known to be `(bs.drop off).take 16`. -/
theorem leBytes_read128 {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length)
    (hc : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 (off + j)) = m.cells (a + BitVec.ofNat 64 (off + j))) :
    leBytes 16 (m'.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  rw [read128_congr (m := m) (fun j hj => by rw [add_add_ofNat_pd]; exact hc j hj)]
  apply List.ext_getElem
  · simp [leBytes]; omega
  · intro j h1 h2
    have hj : j < 16 := by simpa [leBytes] using h1
    rw [leBytes_getElem, read128_of h off hn j hj]
    simp

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

theorem toInt_off (a : BitVec 64) (t : Nat) (h : a.toInt + t < 2 ^ 63) :
    (a + BitVec.ofNat 64 t).toInt = a.toInt + t := by
  have := @BitVec.le_toInt 64 a
  have ht : (t : Int) < 2 ^ 64 := by omega
  have e : (BitVec.ofNat 64 t).toInt = (t : Int).bmod (2 ^ 64) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  rw [BitVec.toInt_add, e, Int.add_bmod_bmod, Int.bmod_eq_of_le (by omega) (by omega)]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.PInv
/-! # The run's ghost data and memory invariant, shared by the plain kernels (enc and dec, any key)

`LG`: the ghost of one call (buffers, key, message, `H`, `Xi`, `ivec`, the `ivec` register `c0`,
the registers `r0` and `sp0` the loop keeps). `Layout g m0`: what is known of the memory `m0`
before the run. `MemAt g m0 m k`: `m` differs from `m0` only in the first `k` output blocks, which
hold the output. `LG.acc g enc j`: GHASH over the first `j` ciphertext blocks (the output `y` when
encrypting, the input `x` when decrypting). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

/-- The input blocks from `k` on are still those of the message. -/
theorem in_block (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k) (j : Nat)
    (hk : k ≤ j) (hj : j < g.N) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j))) = (g.x.drop (16 * j)).take 16 := by
  have hb := L.bound
  refine leBytes_read128 L.inR (16 * j) (by rw [L.xLen]; omega) fun t ht => ?_
  refine M.frame _ fun i hi' e => ?_
  have := L.sep (16 * j + t) i (by omega) (by omega) e
  omega

/-! ## Reads after the output stores of the interleaved loops -/

/-- A 128-bit read unaffected by two 64-bit stores (one `stp`) elsewhere. -/
theorem read128_stp (m : Memory) (a b : BitVec 64) (u w : BitVec 64)
    (h : ∀ t, t < 16 → ∀ j, j < 16 → b + BitVec.ofNat 64 t ≠ a + BitVec.ofNat 64 j) :
    ((m.write64 a u).write64 (a + 8#64) w).read128 b = m.read128 b :=
  read128_congr fun t ht => by
    rw [fp_w64_cells _ _ _ _ fun j hj => ?_, fp_w64_cells _ _ _ _ fun j hj => h t ht j (by omega)]
    rw [add_add_ofNat_pd]; exact h t ht (8 + j) (by omega)

end

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.Step
/-! # One iteration of the dec-128 loop (`+0x2c4 … +0x57c`) in closed form

`R s pc = runI iD128L2 (shlS (runI iD128L1 s) pc)`. With `Pb s i` the input block `i` from `x0`
(read before any store of the iteration reaches it: `hd`), the iteration
* loads four input blocks, keeping the last two raw in `v6`, `v7` and the first two byte-reversed
  in `v4`, `v5` (hashed by the next iteration, `loop_ghash`);
* stores four output blocks at `x2` (`R_mem`): the two pending blocks (`v2 ⊕ K10`,
  `v7 ⊕ v3 ⊕ K10`) and the two counter blocks `v0`, `v1` finished on `P 0`, `P 1`;
* starts the counter blocks of the next iteration. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem stp_w128 (m : Memory) (a : BitVec 64) (v : BitVec 128) (x13 x14 : BitVec 64) :
    (m.write64 a (lo v ^^^ x13)).write64 (a + 8#64) (hi v ^^^ x14) = m.write128 a (v ^^^ (x14 ++ x13)) := by
  show _ = (m.write64 a (lo (v ^^^ (x14 ++ x13)))).write64 (a + 8#64) (hi (v ^^^ (x14 ++ x13)))
  rw [lo_x, hi_x, lo_append_pd, hi_append_pd]

theorem rd_stp (s : State) (hd : Hd s) (o : Nat) (ho : o + 16 ≤ 64) (wo : Nat) (hw : wo + 16 ≤ 32)
    (a : BitVec 64) (ha : a = s.regs.regs 2#5 + BitVec.ofNat 64 wo) (m : Memory)
    (hm : ∀ t, t < 16 → m.cells (s.regs.regs 0#5 + BitVec.ofNat 64 (o + t)) =
      s.mem.cells (s.regs.regs 0#5 + BitVec.ofNat 64 (o + t))) (u w : BitVec 64) :
    ((m.write64 a u).write64 (a + 8#64) w).read128 (s.regs.regs 0#5 + BitVec.ofNat 64 o) =
      s.mem.read128 (s.regs.regs 0#5 + BitVec.ofNat 64 o) := by
  rw [read128_stp _ _ _ _ _ fun t ht j hj => ?_]
  · exact read128_congr fun t ht => by rw [add_add_ofNat_pd]; exact hm t ht
  · rw [add_add_ofNat_pd, ha, add_add_ofNat_pd]; exact hd _ (by omega) _ (by omega)

section
variable (s : State) (pc : BitVec 64)

theorem R_x0 : (R s pc).regs.regs 0#5 = s.regs.regs 0#5 + 64#64 := by
  simp only [R, D128L2Seg.out_x0, shlS_regs, D128L1Seg.out_x0, BitVec.add_assoc, BitVec.reduceAdd]

theorem R_x2 : (R s pc).regs.regs 2#5 = s.regs.regs 2#5 + 64#64 := by
  simp only [R, D128L2Seg.out_x2, shlS_regs, D128L1Seg.out_x2, BitVec.add_assoc, BitVec.reduceAdd]

theorem R_x12 : (R s pc).regs.regs 12#5 =
    addW (addW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12) 0x001#12) 0x001#12 := by
  simp only [R, D128L2Seg.out_x12, shlS_regs, D128L1Seg.out_x12]

theorem R_x9 : (R s pc).regs.regs 9#5 = s.regs.regs 11#5 |||
    (revW (addW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12) 0x001#12) <<< 32) := by
  simp only [R, D128L2Seg.out_x9, shlS_regs, D128L1Seg.out_x11, D128L1Seg.out_x12]

theorem R_v0 : (R s pc).vregs.regs 0#5 =
    cblk (s.regs.regs 11#5 ||| (revW (addW (s.regs.regs 12#5) 0x001#12) <<< 32)) (s.regs.regs 10#5) := by
  simp only [R, cblk, D128L2Seg.out_v0, shlS_regs, D128L1Seg.out_x11, D128L1Seg.out_x12,
    D128L1Seg.out_x10]

theorem R_v1 : (R s pc).vregs.regs 1#5 =
    cblk (s.regs.regs 11#5 ||| (revW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12) <<< 32))
      (s.regs.regs 10#5) := by
  simp only [R, cblk, D128L2Seg.out_v1, shlS_regs, D128L1Seg.out_x11, D128L1Seg.out_x12,
    D128L1Seg.out_x10]

theorem R_v3 : (R s pc).vregs.regs 3#5 =
    aesPre 10 (rkv s) (cblk (s.regs.regs 11#5 ||| (revW (s.regs.regs 12#5) <<< 32)) (s.regs.regs 10#5)) := by
  simp only [R, cblk, D128L2Seg.out_v3, shlS_vregs, shlS_regs]
  simp (config := { decide := true }) only [if_true, if_false, D128L1Seg.out_v3,
    D128L1Seg.out_v18, D128L1Seg.out_v19, D128L1Seg.out_v20, D128L1Seg.out_v21, D128L1Seg.out_v22,
    D128L1Seg.out_v23, D128L1Seg.out_v24, D128L1Seg.out_v25, D128L1Seg.out_v26, D128L1Seg.out_v27]
  rfl

theorem R_rkv (i : Nat) (hi : i < 10) : rkv (R s pc) i = rkv s i := by
  unfold rkv R
  interval_cases i <;>
  simp (config := { decide := true }) only [Nat.reduceAdd, BitVec.reduceOfNat, D128L2Seg.out_v12, D128L2Seg.out_v13, D128L2Seg.out_v14, D128L2Seg.out_v15, D128L2Seg.out_v16, D128L2Seg.out_v17, D128L2Seg.out_v18, D128L2Seg.out_v19, D128L2Seg.out_v20, D128L2Seg.out_v21, D128L2Seg.out_v22, D128L2Seg.out_v23, D128L2Seg.out_v24, D128L2Seg.out_v25, D128L2Seg.out_v26, D128L2Seg.out_v27, shlS_vregs,
    if_false, D128L1Seg.out_v12, D128L1Seg.out_v13, D128L1Seg.out_v14, D128L1Seg.out_v15, D128L1Seg.out_v16, D128L1Seg.out_v17, D128L1Seg.out_v18, D128L1Seg.out_v19, D128L1Seg.out_v20, D128L1Seg.out_v21, D128L1Seg.out_v22, D128L1Seg.out_v23, D128L1Seg.out_v24, D128L1Seg.out_v25, D128L1Seg.out_v26, D128L1Seg.out_v27]

theorem R_hregs (H : BitVec 128) (h : HRegs H s.vregs.regs) : HRegs H (R s pc).vregs.regs := by
  have e : ∀ j : Nat, 12 ≤ j → j ≤ 17 → (R s pc).vregs.regs (BitVec.ofNat 5 j) = s.vregs.regs (BitVec.ofNat 5 j) := by
    intro j h1 h2
    unfold R
    interval_cases j <;>
    simp (config := { decide := true }) only [BitVec.reduceOfNat, D128L2Seg.out_v12, D128L2Seg.out_v13, D128L2Seg.out_v14, D128L2Seg.out_v15, D128L2Seg.out_v16, D128L2Seg.out_v17, D128L2Seg.out_v18, D128L2Seg.out_v19, D128L2Seg.out_v20, D128L2Seg.out_v21, D128L2Seg.out_v22, D128L2Seg.out_v23, D128L2Seg.out_v24, D128L2Seg.out_v25, D128L2Seg.out_v26, D128L2Seg.out_v27, shlS_vregs,
      if_false, D128L1Seg.out_v12, D128L1Seg.out_v13, D128L1Seg.out_v14, D128L1Seg.out_v15, D128L1Seg.out_v16, D128L1Seg.out_v17, D128L1Seg.out_v18, D128L1Seg.out_v19, D128L1Seg.out_v20, D128L1Seg.out_v21, D128L1Seg.out_v22, D128L1Seg.out_v23, D128L1Seg.out_v24, D128L1Seg.out_v25, D128L1Seg.out_v26, D128L1Seg.out_v27]
  exact ⟨(e 12 (by omega) (by omega)).trans h.h1, (e 13 (by omega) (by omega)).trans h.h2,
    (e 14 (by omega) (by omega)).trans h.h3, (e 15 (by omega) (by omega)).trans h.h4,
    (e 16 (by omega) (by omega)).trans h.m12, (e 17 (by omega) (by omega)).trans h.m34⟩

theorem R_keep (r : Nat) (h : r ∈ keptR) :
    (R s pc).regs.regs (BitVec.ofNat 5 r) = s.regs.regs (BitVec.ofNat 5 r) := by
  unfold R
  simp only [keptR, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  (rw [D128L2Seg.x_keep _ _ (by decide), shlS_regs, D128L1Seg.x_keep _ _ (by decide)])

theorem R_flags : (R s pc).pstate =
    (AddWithCarry64 (s.regs.regs 0#5 + 16#64 + 16#64 + 16#64 + 16#64) (~~~(s.regs.regs 5#5)) true).2 := by
  unfold R
  rw [D128L2Seg.out_flags]
  simp only [shlS_regs, D128L1Seg.out_x0, D128L1Seg.out_x5]

end

section
variable (s : State) (pc : BitVec 64) (hd : Hd s)
include hd

/-- The memory read by L2 (after the first store) is `s.mem` on the input blocks. -/
theorem m1_read (o : Nat) (ho : o + 16 ≤ 64) (u w : BitVec 64) :
    ((s.mem.write64 (s.regs.regs 2#5) u).write64 (s.regs.regs 2#5 + 8#64) w).read128
      (s.regs.regs 0#5 + BitVec.ofNat 64 o) = s.mem.read128 (s.regs.regs 0#5 + BitVec.ofNat 64 o) :=
  rd_stp s hd o ho 0 (by omega) _ (by simp) _ (fun _ _ => rfl) u w

theorem R_v4 : (R s pc).vregs.regs 4#5 = AesGcmAllFw.rev64 (Pb s 0) := by
  have := m1_read s hd 0 (by omega)
  simp only [BitVec.add_zero, BitVec.ofNat_eq_ofNat] at this
  simp only [R, D128L2Seg.out_v4, shlS_vregs, D128L1Seg.out_v4, pin, Nat.mul_zero, BitVec.add_zero,
    BitVec.ofNat_eq_ofNat]
  simp (config := { decide := true }) only [if_false]
  rw [this]

theorem m2_read (o : Nat) (ho : o + 16 ≤ 64) (a b c d : BitVec 64) :
    ((((s.mem.write64 (s.regs.regs 2#5) a).write64 (s.regs.regs 2#5 + 8#64) b).write64
      (s.regs.regs 2#5 + 16#64) c).write64 (s.regs.regs 2#5 + 16#64 + 8#64) d).read128
      (s.regs.regs 0#5 + BitVec.ofNat 64 o) = s.mem.read128 (s.regs.regs 0#5 + BitVec.ofNat 64 o) := by
  refine rd_stp s hd o ho 16 (by omega) _ rfl _ (fun t ht => ?_) c d
  rw [fp_w64_cells _ _ _ _ fun j hj => ?_, fp_w64_cells _ _ _ _ fun j hj => ?_]
  · exact hd _ (by omega) _ (by omega)
  · rw [add_add_ofNat_pd]; exact hd _ (by omega) _ (by omega)

theorem R_v5 : (R s pc).vregs.regs 5#5 = AesGcmAllFw.rev64 (Pb s 1) := by
  have := m2_read s hd 16 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
  unfold R
  rw [D128L2Seg.out_v5]
  have e0 := D128L1Seg.out_x0 s
  have e2 := D128L1Seg.out_x2 s
  have em := D128L1Seg.out_mem s
  have e23 := D128L1Seg.out_x23 s
  have e24 := D128L1Seg.out_x24 s
  generalize runI iD128L1 s = s1 at e0 e2 em e23 e24 ⊢
  rw [shlS_mem]
  simp only [shlS_regs, e0, e2, em, e23, e24, pin, Nat.reduceMul, BitVec.add_assoc,
    BitVec.reduceAdd]
  rw [this]

theorem R_v6 : (R s pc).vregs.regs 6#5 = Pb s 2 := by
  have := m2_read s hd 32 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
  unfold R
  rw [D128L2Seg.out_v6]
  have e0 := D128L1Seg.out_x0 s
  have e2 := D128L1Seg.out_x2 s
  have em := D128L1Seg.out_mem s
  have e23 := D128L1Seg.out_x23 s
  have e24 := D128L1Seg.out_x24 s
  generalize runI iD128L1 s = s1 at e0 e2 em e23 e24 ⊢
  rw [shlS_mem]
  simp only [shlS_regs, e0, e2, em, e23, e24, pin, Nat.reduceMul, BitVec.add_assoc,
    BitVec.reduceAdd]
  rw [this]

theorem R_v7 : (R s pc).vregs.regs 7#5 = Pb s 3 := by
  have := m2_read s hd 48 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
  unfold R
  rw [D128L2Seg.out_v7]
  have e0 := D128L1Seg.out_x0 s
  have e2 := D128L1Seg.out_x2 s
  have em := D128L1Seg.out_mem s
  have e23 := D128L1Seg.out_x23 s
  have e24 := D128L1Seg.out_x24 s
  generalize runI iD128L1 s = s1 at e0 e2 em e23 e24 ⊢
  rw [shlS_mem]
  simp only [shlS_regs, e0, e2, em, e23, e24, pin, Nat.reduceMul, BitVec.add_assoc,
    BitVec.reduceAdd]
  rw [this]

theorem R_v2 : (R s pc).vregs.regs 2#5 =
    Pb s 2 ^^^ aesPre 10 (rkv s) (cblk (s.regs.regs 9#5) (s.regs.regs 10#5)) := by
  have := m2_read s hd 32 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
  unfold R
  rw [D128L2Seg.out_v2]
  have e0 := D128L1Seg.out_x0 s
  have e2 := D128L1Seg.out_x2 s
  have em := D128L1Seg.out_mem s
  have e23 := D128L1Seg.out_x23 s
  have e24 := D128L1Seg.out_x24 s
  have ev := D128L1Seg.out_v2 s
  have k : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat ≤ 27 → (runI iD128L1 s).vregs.regs j = s.vregs.regs j := by
    intro j h1 h2
    obtain ⟨n, hn⟩ : ∃ n, j = BitVec.ofNat 5 n ∧ 18 ≤ n ∧ n ≤ 27 := ⟨j.toNat, by simp, h1, h2⟩
    obtain ⟨rfl, h1, h2⟩ := hn
    interval_cases n <;> simp only [BitVec.reduceOfNat, D128L1Seg.out_v18, D128L1Seg.out_v19, D128L1Seg.out_v20, D128L1Seg.out_v21, D128L1Seg.out_v22, D128L1Seg.out_v23, D128L1Seg.out_v24, D128L1Seg.out_v25, D128L1Seg.out_v26, D128L1Seg.out_v27]
  have k23 := k 23#5 (by decide) (by decide)
  have k24 := k 24#5 (by decide) (by decide)
  have k25 := k 25#5 (by decide) (by decide)
  have k26 := k 26#5 (by decide) (by decide)
  have k27 := k 27#5 (by decide) (by decide)
  generalize runI iD128L1 s = s1 at e0 e2 em e23 e24 ev k23 k24 k25 k26 k27 ⊢
  rw [shlS_mem]
  simp (config := { decide := true }) only [shlS_regs, shlS_vregs, if_false, e0, e2, em, e23, e24,
    ev, k23, k24, k25, k26, k27, pin, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]
  rw [this]
  simp only [aesPre, wstP, rkv, cblk, Nat.reduceAdd, Nat.reduceSub, BitVec.reduceOfNat]

theorem m1_read128 (v : BitVec 128) :
    (s.mem.write128 (s.regs.regs 2#5) v).read128 (s.regs.regs 0#5) = s.mem.read128 (s.regs.regs 0#5) := by
  have := m1_read s hd 0 (by omega) (lo v) (hi v)
  simp only [BitVec.add_zero, BitVec.ofNat_eq_ofNat] at this
  exact this

theorem m2_read128 (o : Nat) (ho : o + 16 ≤ 64) (v w : BitVec 128) :
    ((s.mem.write128 (s.regs.regs 2#5) v).write128 (s.regs.regs 2#5 + 16#64) w).read128
      (s.regs.regs 0#5 + BitVec.ofNat 64 o) = s.mem.read128 (s.regs.regs 0#5 + BitVec.ofNat 64 o) :=
  m2_read s hd o ho (lo v) (hi v) (lo w) (hi w)

theorem R_mem : (R s pc).mem =
    (((s.mem.write128 (s.regs.regs 2#5) (s.vregs.regs 2#5 ^^^ kx s)).write128
      (s.regs.regs 2#5 + 16#64) (s.vregs.regs 7#5 ^^^ s.vregs.regs 3#5 ^^^ kx s)).write128
      (s.regs.regs 2#5 + 16#64 + 16#64) (Pb s 0 ^^^ aesPre 10 (rkv s) (s.vregs.regs 0#5) ^^^ kx s)).write128
      (s.regs.regs 2#5 + 16#64 + 16#64 + 16#64)
      (Pb s 1 ^^^ aesPre 10 (rkv s) (s.vregs.regs 1#5) ^^^ kx s) := by
  have r0 := m1_read128 s hd
  have r1 := m2_read128 s hd 16 (by omega)
  unfold R
  rw [D128L2Seg.out_mem]
  have e0 := D128L1Seg.out_x0 s
  have e2 := D128L1Seg.out_x2 s
  have em := D128L1Seg.out_mem s
  have e13 := D128L1Seg.out_x13 s
  have e14 := D128L1Seg.out_x14 s
  have e23 := D128L1Seg.out_x23 s
  have e24 := D128L1Seg.out_x24 s
  have ev0 := D128L1Seg.out_v0 s
  have ev1 := D128L1Seg.out_v1 s
  have ev4 := D128L1Seg.out_v4 s
  have k : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat ≤ 27 → (runI iD128L1 s).vregs.regs j = s.vregs.regs j := by
    intro j h1 h2
    obtain ⟨n, hn⟩ : ∃ n, j = BitVec.ofNat 5 n ∧ 18 ≤ n ∧ n ≤ 27 := ⟨j.toNat, by simp, h1, h2⟩
    obtain ⟨rfl, h1, h2⟩ := hn
    interval_cases n <;> simp only [BitVec.reduceOfNat, D128L1Seg.out_v18, D128L1Seg.out_v19, D128L1Seg.out_v20, D128L1Seg.out_v21, D128L1Seg.out_v22, D128L1Seg.out_v23, D128L1Seg.out_v24, D128L1Seg.out_v25, D128L1Seg.out_v26, D128L1Seg.out_v27]
  have k26 := k 26#5 (by decide) (by decide)
  have k27 := k 27#5 (by decide) (by decide)
  generalize runI iD128L1 s = s1 at e0 e2 em e13 e14 e23 e24 ev0 ev1 ev4 k26 k27 ⊢
  rw [shlS_mem]
  simp (config := { decide := true }) only [shlS_regs, shlS_vregs, if_false, e0, e2, em, e13, e14,
    e23, e24, ev0, ev1, ev4, k26, k27]
  simp only [lane0_x_pd, lane1_x_pd, stp_w128]
  rw [r0, r1]
  simp only [aesPre, wstP, rkv, kx, pin, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
    BitVec.reduceOfNat, Nat.mul_zero, BitVec.add_zero, BitVec.ofNat_eq_ofNat]

end

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.PAes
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

/-- A register holding the byte-reversed block: `swap64 (rev64 w) = blockOfBytes (bytes of w)`. -/
theorem swap_bytes (v : BitVec 128) :
    AesGcmKdec.swap64 v = blockOfBytes (leBytes 16 (AesGcmAllFw.rev64 v)) := by
  rw [← blkOf_bytes_pd, blkOf, rev64_rev64_pd]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.Loop
/-! # The main loop of the dec-128 kernel (`+0x2c4 … +0x57c`, back branch `b.lt` at `+0x57c`)

`At pl ex g m0 off k s`: at text offset `off` (18804 = `+0x2c4`, or 19504 = `+0x580` after the loop), with `k`
input blocks loaded, `k - 2` output blocks written, the ciphertext blocks `k-4 … k-1` held for
hashing (`v4`, `v5` byte-reversed, `v6`, `v7` raw), blocks `k-2`, `k-1` decrypted up to the last
round key (`v2`, `v3`), the counter blocks of `k`, `k+1` in `v0`, `v1` and of `k+2`, `k+3` in
`x9`/`x12`, and `v11` the GHASH of the first `k - 4` blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem wstP_congr {K K' : Nat → BitVec 128} (p : BitVec 128) (n : Nat) (h : ∀ j, j < n → K j = K' j) :
    ∀ j, j ≤ n → wstP K p j = wstP K' p j
  | 0, _ => rfl
  | j + 1, hj => by rw [wstP, wstP, wstP_congr p n h j (by omega), h j (by omega)]

theorem aesPre_congr {K K' : Nat → BitVec 128} (nr : Nat) (p : BitVec 128) (h : ∀ j, j < nr → K j = K' j)
    (hnr : 1 ≤ nr) : aesPre nr K p = aesPre nr K' p := by
  unfold aesPre
  rw [wstP_congr p nr h (nr - 1) (by omega), h (nr - 1) (by omega)]

theorem cblk_ctrW (c0 : BitVec 128) (j : Nat) :
    cblk (zw (hi c0) ||| (revW (cnt (hi c0) j) <<< 32)) (lo c0) = ctrW c0 j := by
  unfold cblk
  rw [blk_ctrW, hi_lo_self_pd]

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem R_mem_wb (s : State) (pc : BitVec 64) (hd : Hd s) :
    (R s pc).mem = writeBlocks s.mem (s.regs.regs 2#5) (stv s) 4 := by
  rw [R_mem s pc hd]
  simp only [writeBlocks, stv, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, BitVec.add_zero]

theorem kx_eq {s : State} {off k : Nat} (I : At pl ex g m0 off k s) : kx s = Kv g m0 10 := by
  unfold kx
  rw [show (14#5 : BitVec 5) = BitVec.ofNat 5 14 from rfl, show (13#5 : BitVec 5) = BitVec.ofNat 5 13 from rfl,
    I.xk 14 (by decide), I.xk 13 (by decide)]
  exact I.r1314

theorem rk_eq {s : State} {off k : Nat} (I : At pl ex g m0 off k s) (p : BitVec 128) :
    aesPre 10 (rkv s) p = aesPre 10 (Kv g m0) p :=
  aesPre_congr 10 p I.rk (by omega)

end

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem spAligned_of_sp' {s t : State} (h : t.sp = s.sp) : t.spAligned = s.spAligned := by
  unfold State.spAligned; rw [h]

theorem sl_shl458 : Slice 19208 [0x5f785508#32] := by unfold Slice; decide +kernel
theorem rel_shl458 : opensslDebianAesGcmAllText.relocAt? 19208 = none := by decide +kernel

theorem e16 : (0x0000000000000010#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
theorem e64 : (64#64 : BitVec 64) = BitVec.ofNat 64 64 := rfl

/-- **One iteration of the main loop**, back branch included. -/
theorem loop_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (h10 : g.nr = 10) {s : State} {k : Nat} (I : At pl ex g m0 18804 k s) (hk : k + 4 ≤ 4 * B4 g)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s
      (At pl ex g m0 (if k + 4 < 4 * B4 g then 18804 else 19504) (k + 4)) := by
  have hb := L.bound
  have hk4 := I.ge4
  have hBN : 4 * B4 g + 1 ≤ g.N := by unfold B4 at hk ⊢; omega
  have e0 := I.x0
  have e2 := I.x2
  have e5 : s.regs.regs 5#5 = g.inp + BitVec.ofNat 64 (64 * B4 g) := (I.xk 5 (by decide)).trans I.r5
  have e10 : s.regs.regs 10#5 = lo g.c0 := (I.xk 10 (by decide)).trans I.r10
  have e11 : s.regs.regs 11#5 = zw (hi g.c0) := (I.xk 11 (by decide)).trans I.r11
  have ek := kx_eq I
  have hd : Hd s := by
    intro t ht u hu e
    rw [e0, e2, add_add_ofNat_pd, add_add_ofNat_pd] at e
    have := L.sep _ _ (by omega) (by omega) e
    omega
  have pin_eq : ∀ i, Pb s i = s.mem.read128 (g.inp + BitVec.ofNat 64 (16 * (k + i))) := by
    intro i; show pin s i = _; unfold pin; rw [e0, add_add_ofNat_pd, Nat.mul_add]
  have inb : ∀ i, i < 4 → leBytes 16 (Pb s i) = xb g (k + i) := fun i hi =>
    by rw [pin_eq]; exact in_block L I.mem (k + i) (by omega) (by omega)
  -- L1
  refine reachD128L1 hP s _ I.run I.code I.pc I.al ?_ ?_ fun hrun1 hpc1 hCL1 hsp1 hmono1 => ?_
  · show Rd s.mem (s.regs.regs 0#5) 16
    intro a len hl
    rw [e0, add_add_ofNat_pd]
    exact (I.mem.mono _ _).1 (canRead_slice_pd L.inR _ _ (by rw [L.xLen]; omega))
  · show Wr s.mem (s.regs.regs 2#5) 16
    intro a len hl
    rw [e2, add_add_ofNat_pd]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  -- shl
  refine reach_shl_pd hcpu hP sl_shl458 (by decide) (by decide) rel_shl458 hrun1 hCL1 hpc1 ?_
  -- L2
  have hI2 : Rd (shlS (runI iD128L1 s) (pl.base + BitVec.ofNat 64 (19208 + 4))).mem
      (baseVal (shlS (runI iD128L1 s) (pl.base + BitVec.ofNat 64 (19208 + 4))) (some 0#5)) 48 := by
    rw [shlS_mem, baseVal, shlS_regs, D128L1Seg.out_x0]
    intro a len hl
    rw [e0, e16, add_add_ofNat_pd, add_add_ofNat_pd]
    exact (hmono1 _ _).1 ((I.mem.mono _ _).1 (canRead_slice_pd L.inR _ _ (by rw [L.xLen]; omega)))
  have hO2 : Wr (shlS (runI iD128L1 s) (pl.base + BitVec.ofNat 64 (19208 + 4))).mem
      (baseVal (shlS (runI iD128L1 s) (pl.base + BitVec.ofNat 64 (19208 + 4))) (some 2#5)) 48 := by
    rw [shlS_mem, baseVal, shlS_regs, D128L1Seg.out_x2]
    intro a len hl
    rw [e2, e16, add_add_ofNat_pd, add_add_ofNat_pd]
    exact (hmono1 _ _).2 ((I.mem.mono _ _).2 (L.outW _ _ (by omega)))
  refine reachD128L2 hP (shlS (runI iD128L1 s) (pl.base + BitVec.ofNat 64 (19208 + 4))) _
    (by rw [shlS_status]; exact hrun1) (by rw [shlS_mem]; exact hCL1)
    (shlS_pc _ _) (by rw [shlS_al_pd, spAligned_of_sp' hsp1]; exact I.al) hI2 hO2
    fun hrun2 hpc2 hCL2 hsp2 hmono2 => ?_
  -- the results of the iteration
  change (R s (pl.base + BitVec.ofNat 64 (19208 + 4))).status = _ at hrun2
  change (R s (pl.base + BitVec.ofNat 64 (19208 + 4))).pc = _ at hpc2
  change (P pl ex).CodeLoaded (R s (pl.base + BitVec.ofNat 64 (19208 + 4))).mem at hCL2
  change (R s (pl.base + BitVec.ofNat 64 (19208 + 4))).sp = _ at hsp2
  have hg := loop_ghash_pd g.H s (pl.base + BitVec.ofNat 64 (19208 + 4)) I.hregs
  change (R s (pl.base + BitVec.ofNat 64 (19208 + 4))).vregs.regs 11#5 = _ at hg
  have rx0 := R_x0 s (pl.base + BitVec.ofNat 64 (19208 + 4))
  have rx2 := R_x2 s (pl.base + BitVec.ofNat 64 (19208 + 4))
  have rx9 := R_x9 s (pl.base + BitVec.ofNat 64 (19208 + 4))
  have rx12 := R_x12 s (pl.base + BitVec.ofNat 64 (19208 + 4))
  have rv0 := R_v0 s (pl.base + BitVec.ofNat 64 (19208 + 4))
  have rv1 := R_v1 s (pl.base + BitVec.ofNat 64 (19208 + 4))
  have rv3 := R_v3 s (pl.base + BitVec.ofNat 64 (19208 + 4))
  have rv2 := R_v2 s (pl.base + BitVec.ofNat 64 (19208 + 4)) hd
  have rv4 := R_v4 s (pl.base + BitVec.ofNat 64 (19208 + 4)) hd
  have rv5 := R_v5 s (pl.base + BitVec.ofNat 64 (19208 + 4)) hd
  have rv6 := R_v6 s (pl.base + BitVec.ofNat 64 (19208 + 4)) hd
  have rv7 := R_v7 s (pl.base + BitVec.ofNat 64 (19208 + 4)) hd
  have rrk := R_rkv s (pl.base + BitVec.ofNat 64 (19208 + 4))
  have rh := R_hregs s (pl.base + BitVec.ofNat 64 (19208 + 4)) g.H I.hregs
  have rkp := R_keep s (pl.base + BitVec.ofNat 64 (19208 + 4))
  have rf := R_flags s (pl.base + BitVec.ofNat 64 (19208 + 4))
  have rm := R_mem_wb s (pl.base + BitVec.ofNat 64 (19208 + 4)) hd
  change Reach cpu (P pl ex) (R s (pl.base + BitVec.ofNat 64 (19208 + 4))) _
  generalize R s (pl.base + BitVec.ofNat 64 (19208 + 4)) = s' at hrun2 hpc2 hCL2 hsp2 hg rx0 rx2 rx9 rx12 rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rrk rh rkp rf rm ⊢
  -- output blocks
  have mem' : MemAt g m0 s'.mem (k + 4 - 2) := by
    have := memAt_wb_pd L I.mem (m' := s'.mem) (k := k - 2) (n := 4) (by omega) (stv s) (by rw [rm, e2]) fun i hi => by
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · show leBytes 16 (s.vregs.regs 2#5 ^^^ kx s) = _
        rw [I.v2, ek]
        exact out_blk_pd L h10 _ (k - 2) (by omega) I.c6
      · show leBytes 16 (s.vregs.regs 7#5 ^^^ s.vregs.regs 3#5 ^^^ kx s) = _
        rw [I.v3, ek, show k - 2 + 1 = k - 1 by omega]
        exact out_blk_pd L h10 _ (k - 1) (by omega) I.c7
      · show leBytes 16 (Pb s 0 ^^^ aesPre 10 (rkv s) (s.vregs.regs 0#5) ^^^ kx s) = _
        rw [rk_eq I, I.v0, ek, show k - 2 + 2 = k + 0 by omega]
        exact out_blk_pd L h10 _ (k + 0) (by omega) (inb 0 (by omega))
      · show leBytes 16 (Pb s 1 ^^^ aesPre 10 (rkv s) (s.vregs.regs 1#5) ^^^ kx s) = _
        rw [rk_eq I, I.v1, ek, show k - 2 + 3 = k + 1 by omega]
        exact out_blk_pd L h10 _ (k + 1) (by omega) (inb 1 (by omega))
    rwa [show k - 2 + 4 = k + 4 - 2 by omega] at this
  -- the back branch
  have a : s.regs.regs 0#5 + 16#64 + 16#64 + 16#64 + 16#64 = g.inp + BitVec.ofNat 64 (16 * (k + 4)) := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [show 16 * (k + 4) = 16 * k + 64 by omega, e0, e64, add_add_ofNat_pd]
  rw [a] at rf
  refine br_57c hP s' _ hrun2 hCL2 hpc2 _ _ rf ?_
  have hcond : ((g.inp + BitVec.ofNat 64 (16 * (k + 4))).toInt < (s.regs.regs 5#5).toInt) =
      (k + 4 < 4 * B4 g) := by
    have hs := L.hsigned
    rw [e5, toInt_off _ _ (by omega), toInt_off _ _ (by omega)]
    apply propext; omega
  refine Reach.done_pd ?_
  refine
    { pc := ?_, run := hrun2, code := hCL2, al := ?_, sp := ?_, x0 := ?_, x2 := ?_, xk := ?_,
      r5 := I.r5, r10 := I.r10, r11 := I.r11, r1314 := I.r1314, x9 := ?_, x12 := ?_,
      v0 := ?_, v1 := ?_, v2 := ?_, v3 := ?_, c4 := ?_, c5 := ?_, c6 := ?_, c7 := ?_, v11 := ?_,
      hregs := rh, rk := ?_, ge4 := by omega, le := hk, mem := mem' }
  · show pl.base + BitVec.ofNat 64 (if _ then 18804 else 19504) = _
    simp only [hcond]
  · show s'.spAligned = true
    rw [spAligned_of_sp' hsp2, shlS_al_pd, spAligned_of_sp' hsp1]; exact I.al
  · show s'.sp = g.sp0
    rw [hsp2, shlS_sp, hsp1]; exact I.sp
  · show s'.regs.regs 0#5 = _
    rw [show 16 * (k + 4) = 16 * k + 64 by omega, rx0, e0, e64, add_add_ofNat_pd]
  · show s'.regs.regs 2#5 = _
    rw [show 16 * (k + 4 - 2) = 16 * (k - 2) + 64 by omega, rx2, e2, e64, add_add_ofNat_pd]
  · intro r hr
    show s'.regs.regs _ = _
    rw [rkp r hr]; exact I.xk r hr
  · show s'.regs.regs 9#5 = _
    rw [rx9, e11, I.x12, cnt_succ, cnt_succ, cnt_succ]
  · show s'.regs.regs 12#5 = _
    rw [rx12, I.x12, cnt_succ, cnt_succ, cnt_succ, cnt_succ]
  · show s'.vregs.regs 0#5 = _
    rw [rv0, e11, e10, I.x12, cnt_succ, cblk_ctrW]
  · show s'.vregs.regs 1#5 = _
    rw [rv1, e11, e10, I.x12, cnt_succ, cnt_succ, cblk_ctrW]
  · show s'.vregs.regs 2#5 = s'.vregs.regs 6#5 ^^^ _
    rw [rv2, rv6, I.x9, e10, cblk_ctrW, rk_eq I, show k + 4 - 2 = k + 2 by omega]
  · show s'.vregs.regs 3#5 = _
    rw [rv3, e11, e10, I.x12, cblk_ctrW, rk_eq I, show k + 4 - 1 = k + 3 by omega]
  · show leBytes 16 (AesGcmAllFw.rev64 (s'.vregs.regs 4#5)) = _
    rw [rv4, rev64_rev64_pd, inb 0 (by omega), show k + 4 - 4 = k + 0 by omega]
  · show leBytes 16 (AesGcmAllFw.rev64 (s'.vregs.regs 5#5)) = _
    rw [rv5, rev64_rev64_pd, inb 1 (by omega), show k + 4 - 3 = k + 1 by omega]
  · show leBytes 16 (s'.vregs.regs 6#5) = _
    rw [rv6, inb 2 (by omega), show k + 4 - 2 = k + 2 by omega]
  · show leBytes 16 (s'.vregs.regs 7#5) = _
    rw [rv7, inb 3 (by omega), show k + 4 - 1 = k + 3 by omega]
  · show s'.vregs.regs 11#5 = _
    rw [hg, I.v11, swap_bytes, swap_bytes, blkOf_bytes_pd, blkOf_bytes_pd, I.c4, I.c5, I.c6, I.c7]
    have := acc_step_pd L false (k - 4) 4 (by omega) (fun i => blockOfBytes (xb g (k - 4 + i)))
      (fun i _ => by simp only [LG.hx, xb, Bool.false_eq_true, if_false])
    rw [show k + 4 - 4 = k - 4 + 4 by omega, ← this, show k - 3 = k - 4 + 1 by omega,
      show k - 2 = k - 4 + 2 by omega, show k - 1 = k - 4 + 3 by omega]
    rfl
  · intro j hj
    exact (rrk j hj).trans (I.rk j hj)


/-- **The main loop**: from the loop head to the last batch, `4 B4 - 2` blocks written. -/
theorem loop_run {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (h10 : g.nr = 10) (hcpu : CpuHas kbits cpu := by assumption) :
    ∀ (n k : Nat) (s : State), 4 * B4 g - k = n → 4 ∣ k → At pl ex g m0 18804 k s → k < 4 * B4 g →
      Reach cpu (P pl ex) s (At pl ex g m0 19504 (4 * B4 g)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k s hn hd I hk
    have hB : 4 ∣ 4 * B4 g := dvd_mul_right 4 _
    have hk4 : k + 4 ≤ 4 * B4 g := by omega
    refine Reach.trans (loop_step hP L h10 I hk4) fun t ht => ?_
    by_cases hc : k + 4 < 4 * B4 g
    · rw [if_pos hc] at ht
      exact ih (4 * B4 g - (k + 4)) (by omega) (k + 4) t rfl (Nat.dvd_add hd (dvd_refl 4)) ht hc
    · rw [if_neg hc] at ht
      have : k + 4 = 4 * B4 g := by omega
      rw [this] at ht
      exact Reach.done_pd ht

end

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.Core
/-! # The dec-128 kernel from after the prologue (`+0x2c`) to the epilogue (`+0x9ac`)

The head (`+0x2c … +0x238`) sets the registers the rest keeps; they become `g.r0`. Then the
batches (`mid_run`: first batch, loop, last batch, or straight to the tail when `B4 = 0`) and the
tail (`tail_run`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **From the head's branch to the tail.** -/
theorem mid_run_pd_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (h10 : g.nr = 10) {s : State} (I : HdOut pl ex g m0 s)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (TailIn pl ex g m0 (4 * B4 g)) := by
  have hb := L.bound
  have hN := I.N1
  have hs := L.hsigned
  refine br_23c hP s _ I.run I.code I.pc _ _ I.flags ?_
  have hcond : ((g.inp + BitVec.ofNat 64 (64 * B4 g)).toInt ≤ g.inp.toInt) = (B4 g = 0) := by
    have hBN : 64 * B4 g < 16 * g.N := by unfold B4; omega
    rw [toInt_off _ _ (by omega)]
    apply propext; omega
  simp only [hcond]
  have I' : HdOut pl ex g m0 { s with pc := pl.base + BitVec.ofNat 64 18668 } := by
    have e : { s with pc := pl.base + BitVec.ofNat 64 18668 } = s := by
      rw [← I.pc]
    rw [e]; exact I
  by_cases h0 : B4 g = 0
  · rw [if_pos h0]
    refine Reach.done_pd ?_
    have hN4 : g.N ≤ 4 := by unfold B4 at h0; omega
    rw [h0]
    exact
      { pc := rfl, run := I.run, code := I.code, al := I.al, sp := I.sp,
        x0 := by rw [I.x0]; simp, x2 := by rw [I.x2]; simp, xk := I.xk, r1314 := I.r1314,
        x12 := I.x12, hregs := I.hregs, rk := I.rk,
        aes := fun j hj => by rw [I.aes j hj, Nat.zero_add],
        v11 := I.v11, kN := by omega, Nk := by omega, mem := I.mem }
  · rw [if_neg h0]
    have hB : 1 ≤ B4 g := Nat.one_le_iff_ne_zero.mpr h0
    refine Reach.trans (fb_step_pd hP L h10 I' rfl hB) fun t ht => ?_
    by_cases h4 : 4 < 4 * B4 g
    · rw [if_pos h4] at ht
      exact Reach.trans (loop_run hP L h10 hcpu _ 4 t rfl (dvd_refl 4) ht h4) fun u hu =>
        lb_step_pd hP L h10 hu rfl
    · rw [if_neg h4] at ht
      have e4 : 4 * B4 g = 4 := by omega
      rw [e4]
      exact lb_step_pd hP L h10 ht e4.symm

end

end AesGcmPlain.D128
end

theorem solution : type_of% @AesGcmPlain.D128.mid_run_pd_oai := @AesGcmPlain.D128.mid_run_pd_oai
