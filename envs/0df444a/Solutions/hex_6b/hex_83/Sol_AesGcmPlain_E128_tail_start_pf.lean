-- Prove2me | solution 1 for AesGcmPlain.E128.tail_start_pf
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:12:38.50955+00:00
-- url     : https://prove2.me/submissions/f75ee79c-6f0e-40e1-bf88-65aff8b85432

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
import Definitions.hex_1f.hex_f5.Def_PlnF000
import Theorems.hex_e2.hex_8b.Thm_AesGcmPlain_E128_t0_v5_pf
import Theorems.hex_20.hex_04.Thm_AesGcmPlain_E128_tc_start_pf
import Theorems.hex_bb.hex_03.Thm_AesGcmPlain_E128T0Seg_out_flags_pf
import Theorems.hex_ff.hex_44.Thm_AesGcmPlain_E128T0Seg_out_mem_pf
import Theorems.hex_09.hex_a4.Thm_AesGcmPlain_E128T0Seg_out_v8_pf
import Theorems.hex_88.hex_96.Thm_AesGcmPlain_E128T0Seg_out_x0_pf
import Theorems.hex_53.hex_84.Thm_AesGcmPlain_E128T0Seg_out_x2_pf
import Theorems.hex_31.hex_fc.Thm_AesGcmPlain_E128T0Seg_out_x5_pf
import Theorems.hex_7c.hex_6c.Thm_AesGcmPlain_E128T0Seg_v_keep_pf
import Theorems.hex_4c.hex_df.Thm_AesGcmPlain_E128T0Seg_x_keep_pf
import Theorems.hex_a5.hex_15.Thm_AesGcmPlain_E128T1Seg_out_flags_pf
import Theorems.hex_9b.hex_fc.Thm_AesGcmPlain_E128T1Seg_out_mem_pf
import Theorems.hex_70.hex_ea.Thm_AesGcmPlain_E128T1Seg_out_v10_pf
import Theorems.hex_e5.hex_1b.Thm_AesGcmPlain_E128T1Seg_out_v11_pf
import Theorems.hex_75.hex_60.Thm_AesGcmPlain_E128T1Seg_out_v1_pf
import Theorems.hex_0a.hex_f3.Thm_AesGcmPlain_E128T1Seg_out_v2_pf
import Theorems.hex_a2.hex_3a.Thm_AesGcmPlain_E128T1Seg_out_v3_pf
import Theorems.hex_23.hex_b8.Thm_AesGcmPlain_E128T1Seg_out_v5_pf
import Theorems.hex_96.hex_6b.Thm_AesGcmPlain_E128T1Seg_out_v8_pf
import Theorems.hex_5f.hex_1e.Thm_AesGcmPlain_E128T1Seg_out_v9_pf
import Theorems.hex_64.hex_13.Thm_AesGcmPlain_E128T1Seg_out_x0_pf
import Theorems.hex_49.hex_8e.Thm_AesGcmPlain_E128T1Seg_out_x12_pf
import Theorems.hex_0c.hex_d0.Thm_AesGcmPlain_E128T1Seg_out_x2_pf
import Theorems.hex_6b.hex_b7.Thm_AesGcmPlain_E128T1Seg_out_x5_pf
import Theorems.hex_6f.hex_57.Thm_AesGcmPlain_E128T1Seg_v_keep_pf
import Theorems.hex_bb.hex_75.Thm_AesGcmPlain_E128T1Seg_x_keep_pf
import Theorems.hex_06.hex_f7.Thm_AesGcmPlain_E128T2Seg_out_flags_pf
import Theorems.hex_04.hex_26.Thm_AesGcmPlain_E128T2Seg_out_mem_pf
import Theorems.hex_09.hex_aa.Thm_AesGcmPlain_E128T2Seg_out_v10_pf
import Theorems.hex_0f.hex_25.Thm_AesGcmPlain_E128T2Seg_out_v11_pf
import Theorems.hex_a9.hex_2d.Thm_AesGcmPlain_E128T2Seg_out_v3_pf
import Theorems.hex_12.hex_c7.Thm_AesGcmPlain_E128T2Seg_out_v5_pf
import Theorems.hex_ef.hex_13.Thm_AesGcmPlain_E128T2Seg_out_v8_pf
import Theorems.hex_5b.hex_cc.Thm_AesGcmPlain_E128T2Seg_out_v9_pf
import Theorems.hex_d4.hex_57.Thm_AesGcmPlain_E128T2Seg_out_x0_pf
import Theorems.hex_01.hex_7d.Thm_AesGcmPlain_E128T2Seg_out_x12_pf
import Theorems.hex_57.hex_b3.Thm_AesGcmPlain_E128T2Seg_out_x2_pf
import Theorems.hex_91.hex_87.Thm_AesGcmPlain_E128T2Seg_v_keep_pf
import Theorems.hex_b2.hex_c7.Thm_AesGcmPlain_E128T2Seg_x_keep_pf
import Theorems.hex_78.hex_eb.Thm_AesGcmPlain_E128T3Seg_out_mem_pf
import Theorems.hex_06.hex_92.Thm_AesGcmPlain_E128T3Seg_out_v10_pf
import Theorems.hex_90.hex_f4.Thm_AesGcmPlain_E128T3Seg_out_v11_pf
import Theorems.hex_25.hex_c2.Thm_AesGcmPlain_E128T3Seg_out_v5_pf
import Theorems.hex_4a.hex_42.Thm_AesGcmPlain_E128T3Seg_out_v8_pf
import Theorems.hex_00.hex_c4.Thm_AesGcmPlain_E128T3Seg_out_v9_pf
import Theorems.hex_71.hex_b9.Thm_AesGcmPlain_E128T3Seg_out_x0_pf
import Theorems.hex_54.hex_26.Thm_AesGcmPlain_E128T3Seg_out_x12_pf
import Theorems.hex_bb.hex_96.Thm_AesGcmPlain_E128T3Seg_out_x2_pf
import Theorems.hex_51.hex_67.Thm_AesGcmPlain_E128T3Seg_v_keep_pf
import Theorems.hex_7c.hex_26.Thm_AesGcmPlain_E128T3Seg_x_keep_pf
import Theorems.hex_63.hex_78.Thm_AesGcmPlain_reachE128T0_pf
import Theorems.hex_bd.hex_e4.Thm_AesGcmPlain_reachE128T1_pf
import Theorems.hex_77.hex_27.Thm_AesGcmPlain_reachE128T2_pf
import Theorems.hex_c2.hex_1f.Thm_AesGcmPlain_reachE128T3_pf

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Mem64
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

end Arm64
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Exec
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

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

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

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Program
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
-- module Solutions.AesGcmDebianAllPlainE.Fw.Int
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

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

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

end exec

/-! ## Flags of `cmp` -/

theorem res_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Vec
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.Run
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

/-! ## `Good` per instruction shape -/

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

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

/-! ## The plain kernels' extra shapes -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.Run2
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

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

/-- An unconditional branch. -/
theorem reach_b {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.b off))
    (k : Reach cpu p { s with pc := s.pc + off } Q) : Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_b]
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

theorem cond_gt (a b : BitVec 64) :
    ConditionHolds .GT (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt < a.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .GT ps = (!ps.z && ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, res_eq]
  by_cases h : a = b
  · subst h; simp
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.toInt_inj.mp e)
    simp only [h, decide_false, Bool.not_false, Bool.true_and, decide_eq_decide]
    omega

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.E128.Branches
/-! Generated by `proofs/plain_tools/branches.py`: the branches of `aes_gcm_enc_128_kernel`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain.E128
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmPlain

theorem sl_7e4 : Slice 17604 [1409286636#32] := by unfold Slice; decide +kernel
theorem br_7e4 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 17604)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 17664 else 17608) } Q) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_7e4 (i := .bCond (Arm64.CondCode.GT) 0x000000000000003c#64) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GT s.pstate then s.pc + 0x000000000000003c#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 17664 else 17608) := by
    rw [hf, cond_gt, hpc]
    by_cases h : b.toInt < a.toInt
    · simp only [h, decide_true, if_true]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 17604 + 0x000000000000003c#64 = BitVec.ofNat 64 17664 by decide]
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

theorem sl_804 : Slice 17636 [1409286892#32] := by unfold Slice; decide +kernel
theorem br_804 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 17636)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 17728 else 17640) } Q) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_804 (i := .bCond (Arm64.CondCode.GT) 0x000000000000005c#64) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GT s.pstate then s.pc + 0x000000000000005c#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 17728 else 17640) := by
    rw [hf, cond_gt, hpc]
    by_cases h : b.toInt < a.toInt
    · simp only [h, decide_true, if_true]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 17636 + 0x000000000000005c#64 = BitVec.ofNat 64 17728 by decide]
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

theorem sl_814 : Slice 17652 [1409287340#32] := by unfold Slice; decide +kernel
theorem br_814 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 17652)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 17800 else 17656) } Q) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_814 (i := .bCond (Arm64.CondCode.GT) 0x0000000000000094#64) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GT s.pstate then s.pc + 0x0000000000000094#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 17800 else 17656) := by
    rw [hf, cond_gt, hpc]
    by_cases h : b.toInt < a.toInt
    · simp only [h, decide_true, if_true]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 17652 + 0x0000000000000094#64 = BitVec.ofNat 64 17800 by decide]
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

theorem sl_81c : Slice 17660 [335544374#32] := by unfold Slice; decide +kernel
theorem br_81c {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 17660)
    (k : Reach cpu (P pl ex) { s with pc := pl.base + BitVec.ofNat 64 17876 } Q) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_81c (i := .b 0x00000000000000d8#64) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_b hrun f ?_
  rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 17660 + 0x00000000000000d8#64 = BitVec.ofNat 64 17876 by decide]
  exact k

end AesGcmPlain.E128
end

section
-- module Solutions.AesGcmDebianAllPlainE.Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 AesGcmAllFw

theorem ext8_lohi (n m : BitVec 128) : ext8 n m = lo m ++ hi n := ext8_eq m n

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.Lanes
/-! # Lane algebra of the plain kernels' GHASH (after `AesGcmDebianAllKdec/TRunLem.lean`)

The 64-bit halves of `pmull`/`pmull2` operands, `ext #8`, `dup d, v.d[1]`, `ins`, `eor .8b`,
and the reduction constant `0xc2 << 56` produced by `movi v8.8b, #0xc2; shl d8, d8, #56`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain

open Arm64 AesGcmAllFw AesGcmKdec

theorem ext8_self (t : BitVec 128) : ext8 t t = swap64 t := by
  rw [ext8_lohi]; rfl

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Mem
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

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

/-! ## Writing -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.PCtrW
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

theorem subW_one (x : BitVec 64) : subW x 0x001#12 = (x.truncate 32 - 1#32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [subW, zw, Arm64.AddWithCarry32, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
  omega

theorem cnt_pred (h : BitVec 64) (j : Nat) : subW (cnt h (j + 1)) 0x001#12 = cnt h j := by
  rw [subW_one, cnt, cnt]
  congr 1
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq,
    BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.E128.Loop
/-! # The main loop of the enc-128 kernel (`+0x300 … +0x5bc`)

`loop_step`: one iteration (four blocks encrypted and written, the previous four hashed), the back
branch included; `loop_run`: from the loop head to the last batch `+0x5c0` with `4 B` blocks
written. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

theorem spAligned_of_sp {s t : State} (h : t.sp = s.sp) : t.spAligned = s.spAligned := by
  unfold State.spAligned; rw [h]

end

end AesGcmPlain.E128
end

section
-- module Solutions.AesGcmDebianAllPlainE.E128.TailRun
/-! # The segments of the enc-128 tail -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

/-- `x4 - x0` at the tail: the bytes left. -/
theorem tail_x5 (E : REnv g m0 R) {k : Nat} {s : State} (I : TailIn pl ex g m0 k s)
    (hb : 16 * g.N < 2 ^ 64) :
    s.regs.regs 4#5 - s.regs.regs 0#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
  have kN := I.kN
  rw [I.xo 4#5 (by decide), E.r4, I.x0]
  rw [show 16 * g.N = 16 * k + 16 * (g.N - k) by omega, ← add_add_ofNat]
  bv_omega

end

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

theorem or_self128 (v : BitVec 128) : v ||| v = v := BitVec.or_self

/-- **The tail's entry**, `TailIn k` to `TC k (N - k)`. -/
theorem tail_start_pf_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (E : REnv g m0 R) {s : State} {k : Nat} (I : TailIn pl ex g m0 k s)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (TC pl ex g m0 k (g.N - k)) := by
  have hb := L.bound
  have kN := I.kN
  have Nk := I.Nk
  have hx5 := tail_x5 E I (by omega)
  have e12 : s.regs.regs 12#5 = cnt (hi g.c0) (k + 4) := I.x12
  refine reachE128T0_pf hP s _ I.run I.code I.pc I.al ?_ fun hrun0 hpc0 hCL0 hsp0 _ => ?_
  · simp only [baseVal]; intro a len hl; rw [I.x0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  generalize ht0 : runI iE128T0 s = t0 at hrun0 hpc0 hCL0 hsp0
  have f0 : t0.pstate = (AddWithCarry64 (s.regs.regs 4#5 - s.regs.regs 0#5)
      (~~~((0x030#12).zeroExtend 64)) true).2 := by rw [← ht0]; exact E128T0Seg.out_flags_pf s
  have t5 : t0.regs.regs 5#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
    rw [← ht0, E128T0Seg.out_x5_pf, hx5]
  have tx0 : t0.regs.regs 0#5 = s.regs.regs 0#5 + 16#64 := by rw [← ht0]; exact E128T0Seg.out_x0_pf s
  have tx2 : t0.regs.regs 2#5 = s.regs.regs 2#5 := by rw [← ht0]; exact E128T0Seg.out_x2_pf s
  have txk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5] → t0.regs.regs q = s.regs.regs q := fun q hq => by
    rw [← ht0]; exact E128T0Seg.x_keep_pf s q hq
  have tvk : ∀ q : BitVec 5, q ∉ [4#5, 5#5, 8#5] → t0.vregs.regs q = s.vregs.regs q :=
    fun q hq => by rw [← ht0]; exact E128T0Seg.v_keep_pf s q hq
  have tv5 : t0.vregs.regs 5#5 = s.mem.read128 (s.regs.regs 0#5) ^^^ kx s ^^^ s.vregs.regs 0#5 := by
    rw [← ht0]; exact t0_v5_pf s
  have tv8 : t0.vregs.regs 8#5 = swap64 (s.vregs.regs 11#5) := by
    rw [← ht0, E128T0Seg.out_v8_pf, ext8_self]
  have tm : t0.mem = s.mem := by rw [← ht0]; exact E128T0Seg.out_mem_pf s
  have tal : t0.spAligned = true := by rw [spAligned_of_sp hsp0]; exact I.al
  have hH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → t0.vregs.regs q = s.vregs.regs q :=
    fun q h1 h2 => tvk q (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> simp at h1)
  refine br_7e4 hP t0 _ hrun0 hCL0 hpc0 _ _ f0 ?_
  obtain h4 | h3 | h2 | h1 : g.N - k = 4 ∨ g.N - k = 3 ∨ g.N - k = 2 ∨ g.N - k = 1 := by omega
  · -- four blocks: `C3`
    rw [hx5, h4, if_pos (by decide)]
    refine Reach.done (tc_start_pf L E I h4 rfl hrun0 hCL0 tal hsp0 tx0 tx2 (by rw [txk 12#5 (by decide),
      e12, show k + 4 = g.N by omega]) (fun q hq => txk q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))) tv5
      (fun i h1 h2 => by
        obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals exact tvk _ (by decide)) tv8 hH (fun h => absurd rfl h) tm)
  all_goals rw [hx5, if_neg (by subst_vars; simp only [*]; decide)]
  all_goals refine reachE128T1_pf hP _ _ hrun0 hCL0 rfl tal fun hrun1 hpc1 hCL1 hsp1 _ => ?_
  all_goals generalize ht1 : runI iE128T1 { t0 with pc := pl.base + BitVec.ofNat 64 17608 } = t1
    at hrun1 hpc1 hCL1 hsp1
  all_goals
    have f1 : t1.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k)))
        (~~~((0x020#12).zeroExtend 64)) true).2 := by
      rw [← ht1, E128T1Seg.out_flags_pf]; simp only [t5]
    have ux0 : t1.regs.regs 0#5 = s.regs.regs 0#5 + 16#64 := by
      rw [← ht1, E128T1Seg.out_x0_pf]; exact tx0
    have ux2 : t1.regs.regs 2#5 = s.regs.regs 2#5 := by rw [← ht1, E128T1Seg.out_x2_pf]; exact tx2
    have ux12 : t1.regs.regs 12#5 = cnt (hi g.c0) (k + 3) := by
      rw [← ht1, E128T1Seg.out_x12_pf]; simp only [txk 12#5 (by decide), e12, cnt_pred]
    have uxk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → t1.regs.regs q = s.regs.regs q := by
      intro q hq
      rw [← ht1, E128T1Seg.x_keep_pf _ q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))]
      exact txk q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))
    have uv5 : t1.vregs.regs 5#5 = t0.vregs.regs 5#5 := by rw [← ht1, E128T1Seg.out_v5_pf]
    have uv8 : t1.vregs.regs 8#5 = t0.vregs.regs 8#5 := by rw [← ht1, E128T1Seg.out_v8_pf]
    have uv1 : t1.vregs.regs 1#5 = s.vregs.regs 1#5 := by
      rw [← ht1, E128T1Seg.out_v1_pf]; exact tvk _ (by decide)
    have uv2 : t1.vregs.regs 2#5 = s.vregs.regs 1#5 := by
      rw [← ht1, E128T1Seg.out_v2_pf, or_self128]; exact tvk _ (by decide)
    have uv3 : t1.vregs.regs 3#5 = s.vregs.regs 2#5 := by
      rw [← ht1, E128T1Seg.out_v3_pf, or_self128]; exact tvk _ (by decide)
    have uacc : t1.vregs.regs 9#5 = 0 ∧ t1.vregs.regs 10#5 = 0 ∧ t1.vregs.regs 11#5 = 0 := by
      rw [← ht1, E128T1Seg.out_v9_pf, E128T1Seg.out_v10_pf, E128T1Seg.out_v11_pf]; exact ⟨rfl, rfl, rfl⟩
    have uH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → t1.vregs.regs q = s.vregs.regs q := by
      intro q h1 h2
      rw [← ht1, E128T1Seg.v_keep_pf _ q (fun hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp at h1 h2)]
      exact hH q h1 h2
    have um : t1.mem = s.mem := by rw [← ht1, E128T1Seg.out_mem_pf]; exact tm
    have ual : t1.spAligned = true := by rw [spAligned_of_sp hsp1]; exact tal
    refine br_804 hP t1 _ hrun1 hCL1 hpc1 _ _ f1 ?_
  · -- three blocks: `C2`
    rw [h3, if_pos (by decide)]
    refine Reach.done (tc_start_pf L E I h3 rfl hrun1 hCL1 ual (hsp1.trans hsp0) ux0 ux2
      (by rw [ux12, show k + 3 = g.N by omega]) uxk (uv5.trans tv5) (fun i h1 h2 => by
        obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
        · exact uv2
        · exact uv3) (uv8.trans tv8) uH (fun _ => uacc) um)
  all_goals rw [if_neg (by subst_vars; simp only [*]; decide)]
  all_goals refine reachE128T2_pf hP _ _ hrun1 hCL1 rfl ual fun hrun2 hpc2 hCL2 hsp2 _ => ?_
  all_goals generalize ht2 : runI iE128T2 { t1 with pc := pl.base + BitVec.ofNat 64 17640 } = t2
    at hrun2 hpc2 hCL2 hsp2
  all_goals
    have t15 : t1.regs.regs 5#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
      rw [← ht1, E128T1Seg.out_x5_pf]; exact t5
    have f2 : t2.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k)))
        (~~~((0x010#12).zeroExtend 64)) true).2 := by
      rw [← ht2, E128T2Seg.out_flags_pf]; simp only [t15]
    have wx0 : t2.regs.regs 0#5 = s.regs.regs 0#5 + 16#64 := by
      rw [← ht2, E128T2Seg.out_x0_pf]; exact ux0
    have wx2 : t2.regs.regs 2#5 = s.regs.regs 2#5 := by rw [← ht2, E128T2Seg.out_x2_pf]; exact ux2
    have wx12 : t2.regs.regs 12#5 = cnt (hi g.c0) (k + 2) := by
      rw [← ht2, E128T2Seg.out_x12_pf]; simp only [ux12, cnt_pred]
    have wxk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → t2.regs.regs q = s.regs.regs q := by
      intro q hq
      rw [← ht2, E128T2Seg.x_keep_pf _ q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))]
      exact uxk q hq
    have wv5 : t2.vregs.regs 5#5 = t0.vregs.regs 5#5 := by rw [← ht2, E128T2Seg.out_v5_pf]; exact uv5
    have wv8 : t2.vregs.regs 8#5 = t0.vregs.regs 8#5 := by rw [← ht2, E128T2Seg.out_v8_pf]; exact uv8
    have wv3 : t2.vregs.regs 3#5 = s.vregs.regs 1#5 := by
      rw [← ht2, E128T2Seg.out_v3_pf, or_self128]; exact uv1
    have wacc : t2.vregs.regs 9#5 = 0 ∧ t2.vregs.regs 10#5 = 0 ∧ t2.vregs.regs 11#5 = 0 := by
      rw [← ht2, E128T2Seg.out_v9_pf, E128T2Seg.out_v10_pf, E128T2Seg.out_v11_pf]; exact uacc
    have wH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → t2.vregs.regs q = s.vregs.regs q := by
      intro q h1 h2
      rw [← ht2, E128T2Seg.v_keep_pf _ q (fun hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm; simp at h1)]
      exact uH q h1 h2
    have wm : t2.mem = s.mem := by rw [← ht2, E128T2Seg.out_mem_pf]; exact um
    have wal : t2.spAligned = true := by rw [spAligned_of_sp hsp2]; exact ual
    refine br_814 hP t2 _ hrun2 hCL2 hpc2 _ _ f2 ?_
  · -- two blocks: `C1`
    rw [h2, if_pos (by decide)]
    refine Reach.done (tc_start_pf L E I h2 rfl hrun2 hCL2 wal ((hsp2.trans hsp1).trans hsp0) wx0 wx2
      (by rw [wx12, show k + 2 = g.N by omega]) wxk (wv5.trans tv5) (fun i h1 h2 => by
        obtain rfl : i = 1 := by omega
        exact wv3) (wv8.trans tv8) wH (fun _ => wacc) wm)
  · -- one block: `T3`, then `F1`
    rw [h1, if_neg (by decide)]
    refine reachE128T3_pf hP _ _ hrun2 hCL2 rfl wal fun hrun3 hpc3 hCL3 hsp3 _ => ?_
    generalize ht3 : runI iE128T3 { t2 with pc := pl.base + BitVec.ofNat 64 17656 } = t3
      at hrun3 hpc3 hCL3 hsp3
    refine br_81c hP t3 _ hrun3 hCL3 hpc3 ?_
    have hx : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → t3.regs.regs q = s.regs.regs q := by
      intro q hq
      rw [← ht3, E128T3Seg.x_keep_pf _ q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))]
      exact wxk q hq
    refine Reach.done (tc_start_pf L E I h1 rfl hrun3 hCL3
      (by show t3.spAligned = true; rw [spAligned_of_sp hsp3]; exact wal)
      (((hsp3.trans hsp2).trans hsp1).trans hsp0)
      (by show t3.regs.regs 0#5 = _; rw [← ht3, E128T3Seg.out_x0_pf]; exact wx0)
      (by show t3.regs.regs 2#5 = _; rw [← ht3, E128T3Seg.out_x2_pf]; exact wx2)
      (by show t3.regs.regs 12#5 = _
          rw [← ht3, E128T3Seg.out_x12_pf]; simp only [wx12, cnt_pred, show k + 1 = g.N by omega])
      hx (by show t3.vregs.regs 5#5 = _; rw [← ht3, E128T3Seg.out_v5_pf]; exact wv5.trans tv5)
      (fun i h1 h2 => absurd h2 (by omega))
      (by show t3.vregs.regs 8#5 = _; rw [← ht3, E128T3Seg.out_v8_pf]; exact wv8.trans tv8)
      (fun q h1 h2 => by
        show t3.vregs.regs q = _
        rw [← ht3, E128T3Seg.v_keep_pf _ q (by simp)]; exact wH q h1 h2)
      (fun _ => by
        show t3.vregs.regs 9#5 = 0 ∧ t3.vregs.regs 10#5 = 0 ∧ t3.vregs.regs 11#5 = 0
        rw [← ht3, E128T3Seg.out_v9_pf, E128T3Seg.out_v10_pf, E128T3Seg.out_v11_pf]; exact wacc)
      (by show t3.mem = _; rw [← ht3, E128T3Seg.out_mem_pf]; exact wm))

end

end AesGcmPlain.E128
end

theorem solution : type_of% @AesGcmPlain.E128.tail_start_pf_oai := @AesGcmPlain.E128.tail_start_pf_oai
