-- Prove2me | solution 1 for AesGcmAllKenc256.front_run_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:57:00.874074+00:00
-- url     : https://prove2.me/submissions/07f82dcb-86f2-4027-ab6f-67a7b19ed0e8

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_50.hex_0f.Def_Kd256B002
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_30.hex_c1.Thm_AesGcmAllKenc256_Rd_perm_e256
import Theorems.hex_6d.hex_d5.Thm_AesGcmAllKenc256_Sim_cons_e256
import Theorems.hex_e1.hex_b5.Thm_AesGcmAllKenc256_Sim_nil_e256
import Theorems.hex_5b.hex_15.Thm_AesGcmAllKenc256_Wr_perm_e256
import Theorems.hex_b9.hex_cc.Thm_AesGcmAllKenc256_aes14_gctr_e256
import Theorems.hex_9b.hex_ae.Thm_AesGcmAllKenc256_br_38c_e256
import Theorems.hex_9e.hex_27.Thm_AesGcmAllKenc256_fr_xi_block_e256
import Theorems.hex_b3.hex_b8.Thm_AesGcmAllKenc256_head_aes_e256
import Theorems.hex_f5.hex_d5.Thm_AesGcmAllKenc256_head_misc_e256
import Theorems.hex_1c.hex_bd.Thm_AesGcmAllKenc256_head_regs_e256
import Theorems.hex_45.hex_ac.Thm_AesGcmAllKenc256_head_x_e256
import Theorems.hex_17.hex_63.Thm_AesGcmAllKenc256_load_ct_e256
import Theorems.hex_11.hex_49.Thm_AesGcmAllKenc256_load_ctr_e256
import Theorems.hex_8c.hex_46.Thm_AesGcmAllKenc256_load_mem_e256
import Theorems.hex_7a.hex_b3.Thm_AesGcmAllKenc256_load_ptrs_e256
import Theorems.hex_42.hex_57.Thm_AesGcmAllKenc256_load_x_e256
import Theorems.hex_82.hex_70.Thm_AesGcmAllKenc256_one_ldp_post_e256
import Theorems.hex_6e.hex_4b.Thm_AesGcmAllKenc256_one_pure_e256
import Theorems.hex_34.hex_8b.Thm_AesGcmAllKenc256_one_stp_post_e256
import Theorems.hex_1c.hex_34.Thm_AesGcmAllKenc256_reachHead_e256
import Theorems.hex_8f.hex_5e.Thm_AesGcmAllKenc256_rel_self_e256
import Theorems.hex_27.hex_8f.Thm_AesGcmAllKenc256_renv_of_e256
import Theorems.hex_a5.hex_e0.Thm_AesGcmAllKenc256_sim_chain_e256
import Theorems.hex_6a.hex_20.Thm_AesGcmAllKenc256_y_block_e256
import Theorems.hex_c2.hex_d2.Thm_AesGcmAllKenc256_y_length_e256

section
-- module Solutions.AesGcmKencD256.AllFw_Pieces
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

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
-- module Solutions.AesGcmKencD256.AllFw_Mem64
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
-- module Solutions.AesGcmKencD256.AllFw_MkS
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
-- module Solutions.AesGcmKencD256.AllFw_Exec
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
-- module Solutions.AesGcmKencD256.AllFw_Int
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

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllFw_Mem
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
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllFw_Program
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
-- module Solutions.AesGcmKencD256.AllKenc256_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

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

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Run2
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllKenc256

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

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Branches
/-! Generated by `gen/branches.py`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sl_31c : Slice 49412 [1409308330#32] := by unfold Slice; decide +kernel
theorem br_31c {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 49412)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt ≤ a.toInt then 52184 else 49416) } Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_31c (i := .bCond (Arm64.CondCode.GE) 0x0000000000000ad4#64) (by decide +kernel) (by omega)
    (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GE s.pstate then s.pc + 0x0000000000000ad4#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt ≤ a.toInt then 52184 else 49416) := by
    rw [hf, cond_ge, hpc]
    by_cases h : b.toInt ≤ a.toInt
    · simp only [h, decide_true, if_true]
      have e : pl.base + BitVec.ofNat 64 49412 + 0x0000000000000ad4#64 = pl.base + BitVec.ofNat 64 52184 := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 49412 + 0x0000000000000ad4#64 = BitVec.ofNat 64 52184 by decide]
      exact e
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes14` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

/-! ## The counter -/

theorem add4s_oneTop (v : BitVec 128) : add4s v oneTop = AesGcmAllKencMath.addTop 1#32 v := by
  have h : ∀ a b : BitVec 128, add4s a b =
      (a.extractLsb' 96 32 + b.extractLsb' 96 32) ++ (a.extractLsb' 64 32 + b.extractLsb' 64 32) ++
      (a.extractLsb' 32 32 + b.extractLsb' 32 32) ++ (a.extractLsb' 0 32 + b.extractLsb' 0 32) := by
    intro a b
    have r : add4s a b = 0#128 |||
        ((((a >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (0 * 32)) |||
        ((((a >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (1 * 32)) |||
        ((((a >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (2 * 32)) |||
        ((((a >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (3 * 32)) := by
      simp [add4s, zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        List.range']
    have lane : ∀ (x : BitVec 128) (s : Nat),
        ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
      intro x s
      rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]
    have add : ∀ x y : BitVec 32,
        (x.setWidth 128 + y.setWidth 128) &&& 4294967295#128 = (x + y).setWidth 128 := by
      intro x y
      rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat,
        show (2 ^ 32 - 1) % 2 ^ 128 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have := x.isLt; have := y.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
      omega
    rw [r]
    simp only [show (1#128 <<< 32) - 1#128 = 4294967295#128 by decide, Nat.zero_mul, Nat.one_mul,
      Nat.reduceMul, lane, add]
    generalize a.extractLsb' 0 32 + b.extractLsb' 0 32 = w0
    generalize a.extractLsb' 32 32 + b.extractLsb' 32 32 = w1
    generalize a.extractLsb' 64 32 + b.extractLsb' 64 32 = w2
    generalize a.extractLsb' 96 32 + b.extractLsb' 96 32 = w3
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, BitVec.getLsbD_zero]
    interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]
  rw [h]
  have e : oneTop.extractLsb' 96 32 = 1#32 ∧ oneTop.extractLsb' 64 32 = 0#32 ∧
      oneTop.extractLsb' 32 32 = 0#32 ∧ oneTop.extractLsb' 0 32 = 0#32 := by decide
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
  simp only [BitVec.add_zero, AesGcmAllKencMath.addTop]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem addTop_addTop (a b : BitVec 32) (w : BitVec 128) :
    AesGcmAllKencMath.addTop b (AesGcmAllKencMath.addTop a w) = AesGcmAllKencMath.addTop (a + b) w := by
  have h1 : (AesGcmAllKencMath.addTop a w).extractLsb' 96 32 = w.extractLsb' 96 32 + a := by
    unfold AesGcmAllKencMath.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi', show ¬ 96 + i < 96 by omega]
  have h2 : (AesGcmAllKencMath.addTop a w).extractLsb' 0 96 = w.extractLsb' 0 96 := by
    unfold AesGcmAllKencMath.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi']
  show (_ ++ _) = _
  rw [h1, h2, BitVec.add_assoc]; rfl

theorem add4s_rawCtr (c0 : BitVec 128) (j : Nat) :
    add4s (rawCtr c0 j) oneTop = rawCtr c0 (j + 1) := by
  rw [add4s_oneTop, rawCtr, addTop_addTop, rawCtr, BitVec.ofNat_add]

theorem ctrN_raw (s : State) (c0 : BitVec 128) (k : Nat) (h30 : s.vregs.regs 30#5 = rawCtr c0 k)
    (h31 : s.vregs.regs 31#5 = oneTop) : ∀ n, ctrN s n = rawCtr c0 (k + n)
  | 0 => h30
  | n + 1 => by
    show add4s (ctrN s n) (s.vregs.regs 31#5) = _
    rw [ctrN_raw s c0 k h30 h31 n, h31, add4s_rawCtr, Nat.add_assoc]

/-! ## The cipher -/

/-! ## The table -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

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

theorem w128_perm (m : Memory) (a b : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm b = m.perm b := by
  simp only [Memory.write128, Memory.write64, Memory.perm_write8']

theorem w128_in (m : Memory) (a : BitVec 64) (v : BitVec 128) (j : Nat) (hj : j < 16) :
    (m.write128 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 ∧
    (m.write128 a v).isLazyFree (a + BitVec.ofNat 64 j) = false := by
  constructor <;>
  · interval_cases j <;>
    simp (disch := (rw [Ne, BitVec.add_right_inj]; decide)) only [Memory.write128, Memory.write64,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Memory.read8_write8_ne',
      Memory.read8_write8_same', Memory.isLazyFree_write8_ne', Memory.isLazyFree_write8_same'] <;>
    (try (apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi', -BitVec.getLsbD_eq_getElem,
      show i < 64 by omega, show 8 + i < 64 by omega, show 16 + i < 64 by omega,
      show 24 + i < 64 by omega, show 32 + i < 64 by omega, show 40 + i < 64 by omega,
      show 48 + i < 64 by omega, show 56 + i < 64 by omega, ← Nat.add_assoc]))

theorem off_ne (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    a + BitVec.ofNat 64 x ≠ a + BitVec.ofNat 64 y := by
  intro e
  have := congrArg BitVec.toNat (BitVec.add_right_inj a |>.mp e)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

theorem wb_cells (m : Memory) (a b : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, (∀ j, j < 16 * n → b ≠ a + BitVec.ofNat 64 j) →
      (writeBlocks m a f n).cells b = m.cells b
  | 0, _ => rfl
  | n + 1, h => by
    show (Memory.write128 _ _ _).cells b = _
    rw [w128_cells, wb_cells m a b f n (fun j hj => h j (by omega))]
    intro j hj
    rw [add_add_ofNat]; exact h _ (by omega)

theorem wb_perm (m : Memory) (a b : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, (writeBlocks m a f n).perm b = m.perm b
  | 0 => rfl
  | n + 1 => by
    show (Memory.write128 _ _ _).perm b = _
    rw [w128_perm, wb_perm m a b f n]

theorem wb_mono (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, Mono m (writeBlocks m a f n)
  | 0 => Mono.refl m
  | n + 1 => Mono.trans (wb_mono m a f n) (mono_write128 _ _ _)

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]

theorem lazy_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.isLazyFree a = m.isLazyFree a := by simp only [Memory.isLazyFree, h]

theorem wb_in (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, 16 * n ≤ 2 ^ 64 → ∀ i j, i < n → j < 16 →
      (writeBlocks m a f n).read8 (a + BitVec.ofNat 64 (16 * i + j)) = (f i).extractLsb' (8 * j) 8 ∧
      (writeBlocks m a f n).isLazyFree (a + BitVec.ofNat 64 (16 * i + j)) = false
  | 0, _, _, _, hi', _ => by omega
  | n + 1, hn, i, j, hi', hj => by
    show (Memory.write128 _ _ _).read8 _ = _ ∧ (Memory.write128 _ _ _).isLazyFree _ = false
    by_cases h : i = n
    · subst h
      have := w128_in (writeBlocks m a f i) (a + BitVec.ofNat 64 (16 * i)) (f i) j hj
      rwa [add_add_ofNat] at this
    · have c : (Memory.write128 (writeBlocks m a f n) (a + BitVec.ofNat 64 (16 * n)) (f n)).cells
          (a + BitVec.ofNat 64 (16 * i + j)) =
          (writeBlocks m a f n).cells (a + BitVec.ofNat 64 (16 * i + j)) := by
        refine w128_cells _ _ _ _ fun t ht => ?_
        rw [add_add_ofNat]
        exact off_ne a (by omega) (by omega) (by omega)
      rw [read8_cells c, lazy_cells c]
      exact wb_in m a f n (by omega) i j (by omega) hj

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
  rw [read128_congr (m := m) (fun j hj => by rw [add_add_ofNat]; exact hc j hj)]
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

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Wok
/-! # Stores keep the anonymous bit and never set `lazyFree`

`WOk m0 m`: every byte has the same `isAnon` bit in `m` as in `m0`, and a byte lazy-free in `m` was
lazy-free in `m0`.  Every store (`write8` and the wider ones built from it) preserves this, so it
holds between the entry memory and any memory reached by stores only. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw

theorem WOk.refl (m : Memory) : WOk m m := ⟨fun _ => rfl, fun _ h => h⟩

theorem WOk.trans {a b c : Memory} (h : WOk a b) (k : WOk b c) : WOk a c :=
  ⟨fun x => (k.anon x).trans (h.anon x), fun x y => h.lazy x (k.lazy x y)⟩

theorem wok_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : WOk m (m.write8 x v) := by
  refine ⟨fun a => Memory.isAnon_write8' m x a v, fun a h => ?_⟩
  by_cases e : a = x
  · subst e; rw [Memory.isLazyFree_write8_same'] at h; cases h
  · rwa [Memory.isLazyFree_write8_ne' _ _ e] at h

theorem wok_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : WOk m (m.write64 x v) := by
  unfold Memory.write64
  dsimp only
  exact ((((((((wok_write8 _ _ _).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _))

theorem wok_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : WOk m (m.write128 x v) := by
  unfold Memory.write128
  dsimp only
  exact (wok_write64 _ _ _).trans (wok_write64 _ _ _)

theorem wok_writeBlocks (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, WOk m (writeBlocks m a f n)
  | 0 => WOk.refl m
  | n + 1 => (wok_writeBlocks m a f n).trans (wok_write128 _ _ _)

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Loop
/-! # The main loop of the 256-bit encrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The input blocks from `k` on are still those of the message. -/
theorem in_block (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k) (j : Nat)
    (hk : k ≤ j) (hj : j < g.N) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j))) = (g.x.drop (16 * j)).take 16 := by
  have hb := L.bound
  refine leBytes_read128 L.inR (16 * j) (by rw [L.xLen]; omega) fun t ht => ?_
  refine M.frame _ fun i hi' e => ?_
  have := L.sep (16 * j + t) i (by omega) (by omega) e
  omega

end

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sLoad : Slice 49416 wLoad := by unfold Slice wLoad; decide +kernel
theorem dLoad : wLoad.map decode = iLoad.map some := by decide +kernel
theorem gLoad : ∀ i ∈ iLoad, Good i := by
  unfold iLoad
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem chainLoad (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 128)
    (hO : Wr s.mem (baseVal s (some 2#5)) 128)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5] s d (runI iLoad s) → d 0#5 = 128 → d 2#5 = 128 → Q (runI iLoad s)) :
    chain Q iLoad s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5] iLoad (fun _ => 0) d acc ∧ (d 0#5 = 128 ∧ d 2#5 = 128) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iLoad
      exact
      (Sim.cons_e256 (one_ldp_post_e256 0x08#5 0x09#5 0x00#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_ldp_post_e256 0x0a#5 0x0b#5 0x00#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_ldp_post_e256 0x0c#5 0x0d#5 0x00#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_ldp_post_e256 0x0e#5 0x0f#5 0x00#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_stp_post_e256 0x08#5 0x09#5 0x02#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_stp_post_e256 0x0a#5 0x0b#5 0x02#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_stp_post_e256 0x0c#5 0x0d#5 0x02#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons_e256 (one_stp_post_e256 0x0e#5 0x0f#5 0x02#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      Sim.nil_e256 _ _)))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm_e256 (by decide) | exact hO.perm_e256 (by decide)
  exact sim_chain_e256 _ _ _ _ s hsim hperm (rel_self_e256 _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachLoad {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 49416) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 128)
    (hO : Wr s.mem (baseVal s (some 2#5)) 128)
    (h : (runI iLoad s).status = .Running →
      (runI iLoad s).pc = pl.base + BitVec.ofNat 64 49524 →
      (P pl ex).CodeLoaded (runI iLoad s).mem → (runI iLoad s).sp = s.sp →
      Mono s.mem (runI iLoad s).mem → Reach cpu (P pl ex) (runI iLoad s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sLoad dLoad gLoad (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainLoad s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_FrontMath
/-! # `Head` (`+0x2c … +0x31c`) and `Load` (`+0x320 … +0x38c`) in mathematical form

`Head`: the first eight counter blocks through thirteen AES rounds and the last `AESE` (`v0`–`v7`),
the last round key 14 in `v28`, `Xi` byte-reversed into `v19`, `v30`/`v31` the counter
and its increment, `x4 = inp + len`, `x5` the end of the last full batch, `x10 = sp + 0x40`.
`Load`: the first eight output blocks (`v8`–`v15`, stored at `x2`), the next five counter blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## Small facts -/

theorem fr_hone_eq : fr_hone = oneTop := by
  unfold fr_hone; decide

theorem fr_mask128 (x : BitVec 64) : x &&& 0xffffffffffffff80#64 = (x >>> 7) <<< 7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

/-- `x5 - x0 = (len - 1) & ~127`, the offset of the last full batch. -/
theorem fr_end_ptr (N : Nat) (h1 : 1 ≤ N) (h2 : 16 * N ≤ 2 ^ 36) :
    (BitVec.ofNat 64 (16 * N) - ((0x001#12).zeroExtend 64)) &&& 0xffffffffffffff80#64 =
      BitVec.ofNat 64 (128 * ((N - 1) / 8)) := by
  have e : BitVec.ofNat 64 (16 * N) - ((0x001#12).zeroExtend 64) =
      BitVec.ofNat 64 (16 * N - 1) := by
    rw [show ((0x001#12).zeroExtend 64) = BitVec.ofNat 64 1 by decide]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, fr_mask128]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

/-! ## `Head` -/

/-! ## `Load` -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_FrontMem
/-! # Memory and invariant pieces for `front_run`

`fr_memAt_zero` (nothing written yet), `fr_memAt_write` (eight blocks stored after `k`: the memory part
of `body_step`, stated for any block values), `fr_acc_zero` (`v19` before any block). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

theorem fr_memAt_zero : MemAt g m0 m0 0 :=
  ⟨fun _ _ => rfl, Mono.refl _, fun _ => rfl, fun j hj => absurd hj (by simp), WOk.refl _⟩

/-- Eight output blocks `f 0 … f 7` stored at block `k` of the output. -/
theorem fr_memAt_write (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k)
    (hk : k + 8 ≤ g.N) (f : Nat → BitVec 128)
    (hf : ∀ i, i < 8 → leBytes 16 (f i) = (g.y.drop (16 * (k + i))).take 16) :
    MemAt g m0 (writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f 8) (k + 8) := by
  have hb := L.bound
  generalize hw : writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f 8 = m'
  have keep : ∀ a, (∀ t, t < 128 → a ≠ g.out + BitVec.ofNat 64 (16 * k + t)) →
      m'.cells a = m.cells a := by
    intro a ha
    rw [← hw]
    exact wb_cells _ _ _ _ 8 fun t ht => by rw [add_add_ofNat]; exact ha t ht
  have perm' : ∀ a, m'.perm a = m0.perm a := by
    intro a; rw [← hw, wb_perm]; exact M.perm a
  refine ⟨fun a ha => ?_, Mono.trans M.mono (hw ▸ wb_mono _ _ _ 8), perm', fun j hj => ?_,
    by rw [← hw]; exact M.wok.trans (wok_writeBlocks _ _ _ 8)⟩
  · rw [keep a fun t ht => ha _ (by omega)]
    exact M.frame a fun j hj => ha j (by omega)
  · have hy := y_length_e256 L
    have hjl : j < 16 * (k + 8) := by rw [List.length_take] at hj; omega
    have hr : (m'.perm (g.out + BitVec.ofNat 64 j)).r = true := by
      rw [perm']; exact L.outR j (by omega)
    rw [List.getElem_take]
    by_cases h : j < 16 * k
    · have c : m'.cells (g.out + BitVec.ofNat 64 j) = m.cells (g.out + BitVec.ofNat 64 j) :=
        keep _ fun t ht => off_ne _ (by omega) (by omega) (by omega)
      have old := M.written j (by rw [List.length_take]; omega)
      rw [List.getElem_take] at old
      exact ⟨(read8_cells c).trans old.1, hr, (lazy_cells c).trans old.2.2⟩
    · obtain ⟨i, t, hi', ht, rfl⟩ : ∃ i t, i < 8 ∧ t < 16 ∧ j = 16 * k + (16 * i + t) :=
        ⟨(j - 16 * k) / 16, (j - 16 * k) % 16, by omega, by omega, by omega⟩
      have w := wb_in m (g.out + BitVec.ofNat 64 (16 * k)) f 8 (by omega) i t hi' ht
      rw [add_add_ofNat, hw] at w
      refine ⟨?_, hr, w.2⟩
      rw [w.1]
      have := congrArg (fun l => l[t]?) (hf i hi')
      simp only [leBytes, List.getElem?_map, List.getElem?_range ht, Option.map_some,
        List.getElem?_take_of_lt ht, List.getElem?_drop] at this
      rw [show 16 * (k + i) + t = 16 * k + (16 * i + t) by omega,
        List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this

/-- `MemAt` does not depend on `g.r0`. -/
theorem fr_memAt_r0 {m : Memory} {k : Nat} (R : BitVec 5 → BitVec 64) (M : MemAt g m0 m k) :
    MemAt { g with r0 := R } m0 m k :=
  ⟨M.frame, M.mono, M.perm, M.written, M.wok⟩

end

theorem fr_spAligned_of {t u : State} (h : t.sp = u.sp) (hu : u.spAligned = true) :
    t.spAligned = true := by
  unfold State.spAligned at *; rw [h]; exact hu

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Front
/-! # Front `+0x2c` to the loop (`+0x390`), the prepretail (`+0x7f8`) or the tail (`+0xbe0`)

`Head` (`+0x2c … +0x31c`), `b.ge` at `+0x31c` (taken iff `N ≤ 8`, i.e. `B = 0`), `Load`
(`+0x320 … +0x38c`), `b.ge` at `+0x38c` (taken iff `B = 1`).  The register file `g.r0` of the
conclusion is the one at the target; between `+0x2c` and there only `x0`, `x2`, `x4`, `x5`, `x10`
and `x15` change. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}


/-- The tail entry `+0xbe0` straight after `Head` (`N ≤ 8`). -/
theorem tailIn_front (s1 : State) (hrun1 : s1.status = .Running) (hCL1 : (P pl ex).CodeLoaded s1.mem)
    (hsp1 : s1.sp = g.sp0) (al1 : s1.spAligned = true)
    (e0 : s1.regs.regs 0#5 = g.inp) (e2 : s1.regs.regs 2#5 = g.out)
    (hx : ∀ r, r ≠ 0#5 → r ≠ 2#5 → s1.regs.regs r = g.r0 r)
    (e19 : s1.vregs.regs 19#5 = g.acc 0)
    (ks : ∀ j, j < 8 → ∀ p : BitVec 128, j < g.N →
      leBytes 16 (p ^^^ (s1.vregs.regs (BitVec.ofNat 5 j) ^^^ m0.read128 (g.keyP + BitVec.ofNat 64 224))) =
        gctr g.key (incN j (blockOfBytes g.ivb)) (leBytes 16 p))
    (v28 : s1.vregs.regs 28#5 = m0.read128 (g.keyP + BitVec.ofNat 64 224))
    (v30 : s1.vregs.regs 30#5 = rawCtr g.c0 8) (v31 : s1.vregs.regs 31#5 = oneTop)
    (hm1 : s1.mem = m0) :
    TailIn pl ex g m0 0 { s1 with pc := pl.base + BitVec.ofNat 64 52184 } := by
  refine
    { pc := ?pc, run := ?run, code := ?code, al := ?al, sp := ?sp
      x0 := ?x0, x2 := ?x2, xother := ?xo
      v19 := ?v19, keystream := ?ks, v28 := ?v28, v30 := ?v30, v31 := ?v31
      mem := ?mem }
  case pc => rfl
  case run => exact hrun1
  case code => exact hCL1
  case al => exact fr_spAligned_of (u := s1) rfl al1
  case sp => exact hsp1
  case xo => exact hx
  case v19 => exact e19
  case v28 => exact v28
  case v30 => exact v30
  case v31 => exact v31
  case mem => rw [show ({ s1 with pc := pl.base + BitVec.ofNat 64 52184 } : State).mem = s1.mem from rfl, hm1]; exact fr_memAt_zero
  case x0 =>
    show s1.regs.regs 0#5 = _
    rw [e0, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  case x2 =>
    show s1.regs.regs 2#5 = _
    rw [e2, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  case ks =>
    intro j hj p hjN
    rw [Nat.zero_add] at hjN ⊢
    exact ks j hj p hjN

/-- **Front** `+0x2c` to the loop, the prepretail, or the tail.  `g.r0` is existential (the
registers at the loop); `g.sp0` is the `sp` after the prologue. -/
theorem front_run_e256_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    (hN : 1 ≤ g.N) (hc0 : g.c0 = m0.read128 ivP) (hivR : Rd m0 ivP 16) (hxiR : Rd m0 g.xiP 16)
    (hxi : Readable m0 g.xiP g.xi) (hxiL : g.xi.length = 16) (s : State)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)) (hrun : s.status = .Running)
    (hCL : (P pl ex).CodeLoaded s.mem) (hal : s.spAligned = true) (hmem : s.mem = m0)
    (hsp : s.sp = g.sp0) (hcP : g.cP = g.sp0 + 64#64)
    (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h2 : s.regs.regs 2#5 = g.out) (h3 : s.regs.regs 3#5 = g.xiP)
    (h8 : s.regs.regs 8#5 = g.keyP) (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N))
    (h16 : s.regs.regs 16#5 = ivP)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => ∃ r0 : BitVec 5 → BitVec 64,
      REnv { g with r0 := r0 } ivP s.regs.regs ∧
      ((g.N ≤ 8 ∧ TailIn pl ex { g with r0 := r0 } m0 0 t) ∨
       (9 ≤ g.N ∧ ((2 ≤ g.B ∧ At pl ex { g with r0 := r0 } m0 1176 8 t) ∨
         (g.B = 1 ∧ At pl ex { g with r0 := r0 } m0 2568 8 t))))) := by
  have hb := L.bound
  have hsg := L.hsigned
  have hxl := L.xLen
  have hBN : 8 * g.B + 1 ≤ g.N := by unfold LG.B; omega
  -- static facts about `Head`, over the entry state
  have K : KeysOk g.key (rk s) := by
    intro j hj
    show leBytes 16 (s.mem.read128 (s.regs.regs 8#5 + BitVec.ofNat 64 (16 * j))) = _
    rw [hmem, h8]; exact L.keys j hj
  have K14 : m0.read128 (g.keyP + BitVec.ofNat 64 224) = rk s 14 := by
    show _ = s.mem.read128 (s.regs.regs 8#5 + BitVec.ofNat 64 (16 * 14))
    rw [hmem, h8]
  obtain ⟨hN', ks⟩ := head_aes_e256 (g := g) s (by rw [hmem, h16]; exact hc0)
  have blk : ∀ j, j < 8 → ∀ p : BitVec 128, j < g.N →
      leBytes 16 (p ^^^ ((runI iHead s).vregs.regs (BitVec.ofNat 5 j) ^^^ rk s 14)) =
        gctr g.key (incN j (blockOfBytes g.ivb)) (leBytes 16 p) := by
    intro j hj p _
    rw [ks j hj, aes14_gctr_e256 g.key L.keyLen (rk s) K, L.c0_iv]
  obtain ⟨v19, v28, v30, v31, hm1⟩ := head_misc_e256 s
  have e19 : (runI iHead s).vregs.regs 19#5 = g.acc 0 := by
    rw [v19, hmem, h3]; exact fr_xi_block_e256 hxi hxiL
  obtain ⟨-, x5, -, hf1⟩ := head_regs_e256 s
  have hx1 := head_x_e256 s
  have e0 : (runI iHead s).regs.regs 0#5 = g.inp :=
    (hx1 _ (by decide) (by decide) (by decide) (by decide)).trans h0
  have e2 : (runI iHead s).regs.regs 2#5 = g.out :=
    (hx1 _ (by decide) (by decide) (by decide) (by decide)).trans h2
  have e5 : (runI iHead s).regs.regs 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B) := by
    rw [x5, h0, h9, fr_end_ptr g.N hN hb, BitVec.add_comm]; rfl
  have endp := fr_end_ptr g.N hN hb
  rw [h0, h9, endp, BitVec.add_comm (BitVec.ofNat 64 _) g.inp] at hf1
  have RE := renv_of_e256 (ivP := ivP) L hN s hsp hcP h0 h1 h3 h8 h9 h16
  -- run `Head`
  refine reachHead_e256 hP s _ hrun hCL (hpc.trans rfl) hal ?_ ?_ ?_
    (fun hrun1 hpc1 hCL1 hsp1 _ => ?_)
  · show Rd s.mem (s.regs.regs 16#5) 16
    rw [h16, hmem]; exact hivR
  · show Rd s.mem (s.regs.regs 8#5) 240
    rw [h8, hmem]; exact L.keyR
  · show Rd s.mem (s.regs.regs 3#5) 16
    rw [h3, hmem]; exact hxiR
  rw [hmem] at hm1
  generalize runI iHead s = s1 at hrun1 hpc1 hCL1 hsp1 blk v28 v30 v31 hm1 e19 hf1 e0 e2 e5 RE ks ⊢
  have al1 : s1.spAligned = true := fr_spAligned_of hsp1 hal
  have hi : (g.inp + BitVec.ofNat 64 (128 * g.B)).toInt = g.inp.toInt + 128 * g.B :=
    toInt_off _ _ (by omega)
  -- the branch at `+0x31c`
  refine br_31c hP s1 _ hrun1 hCL1 hpc1 g.inp (g.inp + BitVec.ofNat 64 (128 * g.B)) hf1 ?_
  by_cases hB0 : g.B = 0
  · -- `N ≤ 8`: the tail
    rw [if_pos (by rw [hi]; omega)]
    refine Reach.done ⟨s1.regs.regs, RE _ fun _ _ _ => rfl, Or.inl ⟨by unfold LG.B at hB0; omega,
      tailIn_front (g := { g with r0 := s1.regs.regs }) s1 hrun1 hCL1 (hsp1.trans hsp) al1 e0 e2
        (fun _ _ _ => rfl) e19 (fun j hj p hjN => by rw [K14]; exact blk j hj p hjN)
        (by rw [v28]; exact K14.symm) (by rw [v30, hN']) (by rw [v31, fr_hone_eq]) hm1⟩⟩
  rw [if_neg (by rw [hi]; omega)]
  have hN9 : 9 ≤ g.N := by unfold LG.B at hB0; omega
  -- run `Load`
  have r2 : ∀ r, ({ s1 with pc := pl.base + BitVec.ofNat 64 49416 } : State).regs.regs r =
    s1.regs.regs r := fun _ => rfl
  refine reachLoad hP ({ s1 with pc := pl.base + BitVec.ofNat 64 49416 } : State) _ hrun1 hCL1 rfl
    (fr_spAligned_of (u := s1) rfl al1) ?_ ?_
    (fun hrun3 hpc3 hCL3 hsp3 _ => ?_)
  · show Rd s1.mem (s1.regs.regs 0#5) 128
    intro a len hl
    rw [hm1, e0]
    exact canRead_slice L.inR a len (by rw [hxl]; omega)
  · show Wr s1.mem (s1.regs.regs 2#5) 128
    intro a len hl
    rw [hm1, e2]
    exact L.outW a len (by omega)
  generalize hs2 : ({ s1 with pc := pl.base + BitVec.ofNat 64 49416 } : State) = s2
    at hrun3 hpc3 hCL3 hsp3 r2 ⊢
  have v2 : s2.vregs = s1.vregs := by rw [← hs2]
  have m2 : s2.mem = m0 := by rw [← hs2]; exact hm1
  have sp2 : s2.sp = g.sp0 := by rw [← hs2]; exact hsp1.trans hsp
  have al2 : s2.spAligned = true := by rw [← hs2]; exact fr_spAligned_of (u := s1) rfl al1
  -- the results of `Load`
  have lc := load_ct_e256 s2
  have lr := load_ctr_e256 s2
  have lp := load_ptrs_e256 s2
  have lx := load_x_e256 s2
  have lm := load_mem_e256 s2
  simp only at lc lr lp
  have f8 : ∀ i, i < 8 → leBytes 16 (lct s2 i) = (g.y.drop (16 * (0 + i))).take 16 := by
    intro i hi'
    have hin : leBytes 16 (pt s2 i) = (g.x.drop (16 * i)).take 16 := by
      unfold pt
      rw [m2, r2, e0]
      exact in_block L fr_memAt_zero i (by omega) (by omega)
    unfold lct
    rw [v2, BitVec.xor_assoc, v28, ← K14, K14, blk i hi' _ (by omega), hin,
      ← y_block_e256 L i (by omega), Nat.zero_add]
  have mem3 : MemAt g m0 (runI iLoad s2).mem 8 := by
    have W := fr_memAt_write (k := 0) L (fr_memAt_zero (g := g) (m0 := m0)) (by omega) (lct s2) f8
    rw [Nat.mul_zero, show g.out + BitVec.ofNat 64 0 = g.out from BitVec.add_zero _] at W
    rw [lm, m2, r2, e2]
    exact W
  have c30 : s2.vregs.regs 30#5 = rawCtr g.c0 8 := by rw [v2, v30, hN']
  have c31 : s2.vregs.regs 31#5 = oneTop := by rw [v2, v31, fr_hone_eq]
  have cN := ctrN_raw s2 g.c0 8 c30 c31
  have hf3 := lp.2.2
  rw [r2, r2, e0, e5] at hf3
  have e03 : (runI iLoad s2).regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * 8) := by
    rw [lp.1, r2, e0]
  have e23 : (runI iLoad s2).regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * 8) := by
    rw [lp.2.1, r2, e2]
  have hx3 : ∀ r, r ≠ 0#5 → r ≠ 2#5 → (runI iLoad s2).regs.regs r = s1.regs.regs r :=
    fun r a b => (lx r a b).trans (r2 r)
  generalize runI iLoad s2 = s3 at hrun3 hpc3 hCL3 hsp3 lc lr hf3 mem3 e03 e23 hx3 ⊢
  have sp3 : s3.sp = g.sp0 := hsp3.trans sp2
  have al3 : s3.spAligned = true := fr_spAligned_of hsp3 al2
  have RE3 := RE s3.regs.regs fun r a b => hx3 r a b
  -- the invariant at the target
  have mkAt : ∀ (off : Nat) (t : State), t.pc = pl.base + BitVec.ofNat 64 (fnOff + off) →
      t.regs = s3.regs → t.vregs = s3.vregs → t.mem = s3.mem → t.sp = s3.sp →
      t.status = s3.status → At pl ex { g with r0 := s3.regs.regs } m0 off 8 t := by
    intro off t tpc treg tv tm tsp tst
    refine
      { pc := tpc, run := tst.trans hrun3, code := tm ▸ hCL3, al := fr_spAligned_of tsp al3
        sp := tsp.trans sp3, x0 := by rw [treg]; exact e03, x2 := by rw [treg]; exact e23
        xother := fun r _ _ => by rw [treg], x3 := RE3.r3, x5 := RE3.r5, x8 := RE3.r8
        x10 := RE3.r10, ge8 := by omega, ctr := ?_, v30 := ?_, v31 := ?_, ct := ?_
        v19 := ?_, mem := by rw [tm]; exact fr_memAt_r0 _ mem3 }
    · intro j hj
      rw [tv]
      have c : ∀ n, ctr s2 n = ctrBlk g.c0 (8 + n) := fun n => by
        rw [AesGcmAllKenc256.ctr, cN]; rfl
      obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      · exact lr.1.trans (c 0)
      · exact lr.2.1.trans (c 1)
      · exact lr.2.2.1.trans (c 2)
      · exact lr.2.2.2.1.trans (c 3)
      · exact lr.2.2.2.2.1.trans (c 4)
    · rw [tv, lr.2.2.2.2.2.1, cN]
    · rw [tv, lr.2.2.2.2.2.2.1, c31]
    · intro j hj
      have h : s3.vregs.regs (BitVec.ofNat 5 (8 + j)) = lct s2 j := by
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
          j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        · exact lc.1
        · exact lc.2.1
        · exact lc.2.2.1
        · exact lc.2.2.2.1
        · exact lc.2.2.2.2.1
        · exact lc.2.2.2.2.2.1
        · exact lc.2.2.2.2.2.2.1
        · exact lc.2.2.2.2.2.2.2
      rw [tv, h, f8 j hj, show 8 - 8 + j = 0 + j by omega]
      rfl
    · rw [tv, lr.2.2.2.2.2.2.2.1, v2]; exact e19
  -- the branch at `+0x38c`
  have hi1 : (g.inp + BitVec.ofNat 64 128).toInt = g.inp.toInt + 128 := toInt_off _ _ (by omega)
  refine br_38c_e256 hP s3 _ hrun3 hCL3 hpc3 (g.inp + BitVec.ofNat 64 128)
    (g.inp + BitVec.ofNat 64 (128 * g.B)) hf3 ?_
  by_cases hB1 : g.B = 1
  · rw [if_pos (by rw [hi, hi1]; omega)]
    exact Reach.done ⟨s3.regs.regs, RE3, Or.inr ⟨hN9, Or.inr ⟨hB1,
      mkAt 2568 _ rfl rfl rfl rfl rfl rfl⟩⟩⟩
  · rw [if_neg (by rw [hi, hi1]; omega)]
    exact Reach.done ⟨s3.regs.regs, RE3, Or.inr ⟨hN9, Or.inl ⟨by omega,
      mkAt 1176 _ rfl rfl rfl rfl rfl rfl⟩⟩⟩

end

end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.front_run_e256_oai := @AesGcmAllKenc256.front_run_e256_oai
