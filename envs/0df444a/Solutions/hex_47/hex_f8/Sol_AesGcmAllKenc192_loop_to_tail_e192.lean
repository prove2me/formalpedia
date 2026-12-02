-- Prove2me | solution 1 for AesGcmAllKenc192.loop_to_tail_e192
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:26:14.621263+00:00
-- url     : https://prove2.me/submissions/d271e1ce-9c22-459e-adbe-0df0372bbf4a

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
import Definitions.hex_02.hex_ee.Def_Kd192B000
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_1b.hex_bb.Thm_AesGcmAllKenc192_aes12_gctr_e192
import Theorems.hex_aa.hex_57.Thm_AesGcmAllKenc192_after_loop_e192
import Theorems.hex_65.hex_45.Thm_AesGcmAllKenc192_chainBodyT_e192
import Theorems.hex_58.hex_2e.Thm_AesGcmAllKenc192_seg_ghash_e192
import Theorems.hex_a3.hex_7b.Thm_AesGcmAllKenc192_y_block_e192

section
-- module Solutions.AesGcmKencD192.AllFw_Pieces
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
-- module Solutions.AesGcmKencD192.AllFw_Mem64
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
-- module Solutions.AesGcmKencD192.AllFw_MkS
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
-- module Solutions.AesGcmKencD192.AllFw_Exec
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

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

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

/-- The loop rule with an exit: from `I n` with no iterations left, `Q` is reached; each
iteration decreases `n` (by any positive amount). -/
theorem Reach.loop_wf {cpu : V2.Cpu} {p : Program} {Q : State → Prop} (I : Nat → State → Prop)
    (h : ∀ n s, I n s → (∀ m s', m < n → I m s' → Reach cpu p s' Q) → Reach cpu p s Q) :
    ∀ n s, I n s → Reach cpu p s Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact fun s hs => h n s hs fun m s' hm hs' => ih m hm s' hs'

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD192.AllFw_Int
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD192.AllFw_Mem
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
-- module Solutions.AesGcmKencD192.AllFw_Program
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
-- module Solutions.AesGcmKencD192.AllFw_Vec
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

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmAllKenc192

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

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_BodyChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sBody : Slice 40772 wBody := by unfold Slice wBody; decide +kernel
theorem dBody : wBody.map decode = iBody.map some := by decide +kernel
theorem gBody : ∀ i ∈ iBody, Good i := by
  unfold iBody
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmAllKenc192

open Arm64 AesGcmAllFw

theorem pmull_eq (a b : BitVec 128) : pmull a b = pm (lo a) (lo b) := by
  simp only [pmull, evalPmull, trunc64_eq_lo, pm]; rfl
theorem pmull2_eq (a b : BitVec 128) : pmull2 a b = pm (hi a) (hi b) := by
  simp only [pmull2, evalPmull, pm, hi]; rfl
theorem ext8_lohi (n m : BitVec 128) : ext8 n m = lo m ++ hi n := ext8_eq m n
theorem trn_acc (a b : BitVec 128) (s t : Nat) (hs : s = 0 ∨ s = 64) (ht : t = 0 ∨ t = 64) :
    (0#128 ||| (((a >>> s) &&& ((1#128 <<< 64) - 1#128)) <<< 0)) |||
      (((b >>> t) &&& ((1#128 <<< 64) - 1#128)) <<< 64) = b.extractLsb' t 64 ++ a.extractLsb' s 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [show ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) by decide]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_zero]
  by_cases h : i < 64
  · simp [h, hi']
  · simp [h, hi', show i - 64 < 64 by omega, show i - 64 < 128 by omega]
theorem trn0_eq (n m : BitVec 128) : trn 0 n m = lo m ++ lo n := by
  have h := trn_acc n m 0 0 (.inl rfl) (.inl rfl)
  simpa [trn, getSimdLane, lo, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size] using h
theorem trn1_eq (n m : BitVec 128) : trn 1 n m = hi m ++ hi n := by
  have h := trn_acc n m 64 64 (.inr rfl) (.inr rfl)
  simpa [trn, getSimdLane, hi, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size] using h

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Sym
/-! # A symbolic executor for straight-line segments

`run` interprets a list of instructions on expressions (`E`, `A`, `M`) for the registers and the
memory; `sound` says the expressions denote what `runI` computes from the entry state.  Equations
`(run is init).map … = some …` are closed, so `decide +kernel` checks them without any
unification of machine states. -/

set_option autoImplicit false

namespace AesGcmAllKenc192

open Arm64 AesGcmAllFw

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) : Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmAllFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmAllFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstep at hs
  split at hs
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl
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
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    have e : eff (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0) s =
        execInstWithSvc id (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
          (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
      rw [AesGcmAllFw.mkS_self]; rfl
    rw [e, AesGcmAllFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_BodyRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Body`
(function offsets 0x414 to 0x8fc) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192.BodySeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc192

theorem sym_ok : (run iBody init).isSome = true := by decide +kernel

theorem agree (s : State) : Agree s (runI iBody s) sym := by
  refine run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : run iBody init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.or (.rev32 (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5))) (.rev32 (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)))) := by decide +kernel
theorem out_v0 (s : State) : (runI iBody s).vregs.regs 0#5 =
    ((rev32s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5))) ||| (rev32s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)))) := by
  rw [(agree s).v, sym_v0]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v1 : sym.v 1#5 = (.or (.rev32 (.add4s (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5))) (.rev32 (.add4s (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)))) := by decide +kernel
theorem out_v1 (s : State) : (runI iBody s).vregs.regs 1#5 =
    ((rev32s (add4s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5))) ||| (rev32s (add4s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)))) := by
  rw [(agree s).v, sym_v1]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v2 : sym.v 2#5 = (.or (.rev32 (.add4s (.add4s (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5))) (.rev32 (.add4s (.add4s (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)))) := by decide +kernel
theorem out_v2 (s : State) : (runI iBody s).vregs.regs 2#5 =
    ((rev32s (add4s (add4s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5))) ||| (rev32s (add4s (add4s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)))) := by
  rw [(agree s).v, sym_v2]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v3 : sym.v 3#5 = (.or (.rev32 (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5))) (.rev32 (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)))) := by decide +kernel
theorem out_v3 (s : State) : (runI iBody s).vregs.regs 3#5 =
    ((rev32s (add4s (add4s (add4s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5))) ||| (rev32s (add4s (add4s (add4s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)))) := by
  rw [(agree s).v, sym_v3]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v4 : sym.v 4#5 = (.rev32 (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5))) := by decide +kernel
theorem out_v4 (s : State) : (runI iBody s).vregs.regs 4#5 =
    (rev32s (add4s (add4s (add4s (add4s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5))) := by
  rw [(agree s).v, sym_v4]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v8 : sym.v 8#5 = (.xor3 (.q .init (.reg 0#5)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 0#5)))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64))) := by decide +kernel
theorem out_v8 (s : State) : (runI iBody s).vregs.regs 8#5 =
    ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 0#5))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64))) := by
  rw [(agree s).v, sym_v8]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v9 : sym.v 9#5 = (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 1#5)))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64))) := by decide +kernel
theorem out_v9 (s : State) : (runI iBody s).vregs.regs 9#5 =
    ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 1#5))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64))) := by
  rw [(agree s).v, sym_v9]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v10 : sym.v 10#5 = (.xor3 (.q .init (.add (.reg 0#5) 0x0000000000000020#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 2#5)))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64))) := by decide +kernel
theorem out_v10 (s : State) : (runI iBody s).vregs.regs 10#5 =
    ((Memory.read128 s.mem ((s.regs.regs 0#5) + 0x0000000000000020#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 2#5))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64))) := by
  rw [(agree s).v, sym_v10]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v11 : sym.v 11#5 = (.xor3 (.q .init (.add (.add (.reg 0#5) 0x0000000000000020#64) 16#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 3#5)))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64))) := by decide +kernel
theorem out_v11 (s : State) : (runI iBody s).vregs.regs 11#5 =
    ((Memory.read128 s.mem (((s.regs.regs 0#5) + 0x0000000000000020#64) + 16#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 3#5))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64))) := by
  rw [(agree s).v, sym_v11]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v12 : sym.v 12#5 = (.xor3 (.q .init (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 4#5)))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64))) := by decide +kernel
theorem out_v12 (s : State) : (runI iBody s).vregs.regs 12#5 =
    ((Memory.read128 s.mem (((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 4#5))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64))) := by
  rw [(agree s).v, sym_v12]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v13 : sym.v 13#5 = (.xor3 (.q .init (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 16#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.v 30#5))))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64))) := by decide +kernel
theorem out_v13 (s : State) : (runI iBody s).vregs.regs 13#5 =
    ((Memory.read128 s.mem ((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (s.vregs.regs 30#5)))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64))) := by
  rw [(agree s).v, sym_v13]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v14 : sym.v 14#5 = (.xor3 (.q .init (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.v 30#5) (.v 31#5)))))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64))) := by decide +kernel
theorem out_v14 (s : State) : (runI iBody s).vregs.regs 14#5 =
    ((Memory.read128 s.mem ((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5))))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64))) := by
  rw [(agree s).v, sym_v14]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v15 : sym.v 15#5 = (.xor3 (.q .init (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 16#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)))))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64))) := by decide +kernel
theorem out_v15 (s : State) : (runI iBody s).vregs.regs 15#5 =
    ((Memory.read128 s.mem (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5))))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64))) := by
  rw [(agree s).v, sym_v15]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v19 : sym.v 19#5 = (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64)))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64)))) (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64)))))) := by decide +kernel
theorem out_v19 (s : State) : (runI iBody s).vregs.regs 19#5 =
    ((((((pmull ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (pmull (((((((pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (ext8 (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((((pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (ext8 (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) (((((((pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (ext8 (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))))) := by
  rw [(agree s).v, sym_v19]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v30 : sym.v 30#5 = (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) := by decide +kernel
theorem out_v30 (s : State) : (runI iBody s).vregs.regs 30#5 =
    (add4s (add4s (add4s (add4s (add4s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) := by
  rw [(agree s).v, sym_v30]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iBody s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [E.den, A.den, M.den, rnd]

theorem sym_x0 : sym.x 0#5 = (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) := by
  have h : ∀ a b : A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iBody s).regs.regs 0#5 =
    (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) := by
  rw [(agree s).x, sym_x0]; simp only [A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.add (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) := by
  have h : ∀ a b : A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iBody s).regs.regs 2#5 =
    (((((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) := by
  rw [(agree s).x, sym_x2]; simp only [A.den]

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iBody s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [A.den]

theorem sym_x5 : sym.x 5#5 = (.reg 5#5) := by
  have h : ∀ a b : A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x5 (s : State) : (runI iBody s).regs.regs 5#5 =
    (s.regs.regs 5#5) := by
  rw [(agree s).x, sym_x5]; simp only [A.den]

theorem sym_x8 : sym.x 8#5 = (.reg 8#5) := by
  have h : ∀ a b : A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x8 (s : State) : (runI iBody s).regs.regs 8#5 =
    (s.regs.regs 8#5) := by
  rw [(agree s).x, sym_x8]; simp only [A.den]

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iBody s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [A.den]

theorem sym_m : sym.m = (.w128 (.w128 (.w128 (.w128 (.w128 (.w128 (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 0#5)))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 1#5)))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)))) (.add (.reg 2#5) 0x0000000000000020#64) (.xor3 (.q .init (.add (.reg 0#5) 0x0000000000000020#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 2#5)))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)))) (.add (.add (.reg 2#5) 0x0000000000000020#64) 16#64) (.xor3 (.q .init (.add (.add (.reg 0#5) 0x0000000000000020#64) 16#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 3#5)))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)))) (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) (.xor3 (.q .init (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 4#5)))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)))) (.add (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) 16#64) (.xor3 (.q .init (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 16#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.v 30#5))))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)))) (.add (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) (.xor3 (.q .init (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.v 30#5) (.v 31#5)))))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)))) (.add (.add (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 16#64) (.xor3 (.q .init (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 16#64)) (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)))))))))))))))))))))))))) (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)))) := by decide +kernel
theorem out_mem (s : State) : (runI iBody s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 0#5))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 1#5))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)))) ((s.regs.regs 2#5) + 0x0000000000000020#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 0x0000000000000020#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 2#5))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)))) (((s.regs.regs 2#5) + 0x0000000000000020#64) + 16#64) ((Memory.read128 s.mem (((s.regs.regs 0#5) + 0x0000000000000020#64) + 16#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 3#5))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)))) (((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) ((Memory.read128 s.mem (((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 4#5))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)))) ((((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64) ((Memory.read128 s.mem ((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (s.vregs.regs 30#5)))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)))) ((((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) ((Memory.read128 s.mem ((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5))))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)))) (((((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64) ((Memory.read128 s.mem (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64)) ^^^ (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5))))))))))))))) ^^^ (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)))) := by
  rw [(agree s).m, sym_m]; simp only [E.den, A.den, M.den, rnd]

theorem sym_f : sym.f = some ((.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64), (.reg 5#5)) := by decide +kernel
theorem out_flags (s : State) : (runI iBody s).pstate =
    (AddWithCarry64 (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) (~~~(s.regs.regs 5#5)) true).2 := by
  rw [(agree s).f, sym_f]; simp only [flagsDen, A.den]

end AesGcmAllKenc192.BodySeg
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_BodyMath
/-! # The main loop body of the 192-bit encrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmAllKencMath.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc192

open Arm64 AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open BodySeg in
theorem body_ct (s : State) :
    let s' := runI iBody s
    s'.vregs.regs 8#5 = ct s 0 ∧ s'.vregs.regs 9#5 = ct s 1 ∧ s'.vregs.regs 10#5 = ct s 2 ∧
    s'.vregs.regs 11#5 = ct s 3 ∧ s'.vregs.regs 12#5 = ct s 4 ∧ s'.vregs.regs 13#5 = ct s 5 ∧
    s'.vregs.regs 14#5 = ct s 6 ∧ s'.vregs.regs 15#5 = ct s 7 := by
  intro s'
  simp only [s', out_v8, out_v9, out_v10, out_v11, out_v12, out_v13, out_v14, out_v15]
  simp (config := { decide := true }) only [ct, aes12, pt, cb, ctr, ctrN, rk, wst, if_true, if_false,
    ← BitVec.xor_assoc, BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfNat, Nat.reduceMul,
    Nat.reduceSub, BitVec.add_zero, and_self]

open BodySeg in
theorem body_ctr (s : State) :
    let s' := runI iBody s
    s'.vregs.regs 0#5 = ctr s 3 ∧ s'.vregs.regs 1#5 = ctr s 4 ∧ s'.vregs.regs 2#5 = ctr s 5 ∧
    s'.vregs.regs 3#5 = ctr s 6 ∧ s'.vregs.regs 4#5 = ctr s 7 ∧ s'.vregs.regs 30#5 = ctrN s 8 ∧
    s'.vregs.regs 31#5 = s.vregs.regs 31#5 := by
  intro s'
  simp only [s', out_v0, out_v1, out_v2, out_v3, out_v4, out_v30, out_v31, ctr, ctrN, BitVec.or_self,
    and_self]

open BodySeg in
theorem body_ptrs (s : State) :
    let s' := runI iBody s
    s'.regs.regs 0#5 = s.regs.regs 0#5 + 128#64 ∧ s'.regs.regs 2#5 = s.regs.regs 2#5 + 128#64 ∧
    s'.regs.regs 3#5 = s.regs.regs 3#5 ∧ s'.regs.regs 5#5 = s.regs.regs 5#5 ∧
    s'.regs.regs 8#5 = s.regs.regs 8#5 ∧ s'.regs.regs 10#5 = s.regs.regs 10#5 ∧
    s'.pstate = (AddWithCarry64 (s.regs.regs 0#5 + 128#64) (~~~(s.regs.regs 5#5)) true).2 := by
  intro s'
  simp only [s', out_x0, out_x2, out_x3, out_x5, out_x8, out_x10, out_flags, BitVec.add_assoc,
    BitVec.reduceAdd, and_self]

open BodySeg in
theorem body_mem (s : State) :
    (runI iBody s).mem = writeBlocks s.mem (s.regs.regs 2#5) (ct s) 8 := by
  have h := body_ct s
  simp only [out_v8, out_v9, out_v10, out_v11, out_v12, out_v13, out_v14, out_v15] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [out_mem, h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [writeBlocks, BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfNat, Nat.reduceMul,
    BitVec.add_zero]

/-! ## GHASH -/

theorem lo_x (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']
theorem hi_x (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']
theorem app_x (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = ((a ^^^ c) ++ (b ^^^ d) : BitVec 128) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]; split <;> rfl

theorem accL_eq (s : State) : accL (pows s) = kL s := by
  simp only [kL, x0, pows, powOff, blk', blk, List.zipIdx_cons, List.zipIdx_nil, List.map_cons,
    List.map_nil, accL, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, BitVec.reduceOfNat,
    BitVec.xor_zero]
  simp only [swap64, pmull2_eq, ext8_lohi, lo_x, hi_x, lo_append, hi_append, app_x]
  ac_rfl

theorem accH_eq (s : State) : accH (pows s) = kH s := by
  simp only [kH, x0, pows, powOff, blk', blk, List.zipIdx_cons, List.zipIdx_nil, List.map_cons,
    List.map_nil, accH, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, BitVec.reduceOfNat,
    BitVec.xor_zero]
  simp only [swap64, pmull_eq, ext8_lohi, lo_x, hi_x, lo_append, hi_append, app_x]
  ac_rfl

theorem accM_eq (s : State) : accM (mids s) = kM s := by
  simp only [kM, x0, mids, blk', blk, accM, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false,
    BitVec.reduceOfNat, BitVec.xor_zero]
  simp only [swap64, pmull_eq, pmull2_eq, ext8_lohi, trn0_eq, trn1_eq, lo_x, hi_x, lo_append,
    hi_append, app_x]
  ac_rfl

open BodySeg in
theorem body_ghash (s : State) :
    (runI iBody s).vregs.regs 19#5 =
      red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) := by
  rw [out_v19, accL_eq, accH_eq, accM_eq]
  simp only [red8, redc, swap64, ← pmull_eq, ← ext8_lohi]
  simp only [kL, kH, kM, x0, tab, BitVec.reduceOfNat, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero]
  try ac_rfl

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc_KdecCtr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmAllKencMath

open AesGcmDebian Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

theorem chunks16_length (x : List (BitVec 8)) (n : Nat) (hx : x.length = 16 * n) :
    (chunks16 x).length = n := by
  simp [chunks16, hx]; omega

theorem chunks16_append (a b : List (BitVec 8)) (n : Nat) (ha : a.length = 16 * n) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have h1 : ((a ++ b).length + 15) / 16 = n + (b.length + 15) / 16 := by
    simp [ha]; omega
  have h2 : (a.length + 15) / 16 = n := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    simp [ha]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega

/-! ## Counter mode, block by block -/

theorem incN_zero (c : BitVec 128) : incN 0 c = c := by rw [incN]

theorem incN_succ' (k : Nat) (c : BitVec 128) : incN (k + 1) c = inc32 (incN k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (inc32 c)

theorem gctr_fold (E : BitVec 128 → List (BitVec 8)) (c : BitVec 128) (L : List (List (BitVec 8))) :
    ∀ (k : Nat) (acc : List (BitVec 8)),
    (L.foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
      (acc.1 ++ xorBytes Xi (E acc.2), inc32 acc.2)) (acc, incN k c)).1 =
    acc ++ ((L.zipIdx k).flatMap fun p => xorBytes p.1 (E (incN p.2 c))) := by
  induction L with
  | nil => intro k acc; simp
  | cons a L ih =>
    intro k acc
    simp only [List.foldl_cons, ← incN_succ', List.zipIdx_cons, List.flatMap_cons]
    rw [ih (k + 1), List.append_assoc]

/-- `GCTR` block by block. -/
theorem gctr_eq_flatMap (key x : List (BitVec 8)) (icb : BitVec 128) :
    gctr key icb x =
      (chunks16 x).zipIdx.flatMap fun p => xorBytes p.1 (encrypt key (bytesOfBlock (incN p.2 icb))) := by
  have h := gctr_fold (fun b => encrypt key (bytesOfBlock b)) icb (chunks16 x) 0 []
  rw [incN_zero, List.nil_append] at h
  exact h

theorem incN_add (a b : Nat) (c : BitVec 128) : incN (a + b) c = incN b (incN a c) := by
  induction a generalizing c with
  | zero => simp [incN]
  | succ a ih => rw [Nat.succ_add]; exact ih (inc32 c)

theorem ctrFlat_append (E : BitVec 128 → List (BitVec 8)) (icb : BitVec 128)
    (A B : List (List (BitVec 8))) :
    ((A ++ B).zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 icb))) =
      (A.zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 icb))) ++
      (B.zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 (incN A.length icb)))) := by
  rw [List.zipIdx_append, List.flatMap_append, Nat.zero_add]
  congr 1
  rw [List.zipIdx_eq_map_add (l := B) (i := A.length), List.flatMap_map]
  congr 1
  funext p
  simp only [Prod.map, id_eq, incN_add]

/-- `GCTR` splits at a block boundary, the second part starting at the advanced counter. -/
theorem gctr_append (key a b : List (BitVec 8)) (icb : BitVec 128) (n : Nat) (ha : a.length = 16 * n) :
    gctr key icb (a ++ b) = gctr key icb a ++ gctr key (incN n icb) b := by
  have h := ctrFlat_append (fun c => encrypt key (bytesOfBlock c)) icb (chunks16 a) (chunks16 b)
  rw [chunks16_length a n ha, ← chunks16_append a b n ha] at h
  exact (gctr_eq_flatMap key (a ++ b) icb).trans (h.trans (by
    exact congrArg₂ (· ++ ·) (gctr_eq_flatMap key a icb).symm
      (gctr_eq_flatMap key b (incN n icb)).symm))

theorem gctr_block (key x : List (BitVec 8)) (icb : BitVec 128) (hx : x.length = 16) :
    gctr key icb x = xorBytes x (encrypt key (bytesOfBlock icb)) := by
  have h : chunks16 x = [x] := by
    unfold chunks16
    rw [show (x.length + 15) / 16 = 1 by omega]
    simp [List.take_of_length_le (Nat.le_of_eq hx)]
  rw [gctr_eq_flatMap, h]
  simp [incN]

/-! ## The code's counter -/

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmAllKencMath
end

section
-- module Solutions.AesGcmKencD192.AllKenc_KdecAes
/-! # The AES bridge: `AESE`/`AESMC` against FIPS 197 (ported from our AES-GCM pilot), and the
decrypt kernels' per-block output

`evalAesOp` unrolls under `simp` into an OR of shifted bytes; `byte_ofNat_shift` extracts one
byte from such a chain. The semantics' tables (`aesSBoxTable`, `gfMul`) agree with FIPS 197's
`SBOX`/`XTIMES` on all 256 bytes (`decide +kernel`). -/

set_option autoImplicit false

namespace AesGcmAllKencMath

open Arm64 AesGcmDebian Fips197


/-! ## On byte lists -/


/-! ## The cipher -/

/-! ## Lengths and block-boundary splits (the loop invariant on the output buffer) -/

theorem encrypt_length {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (p : List (BitVec 8)) :
    (encrypt key p).length = 16 := by
  obtain ⟨hk, hl, ht, _⟩ := h
  have hr : rounds key.length ≤ 14 := by rcases hk with h | h | h <;> simp [rounds, h]
  have he : (expandedKey key).length = 16 * (rounds key.length + 1) := by
    rw [← ht, List.length_take, hl]; omega
  unfold encrypt cipher
  simp only [xorBytes, List.length_zipWith, List.length_take, List.length_drop, he]
  have : ∀ l : List (BitVec 8), (shiftRows l).length = 16 := fun l => by simp [shiftRows]
  rw [this]; omega

theorem gctr_length {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (x : List (BitVec 8)) :
    ∀ (n : Nat) (c : BitVec 128), x.length = 16 * n → (Sp80038D.gctr key c x).length = x.length := by
  intro n
  induction n generalizing x with
  | zero =>
    intro c hx
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ n ih =>
    intro c hx
    have h1 : (x.take 16).length = 16 := by rw [List.length_take]; omega
    have h2 : (x.drop 16).length = 16 * n := by rw [List.length_drop]; omega
    conv_lhs => rw [← List.take_append_drop 16 x]
    rw [gctr_append key (x.take 16) (x.drop 16) c 1 (by omega), List.length_append,
      gctr_block key (x.take 16) c h1, ih (x.drop 16) _ h2, xorBytes, List.length_zipWith,
      encrypt_length h, h1, h2]
    omega

end AesGcmAllKencMath
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes12` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc192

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

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc192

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

theorem read64_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 8 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read64 a = m.read64 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have e : ∀ n : Memory, (n.read64 a).getLsbD i =
      (n.read8 (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := by
    intro n
    rw [← read64_byte n a (i / 8) (by omega)]
    simp [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
      -BitVec.getLsbD_eq_getElem]
  rw [e, e, read8_cells (h (i / 8) (by omega))]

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

theorem lt_cmp (a b : BitVec 64) :
    ConditionHolds .LT (AddWithCarry64 a (~~~b) true).2 = decide (a.toInt < b.toInt) := by
  have e : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)) = a.signExtend 65 - b.signExtend 65 := by
    have n : (~~~b).signExtend 65 = ~~~(b.signExtend 65) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_not, BitVec.msb_not]
      by_cases h : i < 64
      · simp [h, hi', -BitVec.getLsbD_eq_getElem]
      · simp [h, hi', -BitVec.getLsbD_eq_getElem]
    rw [n, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  have s : (a.signExtend 65 - b.signExtend 65).msb = decide (a.toInt < b.toInt) := by
    rw [BitVec.msb_eq_toInt, BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega)]
    have := @BitVec.toInt_lt 64 a; have := @BitVec.le_toInt 64 a
    have := @BitVec.toInt_lt 64 b; have := @BitVec.le_toInt 64 b
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  show (_ != _) = _
  simp only [AddWithCarry64, if_true]
  rw [e, s]
  generalize BitVec.msb _ = r
  cases r <;> simp

theorem toInt_off (a : BitVec 64) (t : Nat) (h : a.toInt + t < 2 ^ 63) :
    (a + BitVec.ofNat 64 t).toInt = a.toInt + t := by
  have := @BitVec.le_toInt 64 a
  have ht : (t : Int) < 2 ^ 64 := by omega
  have e : (BitVec.ofNat 64 t).toInt = (t : Int).bmod (2 ^ 64) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  rw [BitVec.toInt_add, e, Int.add_bmod_bmod, Int.bmod_eq_of_le (by omega) (by omega)]

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Wok
/-! # Stores keep the anonymous bit and never set `lazyFree`

`WOk m0 m`: every byte has the same `isAnon` bit in `m` as in `m0`, and a byte lazy-free in `m` was
lazy-free in `m0`.  Every store (`write8` and the wider ones built from it) preserves this, so it
holds between the entry memory and any memory reached by stores only. -/

set_option autoImplicit false

namespace AesGcmAllKenc192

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

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_LoopInv
/-! # The invariant of the main loop of the 192-bit encrypt kernel

`Layout g m0`: what is known of the memory `m0` the invariant refers to (any memory from which only
output bytes below the current block differ). `At pl g off k s`: at function offset `off`, with `k`
blocks encrypted and written, the last eight of them still in `v8`–`v15` and not yet hashed.

`hsigned` (the input does not cross the signed boundary `2^63`) is NOT implied by the published
contract `kernelSpec`; the code compares pointers with signed `b.ge`/`b.lt`. -/

set_option autoImplicit false

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

theorem y_length {g : LG} {m0 : Memory} (L : Layout g m0) : g.y.length = 16 * g.N := by
  rw [LG.y, AesGcmAllKencMath.gctr_length L.sched g.x g.N _ L.xLen, L.xLen]

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Loop
/-! # The main loop of the 192-bit encrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

theorem gate_nil {cpu : V2.Cpu} {i : Instr} (h : V2.baseReqs i = [])
    (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) : Gate cpu i :=
  Gate.of_has (cpuHas_nil cpu) (fun b hb => by rw [h] at hb; exact absurd hb (by simp)) hm

/-- `reach_chain`, also keeping the status, the code and the final `pc`. -/
theorem reach_seg {cpu : V2.Cpu} {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → (∀ i ∈ is, Gate cpu i) →
      s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → p.CodeLoaded s'.mem →
        s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) → Reach cpu p s' Q) is s → Reach cpu p s Q
  | [], s, _, _, hrun, hCL, _, hc => hc hrun hCL (by simp)
  | i :: is, s, hg, hgt, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_steps (Steps.step hstep (Steps.refl _)) hCL
    have adv : ∀ k : Nat, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) =
        s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine Reach.exec hrun h0 (hgt i (List.mem_cons_self ..)) ?_
    rw [he]
    refine reach_seg is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (fun j hj => hgt j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, adv]
      simpa using this
    · rw [hpc, adv]
      exact hc

theorem body_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) :
    (runI iBody s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → decide (BodySeg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(BodySeg.agree s).x, of_decide_eq_true (h r h0 h2)]
  simp only [A.den]

theorem exec_blt (svc : State → State) (off : BitVec 64) (s : State) :
    ∃ sb, execInstWithSvc svc (.bCond .LT off) s = sb ∧
      sb.status = s.status ∧ sb.regs = s.regs ∧ sb.vregs = s.vregs ∧ sb.sp = s.sp ∧
      sb.mem = s.mem ∧ sb.spAligned = s.spAligned ∧
      sb.pc = (if ConditionHolds .LT s.pstate then s.pc + off else s.pc + 4#64) := by
  by_cases h : ConditionHolds .LT s.pstate
  · refine ⟨s.setPC (s.pc + off), by simp [execInstWithSvc, h], ?_⟩
    rw [if_pos h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨s.advancePC, by simp [execInstWithSvc, h], ?_⟩
    rw [if_neg h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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

theorem disj_cells {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {i : Nat} (h : g.Disj a i) : m.cells (a + BitVec.ofNat 64 i) = m0.cells (a + BitVec.ofNat 64 i) :=
  M.frame _ fun j hj => h j (by omega)

theorem disj_read128 {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {o : Nat} (h : ∀ t, t < 16 → g.Disj a (o + t)) :
    m.read128 (a + BitVec.ofNat 64 o) = m0.read128 (a + BitVec.ofNat 64 o) :=
  read128_congr fun t ht => by
    rw [add_add_ofNat]; exact disj_cells M hk (h t ht)

/-- Table, round keys and reduction constant, read in the current state. -/
theorem env_reads (L : Layout g m0) {s : State} {off k : Nat} (I : At pl ex g m0 off k s)
    (hk : k ≤ g.N) :
    TabOk g.H (tab s) ∧ redc s = AesGcmGh.c64 ∧ KeysOk g.key (rk s) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide)).trans I.x3
  have e8 : s.regs.regs 8#5 = g.keyP := (I.xother _ (by decide) (by decide)).trans I.x8
  have e10 : s.regs.regs 10#5 = g.cP := (I.xother _ (by decide) (by decide)).trans I.x10
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
        tab s o = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
      intro o h1 h2
      show s.mem.read128 _ = _
      rw [e3]
      exact disj_read128 I.mem hk fun t ht => L.tabD _ (by omega) (by omega)
    have T := L.tab
    constructor
    · rw [e 32 (by decide) (by decide)]; exact T.p1
    · rw [e 48 (by decide) (by decide)]; exact T.k12
    · rw [e 64 (by decide) (by decide)]; exact T.p2
    · rw [e 80 (by decide) (by decide)]; exact T.p3
    · rw [e 96 (by decide) (by decide)]; exact T.k34
    · rw [e 112 (by decide) (by decide)]; exact T.p4
    · rw [e 128 (by decide) (by decide)]; exact T.p5
    · rw [e 144 (by decide) (by decide)]; exact T.k56
    · rw [e 160 (by decide) (by decide)]; exact T.p6
    · rw [e 176 (by decide) (by decide)]; exact T.p7
    · rw [e 192 (by decide) (by decide)]; exact T.k78
    · rw [e 208 (by decide) (by decide)]; exact T.p8
  · have h : s.mem.read64 g.cP = m0.read64 g.cP :=
      read64_congr fun t ht => disj_cells I.mem hk (L.cD t ht)
    show lo ((s.mem.read64 (s.regs.regs 10#5)).zeroExtend 128) = _
    rw [e10, h, L.cVal]
    decide
  · intro j hj
    have : rk s j = m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j)) := by
      show s.mem.read128 _ = _
      rw [e8]
      exact disj_read128 I.mem hk fun t ht => L.keyD _ (by omega)
    rw [this]; exact L.keys j hj

/-- The counters of the eight blocks of a segment. -/
theorem cb_eq {s : State} {off k : Nat} (I : At pl ex g m0 off k s) (i : Nat) (hi' : i < 8) :
    cb s i = ctrBlk g.c0 (k + i) := by
  unfold cb
  split
  · rename_i h; exact I.ctr i h
  · rw [AesGcmAllKenc192.ctr, ctrN_raw s g.c0 (k + 5) I.v30 I.v31, ctrBlk,
      show k + 5 + (i - 5) = k + i by omega]

/-- **One iteration of the main loop**, back branch included. -/
theorem body_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {s : State}
    {k : Nat} (I : At pl ex g m0 1044 k s) (hk : k + 8 ≤ 8 * g.B)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s
      (At pl ex g m0 (if k + 8 < 8 * g.B then 1044 else 2304) (k + 8)) := by
  have hb := L.bound
  have hBN : 8 * g.B + 1 ≤ g.N := by unfold LG.B at hk ⊢; omega
  have hkN : k ≤ g.N := by omega
  have e0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k) := I.x0
  have e2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k) := I.x2
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide)).trans I.x3
  have e5 : s.regs.regs 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B) :=
    (I.xother _ (by decide) (by decide)).trans I.x5
  have e8 : s.regs.regs 8#5 = g.keyP := (I.xother _ (by decide) (by decide)).trans I.x8
  have e10 : s.regs.regs 10#5 = g.cP := (I.xother _ (by decide) (by decide)).trans I.x10
  refine reach_seg iBody s gBody (gate_of_ok hcpu (by decide +kernel)) I.run I.code (fun m j h hm => ?_) ?_
  · rw [I.pc]
    exact fetch_block hP sBody dBody (by decide) (by decide +kernel) (by decide +kernel) m j h hm
  refine chainBodyT_e192 s _ I.al ?_ ?_ ?_ ?_ ?_ ?_
  · show Rd s.mem (s.regs.regs 0#5) 128
    intro a len hl
    rw [e0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  · show Wr s.mem (s.regs.regs 2#5) 128
    intro a len hl
    rw [e2, add_add_ofNat]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  · show Rd s.mem (s.regs.regs 8#5) 208
    intro a len h1
    rw [e8]; exact (I.mem.mono _ _).1 (L.keyR a len h1)
  · show Rd s.mem (s.regs.regs 10#5) 8
    intro a len h1
    rw [e10]; exact (I.mem.mono _ _).1 (L.cR a len h1)
  intro d R _ _ _ _ _ hrun hCL hpc
  -- the results of the segment
  obtain ⟨T, c, K⟩ := env_reads L I hkN
  have hct := body_ct s
  have hctr := body_ctr s
  have hp := body_ptrs s
  have hm := body_mem s
  have hg := body_ghash s
  have hx := body_x s
  simp only at hct hctr hp
  generalize hs' : runI iBody s = s' at R hrun hCL hpc hct hctr hp hm hg hx ⊢
  have hlen : iBody.length = 314 := by decide +kernel
  have hpc' : s'.pc = pl.base + BitVec.ofNat 64 (fnOff + 2300) := by
    rw [hpc, I.pc, hlen, add_add_ofNat]
  -- output blocks
  have blk8 : ∀ i, i < 8 → leBytes 16 (AesGcmAllKenc192.ct s i) = (g.y.drop (16 * (k + i))).take 16 := by
    intro i hi'
    have hin : leBytes 16 (pt s i) = (g.x.drop (16 * (k + i))).take 16 := by
      unfold pt
      rw [e0, add_add_ofNat, ← Nat.mul_add]
      exact in_block L I.mem (k + i) (by omega) (by omega)
    unfold AesGcmAllKenc192.ct
    rw [cb_eq I i hi', aes12_gctr_e192 g.key L.keyLen (rk s) K, L.c0_iv, hin, y_block_e192 L (k + i) (by omega)]
  have mem' : MemAt g m0 s'.mem (k + 8) := by
    have hw : s'.mem = writeBlocks s.mem (g.out + BitVec.ofNat 64 (16 * k)) (AesGcmAllKenc192.ct s) 8 := by
      rw [hm, e2]
    have keep : ∀ a, (∀ t, t < 128 → a ≠ g.out + BitVec.ofNat 64 (16 * k + t)) →
        s'.mem.cells a = s.mem.cells a := by
      intro a ha
      rw [hw]
      exact wb_cells _ _ _ _ 8 fun t ht => by rw [add_add_ofNat]; exact ha t ht
    have perm' : ∀ a, s'.mem.perm a = m0.perm a := by
      intro a; rw [hw, wb_perm]; exact I.mem.perm a
    refine ⟨fun a ha => ?_, Mono.trans I.mem.mono R.mono, perm', fun j hj => ?_,
      by rw [hw]; exact I.mem.wok.trans (wok_writeBlocks _ _ _ 8)⟩
    · rw [keep a fun t ht => ha _ (by omega)]
      exact I.mem.frame a fun j hj => ha j (by omega)
    · have hy := y_length L
      have hjl : j < 16 * (k + 8) := by rw [List.length_take] at hj; omega
      have hr : (s'.mem.perm (g.out + BitVec.ofNat 64 j)).r = true := by
        rw [perm']; exact L.outR j (by omega)
      rw [List.getElem_take]
      by_cases h : j < 16 * k
      · have c : s'.mem.cells (g.out + BitVec.ofNat 64 j) = s.mem.cells (g.out + BitVec.ofNat 64 j) :=
          keep _ fun t ht => off_ne _ (by omega) (by omega) (by omega)
        have old := I.mem.written j (by rw [List.length_take]; omega)
        rw [List.getElem_take] at old
        exact ⟨(read8_cells c).trans old.1, hr, (lazy_cells c).trans old.2.2⟩
      · obtain ⟨i, t, hi', ht, rfl⟩ : ∃ i t, i < 8 ∧ t < 16 ∧ j = 16 * k + (16 * i + t) :=
          ⟨(j - 16 * k) / 16, (j - 16 * k) % 16, by omega, by omega, by omega⟩
        have w := wb_in s.mem (g.out + BitVec.ofNat 64 (16 * k)) (AesGcmAllKenc192.ct s) 8 (by omega) i t hi' ht
        rw [add_add_ofNat, ← hw] at w
        refine ⟨?_, hr, w.2⟩
        rw [w.1]
        have := congrArg (fun l => l[t]?) (blk8 i hi')
        simp only [leBytes, List.getElem?_map, List.getElem?_range ht, Option.map_some,
          List.getElem?_take_of_lt ht, List.getElem?_drop] at this
        rw [show 16 * (k + i) + t = 16 * k + (16 * i + t) by omega,
          List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
  -- the back branch
  have hfetch : (P pl ex).fetchMem s'.mem s'.pc = some (.bCond .LT 0xfffffffffffffb18#64) := by
    have S : Slice 42028 [1426053323#32] := by unfold Slice; decide +kernel
    have := fetch_block (pl := pl) (ex := ex) hP S (is := [.bCond .LT 0xfffffffffffffb18#64])
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) s'.mem 0 (by decide) hCL
    rw [hpc']; simpa [fnOff] using this
  have hcond : ConditionHolds .LT s'.pstate = decide (k + 8 < 8 * g.B) := by
    have h1 := hp.2.2.2.2.2.2
    have a : s.regs.regs 0#5 + 128#64 = g.inp + BitVec.ofNat 64 (16 * (k + 8)) := by
      rw [e0, show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, add_add_ofNat, Nat.mul_add]
    have hs := L.hsigned
    rw [h1, a, e5, lt_cmp, toInt_off _ _ (by omega), toInt_off _ _ (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have hbr := exec_blt (evalSvc (P pl ex).svc) 0xfffffffffffffb18#64 s'
  obtain ⟨sb, hex, b1, b2, b3, b4, b5, b6, b7⟩ := hbr
  have hstep : Step (P pl ex) s' sb := hex ▸ Step.exec hrun hfetch
  refine Reach.exec hrun hfetch (gate_nil (by rfl) (fun rt h => by cases h)) (hex ▸ Reach.done ?_)
  refine
    { pc := ?_, run := b1.trans hrun, code := by rw [b5]; exact hCL, al := by rw [b6]; exact R.al
      sp := by rw [b4, R.sp]; exact I.sp
      x0 := ?_, x2 := ?_, xother := ?_, x3 := I.x3, x5 := I.x5, x8 := I.x8, x10 := I.x10
      ge8 := by omega, ctr := ?_, v30 := ?_, v31 := ?_, ct := ?_, v19 := ?_
      mem := by rw [b5]; exact mem' }
  · rw [b7, hcond, hpc']
    by_cases h : k + 8 < 8 * g.B
    · simp only [h, decide_true, if_true]
      rw [show fnOff + 2300 = (fnOff + 1044) + 1256 from rfl, BitVec.ofNat_add, BitVec.add_assoc,
        BitVec.add_assoc, show BitVec.ofNat 64 1256 + 0xfffffffffffffb18#64 = 0#64 by decide,
        BitVec.add_zero]
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, add_add_ofNat]
  · rw [b2, hp.1, e0, show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, add_add_ofNat,
      Nat.mul_add]
  · rw [b2, hp.2.1, e2, show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, add_add_ofNat,
      Nat.mul_add]
  · intro r h0 h2
    rw [b2, hx r h0 h2]; exact I.xother r h0 h2
  · intro j hj
    have cN := ctrN_raw s g.c0 (k + 5) I.v30 I.v31
    have c : ∀ n, AesGcmAllKenc192.ctr s n = ctrBlk g.c0 (k + 5 + n) := fun n => by
      rw [AesGcmAllKenc192.ctr, cN]; rfl
    rw [b3]
    obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    · exact hctr.1.trans (c 3)
    · exact hctr.2.1.trans (c 4)
    · exact hctr.2.2.1.trans (c 5)
    · exact hctr.2.2.2.1.trans (c 6)
    · exact hctr.2.2.2.2.1.trans (c 7)
  · rw [b3, hctr.2.2.2.2.2.1, ctrN_raw s g.c0 (k + 5) I.v30 I.v31,
      show k + 5 + 8 = k + 8 + 5 by omega]
  · rw [b3, hctr.2.2.2.2.2.2]; exact I.v31
  · intro j hj
    have h : s'.vregs.regs (BitVec.ofNat 5 (8 + j)) = AesGcmAllKenc192.ct s j := by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      · exact hct.1
      · exact hct.2.1
      · exact hct.2.2.1
      · exact hct.2.2.2.1
      · exact hct.2.2.2.2.1
      · exact hct.2.2.2.2.2.1
      · exact hct.2.2.2.2.2.2.1
      · exact hct.2.2.2.2.2.2.2
    rw [b3, h, blk8 j hj, show k + 8 - 8 + j = k + j by omega]
  · rw [b3, hg, seg_ghash_e192 L I hkN, show k + 8 - 8 = k by omega]

/-- **The main loop**: from `+0x390` to `+0x7f8` with all `8 B` blocks encrypted. -/
theorem loop_run {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {s : State} {k : Nat}
    (I : At pl ex g m0 1044 k s) (h8 : 8 ∣ k) (hk : k < 8 * g.B)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (At pl ex g m0 2304 (8 * g.B)) := by
  refine Reach.loop_wf (p := P pl ex)
    (fun n s => ∃ k, At pl ex g m0 1044 k s ∧ k + 8 * n = 8 * g.B ∧ 1 ≤ n)
    (fun n s h rec => ?_) (g.B - k / 8) s ⟨k, I, by omega, by omega⟩
  obtain ⟨k, I, e, hn⟩ := h
  have st := body_step hP L I (by omega)
  by_cases hlt : k + 8 < 8 * g.B
  · rw [if_pos hlt] at st
    exact Reach.trans st fun s' I' => rec (n - 1) s' (by omega) ⟨k + 8, I', by omega, by omega⟩
  · rw [if_neg hlt, show k + 8 = 8 * g.B by omega] at st
    exact st

/-- From the loop entry at `+0x390` to the tail at `+0xbe0`. -/
theorem loop_to_tail_e192_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {s : State}
    {k : Nat} (I : At pl ex g m0 1044 k s) (h8 : 8 ∣ k) (hk : k < 8 * g.B)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (AtTail pl ex g m0 (8 * g.B)) :=
  Reach.trans (loop_run hP L I h8 hk) fun _ I' =>
    after_loop_e192 hP L I' (by unfold LG.B at hk ⊢; omega)

end

end AesGcmAllKenc192
end

theorem solution : type_of% @AesGcmAllKenc192.loop_to_tail_e192_oai := @AesGcmAllKenc192.loop_to_tail_e192_oai
