-- Prove2me | solution 1 for Q812AS.VM.VX.grpMap_of_q851l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:57:22.502844+00:00
-- url     : https://prove2.me/submissions/646bfa35-a1fb-49bd-959e-42d69aa37297

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim
import Definitions.hex_a2.hex_13.Def_Q851L000
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_9e.hex_ad.Thm_Q812AS_bnew_eq_q851l
import Theorems.hex_75.hex_b6.Thm_Q812AS_cls_hi_q851l
import Theorems.hex_47.hex_f7.Thm_Q812AS_isB_e5_q851l
import Theorems.hex_42.hex_be.Thm_Q812AS_seq_gt_q851l
import Theorems.hex_b9.hex_ab.Thm_Q812AS_x_cset_q851l

section
-- module Solutions.Q851L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  by_cases h : x = a
  · subst h
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg h]

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

theorem code_write8 {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : Code m) (ha : IsRw m a) :
    Code (m.write8 a v) := by
  intro i hi
  have hi' := h i hi
  have ne : 0x1001000#64 + BitVec.ofNat 64 i ≠ a := by
    intro e
    rw [e, ha.1] at hi'
    exact absurd hi'.1 (by decide)
  rw [perm_write8, read8_write8, if_neg ne]
  exact hi'

theorem allPerm_rw (m : Memory) (p : Option Perm → Bool) (hp : p (some Perm.rw) = true) :
    ∀ n (a : BitVec 64), RwN m a n → m.allPerm p a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.1, hp, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_rw (m : Memory) :
    ∀ n (a : BitVec 64), RwN m a n → m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_rw m _ (by decide) n a h, allMeta_rw m n a h]
  rfl

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



end Q772
end

section
-- module Solutions.Q851L.Q772.Exec
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

theorem exec_ldr (s : State) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hd : (d == 31#5) = false) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hr : s.mem.canRead ea sz.bytes = true)
    (hv : ldVal w (s.mem.readSized sz false ea) = v) :
    execInstPure (.ldr w sz false (.gpr d) addr) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp only [execInstPure, execLdr, hal, hea, hr, Bool.not_true, Bool.false_eq_true, if_false]
  cases w <;> simp [ldVal, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

end Q772
end

section
-- module Solutions.Q851L.Q812.Wrap2
/-!
# q812 level 1: `malloc`, `free` and `realloc(NULL, n)` as tail calls

`malloc` and `free` are one `b` to `__libc_malloc_impl` / `__libc_free`; `realloc(NULL, n)` runs
ten instructions of `__libc_realloc` (saving and restoring `x29 x30 x21 x22` on the stack) and
branches to `__libc_malloc_impl` with `x0 = n`. Each contract follows from the callee's contract
(`minv_mallocImplOk_v2`, `minv_libcFreeOk_v2`) applied to the state at the tail branch's target.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812W2

/-! ## A tail call in lockstep -/

/-! ## Steps before the tail branch -/

/-! ## Return sites -/

/-! ## A state with only its program counter changed -/

/-! ## `malloc` -/

/-! ## `free` -/

/-! ## `realloc(NULL, n)`: the ten instructions before the tail branch -/

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem e_nil (u u' : State) (i : Instr) (hd : u.dit = true) (hcov : isDitCovered i = true)
    (hb : instEffectsBase u u' i = []) : instEffects u u' i = [] := by
  unfold instEffects; rw [hd, hcov]; exact hb

/-! ## The states of the prefix -/

/-! ## What the stack writes keep -/

/-! ## `realloc(NULL, n)` -/

end Q812W2
end

section
-- module Solutions.Q851L.Q812.Calloc1
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: stepping tools

One instruction of `calloc` (`0x100b238`–`0x100b318`), of the `malloc` stub, or of the leaf
`__malloc_allzerop` (`0x100cbb4`–`0x100cd20`), the same in both runs, inside a `calloc` call
entered at `s` (whose return addresses lie below `0x100b238`).

`RV E u X v dom ps`: the state `u` of the leaf `__malloc_allzerop` entered at `E`: at `X`, with
the registers of `dom` holding `v`, the flags `ps` (when known), and memory, stack pointer and
the registers above `x18` as at `E`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

/-! ## One step inside `calloc` -/

/-! ## Register files -/

theorem rd_wr (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

/-! ## The leaf's states -/

end Q812C

namespace Q812C

/-! ## Flags of a subtraction -/

theorem fsub32_z (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    (fsub32 x y).z = decide (x.toNat = y.toNat) := by
  unfold fsub32 AddWithCarry32
  simp
  by_cases h : x.toNat = y.toNat
  · simp [h]; bv_omega
  · simp [h]; bv_omega

theorem fsub32_c (x y : BitVec 64) (hx : x.toNat < 2^32) (hy : y.toNat < 2^32) :
    (fsub32 x y).c = decide (y.toNat ≤ x.toNat) := by
  unfold fsub32 AddWithCarry32
  simp only [BitVec.msb_eq_decide]
  simp
  omega


theorem c_hi32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .HI (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_c x y (by omega) (by omega), fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

end Q812C
end

section
-- module Solutions.Q851L.Q812.Calloc3
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: the inputs of `__malloc_allzerop` from the representation

For a user block `P` of a group `g` of the pure state `st` that `MRep` lays out in memory, the
bytes the leaf reads are the slot header, the group's `meta` pointer, the `meta` fields, the
`meta_area` check word and the context's secret (`AZ`), and the leaf returns `1` only for a group of
size class 63 or a trimmed single-slot group.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## Little-endian words from bytes -/

theorem rwN_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (n : Nat) (hn : n ≤ bs.length) : Q772.RwN m a n := fun i hi => (h i (by omega)).1

theorem u8_read {m : Memory} {a : BitVec 64} {v : BitVec 8} {bs : List (BitVec 8)}
    (h : BytesAt m a (v :: bs)) : m.read8 a = v ∧ m.canRead a 1 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 1 (by simp))⟩
  have := (h 0 (by simp)).2
  rw [show a + BitVec.ofNat 64 0 = a by simp] at this
  exact this

/-! ## The flags word of a `meta` -/

/-! ## Read-only data: the size-class table -/

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q851L.Q812.ReallocFlags
/-!
# q812 `__libc_realloc`: flag and instruction lemmas

Condition flags of `subs`/`cmp` (`AddWithCarry` with the second operand inverted and carry in
set) in terms of the operands' natural values, and closed forms of `execInstPure` for some of
the register-only instructions of `__libc_realloc` (0x100cd24–0x100d114). Building blocks for the
lockstep proof of `minv_reallocOk_v2`.
-/

open Arm64 ChachaPolyCt

namespace Q812Re

theorem awc32_res (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry32, if_true]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth, BitVec.toNat_sub]
  omega

end Q812Re
end

section
-- module Solutions.Q851L.Q812.ReallocN
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# `realloc`'s in-place path (`inPlace'`, q812 brief B)

From `0x100cef4` with the decoded values: the inlined `size_to_class(n)` (`clsRun`), the class
comparison at `0x100cf7c`, then either the move path (`0x100cf84`, `MoveK`) or `set_size` at
`0x100cff0` (`ssRun`) and the return through `0x100d028` (`ld2ExitN`). The allocator facts the
in-place return needs (`IPF`: the bytes `set_size` writes, the fresh block, the rebuilt
`MInv_v2`) are isolated in `ipFacts`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 1000000
namespace Q812Re
open Q812C (upd rd_wr TR fsub64 fsub32)

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  show ((0#33 + (y.zeroExtend 33 + x.zeroExtend 33)).truncate 32) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem t_add32 (u : State) (d n : BitVec 5) (imm : BitVec 12) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x + BitVec.setWidth 32 imm)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx, awc32_add]

theorem t_sub32 (u : State) (d n : BitVec 5) (imm : BitVec 12) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x - BitVec.setWidth 32 imm)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx, awc32_res]

theorem t_add32n (u : State) (d n : BitVec 5) (imm : BitVec 12) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (ha : a + c < 2 ^ 32) (hc : imm.toNat = c)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a + c)), pc := u.pc + 4#64 } := by
  have e : BitVec.ofNat 64 a = BitVec.setWidth 64 (BitVec.ofNat 32 a) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [t_add32 u d n imm (BitVec.ofNat 32 a) (by rw [hx, e]) hd hn]
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 a + BitVec.setWidth 32 imm) = BitVec.ofNat 64 (a + c) := by
    apply BitVec.eq_of_toNat_eq; simp [hc]; omega
  rw [e2]

theorem t_sub32n (u : State) (d n : BitVec 5) (imm : BitVec 12) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (ha : c ≤ a) (ha2 : a < 2 ^ 32) (hc : imm.toNat = c)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a - c)), pc := u.pc + 4#64 } := by
  have e : BitVec.ofNat 64 a = BitVec.setWidth 64 (BitVec.ofNat 32 a) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [t_sub32 u d n imm (BitVec.ofNat 32 a) (by rw [hx, e]) hd hn]
  have hi := imm.isLt
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 a - BitVec.setWidth 32 imm) = BitVec.ofNat 64 (a - c) := by
    apply BitVec.eq_of_toNat_eq; simp [hc, BitVec.toNat_sub]; omega
  rw [e2]

/-! ## The size class of the request (brute force over the requests that fit in place) -/

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem sw64 (u : Nat) (h : u < 2 ^ 32) : BitVec.ofNat 64 u = BitVec.setWidth 64 (BitVec.ofNat 32 u) := by
  apply BitVec.eq_of_toNat_eq; simp; omega


/-! ## `set_size` instruction semantics -/

/-! ## The representation facts across `set_size`'s stores -/



/-! ## The in-place path -/

end Q812Re
end

section
-- module Solutions.Q851L.Q812.Realloc3S
/-!
# q812 `realloc` over `MInv_v3`: tools for the `mremap` path

One instruction below the realloc frame (`cst2`, for the `mremap` wrapper, `__syscall_ret` and
`__errno_location`, whose pcs lie below `0x100b238`: these steps run with the stack pointer below
the call's entry stack pointer); the outcomes of a MAYMOVE `mremap` of a plain anonymous
read-write mapping (`mremap_out`); and the observables of `Mem.remapRw`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR)

/-! ## One step with the stack pointer below the entry's -/

theorem nns2 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hsp : u.sp.toNat < t.sp.toNat) (hm : ¬ InMain pcv) : ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [h1] at hsp; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction, the same in both runs, with the next states given, the stack pointer strictly
below the entry's. -/
theorem cst2 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) pcv o i eff (fun b _ => T b) hdec ha ho h4 hi hg hpc
    (fun b => nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hx he hc h

/-! ## `mremap` -/


/-! ## `remapRw`'s observables -/

/-! ## Instructions of the wrapper, `__syscall_ret` and `__errno_location` -/


/-! ## Memory helpers -/


/-! ## More instruction forms -/

end Q812R3S
end

section
-- module Solutions.Q851L.Q812.L2Step
/-!
# q812 level 2: lockstep stepping inside the allocator's helper functions (Brief K, item 3)

`SV E u X SP m v ps O`: a run state `u` inside an internal call, at pc `X`, stack pointer `SP`,
memory `m`, every general register `j` holding `v j`, flags `ps` (when known), operating-system
state `O`, and the other fields as at the base state `E`. One step lemma per instruction shape
(`stR` register write, `stF` flags, `stJ` jump, `stStp`/`stStpPre`/`stStr` stores, `stLdp`/
`stLdpPost`/`stLdrSp`/`stLdr` loads, `stMrs`), each the same instruction in both runs, below the
entry stack pointer of the enclosing call (`TR k s`), so never a stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

theorem SV.good {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) :
    Q772.Code u.mem ∧ u.status = .Running ∧ u.dit = true :=
  ⟨by rw [h.mem]; exact h.code, h.status, h.dit⟩

theorem SV.weak {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) : SV E u X SP m v none O :=
  ⟨h.pc, h.sp, h.mem, h.regs, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp, h.fpsr,
    h.excl, h.os, h.code⟩

/-! ## The generic step -/

/-- One instruction, the same in both runs, below the enclosing call's entry stack pointer. -/
theorem gst {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Q812R3S.cst2 X o i eff T hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hlt b) hx he hc h ha ho h4 hpv hi

/-! ## Step shapes -/

/-- A register write `d := x b`, no flags, no effects, next pc `Y`. -/
theorem stR {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (d : BitVec 5) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := (S b).regs.write d (x b), pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, fun j => by
    show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr]; unfold upd; split
    · rfl
    · exact H.regs j, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os, H.code⟩

/-- A jump to `Y` (registers, flags, memory unchanged), no effects. -/
theorem stJ {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pc := Y })
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

/-- A compare: flags `p b`, next pc `Y`, no effects. -/
theorem stF {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (p : Bool → PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pstate := p b, pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (v b) (some (p b)) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, H.regs, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp,
    H.fpsr, H.excl, H.os, H.code⟩

/-- A store: new memory `m' b`, next pc `Y`, effects `eff`. -/
theorem stM {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (m' : Bool → Memory) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with mem := m' b, sp := SP', pc := Y })
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (hcode : ∀ b, Q772.Code (m' b))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m' b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- A load or a pair load: registers `R b` (as the function `v'`), stack pointer `SP'`, next pc
`Y`, effects `eff`. -/
theorem stL {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (R : Bool → RegFile)
    (v' : Bool → BitVec 5 → BitVec 64) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := R b, sp := SP', pc := Y })
    (hR : ∀ b j, (R b).read j = v' b j)
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m b) (v' b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, H.mem, hR b, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

/-! ## Instruction semantics -/

theorem x_addi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n + BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Q812W2.addWC_add]

/-! ## Stores and loads at the stack pointer -/

/-! ## Casting a view -/

/-! ## Stack windows -/

theorem toNat_subc (x : BitVec 64) (n : Nat) (hn : n ≤ x.toNat) (hn' : 0 < n) (hn2 : n < 2 ^ 64) :
    (x + BitVec.ofNat 64 (2 ^ 64 - n)).toNat = x.toNat - n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - n < 2 ^ 64 by omega)]
  have := x.isLt
  omega

end Q812L2
end

section
-- module Solutions.Q851L.Q812.CoreFreeV4_2
/-!
# q812 `__libc_free` (Brief M): the inlined `get_meta` and `get_nominal_size`

From `0x100b7f8` (after the prologue, `x0 = p`) through the in-band header, the group `meta`, its
`mem` back pointer, `last_idx`, the `avail_mask`/`freed_mask` checks, the `meta_area` check word,
the size-class checks and the nominal-size checks (`0x100b934`–`0x100b9cc`, `0x100bad4`–
`0x100bb18`), reading what `Q812Re.DF` describes, to `0x100b9d0` with `x19 = meta`,
`x20 = idx`, `x9 = last_idx`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd fsub64 fsub32 flog)
open Q812L2
open Q812Re (strN )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A load of `sz` bytes at `ea` into `d`. -/
theorem sLd (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr w sz false (.gpr d) addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (m b).canRead ea sz.bytes = true)
    (hv : ∀ b, Q772.ldVal w ((m b).readSized sz false ea) = x b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (hd : (d == 31#5) = false := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hrS : ∀ b, (S b).mem.canRead ea sz.bytes = true := fun b => by rw [(hS b).mem]; exact hr b
  refine stL hS hlt o _ (X + 4#64) SP (fun b => (S b).regs.write d (x b))
    (fun b => upd (v b) d (x b)) [.memRead ea sz.bytes] hdec (fun b => ?_) (fun b j => ?_)
    (fun b => ?_) (Q772.clean_read _ _) h ha ho h4 hpv (by simp)
  · rw [Q772.exec_ldr (S b) w sz d addr ea (x b) hd (hal _) (hea b) (hrS b)
      (by rw [(hS b).mem]; exact hv b), (hS b).pc, ← (hS b).sp]
  · show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr, (hS b).regs]; rfl
  · exact Q772.eff_ldr _ _ w sz _ addr ea (hS b).dit (hal _) (by rw [hea b]) (hrS b)

end

end Q812CF4
end

section
-- module Solutions.Q851L.Q812.CoreFreeV4_8
/-!
# q812 `__libc_free` (Brief M): from the decode to the fast path's epilogue or the slow path

`0x100b9d0`–`0x100ba64`: the masks `self = 1 << idx` and `all = (2 << last) - 1`, the header
stores `p[-3] = 0xff`, `p[-2..-1] = 0` (`vMem`), the double-free check, then either the fast path
(`freed ≠ 0`, `self + (avail | freed) ≠ all`, `need_locks = 0`: `freed_mask := self + freed`, on
to the epilogue `0x100ba50`) or the slow path at `0x100ba70`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812C (TR rd_wr upd fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## Stores through a register -/

theorem x_st (u : State) (sz : MemWidth) (rt : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hal : checkAddrSPAligned u addr = true) (hea : evalAddrMode u addr = (ea, none))
    (hw : Q772.RwN u.mem ea sz.bytes) :
    execInstPure (.str sz rt addr) u =
      { u with mem := u.mem.writeSized sz ea (u.readReg64 rt), pc := u.pc + 4#64 } := by
  simp only [execInstPure, execStr, hal, hea, Q772.canWrite_rw hw, Bool.not_true,
    Bool.false_eq_true, if_false, CpuState.setMem, CpuState.advancePC]

theorem e_st (u u' : State) (sz : MemWidth) (rt : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hd : u.dit = true) (hal : checkAddrSPAligned u addr = true) (hea : (evalAddrMode u addr).1 = ea)
    (hw : Q772.RwN u.mem ea sz.bytes) :
    instEffects u u' (.str sz rt addr) = [.memWrite ea sz.bytes] := by
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase, hal, hea,
    Q772.canWrite_rw hw, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A store of `sz` bytes of `x b` at `ea`. -/
theorem sSt (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.str sz rt addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, Q772.RwN (m b) ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = x b)
    (hcode : ∀ b, Q772.Code ((m b).writeSized sz ea (x b)))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP ((m b).writeSized sz ea (x b)) (v b) (ps b) (O b)) →
        TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hwS : ∀ b, Q772.RwN (S b).mem ea sz.bytes := fun b => by rw [(hS b).mem]; exact hw b
  refine stM hS hlt o _ (X + 4#64) SP (fun b => (m b).writeSized sz ea (x b)) [.memWrite ea sz.bytes]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write _ _) hcode h ha ho h4 hpv (fun e => by cases e)
  · rw [x_st (S b) sz rt addr ea (hal _) (hea b) (hwS b), hv b, (hS b).mem, (hS b).pc, ← (hS b).sp]
  · exact e_st _ _ sz rt addr ea (hS b).dit (hal _) (by rw [hea b]) (hwS b)

end

/-! ## Values -/

end Q812CF4
end

section
-- module Solutions.Q851L.Q812.CoreFreeV4_16
/-!
# q812 `__libc_free` (Brief M): the fast path from `0x100ba50` to the return
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx aid off : Nat}

theorem bchoose {α : Sort _} {P : Bool → α → Prop} (h : ∀ b, ∃ x, P b x) :
    ∃ f : Bool → α, ∀ b, P b (f b) :=
  ⟨fun b => Classical.choose (h b), fun b => Classical.choose_spec (h b)⟩

end

end Q812CF4
end

section
-- module Solutions.Q851L.Q812.CoreImplS
/-!
# q812 `__libc_malloc_impl` (Brief N): stepping tools

`gst0`: one instruction at the entry stack pointer (the prologue's first store, the final `ret`),
not a stop since its pc is not the return address. `stSvcI`, `svKI`: the `L2Kern` `svc` step with
the stack pointer strictly below the entry's in place of a bound on the return address (the
malloc core returns to `0x100b25c` and `0x100cf8c`). `sLd`, `sSt`, `sBc`: loads, stores and
conditional branches. `mmapRunI`: `L2Mmap.mmapRun` with per-run registers (the caller's
callee-saved and scratch registers may hold secrets). `unlockRun`: `__unlock` with the lock word
zero.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A conditional branch on known flags `p`. -/
theorem sBc {p : PState} (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (some p) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (cond : CondCode) (off Y : BitVec 64)
    (hdec : decode (Q772.word o) = some (.bCond cond off))
    (hY : (if ConditionHolds cond p = true then X + off else X + 4#64) = Y)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b) (v b) (some p) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  refine stJ hS hlt o (.bCond cond off) Y hdec (fun b => ?_) h ha ho h4 hpv (by simp)
  have hf := (hS b).fl p rfl
  have hpc := (hS b).pc
  rw [← hY]
  cases hc : ConditionHolds cond p
  · simp only [execInstPure, CpuState.advancePC, hf, hc, hpc]; rfl
  · simp only [execInstPure, CpuState.setPC, hf, hc, hpc]; rfl

end

attribute [local irreducible] sxtwV zx

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplW
/-!
# q812 `__libc_malloc_impl` (Brief N): the inlined `size_to_class`, `0x100c798`–`0x100c820`

For `1 ≤ req ≤ 131051`: the small classes (`req + 3 ≤ 0x9f`: `sc = (req + 3) / 16`), otherwise the
de Bruijn lookup (table at `0x1000538`) and the two table compares (brute force over the
`8192` unit counts, `bfOk'`). The class `sc ≤ 47` has `req + 4 ≤ 16 * sizeClassUnits sc`; it is in
`w19` and `x21`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

/-! ## Brute force -/

theorem t_csel32 (u : State) (d n m : BitVec 5) (c : CondCode) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W32 .CSEL (.gpr d) (.gpr n) (.gpr m) c) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (if ConditionHolds c u.pstate then x else y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]
  congr 1
  split
  · apply BitVec.eq_of_toNat_eq; simp
  · apply BitVec.eq_of_toNat_eq; simp

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

end Q812CI
end

section
-- module Solutions.Q851L.Q812.NtFree_K3
/-!
# q812 `nontrivial_free` (Brief S): the kept group, `0x100b404` to `a_or`

`kTail`: `g->next == g`, `is_bouncing(sc)` (`sc - 7 ≤ 31`, `bounces[sc-7] ≥ 100`), the usage test
(`9·cnt ≤ usage ∧ cnt < 20` fails), then `mask ≠ 0` straight to `a_or`, or `mask = 0` with the group
heading its ring (`VD.ahmK`) and `a_or`. `caseK`: the kept case from the entry, ending in `stF` with
the invariants of `VD.invK`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

theorem k_x_b (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.setPC]

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

end Q812NF
end

section
-- module Solutions.Q851L.Q851.AllocSlot_A
/-!
# q812 `alloc_slot` (Brief T): the call's context and its stop

* `SPre`, `SPost`: the contract's pre- and postcondition (`ml2_allocSlotOk_v2`);
* `SC`: what both runs have at the entry;
* `QS`: the stop condition `ctCallOut_of_treach` asks;
* `CS k env d`: the contract restricted to `slotDepth sc ≤ d` (the induction's statement);
* `finalS`: `QS` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.stk (c : SC env p s) (b : Bool) : StackOk p.stackLo (allocSlotStack p.sc) (s b) :=
  (c.pre b).2.2.2.2.2.2.2.2.1
theorem SC.sc48 (c : SC env p s) : p.sc < 48 := (c.pre false).2.2.2.2.2.2.2.2.2.2.2.1

theorem SC.sp (c : SC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_B
/-!
# q812 `alloc_slot` (Brief T): the prologue and the first dispatch, `0x100be24`–`0x100be5c`

`stp x29, x30, [sp, #-0x60]!; mov x29, sp; stp x23, x24, [sp, #0x30]; sxtw x23, w0;
stp x21, x22, [sp, #0x20]; adrp x22, ctx; add x3, x22, #0x218; stp x25, x26, [sp, #0x40];
mov x25, x1; add x1, x23, #0xa; mov x21, x23; ldr x2, [x3, x1, lsl #3]; cbz x2; ldr w0, [x2, #0x18];
cbnz w0` and, for an empty ring, `stp x19, x20, [sp, #0x10]; stp x27, x28, [sp, #0x50]`.

* `aM`, `aM2`: the frame after the prologue (and after the lazy saves of `x19`, `x20`, `x27`, `x28`);
* `aR`: the registers after the prologue;
* `mxA`: the context words and the head group's masks at any memory that only wrote the frame;
* `proRun`: the run from the entry to the three continuations (`0x100c02c` fast claim,
  `0x100be60` empty avail mask, `0x100c0a4` `alloc_group` with an empty ring).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa MX hgOf avOf fmOf )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## The frame -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.sp96 (c : SC env p s) : 0x60 ≤ (s false).sp.toNat := by
  have := (c.stk false).1; unfold allocSlotStack at this; omega

theorem SC.aBn (c : SC env p s) : (aB (s false).sp).toNat = (s false).sp.toNat - 0x60 :=
  toNat_subc _ 0x60 c.sp96 (by decide) (by decide)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA7
/-!
# q812 `alloc_slot` (Brief T): the group's slot count, medium classes `0x100c118`–`0x100c154`

`cnt = med_cnt_tab[sc & 3]` (`and w1, w21, #3; adr x0, med_cnt_tab; ldrb w20, [x0, w1, sxtw]`),
halved while even and `usage < 4 * cnt` (`loopU`, `0x100c12c`–`0x100c13c`), then while
`size * cnt > 0xfffff` (`loopS`, `0x100c148`–`0x100c154`).

`grpD_of hK : GrpD k env NI`; with `grpS_of`, `grpM_of`: `grpM_of_K hK : GrpM k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub64)
open Q812CF4 (sLd)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem se32 (c : Nat) (hc : c < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 c) = BitVec.ofNat 64 c := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA11
/-!
# q812 `alloc_slot` (Brief T): the mapped group's `is_bouncing` / `account_bounce`, `0x100c180`–`0x100c1f4`

`add x5, x22, #0x218` (`ctx`); `sub w3, w21, #7; cmp w3, #31; ldrb w1, [x5, #0x390]` (`seq`);
`b.hi` (class outside `7..38`: `mov w7, #1; mov w5, #0`); else `unmap_seq[sc-7]`, `bounces[sc-7]`,
`w5 = bounces > 99` (`is_bouncing`), `w7 = !w5`, and when `unmap_seq[sc-7] ≠ 0` and
`seq - unmap_seq[sc-7] ≤ 9` the store `bounces[sc-7] = bounces ≥ 99 ? 150 : bounces + 1`.
All paths meet at `0x100c200`: obligation `GrpMB`; `grpMap_of hB : GrpMap`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (sBc t_csel32)
open Q812CF4 (sLd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem b_ls : ∀ x : BitVec 8, ConditionHolds .LS (fsub32 (BitVec.setWidth 64 x) 99#64) =
    decide (x.toNat ≤ 99) := by decide

theorem b_hi : ∀ x : BitVec 8, ConditionHolds .HI (fsub32 (BitVec.setWidth 64 x) 99#64) =
    decide (99 < x.toNat) := by decide

theorem b_cs : ∀ x : BitVec 8, ConditionHolds .CS (fsub32 (BitVec.setWidth 64 x) 99#64) =
    decide (99 ≤ x.toNat) := by decide


theorem u8z : ∀ x : BitVec 8, BitVec.setWidth 32 (BitVec.setWidth 64 x) = 0#32 ↔ x = 0#8 := by decide

theorem u8z64 : ∀ x : BitVec 8, BitVec.setWidth 64 x = 0#64 ↔ x = 0#8 := by decide

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC40
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped chain with `x31` tracked (1)

Replay in namespace `Q812AS.VM.VX` of the mapped-group chain (`AllocSlot_GA11`.., their `Q812AS.VM` copies)
with the raw register `x31` tracked from alloc_meta's return: `KRB`'s callee-saved clause covers `j = 31`,
`MmG` has `v 31`, `GrpMRet` gets `z b = (U b).regs.read 31`; the chain starts from `VK.X.GrpMapX`. Generated by tools/ic/gen_vx.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz sBc t_csel32 hgOf)
open Q812CF4 (sLd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}


theorem grpMap_of_q851l_oai (hB : GrpMB k env NI Q) : VK.X.GrpMapX k env NI Q := by
  intro p s c X HW M T G hT hN w U P hside V hV
  have hsc := c.sc48
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  generalize hcc : c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat = cc at hside hv
  have kj : ∀ b (j : BitVec 5), 21 ≤ j.toNat → (j.toNat ≤ 29 ∨ j.toNat = 31) → j ≠ 28#5 → v b j = (U b).regs.read j :=
    fun b j a1 a2 a3 => by
      rcases a2 with a2 | a2
      · exact (hv b).2.1.2.2.2.2.2.2.2 j a1 a2 a3
      · have e : j = 31#5 := BitVec.eq_of_toNat_eq (by simpa using a2)
        subst e; exact (hv b).2.2.2
  have u21 : ∀ b, v b 21#5 = BitVec.ofNat 64 p.sc := fun b => by
    obtain ⟨wT, hwT⟩ := hT b
    rw [kj b 21#5 (by decide) (by decide) (by decide), (P.post b).2.2.1.1.2.2.2.1 21#5 (by decide) (by decide),
      hwT.1.regs]
    exact hwT.2.2.1
  have u22 : ∀ b, v b 22#5 = 0x1011000#64 := fun b => by
    obtain ⟨wT, hwT⟩ := hT b
    rw [kj b 22#5 (by decide) (by decide) (by decide), (P.post b).2.2.1.1.2.2.2.1 22#5 (by decide) (by decide),
      hwT.1.regs]
    exact hwT.2.2.2.1
  have hctx : ∀ b, CtxRep (U b).mem w.st := fun b => ((P.post b).2.2.2.2.2.1).1.1
  have hsame := (P.post false).2.2.2.2.2.2.2.2.1
  have hseq : ∀ b, BytesAt (U b).mem (mallocCtxAddr + 0x390#64) [X.seq] := fun b => by
    have := (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hsame.2.2.2.2.2.1] at this; exact this
  -- the join at `0x100c200`
  have join : ∀ (S : Bool → State) (r : Bool → BitVec 5 → BitVec 64) (ps : Bool → Option PState),
      (∀ b, SV (U b) (S b) 0x100c200#64 (aB (s false).sp) (bMem (U b).mem X p.sc) (r b) (ps b) (U b).os) →
      (∀ b, r b 1#5 = BitVec.setWidth 64 X.seq) →
      (∀ b, r b 5#5 = (if isBnc X p.sc then 1#64 else 0#64)) →
      (∀ b, r b 7#5 = (if isBnc X p.sc then 0#64 else 1#64)) →
      (∀ b (j : BitVec 5), j ≠ 1#5 → j ≠ 3#5 → j ≠ 5#5 → j ≠ 7#5 → j ≠ 8#5 → j ≠ 9#5 → r b j = v b j) →
      TR k s S (Q p s) := by
    intro S r ps hS r1 r5 r7 rk
    refine hB p s c X HW M T G hT hN w U P (by rw [hcc]; exact hside) S (fun b => ⟨_, (hS b).weak, ?_⟩)
    rw [hcc]
    have K := (hv b).2.1
    refine ⟨by rw [rk b 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact K.1,
      by rw [rk b 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact K.2.1,
      by rw [rk b 4#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact K.2.2.1,
      by rw [rk b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact K.2.2.2.1,
      by rw [rk b 28#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact K.2.2.2.2.1,
      by rw [rk b 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact K.2.2.2.2.2.2.1,
      by rw [rk b 6#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact (hv b).2.2.1,
      r1 b, r5 b, r7 b, fun j a1 a2 a3 => ?_⟩
    have ne : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
    rw [rk b j (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
      (ne _ (by decide))]
    exact kj b j a1 a2 a3
  -- add x5, x22, #0x218
  refine stR (fun b => (hv b).1) hlt 0xb180 (.addSubImm .W64 .ADD (.gpr 5#5) (.gpr 22#5) 0x218#12 false)
    0x100c184#64 5#5 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, ((hv b).1).regs, ((hv b).1).pc]; simp [u22 b]) (fun T1 hT1 => ?_)
  have hS := fun b => Q812C.u8_read (hseq b)
  by_cases hin' : ¬ (7 ≤ p.sc ∧ p.sc ≤ 38)
  · -- not a bouncing class
    have hin := hin'
    refine stR hT1 hlt 0xb184 (.addSubImm .W32 .SUB (.gpr 3#5) (.gpr 21#5) 0x007#12 false) 0x100c188#64 3#5
      (fun _ => BitVec.setWidth 64 (BitVec.ofNat 32 p.sc - BitVec.setWidth 32 0x007#12)) rfl
      (fun b => by
        rw [Q812Re.t_sub32 _ 3#5 21#5 _ (BitVec.ofNat 32 p.sc)
          (by rw [(hT1 b).regs]; simp [upd, u21 b]; exact Q812Re.sw64 _ (by omega)) rfl rfl, (hT1 b).pc]; rfl)
      (fun T2 hT2 => ?_)
    refine stF hT2 hlt 0xb188 (.addSubImm .W32 .SUBS .xzr (.gpr 3#5) 0x01f#12 false) 0x100c18c#64
      (fun _ => fsub32 (BitVec.setWidth 64 (BitVec.ofNat 32 p.sc - BitVec.setWidth 32 0x007#12)) 31#64) rfl
      (fun b => by simp [(hT2 b).regs, (hT2 b).pc, fsub32, upd]) (fun T3 hT3 => ?_)
    refine sLd hT3 hlt 0xb18c .W32 .B8 1#5 (.Offset (.gpr 5#5) 0x390#64) (mallocCtxAddr + 0x390#64)
      (fun _ => BitVec.setWidth 64 X.seq) rfl (fun b => by simp [(hT3 b).regs, upd, mallocCtxAddr])
      (fun b => (hS b).2) (fun b => by simp [(hS b).1]) (fun T4 hT4 => ?_)
    refine sBc hT4 hlt 0xb190 .HI 0x68#64 0x100c1f8#64 rfl
      (by rw [cls_hi_q851l p.sc hsc, decide_eq_true (by omega)]; rfl) (fun T5 hT5 => ?_)
    refine stR (fun b => (hT5 b).weak) hlt 0xb1f8 (.moveWide .W32 .MOVZ (.gpr 7#5) 0x0001#16 0) 0x100c1fc#64 7#5
      (fun _ => 1#64) rfl (fun b => by simp [(hT5 b).pc]) (fun T6 hT6 => ?_)
    refine stR hT6 hlt 0xb1fc (.moveWide .W32 .MOVZ (.gpr 5#5) 0x0000#16 0) 0x100c200#64 5#5
      (fun _ => 0#64) rfl (fun b => by simp [(hT6 b).pc]) (fun T7 hT7 => ?_)
    have hnb : isBnc X p.sc = false := decide_eq_false (fun h => hin ⟨h.1, h.2.1⟩)
    have hna : acct X p.sc = false := decide_eq_false (fun h => hin ⟨h.1, h.2.1⟩)
    have hbm : ∀ b, bMem (U b).mem X p.sc = (U b).mem := fun b => by unfold bMem; rw [hna]; rfl
    refine join T7 _ _ (fun b => by rw [hbm]; exact hT7 b) (fun b => by simp [upd]) (fun b => by simp [upd, hnb])
      (fun b => by simp [upd, hnb]) (fun b j n1 n3 n5 n7 n8 n9 => by simp [upd, n1, n3, n5, n7, n8, n9])
  obtain ⟨h7, h38⟩ := Decidable.not_not.mp hin'
  refine stR hT1 hlt 0xb184 (.addSubImm .W32 .SUB (.gpr 3#5) (.gpr 21#5) 0x007#12 false) 0x100c188#64 3#5
    (fun _ => BitVec.ofNat 64 (p.sc - 7)) rfl
    (fun b => by
      rw [Q812Re.t_sub32n _ 3#5 21#5 _ p.sc 7 (by rw [(hT1 b).regs]; simp [upd, u21 b]) h7 (by omega) rfl rfl rfl,
        (hT1 b).pc]; rfl) (fun T2 hT2 => ?_)
  refine stF hT2 hlt 0xb188 (.addSubImm .W32 .SUBS .xzr (.gpr 3#5) 0x01f#12 false) 0x100c18c#64
    (fun _ => fsub32 (BitVec.ofNat 64 (p.sc - 7)) 31#64) rfl
    (fun b => by simp [(hT2 b).regs, (hT2 b).pc, fsub32, upd]) (fun T3 hT3 => ?_)
  refine sLd hT3 hlt 0xb18c .W32 .B8 1#5 (.Offset (.gpr 5#5) 0x390#64) (mallocCtxAddr + 0x390#64)
    (fun _ => BitVec.setWidth 64 X.seq) rfl (fun b => by simp [(hT3 b).regs, upd, mallocCtxAddr])
    (fun b => (hS b).2) (fun b => by simp [(hS b).1]) (fun T4 hT4 => ?_)
  refine sBc hT4 hlt 0xb190 .HI 0x68#64 0x100c194#64 rfl
    (by rw [Q812C.c_hi32 _ _ (by simp; omega) (by decide),
      decide_eq_false (show ¬ (31#64 : BitVec 64).toNat < (BitVec.ofNat 64 (p.sc - 7)).toNat by simp; omega)]; rfl)
    (fun T5 hT5 => ?_)
  -- add x3, x5, w3, sxtw
  refine stR (fun b => (hT5 b).weak) hlt 0xb194 (.addSubExt .W64 .ADD (.gpr 3#5) (.gpr 5#5) (.gpr 3#5) .SXTW 0)
    0x100c198#64 3#5 (fun _ => 0x1011218#64 + BitVec.ofNat 64 (p.sc - 7)) rfl
    (fun b => by
      simp [(hT5 b).regs, (hT5 b).pc, Q812W2.addWC_add, upd]
      rw [se32 _ (by omega)]) (fun T6 hT6 => ?_)
  have hU : ∀ b, BytesAt (U b).mem (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (p.sc - 7))) [uOf X p.sc] :=
    fun b => by
      have := (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (p.sc - 7) (by omega)
      rw [hsame.2.2.2.1] at this; exact this
  have hBo : ∀ b, BytesAt (U b).mem (bAddr p.sc) [bOf X p.sc] :=
    fun b => by
      have := (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (p.sc - 7) (by omega)
      rw [hsame.2.2.2.2.1] at this; exact this
  have hUr := fun b => Q812C.u8_read (hU b)
  have hBr := fun b => Q812C.u8_read (hBo b)
  refine sLd hT6 hlt 0xb198 .W32 .B8 9#5 (.Offset (.gpr 3#5) 0x350#64)
    (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (p.sc - 7))) (fun _ => BitVec.setWidth 64 (uOf X p.sc)) rfl
    (fun b => by
      simp [(hT6 b).regs, upd, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp; omega)
    (fun b => (hUr b).2) (fun b => by simp [(hUr b).1]) (fun T7 hT7 => ?_)
  refine sLd hT7 hlt 0xb19c .W32 .B8 8#5 (.Offset (.gpr 3#5) 0x370#64) (bAddr p.sc)
    (fun _ => BitVec.setWidth 64 (bOf X p.sc)) rfl
    (fun b => by
      simp [(hT7 b).regs, upd, bAddr, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp; omega)
    (fun b => (hBr b).2) (fun b => by simp [(hBr b).1]) (fun T8 hT8 => ?_)
  -- cmp w8, #0x63
  refine stF hT8 hlt 0xb1a0 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x063#12 false) 0x100c1a4#64
    (fun _ => fsub32 (BitVec.setWidth 64 (bOf X p.sc)) 99#64) rfl
    (fun b => by simp [(hT8 b).regs, (hT8 b).pc, fsub32, upd]) (fun T9 hT9 => ?_)
  -- cset w5, hi; cset w7, ls
  refine stR hT9 hlt 0xb1a4 (.condSelect .W32 .CSINC (.gpr 5#5) .xzr .xzr .LS) 0x100c1a8#64 5#5
    (fun _ => if decide ((bOf X p.sc).toNat ≤ 99) = true then 0#64 else 1#64) rfl
    (fun b => by
      have hc : ConditionHolds .LS (T9 b).pstate = decide ((bOf X p.sc).toNat ≤ 99) := by
        rw [(hT9 b).fl _ rfl, b_ls]
      rw [x_cset_q851l _ 5#5 .LS rfl, hc, (hT9 b).pc]; rfl) (fun T10 hT10 => ?_)
  refine stR hT10 hlt 0xb1a8 (.condSelect .W32 .CSINC (.gpr 7#5) .xzr .xzr .HI) 0x100c1ac#64 7#5
    (fun _ => if decide (99 < (bOf X p.sc).toNat) = true then 0#64 else 1#64) rfl
    (fun b => by
      have hc : ConditionHolds .HI (T10 b).pstate = decide (99 < (bOf X p.sc).toNat) := by
        rw [(hT10 b).fl _ rfl, b_hi]
      rw [x_cset_q851l _ 7#5 .HI rfl, hc, (hT10 b).pc]; rfl) (fun T11 hT11 => ?_)
  have E := isB_e5_q851l X p.sc h7 h38
  by_cases hu0 : uOf X p.sc = 0#8
  · -- cbz w9 taken
    refine stJ hT11 hlt 0xb1ac (.cbz .W32 false (.gpr 9#5) 0x54#64) 0x100c200#64 rfl
      (fun b => by simp [(hT11 b).regs, (hT11 b).pc, upd, hu0]) (fun T12 hT12 => ?_)
    have hna : acct X p.sc = false := decide_eq_false (fun h => h.2.2.1 hu0)
    have hbm : ∀ b, bMem (U b).mem X p.sc = (U b).mem := fun b => by unfold bMem; rw [hna]; rfl
    refine join T12 _ _ (fun b => by rw [hbm]; exact hT12 b) (fun b => by simp [upd])
      (fun b => by simp [upd]; exact E.1) (fun b => by simp [upd]; exact E.2)
      (fun b j n1 n3 n5 n7 n8 n9 => by simp [upd, n1, n3, n5, n7, n8, n9])
  refine stJ hT11 hlt 0xb1ac (.cbz .W32 false (.gpr 9#5) 0x54#64) 0x100c1b0#64 rfl
    (fun b => by simp [(hT11 b).regs, (hT11 b).pc, upd, u8z, u8z64, hu0]) (fun T12 hT12 => ?_)
  -- sub w9, w1, w9
  refine stR hT12 hlt 0xb1b0 (.addSubShift .W32 .SUB (.gpr 9#5) (.gpr 1#5) (.gpr 9#5) .LSL 0) 0x100c1b4#64 9#5
    (fun _ => BitVec.setWidth 64
      (AddWithCarry32 (BitVec.setWidth 32 X.seq) (~~~BitVec.setWidth 32 (uOf X p.sc)) true).fst) rfl
    (fun b => by simp [(hT12 b).regs, (hT12 b).pc, upd]) (fun T13 hT13 => ?_)
  refine stF hT13 hlt 0xb1b4 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x009#12 false) 0x100c1b8#64
    (fun _ => fsub32 (BitVec.setWidth 64
      (AddWithCarry32 (BitVec.setWidth 32 X.seq) (~~~BitVec.setWidth 32 (uOf X p.sc)) true).fst) 9#64) rfl
    (fun b => by simp [(hT13 b).regs, (hT13 b).pc, fsub32, upd]) (fun T14 hT14 => ?_)
  by_cases hgt : (uOf X p.sc).toNat + 9 < X.seq.toNat
  · refine sBc hT14 hlt 0xb1b8 .GT 0x48#64 0x100c200#64 rfl
      (by rw [seq_gt_q851l, decide_eq_true hgt]; rfl) (fun T15 hT15 => ?_)
    have hna : acct X p.sc = false := decide_eq_false (fun h => by have := h.2.2.2; omega)
    have hbm : ∀ b, bMem (U b).mem X p.sc = (U b).mem := fun b => by unfold bMem; rw [hna]; rfl
    refine join T15 _ _ (fun b => by rw [hbm]; exact hT15 b) (fun b => by simp [upd])
      (fun b => by simp [upd]; exact E.1) (fun b => by simp [upd]; exact E.2)
      (fun b j n1 n3 n5 n7 n8 n9 => by simp [upd, n1, n3, n5, n7, n8, n9])
  refine sBc hT14 hlt 0xb1b8 .GT 0x48#64 0x100c1bc#64 rfl
    (by rw [seq_gt_q851l, decide_eq_false hgt]; rfl) (fun T15 hT15 => ?_)
  have hac : acct X p.sc = true := decide_eq_true ⟨h7, h38, hu0, by omega⟩
  -- cmp w8, #0x63
  refine stF (fun b => (hT15 b).weak) hlt 0xb1bc (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x063#12 false) 0x100c1c0#64
    (fun _ => fsub32 (BitVec.setWidth 64 (bOf X p.sc)) 99#64) rfl
    (fun b => by simp [(hT15 b).regs, (hT15 b).pc, fsub32, upd]) (fun T16 hT16 => ?_)
  have hb8 := (bOf X p.sc).isLt
  -- add w8, w8, #1
  refine stR hT16 hlt 0xb1c0 (.addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 0x001#12 false) 0x100c1c4#64 8#5
    (fun _ => BitVec.ofNat 64 ((bOf X p.sc).toNat + 1)) rfl
    (fun b => by
      rw [Q812Re.t_add32n _ 8#5 8#5 _ (bOf X p.sc).toNat 1 (by rw [(hT16 b).regs]; simp [upd])
        (by omega) rfl rfl rfl, (hT16 b).pc]; rfl) (fun T17 hT17 => ?_)
  -- mov w9, #0xffffff96
  refine stR hT17 hlt 0xb1c4 (.moveWide .W32 .MOVN (.gpr 9#5) 0x0069#16 0) 0x100c1c8#64 9#5
    (fun _ => 0xffffff96#64) rfl (fun b => by simp [(hT17 b).pc]) (fun T18 hT18 => ?_)
  -- csel w8, w9, w8, cs
  refine stR hT18 hlt 0xb1c8 (.condSelect .W32 .CSEL (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .CS) 0x100c1cc#64 8#5
    (fun _ => BitVec.setWidth 64 (if decide (99 ≤ (bOf X p.sc).toNat) = true then 0xffffff96#32 else
      BitVec.ofNat 32 ((bOf X p.sc).toNat + 1))) rfl
    (fun b => by
      have hc : ConditionHolds .CS (T18 b).pstate = decide (99 ≤ (bOf X p.sc).toNat) := by
        rw [(hT18 b).fl _ rfl, b_cs]
      rw [t_csel32 _ 8#5 9#5 8#5 .CS 0xffffff96#32 (BitVec.ofNat 32 ((bOf X p.sc).toNat + 1))
        (by rw [(hT18 b).regs]; simp [upd]) (by rw [(hT18 b).regs]; simp [upd]; exact Q812Re.sw64 _ (by omega))
        rfl rfl rfl, hc, (hT18 b).pc]; rfl) (fun T19 hT19 => ?_)
  -- strb w8, [x3, #0x370]
  have hw1 : ∀ b, Q772.RwN (U b).mem (bAddr p.sc) 1 := fun b => Q812C.rwN_of (hBo b) 1 (by simp)
  refine Q812CF4.sSt hT19 hlt 0xb1cc .B8 (.gpr 8#5) (.Offset (.gpr 3#5) 0x370#64) (bAddr p.sc)
    (fun _ => BitVec.setWidth 64 (if decide (99 ≤ (bOf X p.sc).toNat) = true then 0xffffff96#32 else
      BitVec.ofNat 32 ((bOf X p.sc).toNat + 1))) rfl
    (fun b => by
      simp [(hT19 b).regs, upd, bAddr, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp; omega)
    (fun b => hw1 b) (fun b => by simp [(hT19 b).regs, upd])
    (fun b => Q772.code_write8 _ (hT19 b).code (by have := hw1 b 0 (by decide); simpa using this))
    (fun T20 hT20 => ?_)
  -- b 0x100c200
  refine stJ hT20 hlt 0xb1d0 (.b 0x30#64) 0x100c200#64 rfl
    (fun b => by rw [Q812NF.k_x_b, (hT20 b).pc]; rfl) (fun T21 hT21 => ?_)
  have hbm : ∀ b, bMem (U b).mem X p.sc = (U b).mem.writeSized .B8 (bAddr p.sc)
      (BitVec.setWidth 64 (if decide (99 ≤ (bOf X p.sc).toNat) = true then 0xffffff96#32 else
        BitVec.ofNat 32 ((bOf X p.sc).toNat + 1))) := fun b => by
    unfold bMem; rw [hac, if_pos rfl]; simp only [Mem.writeSized]; congr 1; exact (bnew_eq_q851l _).symm
  refine join T21 _ _ (fun b => by rw [hbm]; exact hT21 b) (fun b => by simp [upd])
    (fun b => by simp [upd]; exact E.1) (fun b => by simp [upd]; exact E.2)
    (fun b j n1 n3 n5 n7 n8 n9 => by simp [upd, n1, n3, n5, n7, n8, n9])


end

end Q812AS.VM.VX
end

theorem solution : type_of% @Q812AS.VM.VX.grpMap_of_q851l_oai := @Q812AS.VM.VX.grpMap_of_q851l_oai
