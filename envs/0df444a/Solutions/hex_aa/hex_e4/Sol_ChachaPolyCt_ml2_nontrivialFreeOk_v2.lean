-- Prove2me | solution 1 for ChachaPolyCt.ml2_nontrivialFreeOk_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T17:23:18.547699+00:00
-- url     : https://prove2.me/submissions/96e97f38-5a35-4a33-acd1-5f410fd20c36

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_87.hex_c1.Thm_Q772_Wrote_isRw_q837l
import Theorems.hex_7b.hex_70.Thm_Q772_Wrote_mono_q837l
import Theorems.hex_27.hex_4b.Thm_Q772_Wrote_trans_q837l
import Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
import Theorems.hex_ae.hex_24.Thm_Q772_code_write64_q837l
import Theorems.hex_e6.hex_23.Thm_Q772_isRw_congr_q837l
import Theorems.hex_44.hex_b0.Thm_Q772_read64_congr_q837l
import Theorems.hex_a2.hex_b7.Thm_Q772_rwN_write64_q837l
import Theorems.hex_b0.hex_86.Thm_Q812CF4_sSt_q837l
import Theorems.hex_92.hex_e0.Thm_Q812Fr2_add_ofNat_add_q837l
import Theorems.hex_cb.hex_2f.Thm_Q812Fr2_len_leBytes32_q837l
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l
import Theorems.hex_12.hex_fa.Thm_Q812L2_SV_cast_q837l
import Theorems.hex_cd.hex_b8.Thm_Q812L2_stJ_q837l
import Theorems.hex_4e.hex_52.Thm_Q812L2_stR_q837l
import Theorems.hex_67.hex_a1.Thm_Q812L2_x_addi_q837l
import Theorems.hex_c9.hex_cd.Thm_Q812NF_nf_of_obl_q837l
import Theorems.hex_d3.hex_1a.Thm_Q812NF_nz6_all_q837l

section
-- module Solutions.Q837L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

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

theorem isRw_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m x) :
    IsRw (m.write8 a v) x := by
  refine ⟨(perm_write8 m a x v).trans h.1, ?_⟩
  by_cases e : x = a
  · subst e
    unfold Mem.metaReadable Mem.write8
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · have h2 := h.2
    unfold Mem.metaReadable at h2 ⊢
    unfold Mem.write8
    simp only [if_neg e]
    exact h2

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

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

theorem rwN_write8 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 8)
    (h : RwN m x n) : RwN (m.write8 a v) x n := fun i hi => isRw_write8 _ _ _ _ (h i hi)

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



theorem rwN_write32 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 32)
    (h : RwN m x n) : RwN (m.write32 a v) x n := by
  unfold Mem.write32
  exact rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ h)))

theorem code_write32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Code m) (ha : RwN m a 4) :
    Code (m.write32 a v) := by
  unfold Mem.write32
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))

theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write64_off (m : Memory) (a x : BitVec 64) (v : BitVec 64) (h : Off x a 8) :
    (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 7) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 6) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 5) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 4) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h4 : i < 32
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h5 : i < 40
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h6 : i < 48
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h7 : i < 56
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  unfold Mem.read64 Mem.write64
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes64 v

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr_q837l (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

end Q772
end

section
-- module Solutions.Q837L.Q772.Exec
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

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

theorem exec_adrp (s : State) (d : BitVec 5) (off pcv v : BitVec 64) (hd : (d == 31#5) = false)
    (hpc : s.pc = pcv) (h : (pcv &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hpc; subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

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
-- module Solutions.Q837L.Q772.Wrote
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw_q837l (hx i hi)

theorem vmMeta_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    obtain ⟨hp, hr⟩ := h
    unfold Mem.perm at hp
    unfold Mem.metaReadable at hr
    unfold Mem.vmMeta Mem.write8
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> rw [hc] at hp hr <;> simp at hp
    simp only [Option.some.injEq]
    have : w.lazyFree = false := by
      simp only [VmMeta.readable, Bool.not_eq_true'] at hr
      exact hr
    show { w with lazyFree := false } = w
    rw [← this]
  · exact vmMeta_write8_ne m a x v e

theorem Wrote.w8 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 8) (ha : A a)
    (h : IsRw m a) : Wrote A m (m.write8 a v) :=
  ⟨fun x => perm_write8 m a x v, fun x => vmMeta_write8 m a x v h, fun x hx => by
    rw [read8_write8, if_neg]
    intro e; exact hx (e ▸ ha)⟩

theorem Wrote.next {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {n i : Nat}
    (w : Wrote A m m') (ha : InSet A a n) (h : RwN m a n) (hi : i < n) (v : BitVec 8) :
    Wrote A m (m'.write8 (a + BitVec.ofNat 64 i) v) :=
  w.trans_q837l (Wrote.w8 v (ha i hi) (w.isRw_q837l (h i hi)))

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _


end Q772
end

section
-- module Solutions.Q837L.Q812.Wrap2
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

theorem e_nil (u u' : State) (i : Instr) (hd : u.dit = true) (hcov : isDitCovered i = true)
    (hb : instEffectsBase u u' i = []) : instEffects u u' i = [] := by
  unfold instEffects; rw [hd, hcov]; exact hb

/-! ## The states of the prefix -/

/-! ## What the stack writes keep -/

/-! ## `realloc(NULL, n)` -/

end Q812W2
end

section
-- module Solutions.Q837L.Q812.Calloc1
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

theorem fsub64_z (x y : BitVec 64) : (fsub64 x y).z = decide (x = y) := by
  unfold fsub64 AddWithCarry64
  simp only
  by_cases h : x = y
  · subst h; simp
    bv_omega
  · simp [h]
    bv_omega

theorem se33 (x : BitVec 64) (hx : x.toNat < 2^31) :
    (BitVec.signExtend 33 (BitVec.setWidth 32 x)).toNat = x.toNat := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem fsub32_ge (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ((fsub32 x y).n == (fsub32 x y).v) = decide (y.toNat ≤ x.toNat) := by
  unfold fsub32 AddWithCarry32
  simp only [BitVec.msb_eq_decide]
  simp [se33 x hx, se33 y hy]
  by_cases h : y.toNat ≤ x.toNat
  · have h1 : (1 + (4294967295 - y.toNat % 4294967296 + x.toNat % 4294967296)) % 4294967296
        < 2147483648 := by omega
    have h2 : (1 + (8589934591 - y.toNat + x.toNat)) % 8589934592 < 4294967296 := by omega
    simp [h, Nat.not_le.mpr h1, Nat.not_le.mpr h2]
  · have h1 : 2147483648 ≤ (1 + (4294967295 - y.toNat % 4294967296 + x.toNat % 4294967296))
        % 4294967296 := by omega
    have h2 : 4294967296 ≤ (1 + (8589934591 - y.toNat + x.toNat)) % 8589934592 := by omega
    simp [h, h1, h2]

theorem fsub32_z (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    (fsub32 x y).z = decide (x.toNat = y.toNat) := by
  unfold fsub32 AddWithCarry32
  simp
  by_cases h : x.toNat = y.toNat
  · simp [h]; bv_omega
  · simp [h]; bv_omega


theorem c_gt32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .GT (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_ge x y hx hy, fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

theorem c_le32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .LE (fsub32 x y) = decide (x.toNat ≤ y.toNat) := by
  have := c_gt32 x y hx hy
  simp only [ConditionHolds] at this ⊢
  rw [this]; by_cases h : x.toNat ≤ y.toNat <;> simp [h] <;> omega

theorem c_eq64 (x y : BitVec 64) : ConditionHolds .EQ (fsub64 x y) = decide (x = y) := by
  simp only [ConditionHolds, fsub64_z]

theorem c_eq_log (r : BitVec 64) : ConditionHolds .EQ (flog r) = decide (r = 0#64) := by
  simp only [ConditionHolds, flog]
  by_cases h : r = 0#64
  · subst h; rfl
  · simp [h]

end Q812C
end

section
-- module Solutions.Q837L.Q812.Calloc2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: the leaf `__malloc_allzerop` (`0x100cbb4`–`0x100cd20`)

On a block `P` whose in-band header and group `meta` are as `mallocng` lays them out, the leaf
returns `1` exactly when the block's group is individually mapped (size class 63) or a trimmed
single-slot group, and `0` otherwise, reading only the header, the `meta`, the `meta_area` check
word, the secret and the size-class table.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized


theorem v1 (hb : BitVec 8) : BitVec.setWidth 64 hb &&& 31#64 = BitVec.ofNat 64 (hb.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and]
  have := hb.isLt
  rw [show (31 : Nat) = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem v_sc (F16 : BitVec 16) :
    BitVec.setWidth 64 F16 >>> 6 &&& 63#64 = BitVec.ofNat 64 (F16.toNat / 64 % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (63 : Nat) = 2^6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := F16.isLt
  omega

theorem and_page (n : Nat) (hn : n < 2^64) : n &&& 18446744073709547520 = n / 4096 * 4096 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (18446744073709547520 : Nat) = (2^52 - 1) * 2^12 by rfl,
    show (4096 : Nat) = 2^12 by rfl, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : 12 ≤ i
  · simp only [h, decide_true, Bool.true_and, show i - 12 + 12 = i by omega]
    by_cases h2 : i - 12 < 52
    · simp [h2]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, this]
  · simp [h]
theorem toNat_page (F : BitVec 64) : (F &&& 0xfffffffffffff000#64).toNat = F.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]; exact and_page _ F.isLt

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  unfold AddWithCarry32; simp; bv_omega
theorem se32 (n : Nat) (h : n < 2^31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

end Q812C
end

section
-- module Solutions.Q837L.Q812.Frame2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem mul_succ_le {k i S : Nat} (h : k < i) : k * S + S ≤ i * S := by
  have := Nat.mul_le_mul_right S (show k + 1 ≤ i by omega)
  rw [Nat.succ_mul] at this; exact this

theorem slot_sep_nat {S k k' o r o' r' y : Nat} (h1 : 16 * o + r + 4 ≤ S)
    (h2 : 16 * o' + r' + 4 ≤ S) (hy1 : 16 + k * S + 16 * o ≤ y) (hy2 : y < 16 + k * S + 16 * o + r)
    (hy3 : 16 + k' * S + 16 * o' ≤ y) (hy4 : y < 16 + k' * S + 16 * o' + r') : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := mul_succ_le (S := S) h; omega
  · exact h
  · have := mul_succ_le (S := S) h; omega

theorem slot_region_nat {S i k o r y : Nat} (h : 16 * o + r + 4 ≤ S) (hy1 : 12 + i * S ≤ y)
    (hy2 : y < 12 + i * S + S) (hk : k ≠ i) :
    ¬ (16 + k * S + 16 * o ≤ y ∧ y < 16 + k * S + 16 * o + r) := by
  rcases Nat.lt_or_gt_of_ne hk with h' | h'
  · have := mul_succ_le (S := S) h'; omega
  · have := mul_succ_le (S := S) h'; omega

/-! ## Geometry of groups -/

theorem si_wf {st : MallocngState} (hsi : StateInv st) : ∀ g ∈ st.groups, GroupWf st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_parent {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
    ∃ pg ∈ st.groups, pg.groupId = pid ∧
      ∃ (h : pidx < pg.slots.length) (preq off : Nat),
        pg.slots[pidx]'h = .nestedGroup g.groupId preq off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_metaAreas {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_freeMeta {st : MallocngState} (hsi : StateInv st) :
    ∀ m ∈ st.freeMetaRing, m ≠ 0#64 ∧ ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem sizeClassUnits_pos : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc := by decide

theorem gfacts {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) : GFacts g := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _, h12, h13, _, _, _, h17, _, _, _, _, _, _, h24⟩ := hwf
  refine ⟨?_, h17, ?_, ?_, ?_, ?_⟩
  · unfold GroupDesc.stride groupStride
    rcases h9 with h9 | h9
    · simp only [h9, if_true]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have := hc.2; omega
      · have := sizeClassUnits_pos _ h9
        unfold sizeClassStride UNIT; omega
    · have := (h10 h9).2.1
      simp only [h9, MMAP_SC]; simp
      omega
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.1; omega
    · rename_i hp; exact (h13 (by omega)).2.1
  · intro hp; unfold fpLen; simp only [hp, if_true]; exact (h12 hp).2.2.2.1
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.2; unfold PURE_USER_VA_LIMIT at this; omega
    · rename_i hp; have := (h13 (by omega)).2.2; unfold PURE_USER_VA_LIMIT at this; omega
  · intro k hk o r hs
    have := h24 k hk
    revert this hs
    cases g.slots[k] with
    | free _ => intro hs _; simp [slotInt] at hs
    | userAlloc aid req off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1
    | nestedGroup cid preq off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1


theorem wf_slot {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) :
    ∀ (idx : Nat) (hidx : idx < g.slots.length),
    let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
    match g.slots[idx]'hidx with
    | .free _ => bitSet = true
    | .userAlloc aid req off =>
        bitSet = false ∧
        aid < st.nextAllocId ∧
        off ≤ 255 ∧
        16 * off + req + 4 ≤ g.stride ∧
        (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
        (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
    | .nestedGroup cgid preq off =>
        bitSet = false ∧
        g.sc < 48 ∧
        off ≤ 255 ∧
        16 * off + preq + 4 ≤ g.stride ∧
        ∃ cg ∈ st.groups,
          cg.groupId = cgid ∧
          cg.sc < g.sc ∧
          cg.mapPages = 0 ∧
          cg.parentSlot = some (g.groupId, idx) ∧
          cg.nestingDepth = g.nestingDepth + 1 ∧
          cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
          preq = cg.nestedBytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h24⟩ := hwf
  exact h24

theorem isChild_of_slot {st : MallocngState} (hsi : StateInv st) {p : GroupDesc}
    (hp : p ∈ st.groups) {idx : Nat} (hidx : idx < p.slots.length) {cid preq off : Nat}
    (hs : p.slots[idx] = .nestedGroup cid preq off) : ∃ c, IsChild st p c ∧ c.groupId = cid := by
  have h := wf_slot (si_wf hsi p hp) idx hidx
  simp only [hs] at h
  obtain ⟨_, _, _, hb, cg, hcg, hid, _, hmp, _, hdep, haddr, hpreq⟩ := h
  subst hpreq; subst hid
  exact ⟨cg, ⟨hp, hcg, hmp, hdep, idx, hidx, off, hs, hb, haddr⟩, rfl⟩

theorem parent_of {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (h0 : g.mapPages = 0) : ∃ p, IsChild st p g := by
  have hwf := si_wf hsi g hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _⟩ := hwf
  cases hps : g.parentSlot with
  | none => have := h11.1 hps; omega
  | some ps =>
    obtain ⟨pid, pidx⟩ := ps
    obtain ⟨pg, hpg, _, hidx, preq, off, hs⟩ := si_parent hsi g hg pid pidx hps
    obtain ⟨c, hc, hcid⟩ := isChild_of_slot hsi hpg hidx hs
    have : c = g := nodup_map_inj (si_ids hsi) hc.2.1 hg hcid
    subst this; exact ⟨pg, hc⟩

theorem slotAddr_toNat {st : MallocngState} (hsi : StateInv st) {g : GroupDesc}
    (hg : g ∈ st.groups) {k : Nat} (hk : k < g.slots.length) (o : Nat) (ho : 16 * o + 4 ≤ g.stride) :
    (g.slotAddr k + BitVec.ofNat 64 (16 * o)).toNat = g.groupAddr.toNat + (16 + k * g.stride + 16 * o) := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp; have := F.bound
  unfold GroupDesc.slotAddr
  rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l]
  omega

theorem slotInt_fp {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k : Nat} (hk : k < g.slots.length) {o r : Nat} (hor : 16 * o + r + 4 ≤ g.stride)
    {a : BitVec 64} : InSlotInt g k o r a → InFp g a := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp
  unfold InSlotInt InFp InRange; omega

theorem child_geom {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c) :
    ∃ idx, ∃ hidx : idx < p.slots.length, ∃ off,
      p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
      16 * off + c.nestedBytes + 4 ≤ p.stride ∧
      ∀ a, InFp c a ↔ InSlotInt p idx off c.nestedBytes a := by
  obtain ⟨hp, _, hmp, _, idx, hidx, off, hs, hb, haddr⟩ := hc
  refine ⟨idx, hidx, off, hs, hb, fun a => ?_⟩
  have h1 := slotAddr_toNat hsi hp hidx off (by omega)
  rw [← haddr] at h1
  have : fpLen c = c.nestedBytes := by unfold fpLen; simp [hmp]
  unfold InFp InSlotInt InRange; rw [this, h1]

theorem fp_child {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c)
    {a : BitVec 64} (ha : InFp c a) : InFp p a := by
  obtain ⟨idx, hidx, off, _, hb, hiff⟩ := child_geom hsi hc
  exact slotInt_fp hsi hc.1 hidx hb ((hiff a).1 ha)

theorem anc_fp {st : MallocngState} (hsi : StateInv st) {c h : GroupDesc} (hch : Anc st c h)
    {a : BitVec 64} (ha : InFp h a) : InFp c a := by
  induction hch with
  | child hc => exact fp_child hsi hc ha
  | step hc _ ih => exact fp_child hsi hc (ih ha)

theorem anc_trans {st : MallocngState} {p c h : GroupDesc} (hpc : Anc st p c) (hch : IsChild st c h) :
    Anc st p h := by
  induction hpc with
  | child hc => exact .step hc (.child hch)
  | step hc _ ih => exact .step hc (ih hch)

theorem slot_sep {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k k' o r o' r' : Nat} (hk : k < g.slots.length) (hk' : k' < g.slots.length)
    (h1 : 16 * o + r + 4 ≤ g.stride) (h2 : 16 * o' + r' + 4 ≤ g.stride) {a : BitVec 64}
    (ha : InSlotInt g k o r a) (ha' : InSlotInt g k' o' r' a) : k = k' := by
  unfold InSlotInt at ha ha'
  exact slot_sep_nat (y := a.toNat - g.groupAddr.toNat) h1 h2 (by omega) (by omega) (by omega)
    (by omega)

theorem children_eq {st : MallocngState} (hsi : StateInv st) {p c₁ c₂ : GroupDesc}
    (h₁ : IsChild st p c₁) (h₂ : IsChild st p c₂) {a : BitVec 64} (ha₁ : InFp c₁ a)
    (ha₂ : InFp c₂ a) : c₁ = c₂ := by
  obtain ⟨i₁, hi₁, o₁, hs₁, hb₁, hiff₁⟩ := child_geom hsi h₁
  obtain ⟨i₂, hi₂, o₂, hs₂, hb₂, hiff₂⟩ := child_geom hsi h₂
  have := slot_sep hsi h₁.1 hi₁ hi₂ hb₁ hb₂ ((hiff₁ a).1 ha₁) ((hiff₂ a).1 ha₂)
  subst this
  rw [hs₁] at hs₂
  injection hs₂ with hid
  exact nodup_map_inj (si_ids hsi) h₁.2.1 h₂.2.1 hid

theorem anc_dec {st : MallocngState} {p h : GroupDesc} (hph : Anc st p h) :
    ∃ c, IsChild st p c ∧ (c = h ∨ Anc st c h) := by
  cases hph with
  | child hc => exact ⟨_, hc, .inl rfl⟩
  | step hc hch => exact ⟨_, hc, .inr hch⟩

theorem fp_top_eq {g : GroupDesc} (hp : 0 < g.mapPages) {a : BitVec 64} :
    InFp g a ↔ InRange g.groupAddr (g.mapPages * 4096) a := by
  unfold InFp fpLen; simp [hp]

theorem tri_step {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} {g h : GroupDesc}
    (IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
      g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
      InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g')
    (hg : g ∈ st.groups) (hh : h ∈ st.groups) (h0 : h.mapPages = 0) (hga : InFp g a)
    (hha : InFp h a) : g = h ∨ Anc st g h ∨ Anc st h g := by
  obtain ⟨p, hp⟩ := parent_of hsi hh h0
  have hpa : InFp p a := fp_child hsi hp hha
  by_cases hgp : g = p
  · subst hgp; exact .inr (.inl (.child hp))
  rcases IH g p hg hp.1 (by have := hp.2.2.2.1; omega) hga hpa with h1 | h1 | h1
  · exact absurd h1 hgp
  · exact .inr (.inl (anc_trans h1 hp))
  · obtain ⟨c, hc, hcg⟩ := anc_dec h1
    have hca : InFp c a := by
      rcases hcg with rfl | hcg
      · exact hga
      · exact anc_fp hsi hcg hga
    have : c = h := children_eq hsi hc hp hca hha
    subst this
    rcases hcg with rfl | hcg
    · exact .inl rfl
    · exact .inr (.inr hcg)

theorem tri {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsi : StateInv st)
    (hsep : MSep env st rs) {a : BitVec 64} :
    ∀ n, ∀ g h, g ∈ st.groups → h ∈ st.groups → g.nestingDepth + h.nestingDepth < n →
      InFp g a → InFp h a → g = h ∨ Anc st g h ∨ Anc st h g := by
  intro n
  induction n with
  | zero => intro g h _ _ hlt; omega
  | succ n ih =>
    intro g h hg hh hlt hga hha
    have IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
        g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
        InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
      fun g' h' hg' hh' hl => ih g' h' hg' hh' (by omega)
    by_cases h0 : h.mapPages = 0
    · exact tri_step hsi IH hg hh h0 hga hha
    by_cases g0 : g.mapPages = 0
    · have IH' : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
          g'.nestingDepth + h'.nestingDepth < h.nestingDepth + g.nestingDepth →
          InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
        fun g' h' hg' hh' hl => IH g' h' hg' hh' (by omega)
      rcases tri_step hsi IH' hh hg g0 hha hga with h1 | h1 | h1
      · exact .inl h1.symm
      · exact .inr (.inr h1)
      · exact .inr (.inl h1)
    · left
      refine Classical.byContradiction fun hne => ?_
      have hid : g.groupId ≠ h.groupId := fun e => hne (nodup_map_inj (si_ids hsi) hg hh e)
      exact hsep.2.1 g hg h hh (by omega) (by omega) hid a ((fp_top_eq (by omega)).1 hga)
        ((fp_top_eq (by omega)).1 hha)

theorem fp_top {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n → InFp g a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of hsi hg h0
      exact ih p hp.1 (by have := hp.2.2.2.1; omega) (fp_child hsi hp ha)
    · exact ⟨g, hg, by omega, (fp_top_eq (by omega)).1 ha⟩


/-! ## User blocks -/

theorem mem_userBlocks {st : MallocngState} {e : BitVec 64 × Nat} (he : e ∈ userBlocks st) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ e = (h.slotAddr j + BitVec.ofNat 64 (16 * off), req) := by
  unfold userBlocks at he
  rw [List.mem_flatMap] at he
  obtain ⟨h, hh, he⟩ := he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨sl, j⟩, hx, hfx⟩ := he
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hx
  obtain ⟨hj, hsl⟩ := hx
  cases sl with
  | free _ => simp at hfx
  | nestedGroup _ _ _ => simp at hfx
  | userAlloc aid req off =>
    simp only [Option.some.injEq] at hfx
    exact ⟨h, hh, j, hj, aid, req, off, hsl, hfx.symm⟩

theorem live_slot {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ 16 * off + req + 4 ≤ h.stride ∧
      InSlotInt h j off req a := by
  obtain ⟨e, he, hr⟩ := ha
  obtain ⟨h, hh, j, hj, aid, req, off, hs, rfl⟩ := mem_userBlocks ((List.Perm.mem_iff habs).1 he)
  have F := gfacts (si_wf hsi h hh)
  have hb := F.slot j hj off req (by rw [hs]; rfl)
  refine ⟨h, hh, j, hj, aid, req, off, hs, hb, ?_⟩
  have := slotAddr_toNat hsi hh hj off (by omega)
  unfold InRange at hr; unfold InSlotInt; simp only at hr; omega

theorem live_top {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) : InTopGroup st a := by
  obtain ⟨h, hh, j, hj, _, _, _, _, hb, hin⟩ := live_slot hsi habs ha
  exact fp_top hsi _ h hh (Nat.lt_succ_self _) (slotInt_fp hsi hh hj hb hin)

theorem meta_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {a : BitVec 64}
    (ha : InMetaArea st a) : ¬ InLive L a := by
  intro hl
  have ht := live_top hsi habs hl
  have h3 := hsep.2.2.1 a ht
  rcases hsep.2.2.2.2.2.1 a ha with h | h
  · exact h3.1 h
  · exact h3.2 h

theorem frame_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {g : GroupDesc}
    (hg : g ∈ st.groups) {y : Nat} (hy : y < fpLen g) (hn : NIX g y) :
    ¬ InLive L (g.groupAddr + BitVec.ofNat 64 y) ∧ InTopGroup st (g.groupAddr + BitVec.ofNat 64 y) := by
  have F := gfacts (si_wf hsi g hg)
  have hyN : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
    toNat_add_ofNat_q837l _ _ (by have := F.bound; omega)
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [hyN]; omega
  refine ⟨fun hl => ?_, fp_top hsi _ g hg (Nat.lt_succ_self _) hfp⟩
  obtain ⟨h, hh, j, hj, aid, req, off, hs, hb, hin⟩ := live_slot hsi habs hl
  have hfh := slotInt_fp hsi hh hj hb hin
  rcases tri hsi hsep _ g h hg hh (Nat.lt_succ_self _) hfp hfh with e | e | e
  · subst e
    refine hn j hj off req (by rw [hs]; rfl) ?_
    unfold InSlotInt at hin; rw [hyN] at hin; omega
  · obtain ⟨c, hc, hch⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hch with rfl | hch
      · exact hfh
      · exact anc_fp hsi hch hfh
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have := (hiff _).1 hca
    refine hn k hk o c.nestedBytes (by rw [hsk]; rfl) ?_
    unfold InSlotInt at this; rw [hyN] at this; omega
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp
      · exact anc_fp hsi hcg hfp
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have hkj := slot_sep hsi hh hk hj hbk hb ((hiff _).1 hca) hin
    subst hkj
    rw [hs] at hsk; cases hsk


/-! ## Memory transfer -/

theorem metaReadable_eq {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h; unfold Mem.metaReadable
  rcases hc : m.cells a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases hc' : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;> simp_all

theorem isRw_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} (h : IsRw m a) : IsRw m' a := by
  unfold IsRw at *; rw [(hp a).1, metaReadable_eq (hp a).2]; exact h

theorem isReadable_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} (h : IsReadable m a) :
    IsReadable m' a := by
  unfold IsReadable at *; rw [(hp a).1, metaReadable_eq (hp a).2]; exact h

theorem rwAt_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} {n : Nat} (h : RwAt m a n) :
    RwAt m' a n := fun i hi => isRw_tr hp (h i hi)

theorem bytesAt_tr {m m' : Memory} (hp : PV m m') {P : BitVec 64 → Prop}
    (hP : ∀ a, P a → m'.read8 a = m.read8 a) {a : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, P (a + BitVec.ofNat 64 i)) (hb : BytesAt m a bs) : BytesAt m' a bs := by
  intro i hi
  obtain ⟨h1, h2⟩ := hb i hi
  exact ⟨isRw_tr hp h1, by rw [hP _ (h i hi)]; exact h2⟩

theorem bytesAt_off {m m' : Memory} (hp : PV m m') (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → m'.read8 (G + BitVec.ofNat 64 y) = m.read8 (G + BitVec.ofNat 64 y))
    (x : Nat) {bs : List (BitVec 8)} (h : ∀ i < bs.length, Q (x + i))
    (hb : BytesAt m (G + BitVec.ofNat 64 x) bs) : BytesAt m' (G + BitVec.ofNat 64 x) bs :=
  bytesAt_tr hp (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨x + i, h i hi, add_ofNat_add_q837l _ _ _⟩) hb

theorem bytesAt_off0 {m m' : Memory} (hp : PV m m') (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → m'.read8 (G + BitVec.ofNat 64 y) = m.read8 (G + BitVec.ofNat 64 y))
    {bs : List (BitVec 8)} (h : ∀ i < bs.length, Q i)
    (hb : BytesAt m G bs) : BytesAt m' G bs :=
  bytesAt_tr hp (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨i, h i hi, rfl⟩) hb

theorem readLe_congr {m m' : Memory} :
    ∀ n (a : BitVec 64), (∀ j < n, m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) →
      readLe m' a n = readLe m a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold readLe
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have e : ∀ j, a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := fun j => by bv_omega
    have hr : readLe m' (a + 1#64) n = readLe m (a + 1#64) n := by
      apply readLe_congr n (a + 1#64)
      intro j hj
      have := h (j + 1) (by omega)
      rw [e, this]
    rw [h0, hr]

theorem len_leBytes16 (v : BitVec 16) : (leBytes16 v).length = 2 := rfl

/-! ## Groups in memory -/

theorem SR_nix {g : GroupDesc} (F : GFacts g) {idx : Nat} (hidx : idx < g.slots.length) {y : Nat}
    (h : SR g idx (g.slots[idx]) y) : y < fpLen g ∧ NIX g y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; omega)
    have := F.fp; omega
  · intro k hk o r hs
    by_cases hki : k = idx
    · subst hki; exact h3 o r hs
    · exact slot_region_nat (F.slot k hk o r hs) h1 h2 hki

theorem nix_lt12 {g : GroupDesc} {y : Nat} (hy : y < 12) : NIX g y := by
  intro k hk o r _ h; omega

theorem nix_end {g : GroupDesc} (F : GFacts g) : NIX g (12 + (g.lastIdx + 1) * g.stride) := by
  intro k hk o r hs h
  have := F.slot k hk o r hs
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  omega

theorem sa_sub4 (g : GroupDesc) (idx : Nat) :
    g.slotAddr idx - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off_sub4 (g : GroupDesc) (idx o : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 (16 * o) - 4#64 =
      g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride + 16 * o) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off (g : GroupDesc) (idx x : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 x = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + x) := by
  unfold GroupDesc.slotAddr; rw [add_ofNat_add_q837l]

theorem se_sub5 (g : GroupDesc) (idx : Nat) :
    g.slotEndAddr idx - 5#64 = g.groupAddr + BitVec.ofNat 64 (7 + idx * g.stride + g.stride) := by
  unfold GroupDesc.slotEndAddr; rw [Nat.succ_mul]; bv_omega

theorem prefix_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} {idx o : Nat}
    (ho : 16 * o + 4 ≤ g.stride) {hdr : List (BitVec 8)} (hlen : hdr.length = 4)
    (hb : ∀ y, 12 + idx * g.stride ≤ y → y < 16 + idx * g.stride + 16 * o →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotPrefixRep m (g.slotAddr idx) o hdr) : SlotPrefixRep m' (g.slotAddr idx) o hdr := by
  have hb' : ∀ y, (12 + idx * g.stride ≤ y ∧ y < 16 + idx * g.stride + 16 * o) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  unfold SlotPrefixRep at *
  split
  · rename_i h0
    rw [if_pos h0, sa_sub4] at h; rw [sa_sub4]
    exact bytesAt_off hp _ hb' _ (fun i hi => by rw [hlen] at hi; omega) h
  · rename_i h0
    rw [if_neg h0, sa_sub4, sa_off_sub4] at h; rw [sa_sub4, sa_off_sub4]
    exact ⟨bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes16] at hi; omega) h.1,
      bytesAt_off hp _ hb' _ (fun i hi => by rw [hlen] at hi; omega) h.2⟩

theorem suffix_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} {idx o r : Nat}
    (hor : 16 * o + r + 4 ≤ g.stride)
    (hb : ∀ y, 16 + idx * g.stride + (16 * o + r) ≤ y → y < 12 + idx * g.stride + g.stride →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotSuffixRep m (g.slotAddr idx + BitVec.ofNat 64 (16 * o + r)) (g.slotEndAddr idx)
      ((g.stride - 4) - (16 * o + r))) :
    SlotSuffixRep m' (g.slotAddr idx + BitVec.ofNat 64 (16 * o + r)) (g.slotEndAddr idx)
      ((g.stride - 4) - (16 * o + r)) := by
  have hb' : ∀ y, (16 + idx * g.stride + (16 * o + r) ≤ y ∧ y < 12 + idx * g.stride + g.stride) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  unfold SlotSuffixRep at *
  rw [sa_off, se_sub5] at *
  split
  · trivial
  · rename_i h0; rw [if_neg h0] at h
    split
    · rename_i h1; rw [if_pos h1] at h
      exact bytesAt_off hp _ hb' _ (fun i hi => by simp at hi; omega) h
    · rename_i h1; rw [if_neg h1] at h
      split
      · rename_i h2; rw [if_pos h2] at h
        exact bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32_q837l] at hi; omega) h
      · rename_i h2; rw [if_neg h2] at h
        exact ⟨bytesAt_off hp _ hb' _ (fun i hi => by simp at hi; omega) h.1,
          bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32_q837l] at hi; omega) h.2⟩


theorem slotRep_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g) {idx : Nat}
    (hidx : idx < g.slots.length)
    (hb : ∀ y, SR g idx (g.slots[idx]) y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotRep m g (g.slots[idx]) idx) : SlotRep m' g (g.slots[idx]) idx := by
  have hbnd := F.slot idx hidx
  have hS := F.stride
  generalize g.slots[idx] = sl at hb h hbnd ⊢
  cases sl with
  | free hdr =>
    cases hdr with
    | none =>
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_off hp _ hb _ (fun i hi => ⟨by omega, by simp at hi; omega,
        fun o r hs => by simp [slotInt] at hs⟩) h
    | some p =>
      obtain ⟨b3, off16⟩ := p
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_off hp _ hb _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega,
        fun o r hs => by simp [slotInt] at hs⟩) h
  | userAlloc aid req off =>
    have hor := hbnd off req rfl
    dsimp only [SlotRep] at h ⊢
    refine ⟨prefix_tr hp (by omega) (by simp [ibHeaderBytes, len_leBytes16])
      (fun y h1 h2 => hb y ⟨h1, by omega, fun o r hs hc => ?_⟩) h.1,
      suffix_tr hp hor (fun y h1 h2 => hb y ⟨by omega, h2, fun o r hs hc => ?_⟩) h.2⟩
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
  | nestedGroup cid preq off =>
    have hor := hbnd off preq rfl
    dsimp only [SlotRep] at h ⊢
    refine ⟨prefix_tr hp (by omega) (by simp [len_leBytes16])
      (fun y h1 h2 => hb y ⟨h1, by omega, fun o r hs hc => ?_⟩) h.1,
      suffix_tr hp hor (fun y h1 h2 => hb y ⟨by omega, h2, fun o r hs hc => ?_⟩) h.2⟩
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega

theorem groupRep_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → NIX g y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y))
    (h : GroupRep m g) : GroupRep m' g := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hb' : ∀ y, (y < fpLen g ∧ NIX g y) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  have hfp := F.fp
  have hS := F.stride
  refine ⟨bytesAt_off0 hp _ hm (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h1,
    bytesAt_off hp _ hm 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h2,
    bytesAt_off hp _ hm 16 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h3,
    bytesAt_off hp _ hm 24 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h4,
    bytesAt_off hp _ hm 28 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h5,
    bytesAt_off hp _ hm 32 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by
      rw [len_leBytes64_q837l] at hi; exact ⟨by omega, nix_lt12 (by omega)⟩) h7,
    isRw_tr hp h8, ?_, rwAt_tr hp h10, ?_, ?_, ?_⟩
  · rw [hb 8 (by omega) (nix_lt12 (by omega))]; exact h9
  · intro idx hidx
    exact slotRep_tr hp F hidx (fun y hy => hb y (SR_nix F hidx hy).1 (SR_nix F hidx hy).2)
      (h11 idx hidx)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    refine ⟨bytesAt_off hp _ hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
    simp at hi; subst hi; simp only [Nat.add_zero]
    exact ⟨by have := F.top hpos; omega, nix_end F⟩
  · intro h0 hlt
    refine bytesAt_off hp _ hb' _ (fun i hi => ?_) (h13 h0 hlt)
    simp at hi; subst hi; simp only [Nat.add_zero]
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact ⟨by omega, nix_end F⟩


/-! ## The context and `meta` areas -/

theorem ctxRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState}
    (hs : ∀ a, HeapStatic a → m'.read8 a = m.read8 a) (h : CtxRep m st) : CtxRep m' st := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨bytesAt_tr hp hs ?_ c1, bytesAt_tr hp hs ?_ c2, bytesAt_tr hp hs ?_ c3,
    bytesAt_tr hp hs ?_ c4, bytesAt_tr hp hs ?_ c5, bytesAt_tr hp hs ?_ c6, bytesAt_tr hp hs ?_ c7,
    bytesAt_tr hp hs ?_ c8, bytesAt_tr hp hs ?_ c9, bytesAt_tr hp hs ?_ c10,
    bytesAt_tr hp hs ?_ c11, fun sc hsc => bytesAt_tr hp hs ?_ (c12 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c13 sc hsc), fun sc hsc => bytesAt_tr hp hs ?_ (c14 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c15 sc hsc), bytesAt_tr hp hs ?_ c16,
    bytesAt_tr hp hs ?_ c17, bytesAt_tr hp hs ?_ c18, bytesAt_tr hp hs ?_ c19,
    bytesAt_tr hp hs ?_ c20⟩
  all_goals
    intro i hi
    simp only [len_leBytes64_q837l, len_leBytes32_q837l, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    bv_omega

theorem inMeta_of {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

theorem metaAreaRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInv st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of hsi hma hy)
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨rwAt_tr hp h1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h2,
    fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (h3 hn),
    bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h4⟩

theorem freeMetaRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInv st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) {i : Nat} (h : FreeMetaRep m st.freeMetaRing i x) :
    FreeMetaRep m' st.freeMetaRing i x := by
  obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of hsi hma hy)
  obtain ⟨h1, h2⟩ := h
  rw [add_ofNat_add_q837l] at h2
  refine ⟨bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h1, ?_⟩
  rw [add_ofNat_add_q837l]
  exact bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h2

/-! ## The `auxv` clauses -/

theorem auxv_clause_tr {m m' : Memory} (C : BitVec 64 → Nat → Prop) (D : Nat → Prop)
    (auxv : BitVec 64) (len : Nat)
    (hlibc : readLe m' (libcAddr + 8#64) 8 = readLe m (libcAddr + 8#64) 8)
    (x1 : readLe m (libcAddr + 8#64) 8 = auxv.toNat)
    (x4 : readLe m (auxv + BitVec.ofNat 64 (16 * len)) 8 = 0)
    (hr : ∀ y, y + 8 ≤ 16 * (len + 1) →
      readLe m' (auxv + BitVec.ofNat 64 y) 8 = readLe m (auxv + BitVec.ofNat 64 y) 8)
    (H : ∀ (auxv : BitVec 64) (k rnd : Nat), readLe m (libcAddr + 8#64) 8 = auxv.toNat →
      (∀ i < k, readLe m (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
      C auxv k ∧ (readLe m (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
        readLe m (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd → D rnd)) :
    ∀ (auxv : BitVec 64) (k rnd : Nat), readLe m' (libcAddr + 8#64) 8 = auxv.toNat →
      (∀ i < k, readLe m' (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
      C auxv k ∧ (readLe m' (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
        readLe m' (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd → D rnd) := by
  intro auxv' k rnd h1 h2
  have hav : auxv' = auxv := BitVec.eq_of_toNat_eq (by rw [← h1, hlibc, x1])
  subst hav
  have hk : k ≤ len := by
    refine Nat.le_of_not_lt (fun hlt => h2 len hlt ?_)
    rw [hr _ (by omega)]; exact x4
  have h2' : ∀ i < k, readLe m (auxv' + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 := by
    intro i hi; rw [← hr _ (by omega)]; exact h2 i hi
  obtain ⟨c1, c2⟩ := H auxv' k rnd x1 h2'
  refine ⟨c1, fun h3 h4 => c2 ?_ ?_⟩
  · rw [← hr _ (by omega)]; exact h3
  · rw [← hr _ (by omega)]; exact h4


/-! ## Static bytes -/

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InImage, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at *
  bv_omega

theorem libc_image {a : BitVec 64} (h : InRange libcAddr 0x68 a) : InImage a := by
  simp only [InImage, InRange, libcAddr] at *
  bv_omega

theorem libc_in (j : Nat) (x : Nat) (h : x + j < 0x68) :
    InRange libcAddr 0x68 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := by
  simp only [InRange, libcAddr]; bv_omega

end Q812Fr2
end

section
-- module Solutions.Q837L.Q812.Calloc3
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

theorem or8 (a x : Nat) : a * 2 ^ 8 ||| x % 2 ^ 8 = a * 2 ^ 8 + x % 2 ^ 8 := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]

theorem le32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem le64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem rwN_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (n : Nat) (hn : n ≤ bs.length) : Q772.RwN m a n := fun i hi => (h i (by omega)).1

theorem u64_read {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read64 a = v ∧ m.canRead a 8 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 8 (Nat.le_refl _))⟩
  unfold Mem.read64
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2,
    (h 4 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 5 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 6 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 7 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le64 v

theorem u32_read {m : Memory} {a : BitVec 64} {v : BitVec 32} (h : U32At m a v) :
    m.read32 a = v ∧ m.canRead a 4 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 4 (Nat.le_refl _))⟩
  unfold Mem.read32
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le32 v

theorem u8_read {m : Memory} {a : BitVec 64} {v : BitVec 8} {bs : List (BitVec 8)}
    (h : BytesAt m a (v :: bs)) : m.read8 a = v ∧ m.canRead a 1 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 1 (by simp))⟩
  have := (h 0 (by simp)).2
  rw [show a + BitVec.ofNat 64 0 = a by simp] at this
  exact this

/-- The low 16 bits and the low byte of a word at `a`. -/
theorem u64_low {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read16 a = v.extractLsb' 8 8 ++ v.extractLsb' 0 8 ∧ m.canRead a 2 = true ∧
    m.read8 a = v.extractLsb' 0 8 ∧ m.canRead a 1 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 2 (by simp [leBytes64])), ?_,
    Q772.canRead_rw (rwN_of h 1 (by simp [leBytes64]))⟩
  · unfold Mem.read16
    rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2]; rfl
  · have := (h 0 (by simp [leBytes64, leBytes32, leBytes16])).2
    rw [show a + BitVec.ofNat 64 0 = a by simp] at this
    exact this

/-! ## The flags word of a `meta` -/

theorem toNat_pack (li : Nat) (sc : Nat) (mp : Nat) (hmp : mp < 2 ^ 52) :
    (packMetaFlags li true sc mp).toNat = li % 32 + 32 + sc % 64 * 64 + mp * 4096 := by
  unfold packMetaFlags
  simp only [if_true, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have h1 : li % 32 % 2 ^ 64 = li % 32 := Nat.mod_eq_of_lt (by omega)
  have h2 : (32 : Nat) % 2 ^ 64 = 32 := rfl
  have h3 : sc % 64 % 2 ^ 64 * 2 ^ 6 % 2 ^ 64 = sc % 64 * 64 := by
    rw [Nat.mod_eq_of_lt (a := sc % 64) (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]
  have h4 : mp % 2 ^ 64 * 2 ^ 12 % 2 ^ 64 = mp * 4096 := by
    rw [Nat.mod_eq_of_lt (a := mp) (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h3, h4]
  have e1 : li % 32 ||| 32 = li % 32 + 32 := by
    rw [show (32 : Nat) = 2 ^ 5 by rfl, Nat.or_two_pow_eq_add_of_lt (by omega)]
  have e2 : li % 32 + 32 ||| sc % 64 * 64 = li % 32 + 32 + sc % 64 * 64 := by
    rw [Nat.or_comm, show sc % 64 * 64 = 2 ^ 6 * (sc % 64) by rw [Nat.mul_comm],
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  have e3 : li % 32 + 32 + sc % 64 * 64 ||| mp * 4096 = li % 32 + 32 + sc % 64 * 64 + mp * 4096 := by
    rw [Nat.or_comm, show mp * 4096 = 2 ^ 12 * mp by rw [Nat.mul_comm],
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  rw [e1, e2, e3]

/-! ## Read-only data: the size-class table -/

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

theorem f16_toNat (F : BitVec 64) : (F.extractLsb' 8 8 ++ F.extractLsb' 0 8).toNat = F.toNat % 65536 := by
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  omega

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q837L.Q812.ReallocQa
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `realloc` in place: the pure state after `set_size` (`Q812Rq`)

One `userAlloc` slot of one group gets a new request size (`rqS`): every invariant of the pure
state that `MInv_v2` asks for (`StateInv`, `MExtraInv`, `NoEmptyTrimmed`, `MSep`) carries over when
the new size still fits the slot, and the user blocks change in that one entry (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

theorem rqG_ne {gid idx : Nat} {sl : SlotStatus} {x : GroupDesc} (h : x.groupId ≠ gid) :
    rqG gid idx sl x = x := by
  cases x; simp_all [rqG]

/-! ## `StateInv` -/

theorem sc_of {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) (idx : Nat)
    (hidx : idx < g.slots.length) :
    SC st g idx (((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx))
      (g.slots[idx]'hidx) := by
  have := wf_slot hwf idx hidx
  unfold SC
  split <;> rename_i h <;> rw [h] at this <;> exact this

theorem flatMap_map_congr {α β : Type} (f : α → α) (φ : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, φ (f x) = φ x) → (l.map f).flatMap φ = l.flatMap φ
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.flatMap_cons]
    rw [h x (by simp), flatMap_map_congr f φ l (fun y hy => h y (by simp [hy]))]

/-! ## `MExtraInv`, `NoEmptyTrimmed`, `MSep`, accounting -/

/-! ## The user blocks -/

theorem ub_eq (st : MallocngState) : userBlocks st = st.groups.flatMap UB := rfl

theorem zipIdx_set {α : Type} (l : List α) (i k : Nat) (a : α) :
    (l.set i a).zipIdx k = (l.zipIdx k).set i (a, k + i) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_zipIdx, List.getElem_set]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

end Q812Rq
end

section
-- module Solutions.Q837L.Q812.CoreFree4
/-!
# q812 `__libc_free` (Brief M): the vacated, re-handed-out and fast-path states

For a `userAlloc` slot `idx` of a group `g` of `st` (`VS`):

* `sV st g idx hdr`: the slot's header already a free slot's (`.free (some hdr)`), masks unchanged
  (`nontrivial_free`'s argument);
* `withUserSlot (sV …)` is `sU st g idx (.userAlloc st.nextAllocId r0 off) g.freedMask (N + 1)`, the
  slot under a fresh id: `StateInv`, `MExtraInv`, `NoEmptyTrimmed` (`Vacated`);
* `sF st g idx hdr`: the fast path's state, the slot free and its `freed_mask` bit set, when the
  group had a `freed_mask` bit and does not become all free (`StateInv`, `MExtraInv`,
  `NoEmptyTrimmed`, `MSep`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

section
variable {st : MallocngState} {g : GroupDesc} {idx aid r0 off : Nat}

theorem VS.wf (V : VS st g idx aid r0 off) : GroupWf st g := si_wf V.hsi g V.hg

/-! ## User ids -/

theorem uid_lt {x : GroupDesc} (hx : x ∈ st.groups) (hsi : StateInv st) {a : Nat}
    (ha : a ∈ userAllocIds x) : a < st.nextAllocId := by
  unfold userAllocIds at ha
  obtain ⟨sl, hsl, he⟩ := List.mem_filterMap.1 ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
  have h := wf_slot (si_wf hsi x hx) j hj
  rcases hsl : x.slots[j] with _ | ⟨a', r, o⟩ | _
  · rw [hsl] at he; cases he
  · rw [hsl] at he h; simp only [Option.some.injEq] at he; subst he; exact h.2.1
  · rw [hsl] at he; cases he

/-! ## The two replacements -/

end

end Q812CF
end

section
-- module Solutions.Q837L.Q812.ReallocQb
/-!
# q812 `realloc` in place: the slot's region and `set_size`'s bytes (`Q812Rq`)

The bytes of slot `idx` of a group `g` (`InReg`, offsets `[12 + idx S, 12 + (idx + 1) S)`) lie in a
top group's mapping, off every other group's bookkeeping bytes and off every live block but the
slot's own one. `set_size` writes only such bytes (`ssW_y`); the reads of its memory (`ssMem`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-! ## `set_size`'s memory -/

/-! ## The new slot in memory -/

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}


theorem metaIn {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat}
    (hy : y < 40) : InMetaArea st (x.metaAddr + BitVec.ofNat 64 y) := by
  obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := si_wf hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  rw [hmeq, add_ofNat_add_q837l]
  exact inMeta_of hsi hma (by omega)

end

end Q812Rq
end

section
-- module Solutions.Q837L.Q812.Extra3
/-!
# q812: generic facts about `MInv_v3` and `MExtra3`

Transfers between `MInv_v3`/`MInvZ_v3` and `MInv_v2`/`MInvZ_v2`, and preservation of `MExtra3`
under memory changes that keep permissions and VM metadata, and under pure-state changes that keep
every group's mapping (`groupAddr`, `mapPages`) and the `meta` bookkeeping.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X3

/-! ## Unpacking and packing -/

/-! ## `isAnon` is a function of `vmMeta` -/

theorem isAnon_eq (m : Memory) (a : BitVec 64) :
    m.isAnon a = match m.vmMeta a with
      | some v => v.anon
      | none => false := by
  unfold Mem.isAnon Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isAnon_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isAnon a = m.isAnon a := by
  rw [isAnon_eq, isAnon_eq, h]

/-! ## `MExtra3` under memory changes -/

/-! ## `MExtra3` under pure-state changes -/

end Q812X3
end

section
-- module Solutions.Q837L.Q812.CoreFree6
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `__libc_free` (Brief M): the user blocks after the free, and `MInv_v3` for a replaced group

* `mabs_free`: with slot `idx` freed, the user blocks are `L.eraseIdx i` (up to order);
* `MV`: `MInv_v3`'s body for given witnesses; `mv_sU`: it carries over to the replaced pure state
  `sU st g idx ns fm N` (`UH`, the group not becoming empty) and a memory with the same permissions
  and VM metadata and the image's bytes, with `MRep` and `MAbs` given and budgets that only grow.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

theorem filterMap_set_split0 {α β : Type} (φ : α → Option β) {u : β} {y : α} :
    ∀ (M : List α) (i : Nat) (hi : i < M.length), φ (M[i]) = some u → φ y = none →
      ∃ A B, M.filterMap φ = A ++ u :: B ∧ (M.set i y).filterMap φ = A ++ B
  | [], _, hi, _, _ => by simp at hi
  | x :: l, 0, hi, h, hy => by
    simp only [List.getElem_cons_zero] at h
    exact ⟨[], l.filterMap φ, by simp [h], by simp [hy]⟩
  | x :: l, i + 1, hi, h, hy => by
    simp only [List.getElem_cons_succ] at h
    obtain ⟨A, B, h1, h2⟩ := filterMap_set_split0 φ l i (by simp at hi; omega) h hy
    cases hx : φ x with
    | none => exact ⟨A, B, by simp [hx, h1], by simp [hx, h2]⟩
    | some w => exact ⟨w :: A, B, by simp [hx, h1], by simp [hx, h2]⟩

theorem ub_split0 {st : MallocngState} {g : GroupDesc} {idx aid r0 off : Nat}
    (V : VS st g idx aid r0 off) (h : Option (BitVec 8 × BitVec 16)) :
    ∃ A B, userBlocks st = A ++ (g.slotAddr idx + BitVec.ofNat 64 (16 * off), r0) :: B ∧
      userBlocks (rqS st g.groupId idx (.free h)) = A ++ B := by
  obtain ⟨G1, G2, hG⟩ := List.append_of_mem V.hg
  have hn := si_ids V.hsi
  rw [hG, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨-, ⟨hn2, -⟩, hn3⟩ := hn
  have k1 : ∀ x ∈ G1, UB (rqG g.groupId idx (.free h) x) = UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId :=
      hn3 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self)
    rw [rqG_ne this]
  have k2 : ∀ x ∈ G2, UB (rqG g.groupId idx (.free h) x) = UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId := fun e => hn2 (e ▸ List.mem_map_of_mem hx)
    rw [rqG_ne this]
  have hz : idx < (g.slots.zipIdx).length := by simp [V.hidx]
  have hzi : (g.slots.zipIdx)[idx] = (g.slots[idx]'V.hidx, idx) := by
    simp [List.getElem_zipIdx]
  obtain ⟨A, B, h1, h2⟩ := filterMap_set_split0
    (fun x : SlotStatus × Nat =>
      match x.1 with
      | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
      | _ => none) (y := (.free h, idx)) (g.slots.zipIdx) idx hz
    (by rw [hzi, V.hs]) rfl
  have hg' : UB (rqG g.groupId idx (.free h) g) =
      ((g.slots.zipIdx).set idx (.free h, idx)).filterMap
        (fun x : SlotStatus × Nat =>
          match x.1 with
          | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
          | _ => none) := by
    rw [← show (g.slots.set idx (.free h)).zipIdx =
        (g.slots.zipIdx).set idx (.free h, idx) by rw [zipIdx_set]; simp]
    unfold UB; simp only [rqG, if_true]; rfl
  have h1' : UB g = A ++ (g.slotAddr idx + BitVec.ofNat 64 (16 * off), r0) :: B := h1
  have h2' : UB (rqG g.groupId idx (.free h) g) = A ++ B := hg'.trans h2
  refine ⟨G1.flatMap UB ++ A, B ++ G2.flatMap UB, ?_, ?_⟩
  · rw [ub_eq, hG, List.flatMap_append, List.flatMap_cons, h1']; simp
  · rw [ub_eq]
    show List.flatMap UB (st.groups.map _) = _
    rw [hG, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
      flatMap_map_congr _ _ _ k1, flatMap_map_congr _ _ _ k2, h2']
    simp

theorem flatMap_map_eq {α β : Type} (f f' : α → α) (φ : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, φ (f x) = φ (f' x)) → (l.map f).flatMap φ = (l.map f').flatMap φ
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.flatMap_cons]
    rw [h x (by simp), flatMap_map_eq f f' φ l (fun y hy => h y (by simp [hy]))]

/-- The user blocks of a replaced group's state are those of `rqS`. -/
theorem ub_sU {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
    {N : Nat} (hsi : StateInv st) (hg : g ∈ st.groups) :
    userBlocks (sU st g idx ns fm N) = userBlocks (rqS st g.groupId idx ns) := by
  rw [ub_eq, ub_eq]
  refine flatMap_map_eq _ _ UB st.groups (fun x hx => ?_)
  by_cases e : x.groupId = g.groupId
  · have := nodup_map_inj (si_ids hsi) hx hg e
    subst this
    rw [uG_eq rfl]
    simp only [rqG, if_true]
    rfl
  · rw [uG_ne e, rqG_ne e]

theorem image_l3 : InImage (libcAddr + 3#64) := by
  have := libc_image (libc_in 0 3 (by omega))
  simpa using this

end Q812CF
end

section
-- module Solutions.Q837L.Q812.CoreFree7
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `__libc_free` (Brief M): the fast path's `freed_mask` store

* `VS.notEmpty`: when `self + (avail | freed) ≠ (2 << last) - 1` (the code's test), the group does
  not become all free;
* `mrepF`: `MRep` of `sU st g idx ns fm N` in the memory with `fm` stored at `meta + 28`, from `MRep`
  of the same state with `g`'s old `freed_mask`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

/-! ## Geometry of `meta` slots (copies of `Realloc3Y7`'s) -/

theorem pg_eq {B B' : BitVec 64} {c c' : Nat} (hB : B.toNat % 4096 = 0) (hB' : B'.toNat % 4096 = 0)
    (hT : B.toNat + 4096 ≤ 2 ^ 48) (hT' : B'.toNat + 4096 ≤ 2 ^ 48) (hc : c < 4096) (hc' : c' < 4096)
    (h : B + BitVec.ofNat 64 c = B' + BitVec.ofNat 64 c') : c = c' := by
  have := congrArg BitVec.toNat h
  rw [Q772.toNat_add_of _ _ (by omega), Q772.toNat_add_of _ _ (by omega)] at this
  omega

theorem metaForm {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    ∃ B : BitVec 64, ∃ k, B.toNat % 4096 = 0 ∧ B.toNat + 4096 ≤ 2 ^ 48 ∧ k ≤ 100 ∧
      x.metaAddr = B + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := si_wf hsi x hx
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  exact ⟨ma.base, k, hc.2.1, hc.2.2.2.1, by omega, hmeq⟩

theorem freeForm {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : x ∈ st.freeMetaRing) :
    ∃ B : BitVec 64, ∃ k, B.toNat % 4096 = 0 ∧ B.toNat + 4096 ≤ 2 ^ 48 ∧ k ≤ 100 ∧
      x = B + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi x hx
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  exact ⟨ma.base, k, hc.2.1, hc.2.2.2.1, by omega, rfl⟩

theorem slot_eq {B B' : BitVec 64} {k k' y y' : Nat} (hB : B.toNat % 4096 = 0)
    (hB' : B'.toNat % 4096 = 0) (hT : B.toNat + 4096 ≤ 2 ^ 48) (hT' : B'.toNat + 4096 ≤ 2 ^ 48)
    (hk : k ≤ 100) (hk' : k' ≤ 100) (hy : y < 40) (hy' : y' < 40)
    (h : B + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 y =
      B' + BitVec.ofNat 64 (24 + 40 * k') + BitVec.ofNat 64 y') :
    y = y' ∧ B + BitVec.ofNat 64 (24 + 40 * k) = B' + BitVec.ofNat 64 (24 + 40 * k') := by
  have h0 := h
  rw [add_ofNat_add_q837l, add_ofNat_add_q837l] at h
  have e := pg_eq hB hB' hT hT' (by omega) (by omega) h
  have hk : k = k' := by omega
  subst hk
  have hy : y = y' := by omega
  subst hy
  refine ⟨rfl, ?_⟩
  have := congrArg (fun a => a - BitVec.ofNat 64 y) h0
  simpa only [BitVec.add_sub_cancel] using this

/-! ## The store -/

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc}
  {idx : Nat} {ns : SlotStatus} {fm : BitVec 32} {N : Nat}

theorem gfacts_gU {g : GroupDesc} (F : GFacts g) {ns : SlotStatus} (hns : slotInt ns = none)
    {idx : Nat} (fm : BitVec 32) : GFacts (gU g idx ns fm) := by
  refine ⟨F.stride, by simp [gU, F.len], F.fp, F.top, F.bound, fun k hk o r hs => ?_⟩
  have hk' : k < g.slots.length := by simpa [gU] using hk
  by_cases e : k = idx
  · subst e
    have : (gU g k ns fm).slots[k] = ns := by simp [gU]
    rw [this, hns] at hs; cases hs
  · have : (gU g idx ns fm).slots[k] = g.slots[k] := by simp [gU, List.getElem_set, Ne.symm e]
    rw [this] at hs
    exact F.slot k hk' o r hs

end

end Q812CF
end

section
-- module Solutions.Q837L.Q812.Extra4
/-!
# q812: generic facts about `MInv_v4` and `AvailNotLazy`

Transfers between `MInv_v4`/`MInvZ_v4` and `MInv_v3`/`MInvZ_v3`, and preservation of `AvailNotLazy`
under memory changes that keep VM metadata (or only clear `lazyFree`), under `HeapFrame`, and under
pure-state changes that keep `availMetaAreas` and `availMetaAreaBrk`.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X4

/-! ## Unpacking and packing -/

/-! ## `isLazyFree` is a function of `vmMeta` -/

theorem isLazyFree_eq (m : Memory) (a : BitVec 64) :
    m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := by
  unfold Mem.isLazyFree Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isLazyFree_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  rw [isLazyFree_eq, isLazyFree_eq, h]

/-! ## `AvailNotLazy` under memory changes -/

/-- `AvailNotLazy` under a memory change that sets no byte lazily freed. -/
theorem availNotLazy_mono {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s.mem.isLazyFree a = false → s'.mem.isLazyFree a = false) :
    AvailNotLazy s' st :=
  fun i hi => hm _ (hy i hi)

/-- `AvailNotLazy` under a memory change keeping `isLazyFree`. -/
theorem availNotLazy_mem {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s'.mem.isLazyFree a = s.mem.isLazyFree a) : AvailNotLazy s' st :=
  availNotLazy_mono hy (fun a h => (hm a).trans h)

/-- `AvailNotLazy` under a memory change keeping VM metadata. -/
theorem availNotLazy_vm {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hv : ∀ a, s'.mem.vmMeta a = s.mem.vmMeta a) : AvailNotLazy s' st :=
  availNotLazy_mem hy (fun a => isLazyFree_congr (hv a))

/-- `AvailNotLazy` under a memory change keeping permissions and VM metadata. -/
theorem availNotLazy_pv {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) :
    AvailNotLazy s' st :=
  availNotLazy_vm hy (fun a => (hpv a).2)

/-! ## `AvailNotLazy` under pure-state changes -/

/-- `AvailNotLazy` for a new pure state with the same uncarved `meta_area` pages. -/
theorem availNotLazy_pure {s : State} {st st' : MallocngState} (hy : AvailNotLazy s st)
    (haa : st'.availMetaAreas = st.availMetaAreas)
    (hab : st'.availMetaAreaBrk = st.availMetaAreaBrk) : AvailNotLazy s st' := by
  intro i hi
  rw [hab]; rw [haa] at hi; exact hy i hi

end Q812X4
end

section
-- module Solutions.Q837L.Q812.L2Bridge
/-!
# q812 level 2: the bridge between `MInv_v3` and the level-2 view (Brief K, items 1, 2, 4)

1. `minv_to_l2` / `l2_to_minv`: `MInv_v3 env L R b n t s` is exactly
   `∃ st rs, StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MBody env L st rs [] s ∧ MAcct …`.
2. The run transfer: `heapFrame_of_lowEq` (two runs agreeing outside secrets that lie in live
   bytes and `others` are a `HeapFrame` of each other), `mbody_frame`, `macct_frame`,
   `stateInv`-side facts unchanged; packaged as `mbody_lowEq`, `macct_lowEq`, `minv_lowEq`.
3. Footprints: `mfp_heapCallFp` (`MFp ⊆ HeapCallFp`), `mfp_live` (live bytes are never in
   `MFp`, so an internal call keeps their permissions and bytes), `mfp_nested` (an inner call's
   footprint inside an outer call's, given that the inner state's new regions were unmapped at the
   outer entry), and `MemFrame`/`PermKept` composition.
-/

open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812L2

/-! ## 1. `MInv_v3` and `MBody` -/

/-! ## 2. The run transfer -/

open Q812Fr2 in
/-- `MBody` is kept by a `HeapFrame` (same pure state, reservations and `meta` slots in flight):
every conjunct reads only permissions, VM metadata, `os.brk`/`os.brkStart` and bytes outside the
live blocks and `others` (allocator regions, the allocator's statics, `libc`, and while
`initDone = 0` the `auxv` vector and seed). -/
theorem mbody_frame {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} (hsi : StateInv st) (hB : MBody env L st rs fl s)
    (hF : HeapFrame env L s s') : MBody env L st rs fl s' := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := hB
  obtain ⟨hpv, hbytes, hbrk, hbrkS, hphys, _⟩ := hF
  have hanon' : MAnon s' st := fun g hg hm i hi => by
    rw [Q812X3.isAnon_congr (hpv _).2]; exact hanon g hg hm i hi
  have hom' : OthersMapped env s' := fun a h => by rw [(hpv a).1]; exact hom a h
  have hrm' : RegionsMapped s' st rs := fun a h => by rw [(hpv a).1]; exact hrm a h
  have hp : PV s.mem s'.mem := hpv
  have hreg : ∀ a, InMRegion st rs a → ¬ InLive L a → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hl
    obtain ⟨_, _, ho, hi⟩ := hsep.1 a ha
    exact hbytes a hl ho (Or.inl hi)
  have himg : ∀ a, InImage a → (HeapStatic a ∨ FrozenStatic a) → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hsf
    refine hbytes a ?_ (fun ho => env.others_offImage a ho ha) (Or.inr hsf)
    rintro ⟨e, he, hr⟩
    exact ((hlive.2 e he).2 a hr).2.2 ha
  have hlibc : ∀ x j, x + j < 0x68 → s'.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
      s.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x j h =>
    himg _ (libc_image (libc_in j x h)) (Or.inr (Or.inr (Or.inl (libc_in j x h))))
  have hmeta : ∀ a, InMetaArea st a → s'.mem.read8 a = s.mem.read8 a := fun a ha =>
    hreg a (Or.inr (Or.inl ha)) (meta_noLive hsi hsep habs ha)
  refine ⟨?_, hsep, habs, ?_, ?_, hanon', hom', hair, hrm', hcnt, hfl, ?_, ?_⟩
  · -- MRep
    obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
    refine ⟨ctxRep_tr hp (fun a ha => himg a (heapStatic_image ha) (Or.inl ha)) hctx,
      fun ma hma => metaAreaRep_tr hp hsi hmeta hma (hmas ma hma),
      fun i hi => freeMetaRep_tr hp hsi hmeta (List.getElem_mem hi) (hfree i hi),
      fun g hg => ?_, fun i hi => by rw [(hpv _).1]; exact hav i hi,
      by rw [hbrk]; exact hb1, by rw [hbrkS]; exact hb2⟩
    have hwf := si_wf hsi g hg
    have F := gfacts hwf
    refine groupRep_tr hp F (fun y hy hn => ?_) (fun y hy => ?_) (hgroups g hg)
    · obtain ⟨hnl, htop⟩ := frame_noLive hsi hsep habs hg hy hn
      exact hreg _ (Or.inl htop) hnl
    · obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := hwf
      have hc := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hc
      rw [hmeq, add_ofNat_add_q837l]
      exact hmeta _ (inMeta_of hsi hma (by omega))
  · -- HeapLive
    refine ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => ?_⟩⟩
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨isRw_tr hp x, y, z⟩
  · -- MStart
    intro h0
    obtain ⟨hL, henv, auxv, pairs, x1, x2, x3, x4, x5, x6, x7⟩ := hstart h0
    subst hL
    have x2' := x2
    simp only [List.length_append, List.length_cons, List.length_nil] at x2'
    have hne : ∀ i < pairs.length, readLe s.mem (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 := by
      intro i hi; rw [(x3 i hi).1]; exact (x3 i hi).2.2
    have hsame : ∀ j < 16 * (pairs.length + 1), s'.mem.read8 (auxv + BitVec.ofNat 64 j) =
        s.mem.read8 (auxv + BitVec.ofNat 64 j) := by
      intro j hj
      have hin : InRange auxv (16 * (pairs.length + 1)) (auxv + BitVec.ofNat 64 j) := by
        unfold InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega
      exact hbytes _ (fun ⟨e, he, _⟩ => by cases he)
        ((henv.1.2 auxv pairs.length 0 x1 hne).1 _ hin)
        (Or.inl ((henv.2 auxv pairs.length 0 x1 hne).1 _ hin))
    have hr : ∀ y, y + 8 ≤ 16 * (pairs.length + 1) →
        readLe s'.mem (auxv + BitVec.ofNat 64 y) 8 = readLe s.mem (auxv + BitVec.ofNat 64 y) 8 := by
      intro y hy
      apply readLe_congr
      intro j hj
      rw [add_ofNat_add_q837l]; exact hsame _ (by omega)
    have hl8 : readLe s'.mem (libcAddr + 8#64) 8 = readLe s.mem (libcAddr + 8#64) 8 :=
      readLe_congr 8 _ (fun j hj => hlibc 8 j (by omega))
    refine ⟨rfl, ⟨⟨fun a ha => by rw [(hpv a).1]; exact henv.1.1 a ha, ?_⟩, ?_⟩, auxv, pairs,
      by rw [hl8]; exact x1, x2, fun i hi => ?_, by rw [hr _ (by omega)]; exact x4,
      fun j hj => isReadable_tr hp (x5 j hj), x6,
      fun rnd hrnd => ⟨(x7 rnd hrnd).1, fun j hj => isReadable_tr hp ((x7 rnd hrnd).2 j hj)⟩⟩
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ env.others a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ env.others a) auxv pairs.length
        hl8 x1 x4 hr henv.1.2
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ InImage a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ InImage a) auxv pairs.length
        hl8 x1 x4 hr henv.2
    · rw [hr _ (by omega), hr _ (by omega)]; exact x3 i hi
  · -- `need_locks`
    have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · -- `page_size`
    rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48

/-! ## 4. Footprints -/

/-! ### `MemFrame` and `PermKept` composition -/

end Q812L2
end

section
-- module Solutions.Q837L.Q812.Realloc3S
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
-- module Solutions.Q837L.Q812.Realloc3W
/-!
# q812 `realloc` over `MInv_v3`: the `mremap` wrapper (`0x100d214`)

The wrapper `__mremap` (`__vm_wait` skipped: `MREMAP_FIXED` is not set), its `svc` (the kernel
`k`, `KernelOk`), `__syscall_ret` (`0x100b1fc`) with `__errno_location` (`0x100b0f0`) on an error
return, back to `0x100d104` in both runs: the run's registers `x19`–`x30` and stack pointer
restored, `x0` the result (`-1` after an error, the new base after a move), memory the kernel's
with the 0x90 stack bytes below the entry's stack pointer and, after an error, `errno` written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR rd_wr)

/-! ## `__syscall_ret`'s and the wrapper's epilogue (`0x100b214`–`0x100d254`) -/

/-! ## The wrapper's prologue (`0x100d214`–`0x100d240`) -/

/-! ## After the `svc`: `__syscall_ret` (`0x100d248`–`0x100b210`, then `0x100b214` or the
`errno` path) -/

theorem apartE (x a d : BitVec 64) (hd : x - a = d) (h1 : 8 ≤ d.toNat) (h2 : d.toNat + 8 ≤ 2 ^ 64) :
    Q772.Apart x 8 a 8 := by
  intro i hi
  unfold Q772.Off
  have : x + BitVec.ofNat 64 i - a = d + BitVec.ofNat 64 i := by rw [← hd]; bv_omega
  rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  omega

end Q812R3S
end

section
-- module Solutions.Q837L.Q812.L2Step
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

theorem x_nop (u : State) : execInstPure .nop u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.advancePC]

theorem x_adr (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr false (.gpr d) off) u
      = { u with regs := u.regs.write d (u.pc + off), pc := u.pc + 4#64 } := by
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, Bool.false_eq_true,
    if_false]

theorem x_adrp (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr true (.gpr d) off) u
      = { u with regs := u.regs.write d ((u.pc &&& 0xfffffffffffff000#64) + off), pc := u.pc + 4#64 } :=
  Q772.exec_adrp u d off u.pc _ hd rfl rfl

theorem x_sxtw (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .SBFM (.gpr d) (.gpr n) 0 31) u
      = { u with regs := u.regs.write d (sxtwV (u.regs.read n)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execBitfield, CpuState.readReg, CpuState.readReg64, hd, hn,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

/-! ## Stores and loads at the stack pointer -/

/-! ## Casting a view -/

/-! ## Stack windows -/

theorem win_set {B x : BitVec 64} {n o : Nat} (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n)
    (hn : n ≤ B.toNat) : Q772.InSet (Win B n) x 8 := by
  intro i hi
  unfold Win
  have : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := B.isLt
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]; omega
  omega

theorem win_rw {B x : BitVec 64} {n o : Nat} {m : Memory} (hW : ∀ a, Win B n a → IsRw m a)
    (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n) (hn : n ≤ B.toNat) : Q772.RwN m x 8 :=
  fun i hi => hW _ (win_set hx ho hn i hi)

theorem toNat_addc (x : BitVec 64) (o : Nat) (h : x.toNat + o < 2 ^ 64) :
    (x + BitVec.ofNat 64 o).toNat = x.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]; exact Nat.mod_eq_of_lt h

theorem toNat_subc (x : BitVec 64) (n : Nat) (hn : n ≤ x.toNat) (hn' : 0 < n) (hn2 : n < 2 ^ 64) :
    (x + BitVec.ofNat 64 (2 ^ 64 - n)).toNat = x.toNat - n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - n < 2 ^ 64 by omega)]
  have := x.isLt
  omega

end Q812L2
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_2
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


open Q812C (TR rd_wr upd AZ fsub64 fsub32 flog)
open Q812L2
open Q812Re (gBase)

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
  refine stJ_q837l hS hlt o (.bCond cond off) Y hdec (fun b => ?_) h ha ho h4 hpv (by simp)
  have hf := (hS b).fl p rfl
  have hpc := (hS b).pc
  rw [← hY]
  cases hc : ConditionHolds cond p
  · simp only [execInstPure, CpuState.advancePC, hf, hc, hpc]; rfl
  · simp only [execInstPure, CpuState.setPC, hf, hc, hpc]; rfl

end

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_8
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

open Q812CF

open Q812C (TR rd_wr upd fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## Stores through a register -/

/-! ## Values -/

theorem fsub32_z' (x y : BitVec 64) :
    (fsub32 x y).z = decide (x.setWidth 32 = y.setWidth 32) := by
  unfold fsub32 AddWithCarry32
  simp
  by_cases h : x.setWidth 32 = y.setWidth 32
  · simp [h]; bv_omega
  · simp [h]; bv_omega

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_12
/-!
# q812 `__libc_free` (Brief M): the epilogue, the frame's reads, and memories of the two runs

* `pM_rd`: the five saved registers read back from the prologue's frame;
* `ML`: two memories agree outside `A`; kept by equal writes and by any writes inside `A`;
* `epiRun`: `ldp x19, x20, [sp, #0x10]; ldr x21, [sp, #0x20]; ldp x29, x30, [sp], #0x30; ret`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

/-! ## The frame -/

/-! ## Two runs' memories -/

section
variable {A : BitVec 64 → Prop} {m₁ m₂ : Memory}

theorem ML.w8in (h : ML A m₁ m₂) {x : BitVec 64} (hx : A x) (v₁ v₂ : BitVec 8) :
    ML A (m₁.write8 x v₁) (m₂.write8 x v₂) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rename_i e; exact absurd (e ▸ hx) ha
  · exact h a ha

theorem ML.w64in (h : ML A m₁ m₂) {x : BitVec 64} (hx : Q772.InSet A x 8) (v₁ v₂ : BitVec 64) :
    ML A (m₁.write64 x v₁) (m₂.write64 x v₂) := by
  unfold Mem.write64
  exact (((((((h.w8in (hx 0 (by omega)) _ _).w8in (hx 1 (by omega)) _ _).w8in (hx 2 (by omega)) _ _).w8in
    (hx 3 (by omega)) _ _).w8in (hx 4 (by omega)) _ _).w8in (hx 5 (by omega)) _ _).w8in
    (hx 6 (by omega)) _ _).w8in (hx 7 (by omega)) _ _

end

/-! ## The epilogue -/

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_16
/-!
# q812 `__libc_free` (Brief M): the fast path from `0x100ba50` to the return
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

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
-- module Solutions.Q837L.Q812.CoreImplD5
/-!
# q812 `__libc_malloc_impl` (Brief N): size-class-63 instructions and the `unmap_seq` loop

Closed forms of the size-class-63 path's instructions (`cmn`, `ands`, `cmp` on 32 bits, the
post-indexed `strb`, the mask `and`/`orr`), the step for the post-indexed store, and `seqLoop`:
the loop `0x100c9fc`–`0x100ca04` zeroing `unmap_seq`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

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

theorem zz_wrote (m : Memory) (A : BitVec 64) (hrw : ∀ j, j < 32 → IsRw m (A + BitVec.ofNat 64 j)) :
    ∀ n, n ≤ 32 → Q772.Wrote (fun a => ∃ j, j < 32 ∧ a = A + BitVec.ofNat 64 j) m (zz m A n)
  | 0, _ => Q772.Wrote.refl _ _
  | n + 1, hn => by
    have W := zz_wrote m A hrw n (by omega)
    exact W.trans_q837l (Q772.Wrote.w8 _ ⟨n, by omega, rfl⟩ (W.isRw_q837l (hrw n (by omega))))

end

end Q812CI
end

section
-- module Solutions.Q837L.Q812.NtFree_P1
/-!
# q812 `nontrivial_free` (Brief S): the vacated state, pure facts

* `si_lower`: `StateInv` survives lowering `nextAllocId` to a bound of every allocation id;
* `VD`: the facts `Vacated st gPos idx` names (the group `g`, the slot's header `h3`, the state
  `W` with the slot handed out again under the fresh id `st.nextAllocId`);
* `stF st g fm`: `st` with `g`'s `freed_mask` set to `fm`, its invariants when the slot's bit is set
  in `fm` and the group stays on its active ring (the freed-bit path).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-! ## List helpers -/

theorem flatMap_disj {α β : Type} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y → ∀ {b : β},
      b ∈ f x → b ∈ f y → False
  | [], _, _, _, hx, _, _, _, _, _ => by cases hx
  | z :: l, h, x, y, hx, hy, hxy, b, h1, h2 => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨hz, hl, hd⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact hxy rfl
    · exact hd b h1 b (List.mem_flatMap.2 ⟨y, hy', h2⟩) rfl
    · exact hd b h2 b (List.mem_flatMap.2 ⟨x, hx', h1⟩) rfl
    · exact flatMap_disj hl hx' hy' hxy h1 h2

theorem set_self' {α : Type} {l : List α} {i : Nat} (hi : i < l.length) {a : α} (h : l[i] = a) :
    l.set i a = l := by
  subst h; exact List.set_getElem_self hi

/-! ## Lowering `nextAllocId` -/

theorem si_lower {X : MallocngState} (h : StateInv X) {N : Nat}
    (ha : ∀ y ∈ X.groups, ∀ a ∈ userAllocIds y, a < N) :
    StateInv { X with nextAllocId := N } := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := h
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, fun y hy => ?_, c25, c26, c27, c28⟩
  have hwf := c24 y hy
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24⟩ := hwf
  refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, fun j hj => ?_⟩
  show SC _ _ j _ _
  have hs := sc_of (c24 y hy) j hj
  unfold SC at hs ⊢
  split at hs
  · exact hs
  · rename_i aid req off heq
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
    refine ⟨a1, ha y hy aid ?_, a3, a4, a5, a6⟩
    unfold userAllocIds
    exact List.mem_filterMap.2 ⟨_, List.getElem_mem hj, by rw [heq]⟩
  · exact hs

/-! ## The vacated state -/

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.w (V : VD st gPos idx g h3 req off) :
    withUserSlot st gPos idx req off =
      { st with nextAllocId := st.nextAllocId + 1,
                groups := st.groups.set gPos (gw g idx st.nextAllocId req off) } := by
  unfold withUserSlot; rw [V.hg]; rfl

theorem VD.gget (V : VD st gPos idx g h3 req off) : st.groups[gPos]'V.gpos = g :=
  (List.getElem?_eq_some_iff.1 V.hg).2

theorem VD.mem (V : VD st gPos idx g h3 req off) : g ∈ st.groups :=
  List.mem_of_getElem? V.hg

theorem VD.sget (V : VD st gPos idx g h3 req off) : g.slots[idx]'V.hidx = .free (some h3) :=
  (List.getElem?_eq_some_iff.1 V.hs).2

theorem VD.wgroups (V : VD st gPos idx g h3 req off) :
    (withUserSlot st gPos idx req off).groups = st.groups.set gPos V.gW := by
  rw [V.w]

theorem VD.wmem (V : VD st gPos idx g h3 req off) : V.gW ∈ (withUserSlot st gPos idx req off).groups := by
  rw [V.wgroups]; exact List.mem_set V.gpos _

theorem VD.wNext (V : VD st gPos idx g h3 req off) :
    (withUserSlot st gPos idx req off).nextAllocId = st.nextAllocId + 1 := by
  rw [V.w]

theorem VD.wslot (V : VD st gPos idx g h3 req off) :
    V.gW.slots[idx]'(by simp [gw, V.hidx]) = .userAlloc st.nextAllocId req off := by
  simp [gw]

/-- `W` and its group `gW` as `CoreFree4`'s `VS`. -/
theorem VD.vs (V : VD st gPos idx g h3 req off) :
    VS (withUserSlot st gPos idx req off) V.gW idx st.nextAllocId req off :=
  ⟨V.hsi, V.wmem, by simp [gw, V.hidx], by simp [gw]⟩

theorem VD.ids (V : VD st gPos idx g h3 req off) : (st.groups.map GroupDesc.groupId).Nodup := by
  have h := si_ids V.hsi
  rw [V.wgroups, List.map_set] at h
  have e : (st.groups.map GroupDesc.groupId).set gPos V.gW.groupId = st.groups.map GroupDesc.groupId :=
    set_self' (by simpa using V.gpos) (by rw [List.getElem_map, V.gget]; rfl)
  rwa [e] at h

theorem VD.eq (V : VD st gPos idx g h3 req off) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId = g.groupId) : x = g :=
  nodup_map_inj V.ids hx V.mem h

/-- Replacing the group with `g`'s id: `W`'s groups and `st`'s give the same list. -/
theorem map_set_uG {l : List GroupDesc} {i : Nat} (hi : i < l.length) {a b : GroupDesc} {gid : Nat}
    (ha : a.groupId = gid) (hl : (l[i]'hi).groupId = gid) :
    (l.set i a).map (uG gid b) = l.map (uG gid b) := by
  rw [List.map_set, uG_eq ha]
  exact set_self' (by simpa using hi) (by rw [List.getElem_map, uG_eq hl])

/-! ## `st` with `g`'s `freed_mask` replaced -/

theorem gU_gW (V : VD st gPos idx g h3 req off) (fm : BitVec 32) :
    gU V.gW idx (.free (some h3)) fm = gF g fm := by
  have e : (g.slots.set idx (SlotStatus.userAlloc st.nextAllocId req off)).set idx
      (.free (some h3)) = g.slots := by
    rw [List.set_set, ← V.sget]; exact List.set_getElem_self _
  simp only [gU, gw, gF, e]

/-- The freed-bit state is `CoreFree3`'s replacement of `W`. -/
theorem VD.stF_eq (V : VD st gPos idx g h3 req off) (fm : BitVec 32) :
    stF st g fm = sU (withUserSlot st gPos idx req off) V.gW idx (.free (some h3)) fm
      st.nextAllocId := by
  unfold sU stF
  rw [V.w]
  show ({ st with groups := st.groups.map _ } : MallocngState) =
    { st with groups := (st.groups.set gPos V.gW).map (uG V.gW.groupId (gU V.gW idx (.free (some h3)) fm)) }
  rw [gU_gW V fm, map_set_uG V.gpos rfl (by rw [V.gget]; rfl)]
  rfl

theorem VD.stF_self (V : VD st gPos idx g h3 req off) : stF st g g.freedMask = st := by
  unfold stF
  have : st.groups.map (uG g.groupId (gF g g.freedMask)) = st.groups := by
    conv => rhs; rw [← List.map_id st.groups]
    refine List.map_congr_left (fun x hx => ?_)
    by_cases h : x.groupId = g.groupId
    · rw [uG_eq h, V.eq hx h]; rfl
    · rw [uG_ne h]; rfl
  rw [this]

end

/-! ## The freed-bit state's invariants -/

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_M1
/-!
# q812 `nontrivial_free` (Brief S): the entry run, `0x100b320`–`0x100b36c`

`stp x29, x30, [sp, #-0x20]!; mov w2, #2; mov x29, sp; stp x19, x20, [sp, #0x10]; mov x19, x0;
mov w0, #1; lsl w1, w0, w1` (`self`), the `meta` flags byte, `freed_mask`, `avail_mask`, the flags
halfword, `mask = freed | avail`, `all = (2 << last) - 1`, `sc`, and `cmp self + mask, all`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32)
open Q812L2
open Q812CF4 (sLd sBc sSt_q837l fsub32_z')

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem win_rwN32 {B : BitVec 64} {m : Memory} (hB : 0x20 ≤ B.toNat)
    (hW : ∀ a, Win B 0x20 a → IsRw m a) (o : Nat) (ho : o + 8 ≤ 0x20) :
    Q772.RwN m (B + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) 8 := by
  have e : (B + 0xffffffffffffffe0#64).toNat = B.toNat - 0x20 :=
    toNat_subc B 0x20 hB (by decide) (by decide)
  exact win_rw hW (o := o) (by rw [toNat_addc _ o (by rw [e]; have := B.isLt; omega), e]) ho hB

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_X
open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812NF

theorem x_ldxr (u : State) (n t : BitVec 5) (acq : Bool) (ea : BitVec 64)
    (hn : (n == 31#5) = false) (ht : (t == 31#5) = false) (hea : u.regs.read n = ea)
    (hal : ea &&& 3#64 = 0#64) (hr : u.mem.canRead ea 4 = true) :
    execInstPure (.ldxr .W32 acq (.gpr n) (.gpr t)) u =
      { u with regs := u.regs.write t (BitVec.setWidth 64 (u.mem.read32 ea)), pc := u.pc + 4#64 } := by
  simp [execInstPure, checkRegSPAligned, CpuState.readReg64, MemWidth.isAligned, hn, hea, hal, hr,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, Mem.readSized, ht]
  done

theorem e_ldxr (u u' : State) (n t : BitVec 5) (acq : Bool) (ea : BitVec 64) (hd : u.dit = true)
    (hn : (n == 31#5) = false) (hea : u.regs.read n = ea)
    (hal : ea &&& 3#64 = 0#64) (hr : u.mem.canRead ea 4 = true) :
    instEffects u u' (.ldxr .W32 acq (.gpr n) (.gpr t)) = [.memRead ea 4] := by
  simp [instEffects, hd, isDitCovered, instEffectsBase, checkRegSPAligned, CpuState.readReg64,
    MemWidth.isAligned, hn, hea, hal, hr]

theorem x_stxrF (u : State) (rs n t : BitVec 5) (rel : Bool) (ea : BitVec 64)
    (hn : (n == 31#5) = false) (hrs : (rs == 31#5) = false) (hea : u.regs.read n = ea)
    (hal : ea &&& 3#64 = 0#64) (hw : u.mem.canWrite ea 4 = true) (hf : u.exclFails.headD false = true) :
    execInstPure (.stxr .W32 rel (.gpr rs) (.gpr n) (.gpr t)) u =
      { u with exclFails := u.exclFails.tail, regs := u.regs.write rs 1#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, checkRegSPAligned, CpuState.readReg64, MemWidth.isAligned, hn, hea, hal, hw,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hrs, CpuState.exclWillFail, hf,
    CpuState.stepExclOracle]
  simp at hf; simp [hf]

theorem x_stxrS (u : State) (rs n t : BitVec 5) (rel : Bool) (ea : BitVec 64)
    (hn : (n == 31#5) = false) (hrs : (rs == 31#5) = false) (hea : u.regs.read n = ea)
    (ht : (t == 31#5) = false)
    (hal : ea &&& 3#64 = 0#64) (hw : u.mem.canWrite ea 4 = true) (hf : u.exclFails.headD false = false) :
    execInstPure (.stxr .W32 rel (.gpr rs) (.gpr n) (.gpr t)) u =
      { u with exclFails := u.exclFails.tail, regs := u.regs.write rs 0#64, pc := u.pc + 4#64, mem := Mem.writeSized u.mem MemWidth.W32 ea (u.regs.read t) } := by
  simp [execInstPure, checkRegSPAligned, CpuState.readReg64, MemWidth.isAligned, hn, hea, hal, hw,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hrs, CpuState.exclWillFail, hf,
    CpuState.stepExclOracle, CpuState.setMem]
  have ht' : t ≠ 31#5 := by simpa using ht
  simp at hf; simp [hf, ht']

theorem e_stxr (u u' : State) (rs n t : BitVec 5) (rel : Bool) (ea : BitVec 64) (hd : u.dit = true)
    (hn : (n == 31#5) = false) (hea : u.regs.read n = ea)
    (hal : ea &&& 3#64 = 0#64) (hw : u.mem.canWrite ea 4 = true) :
    instEffects u u' (.stxr .W32 rel (.gpr rs) (.gpr n) (.gpr t)) = [.memWrite ea 4] := by
  simp [instEffects, hd, isDitCovered, instEffectsBase, checkRegSPAligned, CpuState.readReg64,
    MemWidth.isAligned, hn, hea, hal, hw]

open Q812C (TR rd_wr upd)
open Q812L2

theorem SV.rebase {E E' u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) (h1 : E'.vregs = E.vregs)
    (h2 : E'.tpidrEl0 = E.tpidrEl0) (h3 : E'.fpsr = E.fpsr) (h4 : E'.exclFails = E.exclFails) :
    SV E' u X SP m v ps O :=
  ⟨h.pc, h.sp, h.mem, h.regs, h.fl, h.vregs.trans h1.symm, h.status, h.dit, h.tp.trans h2.symm,
    h.fpsr.trans h3.symm, h.excl.trans h4.symm, h.os, h.code⟩

theorem ws32 (m : Memory) (a : BitVec 64) (x : BitVec 32) :
    m.writeSized .W32 a (BitVec.setWidth 64 x) = m.write32 a x := by
  simp [Mem.writeSized]

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_M2
/-!
# q812 `nontrivial_free` (Brief S): the contract's pre- and postcondition, the entry context, the stop

* `NPre`, `NPost`: the published contract's pre- and postcondition (`ml2_nontrivialFreeOk_v2`);
* `QN`: the stop condition `ctCallOut_of_treach` asks;
* `NC`: what both runs have at the entry;
* `finalN`: `QN` at a return whose memory differs from the entry's only in bytes of the call's
  footprint, read-write, neither frozen nor in the GOT.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem NC.sec (c : NC env p s) (b : Bool) : MSecPre env p (s b) := (c.pre b).2.2.2.1

theorem NC.sp (c : NC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

theorem heapStatic_not_frozen {a : BitVec 64} (h : HeapStatic a) : ¬ FrozenStatic a := by
  intro hf
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at h
  simp only [FrozenStatic, InGot, InRange, libcAddr, InVmlock, vmlockAddr, InThreadDesc,
    threadDescAddr, gotAddr, gotLen] at hf
  have e1 : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
  have e2 : (0x1011000#64 : BitVec 64).toNat = 0x1011000 := rfl
  have e3 : (0x1011004#64 : BitVec 64).toNat = 0x1011004 := rfl
  rcases h with h | h | h <;> rcases hf with f | f | f | ⟨f, -⟩ <;> simp_all <;> omega

theorem heapStatic_not_got {a : BitVec 64} (h : HeapStatic a) : ¬ InGot a := fun hg =>
  heapStatic_not_frozen h (Or.inl hg)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_T1
/-!
# q812 `nontrivial_free` (Brief S): carrying `MBody` to a new pure state

`RT st st'`: every group of `st'` has a group of `st` with the same id, mapping length and address,
and `st'` has `st`'s `meta_area` pages, break and reservation count. Then `st'`'s regions lie in
`st`'s (`RT.reg`) and `MSep` carries over (`RT.msep`). `mbody_tr`: `MBody` of `st` at `s` gives
`MBody` of `st'` at `s'` from `MRep s' st'`, the same user blocks, the counts, the `meta` slots in
flight, and memory whose permissions, VM metadata and image bytes (outside the allocator's static
data) are unchanged.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

section
variable {st st' : MallocngState}

theorem gKey_eq {x y : GroupDesc} (h : gKey x = gKey y) :
    x.groupId = y.groupId ∧ x.mapPages = y.mapPages ∧ x.groupAddr = y.groupAddr := by
  unfold gKey at h
  simp only [Prod.mk.injEq] at h
  exact h

theorem RT.top (R : RT st st') {a : BitVec 64} (h : InTopGroup st' a) : InTopGroup st a := by
  obtain ⟨y, hy, h1, h2⟩ := h
  obtain ⟨x, hx, e⟩ := R.sub y hy
  obtain ⟨-, e2, e3⟩ := gKey_eq e
  exact ⟨x, hx, by rw [e2]; exact h1, by rw [e2, e3]; exact h2⟩

theorem RT.meta (R : RT st st') {a : BitVec 64} : InMetaArea st' a ↔ InMetaArea st a := by
  unfold InMetaArea; rw [R.ma]

theorem RT.brk (R : RT st st') {a : BitVec 64} : InBrkArea st' a ↔ InBrkArea st a := by
  unfold InBrkArea; rw [R.bs, R.bc]

theorem RT.reg (R : RT st st') {rs : List (BitVec 64 × Nat)} {a : BitVec 64}
    (h : InMRegion st' rs a) : InMRegion st rs a := by
  rcases h with h | h | h | h
  · exact Or.inl (R.top h)
  · exact Or.inr (Or.inl (R.meta.1 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (R.brk.1 h)))

theorem RT.msep (R : RT st st') {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (h : MSep env st rs) : MSep env st' rs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a ha => h1 a (R.reg ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
    fun a ha => ?_, h4, fun a ha => ?_, fun a ha => ?_, by rw [R.sh]; exact h7, h8⟩
  · obtain ⟨x1, hx1, e1⟩ := R.sub y1 hy1
    obtain ⟨x2, hx2, e2⟩ := R.sub y2 hy2
    obtain ⟨i1, m1, a1⟩ := gKey_eq e1
    obtain ⟨i2, m2, a2⟩ := gKey_eq e2
    rw [← m1, ← a1] at r1; rw [← m2, ← a2]
    exact h2 x1 hx1 x2 hx2 (by rw [m1]; exact p1) (by rw [m2]; exact p2)
      (by rw [i1, i2]; exact hid) a r1
  · obtain ⟨n1, n2⟩ := h3 a (R.top ha)
    exact ⟨n1, fun hb => n2 (R.brk.1 hb)⟩
  · exact fun hb => h5 a ha (R.brk.1 hb)
  · rcases h6 a (R.meta.1 ha) with h | h
    · exact Or.inl h
    · exact Or.inr (R.brk.2 h)

theorem libc_not_hs {a : BitVec 64} (h : InRange libcAddr 0x68 a) : ¬ HeapStatic a := by
  intro hs
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, libcAddr] at h hs
  rcases hs with hs | hs | hs <;> bv_omega

theorem l3_not_hs : ¬ HeapStatic (libcAddr + 3#64) := by
  have := libc_not_hs (libc_in 0 3 (by omega))
  simpa using this

/-- `MBody` for a new pure state and memory. -/
theorem mbody_tr {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)} {fl : List (BitVec 64)}
    {s s' : State} (h : MBody env L st rs fl s) (R : RT st st') (hrep : MRep s' st')
    (hub : userBlocks st' = userBlocks st)
    (hav1 : st'.availMetaAreas = st.availMetaAreas) (hav2 : st'.availMetaAreaBrk = st.availMetaAreaBrk)
    (hinit : st'.initDone ≠ 0)
    (hcnt : 101 * st'.metaAreas.length =
      st'.groups.length + st'.freeMetaRing.length + st'.availMetaCount + fl.length)
    (hfl : FlightOk st' fl)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (himg : ∀ a, InImage a → ¬ HeapStatic a → s'.mem.read8 a = s.mem.read8 a) :
    MBody env L st' rs fl s' := by
  obtain ⟨-, hsep, habs, hlive, -, x1, x2, x3, x4, -, -, l3, l48⟩ := h
  refine ⟨hrep, R.msep hsep, by unfold MAbs; rw [hub]; exact habs, ⟨hlive.1, fun f hf => ?_⟩,
    fun h0 => absurd h0 hinit, fun y hy hm i hi => ?_, fun a ha => ?_, ?_, fun a ha => ?_, hcnt, hfl,
    ?_, ?_⟩
  · refine ⟨(hlive.2 f hf).1, fun a ha => ?_⟩
    obtain ⟨y1, y2, y3⟩ := (hlive.2 f hf).2 a ha
    exact ⟨Q772.isRw_congr_q837l (hpv a) y1, y2, y3⟩
  · obtain ⟨x, hx, e⟩ := R.sub y hy
    obtain ⟨-, m1, a1⟩ := gKey_eq e
    rw [Q812X3.isAnon_congr (hpv _).2, ← a1]
    exact x1 x hx (by rw [m1]; exact hm) i (by rw [m1]; exact hi)
  · rw [(hpv a).1]; exact x2 a ha
  · intro h0; rw [hav1] at h0; obtain ⟨r, h1, h2, h3⟩ := x3 h0
    exact ⟨r, h1, by rw [hav2]; exact h2, by rw [hav1, hav2]; exact h3⟩
  · rw [(hpv a).1]
    exact x4 a (ha.imp_right (fun hb => R.brk.1 hb))
  · rw [himg _ image_l3 l3_not_hs]; exact l3
  · rw [readLe_congr 8 _ (fun j hj => himg _ (libc_image (libc_in j 48 (by omega)))
      (libc_not_hs (libc_in j 48 (by omega))))]
    exact l48

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_W1
/-!
# q812 `nontrivial_free` (Brief S): the entry's facts through `W`

`Vacated` gives `W = withUserSlot st gPos idx req off`, which meets `StateInv`. The vacated state
is `CoreFree3`'s replacement of `W` (`VD.pst`); `W`'s regions are `st`'s (`VD.rtW`, `VD.rtW'`), so
`MSep` carries to `W`; `W`'s user blocks are the live blocks and the vacated slot's (`VD.mabsW`).
The `freed_mask` bytes (`FW`) lie in the footprint, off the live blocks and the `meta` slots in
flight.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The vacated state as a replacement of `W`. -/
theorem VD.pst (V : VD st gPos idx g h3 req off) :
    st = sU (withUserSlot st gPos idx req off) V.gW idx (.free (some h3)) V.gW.freedMask
      st.nextAllocId :=
  V.stF_self.symm.trans (V.stF_eq g.freedMask)

/-- `W`'s regions are `st`'s. -/
theorem VD.rtW (V : VD st gPos idx g h3 req off) : RT st (withUserSlot st gPos idx req off) := by
  refine ⟨fun y hy => ?_, by rw [V.w], by rw [V.w], by rw [V.w], by rw [V.w]⟩
  rw [V.wgroups] at hy
  rcases List.mem_or_eq_of_mem_set hy with h | h
  · exact ⟨y, h, rfl⟩
  · exact ⟨g, V.mem, by rw [h]; rfl⟩

theorem VD.rtW' (V : VD st gPos idx g h3 req off) : RT (withUserSlot st gPos idx req off) st := by
  refine ⟨fun y hy => ?_, by rw [V.w], by rw [V.w], by rw [V.w], by rw [V.w]⟩
  by_cases e : y.groupId = g.groupId
  · rw [V.eq hy e]; exact ⟨V.gW, V.wmem, rfl⟩
  · refine ⟨y, ?_, rfl⟩
    rw [V.wgroups]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    have hne : i ≠ gPos := by
      rintro rfl; exact e (by rw [V.gget])
    have : (st.groups.set gPos V.gW)[i]'(by simpa using hi) = st.groups[i] := by
      rw [List.getElem_set_ne (Ne.symm hne)]
    rw [← this]; exact List.getElem_mem _

theorem VD.init (V : VD st gPos idx g h3 req off) : st.initDone ≠ 0 := by
  intro h0
  have h0' : (withUserSlot st gPos idx req off).initDone = 0 := by rw [V.w]; exact h0
  have := (V.hsi.2.2.2.2.2.2.1 h0').2.2.2.2.2.1
  have hm := V.wmem
  rw [this] at hm
  cases hm

/-- `W`'s user blocks: the live blocks and the vacated slot's. -/
theorem VD.mabsW (V : VD st gPos idx g h3 req off) {L : Live} (habs : MAbs st L) :
    MAbs (withUserSlot st gPos idx req off)
      (L ++ [(V.gW.slotAddr idx + BitVec.ofNat 64 (16 * off), req)]) := by
  obtain ⟨A, B, h1, h2⟩ := ub_split0 V.vs (some h3)
  have e : userBlocks st = A ++ B := by
    rw [← h2, ← ub_sU V.hsi V.wmem (fm := V.gW.freedMask) (N := st.nextAllocId), ← V.pst]
  unfold MAbs at *
  rw [h1]
  rw [e] at habs
  refine (habs.append_right _).trans ?_
  rw [List.append_assoc]
  exact List.Perm.append_left A (List.perm_append_singleton _ _)

/-- A `meta` slot of a carved `meta_area` page is not in flight if no group or free `meta` has it
... : the bytes of a group's `meta` are off the `meta` slots in flight. -/
theorem meta_noFlight {X : MallocngState} (hsi : StateInv X) {x : GroupDesc} (hx : x ∈ X.groups)
    {fl : List (BitVec 64)} (hfl : ∀ m ∈ fl, (∃ ma ∈ X.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧ m ∉ X.groups.map GroupDesc.metaAddr)
    {y : Nat} (hy : y < 40) : ¬ InFlight fl (x.metaAddr + BitVec.ofNat 64 y) := by
  rintro ⟨m, hm, h1, h2⟩
  obtain ⟨⟨ma, hma, k, hk, rfl⟩, hn⟩ := hfl m hm
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  obtain ⟨B', k', hB', hT', hk', hM'⟩ := metaForm hsi hx
  have hmN : (ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat = ma.base.toNat + (24 + 40 * k) :=
    toNat_add_ofNat_q837l _ _ (by omega)
  have hxN : (x.metaAddr + BitVec.ofNat 64 y).toNat = B'.toNat + (24 + 40 * k') + y := by
    rw [hM', add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]; omega
  rw [hmN, hxN] at h1 h2
  have e : x.metaAddr + BitVec.ofNat 64 y =
      ma.base + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 (B'.toNat + (24 + 40 * k') + y -
        (ma.base.toNat + (24 + 40 * k))) := by
    apply BitVec.eq_of_toNat_eq
    rw [hxN, toNat_add_ofNat_q837l (ma.base + BitVec.ofNat 64 (24 + 40 * k)) _ (by rw [hmN]; omega), hmN]
    omega
  rw [hM'] at e
  have := (slot_eq hB' hc.2.1 hT' hc.2.2.2.1 hk' (by omega) hy (by omega) e).2
  rw [← hM'] at this
  exact hn (this ▸ List.mem_map_of_mem hx)

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.mb (c : NC env p s) (b : Bool) : MBody env p.L p.st p.rs p.fl (s b) := (c.pre b).2.2.1
theorem NC.anl (c : NC env p s) (b : Bool) : AvailNotLazy (s b) p.st := (c.pre b).2.1

theorem NC.regs (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    (s b).regs.read 0 = g.metaAddr ∧ (s b).regs.read 1 = BitVec.ofNat 64 p.idx ∧
      StackOk p.stackLo (ntFreeStack g.sc) (s b) := by
  obtain ⟨g', hg', h0, h1, hs⟩ := (c.pre b).2.2.2.2.2.2
  rw [V.hg] at hg'
  cases hg'
  exact ⟨h0, h1, hs⟩

/-- `MSep` for `W`. -/
theorem NC.msepW (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) :
    MSep env (withUserSlot p.st p.gPos p.idx req off) p.rs :=
  V.rtW.msep (c.mb false).2.1

theorem NC.liveW (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {a : BitVec 64}
    (ha : InMetaArea p.st a) : ¬ InLive p.L a := by
  intro hl
  refine meta_noLive V.hsi (c.msepW V) (V.mabsW (c.mb false).2.2.1) (V.rtW.meta.2 ha) ?_
  obtain ⟨e, he, hr⟩ := hl
  exact ⟨e, List.mem_append_left _ he, hr⟩

/-- The bytes of `g`'s `meta`: in the footprint, off `others` and the image. -/
theorem NC.metaFp (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {y : Nat} (hy : y < 40) :
    (InMRegion p.st p.rs (g.metaAddr + BitVec.ofNat 64 y) ∧ ¬ InLive p.L (g.metaAddr + BitVec.ofNat 64 y) ∧
      ¬ InFlight p.fl (g.metaAddr + BitVec.ofNat 64 y)) ∧
    ¬ env.others (g.metaAddr + BitVec.ofNat 64 y) ∧ ¬ InImage (g.metaAddr + BitVec.ofNat 64 y) := by
  have hm : InMetaArea p.st (g.metaAddr + BitVec.ofNat 64 y) :=
    V.rtW'.meta.2 (metaIn V.hsi V.wmem hy)
  have hsep := (c.mb false).2.1.1 _ (Or.inr (Or.inl hm))
  have hfl := (c.mb false).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨Or.inr (Or.inl hm), c.liveW V hm, ?_⟩, hsep.2.2.1, hsep.2.2.2⟩
  refine meta_noFlight V.hsi V.wmem (fl := p.fl) (fun m hm' => ?_) hy
  obtain ⟨h1, -, h2⟩ := hfl.2 m hm'
  refine ⟨by rw [← V.rtW'.ma]; exact h1, fun hin => h2 ?_⟩
  rw [V.wgroups, List.map_set] at hin
  rcases List.mem_or_eq_of_mem_set hin with h | h
  · exact h
  · rw [h]; exact (List.mem_map_of_mem V.mem : g.metaAddr ∈ _)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_F1b
/-!
# q812 `nontrivial_free` (Brief S): the frame and the `meta` reads at the entry

* `nM_rd`, `nM_wrote`, `nM_ML`: the prologue's frame (`nM`) read back, written only in the 32 bytes
  below the entry `sp`, and the same in both runs outside a set holding the frame;
* `frozen_image`: the frozen statics lie in the image;
* `zF_dec`: `last_idx` and `sizeclass` decoded from the flags byte and halfword;
* `NC.win`, `NC.meta`: the stack window's facts, and `g`'s `meta` words read through the frame.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (ML)

/-! ## The frame -/

theorem nM_rd (u : State) (B : BitVec 64) :
    (nM u B).read64 B = u.regs.read 29 ∧ (nM u B).read64 (B + 8#64) = u.regs.read 30 ∧
    (nM u B).read64 (B + 0x10#64) = u.regs.read 19 ∧
    (nM u B).read64 (B + 0x10#64 + 8#64) = u.regs.read 20 := by
  unfold nM
  refine ⟨?_, ?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

theorem win32_set {SP : BitVec 64} (h32 : 0x20 ≤ SP.toNat) (o : Nat) (ho : o + 8 ≤ 0x20) :
    Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) 8 := by
  have e : (SP + 0xffffffffffffffe0#64).toNat = SP.toNat - 0x20 :=
    toNat_subc SP 0x20 h32 (by decide) (by decide)
  exact win_set (by rw [toNat_addc _ o (by rw [e]; have := SP.isLt; omega), e]) ho h32

/-- The prologue only writes its frame. -/
theorem nM_wrote {u : State} {SP : BitVec 64} (h32 : 0x20 ≤ SP.toNat)
    (hW : ∀ a, Win SP 0x20 a → IsRw u.mem a) :
    Q772.Wrote (Win SP 0x20) u.mem (nM u (SP + 0xffffffffffffffe0#64)) := by
  have r := fun o ho => win_rwN32 (m := u.mem) h32 hW o ho
  have st := fun o ho => win32_set h32 o ho
  have w1 := Q772.Wrote.w64_q837l (u.regs.read 29) (by simpa using st 0 (by omega))
    (by simpa using r 0 (by omega))
  have w2 := w1.trans_q837l (Q772.Wrote.w64_q837l (u.regs.read 30) (st 8 (by omega)) (w1.rwN (r 8 (by omega))))
  have w3 := w2.trans_q837l (Q772.Wrote.w64_q837l (u.regs.read 19) (st 0x10 (by omega))
    (w2.rwN (r 0x10 (by omega))))
  have e18 : SP + 0xffffffffffffffe0#64 + 0x10#64 + 8#64 =
      SP + 0xffffffffffffffe0#64 + BitVec.ofNat 64 0x18 := by bv_omega
  have w4 := w3.trans_q837l (Q772.Wrote.w64_q837l (a := SP + 0xffffffffffffffe0#64 + 0x10#64 + 8#64)
    (u.regs.read 20) (by rw [e18]; exact st 0x18 (by omega))
    (by rw [e18]; exact w3.rwN (r 0x18 (by omega))))
  exact w4

/-- The prologues of two runs agree outside their frame. -/
theorem nM_ML {u₁ u₂ : State} {B : BitVec 64} {A : BitVec 64 → Prop}
    (h : ML A u₁.mem u₂.mem) (hA : ∀ o, o + 8 ≤ 0x20 → Q772.InSet A (B + BitVec.ofNat 64 o) 8) :
    ML A (nM u₁ B) (nM u₂ B) := by
  unfold nM
  have e18 : B + 0x10#64 + 8#64 = B + BitVec.ofNat 64 0x18 := by bv_omega
  exact (((h.w64in (by simpa using hA 0 (by omega)) _ _).w64in (hA 8 (by omega)) _ _).w64in
    (hA 0x10 (by omega)) _ _).w64in (by rw [e18]; exact hA 0x18 (by omega)) _ _

/-! ## The image -/

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InRange, libcAddr, InVmlock, vmlockAddr, InThreadDesc,
    threadDescAddr, gotAddr, gotLen] at h
  simp only [InImage, InRange]
  have e1 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1]
  rcases h with h | h | h | ⟨h, -⟩ <;> simp_all <;> omega

/-! ## The flags -/

theorem pack_mod (li sc mp : Nat) :
    packMetaFlags li true sc mp = packMetaFlags li true sc (mp % 2 ^ 52) := by
  unfold packMetaFlags
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-! ## The entry's stack window and `meta` reads -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- The 32 bytes below the entry `sp`. -/
theorem NC.win (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) :
    0x20 ≤ (s false).sp.toNat ∧ ∀ b a, Win (s false).sp 0x20 a →
      stackBelow p.stackLo (s b).sp a ∧ IsRw (s b).mem a ∧ ¬ InImage a ∧ env.others a := by
  have hk0 := (c.regs V false).2.2
  refine ⟨by have := hk0.1; unfold ntFreeStack at this; omega, fun b a ha => ?_⟩
  have hk := (c.regs V b).2.2
  have hb : stackBelow p.stackLo (s b).sp a := by
    have := hk.1; unfold ntFreeStack at this
    unfold Win at ha; unfold stackBelow; rw [c.sp b] at this ⊢; omega
  exact ⟨hb, (hk.2.2 a hb).1, (hk.2.2 a hb).2, (c.sec b).2.2 a hb⟩

theorem bytesAt_wr {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') {a : BitVec 64}
    {bs : List (BitVec 8)} (h : ∀ i < bs.length, ¬ A (a + BitVec.ofNat 64 i)) (hb : BytesAt m a bs) :
    BytesAt m' a bs := fun i hi =>
  ⟨w.isRw_q837l (hb i hi).1, by rw [w.rd _ (h i hi)]; exact (hb i hi).2⟩

/-- `g`'s `meta` bytes are off the stack window. -/
theorem NC.metaWin (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {y : Nat} (hy : y < 40) :
    ¬ Win (s false).sp 0x20 (g.metaAddr + BitVec.ofNat 64 y) := fun hw =>
  (c.metaFp V hy).2.1 ((c.win V).2 false _ hw).2.2.2

theorem NC.metaWin' (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (o : Nat)
    {n : Nat} (hn : o + n ≤ 40) : ∀ i < n, ¬ Win (s false).sp 0x20 (g.metaAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi
  rw [add_ofNat_add_q837l]
  exact c.metaWin V (by omega)

/-- `g`'s `meta` words through the prologue's frame. -/
theorem NC.meta (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 32#64) (Q812C.zF g) ∧
    U32At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 24#64) g.availMask ∧
    U32At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 28#64) g.freedMask := by
  have hw := c.win V
  have W := nM_wrote (u := s b) hw.1 (fun a ha => ((hw.2 b a ha).2.1))
  have hgr := (c.mb b).1.2.2.2.1 g V.mem
  refine ⟨bytesAt_wr W (fun i hi => c.metaWin' V 32 (n := 8) (by omega) i (by simpa [leBytes64] using hi))
      hgr.2.2.2.2.2.1,
    bytesAt_wr W (fun i hi => c.metaWin' V 24 (n := 4) (by omega) i (by simpa [leBytes32] using hi))
      hgr.2.2.2.1,
    bytesAt_wr W (fun i hi => c.metaWin' V 28 (n := 4) (by omega) i (by simpa [leBytes32] using hi))
      hgr.2.2.2.2.1⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_A1
/-!
# q812 `nontrivial_free` (Brief S): the `a_or` tail, `0x100b794` to the return

`aorTail`: from `0x100b794` (`x19 = meta`, `w1 = self`, the prologue's frame in place) through
`add x2, x19, #0x1c`, the `a_or` loop (`freed_mask |= self`), `mov x0, #0; mov x1, #0`, the
epilogue and `ret`, to the contract's stop `QN`, given the postcondition's pure and
representation clauses for any state whose memory is the final one.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (ML)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State}

theorem NC.excl (c : NC env p s) (b : Bool) : (s b).exclFails = (s false).exclFails := by
  cases b
  · rfl
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, lex, -, -⟩ := c.low
    exact lex.symm

theorem NC.hlt (c : NC env p s) (h32 : 0x20 ≤ (s false).sp.toNat) (b : Bool) :
    ((s false).sp + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := by
  rw [c.sp b, show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 0x20) from rfl,
    toNat_subc _ 0x20 h32 (by decide) (by decide)]; omega

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_A2
/-!
# q812 `nontrivial_free` (Brief S): the entry with the contract's values, and the freed-bit post

* `NC.entry`: `entryN` with `x0 = g.meta`, `w1 = idx` and `g`'s flags and masks read through the
  prologue's frame;
* `fF`, `stF_eq'`: the freed-bit state as `stM` (every group with `g`'s id gets the new mask);
* `postA`: the postcondition's pure and representation clauses for the freed-bit state at a return
  whose memory is the prologue's frame with the new `freed_mask` stored.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32)
open Q812L2
open Q812CF4 (ML)

/-! ## Small facts -/

theorem and3_of {x : BitVec 64} (h : x.toNat % 4 = 0) : x &&& 3#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (3 : Nat) % 2 ^ 64 = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

theorem x_cbnz32F (u : State) (t : BitVec 5) (off : BitVec 64)
    (h : u.regs.read t = 0#64) (ht : (t == 31#5) = false) :
    execInstPure (.cbz .W32 true (.gpr t) off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, ht, h,
    CpuState.advancePC]

theorem rd_w32_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a)
    (X : BitVec 64) (v : BitVec 32) : (m₁.write32 X v).read8 a = (m₂.write32 X v).read8 a := by
  unfold Mem.write32
  simp only [Q772.read8_write8]
  repeat' split
  all_goals first | rfl | exact h

theorem meta_al {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    (x.metaAddr + 0x1c#64) &&& 3#64 = 0#64 := by
  obtain ⟨B, k, hB, hT, hk, he⟩ := metaForm hsi hx
  apply and3_of
  rw [he, add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]
  omega

/-! ## The freed-bit state as `stM` -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-! ## The entry -/

/-! ## The frame's facts -/

theorem NC.frw (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    Q772.Wrote (Win (s false).sp 0x20) (s b).mem (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) :=
  nM_wrote (c.win V).1 (fun a ha => ((c.win V).2 b a ha).2.1)

theorem NC.frRw (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) (o : Nat)
    (ho : o + 8 ≤ 0x20) :
    Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      ((s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) 8 :=
  (c.frw V b).rwN (win_rwN32 (c.win V).1 (fun a ha => ((c.win V).2 b a ha).2.1) o ho)

/-- The two runs' frames agree outside the secrets after the call. -/
theorem NC.frML (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) :
    ML (nSecOut p (s false)).mem (nM (s false) ((s false).sp + 0xffffffffffffffe0#64))
      (nM (s true) ((s false).sp + 0xffffffffffffffe0#64)) := by
  have hlow := c.low
  obtain ⟨-, -, -, -, -, -, lm, -⟩ := hlow
  refine nM_ML (fun a ha => lm a (fun h => ha (Or.inl h))) (fun o ho i hi => ?_)
  exact Or.inr ((c.win V).2 false _ (win32_set (c.win V).1 o ho i hi)).1

/-- The bytes of the frame window: in the footprint, read-write, neither frozen nor in the GOT. -/
theorem NC.winA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : Win (s false).sp 0x20 a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  obtain ⟨h1, h2, h3', -⟩ := (c.win V).2 b a ha
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h1))), h2, fun hf => h3' (frozen_image hf),
    fun hg => h3' (frozen_image (Or.inl hg))⟩

/-! ## The freed-bit post -/

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_Q1
/-!
# q812 `nontrivial_free` (Brief S): a full group gets a free slot (`mask = 0`)

* `aorA`: from `0x100b794` with the prologue's frame as memory, the `a_or` tail to `QN` with the
  new state `stF p.st g (freed ||| self)`, given that state's invariants;
* `qRun`: `0x100b370`–`0x100b75c` when `mask = 0` and `sc < 48`: `cbnz w3` falls through,
  `cmp w0, #47; b.le`, `x3 = active[sc]`, `cmp x3, x19; b.eq` (to the `a_or` tail when the group
  heads its ring, else on to `queue` at `0x100b760`);
* `caseQH`: the case where the group heads its active ring.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64)
open Q812L2
open Q812CF4 (ML)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem sxtw_small (c : Nat) (h : c < 2 ^ 31) : sxtwV (BitVec.ofNat 64 c) = BitVec.ofNat 64 c := by
  unfold sxtwV
  have hb : (BitVec.ofNat 64 c)[31] = false := by
    have : (BitVec.ofNat 64 c).toNat < 2^31 := by simp; omega
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD]; exact Nat.testBit_lt_two_pow this
  simp [evalBitfield]
  apply BitVec.eq_of_toNat_eq
  simp [hb]
  rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem ctx_hs (j : Nat) (hj : j < 0x3a0) : HeapStatic (mallocCtxAddr + BitVec.ofNat 64 j) := by
  left
  simp only [InRange, mallocCtxAddr]
  have e : (0x1011218#64 + BitVec.ofNat 64 j).toNat = 0x1011218 + j :=
    toNat_add_ofNat_q837l _ _ (by simp; omega)
  rw [e]
  exact ⟨by simp, by simp; omega⟩

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.ctxW (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) (j : Nat)
    (hj : j < 0x3a0) : ¬ Win (s false).sp 0x20 (mallocCtxAddr + BitVec.ofNat 64 j) := fun hw =>
  ((c.win V).2 b _ hw).2.2.1 (heapStatic_image (ctx_hs j hj))

/-- A context word read through the prologue's frame. -/
theorem NC.ctx64 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {j : Nat}
    (hj : j + 8 ≤ 0x3a0) {v : BitVec 64} (h : U64At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 j) v) :
    U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + BitVec.ofNat 64 j) v :=
  bytesAt_wr (c.frw V b) (fun i hi => by
    rw [add_ofNat_add_q837l]; exact c.ctxW V b _ (by simp [leBytes64] at hi; omega)) h

theorem ctx_act {m : Memory} {st : MallocngState} (h : CtxRep m st) (sc : Nat) (hsc : sc < 48) :
    U64At m (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) (activeHeadMeta st sc) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h12, _⟩ := h
  exact h12 sc hsc

end


/-! ## The group heads its ring -/

theorem si_metas' {st : MallocngState} (hsi : StateInv st) :
    (st.groups.map GroupDesc.metaAddr).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E1
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the ring with one group appended (lists)

`ringPrev`/`ringNext` of `A ++ [a]` against those of `A`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem getD_app_left {α : Type} (A : List α) (a d : α) {i : Nat} (hi : i < A.length) :
    (A ++ [a]).getD i d = A.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

theorem getD_app_right {α : Type} (A : List α) (a d : α) : (A ++ [a]).getD A.length d = a := by
  simp [List.getD]

theorem app_ne_empty {α : Type} (A : List α) (a : α) : (A ++ [a]).isEmpty = false := by
  cases A <;> rfl

theorem isEmpty_ne {α : Type} {A : List α} (h : 0 < A.length) : A.isEmpty = false := by
  cases A with
  | nil => simp at h
  | cons _ _ => rfl

/-- The new head's predecessor: the appended address. -/
theorem ringPrev_app0 (A : List (BitVec 64)) (a : BitVec 64) : ringPrev (A ++ [a]) 0 = a := by
  unfold ringPrev
  rw [app_ne_empty]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rw [show 0 + (A.length + 1) - 1 = A.length by omega, Nat.mod_eq_of_lt (by omega),
    getD_app_right]

theorem ringPrev_app (A : List (BitVec 64)) (a : BitVec 64) {i : Nat} (h1 : 1 ≤ i)
    (h2 : i < A.length) : ringPrev (A ++ [a]) i = ringPrev A i := by
  unfold ringPrev
  rw [app_ne_empty, isEmpty_ne (by omega)]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rw [show i + (A.length + 1) - 1 = (i - 1) + (A.length + 1) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega), getD_app_left _ _ _ (by omega),
    show i + A.length - 1 = (i - 1) + A.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem ringPrev_appN (A : List (BitVec 64)) (a : BitVec 64) :
    ringPrev (A ++ [a]) A.length = A.getLast?.getD a := by
  unfold ringPrev
  rw [app_ne_empty]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rcases Nat.eq_zero_or_pos A.length with h | h
  · rw [List.length_eq_zero_iff.1 h]; simp [List.getD]
  · rw [show A.length + (A.length + 1) - 1 = (A.length - 1) + (A.length + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), getD_app_left _ _ _ (by omega),
      List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [List.getD, List.getElem?_eq_getElem (show A.length - 1 < A.length by omega)]

theorem ringNext_app (A : List (BitVec 64)) (a : BitVec 64) {i : Nat} (h2 : i + 1 < A.length) :
    ringNext (A ++ [a]) i = ringNext A i := by
  unfold ringNext
  rw [app_ne_empty, isEmpty_ne (by omega)]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rw [Nat.mod_eq_of_lt (by omega), getD_app_left _ _ _ h2, Nat.mod_eq_of_lt h2]

theorem ringNext_appL (A : List (BitVec 64)) (a : BitVec 64) (h : 0 < A.length) :
    ringNext (A ++ [a]) (A.length - 1) = a := by
  unfold ringNext
  rw [app_ne_empty]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rw [show A.length - 1 + 1 = A.length by omega, Nat.mod_eq_of_lt (by omega), getD_app_right]

theorem ringNext_appN (A : List (BitVec 64)) (a : BitVec 64) :
    ringNext (A ++ [a]) A.length = A.head?.getD a := by
  unfold ringNext
  rw [app_ne_empty]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rw [Nat.mod_self]
  cases A <;> simp [List.getD]

/-! ## `sU` with ring links and active rings replaced (after `CoreFree3`'s `UH`) -/

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E2
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the state's invariants

`eP st g`, `eN st g`, `eAr st g`: the ring links and active rings after `queue` appends `g` to the
ring of its class (`R ++ [g]`, `R = st.activeRings[g.sc]`): `g` gets the old tail and head as
neighbours, the head's `prev` and the tail's `next` become `g` (both, for a one-group ring); an
empty ring becomes `[g]` with `g` its own neighbour. `UQ.siE`: `StateInv` of the new state.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem fmeta_mem {st : MallocngState} (hids : (st.groups.map GroupDesc.groupId).Nodup)
    {x : GroupDesc} (hx : x ∈ st.groups) : fmeta st x.groupId = x.metaAddr := by
  unfold fmeta
  cases hf : st.groups.find? (fun z => z.groupId == x.groupId) with
  | none =>
    have := List.find?_eq_none.1 hf x hx
    simp at this
  | some z =>
    have hz := List.mem_of_find?_eq_some hf
    have e := List.find?_some hf
    simp only [beq_iff_eq] at e
    show z.metaAddr = x.metaAddr
    rw [nodup_map_inj hids hz hx e]

theorem nodup_idx {α : Type} {l : List α} (h : l.Nodup) {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) (e : l[i] = l[j]) : i = j := by
  have hp := List.pairwise_iff_getElem.1 h
  rcases Nat.lt_trichotomy i j with c | c | c
  · exact absurd e (hp i j hi hj c)
  · exact c
  · exact absurd e.symm (hp j i hj hi c)

section
variable {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
  {N : Nat} {P Nx : GroupDesc → BitVec 64} {ar : List (List Nat)}

theorem si_ring {X : MallocngState} (hsi : StateInv X) (sc : Nat) (hsc : sc < X.activeRings.length) :
    RingOk X sc (X.activeRings[sc]'hsc) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h sc hsc

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E3
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the vacated state

The group of a `Vacated` state with no bit in a mask, not its ring's head, is off its ring;
`queue` appends it and `a_or` sets its slot's `freed_mask` bit. `VD.invQ`: the new state
`stQ` (on `st`'s groups: `stM` of `lk (eP W gW) (eN W gW) ∘ fF g.groupId fm`) meets `StateInv`,
`MExtraInv` and `NoEmptyTrimmed`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- `fmeta` depends only on the ids and `meta` addresses. -/
theorem find_pr (i : Nat) : ∀ (l1 l2 : List GroupDesc),
    l1.map (fun x => (x.groupId, x.metaAddr)) = l2.map (fun x => (x.groupId, x.metaAddr)) →
    (match l1.find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) =
    (match l2.find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [List.find?_cons, List.find?_cons, h1]
    cases (b.groupId == i)
    · exact find_pr i l1 l2 h3
    · exact h2

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.fmetaW (V : VD st gPos idx g h3 req off) (i : Nat) :
    fmeta (withUserSlot st gPos idx req off) i = fmeta st i := by
  unfold fmeta
  refine find_pr i _ _ ?_
  rw [V.wgroups, List.map_set]
  exact set_self' (by simpa using V.gpos) (by rw [List.getElem_map, V.gget]; rfl)

/-- `activeHeadMeta` by `fmeta`. -/
theorem ahm_eq (X : MallocngState) (sc : Nat) :
    activeHeadMeta X sc = ((X.activeRings.getD sc []).head?.map (fmeta X)).getD 0#64 := by
  unfold activeHeadMeta
  cases (X.activeRings.getD sc []).head? with
  | none => rfl
  | some i => rfl

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E4
/-!
# q812 `nontrivial_free` (Brief S): `MRep` after stores to ring links, masks and active heads

`LW st a`: `a` is a byte of the `prev`, `next` or `freed_mask` word of a group's `meta`;
`ActW a`: `a` is a byte of an active-ring head word of `__malloc_context`. `mrepL`: when memory
changes only at such bytes, and holds there the new links, masks and heads, `MRep` passes to
`stM st f ar` for any `f` that changes only those three fields.
(After `CoreFree7.mrepF`, which does this for one `freed_mask` word.)
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem act_img {a : BitVec 64} (h : ActW a) : InImage a := by
  obtain ⟨j, hj, rfl⟩ := h
  exact heapStatic_image (ctx_hs _ (by omega))

theorem ctx_notAct (o : Nat) (ho : o < 0x50 ∨ (0x1d0 ≤ o ∧ o < 0x3a0)) :
    ¬ ActW (mallocCtxAddr + BitVec.ofNat 64 o) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  omega

theorem lock_notAct (i : Nat) (hi : i < 4) : ¬ ActW (mallocLockAddr + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocLockAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocLockAddr, mallocCtxAddr] at this
  omega

theorem repl_notAct (i : Nat) (hi : i < 4) : ¬ ActW (mallocReplacedAddr + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocReplacedAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocReplacedAddr, mallocCtxAddr] at this
  omega

theorem lock_hs (i : Nat) (hi : i < 4) : HeapStatic (mallocLockAddr + BitVec.ofNat 64 i) := by
  right; left
  simp only [InRange, mallocLockAddr]
  rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]
  simp; omega

theorem repl_hs (i : Nat) (hi : i < 4) : HeapStatic (mallocReplacedAddr + BitVec.ofNat 64 i) := by
  right; right
  simp only [InRange, mallocReplacedAddr]
  rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]
  simp; omega

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)}

theorem meta_reg (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat} (hy : y < 40) :
    InMRegion st rs (x.metaAddr + BitVec.ofNat 64 y) :=
  Or.inr (Or.inl (metaIn hsi hx hy))

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E5
/-!
# q812 `nontrivial_free` (Brief S): `queue`, helpers for the run

* `x_cbz64T`, `sStpG` (a pair store through a register; after `AllocMetaV3_G`);
* `mDisj`, `bw64`, `bw32`: words of distinct `meta`s (or distinct offsets of one) are apart, so a
  store to one keeps the bytes of the other;
* `VD.ringQ`: the head and tail of a non-empty ring; `VD.ahm0`: the head word is zero iff the ring
  is empty;
* `NC.metaFpX`: any group's `meta` bytes lie in the call's footprint.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

theorem x_cbz64T (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r = 0#64) :
    execInstPure (.cbz .W64 false (.gpr r) off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.setPC]

theorem x_stpG (u : State) (rt1 rt2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hal : checkAddrSPAligned u addr = true) (hea : evalAddrMode u addr = (ea, none))
    (hw1 : Q772.RwN u.mem ea 8) (hw2 : Q772.RwN u.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 rt1 rt2 addr) u =
      { u with
        mem := (u.mem.write64 ea (u.readReg64 rt1)).write64 (ea + 8#64) (u.readReg64 rt2)
        pc := u.pc + 4#64 } := by
  simp only [execInstPure, execStp, hal, hea, MemWidth.bytes, Q772.canWrite_rw hw1,
    Q772.canWrite_rw hw2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.writeSized, CpuState.setMem, CpuState.advancePC]

theorem e_stpG (u u' : State) (rt1 rt2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hd : u.dit = true) (hal : checkAddrSPAligned u addr = true) (hea : (evalAddrMode u addr).1 = ea)
    (hw1 : Q772.RwN u.mem ea 8) (hw2 : Q772.RwN u.mem (ea + 8#64) 8) :
    instEffects u u' (.stp .W64 rt1 rt2 addr) = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase, hal, hea, pairMemWidth,
    MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self]

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- `stp rt1, rt2, [addr]` of `x1 b`, `x2 b` at `ea`. -/
theorem sStpG (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (rt1 rt2 : Reg)
    (addr : AddrMode) (ea : BitVec 64) (x1 x2 : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 rt1 rt2 addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw1 : ∀ b, Q772.RwN (m b) ea 8) (hw2 : ∀ b, Q772.RwN (m b) (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 rt1 = x1 b) (hv2 : ∀ b, (S b).readReg64 rt2 = x2 b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (((m b).write64 ea (x1 b)).write64 (ea + 8#64) (x2 b))
        (v b) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have r1 : ∀ b, Q772.RwN (S b).mem ea 8 := fun b => by rw [(hS b).mem]; exact hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem (ea + 8#64) 8 := fun b => by rw [(hS b).mem]; exact hw2 b
  refine Q812L2.stM hS hlt o _ (X + 4#64) SP
    (fun b => ((m b).write64 ea (x1 b)).write64 (ea + 8#64) (x2 b))
    [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec (fun b => ?_) (fun b => ?_)
    (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv (fun e => by cases e)
  · rw [x_stpG (S b) rt1 rt2 addr ea (hal _) (hea b) (r1 b) (r2 b), hv1 b, hv2 b, (hS b).mem,
      (hS b).pc, ← (hS b).sp]
  · exact e_stpG _ _ rt1 rt2 addr ea (hS b).dit (hal _) (by rw [hea b]) (r1 b) (r2 b)
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

end

theorem rd_w64_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a)
    (X : BitVec 64) (v : BitVec 64) : (m₁.write64 X v).read8 a = (m₂.write64 X v).read8 a := by
  unfold Mem.write64
  simp only [Q772.read8_write8]
  repeat' split
  all_goals first | rfl | exact h

/-! ## `meta` words -/

/-! ## The ring of the vacated group -/

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.memSt (V : VD st gPos idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot st gPos idx req off).groups) (h : x.groupId ≠ g.groupId) :
    x ∈ st.groups := by
  rw [V.wgroups] at hx
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  by_cases e : i = gPos
  · subst e; simp at he; exact absurd (he ▸ rfl) h
  · rw [List.getElem_set_ne (Ne.symm e)] at he
    rw [← he]; exact List.getElem_mem _

theorem VD.memW (V : VD st gPos idx g h3 req off) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId ≠ g.groupId) : x ∈ (withUserSlot st gPos idx req off).groups := by
  rw [V.wgroups]
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  by_cases e : i = gPos
  · subst e; rw [V.gget] at he; exact absurd (he ▸ rfl) h
  · have hi' : i < (st.groups.set gPos V.gW).length := by simpa using hi
    have : (st.groups.set gPos V.gW)[i] = x := by rw [List.getElem_set_ne (Ne.symm e)]; exact he
    rw [← this]; exact List.getElem_mem _

/-- Every group of `st` has a group of `W` at the same `meta`, `group` and footprint. -/
theorem VD.geo (V : VD st gPos idx g h3 req off) {x : GroupDesc} (hx : x ∈ st.groups) :
    ∃ x' ∈ (withUserSlot st gPos idx req off).groups, x'.metaAddr = x.metaAddr ∧
      x'.groupAddr = x.groupAddr ∧ fpLen x' = fpLen x := by
  by_cases h : x.groupId = g.groupId
  · rw [V.eq hx h]; exact ⟨V.gW, V.wmem, rfl, rfl, rfl⟩
  · exact ⟨x, V.memW hx h, rfl, rfl, rfl⟩

end

/-! ## Footprint of any group's `meta` -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.metaFpX (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) {y : Nat} (hy : y < 40) :
    (InMRegion p.st p.rs (x.metaAddr + BitVec.ofNat 64 y) ∧ ¬ InLive p.L (x.metaAddr + BitVec.ofNat 64 y) ∧
      ¬ InFlight p.fl (x.metaAddr + BitVec.ofNat 64 y)) ∧
    ¬ env.others (x.metaAddr + BitVec.ofNat 64 y) ∧ ¬ InImage (x.metaAddr + BitVec.ofNat 64 y) := by
  have hm : InMetaArea p.st (x.metaAddr + BitVec.ofNat 64 y) :=
    V.rtW'.meta.2 (metaIn V.hsi hx hy)
  have hsep := (c.mb false).2.1.1 _ (Or.inr (Or.inl hm))
  have hfl := (c.mb false).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨Or.inr (Or.inl hm), c.liveW V hm, ?_⟩, hsep.2.2.1, hsep.2.2.2⟩
  refine meta_noFlight V.hsi hx (fl := p.fl) (fun m hm' => ?_) hy
  obtain ⟨h1, -, h2⟩ := hfl.2 m hm'
  refine ⟨by rw [← V.rtW'.ma]; exact h1, fun hin => h2 ?_⟩
  rw [V.wgroups, List.map_set] at hin
  rcases List.mem_or_eq_of_mem_set hin with h | h
  · exact h
  · rw [h]; exact (List.mem_map_of_mem V.mem : g.metaAddr ∈ _)

/-- A `meta` byte is off the stack window. -/
theorem NC.metaWinX (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) {y : Nat} (hy : y < 40) :
    ¬ Win (s false).sp 0x20 (x.metaAddr + BitVec.ofNat 64 y) := fun hw =>
  (c.metaFpX V hx hy).2.1 ((c.win V).2 false _ hw).2.2.2

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E6
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the stores

`chN m M H T`: the four stores of `queue` into a non-empty ring with head `meta` `H` and tail
`meta` `T` (`g->next = H; g->prev = T; T->next = g; H->prev = g`); `chE m M a`: the three stores
into an empty ring (`g->prev = g->next = g; active[sc] = g`, the head word at `a`). The words each
store leaves, and the words they keep.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

theorem u64w {m : Memory} {a v : BitVec 64} (h : Q772.RwN m a 8) : U64At (m.write64 a v) a v := by
  have W := Q772.Wrote.w64_q837l (A := fun _ => True) v (fun _ _ => trivial) h
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨W.isRw_q837l (h i hi8), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

/-! ## The empty ring -/

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E7
/-!
# q812 `nontrivial_free` (Brief S): `queue`, entry facts

The vacated group's links are zero (it is off its ring); every group of `W` has its link and
`freed_mask` words in the entry memory and through the prologue's frame; the queued state's
active heads (`ahmQ`); the group maps `fQ` field by field.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

theorem u32w {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Q772.RwN m a 4) :
    U32At (m.write32 a v) a v := by
  intro i hi
  have hi4 : i < 4 := by simpa [leBytes32] using hi
  refine ⟨(Q772.Wrote.w32 (A := fun _ => True) v (fun _ _ => trivial) h).isRw_q837l (h i hi4), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.write32
  rcases this with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.idW (V : VD st gPos idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot st gPos idx req off).groups) (h : x.groupId = g.groupId) : x = V.gW :=
  nodup_map_inj (si_ids V.hsi) hx V.wmem h

theorem VD.gfX (V : VD st gPos idx g h3 req off) {x : GroupDesc} (hx : x ∈ st.groups) : GFacts x := by
  by_cases h : x.groupId = g.groupId
  · rw [V.eq hx h]
    have := gfacts_gU (gfacts (si_wf V.hsi _ V.wmem)) (ns := .free (some h3)) rfl (idx := idx)
      g.freedMask
    rw [gU_gW V] at this
    exact this
  · exact gfacts (si_wf V.hsi _ (V.memW hx h))

/-- `metaAddr` determines the group of `W`. -/
theorem VD.metaInj (V : VD st gPos idx g h3 req off) {x y : GroupDesc}
    (hx : x ∈ (withUserSlot st gPos idx req off).groups) (hy : y ∈ (withUserSlot st gPos idx req off).groups)
    (h : x.metaAddr = y.metaAddr) : x = y :=
  nodup_map_inj (si_metas' V.hsi) hx hy h

end

/-! ## Entry memory -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- A `meta` word of a group of `W` through the prologue's frame. -/
theorem NC.nmX (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) {o n : Nat} (ho : o + n ≤ 40)
    {bs : List (BitVec 8)} (hl : bs.length = n)
    (h : BytesAt (s b).mem (x.metaAddr + BitVec.ofNat 64 o) bs) :
    BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (x.metaAddr + BitVec.ofNat 64 o) bs :=
  bytesAt_wr (c.frw V b) (fun i hi => by rw [add_ofNat_add_q837l]; exact c.metaWinX V hx (by omega)) h

/-- Every group of `W` has a group of `st` with the same `meta` words in memory. -/
theorem NC.grW (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) :
    ∃ y ∈ p.st.groups, y.metaAddr = x.metaAddr ∧ y.prevMeta = x.prevMeta ∧ y.nextMeta = x.nextMeta ∧
      y.freedMask = x.freedMask ∧ GroupRep (s b).mem y := by
  by_cases h : x.groupId = g.groupId
  · rw [V.idW hx h]; exact ⟨g, V.mem, rfl, rfl, rfl, rfl, (c.mb b).1.2.2.2.1 g V.mem⟩
  · exact ⟨x, V.memSt hx h, rfl, rfl, rfl, rfl, (c.mb b).1.2.2.2.1 x (V.memSt hx h)⟩

theorem NC.lkS (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) :
    U64At (s b).mem (x.metaAddr + 0#64) x.prevMeta ∧ U64At (s b).mem (x.metaAddr + 8#64) x.nextMeta ∧
      U32At (s b).mem (x.metaAddr + 28#64) x.freedMask := by
  obtain ⟨y, hy, e1, e2, e3, e4, hr⟩ := c.grW V b hx
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.add_zero, ← e1, ← e2]; exact hr.1
  · rw [← e1, ← e3]; exact hr.2.1
  · rw [← e1, ← e4]; exact hr.2.2.2.2.1

theorem NC.lkN (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) :
    U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (x.metaAddr + 0#64) x.prevMeta ∧
      U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (x.metaAddr + 8#64) x.nextMeta ∧
      U32At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (x.metaAddr + 28#64) x.freedMask := by
  have h := c.lkS V b hx
  exact ⟨c.nmX V b hx (o := 0) (by omega) (len_leBytes64_q837l _) h.1,
    c.nmX V b hx (o := 8) (by omega) (len_leBytes64_q837l _) h.2.1,
    c.nmX V b hx (o := 28) (by omega) (len_leBytes32_q837l _) h.2.2⟩

/-- An active-head word in the entry memory and through the frame. -/
theorem NC.actS (c : NC env p s) (b : Bool) {sc : Nat} (hsc : sc < 48) :
    U64At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) (activeHeadMeta p.st sc) :=
  ctx_act (c.mb b).1.1 sc hsc

/-- The bytes `queue` may change: in the footprint, read-write, neither frozen nor in the GOT. -/
theorem NC.lwA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  rcases ha with ⟨x, hx, y, hy, rfl⟩ | ⟨j, hj, rfl⟩
  · have hy40 : y < 40 := by omega
    obtain ⟨h1, -, h3'⟩ := c.metaFpX V hx hy40
    have hrw : IsRw (s b).mem (x.metaAddr + BitVec.ofNat 64 y) := by
      have h := c.lkS V b hx
      rcases hy with hy | hy
      · by_cases h8 : y < 8
        · have := (h.1 y (by simp [leBytes64]; omega)).1
          rw [add_ofNat_add_q837l, Nat.zero_add] at this; exact this
        · have := (h.2.1 (y - 8) (by simp [leBytes64]; omega)).1
          rw [add_ofNat_add_q837l, show 8 + (y - 8) = y by omega] at this; exact this
      · have := (h.2.2 (y - 28) (by simp [leBytes32]; omega)).1
        rw [add_ofNat_add_q837l, show 28 + (y - 28) = y by omega] at this; exact this
    exact ⟨Or.inl h1, hrw, fun hf => h3' (frozen_image hf), fun hg => h3' (frozen_image (Or.inl hg))⟩
  · have hs := ctx_hs (0x50 + j) (by omega)
    have hrw : IsRw (s b).mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + j)) := by
      have := ((c.actS b (sc := j / 8) (by omega)) (j % 8) (by simp [leBytes64]; omega)).1
      rw [add_ofNat_add_q837l, show 0x50 + 8 * (j / 8) + j % 8 = 0x50 + j by omega] at this
      exact this
    exact ⟨Or.inr (Or.inl hs), hrw, heapStatic_not_frozen hs, heapStatic_not_got hs⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E11
/-!
# q812 `nontrivial_free` (Brief S): `queue` into a non-empty ring, and case QN

`qTailN`: `0x100b778`–`0x100b790` (`g->next = H; g->prev = H->prev; T->next = g; H->prev = g`)
and `a_or`. `caseQN`: the group was full (`mask = 0`) and is not its ring's head: `queue`
appends it to its ring and `a_or` sets the freed bit. `hqn`: Brief S's `HQN`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_cbz64F (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr r) off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.advancePC]

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E12
/-!
# q812 `nontrivial_free` (Brief S): case QN

`caseQN`: the group was full (`mask = 0`) and is not its ring's head: the entry, the head test,
`queue` (`0x100b760`–`0x100b7c4`) and `a_or`. `hqn`: Brief S's `HQN k`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_cbnz64F (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r = 0#64) :
    execInstPure (.cbz .W64 true (.gpr r) off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.advancePC]

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K3
/-!
# q812 `nontrivial_free` (Brief S): the kept group, `0x100b404` to `a_or`

`kTail`: `g->next == g`, `is_bouncing(sc)` (`sc - 7 ≤ 31`, `bounces[sc-7] ≥ 100`), the usage test
(`9·cnt ≤ usage ∧ cnt < 20` fails), then `mask ≠ 0` straight to `a_or`, or `mask = 0` with the group
heading its ring (`VD.ahmK`) and `a_or`. `caseK`: the kept case from the entry, ending in `stF` with
the invariants of `VD.invK`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

theorem k_add32 (u : State) (d n : BitVec 5) (imm : BitVec 12) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x + BitVec.setWidth 32 imm)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx, Q812C.awc32_add]

theorem k_add32n (u : State) (d n : BitVec 5) (imm : BitVec 12) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (ha : a + c < 2 ^ 32) (hc : imm.toNat = c)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a + c)), pc := u.pc + 4#64 } := by
  have e : BitVec.ofNat 64 a = BitVec.setWidth 64 (BitVec.ofNat 32 a) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [k_add32 u d n imm (BitVec.ofNat 32 a) (by rw [hx, e]) hd hn]
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 a + BitVec.setWidth 32 imm) = BitVec.ofNat 64 (a + c) := by
    apply BitVec.eq_of_toNat_eq; simp [hc]; omega
  rw [e2]

theorem k_x_b (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.setPC]

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem ctx_use {m : Memory} {st : MallocngState} (h : CtxRep m st) (sc : Nat) (hsc : sc < 48) :
    U64At m (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) (st.usageByClass.getD sc 0#64) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h13, _⟩ := h
  exact h13 sc hsc

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K7
/-!
# q812 `nontrivial_free` (Brief S): `free_group` with its own mapping, `0x100b4f4`–`0x100b538`

`seqRun`: `maplen != 0` (the `b.eq` to the nested case at `0x100b4fc` not taken), `step_seq` without
the wrap (`seq != 255`: `seq += 1`), `record_seq(sc)` (`unmap_seq[sc-7] = seq` when `sc - 7 < 32`),
on any memory with the flags word, the `seq` byte and the record byte; the memory after it is
`mSeq m q sc`. `stRF`: a step writing a register and the flags.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- A register write `d := x b` with flags `p b`, no effects, next pc `Y`. -/
theorem stRF {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (d : BitVec 5) (x : Bool → BitVec 64) (p : Bool → PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) =
      { S b with regs := (S b).regs.write d (x b), pstate := p b, pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (upd (v b) d (x b)) (some (p b)) (O b)) → TR k s T Q)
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
    · exact H.regs j, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl,
    H.os, H.code⟩

theorem zF_page52 {g : GroupDesc} (hli : g.lastIdx < 32) (hsc : g.sc < 64) (hfr : g.freeable = true)
    (hmp : g.mapPages < 2 ^ 40) :
    (Q812C.zF g &&& 0xfffffffffffff000#64).toNat = g.mapPages * 4096 := by
  have hp := Q812C.toNat_pack g.lastIdx g.sc (g.mapPages % 2 ^ 52) (by omega)
  rw [← pack_mod] at hp
  have e : Q812C.zF g = packMetaFlags g.lastIdx true g.sc g.mapPages := by
    unfold Q812C.zF; rw [hfr]
  rw [Q812C.toNat_page, e, hp]
  omega

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K10
/-!
# q812 `nontrivial_free` (Brief S): `free_group`'s usage update, `0x100b3dc`–`0x100b4f4`

`usageRun`: `ctx.usage_by_class[sc] -= last_idx + 1` (`nop; adr x20, ctx; ...; str; b`), from the
join point `0x100b3dc` with `x8 = sc`, `w6 = last_idx`, to the mapping test at `0x100b4f4`, generic
in the memory.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem addWC_sub' (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
  omega

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

theorem usageRun {sc li : Nat} {U : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b3dc#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hsc : sc < 48) (hli : li < 32)
    (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 sc)
    (v6 : ∀ b, v b 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 li))
    (hU : ∀ b, (m b).read64 (usageA sc) = U ∧ (m b).canRead (usageA sc) 8 = true)
    (rU : ∀ b, Q772.RwN (m b) (usageA sc) 8)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b4f4#64 SP ((m b).write64 (usageA sc) (U - BitVec.ofNat 64 (li + 1))) w
        (ps b) (O b) ∧ w 20#5 = 0x1011218#64 ∧
      ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 6#5 → j ≠ 20#5 → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  refine stJ_q837l hS hlt 0xa3dc .nop 0x100b3e0#64 rfl (fun b => by rw [x_nop, (hS b).pc]; rfl)
    (fun T1 hT1 => ?_)
  refine stR_q837l hT1 hlt 0xa3e0 (.adr false (.gpr 20#5) 0x5e38#64) 0x100b3e4#64 20#5
    (fun _ => 0x1011218#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT1 b).pc]; rfl) (fun T2 hT2 => ?_)
  refine stR_q837l hT2 hlt 0xa3e4 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x03a#12 false) 0x100b3e8#64
    2#5 (fun _ => BitVec.ofNat 64 (sc + 58)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT2 b).regs, (hT2 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T3 hT3 => ?_)
  have e6 : ∀ b, v b 6#5 = BitVec.ofNat 64 li := fun b => by
    rw [v6 b]; apply BitVec.eq_of_toNat_eq; simp; omega
  refine stR_q837l hT3 hlt 0xa3e8 (.addSubImm .W32 .ADD (.gpr 6#5) (.gpr 6#5) 0x001#12 false) 0x100b3ec#64
    6#5 (fun _ => BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      rw [k_add32n _ 6#5 6#5 _ li 1 (by rw [(hT3 b).regs]; simp [upd]; exact e6 b) (by omega)
        rfl rfl rfl, (hT3 b).pc]; rfl) (fun T4 hT4 => ?_)
  refine Q812CF4.sLd hT4 hlt 0xa3ec .W64 .X64 1#5 (.RegOffset (.gpr 20#5) (.gpr 2#5) .UXTX 3)
    (usageA sc) (fun _ => U) rfl
    (fun b => by
      simp [(hT4 b).regs, usageA, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hU b).2) (fun b => by simp [(hU b).1]) (fun T5 hT5 => ?_)
  refine stR_q837l hT5 hlt 0xa3f0 (.addSubExt .W64 .SUB (.gpr 1#5) (.gpr 1#5) (.gpr 6#5) .SXTW 0) 0x100b3f4#64
    1#5 (fun _ => U - BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      simp [(hT5 b).regs, (hT5 b).pc, addWC_sub']
      rw [Q812C.se32 _ (by omega)]) (fun T6 hT6 => ?_)
  refine Q812CF4.sSt_q837l hT6 hlt 0xa3f4 .X64 (.gpr 1#5) (.RegOffset (.gpr 20#5) (.gpr 2#5) .UXTX 3)
    (usageA sc) (fun _ => U - BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      simp [(hT6 b).regs, usageA, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => rU b) (fun b => by simp [(hT6 b).regs, upd])
    (fun b => Q772.code_write64_q837l _ (hT6 b).code (rU b)) (fun T7 hT7 => ?_)
  refine stJ_q837l hT7 hlt 0xa3f8 (.b 0xfc#64) 0x100b4f4#64 rfl
    (fun b => by rw [k_x_b, (hT7 b).pc]; rfl) (fun T8 hT8 => ?_)
  refine H T8 (fun b => ⟨_, hT8 b, by simp [upd], fun j j1 j2 j6 j20 => ?_⟩)
  simp [upd, j1, j2, j6, j20]
end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K14
/-!
# q812 `nontrivial_free` (Brief S): the class re-read and the usage update, `0x100b4e4`–`0x100b4f4`

`usageRun0`: `usageRun` from `0x100b3e0` (after the `nop`). `scRun`: `0x100b4e4`–`0x100b5f8`
(the class from the flags halfword, `sc ≤ 47`, `last_idx` from the flags byte), then `usageRun0`,
to `0x100b4f4`. Generic in the memory.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

theorem usageRun0 {sc li : Nat} {U : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b3e0#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hsc : sc < 48) (hli : li < 32)
    (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 sc)
    (v6 : ∀ b, v b 6#5 = BitVec.ofNat 64 li)
    (hU : ∀ b, (m b).read64 (usageA sc) = U ∧ (m b).canRead (usageA sc) 8 = true)
    (rU : ∀ b, Q772.RwN (m b) (usageA sc) 8)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b4f4#64 SP ((m b).write64 (usageA sc) (U - BitVec.ofNat 64 (li + 1))) w
        (ps b) (O b) ∧ w 20#5 = 0x1011218#64 ∧
      ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 6#5 → j ≠ 20#5 → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  refine stR_q837l hS hlt 0xa3e0 (.adr false (.gpr 20#5) 0x5e38#64) 0x100b3e4#64 20#5
    (fun _ => 0x1011218#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hS b).pc]; rfl) (fun T2 hT2 => ?_)
  refine stR_q837l hT2 hlt 0xa3e4 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x03a#12 false) 0x100b3e8#64
    2#5 (fun _ => BitVec.ofNat 64 (sc + 58)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT2 b).regs, (hT2 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T3 hT3 => ?_)
  refine stR_q837l hT3 hlt 0xa3e8 (.addSubImm .W32 .ADD (.gpr 6#5) (.gpr 6#5) 0x001#12 false) 0x100b3ec#64
    6#5 (fun _ => BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      rw [k_add32n _ 6#5 6#5 _ li 1 (by rw [(hT3 b).regs]; simp [upd]; exact v6 b) (by omega)
        rfl rfl rfl, (hT3 b).pc]; rfl) (fun T4 hT4 => ?_)
  refine Q812CF4.sLd hT4 hlt 0xa3ec .W64 .X64 1#5 (.RegOffset (.gpr 20#5) (.gpr 2#5) .UXTX 3)
    (usageA sc) (fun _ => U) rfl
    (fun b => by
      simp [(hT4 b).regs, usageA, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hU b).2) (fun b => by simp [(hU b).1]) (fun T5 hT5 => ?_)
  refine stR_q837l hT5 hlt 0xa3f0 (.addSubExt .W64 .SUB (.gpr 1#5) (.gpr 1#5) (.gpr 6#5) .SXTW 0) 0x100b3f4#64
    1#5 (fun _ => U - BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      simp [(hT5 b).regs, (hT5 b).pc, addWC_sub']
      rw [Q812C.se32 _ (by omega)]) (fun T6 hT6 => ?_)
  refine Q812CF4.sSt_q837l hT6 hlt 0xa3f4 .X64 (.gpr 1#5) (.RegOffset (.gpr 20#5) (.gpr 2#5) .UXTX 3)
    (usageA sc) (fun _ => U - BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      simp [(hT6 b).regs, usageA, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => rU b) (fun b => by simp [(hT6 b).regs, upd])
    (fun b => Q772.code_write64_q837l _ (hT6 b).code (rU b)) (fun T7 hT7 => ?_)
  refine stJ_q837l hT7 hlt 0xa3f8 (.b 0xfc#64) 0x100b4f4#64 rfl
    (fun b => by rw [k_x_b, (hT7 b).pc]; rfl) (fun T8 hT8 => ?_)
  refine H T8 (fun b => ⟨_, hT8 b, by simp [upd], fun j j1 j2 j6 j20 => ?_⟩)
  simp [upd, j1, j2, j6, j20]

/-- `0x100b4e4`–`0x100b4f4`: the class and `last_idx` re-read from the flags, the usage update. -/
theorem scRun {g : GroupDesc} {M U : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b4e4#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hli : g.lastIdx < 32) (h48 : g.sc < 48) (hfr : g.freeable = true)
    (v19 : ∀ b, v b 19#5 = M)
    (hF16 : ∀ b, (m b).read16 (M + 0x20#64) = Q812C.zF16 g ∧ (m b).canRead (M + 0x20#64) 2 = true)
    (hF8 : ∀ b, (m b).read8 (M + 0x20#64) = Q812C.zF8 g ∧ (m b).canRead (M + 0x20#64) 1 = true)
    (hU : ∀ b, (m b).read64 (usageA g.sc) = U ∧ (m b).canRead (usageA g.sc) 8 = true)
    (rU : ∀ b, Q772.RwN (m b) (usageA g.sc) 8)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b4f4#64 SP ((m b).write64 (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))) w
        none (O b) ∧ w 0#5 = BitVec.ofNat 64 g.sc ∧ w 19#5 = M ∧
      ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have hp := Q812C.toNat_pack g.lastIdx g.sc (g.mapPages % 2 ^ 52) (by omega)
  rw [← pack_mod] at hp
  have e : Q812C.zF g = packMetaFlags g.lastIdx true g.sc g.mapPages := by
    unfold Q812C.zF; rw [hfr]
  have h16 : (Q812C.zF16 g).toNat / 64 % 64 = g.sc := by
    unfold Q812C.zF16; rw [Q812C.f16_toNat, e, hp]; omega
  have h8 : (Q812C.zF8 g).toNat % 32 = g.lastIdx := by
    unfold Q812C.zF8; rw [BitVec.extractLsb'_toNat, e, hp]; omega
  refine Q812CF4.sLd hS hlt 0xa4e4 .W32 .H16 0#5 (.Offset (.gpr 19#5) 0x20#64) (M + 0x20#64)
    (fun _ => BitVec.setWidth 64 (Q812C.zF16 g)) rfl (fun b => by simp [(hS b).regs, v19])
    (fun b => (hF16 b).2) (fun b => by simp [(hF16 b).1]) (fun T1 hT1 => ?_)
  refine stR_q837l hT1 hlt 0xa4e8 (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 6 11) 0x100b4ec#64 0#5
    (fun _ => BitVec.ofNat 64 g.sc) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT1 b).regs, (hT1 b).pc]; rw [Q812C.v_sc, h16])
    (fun T2 hT2 => ?_)
  refine Q812L2.stF hT2 hlt 0xa4ec (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x02f#12 false) 0x100b4f0#64
    (fun _ => fsub32 (BitVec.ofNat 64 g.sc) 47#64) rfl
    (fun b => by simp [(hT2 b).regs, (hT2 b).pc, fsub32]) (fun T3 hT3 => ?_)
  refine Q812CF4.sBc hT3 hlt 0xa4f0 .LE 0xfc#64 0x100b5ec#64 rfl
    (by rw [Q812C.c_le32 _ _ (by simp; omega) (by decide)]; simp; omega) (fun T4 hT4 => ?_)
  refine Q812CF4.sLd hT4 hlt 0xa5ec .W32 .B8 6#5 (.Offset (.gpr 19#5) 0x20#64) (M + 0x20#64)
    (fun _ => BitVec.setWidth 64 (Q812C.zF8 g)) rfl (fun b => by simp [(hT4 b).regs, upd, v19])
    (fun b => (hF8 b).2) (fun b => by simp [(hF8 b).1]) (fun T5 hT5 => ?_)
  refine stR_q837l hT5 hlt 0xa5f0 (.bitfield .W64 .SBFM (.gpr 8#5) (.gpr 0#5) 0 31) 0x100b5f4#64 8#5
    (fun _ => BitVec.ofNat 64 g.sc) rfl
    (fun b => by
      rw [x_sxtw _ 8#5 0#5 rfl rfl, (hT5 b).regs, (hT5 b).pc]
      simp only [upd]; simp only [show (0#5 : BitVec 5) ≠ 6#5 by decide, if_false, if_pos]
      rw [sxtw_small _ (by omega)]; rfl) (fun T6 hT6 => ?_)
  refine stR_q837l hT6 hlt 0xa5f4 (.logicalImm .W32 .AND (.gpr 6#5) (.gpr 6#5) 0x0000001f0000001f#64) 0x100b5f8#64
    6#5 (fun _ => BitVec.ofNat 64 g.lastIdx) rfl
    (fun b => by simp [(hT6 b).regs, (hT6 b).pc]; rw [Q812C.v1, h8]) (fun T7 hT7 => ?_)
  refine stJ_q837l hT7 hlt 0xa5f8 (.b 0xfffffffffffffde8#64) 0x100b3e0#64 rfl
    (fun b => by rw [k_x_b, (hT7 b).pc]; rfl) (fun T8 hT8 => ?_)
  refine usageRun0 (sc := g.sc) (li := g.lastIdx) hT8 hlt h48 hli (fun b => by simp [upd])
    (fun b => by simp [upd]) hU rU (fun T9 hT9 => H T9 (fun b => ?_))
  obtain ⟨w, hw, h20, hj⟩ := hT9 b
  refine ⟨w, hw.weak, by rw [hj 0#5 (by decide) (by decide) (by decide) (by decide)]; simp [upd],
    by rw [hj 19#5 (by decide) (by decide) (by decide) (by decide)]; simp [upd, v19 b], fun j h21 => ?_⟩
  have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
  rw [hj j (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide))]
  simp [upd, this 0#5 (by decide), this 6#5 (by decide), this 8#5 (by decide)]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K16
/-!
# q812 `nontrivial_free` (Brief S): `activate_group`'s exclusive loop, `0x100b5cc`–`0x100b5dc`

`ldaxr w0, [x2]; cmp w3, w0; b.ne (not taken: nothing else writes); stlxr w0, w1, [x2];
cbnz w0, 0x100b5cc`, until the store succeeds (`actIter`, `actLoop`, after `aorIter`/`aorLoop`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32)
open Q812L2

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E0 : Bool → State} {SP A : BitVec 64} {m : Bool → Memory} {O : Bool → LinuxOsState}
    {v0 : Bool → BitVec 5 → BitVec 64} {X1 : BitVec 32} {FR : BitVec 32}

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

/-- One round of the loop. -/
theorem actIter (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hal : A &&& 3#64 = 0#64) (hrw : ∀ b, Q772.RwN (m b) A 4) (hFR : ∀ b, (m b).read32 A = FR)
    (l : List Bool) (S : Bool → State) (v : Bool → BitVec 5 → BitVec 64)
    (hS : ∀ b, SV (eB (E0 b) l) (S b) 0x100b5cc#64 SP (m b) (v b) none (O b))
    (h2 : ∀ b, v b 2#5 = A) (h1 : ∀ b, v b 1#5 = BitVec.setWidth 64 X1)
    (h3 : ∀ b, v b 3#5 = BitVec.setWidth 64 FR)
    (Hf : l.headD false = true → ∀ T : Bool → State,
      (∀ b, SV (eB (E0 b) l.tail) (T b) 0x100b5cc#64 SP (m b) (upd (v b) 0#5 1#64) none (O b)) →
      TR k s T Q)
    (Hs : l.headD false = false → ∀ T : Bool → State,
      (∀ b, SV (eB (E0 b) l.tail) (T b) 0x100b5e0#64 SP ((m b).write32 A X1) (upd (v b) 0#5 0#64)
        none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have hrS : ∀ b, (S b).mem.canRead A 4 = true := fun b => by
    rw [(hS b).mem]; exact Q772.canRead_rw (hrw b)
  refine stL hS hlt 0xa5cc (.ldxr .W32 true (.gpr 2#5) (.gpr 0#5)) 0x100b5d0#64 SP
    (fun b => (S b).regs.write 0#5 (BitVec.setWidth 64 FR))
    (fun b => upd (v b) 0#5 (BitVec.setWidth 64 FR)) [.memRead A 4] rfl (fun b => ?_)
    (fun b j => ?_) (fun b => ?_) (Q772.clean_read _ _) (fun T hT => ?_) (by decide) (by decide)
    (by decide) (by unfold InMain; decide) (by simp)
  · have e : (S b).mem.read32 A = FR := by rw [(hS b).mem]; exact hFR b
    rw [x_ldxr (S b) 2#5 0#5 true A rfl rfl (by rw [(hS b).regs, h2]) hal (hrS b), (hS b).pc,
      e, ← (hS b).sp]; rfl
  · show ((S b).regs.write 0#5 _).read j = _
    rw [rd_wr, (hS b).regs]; rfl
  · exact e_ldxr _ _ 2#5 0#5 true A (hS b).dit rfl (by rw [(hS b).regs, h2]) hal (hrS b)
  refine Q812L2.stF hT hlt 0xa5d0 (.addSubShift .W32 .SUBS .xzr (.gpr 3#5) (.gpr 0#5) .LSL 0) 0x100b5d4#64
    (fun _ => fsub32 (BitVec.setWidth 64 FR) (BitVec.setWidth 64 FR)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub32, h3]) (fun T1 hT1 => ?_)
  refine Q812CF4.sBc hT1 hlt 0xa5d4 .NE 0xffffffffffffffec#64 0x100b5d8#64 rfl
    (by simp only [ConditionHolds, Q812CF4.fsub32_z']; simp) (fun T hT' => ?_)
  clear hT hT1
  have hwT : ∀ b, (T b).mem.canWrite A 4 = true := fun b => by
    rw [(hT' b).mem]; exact Q772.canWrite_rw (hrw b)
  have ha2 : ∀ b, (T b).regs.read 2#5 = A := fun b => by rw [(hT' b).regs]; simp [upd, h2]
  cases hf : l.headD false
  · have hx : ∀ b, execInstPure (.stxr .W32 true (.gpr 0#5) (.gpr 2#5) (.gpr 1#5)) (T b) = xSa (T b) A :=
      fun b => x_stxrS (T b) 0#5 2#5 1#5 true A rfl rfl (ha2 b) rfl hal (hwT b)
        (by rw [(hT' b).excl]; exact hf)
    refine gst hT' hlt 0xa5d8 _ [.memWrite A 4] _ rfl hx
      (fun b => e_stxr _ _ 0#5 2#5 1#5 true A (hT' b).dit rfl (ha2 b) hal (hwT b))
      (Q772.clean_write _ _) ?_ (by decide) (by decide) (by decide) (by unfold InMain; decide)
      (by simp)
    have hU : ∀ b, SV (eB (E0 b) l.tail) (xSa (T b) A)
        0x100b5dc#64 SP ((m b).write32 A X1) (upd (v b) 0#5 0#64) none (O b) := fun b => by
      have H := hT' b
      refine ⟨(by show (T b).pc + 4#64 = _; rw [H.pc]; rfl), H.sp, ?_, fun j => ?_, (fun _ hp => by cases hp),
        H.vregs, H.status, H.dit, H.tp, H.fpsr, (by show (T b).exclFails.tail = _; rw [H.excl]), H.os, ?_⟩
      · show Mem.writeSized (T b).mem MemWidth.W32 A ((T b).regs.read 1#5) = _
        rw [H.mem, H.regs]
        simp only [upd, show (1#5 : BitVec 5) ≠ 0#5 by decide, if_false, h1]; rw [ws32]
      · show ((T b).regs.write 0#5 0#64).read j = _
        rw [rd_wr, H.regs]
        by_cases h0 : j = 0#5 <;> simp [upd, h0]
      · exact Q772.code_write32 _ H.code (hrw b)
    refine stJ_q837l hU hlt 0xa5dc (.cbz .W32 true (.gpr 0#5) 0xfffffffffffffff0#64) 0x100b5e0#64 rfl
      (fun b => by simp [(hU b).regs, (hU b).pc]) (fun T2 hT2 => Hs hf T2 hT2)
  · have hx : ∀ b, execInstPure (.stxr .W32 true (.gpr 0#5) (.gpr 2#5) (.gpr 1#5)) (T b) = xFa (T b) :=
      fun b => x_stxrF (T b) 0#5 2#5 1#5 true A rfl rfl (ha2 b) hal (hwT b)
        (by rw [(hT' b).excl]; exact hf)
    refine gst hT' hlt 0xa5d8 _ [.memWrite A 4] _ rfl hx
      (fun b => e_stxr _ _ 0#5 2#5 1#5 true A (hT' b).dit rfl (ha2 b) hal (hwT b))
      (Q772.clean_write _ _) ?_ (by decide) (by decide) (by decide) (by unfold InMain; decide)
      (by simp)
    have hU : ∀ b, SV (eB (E0 b) l.tail) (xFa (T b))
        0x100b5dc#64 SP (m b) (upd (v b) 0#5 1#64) none (O b) := fun b => by
      have H := hT' b
      refine ⟨(by show (T b).pc + 4#64 = _; rw [H.pc]; rfl), H.sp, H.mem, fun j => ?_, (fun _ hp => by cases hp),
        H.vregs, H.status, H.dit, H.tp, H.fpsr, (by show (T b).exclFails.tail = _; rw [H.excl]), H.os, H.code⟩
      show ((T b).regs.write 0#5 1#64).read j = _
      rw [rd_wr, H.regs]
      by_cases h0 : j = 0#5 <;> simp [upd, h0]
    refine stJ_q837l hU hlt 0xa5dc (.cbz .W32 true (.gpr 0#5) 0xfffffffffffffff0#64) 0x100b5cc#64 rfl
      (fun b => by simp [(hU b).regs, (hU b).pc]) (fun T2 hT2 => Hf hf T2 hT2)

/-- The loop, until the store succeeds. -/
theorem actLoop (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hal : A &&& 3#64 = 0#64) (hrw : ∀ b, Q772.RwN (m b) A 4) (hFR : ∀ b, (m b).read32 A = FR)
    (H : ∀ (l : List Bool) (T : Bool → State), (∀ b, ∃ u : BitVec 5 → BitVec 64,
      SV (eB (E0 b) l) (T b) 0x100b5e0#64 SP ((m b).write32 A X1) u none (O b) ∧
      u 0#5 = 0#64 ∧ ∀ j : BitVec 5, j ≠ 0#5 → u j = v0 b j) → TR k s T Q) :
    ∀ (l : List Bool) (S : Bool → State) (v : Bool → BitVec 5 → BitVec 64),
      (∀ b, SV (eB (E0 b) l) (S b) 0x100b5cc#64 SP (m b) (v b) none (O b)) →
      (∀ b, v b 2#5 = A) → (∀ b, v b 1#5 = BitVec.setWidth 64 X1) →
      (∀ b, v b 3#5 = BitVec.setWidth 64 FR) →
      (∀ b (j : BitVec 5), j ≠ 0#5 → v b j = v0 b j) → TR k s S Q := by
  intro l
  induction l with
  | nil =>
    intro S v hS h2 h1 h3 hv
    refine actIter hlt hal hrw hFR [] S v hS h2 h1 h3 (fun h => by cases h) (fun _ T hT => H [] T
      (fun b => ⟨_, hT b, by simp [upd], fun j j0 => ?_⟩))
    simp [upd, j0, hv b j j0]
  | cons f l ih =>
    intro S v hS h2 h1 h3 hv
    refine actIter hlt hal hrw hFR (f :: l) S v hS h2 h1 h3 (fun _ T hT => ih T _ hT
      (fun b => by simp [upd, h2]) (fun b => by simp [upd, h1]) (fun b => by simp [upd, h3])
      (fun b j j0 => ?_))
      (fun _ T hT => H l T (fun b => ⟨_, hT b, by simp [upd], fun j j0 => ?_⟩))
    · simp [upd, j0, hv b j j0]
    · simp [upd, j0, hv b j j0]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K17
/-!
# q812 `nontrivial_free` (Brief S): `activate_group(new head)`, `0x100b584`–`0x100b4e4`

`actRun`: the new head `N = ctx.active[sc] ≠ 0` loaded, its `avail_mask` (0: the `cbnz` to the trap
is not taken), `act = (2 << N->mem->active_idx) - 1`, `freed_mask &= ~act` by the exclusive loop,
`avail_mask = act & freed`, back to `0x100b4e4`. `mAct m N FR ai`: the memory after.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem awc32_m1' (x : BitVec 32) : (AddWithCarry32 x 4294967294#32 true).fst = x - 1#32 := by
  unfold AddWithCarry32; simp; bv_omega

theorem awc32_neg (x : BitVec 32) : (AddWithCarry32 0#32 (~~~x) true).fst = 0#32 - x := by
  unfold AddWithCarry32; simp; bv_omega

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E0 : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

theorem actRun' {sc : Nat} {N GN : BitVec 64} {FR : BitVec 32} {AI : BitVec 8} {l : List Bool}
    {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (eB (E0 b) l) (S b) 0x100b584#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (h48 : sc < 48)
    (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 sc) (v20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hN0 : N ≠ 0#64)
    (hA : ∀ b, (m b).read64 (activeA sc) = N ∧ (m b).canRead (activeA sc) 8 = true)
    (hAv : ∀ b, (m b).read32 (N + 0x18#64) = 0#32 ∧ (m b).canRead (N + 0x18#64) 4 = true)
    (hG : ∀ b, (m b).read64 (N + 0x10#64) = GN ∧ (m b).canRead (N + 0x10#64) 8 = true)
    (hI : ∀ b, (m b).read8 (GN + 8#64) = AI ∧ (m b).canRead (GN + 8#64) 1 = true)
    (hF : ∀ b, (m b).read32 (N + 0x1c#64) = FR ∧ (m b).canRead (N + 0x1c#64) 4 = true)
    (hal : (N + 0x1c#64) &&& 3#64 = 0#64)
    (rF : ∀ b, Q772.RwN (m b) (N + 0x1c#64) 4) (rV : ∀ b, Q772.RwN (m b) (N + 0x18#64) 4)
    (H : ∀ (l' : List Bool) (T : Bool → State), (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (eB (E0 b) l') (T b) 0x100b4e4#64 SP (mAct (m b) N FR (AI.toNat % 32)) w none (O b) ∧
      ∀ j : BitVec 5, 8 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have eA : ∀ x : BitVec 64, x = BitVec.ofNat 64 (sc + 10) →
      0x1011218#64 + (x <<< 3) = activeA sc := by
    rintro x rfl
    simp [activeA, mallocCtxAddr]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  refine stR_q837l hS hlt 0xa584 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x00a#12 false) 0x100b588#64 2#5
    (fun _ => BitVec.ofNat 64 (sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T1 hT1 => ?_)
  refine stR_q837l hT1 hlt 0xa588 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false) 0x100b58c#64 0#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT1 b).regs, (hT1 b).pc]; simp [upd, v20 b])
    (fun T2 hT2 => ?_)
  refine Q812CF4.sLd hT2 hlt 0xa58c .W64 .X64 4#5 (.RegOffset (.gpr 0#5) (.gpr 2#5) .UXTX 3)
    (activeA sc) (fun _ => N) rfl
    (fun b => by simp [(hT2 b).regs, upd]; exact eA _ rfl)
    (fun b => (hA b).2) (fun b => by simp [(hA b).1]) (fun T3 hT3 => ?_)
  refine stJ_q837l hT3 hlt 0xa590 (.cbz .W64 false (.gpr 4#5) 0xffffffffffffff54#64) 0x100b594#64 rfl
    (fun b => by
      rw [x_cbz64F _ 4#5 _ rfl (by rw [(hT3 b).regs]; simpa [upd] using hN0), (hT3 b).pc]; rfl)
    (fun T4 hT4 => ?_)
  refine Q812CF4.sLd hT4 hlt 0xa594 .W32 .W32 0#5 (.Offset (.gpr 4#5) 0x18#64) (N + 0x18#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT4 b).regs, upd])
    (fun b => (hAv b).2) (fun b => by simp [(hAv b).1]) (fun T5 hT5 => ?_)
  refine stJ_q837l hT5 hlt 0xa598 (.cbz .W32 true (.gpr 0#5) 0xfffffffffffffde4#64) 0x100b59c#64 rfl
    (fun b => by
      rw [x_cbnz32F _ 0#5 _ (by rw [(hT5 b).regs]; simp [upd]) rfl, (hT5 b).pc]; rfl)
    (fun T6 hT6 => ?_)
  refine Q812CF4.sLd hT6 hlt 0xa59c .W64 .X64 0#5 (.Offset (.gpr 4#5) 0x10#64) (N + 0x10#64)
    (fun _ => GN) rfl (fun b => by simp [(hT6 b).regs, upd])
    (fun b => (hG b).2) (fun b => by simp [(hG b).1]) (fun T7 hT7 => ?_)
  refine stR_q837l hT7 hlt 0xa5a0 (.moveWide .W32 .MOVZ (.gpr 5#5) 0x0002#16 0) 0x100b5a4#64 5#5
    (fun _ => 2#64) rfl (fun b => by simp [(hT7 b).pc, execMoveWide]) (fun T8 hT8 => ?_)
  refine stR_q837l hT8 hlt 0xa5a4 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 4#5) 0x01c#12 false) 0x100b5a8#64 2#5
    (fun _ => N + 0x1c#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT8 b).regs, (hT8 b).pc]; simp [upd]) (fun T9 hT9 => ?_)
  refine Q812CF4.sLd hT9 hlt 0xa5a8 .W32 .B8 0#5 (.Offset (.gpr 0#5) 8#64) (GN + 8#64)
    (fun _ => BitVec.setWidth 64 AI) rfl (fun b => by simp [(hT9 b).regs, upd])
    (fun b => (hI b).2) (fun b => by simp [(hI b).1]) (fun T10 hT10 => ?_)
  refine stR_q837l hT10 hlt 0xa5ac (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 0 4) 0x100b5b0#64 0#5
    (fun _ => BitVec.ofNat 64 (AI.toNat % 32)) rfl
    (fun b => by simp (config := {decide := true}) [(hT10 b).regs, (hT10 b).pc]; rw [Q812C.v1])
    (fun T11 hT11 => ?_)
  have mi : AI.toNat % 32 % 32 = AI.toNat % 32 := Nat.mod_mod_of_dvd _ (by decide)
  refine stR_q837l hT11 hlt 0xa5b0 (.dataProc2 .W32 .LSLV (.gpr 5#5) (.gpr 5#5) (.gpr 0#5)) 0x100b5b4#64 5#5
    (fun _ => BitVec.setWidth 64 (2#32 <<< (AI.toNat % 32))) rfl
    (fun b => by simp [(hT11 b).regs, (hT11 b).pc, mi]; done) (fun T12 hT12 => ?_)
  refine stR_q837l hT12 hlt 0xa5b4 (.addSubImm .W32 .SUB (.gpr 6#5) (.gpr 5#5) 0x001#12 false) 0x100b5b8#64 6#5
    (fun _ => BitVec.setWidth 64 (actM (AI.toNat % 32))) rfl
    (fun b => by simp [(hT12 b).regs, (hT12 b).pc, awc32_m1']; done) (fun T13 hT13 => ?_)
  refine stR_q837l hT13 hlt 0xa5b8 (.addSubShift .W32 .SUB (.gpr 5#5) .xzr (.gpr 5#5) .LSL 0) 0x100b5bc#64 5#5
    (fun _ => BitVec.setWidth 64 (0#32 - 2#32 <<< (AI.toNat % 32))) rfl
    (fun b => by simp [(hT13 b).regs, (hT13 b).pc, awc32_neg]) (fun T14 hT14 => ?_)
  refine stJ_q837l hT14 hlt 0xa5bc (.b 0x8#64) 0x100b5c4#64 rfl
    (fun b => by rw [k_x_b, (hT14 b).pc]; rfl) (fun T15 hT15 => ?_)
  refine Q812CF4.sLd hT15 hlt 0xa5c4 .W32 .W32 3#5 (.Offset (.gpr 4#5) 0x1c#64) (N + 0x1c#64)
    (fun _ => BitVec.setWidth 64 FR) rfl (fun b => by simp [(hT15 b).regs, upd])
    (fun b => (hF b).2) (fun b => by simp [(hF b).1]) (fun T16 hT16 => ?_)
  refine stR_q837l hT16 hlt 0xa5c8 (.logicalShift .W32 .AND (.gpr 1#5) (.gpr 3#5) (.gpr 5#5) .LSL 0) 0x100b5cc#64 1#5
    (fun _ => BitVec.setWidth 64 (FR &&& (0#32 - 2#32 <<< (AI.toNat % 32)))) rfl
    (fun b => by simp [(hT16 b).regs, (hT16 b).pc]) (fun T17 hT17 => ?_)
  refine actLoop (FR := FR) (X1 := FR &&& (0#32 - 2#32 <<< (AI.toNat % 32)))
    (v0 := fun b => upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (v b) 2#5 (BitVec.ofNat 64 (sc + 10)))
      0#5 0x1011218#64) 4#5 N) 0#5 0#64) 0#5 GN) 5#5 2#64) 2#5 (N + 0x1c#64)) 0#5 (BitVec.setWidth 64 AI)) 0#5
      (BitVec.ofNat 64 (AI.toNat % 32))) 5#5 (BitVec.setWidth 64 (2#32 <<< (AI.toNat % 32)))) 6#5
      (BitVec.setWidth 64 (actM (AI.toNat % 32)))) 5#5
      (BitVec.setWidth 64 (0#32 - 2#32 <<< (AI.toNat % 32)))) 3#5 (BitVec.setWidth 64 FR)) 1#5
      (BitVec.setWidth 64 (FR &&& (0#32 - 2#32 <<< (AI.toNat % 32)))))
    hlt hal rF (fun b => (hF b).1) (fun l' T18 hT18 => ?_) l T17 _ (fun b => (hT17 b).weak)
    (fun b => by simp [upd]) (fun b => by simp [upd]) (fun b => by simp [upd]) (fun b j j0 => rfl)
  obtain ⟨u, hU⟩ := Q812CF4.bchoose hT18
  have hU1 := fun b => (hU b).1
  refine stR_q837l hU1 hlt 0xa5e0 (.logicalShift .W32 .AND (.gpr 3#5) (.gpr 6#5) (.gpr 3#5) .LSL 0) 0x100b5e4#64 3#5
    (fun _ => BitVec.setWidth 64 (actM (AI.toNat % 32) &&& FR)) rfl
    (fun b => by
      simp [(hU1 b).regs, (hU1 b).pc, (hU b).2.2 6#5 (by decide), (hU b).2.2 3#5 (by decide), upd]) (fun T19 hT19 => ?_)
  have rV' : ∀ b, Q772.RwN ((m b).write32 (N + 0x1c#64) (FR &&& (0#32 - 2#32 <<< (AI.toNat % 32))))
      (N + 0x18#64) 4 := fun b => Q772.rwN_write32 _ _ (rV b)
  refine Q812CF4.sSt_q837l hT19 hlt 0xa5e4 .W32 (.gpr 3#5) (.Offset (.gpr 4#5) 0x18#64) (N + 0x18#64)
    (fun _ => BitVec.setWidth 64 (actM (AI.toNat % 32) &&& FR)) rfl
    (fun b => by simp [(hT19 b).regs, upd, (hU b).2.2 4#5 (by decide)])
    (fun b => rV' b) (fun b => by simp [(hT19 b).regs, upd])
    (fun b => by rw [ws32]; exact Q772.code_write32 _ (hT19 b).code (rV' b)) (fun T20 hT20 => ?_)
  refine stJ_q837l hT20 hlt 0xa5e8 (.b 0xfffffffffffffefc#64) 0x100b4e4#64 rfl
    (fun b => by rw [k_x_b, (hT20 b).pc]; rfl) (fun T21 hT21 => H l' T21 (fun b =>
      ⟨upd (u b) 3#5 (BitVec.setWidth 64 (actM (AI.toNat % 32) &&& FR)), ?_, fun j h8 => ?_⟩))
  · have := (hT21 b).weak
    rw [ws32] at this
    exact this
  · have : ∀ c : BitVec 5, c.toNat < 8 → j ≠ c := by rintro c hc rfl; omega
    simp only [upd, this 3#5 (by decide), if_false]
    rw [(hU b).2.2 j (this 0#5 (by decide))]
    simp [upd, this 0#5 (by decide), this 1#5 (by decide), this 2#5 (by decide), this 3#5 (by decide),
      this 4#5 (by decide), this 5#5 (by decide), this 6#5 (by decide)]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K18
/-!
# q812 `nontrivial_free` (Brief S): `JC` (dequeue from a ring with other groups), `0x100b4b4`–`0x100b4f4`

`jcRun`: `m->prev->next = m->next; m->next->prev = m->prev`; if `ctx.active[sc] == m` then
`ctx.active[sc] = m->next`; `m->prev = m->next = 0`; if `m` was the head at entry,
`activate_group(new head)` (`actRun'`); then `scRun` to `0x100b4f4`. `mDq`, `mJC`: the memories.
`JCH`, `JC_of`: `JC k` from the reads on the frame memory and `TailH` at `0x100b4f4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E0 : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

theorem jcRun {g : GroupDesc} {M AH Pv N GN U : BitVec 64} {FR : BitVec 32} {AI : BitVec 8}
    {l : List Bool} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (eB (E0 b) l) (S b) 0x100b4b4#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hli : g.lastIdx < 32) (h48 : g.sc < 48) (hfr : g.freeable = true)
    (v0 : ∀ b, v b 0#5 = AH) (v4 : ∀ b, v b 4#5 = N) (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 g.sc)
    (v19 : ∀ b, v b 19#5 = M) (v20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hPv0 : ∀ b, (m b).read64 M = Pv ∧ (m b).canRead M 8 = true)
    (rPv8 : ∀ b, Q772.RwN (m b) (Pv + 8#64) 8)
    (hPv1 : ∀ b, ((m b).write64 (Pv + 8#64) N).read64 M = Pv ∧
      ((m b).write64 (Pv + 8#64) N).canRead M 8 = true)
    (rN : ∀ b, Q772.RwN (m b) N 8)
    (hAH2 : ∀ b, (mD1 (m b) Pv N).read64 (activeA g.sc) = AH ∧
      (mD1 (m b) Pv N).canRead (activeA g.sc) 8 = true)
    (hN2 : M = AH → ∀ b, (mD1 (m b) Pv N).read64 (M + 8#64) = N ∧
      (mD1 (m b) Pv N).canRead (M + 8#64) 8 = true)
    (rA : ∀ b, Q772.RwN (m b) (activeA g.sc) 8)
    (r0 : ∀ b, Q772.RwN (m b) M 8) (r8 : ∀ b, Q772.RwN (m b) (M + 8#64) 8)
    (hN0 : N ≠ 0#64)
    (hA4 : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read64 (activeA g.sc) = N ∧
      (mDq (m b) M Pv N AH g.sc).canRead (activeA g.sc) 8 = true)
    (hAv : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read32 (N + 0x18#64) = 0#32 ∧
      (mDq (m b) M Pv N AH g.sc).canRead (N + 0x18#64) 4 = true)
    (hG : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read64 (N + 0x10#64) = GN ∧
      (mDq (m b) M Pv N AH g.sc).canRead (N + 0x10#64) 8 = true)
    (hI : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read8 (GN + 8#64) = AI ∧
      (mDq (m b) M Pv N AH g.sc).canRead (GN + 8#64) 1 = true)
    (hF : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read32 (N + 0x1c#64) = FR ∧
      (mDq (m b) M Pv N AH g.sc).canRead (N + 0x1c#64) 4 = true)
    (hal : (N + 0x1c#64) &&& 3#64 = 0#64)
    (rF : M = AH → ∀ b, Q772.RwN (mDq (m b) M Pv N AH g.sc) (N + 0x1c#64) 4)
    (rV : M = AH → ∀ b, Q772.RwN (mDq (m b) M Pv N AH g.sc) (N + 0x18#64) 4)
    (hF16 : ∀ b, (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).read16 (M + 0x20#64) = Q812C.zF16 g ∧
      (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).canRead (M + 0x20#64) 2 = true)
    (hF8 : ∀ b, (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).read8 (M + 0x20#64) = Q812C.zF8 g ∧
      (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).canRead (M + 0x20#64) 1 = true)
    (hU : ∀ b, (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).read64 (usageA g.sc) = U ∧
      (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).canRead (usageA g.sc) 8 = true)
    (rU : ∀ b, Q772.RwN (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)) (usageA g.sc) 8)
    (H : ∀ (l' : List Bool) (T : Bool → State), (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (eB (E0 b) l') (T b) 0x100b4f4#64 SP
        ((mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).write64 (usageA g.sc)
          (U - BitVec.ofNat 64 (g.lastIdx + 1))) w none (O b) ∧
        w 0#5 = BitVec.ofNat 64 g.sc ∧ w 19#5 = M ∧
      ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have eA : ∀ x : BitVec 64, x = BitVec.ofNat 64 (g.sc + 10) →
      0x1011218#64 + (x <<< 3) = activeA g.sc := by
    rintro x rfl
    simp [activeA, mallocCtxAddr]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  -- the tail from `0x100b4e4` on the memory `mJC`
  have K : ∀ (l' : List Bool) (T : Bool → State), (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (eB (E0 b) l') (T b) 0x100b4e4#64 SP (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)) w none (O b) ∧
      w 19#5 = M ∧ ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q := by
    intro l' T hT
    obtain ⟨w, hw⟩ := Q812CF4.bchoose hT
    refine scRun (fun b => (hw b).1) hlt hli h48 hfr (fun b => (hw b).2.1) hF16 hF8 hU rU
      (fun T2 hT2 => H l' T2 (fun b => ?_))
    obtain ⟨u, hu, h0, h19, hj⟩ := hT2 b
    exact ⟨u, hu, h0, h19, fun j h21 => (hj j h21).trans ((hw b).2.2 j h21)⟩
  -- ldr x2, [x19]; add x1, x20, #0x218; add x3, x8, #10; str x4, [x2, #8]
  refine Q812CF4.sLd hS hlt 0xa4b4 .W64 .X64 2#5 (.Offset (.gpr 19#5) 0#64) M (fun _ => Pv) rfl
    (fun b => by simp [(hS b).regs, v19]) (fun b => (hPv0 b).2) (fun b => by simp [(hPv0 b).1])
    (fun T1 hT1 => ?_)
  refine stR_q837l hT1 hlt 0xa4b8 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100b4bc#64 1#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT1 b).regs, (hT1 b).pc]; simp [upd, v20 b]) (fun T2 hT2 => ?_)
  refine stR_q837l hT2 hlt 0xa4bc (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 8#5) 0x00a#12 false) 0x100b4c0#64 3#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT2 b).regs, (hT2 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T3 hT3 => ?_)
  refine Q812CF4.sSt_q837l hT3 hlt 0xa4c0 .X64 (.gpr 4#5) (.Offset (.gpr 2#5) 8#64) (Pv + 8#64) (fun _ => N) rfl
    (fun b => by simp [(hT3 b).regs, upd]) (fun b => rPv8 b) (fun b => by simp [(hT3 b).regs, upd, v4 b])
    (fun b => Q772.code_write64_q837l _ (hT3 b).code (rPv8 b)) (fun T4 hT4 => ?_)
  -- ldr x2, [x19]; str x2, [x4]
  refine Q812CF4.sLd hT4 hlt 0xa4c4 .W64 .X64 2#5 (.Offset (.gpr 19#5) 0#64) M (fun _ => Pv) rfl
    (fun b => by simp [(hT4 b).regs, upd, v19]) (fun b => by simpa [Mem.writeSized] using (hPv1 b).2)
    (fun b => by simpa [Mem.writeSized] using (hPv1 b).1) (fun T5 hT5 => ?_)
  have rN1 : ∀ b, Q772.RwN ((m b).write64 (Pv + 8#64) N) N 8 := fun b => Q772.rwN_write64_q837l _ _ (rN b)
  refine Q812CF4.sSt_q837l hT5 hlt 0xa4c8 .X64 (.gpr 2#5) (.Offset (.gpr 4#5) 0#64) N (fun _ => Pv) rfl
    (fun b => by simp [(hT5 b).regs, upd, v4 b]) (fun b => by simpa [Mem.writeSized] using rN1 b)
    (fun b => by simp [(hT5 b).regs, upd])
    (fun b => by simpa [Mem.writeSized] using Q772.code_write64_q837l _ (hT5 b).code (by simpa [Mem.writeSized] using rN1 b))
    (fun T6 hT6 => ?_)
  have hT6' : ∀ b, SV (eB (E0 b) l) (T6 b) 0x100b4cc#64 SP (mD1 (m b) Pv N)
      (upd (upd (upd (upd (v b) 2#5 Pv) 1#5 0x1011218#64) 3#5 (BitVec.ofNat 64 (g.sc + 10))) 2#5 Pv)
        (ps b) (O b) := fun b => by
    have := hT6 b; simp only [Mem.writeSized] at this; exact this
  -- ldr x2, [x1, x3, lsl #3]; cmp x19, x2; b.eq
  refine Q812CF4.sLd hT6' hlt 0xa4cc .W64 .X64 2#5 (.RegOffset (.gpr 1#5) (.gpr 3#5) .UXTX 3)
    (activeA g.sc) (fun _ => AH) rfl
    (fun b => by simp [(hT6' b).regs, upd]; exact eA _ rfl)
    (fun b => (hAH2 b).2) (fun b => by simp [(hAH2 b).1]) (fun T7 hT7 => ?_)
  refine Q812L2.stF hT7 hlt 0xa4d0 (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 2#5) .LSL 0)
    0x100b4d4#64 (fun _ => fsub64 M AH) rfl
    (fun b => by simp [(hT7 b).regs, (hT7 b).pc, fsub64, upd, v19]) (fun T8 hT8 => ?_)
  have rM : ∀ b (x : Memory), x = mD1 (m b) Pv N → Q772.RwN x M 8 := fun b x e => by
    subst e; exact Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (r0 b))
  have rM8 : ∀ b (x : Memory), x = mD1 (m b) Pv N → Q772.RwN x (M + 8#64) 8 := fun b x e => by
    subst e; exact Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (r8 b))
  by_cases hh : M = AH
  · refine Q812CF4.sBc hT8 hlt 0xa4d4 .EQ 0xa4#64 0x100b578#64 rfl
      (by rw [Q812C.c_eq64]; simp [hh]) (fun T9 hT9 => ?_)
    refine Q812CF4.sLd hT9 hlt 0xa578 .W64 .X64 2#5 (.Offset (.gpr 19#5) 8#64) (M + 8#64) (fun _ => N) rfl
      (fun b => by simp [(hT9 b).regs, upd, v19]) (fun b => (hN2 hh b).2) (fun b => by simp [(hN2 hh b).1])
      (fun T10 hT10 => ?_)
    have rA1 : ∀ b, Q772.RwN (mD1 (m b) Pv N) (activeA g.sc) 8 := fun b =>
      Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rA b))
    refine Q812CF4.sSt_q837l hT10 hlt 0xa57c .X64 (.gpr 2#5) (.RegOffset (.gpr 1#5) (.gpr 3#5) .UXTX 3)
      (activeA g.sc) (fun _ => N) rfl
      (fun b => by simp [(hT10 b).regs, upd]; exact eA _ rfl) (fun b => rA1 b)
      (fun b => by simp [(hT10 b).regs, upd])
      (fun b => Q772.code_write64_q837l _ (hT10 b).code (rA1 b)) (fun T11 hT11 => ?_)
    refine stJ_q837l hT11 hlt 0xa580 (.b 0xffffffffffffff58#64) 0x100b4d8#64 rfl
      (fun b => by rw [k_x_b, (hT11 b).pc]; rfl) (fun T12 hT12 => ?_)
    refine sStpG hT12 hlt 0xa4d8 .xzr .xzr (.Offset (.gpr 19#5) 0#64) M (fun _ => 0#64) (fun _ => 0#64) rfl
      (fun b => by simp [(hT12 b).regs, upd, v19])
      (fun b => Q772.rwN_write64_q837l _ _ (rM b _ rfl)) (fun b => Q772.rwN_write64_q837l _ _ (rM8 b _ rfl))
      (fun b => by simp) (fun b => by simp) (fun T13 hT13 => ?_)
    have em : ∀ b, (((mD1 (m b) Pv N).writeSized .X64 (activeA g.sc) N).write64 M 0#64).write64 (M + 8#64) 0#64
        = mDq (m b) M Pv N AH g.sc := fun b => by
      unfold mDq; rw [if_pos hh]; rfl
    refine Q812L2.stF (fun b => (hT13 b).cast_q837l rfl rfl (em b) (fun _ => rfl)) hlt 0xa4dc
      (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 0#5) .LSL 0)
      0x100b4e0#64 (fun _ => fsub64 M AH) rfl
      (fun b => by simp [(hT13 b).regs, (hT13 b).pc, fsub64, upd, v19, v0]) (fun T14 hT14 => ?_)
    refine Q812CF4.sBc hT14 hlt 0xa4e0 .EQ 0xa4#64 0x100b584#64 rfl
      (by rw [Q812C.c_eq64]; simp [hh]) (fun T15 hT15 => ?_)
    refine actRun' hT15 hlt h48 (fun b => by simp [upd, v8 b]) (fun b => by simp [upd, v20 b]) hN0 (hA4 hh)
      (hAv hh) (hG hh) (hI hh) (hF hh) hal (rF hh) (rV hh) (fun l' T16 hT16 => K l' T16 (fun b => ?_))
    obtain ⟨w, hw, hj⟩ := hT16 b
    have ej : mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32) = mAct (mDq (m b) M Pv N AH g.sc) N FR (AI.toNat % 32) := by
      unfold mJC; rw [if_pos hh]
    refine ⟨w, by rw [ej]; exact hw, by rw [hj 19#5 (by decide)]; simp [upd, v19 b], fun j h21 => ?_⟩
    have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
    rw [hj j (by omega)]
    simp [upd, this 1#5 (by decide), this 2#5 (by decide), this 3#5 (by decide)]
  · refine Q812CF4.sBc hT8 hlt 0xa4d4 .EQ 0xa4#64 0x100b4d8#64 rfl
      (by rw [Q812C.c_eq64]; simp [hh]) (fun T9 hT9 => ?_)
    refine sStpG hT9 hlt 0xa4d8 .xzr .xzr (.Offset (.gpr 19#5) 0#64) M (fun _ => 0#64) (fun _ => 0#64) rfl
      (fun b => by simp [(hT9 b).regs, upd, v19])
      (fun b => rM b _ rfl) (fun b => rM8 b _ rfl)
      (fun b => by simp) (fun b => by simp) (fun T13 hT13 => ?_)
    have em : (fun b => ((mD1 (m b) Pv N).write64 M 0#64).write64 (M + 8#64) 0#64)
        = fun b => mDq (m b) M Pv N AH g.sc := by
      funext b; unfold mDq; rw [if_neg hh]
    refine Q812L2.stF (fun b => (hT13 b).cast_q837l rfl rfl (congrFun em b) (fun _ => rfl)) hlt 0xa4dc
      (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 0#5) .LSL 0)
      0x100b4e0#64 (fun _ => fsub64 M AH) rfl
      (fun b => by simp [(hT13 b).regs, (hT13 b).pc, fsub64, upd, v19, v0]) (fun T14 hT14 => ?_)
    refine Q812CF4.sBc hT14 hlt 0xa4e0 .EQ 0xa4#64 0x100b4e4#64 rfl
      (by rw [Q812C.c_eq64]; simp [hh]) (fun T15 hT15 => K l T15 (fun b => ?_))
    have ej : mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32) = mDq (m b) M Pv N AH g.sc := by
      unfold mJC; rw [if_neg hh]
    refine ⟨_, by rw [ej]; exact (hT15 b).weak, by simp [upd, v19 b], fun j h21 => ?_⟩
    have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
    simp [upd, this 1#5 (by decide), this 2#5 (by decide), this 3#5 (by decide)]

end


end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K19
/-!
# q812 `nontrivial_free` (Brief S): `JA` (the `if (g->next)` join) for groups with their own mapping

`jd440`: `jdRun` from `0x100b440` (`x0` = the loaded head `= m`). `jaRing`: `0x100b49c`–`0x100b4b0`
(`active[sc]` loaded, `m == m->next`: to `0x100b440`; else to the dequeue at `0x100b4b4`).
`JAz k`: `JA` for `maplen = 0` (the nested case, not done here). `JA_of`: `JA k` from `JAz k` and,
for `0 < maplen`, the obligations of the three paths (`next = 0`: as `JB`; `next = m`: `JDH`;
otherwise `JCH` and the head read), each with `TailH` at `0x100b4f4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

theorem jd440 {g : GroupDesc} {M U : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b440#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hli : g.lastIdx < 32) (h48 : g.sc < 48) (hfr : g.freeable = true)
    (v0 : ∀ b, v b 0#5 = M)
    (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 g.sc) (v19 : ∀ b, v b 19#5 = M)
    (v20 : ∀ b, v b 20#5 = 0x1011000#64)
    (D : JDH m g M U)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b4f4#64 SP
        ((mJD (m b) M g.sc).write64 (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))) w
        none (O b) ∧ w 0#5 = BitVec.ofNat 64 g.sc ∧ w 19#5 = M ∧
      ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have eA : ∀ x : BitVec 64, x = BitVec.ofNat 64 (g.sc + 10) →
      0x1011218#64 + (x <<< 3) = activeA g.sc := by
    rintro x rfl
    simp [activeA, mallocCtxAddr]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  refine stR_q837l hS hlt 0xa440 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100b444#64 1#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc]; simp [upd, v20 b]) (fun T4 hT4 => ?_)
  refine stR_q837l hT4 hlt 0xa444 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x00a#12 false) 0x100b448#64 2#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT4 b).regs, (hT4 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T5 hT5 => ?_)
  refine Q812CF4.sSt_q837l hT5 hlt 0xa448 .X64 .xzr (.RegOffset (.gpr 1#5) (.gpr 2#5) .UXTX 3)
    (activeA g.sc) (fun _ => 0#64) rfl
    (fun b => by simp [(hT5 b).regs, upd]; exact eA _ rfl)
    (fun b => D.rA b) (fun b => by simp)
    (fun b => Q772.code_write64_q837l _ (hT5 b).code (D.rA b)) (fun T6 hT6 => ?_)
  refine stJ_q837l hT6 hlt 0xa44c (.b 0x8c#64) 0x100b4d8#64 rfl
    (fun b => by rw [k_x_b, (hT6 b).pc]; rfl) (fun T7 hT7 => ?_)
  refine sStpG hT7 hlt 0xa4d8 .xzr .xzr (.Offset (.gpr 19#5) 0#64) M (fun _ => 0#64) (fun _ => 0#64) rfl
    (fun b => by simp [(hT7 b).regs, upd, v19])
    (fun b => Q772.rwN_write64_q837l _ _ (D.r0 b)) (fun b => Q772.rwN_write64_q837l _ _ (D.r8 b))
    (fun b => by simp) (fun b => by simp) (fun T8 hT8 => ?_)
  have hT8' : ∀ b, SV (E b) (T8 b) 0x100b4dc#64 SP (mJD (m b) M g.sc)
      (upd (upd (v b) 1#5 0x1011218#64) 2#5 (BitVec.ofNat 64 (g.sc + 10))) (ps b) (O b) := hT8
  refine Q812L2.stF hT8' hlt 0xa4dc (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 0#5) .LSL 0)
    0x100b4e0#64 (fun _ => fsub64 M M) rfl
    (fun b => by simp [(hT8' b).regs, (hT8' b).pc, fsub64, upd, v19, v0]) (fun T9 hT9 => ?_)
  refine Q812CF4.sBc hT9 hlt 0xa4e0 .EQ 0xa4#64 0x100b584#64 rfl
    (by rw [Q812C.c_eq64]; simp) (fun T10 hT10 => ?_)
  refine stR_q837l hT10 hlt 0xa584 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x00a#12 false) 0x100b588#64 2#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT10 b).regs, (hT10 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T11 hT11 => ?_)
  refine stR_q837l hT11 hlt 0xa588 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false) 0x100b58c#64 0#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT11 b).regs, (hT11 b).pc]; simp [upd, v20 b])
    (fun T12 hT12 => ?_)
  refine Q812CF4.sLd hT12 hlt 0xa58c .W64 .X64 4#5 (.RegOffset (.gpr 0#5) (.gpr 2#5) .UXTX 3)
    (activeA g.sc) (fun _ => 0#64) rfl
    (fun b => by simp [(hT12 b).regs, upd]; exact eA _ rfl)
    (fun b => (D.hA2 b).2) (fun b => by simp [(D.hA2 b).1]) (fun T13 hT13 => ?_)
  refine stJ_q837l hT13 hlt 0xa590 (.cbz .W64 false (.gpr 4#5) 0xffffffffffffff54#64) 0x100b4e4#64 rfl
    (fun b => by
      rw [x_cbz64T _ 4#5 _ rfl (by rw [(hT13 b).regs]; simp [upd]), (hT13 b).pc]; rfl)
    (fun T14 hT14 => ?_)
  refine scRun hT14 hlt hli h48 hfr (fun b => by simp [upd, v19 b]) D.hF16 D.hF8 D.hU D.rU
    (fun T15 hT15 => H T15 (fun b => ?_))
  obtain ⟨w, hw, h0, h19, hj⟩ := hT15 b
  refine ⟨w, hw, h0, h19, fun j h21 => ?_⟩
  have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
  rw [hj j h21]
  simp [upd, this 0#5 (by decide), this 1#5 (by decide), this 2#5 (by decide), this 4#5 (by decide)]

end


theorem x_cbnz64T (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r ≠ 0#64) :
    execInstPure (.cbz .W64 true (.gpr r) off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.setPC]

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R1
/-!
# q812 `nontrivial_free` (Brief S): the model of `free_group` for a group on no ring

`stE X i M`: `X` with group `i` erased and its meta `M` pushed on the free-meta ring (what
`free_group` does to the model for a group that is on no active ring: `next = 0` or `sc > 47`).
`siE`: `StateInv` of `stE` when group `i` has meta `M`, no parent slot, no nested children and is
on no active ring.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {α β : Type} {l : List α} {i : Nat} {y : α}

theorem split_at (hy : l[i]? = some y) :
    l = l.take i ++ y :: l.drop (i + 1) ∧ l.eraseIdx i = l.take i ++ l.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  refine ⟨?_, List.eraseIdx_eq_take_drop_succ l i⟩
  rw [List.getElem_cons_drop hi, List.take_append_drop]

theorem flatMap_erase_sub (f : α → List β) (hy : l[i]? = some y) :
    ((l.eraseIdx i).flatMap f).Sublist (l.flatMap f) := by
  obtain ⟨h1, h2⟩ := split_at hy
  rw [h2]
  conv => rhs; rw [h1]
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons]
  exact List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _)

theorem map_erase_nodup (f : α → β) (hy : l[i]? = some y) (hn : (l.map f).Nodup) :
    ((l.eraseIdx i).map f).Nodup :=
  List.Nodup.sublist (List.Sublist.map f (List.eraseIdx_sublist l i)) hn

theorem not_mem_erase_map (f : α → β) (hy : l[i]? = some y) (hn : (l.map f).Nodup) :
    f y ∉ (l.eraseIdx i).map f := by
  obtain ⟨h1, h2⟩ := split_at hy
  rw [h1] at hn
  rw [h2]
  rw [List.map_append, List.map_cons] at hn
  rw [List.map_append]
  intro hm
  rcases List.mem_append.1 hm with hA | hB
  · exact (List.nodup_append.1 hn).2.2 _ hA _ List.mem_cons_self rfl
  · exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 hB

theorem mem_erase_iff' (f : α → β) (hy : l[i]? = some y) (hn : (l.map f).Nodup) {g : α} :
    g ∈ l.eraseIdx i ↔ g ≠ y ∧ g ∈ l := by
  constructor
  · intro hg
    refine ⟨?_, (List.eraseIdx_sublist l i).subset hg⟩
    rintro rfl
    exact not_mem_erase_map f hy hn (List.mem_map_of_mem hg)
  · rintro ⟨hne, hg⟩
    obtain ⟨h1, h2⟩ := split_at hy
    rw [h2]
    rw [h1] at hg
    rcases List.mem_append.1 hg with hA | hB
    · exact List.mem_append.2 (Or.inl hA)
    · rcases List.mem_cons.1 hB with h | h
      · exact absurd h hne
      · exact List.mem_append.2 (Or.inr h)

theorem find_erase {p : α → Bool} (hy : l[i]? = some y) (hp : p y = false) :
    (l.eraseIdx i).find? p = l.find? p := by
  obtain ⟨h1, h2⟩ := split_at hy
  rw [h2]
  conv => rhs; rw [h1]
  rw [List.find?_append, List.find?_append, List.find?_cons, hp]

end

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {M : BitVec 64}

/-- `GroupWf` of a surviving group after erasing `y` (no group has `y` as parent; `y` has no
parent, so no `nestedGroup` slot names `y`). -/
theorem wf_E (hsi : StateInv X) (hy : X.groups[i]? = some y) (hps : y.parentSlot = none) (M : BitVec 64)
    {g : GroupDesc} (hg : g ∈ X.groups) : GroupWf (stE X i M) g := by
  have hn := si_metas' hsi
  have hwf := si_wf hsi g hg
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24⟩ := hwf
  refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, fun h1 h2 g2 hg2 => d23 h1 h2 g2 ((List.eraseIdx_sublist _ _).subset hg2),
    fun j hj => ?_⟩
  show SC _ _ j _ _
  have hs := sc_of (si_wf hsi g hg) j hj
  unfold SC at hs ⊢
  split at hs
  · exact hs
  · exact hs
  · obtain ⟨a1, a2, a3, a4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := hs
    refine ⟨a1, a2, a3, a4, cg, (mem_erase_iff' GroupDesc.metaAddr hy hn).2 ⟨?_, hcg⟩,
      c1, c2, c3, c4, c5, c6, c7⟩
    rintro rfl
    rw [hps] at c4
    cases c4

/-- `StateInv` of `stE`: group `i` (meta `M`, no parent, no nested slot, on no ring) erased and its
meta pushed on the free-meta ring. -/
theorem siE (hsi : StateInv X) (hy : X.groups[i]? = some y) (hM : y.metaAddr = M)
    (hps : y.parentSlot = none)
    (hns : ∀ j (h : j < y.slots.length) c pr o, y.slots[j]'h ≠ .nestedGroup c pr o)
    (hr : ∀ sc (h : sc < X.activeRings.length), y.groupId ∉ X.activeRings[sc]'h) :
    StateInv (stE X i M) := by
  have hn := si_metas' hsi
  have hids := si_ids hsi
  have hmem := fun {g : GroupDesc} => mem_erase_iff' GroupDesc.metaAddr hy hn (g := g)
  have hyl : y ∈ X.groups := List.mem_of_getElem? hy
  have hwy := si_wf hsi y hyl
  have hsi' := hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi'
  have hsub : ∀ {g}, g ∈ (stE X i M).groups → g ∈ X.groups := fun hg => (hmem.1 hg).2
  refine ⟨c1, c2, c3, c4, c5, c6, fun h0 => ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (c7 h0).2.2.2.2.2.1
    rw [this] at hyl; cases hyl
  · -- c19
    show (X.freeMetaRing ++ [M]).Nodup
    refine List.nodup_append.2 ⟨c19, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb; subst hab
    exact c23 _ ha (hM ▸ List.mem_map_of_mem hyl)
  · -- c20
    intro m hm
    rcases List.mem_append.1 hm with h | h
    · exact c20 m h
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact ⟨hwy.2.1, hwy.2.2.1⟩
  · exact map_erase_nodup _ hy hids
  · exact map_erase_nodup _ hy hn
  · -- c23
    intro m hm
    rcases List.mem_append.1 hm with h | h
    · intro h'
      exact c23 m h ((List.Sublist.map _ (List.eraseIdx_sublist _ _)).subset h')
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact not_mem_erase_map _ hy hn
  · intro g hg
    exact wf_E hsi hy hps M (hsub hg)
  · -- c25
    intro g hg pid pidx hp
    obtain ⟨pg, hpg, h1, h2, preq, off, h3⟩ := c25 g (hsub hg) pid pidx hp
    refine ⟨pg, hmem.2 ⟨?_, hpg⟩, h1, h2, preq, off, h3⟩
    rintro rfl
    exact hns pidx h2 _ _ _ h3
  · -- c26
    intro sc hsc
    obtain ⟨r1, r2, r3, r4⟩ := c26 sc hsc
    have hyr : y.groupId ∉ X.activeRings[sc]'hsc := hr sc hsc
    refine ⟨r1, fun gid hgid => ?_, fun gid hgid g hg => r3 gid hgid g (hsub hg), ?_⟩
    · obtain ⟨g, hg, e1, e2⟩ := r2 gid hgid
      refine ⟨g, hmem.2 ⟨?_, hg⟩, e1, e2⟩
      rintro rfl
      exact hyr (e1 ▸ hgid)
    · intro j hj g hg hgj
      have e := r4 j hj g (hsub hg) hgj
      have hmap : (X.activeRings[sc]'hsc).map (fun gid =>
            match (stE X i M).groups.find? (fun x => x.groupId == gid) with
            | some x => x.metaAddr
            | none => 0#64) =
          (X.activeRings[sc]'hsc).map (fun gid =>
            match X.groups.find? (fun x => x.groupId == gid) with
            | some x => x.metaAddr
            | none => 0#64) := by
        rw [List.map_inj_left]
        intro gid hgid
        have hne : (y.groupId == gid) = false := by
          rw [beq_eq_false_iff_ne]
          rintro rfl
          exact hyr hgid
        show (match (X.groups.eraseIdx i).find? (fun x => x.groupId == gid) with
            | some x => x.metaAddr
            | none => 0#64) = _
        rw [find_erase (p := fun x => x.groupId == gid) hy hne]
      exact hmap ▸ e
  · -- c27
    refine ⟨List.Nodup.sublist (flatMap_erase_sub _ hy) c27.1, fun g hg h => c27.2 g (hsub hg) h⟩
  · obtain ⟨e1, e2, e3, e4⟩ := c28
    exact ⟨e1, fun g hg => e2 g (hsub hg), fun g hg => e3 g (hsub hg), fun g hg => e4 g (hsub hg)⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R2
/-!
# q812 `nontrivial_free` (Brief S): the post state of `free_group` for a group on no ring

* `all_bits`: `self + mask = all` gives every other slot's bit in `mask`;
* `VD.nsW`: so the emptied group has no `nestedGroup` slot;
* `si_fields`: `StateInv` survives changing `usageByClass`, `seq`, `unmapSeq` (lengths kept);
* `postE`: the vacated state with the group erased, its meta pushed on the free-meta ring,
  `nextAllocId` back to the vacated state's, and new usage/seq/unmap_seq;
* `VD.siPost`, `VD.mxPost`, `VD.netPost`: its `StateInv`, `MExtraInv`, `NoEmptyTrimmed` for a
  group with its own mapping that is on no active ring.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem all_ones32 : ∀ L, L < 32 → (2#32 <<< L - 1#32).toNat = 2 ^ (L + 1) - 1 := by decide

/-- `self + mask = all` with `self`'s bit clear in `mask`: every other bit up to `L` is in
`mask`. -/
theorem all_bits {X : BitVec 32} {idx L j : Nat} (hL : L < 32) (hi : X.getLsbD idx = false)
    (hf : 1#32 <<< idx + X = (2#32 <<< L) - 1#32) (hj : j ≤ L) (hji : j ≠ idx) :
    X.getLsbD j = true := by
  have hand : 1#32 <<< idx &&& X = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases e : k = idx
    · subst e; rw [hi]; simp
    · have : (1#32).getLsbD (k - idx) = false ∨ k < idx := by
        by_cases h : k < idx
        · exact Or.inr h
        · left; rw [BitVec.getLsbD_one]; simp; omega
      rcases this with h | h
      · rw [h]; simp
      · simp [h]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand] at hf
  have h1 := congrArg (fun z : BitVec 32 => z.toNat.testBit j) hf
  simp only [all_ones32 L hL, Nat.testBit_two_pow_sub_one, BitVec.testBit_toNat,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one] at h1
  have hjL : j < L + 1 := by omega
  simp only [hjL, decide_true] at h1
  by_cases hlt : j < idx
  · simpa [hlt] using h1
  · have : j - idx ≠ 0 := by omega
    simpa [hlt, this] using h1

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The emptied group has no nested group in a slot. -/
theorem VD.nsW (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32) :
    ∀ j (h : j < V.gW.slots.length) c pr o, V.gW.slots[j]'h ≠ .nestedGroup c pr o := by
  have hwf := si_wf V.hsi _ V.wmem
  have hli : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hlen : V.gW.slots.length = g.lastIdx + 1 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi : idx < V.gW.slots.length := by simp [gw, V.hidx]
  have hbi : (g.availMask ||| g.freedMask).getLsbD idx = false := by
    have hs := sc_of hwf idx hi
    unfold SC at hs
    rw [V.wslot] at hs
    have := hs.1
    simp only [Bool.or_eq_false_iff] at this
    exact this.1
  intro j hj c pr o hn
  have hs := sc_of hwf j hj
  unfold SC at hs
  rw [hn] at hs
  have hb := hs.1
  simp only [Bool.or_eq_false_iff] at hb
  have hji : j ≠ idx := by
    rintro rfl
    rw [V.wslot] at hn; cases hn
  have := all_bits hli hbi hfull (by omega) hji
  have hb1 : (g.availMask ||| g.freedMask).getLsbD j = false := hb.1
  rw [hb1] at this; cases this

end

/-- `StateInv` survives new `usageByClass`, `seq` and `unmapSeq` of the same lengths. -/
theorem si_fields {X : MallocngState} (h : StateInv X) {u : List (BitVec 64)} {q : BitVec 8}
    {us : List (BitVec 8)} (hu : u.length = 48) (hus : us.length = 32) :
    StateInv { X with usageByClass := u, seq := q, unmapSeq := us } := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := h
  exact ⟨c1, c2, hu, hus, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.wget (V : VD st gPos idx g h3 req off) :
    (withUserSlot st gPos idx req off).groups[gPos]? = some V.gW := by
  rw [V.wgroups, List.getElem?_set_self V.gpos]

/-- The allocation ids of the survivors are below the vacated state's `nextAllocId`. -/
theorem VD.aidsE (V : VD st gPos idx g h3 req off) (M : BitVec 64) :
    ∀ y ∈ (stE (withUserSlot st gPos idx req off) gPos M).groups,
      ∀ a ∈ userAllocIds y, a < st.nextAllocId := by
  have hnd : ((withUserSlot st gPos idx req off).groups.flatMap userAllocIds).Nodup :=
    (V.hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1
  intro y hy a ha
  obtain ⟨hne, hyW⟩ := (mem_erase_iff' GroupDesc.metaAddr V.wget (si_metas' V.hsi)).1 hy
  have h1 : a < st.nextAllocId + 1 := by rw [← V.wNext]; exact uid_lt hyW V.hsi ha
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h2 | h2
  · exact h2
  · exfalso
    subst h2
    have hm1 : st.nextAllocId ∈ userAllocIds V.gW := by
      unfold userAllocIds
      exact List.mem_filterMap.2 ⟨V.gW.slots[idx]'(by simp [gw, V.hidx]), List.getElem_mem _,
        by rw [V.wslot]⟩
    exact flatMap_disj hnd hyW V.wmem hne ha hm1

/-- An off-ring group is on no ring at all. -/
theorem off_all {X : MallocngState} (hsi : StateInv X) {y : GroupDesc} (hy : y ∈ X.groups)
    (hoff : y.sc ≥ 48 ∨ ∀ (hsc : y.sc < X.activeRings.length), y.groupId ∉ X.activeRings[y.sc]'hsc) :
    ∀ sc (h : sc < X.activeRings.length), y.groupId ∉ X.activeRings[sc]'h := by
  intro sc h hm
  obtain ⟨-, r2, -⟩ := hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc h
  obtain ⟨y', hy', e1, e2⟩ := r2 _ hm
  have e := nodup_map_inj (si_ids hsi) hy' hy e1
  subst e
  have h6 : X.activeRings.length = 48 := hsi.2.2.2.2.2.1
  rcases hoff with h48 | hoff
  · omega
  · subst e2; exact hoff h hm

/-- `StateInv` of the post state. -/
theorem VD.siPost (V : VD st gPos idx g h3 req off) (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (hoff : V.gW.sc ≥ 48 ∨ ∀ (hsc : V.gW.sc < (withUserSlot st gPos idx req off).activeRings.length),
      V.gW.groupId ∉ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc)
    {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)} (hu : u.length = 48)
    (hus : us.length = 32) :
    StateInv (postE st gPos idx req off g.metaAddr u q us) := by
  have hwf := si_wf V.hsi _ V.wmem
  have hps : V.gW.parentSlot = none := hwf.2.2.2.2.2.2.2.2.2.2.1.2 hmp
  have h1 := siE V.hsi V.wget rfl hps (V.nsW hfull) (off_all V.hsi V.wmem hoff)
  have h2 := si_lower h1 (V.aidsE g.metaAddr)
  exact si_fields h2 hu hus

theorem VD.memPost (V : VD st gPos idx g h3 req off) {M : BitVec 64} {u : List (BitVec 64)}
    {q : BitVec 8} {us : List (BitVec 8)} {y : GroupDesc} :
    y ∈ (postE st gPos idx req off M u q us).groups ↔
      y ≠ V.gW ∧ y ∈ (withUserSlot st gPos idx req off).groups :=
  mem_erase_iff' GroupDesc.metaAddr V.wget (si_metas' V.hsi)

theorem VD.mxPost (V : VD st gPos idx g h3 req off) {M : BitVec 64} {u : List (BitVec 64)}
    {q : BitVec 8} {us : List (BitVec 8)} :
    MExtraInv (postE st gPos idx req off M u q us) := by
  obtain ⟨m1, m2, m3⟩ := V.hmx
  refine ⟨fun y hy => m1 y (V.memPost.1 hy).2, fun y1 hy1 y2 hy2 => m2 y1 (V.memPost.1 hy1).2 y2
    (V.memPost.1 hy2).2, fun y hy => m3 y (V.memPost.1 hy).2⟩

theorem VD.netPost (V : VD st gPos idx g h3 req off) {M : BitVec 64} {u : List (BitVec 64)}
    {q : BitVec 8} {us : List (BitVec 8)} :
    NoEmptyTrimmed (postE st gPos idx req off M u q us) :=
  fun y hy => V.hnet y (V.memPost.1 hy).2

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R3
/-!
# q812 `nontrivial_free` (Brief S): `FreedMap` of the post state, and `next = 0` means off-ring

* `VD.ePost`: the post state's groups are the vacated state's with group `gPos` erased;
* `VD.fmE`: `FreedMap` of `postE` (the mapping `[groupAddr, +mapPages·4096)` returned), from the
  separation clause of the returned range;
* `ring_next_ne0`: a group on its active ring has `next ≠ 0`; `VD.offB`: so `next = 0` puts the
  emptied group on no ring (`VD.siPost`'s hypothesis).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {M : BitVec 64} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)}

theorem VD.ePost (V : VD st gPos idx g h3 req off) :
    (postE st gPos idx req off M u q us).groups = st.groups.eraseIdx gPos := by
  show (withUserSlot st gPos idx req off).groups.eraseIdx gPos = _
  rw [V.wgroups, List.eraseIdx_set_eq]

theorem VD.memE (V : VD st gPos idx g h3 req off) {y : GroupDesc} :
    y ∈ (postE st gPos idx req off M u q us).groups ↔ y ≠ g ∧ y ∈ st.groups := by
  rw [V.ePost]
  exact mem_erase_iff' GroupDesc.groupId V.hg V.ids

theorem sum_erase {l : List GroupDesc} {i : Nat} {y : GroupDesc} (hy : l[i]? = some y)
    (f : GroupDesc → Nat) : ((l.map f).sum) = ((l.eraseIdx i).map f).sum + f y := by
  obtain ⟨h1, h2⟩ := split_at hy
  rw [h2]
  conv => lhs; rw [h1]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem VD.fmE (V : VD st gPos idx g h3 req off) (hmp : 0 < g.mapPages) {len : BitVec 64}
    (hlen : len.toNat = g.mapPages * 4096) {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)}
    (hlast : ∀ a, InRange g.groupAddr len.toNat a →
      ¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a ∧
        ¬ InMRegion (postE st gPos idx req off M u q us) rs a) :
    FreedMap env L st (postE st gPos idx req off M u q us) rs g.groupAddr len := by
  have hW := V.w
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, Or.inr ⟨g, V.mem, hmp, rfl, hlen, ?_, hlast⟩⟩
  · unfold mPhys
    rw [V.ePost, sum_erase V.hg GroupDesc.physBytes, hlen]
    have e : (postE st gPos idx req off M u q us).metaAreas = st.metaAreas := by
      show (withUserSlot st gPos idx req off).metaAreas = _
      rw [hW]
    rw [e]
    unfold GroupDesc.physBytes
    omega
  · show (withUserSlot st gPos idx req off).metaAreas = _
    rw [hW]
  · show (withUserSlot st gPos idx req off).initDone = _
    rw [hW]
  · show (withUserSlot st gPos idx req off).metaAllocShift = _
    rw [hW]
  · intro a ha
    have eMA : (postE st gPos idx req off M u q us).metaAreas = st.metaAreas := by
      show (withUserSlot st gPos idx req off).metaAreas = _
      rw [hW]
    have eB1 : (postE st gPos idx req off M u q us).brkStart = st.brkStart := by
      show (withUserSlot st gPos idx req off).brkStart = _
      rw [hW]
    have eB2 : (postE st gPos idx req off M u q us).brkCur = st.brkCur := by
      show (withUserSlot st gPos idx req off).brkCur = _
      rw [hW]
    unfold InMRegion at ha ⊢
    rcases ha with ⟨x, hx, hxm, hxr⟩ | h | h | h
    · by_cases e : x = g
      · subst e; right; rw [hlen]; exact hxr
      · left; left; exact ⟨x, V.memE.2 ⟨e, hx⟩, hxm, hxr⟩
    · left; right; left
      unfold InMetaArea at h ⊢; rw [eMA]; exact h
    · left; right; right; left; exact h
    · left; right; right; right
      unfold InBrkArea at h ⊢; rw [eB1, eB2]; exact h
  · rw [V.ePost]
    exact not_mem_erase_map GroupDesc.groupId V.hg V.ids

end

/-- A group on its active ring has a non-zero `next`. -/
theorem ring_next_ne0 {X : MallocngState} (hsi : StateInv X) {y : GroupDesc} (hy : y ∈ X.groups)
    (hsc : y.sc < X.activeRings.length) (hon : y.groupId ∈ X.activeRings[y.sc]'hsc) :
    y.nextMeta ≠ 0#64 := by
  obtain ⟨-, r2, -, r4⟩ := hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.sc hsc
  obtain ⟨i, hi, hiy⟩ := List.getElem_of_mem hon
  have e := (r4 i hi y hy hiy.symm).2
  rw [e]
  unfold ringNext
  generalize hR : X.activeRings[y.sc]'hsc = R at hi hiy r2
  have hne : ∀ f : Nat → BitVec 64, (R.map f).isEmpty = false := by
    intro f
    cases R with
    | nil => simp at hi
    | cons _ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, if_false]
  have hlen : 0 < R.length := by omega
  have hk : (i + 1) % R.length < R.length := Nat.mod_lt _ hlen
  rw [← List.getElem_eq_getD (h := by simpa using hk) 0#64, List.getElem_map]
  simp only [List.length_map]
  have hm : R[(i + 1) % R.length] ∈ R := List.getElem_mem _
  obtain ⟨g', hg', e1, -⟩ := r2 _ hm
  cases hf : X.groups.find? (fun x => x.groupId == R[(i + 1) % R.length]) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf g' hg'
    simp [e1] at this
  | some x =>
    exact (si_wf hsi x (List.mem_of_find?_eq_some hf)).2.1

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- `next = 0`: the emptied group is on no active ring. -/
theorem VD.offB (V : VD st gPos idx g h3 req off) (hnx : g.nextMeta = 0#64) :
    V.gW.sc ≥ 48 ∨ ∀ (hsc : V.gW.sc < (withUserSlot st gPos idx req off).activeRings.length),
      V.gW.groupId ∉ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc :=
  Or.inr fun hsc hon => ring_next_ne0 V.hsi V.wmem hsc hon hnx

/-- `sc > 47`: the emptied group is on no active ring. -/
theorem VD.offE (V : VD st gPos idx g h3 req off) (h48 : 47 < g.sc) :
    V.gW.sc ≥ 48 ∨ ∀ (hsc : V.gW.sc < (withUserSlot st gPos idx req off).activeRings.length),
      V.gW.groupId ∉ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc :=
  Or.inl h48

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R4
/-!
# q812 `nontrivial_free` (Brief S): the pure clauses of `MBody` and `FreedMap` for `postE`

* `VD.postEq`: `postE` as `st` with group `gPos` erased, meta pushed, new usage/seq/unmap_seq;
* `VD.emptyG`: the emptied group holds nothing in the vacated state;
* `VD.absPost`, `VD.sepPost`, `VD.startPost`, `VD.airPost`, `VD.cntPost`, `VD.flightPost`: the
  memory-free clauses of `MBody` for `postE` from those of the vacated state;
* `VD.rangePost`: `FreedMap`'s separation clause for the returned mapping.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {M : BitVec 64} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)}

theorem VD.postEq (V : VD st gPos idx g h3 req off) :
    postE st gPos idx req off M u q us =
      { st with groups := st.groups.eraseIdx gPos, freeMetaRing := st.freeMetaRing ++ [M],
                usageByClass := u, seq := q, unmapSeq := us } := by
  unfold postE stE
  rw [V.w]
  simp only [List.eraseIdx_set_eq]

/-- Every slot of the emptied group is free in the vacated state. -/
theorem VD.emptyG (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32) :
    GroupEmpty g := by
  have hwf := si_wf V.hsi _ V.wmem
  have hli : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hlen : V.gW.slots.length = g.lastIdx + 1 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi : idx < V.gW.slots.length := by simp [gw, V.hidx]
  have hbi : (g.availMask ||| g.freedMask).getLsbD idx = false := by
    have hs := sc_of hwf idx hi
    unfold SC at hs
    rw [V.wslot] at hs
    have := hs.1
    simp only [Bool.or_eq_false_iff] at this
    exact this.1
  intro sl hsl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
  by_cases hji : j = idx
  · subst hji; exact ⟨_, V.sget⟩
  · have hj' : j < V.gW.slots.length := by simpa [gw] using hj
    have e : V.gW.slots[j]'hj' = g.slots[j] := by
      simp [gw, List.getElem_set_ne (Ne.symm hji)]
    have hbj := all_bits hli hbi hfull (by omega) hji
    have hs := sc_of hwf j hj'
    unfold SC at hs
    have hbj' : (V.gW.availMask ||| V.gW.freedMask).getLsbD j = true := hbj
    rw [hbj'] at hs
    rw [e] at hs
    revert hs
    cases g.slots[j] with
    | free h => intro _; exact ⟨h, rfl⟩
    | userAlloc _ _ _ => intro hs; simp at hs
    | nestedGroup _ _ _ => intro hs; simp at hs

theorem blocks_nil {β : Type} {x : GroupDesc} (he : GroupEmpty x) {f : SlotStatus × Nat → Option β}
    (hf : ∀ h n, f (.free h, n) = none) : (x.slots.zipIdx).filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro y hy
  obtain ⟨h, e⟩ := he _ (List.fst_mem_of_mem_zipIdx hy)
  obtain ⟨y1, y2⟩ := y
  simp only at e
  subst e
  exact hf h y2

theorem VD.blocksPost (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32) :
    userBlocks (postE st gPos idx req off M u q us) = userBlocks st := by
  unfold userBlocks
  rw [V.ePost]
  obtain ⟨h1, h2⟩ := split_at V.hg
  rw [h2]
  conv => rhs; rw [h1]
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, blocks_nil (V.emptyG hfull),
    List.nil_append]
  intro _ _; rfl

theorem VD.absPost (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {L : Live} (h : MAbs st L) : MAbs (postE st gPos idx req off M u q us) L := by
  unfold MAbs at h ⊢
  rw [V.blocksPost hfull]; exact h

theorem VD.cntPost (V : VD st gPos idx g h3 req off) {fl : List (BitVec 64)}
    (h : 101 * st.metaAreas.length = st.groups.length + st.freeMetaRing.length + st.availMetaCount +
      fl.length) :
    101 * (postE st gPos idx req off M u q us).metaAreas.length =
      (postE st gPos idx req off M u q us).groups.length +
        (postE st gPos idx req off M u q us).freeMetaRing.length +
        (postE st gPos idx req off M u q us).availMetaCount + fl.length := by
  rw [V.postEq]
  simp only [List.length_append, List.length_singleton, List.length_eraseIdx_of_lt V.gpos]
  have := V.gpos
  omega

theorem VD.flightPost (V : VD st gPos idx g h3 req off) {fl : List (BitVec 64)}
    (h : FlightOk st fl) : FlightOk (postE st gPos idx req off g.metaAddr u q us) fl := by
  obtain ⟨h1, h2⟩ := h
  rw [V.postEq]
  refine ⟨h1, fun m hm => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h2 m hm
  refine ⟨a1, ?_, fun h => a3 ((List.Sublist.map _ (List.eraseIdx_sublist _ _)).subset h)⟩
  intro h
  rcases List.mem_append.1 h with h | h
  · exact a2 h
  · rw [List.mem_singleton] at h
    subst h
    exact a3 (List.mem_map_of_mem V.mem)

/-- `FreedMap`'s separation clause for the returned mapping. -/
theorem VD.rangePost (V : VD st gPos idx g h3 req off) (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)}
    (hsiE : StateInv (postE st gPos idx req off M u q us)) (hsep : MSep env st rs)
    (habs : MAbs st L) :
    ∀ a, InRange g.groupAddr (g.mapPages * 4096) a →
      ¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a ∧
        ¬ InMRegion (postE st gPos idx req off M u q us) rs a := by
  intro a ha
  have hsep' := hsep
  obtain ⟨s1, s2, s3, -, -, s6, -, -⟩ := hsep'
  have htop : InTopGroup st a := ⟨g, V.mem, hmp, ha⟩
  have hreg : InMRegion st rs a := Or.inl htop
  obtain ⟨-, -, ho, hi⟩ := s1 a hreg
  -- a top group other than `g` does not hold `a`
  have notTop : ∀ t ∈ (postE st gPos idx req off M u q us).groups, 0 < t.mapPages →
      ¬ InRange t.groupAddr (t.mapPages * 4096) a := by
    intro t ht htm htr
    obtain ⟨hne, htS⟩ := V.memE.1 ht
    exact s2 g V.mem t htS hmp htm (fun e => hne (V.eq htS e.symm)) a ha htr
  refine ⟨fun hl => ?_, ho, hi, fun hr => ?_⟩
  · have habsE := V.absPost hfull (M := M) (u := u) (q := q) (us := us) habs
    obtain ⟨h, hh, j, hj, aid, req', off', hs, hb, hin⟩ := live_slot hsiE habsE hl
    have hfh := slotInt_fp hsiE hh hj hb hin
    obtain ⟨t, ht, htm, htr⟩ := fp_top hsiE _ h hh (Nat.lt_succ_self _) hfh
    exact notTop t ht htm htr
  · obtain ⟨hnr, hnb⟩ := s3 a htop
    rw [V.postEq] at hr
    rcases hr with ⟨t, ht, htm, htr⟩ | h | h | h
    · exact notTop t (by rw [V.postEq]; exact ht) htm htr
    · rcases s6 a h with h' | h'
      · exact hnr h'
      · exact hnb h'
    · exact hnr h
    · exact hnb h

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R5
/-!
# q812 `nontrivial_free` (Brief S): the post clauses of `free_group` for a group on no ring

`postEp`: `TailH.hPost`'s conjunction for `postE` (group erased, meta pushed, new usage/seq/
unmap_seq) at a final state `u`, from `MRep u postE` and memory whose permissions, VM metadata and
image bytes outside the allocator's static data are the entry's. What is left for the `next = 0`
and `sc > 47` joins is `MRep` of the final memory.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem postEp (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (hoff : V.gW.sc ≥ 48 ∨
      ∀ (hsc : V.gW.sc < (withUserSlot p.st p.gPos p.idx req off).activeRings.length),
        V.gW.groupId ∉ (withUserSlot p.st p.gPos p.idx req off).activeRings[V.gW.sc]'hsc)
    {us8 : List (BitVec 8)} {u64 : List (BitVec 64)} {q : BitVec 8}
    (hu : u64.length = 48) (hus : us8.length = 32)
    {u : State} (hrep : MRep u (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8))
    (hpv : ∀ a, u.mem.perm a = (s b).mem.perm a ∧ u.mem.vmMeta a = (s b).mem.vmMeta a)
    (himg : ∀ a, InImage a → ¬ HeapStatic a → u.mem.read8 a = (s b).mem.read8 a)
    {len : BitVec 64} (hlen : len.toNat = g.mapPages * 4096) :
    StateInv (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8) ∧
      AvailNotLazy u (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8) ∧
      MExtraInv (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8) ∧
      NoEmptyTrimmed (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8) ∧
      MBody env p.L (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8) p.rs p.fl u ∧
      FreedMap env p.L p.st (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8) p.rs
        g.groupAddr len := by
  have hsiE := V.siPost hmp hfull hoff (q := q) hu hus
  have hb := c.mb b
  have R : RT p.st (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8) := by
    rw [V.postEq]
    exact ⟨fun y hy => ⟨y, (List.eraseIdx_sublist _ _).subset hy, rfl⟩, rfl, rfl, rfl, rfl⟩
  have hav1 : (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8).availMetaAreas =
      p.st.availMetaAreas := by rw [V.postEq]
  have hav2 : (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8).availMetaAreaBrk =
      p.st.availMetaAreaBrk := by rw [V.postEq]
  have hinit : (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8).initDone ≠ 0 := by
    rw [V.postEq]; exact V.init
  refine ⟨hsiE, Q812X4.availNotLazy_pure (Q812X4.availNotLazy_pv (c.anl b) hpv) hav1 hav2,
    V.mxPost, V.netPost, ?_, ?_⟩
  · exact mbody_tr hb R hrep (V.blocksPost hfull) hav1 hav2 hinit (V.cntPost hb.2.2.2.2.2.2.2.2.2.1)
      (V.flightPost hb.2.2.2.2.2.2.2.2.2.2.1) hpv himg
  · exact V.fmE hmp hlen (fun a ha => V.rangePost hmp hfull hsiE hb.2.1 hb.2.2.1 a (by rw [← hlen]; exact ha))

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R6
/-!
# q812 `nontrivial_free` (Brief S): `MRep` of the post state for a group on no ring

The bytes `free_group` writes for a group on no ring (`EW`): the group's 40-byte `meta`, the
`prev`/`next` words of the free `meta`s, and the context words `free_meta_head` (0x10),
`usage_by_class` and `unmap_seq` (0x1d0–0x370) and `seq` (0x390). `mrepE`: `MRep` of `postE` in a
memory that differs from the entry memory only there, given the new context words and the new
free ring's links.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem ms_eq {m1 m2 : BitVec 64} (h1 : MS m1) (h2 : MS m2) {y y' : Nat} (hy : y < 40) (hy' : y' < 40)
    (h : m1 + BitVec.ofNat 64 y = m2 + BitVec.ofNat 64 y') : m1 = m2 := by
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := h1
  obtain ⟨B', k', hB', hT', hk', rfl⟩ := h2
  exact (slot_eq hB hB' hT hT' hk hk' hy hy' h).2

theorem ms_hdr {m : BitVec 64} (h : MS m) {B : BitVec 64} (hB : B.toNat % 4096 = 0)
    (hT : B.toNat + 4096 ≤ 2 ^ 48) {y y' : Nat} (hy : y < 24) (hy' : y' < 40) :
    B + BitVec.ofNat 64 y ≠ m + BitVec.ofNat 64 y' := by
  obtain ⟨B', k, hB', hT', hk, rfl⟩ := h
  intro he
  rw [add_ofNat_add_q837l] at he
  have := pg_eq hB hB' hT hT' (by omega) (by omega) he
  omega

theorem ctx_notCW (o : Nat) (ho : o < 0x3a0)
    (hn : ¬ ((0x10 ≤ o ∧ o < 0x18) ∨ (0x1d0 ≤ o ∧ o < 0x370) ∨ o = 0x390)) :
    ¬ CW (mallocCtxAddr + BitVec.ofNat 64 o) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  omega

theorem lock_notCW (i : Nat) (hi : i < 4) : ¬ CW (mallocLockAddr + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocLockAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocLockAddr, mallocCtxAddr] at this
  omega

theorem repl_notCW (i : Nat) (hi : i < 4) : ¬ CW (mallocReplacedAddr + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocReplacedAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocReplacedAddr, mallocCtxAddr] at this
  omega

theorem cw_img {a : BitVec 64} (h : CW a) : InImage a := by
  obtain ⟨j, hj, rfl⟩ := h
  exact heapStatic_image (ctx_hs _ (by omega))

section
variable {env : HeapEnv} {X : MallocngState} {rs : List (BitVec 64 × Nat)} {M : BitVec 64}

theorem hw_meta (hsi : StateInv X) (hM : ∃ x ∈ X.groups, x.metaAddr = M) {a : BitVec 64}
    (h : HW X M a) : InMetaArea X a := by
  rcases h with ⟨y, hy, rfl⟩ | ⟨f, hf, y, hy, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := hM; exact metaIn hsi hx hy
  · obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi f hf
    have hk' := (si_metaAreas hsi ma hma).2.2.2.2
    unfold META_AREA_NSLOTS at hk'
    rw [add_ofNat_add_q837l]; exact inMeta_of hsi hma (by omega)

theorem hw_img (hsi : StateInv X) (hsep : MSep env X rs) (hM : ∃ x ∈ X.groups, x.metaAddr = M)
    {a : BitVec 64} (h : HW X M a) : ¬ InImage a :=
  (hsep.1 a (Or.inr (Or.inl (hw_meta hsi hM h)))).2.2.2

theorem ew_img (hsi : StateInv X) (hsep : MSep env X rs) (hM : ∃ x ∈ X.groups, x.metaAddr = M)
    {a : BitVec 64} (h : InImage a) (hn : ¬ CW a) : ¬ EW X M a :=
  fun h' => h'.elim (fun hh => hw_img hsi hsep hM hh h) hn

theorem ew_reg (hsi : StateInv X) (hsep : MSep env X rs) {a : BitVec 64} (h : InMRegion X rs a)
    (hn : ¬ HW X M a) : ¬ EW X M a :=
  fun h' => h'.elim hn (fun hc => (hsep.1 a h).2.2.2 (cw_img hc))

/-- Another group's `meta` bytes are not written. -/
theorem ew_meta (hsi : StateInv X) (hsep : MSep env X rs) {x : GroupDesc} (hx : x ∈ X.groups)
    (hne : x.metaAddr ≠ M) (hMs : MS M) {y : Nat} (hy : y < 40) :
    ¬ EW X M (x.metaAddr + BitVec.ofNat 64 y) := by
  refine ew_reg hsi hsep (meta_reg hsi hx hy) ?_
  rintro (⟨y', hy', he⟩ | ⟨f, hf, y', hy', he⟩)
  · exact hne (ms_eq (metaForm hsi hx) hMs hy hy' he)
  · have e := ms_eq (metaForm hsi hx) (freeForm hsi hf) hy (by omega) he
    have c23 : ∀ m ∈ X.freeMetaRing, m ∉ X.groups.map GroupDesc.metaAddr := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
      exact h
    exact c23 _ hf (by rw [← e]; exact List.mem_map_of_mem hx)

/-- A group's footprint bytes are not written. -/
theorem ew_fp (hsi : StateInv X) (hsep : MSep env X rs) (hM : ∃ x ∈ X.groups, x.metaAddr = M)
    {x : GroupDesc} (hx : x ∈ X.groups) {y : Nat} (hy : y < fpLen x) :
    ¬ EW X M (x.groupAddr + BitVec.ofNat 64 y) := by
  have Fx := gfacts (si_wf hsi x hx)
  have hfp : InFp x (x.groupAddr + BitVec.ofNat 64 y) := by
    have := Fx.bound
    unfold InFp InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega
  have htop := fp_top hsi _ x hx (Nat.lt_succ_self _) hfp
  refine ew_reg hsi hsep (Or.inl htop) (fun h => ?_)
  have h3 := hsep.2.2.1 _ htop
  rcases hsep.2.2.2.2.2.1 _ (hw_meta hsi hM h) with h' | h'
  · exact h3.1 h'
  · exact h3.2 h'

/-- `meta_area` header bytes are not written. -/
theorem ew_hdr (hsi : StateInv X) (hsep : MSep env X rs) (hMs : MS M) {ma : MetaAreaDesc}
    (hma : ma ∈ X.metaAreas) {y : Nat} (hy : y < 24) :
    ¬ EW X M (ma.base + BitVec.ofNat 64 y) := by
  have hc' := si_metaAreas hsi ma hma
  unfold PURE_USER_VA_LIMIT at hc'
  refine ew_reg hsi hsep (Or.inr (Or.inl (inMeta_of hsi hma (by omega)))) ?_
  rintro (⟨y', hy', he⟩ | ⟨f, hf, y', hy', he⟩)
  · exact ms_hdr hMs hc'.2.1 hc'.2.2.2.1 hy hy' he
  · exact ms_hdr (freeForm hsi hf) hc'.2.1 hc'.2.2.2.1 hy (by omega) he

end

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)}

/-- Active heads are unchanged when the erased group is on no ring. -/
theorem VD.ahmE (V : VD st gPos idx g h3 req off)
    (hr : ∀ sc, g.groupId ∉ st.activeRings.getD sc []) {F : List (BitVec 64)} (sc : Nat) :
    activeHeadMeta { st with groups := st.groups.eraseIdx gPos, freeMetaRing := F, usageByClass := u, seq := q, unmapSeq := us } sc =
      activeHeadMeta st sc := by
  unfold activeHeadMeta
  dsimp only
  cases hh : (st.activeRings.getD sc []).head? with
  | none => rfl
  | some gid =>
    have hm : gid ∈ st.activeRings.getD sc [] := List.mem_of_mem_head? (by rw [hh]; rfl)
    have hne : (fun x : GroupDesc => x.groupId == gid) g = false := by
      simp only [beq_eq_false_iff_ne]
      rintro rfl; exact hr sc hm
    dsimp only
    rw [find_erase V.hg hne]

theorem VD.offR (V : VD st gPos idx g h3 req off)
    (hoff : V.gW.sc ≥ 48 ∨
      ∀ (hsc : V.gW.sc < (withUserSlot st gPos idx req off).activeRings.length),
        V.gW.groupId ∉ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc) :
    ∀ sc, g.groupId ∉ st.activeRings.getD sc [] := by
  intro sc hm
  have hall := off_all V.hsi V.wmem hoff
  have e : (withUserSlot st gPos idx req off).activeRings = st.activeRings := by rw [V.w]
  by_cases h : sc < st.activeRings.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] at hm
    exact hall sc (by rw [e]; exact h) (by simp only [e]; exact hm)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hm
    simp at hm

/-- `MRep` of the post state. -/
theorem VD.mrepE (V : VD st gPos idx g h3 req off) {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (hsep : MSep env (withUserSlot st gPos idx req off) rs)
    (hr : ∀ sc, g.groupId ∉ st.activeRings.getD sc [])
    {s1 s2 : State} (h1 : MRep s1 st)
    (W : Q772.Wrote (EW (withUserSlot st gPos idx req off) g.metaAddr) s1.mem s2.mem)
    (hhead : U64At s2.mem (mallocCtxAddr + 0x10#64) ((st.freeMetaRing ++ [g.metaAddr]).headD 0#64))
    (husage : ∀ sc, sc < 48 →
      U64At s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) (u.getD sc 0#64))
    (hus : ∀ i, i < 32 → BytesAt s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [us.getD i 0#8])
    (hseq : BytesAt s2.mem (mallocCtxAddr + 0x390#64) [q])
    (hfree : ∀ i (h : i < (st.freeMetaRing ++ [g.metaAddr]).length),
      FreeMetaRep s2.mem (st.freeMetaRing ++ [g.metaAddr]) i ((st.freeMetaRing ++ [g.metaAddr])[i]'h))
    (hb : s2.os.brk = s1.os.brk) (hbs : s2.os.brkStart = s1.os.brkStart) :
    MRep s2 (postE st gPos idx req off g.metaAddr u q us) := by
  have hsi := V.hsi
  have hM : ∃ x ∈ (withUserSlot st gPos idx req off).groups, x.metaAddr = g.metaAddr :=
    ⟨V.gW, V.wmem, rfl⟩
  have hMs : MS g.metaAddr := by have := metaForm hsi V.wmem; exact this
  have hp : PV s1.mem s2.mem := fun a => ⟨W.perm a, W.vm a⟩
  have eMA : (withUserSlot st gPos idx req off).metaAreas = st.metaAreas := by rw [V.w]
  rw [V.postEq]
  obtain ⟨hctx, hmas, hfree0, hgroups, hav, hb1, hb2⟩ := h1
  have hC : ∀ o, (o < 0x3a0 ∧ ¬ ((0x10 ≤ o ∧ o < 0x18) ∨ (0x1d0 ≤ o ∧ o < 0x370) ∨ o = 0x390)) →
      s2.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) =
        s1.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) :=
    fun o ho => W.rd _ (ew_img hsi hsep hM (heapStatic_image (ctx_hs o ho.1)) (ctx_notCW o ho.1 ho.2))
  refine ⟨?_, fun ma hma' => ?_, hfree, fun y hy => ?_, fun i hi => by rw [(hp _).1]; exact hav i hi,
    by rw [hb]; exact hb1, by rw [hbs]; exact hb2⟩
  · dsimp only [CtxRep] at hctx ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20⟩ := hctx
    refine ⟨bytesAt_off0 hp _ hC (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c1,
      bytesAt_off hp _ hC 0x08 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c2,
      bytesAt_off hp _ hC 0x0c (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c3,
      hhead,
      bytesAt_off hp _ hC 0x18 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c5,
      bytesAt_off hp _ hC 0x20 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c6,
      bytesAt_off hp _ hC 0x28 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c7,
      bytesAt_off hp _ hC 0x30 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c8,
      bytesAt_off hp _ hC 0x38 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c9,
      bytesAt_off hp _ hC 0x40 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c10,
      bytesAt_off hp _ hC 0x48 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c11,
      fun sc hsc => ?_, husage, hus,
      fun i hi => bytesAt_off hp _ hC _ (fun j hj => by simp at hj; omega) (c15 i hi),
      hseq,
      bytesAt_off hp _ hC 0x391 (fun j hj => by simp at hj; omega) c17,
      bytesAt_off hp _ hC 0x398 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c18,
      bytesAt_off0 hp mallocLockAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (ew_img hsi hsep hM (heapStatic_image (lock_hs i hi)) (lock_notCW i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c19,
      bytesAt_off0 hp mallocReplacedAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (ew_img hsi hsep hM (heapStatic_image (repl_hs i hi)) (repl_notCW i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c20⟩
    rw [V.ahmE hr sc]
    exact bytesAt_off hp _ hC _ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (c12 sc hsc)
  · obtain ⟨m1, m2, m3, m4⟩ := hmas ma hma'
    have hma2 : ma ∈ (withUserSlot st gPos idx req off).metaAreas := by rw [eMA]; exact hma'
    have hQ : ∀ y, y < 24 →
        s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (ew_hdr hsi hsep hMs hma2 hy)
    exact ⟨rwAt_tr hp m1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) m2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (m3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) m4⟩
  · have hyS : y ∈ st.groups := (List.eraseIdx_sublist _ _).subset hy
    have hyne : y ≠ g := ((mem_erase_iff' GroupDesc.groupId V.hg V.ids).1 hy).1
    have hid : y.groupId ≠ g.groupId := fun e => hyne (V.eq hyS e)
    have hyW := V.memW hyS hid
    have hmne : y.metaAddr ≠ g.metaAddr := by
      intro e
      have := nodup_map_inj (si_metas' hsi) hyW V.wmem e
      exact hid (by rw [this]; rfl)
    exact groupRep_tr hp (gfacts (si_wf hsi y hyW))
      (fun z hz _ => W.rd _ (ew_fp hsi hsep hM hyW hz))
      (fun z hz => W.rd _ (ew_meta hsi hsep hyW hmne hMs hz)) (hgroups y hyS)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R7
/-!
# q812 `nontrivial_free` (Brief S): the bytes `free_group` writes are the call's to write

`NC.ewA`: every byte of `EW` (the group's `meta`, the free `meta`s' links, the context words) is in
the call's footprint `MFp`, read-write at entry, neither frozen nor in the GOT. `NC.ewWin`: none is
in the stack frame window.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem ms_toNat {m : BitVec 64} (h : MS m) : m.toNat + 40 ≤ 2 ^ 48 := by
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := h
  rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

theorem ms_inRange {x0 m : BitVec 64} (hx : MS x0) (hm : MS m) {y : Nat} (hy : y < 40)
    (h : InRange m 40 (x0 + BitVec.ofNat 64 y)) : x0 = m := by
  have t0 := ms_toNat hx
  have t1 := ms_toNat hm
  have hxy : (x0 + BitVec.ofNat 64 y).toNat = x0.toNat + y := toNat_add_ofNat_q837l _ _ (by omega)
  unfold InRange at h
  rw [hxy] at h
  have e : x0 + BitVec.ofNat 64 y = m + BitVec.ofNat 64 (x0.toNat + y - m.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [hxy, toNat_add_ofNat_q837l _ _ (by omega)]; omega
  exact ms_eq hx hm hy (by omega) e

theorem ms_noFlight {x0 : BitVec 64} (hx : MS x0) {fl : List (BitVec 64)}
    (hfl : ∀ m ∈ fl, MS m ∧ m ≠ x0) {y : Nat} (hy : y < 40) :
    ¬ InFlight fl (x0 + BitVec.ofNat 64 y) := by
  rintro ⟨m, hm, hr⟩
  obtain ⟨h1, h2⟩ := hfl m hm
  exact h2 (ms_inRange hx h1 hy hr).symm

theorem ms_carved {X : MallocngState} (hsi : StateInv X) {ma : MetaAreaDesc} (hma : ma ∈ X.metaAreas)
    {k : Nat} (hk : k < ma.carvedSlots) : MS (ma.base + BitVec.ofNat 64 (24 + 40 * k)) := by
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  exact ⟨ma.base, k, hc.2.1, hc.2.2.2.1, by omega, rfl⟩

/-- A byte of a carved `meta` slot is read-write (its page is). -/
theorem carved_rw {X : MallocngState} (hsi : StateInv X) {m : Memory}
    (hrep : ∀ ma ∈ X.metaAreas, MetaAreaRep m X.secret ma) {ma : MetaAreaDesc} (hma : ma ∈ X.metaAreas)
    {k : Nat} (hk : k < ma.carvedSlots) {y : Nat} (hy : y < 40) :
    IsRw m (ma.base + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 y) := by
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS at hc
  rw [add_ofNat_add_q837l]
  exact (hrep ma hma).1 _ (by omega)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- The bytes `free_group` writes: footprint, read-write, not frozen, not GOT. -/
theorem NC.ewA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  have hsi := V.hsi
  have hrep := (c.mb b).1
  have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
  have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
  have eSec : (withUserSlot p.st p.gPos p.idx req off).secret = p.st.secret := by rw [V.w]
  have hrepW : ∀ ma ∈ (withUserSlot p.st p.gPos p.idx req off).metaAreas,
      MetaAreaRep (s b).mem (withUserSlot p.st p.gPos p.idx req off).secret ma := by
    rw [eMA, eSec]; exact hrep.2.1
  rcases ha with (⟨y, hy, rfl⟩ | ⟨f, hf, y, hy, rfl⟩) | ⟨j, hj, rfl⟩
  · obtain ⟨h1, -, h3'⟩ := c.metaFp V hy
    obtain ⟨-, -, ⟨ma, hma, k, hk, hM⟩, -⟩ := si_wf hsi _ V.wmem
    have hrw : IsRw (s b).mem (g.metaAddr + BitVec.ofNat 64 y) := by
      have e : g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k) := hM
      rw [e]; exact carved_rw hsi hrepW hma hk hy
    exact ⟨Or.inl h1, hrw, fun hf => h3' (frozen_image hf), fun hg => h3' (frozen_image (Or.inl hg))⟩
  · obtain ⟨-, ma, hma, k, hk, hfe⟩ := si_freeMeta hsi f hf
    have hc := si_metaAreas hsi ma hma
    unfold META_AREA_NSLOTS at hc
    have hmsf : MS f := by rw [hfe]; exact ms_carved hsi hma hk
    have hmW : InMetaArea (withUserSlot p.st p.gPos p.idx req off) (f + BitVec.ofNat 64 y) := by
      rw [hfe, add_ofNat_add_q837l]; exact inMeta_of hsi hma (by omega)
    have hm : InMetaArea p.st (f + BitVec.ofNat 64 y) := V.rtW'.meta.2 hmW
    have hfl := (c.mb b).2.2.2.2.2.2.2.2.2.2.1
    have hnf : ¬ InFlight p.fl (f + BitVec.ofNat 64 y) := by
      refine ms_noFlight hmsf (fun m hm' => ?_) (by omega)
      obtain ⟨⟨ma', hma', k', hk', rfl⟩, h2, -⟩ := hfl.2 m hm'
      refine ⟨ms_carved hsi (by rw [eMA]; exact hma') hk', fun e => h2 ?_⟩
      rw [e, ← eFR]; exact hf
    have himg := ((c.mb b).2.1.1 _ (Or.inr (Or.inl hm))).2.2.2
    have hrw : IsRw (s b).mem (f + BitVec.ofNat 64 y) := by
      rw [hfe]; exact carved_rw hsi hrepW hma hk (by omega)
    exact ⟨Or.inl ⟨Or.inr (Or.inl hm), c.liveW V hm, hnf⟩, hrw, fun hf' => himg (frozen_image hf'),
      fun hg => himg (frozen_image (Or.inl hg))⟩
  · have hs := ctx_hs j (by omega)
    have hctx := hrep.1
    dsimp only [CtxRep] at hctx
    obtain ⟨-, -, -, c4, -, -, -, -, -, -, -, -, c13, c14, -, c16, -⟩ := hctx
    have hrw : IsRw (s b).mem (mallocCtxAddr + BitVec.ofNat 64 j) := by
      rcases hj with hj | hj | hj
      · have := (c4 (j - 0x10) (by simp [leBytes64]; omega)).1
        rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, add_ofNat_add_q837l,
          show 0x10 + (j - 0x10) = j by omega] at this
        exact this
      · by_cases hu : j < 0x350
        · have := (c13 ((j - 0x1d0) / 8) (by omega) ((j - 0x1d0) % 8) (by simp [leBytes64]; omega)).1
          rw [add_ofNat_add_q837l, show 0x1d0 + 8 * ((j - 0x1d0) / 8) + (j - 0x1d0) % 8 = j by omega] at this
          exact this
        · have := (c14 (j - 0x350) (by omega) 0 (by simp)).1
          rw [add_ofNat_add_q837l, show 0x350 + (j - 0x350) + 0 = j by omega] at this
          exact this
      · subst hj
        have := (c16 0 (by simp)).1
        rw [show (0x390#64 : BitVec 64) = BitVec.ofNat 64 0x390 from rfl, add_ofNat_add_q837l] at this
        exact this
    exact ⟨Or.inr (Or.inl hs), hrw, heapStatic_not_frozen hs, heapStatic_not_got hs⟩

/-- No byte `free_group` writes is in the stack frame window. -/
theorem NC.ewWin (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a) :
    ¬ Win (s false).sp 0x20 a := by
  intro hw
  have hni := ((c.win V).2 b a hw).2.2
  rcases ha with h | h
  · have hsep := c.msepW V
    have hM : ∃ x ∈ (withUserSlot p.st p.gPos p.idx req off).groups, x.metaAddr = g.metaAddr :=
      ⟨V.gW, V.wmem, rfl⟩
    have hreg : InMRegion (withUserSlot p.st p.gPos p.idx req off) p.rs a :=
      Or.inr (Or.inl (hw_meta V.hsi hM h))
    exact (hsep.1 a hreg).2.2.1 hni.2
  · exact hni.1 (cw_img h)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R8
/-!
# q812 `nontrivial_free` (Brief S): the store chain of `free_group` for a group on no ring

`gE m0 sc V q M H P H'`: the memory after `usage_by_class[sc] = V`, `step_seq`/`record_seq`
(`mSq`) and `free_meta` (`fqM`) from `m0`. `gE_wrote`: it writes only `EW` bytes (given those are
read-write in `m0`, and `P`, `H'` free `meta`s when the free ring is non-empty); `gE_congr`: it
maps memories agreeing at a byte to memories agreeing there.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812CI (zz zz_wrote)

theorem ws8_eq (m : Memory) (a v : BitVec 64) : m.writeSized .B8 a v = m.write8 a (v.setWidth 8) := rfl

theorem rd_w8_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a)
    (X : BitVec 64) (v : BitVec 8) : (m₁.write8 X v).read8 a = (m₂.write8 X v).read8 a := by
  simp only [Q772.read8_write8]
  split
  · rfl
  · exact h

theorem rd_zz_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a) (A : BitVec 64) :
    ∀ n, (zz m₁ A n).read8 a = (zz m₂ A n).read8 a
  | 0 => h
  | n + 1 => by
    show ((zz m₁ A n).write8 _ _).read8 a = ((zz m₂ A n).write8 _ _).read8 a
    exact rd_w8_congr (rd_zz_congr h A n) _ _

theorem gE_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a) (sc : Nat)
    (V : BitVec 64) (q : BitVec 8) (M H P H' : BitVec 64) :
    (gE m₁ sc V q M H P H').read8 a = (gE m₂ sc V q M H P H').read8 a := by
  have h1 := rd_w64_congr h (usageA sc) V
  have h2 : (mSq (m₁.write64 (usageA sc) V) q sc).read8 a = (mSq (m₂.write64 (usageA sc) V) q sc).read8 a := by
    unfold mSq mWrap mRec mSeq
    simp only [ws8_eq]
    split
    · split
      · exact rd_w8_congr (rd_w8_congr (rd_zz_congr h1 _ _) _ _) _ _
      · exact rd_w8_congr (rd_zz_congr h1 _ _) _ _
    · split
      · exact rd_w8_congr (rd_w8_congr h1 _ _) _ _
      · exact rd_w8_congr h1 _ _
  have h3 := fun x v => rd_w64_congr h2 x v
  unfold gE fqM mQE mQN mQ6 mQ4 mZ' mZ
  split
  · exact rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr
      (rd_w64_congr (rd_w64_congr h2 _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
  · exact rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr
      (rd_w64_congr (rd_w64_congr (rd_w64_congr h2 _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _

section
variable {X : MallocngState} {M : BitVec 64}

theorem ew_ctx {j : Nat} (hj : (0x10 ≤ j ∧ j < 0x18) ∨ (0x1d0 ≤ j ∧ j < 0x370) ∨ j = 0x390) :
    EW X M (mallocCtxAddr + BitVec.ofNat 64 j) := Or.inr ⟨j, hj, rfl⟩

theorem ew_M {y : Nat} (hy : y < 40) : EW X M (M + BitVec.ofNat 64 y) := Or.inl (Or.inl ⟨y, hy, rfl⟩)

theorem ew_F {f : BitVec 64} (hf : f ∈ X.freeMetaRing) {y : Nat} (hy : y < 16) :
    EW X M (f + BitVec.ofNat 64 y) := Or.inl (Or.inr ⟨f, hf, y, hy, rfl⟩)

theorem in_M (o : Nat) (ho : o + 8 ≤ 40) : Q772.InSet (EW X M) (M + BitVec.ofNat 64 o) 8 :=
  fun i hi => by rw [add_ofNat_add_q837l]; exact ew_M (by omega)

theorem in_F {f : BitVec 64} (hf : f ∈ X.freeMetaRing) (o : Nat) (ho : o + 8 ≤ 16) :
    Q772.InSet (EW X M) (f + BitVec.ofNat 64 o) 8 :=
  fun i hi => by rw [add_ofNat_add_q837l]; exact ew_F hf (by omega)

theorem in_ctx (o : Nat) (ho : (0x10 = o) ∨ (0x1d0 ≤ o ∧ o + 8 ≤ 0x370)) :
    Q772.InSet (EW X M) (mallocCtxAddr + BitVec.ofNat 64 o) 8 :=
  fun i hi => by rw [add_ofNat_add_q837l]; exact ew_ctx (by omega)

theorem ERw.rwM {m0 m : Memory} {sc : Nat} (R : ERw X M m0 sc) (W : Q772.Wrote (EW X M) m0 m) (o : Nat)
    (ho : o + 8 ≤ 40) : Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
  fun i hi => W.isRw_q837l (by rw [add_ofNat_add_q837l]; exact R.rM _ (by omega))

theorem ERw.rwF {m0 m : Memory} {sc : Nat} (R : ERw X M m0 sc) (W : Q772.Wrote (EW X M) m0 m)
    {f : BitVec 64} (hf : f ∈ X.freeMetaRing) (o : Nat) (ho : o + 8 ≤ 16) :
    Q772.RwN m (f + BitVec.ofNat 64 o) 8 :=
  fun i hi => W.isRw_q837l (by rw [add_ofNat_add_q837l]; exact R.rF f hf _ (by omega))

theorem ERw.rwC {m0 m : Memory} {sc : Nat} (R : ERw X M m0 sc) (W : Q772.Wrote (EW X M) m0 m) (o : Nat)
    (ho : (0x10 = o) ∨ (0x1d0 ≤ o ∧ o + 8 ≤ 0x370)) :
    Q772.RwN m (mallocCtxAddr + BitVec.ofNat 64 o) 8 :=
  fun i hi => W.isRw_q837l (by rw [add_ofNat_add_q837l]; exact R.rC _ (by omega))

theorem ERw.rwC1 {m0 m : Memory} {sc : Nat} (R : ERw X M m0 sc) (W : Q772.Wrote (EW X M) m0 m) (o : Nat)
    (ho : (0x1d0 ≤ o ∧ o < 0x370) ∨ o = 0x390) : IsRw m (mallocCtxAddr + BitVec.ofNat 64 o) :=
  W.isRw_q837l (R.rC _ (by omega))

/-- The stores of `mSq`. -/
theorem mSq_wrote {m0 m : Memory} {sc : Nat} (R : ERw X M m0 sc) (W : Q772.Wrote (EW X M) m0 m)
    (q : BitVec 8) : Q772.Wrote (EW X M) m0 (mSq m q sc) := by
  unfold mSq
  split
  · unfold mWrap mRec
    have Z : Q772.Wrote (EW X M) m (zz m (mallocCtxAddr + 0x350#64) 32) := by
      refine (zz_wrote m _ (fun j hj => ?_) 32 (Nat.le_refl _)).mono_q837l (fun a ⟨j, hj, he⟩ => ?_)
      · rw [show (0x350#64 : BitVec 64) = BitVec.ofNat 64 0x350 from rfl, add_ofNat_add_q837l]
        exact R.rwC1 W _ (by omega)
      · rw [he, show (0x350#64 : BitVec 64) = BitVec.ofNat 64 0x350 from rfl, add_ofNat_add_q837l]
        exact ew_ctx (by omega)
    have W1 := W.trans_q837l Z
    have W2 : Q772.Wrote (EW X M) m0 ((zz m (mallocCtxAddr + 0x350#64) 32).writeSized .B8
        (mallocCtxAddr + 0x390#64) 1#64) := by
      rw [ws8_eq]
      refine W1.trans_q837l (Q772.Wrote.w8 _ (ew_ctx (j := 0x390) (by omega)) ?_)
      exact W1.isRw_q837l (R.rC 0x390 (by omega))
    split
    · rename_i hr
      rw [ws8_eq]
      exact W2.trans_q837l (Q772.Wrote.w8 _ (ew_ctx (j := 0x350 + (sc - 7)) (by omega))
        (W2.isRw_q837l (R.rC (0x350 + (sc - 7)) (by omega))))
    · exact W2
  · unfold mSeq
    have W2 : Q772.Wrote (EW X M) m0 (m.writeSized .B8 (mallocCtxAddr + 0x390#64)
        (BitVec.ofNat 64 (q.toNat + 1))) := by
      rw [ws8_eq]
      exact W.trans_q837l (Q772.Wrote.w8 _ (ew_ctx (j := 0x390) (by omega)) (W.isRw_q837l (R.rC 0x390 (by omega))))
    split
    · rename_i hr
      rw [ws8_eq]
      exact W2.trans_q837l (Q772.Wrote.w8 _ (ew_ctx (j := 0x350 + (sc - 7)) (by omega))
        (W2.isRw_q837l (R.rC (0x350 + (sc - 7)) (by omega))))
    · exact W2

theorem in_M0 : Q772.InSet (EW X M) M 8 := fun i hi => ew_M (by omega)

theorem ERw.rwM0 {m0 m : Memory} {sc : Nat} (R : ERw X M m0 sc) (W : Q772.Wrote (EW X M) m0 m) :
    Q772.RwN m M 8 := fun i hi => W.isRw_q837l (R.rM i (by omega))

theorem w64M {m0 m : Memory} {sc : Nat} (R : ERw X M m0 sc) (W : Q772.Wrote (EW X M) m0 m)
    (o : Nat) (ho : o + 8 ≤ 40) (v : BitVec 64) :
    Q772.Wrote (EW X M) m0 (m.write64 (M + BitVec.ofNat 64 o) v) :=
  W.trans_q837l (Q772.Wrote.w64_q837l v (in_M o ho) (R.rwM W o ho))

theorem w64M0 {m0 m : Memory} {sc : Nat} (R : ERw X M m0 sc) (W : Q772.Wrote (EW X M) m0 m)
    (v : BitVec 64) : Q772.Wrote (EW X M) m0 (m.write64 M v) :=
  W.trans_q837l (Q772.Wrote.w64_q837l v in_M0 (R.rwM0 W))

theorem mZ'_wrote {m0 m : Memory} {sc : Nat} (R : ERw X M m0 sc) (W : Q772.Wrote (EW X M) m0 m) :
    Q772.Wrote (EW X M) m0 (mZ' m M) := by
  have e24 : M + 0x10#64 + 8#64 = M + BitVec.ofNat 64 24 := by
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l]
  have W1 := w64M0 R W 0#64
  have W2 := w64M R W1 8 (by omega) 0#64
  have W3 := w64M R W2 16 (by omega) 0#64
  have W4 := w64M R W3 24 (by omega) 0#64
  have W5 := w64M R W4 32 (by omega) 0#64
  unfold mZ' mZ
  rw [e24]
  exact W5

theorem fqM_wrote {m0 m : Memory} {sc : Nat} (R : ERw X M m0 sc) (W : Q772.Wrote (EW X M) m0 m)
    {H P H' : BitVec 64} (hP : H ≠ 0#64 → P ∈ X.freeMetaRing ∧ H' ∈ X.freeMetaRing) :
    Q772.Wrote (EW X M) m0 (fqM m M H P H') := by
  have WZ := mZ'_wrote R W
  unfold fqM
  split
  · unfold mQE
    have Wa := w64M0 R WZ M
    have Wb := w64M R Wa 8 (by omega) M
    exact Wb.trans_q837l (Q772.Wrote.w64_q837l (a := mallocCtxAddr + BitVec.ofNat 64 0x10) M (in_ctx _ (by omega))
      (R.rwC Wb _ (by omega)))
  · rename_i hH
    obtain ⟨hPm, hH'm⟩ := hP hH
    unfold mQN mQ6 mQ4
    have Wa := w64M R WZ 8 (by omega) H
    have Wb := w64M0 R Wa P
    have Wc := Wb.trans_q837l (Q772.Wrote.w64_q837l (a := P + BitVec.ofNat 64 8) M (in_F hPm 8 (by omega))
      (R.rwF Wb hPm 8 (by omega)))
    have hH0 : Q772.InSet (EW X M) H' 8 := fun i hi => ew_F hH'm (by omega)
    have rH0 : Q772.RwN (((mZ' m M).write64 (M + BitVec.ofNat 64 8) H).write64 M P |>.write64
        (P + BitVec.ofNat 64 8) M) H' 8 := fun i hi => Wc.isRw_q837l (R.rF H' hH'm i (by omega))
    exact Wc.trans_q837l (Q772.Wrote.w64_q837l (a := H') M hH0 rH0)

/-- `gE` writes only `EW` bytes. -/
theorem gE_wrote {m0 : Memory} {sc : Nat} (R : ERw X M m0 sc) (V : BitVec 64) (q : BitVec 8)
    {H P H' : BitVec 64} (hP : H ≠ 0#64 → P ∈ X.freeMetaRing ∧ H' ∈ X.freeMetaRing) :
    Q772.Wrote (EW X M) m0 (gE m0 sc V q M H P H') := by
  have hsc := R.rU
  have W0 : Q772.Wrote (EW X M) m0 (m0.write64 (usageA sc) V) :=
    Q772.Wrote.w64_q837l _ (in_ctx _ (by omega)) (R.rwC (Q772.Wrote.refl _ _) _ (by omega))
  exact fqM_wrote R (mSq_wrote R W0 q) hP

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R9
/-!
# q812 `nontrivial_free` (Brief S): the context words after `free_group`'s stores

`seqN`, `usN`, `usL`: the new `seq` byte and `unmap_seq` bytes. `mSq_wroteS`: `mSq` writes only
`unmap_seq`/`seq` bytes (`SQ`); `fqM_wroteH`: `fqM` writes only the `meta`, the free `meta`s'
links and `free_meta_head` (`HQ`). `mSq_seq`, `mSq_us`: the bytes `mSq` leaves. `gE_usage`,
`gE_seq`, `gE_us`, `gE_head`: the context words of `gE m0 …`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812CI (zz zz_wrote)

theorem zzRd (m : Memory) (A : BitVec 64) :
    ∀ n, n ≤ 32 → ∀ i, i < n → (zz m A n).read8 (A + BitVec.ofNat 64 i) = 0#8
  | 0, _, i, hi => absurd hi (by omega)
  | n + 1, hn, i, hi => by
    show ((zz m A n).write8 (A + BitVec.ofNat 64 n) 0#8).read8 _ = _
    rw [Q772.read8_write8]
    split
    · rfl
    · have hin : i ≠ n := by
        rintro rfl; rename_i h; exact h rfl
      exact zzRd m A n (by omega) i (by omega)

theorem usL_len (us : List (BitVec 8)) (q : BitVec 8) (sc : Nat) : (usL us q sc).length = 32 := by
  simp [usL]

theorem usL_get (us : List (BitVec 8)) (q : BitVec 8) (sc : Nat) {i : Nat} (hi : i < 32) :
    (usL us q sc).getD i 0#8 = usN us q sc i := by
  simp [usL, List.getD_eq_getElem?_getD, hi]

theorem ctx_inj {j j' : Nat} (hj : j < 0x3a0) (hj' : j' < 0x3a0)
    (h : mallocCtxAddr + BitVec.ofNat 64 j = mallocCtxAddr + BitVec.ofNat 64 j') : j = j' := by
  have := congrArg BitVec.toNat h
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  omega

theorem wstep {A : BitVec 64 → Prop} {m0 m : Memory} (W : Q772.Wrote A m0 m) {a : BitVec 64}
    (hin : Q772.InSet A a 8) (hr : Q772.RwN m0 a 8) (v : BitVec 64) :
    Q772.Wrote A m0 (m.write64 a v) :=
  W.trans_q837l (Q772.Wrote.w64_q837l v hin (W.rwN hr))

theorem sq_ctx {j : Nat} (hj : (0x350 ≤ j ∧ j < 0x370) ∨ j = 0x390) :
    SQ (mallocCtxAddr + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩

/-- `mSq` writes only `SQ`. -/
theorem mSq_wroteS {m : Memory} (q : BitVec 8) (sc : Nat)
    (hrw : ∀ j, ((0x350 ≤ j ∧ j < 0x370) ∨ j = 0x390) → IsRw m (mallocCtxAddr + BitVec.ofNat 64 j)) :
    Q772.Wrote SQ m (mSq m q sc) := by
  unfold mSq
  split
  · unfold mWrap mRec
    have Z : Q772.Wrote SQ m (zz m (mallocCtxAddr + 0x350#64) 32) := by
      refine (zz_wrote m _ (fun j hj => ?_) 32 (Nat.le_refl _)).mono_q837l (fun a ⟨j, hj, he⟩ => ?_)
      · rw [show (0x350#64 : BitVec 64) = BitVec.ofNat 64 0x350 from rfl, add_ofNat_add_q837l]
        exact hrw _ (by omega)
      · rw [he, show (0x350#64 : BitVec 64) = BitVec.ofNat 64 0x350 from rfl, add_ofNat_add_q837l]
        exact sq_ctx (by omega)
    have W2 : Q772.Wrote SQ m ((zz m (mallocCtxAddr + 0x350#64) 32).writeSized .B8
        (mallocCtxAddr + 0x390#64) 1#64) := by
      rw [ws8_eq]
      exact Z.trans_q837l (Q772.Wrote.w8 _ (sq_ctx (j := 0x390) (by omega)) (Z.isRw_q837l (hrw 0x390 (by omega))))
    split
    · rename_i hr
      rw [ws8_eq]
      exact W2.trans_q837l (Q772.Wrote.w8 _ (sq_ctx (j := 0x350 + (sc - 7)) (by omega))
        (W2.isRw_q837l (hrw (0x350 + (sc - 7)) (by omega))))
    · exact W2
  · unfold mSeq
    have W2 : Q772.Wrote SQ m (m.writeSized .B8 (mallocCtxAddr + 0x390#64)
        (BitVec.ofNat 64 (q.toNat + 1))) := by
      rw [ws8_eq]
      exact Q772.Wrote.w8 _ (sq_ctx (j := 0x390) (by omega)) (hrw 0x390 (by omega))
    split
    · rename_i hr
      rw [ws8_eq]
      exact W2.trans_q837l (Q772.Wrote.w8 _ (sq_ctx (j := 0x350 + (sc - 7)) (by omega))
        (W2.isRw_q837l (hrw (0x350 + (sc - 7)) (by omega))))
    · exact W2

section
variable {X : MallocngState} {M : BitVec 64}

theorem hq_M {y : Nat} (hy : y < 40) : HQ X M (M + BitVec.ofNat 64 y) := Or.inl (Or.inl ⟨y, hy, rfl⟩)

/-- `fqM` writes only `HQ`. -/
theorem fqM_wroteH {m : Memory} {H P H' : BitVec 64}
    (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y))
    (hrF : ∀ f ∈ X.freeMetaRing, ∀ y, y < 16 → IsRw m (f + BitVec.ofNat 64 y))
    (hrC : ∀ j, (0x10 ≤ j ∧ j < 0x18) → IsRw m (mallocCtxAddr + BitVec.ofNat 64 j))
    (hP : H ≠ 0#64 → P ∈ X.freeMetaRing ∧ H' ∈ X.freeMetaRing) :
    Q772.Wrote (HQ X M) m (fqM m M H P H') := by
  have inM : ∀ o, o + 8 ≤ 40 → Q772.InSet (HQ X M) (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hq_M (by omega)
  have rM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hrM _ (by omega)
  have inM0 : Q772.InSet (HQ X M) M 8 := fun i hi => hq_M (by omega)
  have rM0 : Q772.RwN m M 8 := fun i hi => hrM i (by omega)
  have e24 : M + 0x10#64 + 8#64 = M + BitVec.ofNat 64 24 := by
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l]
  have WZ : Q772.Wrote (HQ X M) m (mZ' m M) := by
    have W1 := wstep (Q772.Wrote.refl _ m) inM0 rM0 0#64
    have W2 := wstep W1 (inM 8 (by omega)) (rM 8 (by omega)) 0#64
    have W3 := wstep W2 (inM 16 (by omega)) (rM 16 (by omega)) 0#64
    have W4 := wstep W3 (inM 24 (by omega)) (rM 24 (by omega)) 0#64
    have W5 := wstep W4 (inM 32 (by omega)) (rM 32 (by omega)) 0#64
    unfold mZ' mZ
    rw [e24]
    exact W5
  unfold fqM
  split
  · unfold mQE
    have Wa := wstep WZ inM0 rM0 M
    have Wb := wstep Wa (inM 8 (by omega)) (rM 8 (by omega)) M
    exact wstep Wb (a := mallocCtxAddr + BitVec.ofNat 64 0x10)
      (fun i hi => by rw [add_ofNat_add_q837l]; exact Or.inr ⟨_, by omega, rfl⟩)
      (fun i hi => by rw [add_ofNat_add_q837l]; exact hrC _ (by omega)) M
  · rename_i hH
    obtain ⟨hPm, hH'm⟩ := hP hH
    unfold mQN mQ6 mQ4
    have Wa := wstep WZ (inM 8 (by omega)) (rM 8 (by omega)) H
    have Wb := wstep Wa inM0 rM0 P
    have Wc := wstep Wb (a := P + BitVec.ofNat 64 8)
      (fun i hi => by rw [add_ofNat_add_q837l]; exact Or.inl (Or.inr ⟨P, hPm, _, by omega, rfl⟩))
      (fun i hi => by rw [add_ofNat_add_q837l]; exact hrF P hPm _ (by omega)) M
    exact wstep Wc (a := H') (fun i hi => Or.inl (Or.inr ⟨H', hH'm, i, by omega, rfl⟩))
      (fun i hi => hrF H' hH'm i (by omega)) M

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R10
/-!
# q812 `nontrivial_free` (Brief S): the context words `gE` leaves

`mSq_seq`, `mSq_us`: the `seq` and `unmap_seq` bytes after `mSq`. `fqM_wroteN`: on a non-empty
free ring `fqM` leaves `free_meta_head` alone. `gE_usage`, `gE_seq`, `gE_us`, `gE_head`: the
context words of `gE m0 …` (`usage_by_class` with entry `sc` replaced, `seqN`, `usN`, and the head
of the free ring with `M` appended).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812CI (zz zz_wrote)

theorem bytes1 {m : Memory} {a : BitVec 64} {v : BitVec 8} (h1 : IsRw m a) (h2 : m.read8 a = v) :
    BytesAt m a [v] := by
  intro i hi
  simp at hi; subst hi
  simp only [BitVec.add_zero]
  exact ⟨h1, h2⟩

theorem bytes1_rd {m : Memory} {a : BitVec 64} {v : BitVec 8} (h : BytesAt m a [v]) :
    IsRw m a ∧ m.read8 a = v := by
  have := h 0 (by simp)
  simpa using this

theorem ctx_ne {j j' : Nat} (hj : j < 0x3a0) (hj' : j' < 0x3a0) (h : j ≠ j') :
    mallocCtxAddr + BitVec.ofNat 64 j ≠ mallocCtxAddr + BitVec.ofNat 64 j' :=
  fun e => h (ctx_inj hj hj' e)

theorem c350 (i : Nat) : mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 i =
    mallocCtxAddr + BitVec.ofNat 64 (0x350 + i) := by
  rw [show (0x350#64 : BitVec 64) = BitVec.ofNat 64 0x350 from rfl, add_ofNat_add_q837l]

theorem c390 : mallocCtxAddr + 0x390#64 = mallocCtxAddr + BitVec.ofNat 64 0x390 := rfl

theorem mRec_in {m : Memory} {sc : Nat} (Y : BitVec 8) (hr : 7 ≤ sc ∧ sc ≤ 38) :
    mRec m sc Y = m.write8 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (sc - 7))) Y := by
  unfold mRec; rw [if_pos hr, ws8_eq]; congr 1; exact BitVec.setWidth_setWidth_of_le _ (by omega) |>.trans (by simp)

theorem mRec_out {m : Memory} {sc : Nat} (Y : BitVec 8) (hr : ¬ (7 ≤ sc ∧ sc ≤ 38)) : mRec m sc Y = m := by
  unfold mRec; rw [if_neg hr]

theorem mSeq_in {m : Memory} {q : BitVec 8} {sc : Nat} (hr : 7 ≤ sc ∧ sc ≤ 38) :
    mSeq m q sc = (m.write8 (mallocCtxAddr + BitVec.ofNat 64 0x390) ((BitVec.ofNat 64 (q.toNat + 1)).setWidth 8)).write8
      (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (sc - 7))) ((BitVec.ofNat 64 (q.toNat + 1)).setWidth 8) := by
  unfold mSeq; rw [if_pos hr, ws8_eq, ws8_eq]

theorem mSeq_out {m : Memory} {q : BitVec 8} {sc : Nat} (hr : ¬ (7 ≤ sc ∧ sc ≤ 38)) :
    mSeq m q sc = m.write8 (mallocCtxAddr + BitVec.ofNat 64 0x390) ((BitVec.ofNat 64 (q.toNat + 1)).setWidth 8) := by
  unfold mSeq; rw [if_neg hr, ws8_eq]

theorem mWrap_eq {m : Memory} {sc : Nat} :
    mWrap m sc = mRec ((zz m (mallocCtxAddr + 0x350#64) 32).write8 (mallocCtxAddr + BitVec.ofNat 64 0x390) 1#8) sc 1#8 := by
  unfold mWrap; rw [ws8_eq]; rfl

theorem seqN_wrap {q : BitVec 8} (hq : q = 255#8) : seqN q = 1#8 := by unfold seqN; rw [if_pos hq]
theorem seqN_inc {q : BitVec 8} (hq : ¬ q = 255#8) : seqN q = (BitVec.ofNat 64 (q.toNat + 1)).setWidth 8 := by
  unfold seqN; rw [if_neg hq]

/-- The `seq` byte after `mSq`. -/
theorem mSq_seq {m : Memory} (q : BitVec 8) (sc : Nat)
    (hrw : ∀ j, ((0x350 ≤ j ∧ j < 0x370) ∨ j = 0x390) → IsRw m (mallocCtxAddr + BitVec.ofNat 64 j)) :
    BytesAt (mSq m q sc) (mallocCtxAddr + 0x390#64) [seqN q] := by
  have W := mSq_wroteS q sc hrw
  refine bytes1 (W.isRw_q837l (hrw 0x390 (by omega))) ?_
  rw [c390]
  unfold mSq
  by_cases hq : q = 255#8
  · rw [if_pos hq, mWrap_eq, seqN_wrap hq]
    by_cases hr : 7 ≤ sc ∧ sc ≤ 38
    · rw [mRec_in _ hr, Q772.read8_write8, if_neg (ctx_ne (by omega) (by omega) (by omega)),
        Q772.read8_write8, if_pos rfl]
    · rw [mRec_out _ hr, Q772.read8_write8, if_pos rfl]
  · rw [if_neg hq]
    by_cases hr : 7 ≤ sc ∧ sc ≤ 38
    · rw [mSeq_in hr, Q772.read8_write8, if_neg (ctx_ne (by omega) (by omega) (by omega)),
        Q772.read8_write8, if_pos rfl, seqN_inc hq]
    · rw [mSeq_out hr, Q772.read8_write8, if_pos rfl, seqN_inc hq]

/-- An `unmap_seq` byte after `mSq`. -/
theorem mSq_us {m : Memory} (q : BitVec 8) (sc : Nat) {us : List (BitVec 8)}
    (hrw : ∀ j, ((0x350 ≤ j ∧ j < 0x370) ∨ j = 0x390) → IsRw m (mallocCtxAddr + BitVec.ofNat 64 j))
    {i : Nat} (hi : i < 32)
    (hold : BytesAt m (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [us.getD i 0#8]) :
    BytesAt (mSq m q sc) (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [usN us q sc i] := by
  have W := mSq_wroteS q sc hrw
  refine bytes1 (W.isRw_q837l (hrw (0x350 + i) (by omega))) ?_
  have hold' := (bytes1_rd hold).2
  have hz : (zz m (mallocCtxAddr + 0x350#64) 32).read8 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) = 0#8 := by
    rw [← c350]; exact zzRd m _ 32 (Nat.le_refl _) i hi
  have h390 : mallocCtxAddr + BitVec.ofNat 64 (0x350 + i) ≠ mallocCtxAddr + BitVec.ofNat 64 0x390 :=
    ctx_ne (by omega) (by omega) (by omega)
  unfold mSq usN
  by_cases hq : q = 255#8
  · rw [if_pos hq, mWrap_eq]
    by_cases hr : 7 ≤ sc ∧ sc ≤ 38
    · rw [mRec_in _ hr, Q772.read8_write8]
      by_cases hi7 : i = sc - 7
      · rw [if_pos (by rw [hi7]), if_pos ⟨hr.1, hr.2, hi7⟩, seqN_wrap hq]
      · rw [if_neg (ctx_ne (by omega) (by omega) (by omega)), if_neg (fun h => hi7 h.2.2), if_pos hq,
          Q772.read8_write8, if_neg h390, hz]
    · rw [mRec_out _ hr, if_neg (fun h => hr ⟨h.1, h.2.1⟩), if_pos hq, Q772.read8_write8, if_neg h390, hz]
  · rw [if_neg hq]
    by_cases hr : 7 ≤ sc ∧ sc ≤ 38
    · rw [mSeq_in hr, Q772.read8_write8]
      by_cases hi7 : i = sc - 7
      · rw [if_pos (by rw [hi7]), if_pos ⟨hr.1, hr.2, hi7⟩, seqN_inc hq]
      · rw [if_neg (ctx_ne (by omega) (by omega) (by omega)), if_neg (fun h => hi7 h.2.2), if_neg hq,
          Q772.read8_write8, if_neg h390, hold']
    · rw [mSeq_out hr, if_neg (fun h => hr ⟨h.1, h.2.1⟩), if_neg hq, Q772.read8_write8, if_neg h390, hold']

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R11
/-!
# q812 `nontrivial_free` (Brief S): the context words of `gE m0 …`

`gE_usage`, `gE_seq`, `gE_us`, `gE_head`: `usage_by_class` with entry `sc` replaced by `V`, the
`seq` byte `seqN q`, the `unmap_seq` bytes `usN`, and `free_meta_head` = the head of the free ring
with `M` appended, from the entry words and read-write facts.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem ctx_off (o i : Nat) : mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i =
    mallocCtxAddr + BitVec.ofNat 64 (o + i) := add_ofNat_add_q837l _ _ _

theorem nUS {sc o : Nat} (hsc : sc < 48) (ho : o < 0x3a0) (hn : o < 0x1d0 + 8 * sc ∨ 0x1d0 + 8 * sc + 8 ≤ o) :
    ¬ US sc (mallocCtxAddr + BitVec.ofNat 64 o) := by
  rintro ⟨i, hi, he⟩
  rw [usageA, ctx_off] at he
  have := ctx_inj ho (by omega) he
  omega

theorem nSQ {o : Nat} (ho : o < 0x3a0) (hn : ¬ ((0x350 ≤ o ∧ o < 0x370) ∨ o = 0x390)) :
    ¬ SQ (mallocCtxAddr + BitVec.ofNat 64 o) := by
  rintro ⟨j, hj, he⟩
  have := ctx_inj ho (by omega) he
  omega

theorem nHQ {X : MallocngState} {M : BitVec 64} (hHW : ∀ a, HW X M a → ¬ InImage a) {o : Nat}
    (ho : o < 0x3a0) (hn : ¬ (0x10 ≤ o ∧ o < 0x18)) : ¬ HQ X M (mallocCtxAddr + BitVec.ofNat 64 o) := by
  rintro (h | ⟨j, hj, he⟩)
  · exact hHW _ h (heapStatic_image (ctx_hs o ho))
  · have := ctx_inj ho (by omega) he
    omega

theorem nHW {X : MallocngState} {M : BitVec 64} (hHW : ∀ a, HW X M a → ¬ InImage a) {o : Nat}
    (ho : o < 0x3a0) : ¬ HW X M (mallocCtxAddr + BitVec.ofNat 64 o) :=
  fun h => hHW _ h (heapStatic_image (ctx_hs o ho))

/-- Bytes at context offsets outside a written set stay. -/
theorem ctx_keep {A : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote A m m') {o : Nat}
    {bs : List (BitVec 8)} (hn : ∀ i < bs.length, ¬ A (mallocCtxAddr + BitVec.ofNat 64 (o + i)))
    (h : BytesAt m (mallocCtxAddr + BitVec.ofNat 64 o) bs) : BytesAt m' (mallocCtxAddr + BitVec.ofNat 64 o) bs :=
  bytesAt_wr W (fun i hi => by rw [ctx_off]; exact hn i hi) h

/-- `fqM` on a non-empty free ring writes only `HW`. -/
theorem fqM_wroteN {X : MallocngState} {M : BitVec 64} {m : Memory} {H P H' : BitVec 64}
    (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y))
    (hrF : ∀ f ∈ X.freeMetaRing, ∀ y, y < 16 → IsRw m (f + BitVec.ofNat 64 y))
    (hH : H ≠ 0#64) (hPm : P ∈ X.freeMetaRing) (hH'm : H' ∈ X.freeMetaRing) :
    Q772.Wrote (HW X M) m (fqM m M H P H') := by
  have inM : ∀ o, o + 8 ≤ 40 → Q772.InSet (HW X M) (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact Or.inl ⟨_, by omega, rfl⟩
  have rM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hrM _ (by omega)
  have inM0 : Q772.InSet (HW X M) M 8 := fun i hi => Or.inl ⟨i, by omega, rfl⟩
  have rM0 : Q772.RwN m M 8 := fun i hi => hrM i (by omega)
  have e24 : M + 0x10#64 + 8#64 = M + BitVec.ofNat 64 24 := by
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l]
  have WZ : Q772.Wrote (HW X M) m (mZ' m M) := by
    have W1 := wstep (Q772.Wrote.refl _ m) inM0 rM0 0#64
    have W2 := wstep W1 (inM 8 (by omega)) (rM 8 (by omega)) 0#64
    have W3 := wstep W2 (inM 16 (by omega)) (rM 16 (by omega)) 0#64
    have W4 := wstep W3 (inM 24 (by omega)) (rM 24 (by omega)) 0#64
    have W5 := wstep W4 (inM 32 (by omega)) (rM 32 (by omega)) 0#64
    unfold mZ' mZ
    rw [e24]
    exact W5
  unfold fqM
  rw [if_neg hH]
  unfold mQN mQ6 mQ4
  have Wa := wstep WZ (inM 8 (by omega)) (rM 8 (by omega)) H
  have Wb := wstep Wa inM0 rM0 P
  have Wc := wstep Wb (a := P + BitVec.ofNat 64 8)
    (fun i hi => by rw [add_ofNat_add_q837l]; exact Or.inr ⟨P, hPm, _, by omega, rfl⟩)
    (fun i hi => by rw [add_ofNat_add_q837l]; exact hrF P hPm _ (by omega)) M
  exact wstep Wc (a := H') (fun i hi => Or.inr ⟨H', hH'm, i, by omega, rfl⟩)
    (fun i hi => hrF H' hH'm i (by omega)) M

section
variable {X : MallocngState} {M : BitVec 64} {m0 : Memory} {sc : Nat} {H P H' : BitVec 64}

theorem EV.W01 (E : EV X M m0 sc H P H') (V : BitVec 64) :
    Q772.Wrote (US sc) m0 (m0.write64 (usageA sc) V) :=
  Q772.Wrote.w64_q837l V (fun i hi => ⟨i, hi, rfl⟩)
    (fun i hi => by have := E.hsc; rw [usageA, ctx_off]; exact E.rC _ (by omega))

theorem EV.W12 (E : EV X M m0 sc H P H') (V : BitVec 64) (q : BitVec 8) :
    Q772.Wrote SQ (m0.write64 (usageA sc) V) (mSq (m0.write64 (usageA sc) V) q sc) :=
  mSq_wroteS q sc (fun j hj => (E.W01 V).isRw_q837l (E.rC j (by omega)))

theorem EV.W2f (E : EV X M m0 sc H P H') (V : BitVec 64) (q : BitVec 8) :
    Q772.Wrote (HQ X M) (mSq (m0.write64 (usageA sc) V) q sc) (gE m0 sc V q M H P H') := by
  exact fqM_wroteH (fun y hy => (E.W12 V q).isRw_q837l ((E.W01 V).isRw_q837l (E.rM y hy)))
    (fun f hf y hy => (E.W12 V q).isRw_q837l ((E.W01 V).isRw_q837l (E.rF f hf y hy)))
    (fun j hj => (E.W12 V q).isRw_q837l ((E.W01 V).isRw_q837l (E.rC j (by omega)))) E.hP

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R12
/-!
# q812 `nontrivial_free` (Brief S): the context words of `gE m0 …` (values)
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem getD_set_eq {l : List (BitVec 64)} {i j : Nat} (hi : i < l.length) (v : BitVec 64) :
    (l.set i v).getD j 0#64 = if j = i then v else l.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

theorem mQE0_wrote {X : MallocngState} {M : BitVec 64} {m : Memory}
    (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y)) :
    Q772.Wrote (HW X M) m (((mZ' m M).write64 M M).write64 (M + 8#64) M) := by
  have inM : ∀ o, o + 8 ≤ 40 → Q772.InSet (HW X M) (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact Or.inl ⟨_, by omega, rfl⟩
  have rM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hrM _ (by omega)
  have inM0 : Q772.InSet (HW X M) M 8 := fun i hi => Or.inl ⟨i, by omega, rfl⟩
  have rM0 : Q772.RwN m M 8 := fun i hi => hrM i (by omega)
  have e24 : M + 0x10#64 + 8#64 = M + BitVec.ofNat 64 24 := by
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l]
  have WZ : Q772.Wrote (HW X M) m (mZ' m M) := by
    have W1 := wstep (Q772.Wrote.refl _ m) inM0 rM0 0#64
    have W2 := wstep W1 (inM 8 (by omega)) (rM 8 (by omega)) 0#64
    have W3 := wstep W2 (inM 16 (by omega)) (rM 16 (by omega)) 0#64
    have W4 := wstep W3 (inM 24 (by omega)) (rM 24 (by omega)) 0#64
    have W5 := wstep W4 (inM 32 (by omega)) (rM 32 (by omega)) 0#64
    unfold mZ' mZ
    rw [e24]
    exact W5
  have Wa := wstep WZ inM0 rM0 M
  exact wstep Wa (inM 8 (by omega)) (rM 8 (by omega)) M

section
variable {X : MallocngState} {M : BitVec 64} {m0 : Memory} {sc : Nat} {H P H' : BitVec 64}

theorem gE_usage (E : EV X M m0 sc H P H') (V : BitVec 64) (q : BitVec 8) {l : List (BitVec 64)}
    (hl : l.length = 48)
    (hold : ∀ sc', sc' < 48 → U64At m0 (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc')) (l.getD sc' 0#64))
    {sc' : Nat} (hsc' : sc' < 48) :
    U64At (gE m0 sc V q M H P H') (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc'))
      ((l.set sc V).getD sc' 0#64) := by
  have hsc := E.hsc
  rw [getD_set_eq (by omega)]
  have h1 : U64At (m0.write64 (usageA sc) V) (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc'))
      (if sc' = sc then V else l.getD sc' 0#64) := by
    by_cases e : sc' = sc
    · subst e; rw [if_pos rfl]
      exact u64w (fun i hi => by rw [ctx_off]; exact E.rC _ (by omega))
    · rw [if_neg e]
      exact ctx_keep (E.W01 V) (fun i hi => nUS hsc (by simp [leBytes64] at hi; omega)
        (by simp [leBytes64] at hi; omega)) (hold sc' hsc')
  have h2 := ctx_keep (E.W12 V q) (fun i hi => nSQ (by simp [leBytes64] at hi; omega)
    (by simp [leBytes64] at hi; omega)) h1
  exact ctx_keep (E.W2f V q) (fun i hi => nHQ E.hHW (by simp [leBytes64] at hi; omega)
    (by simp [leBytes64] at hi; omega)) h2

theorem gE_seq (E : EV X M m0 sc H P H') (V : BitVec 64) (q : BitVec 8) :
    BytesAt (gE m0 sc V q M H P H') (mallocCtxAddr + 0x390#64) [seqN q] := by
  have h1 := mSq_seq (m := m0.write64 (usageA sc) V) q sc
    (fun j hj => (E.W01 V).isRw_q837l (E.rC j (by omega)))
  rw [c390] at h1 ⊢
  exact ctx_keep (E.W2f V q) (fun i hi => nHQ E.hHW (by simp at hi; omega) (by simp at hi; omega)) h1

theorem gE_us (E : EV X M m0 sc H P H') (V : BitVec 64) (q : BitVec 8) {us : List (BitVec 8)}
    (hold : ∀ i, i < 32 → BytesAt m0 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [us.getD i 0#8])
    {i : Nat} (hi : i < 32) :
    BytesAt (gE m0 sc V q M H P H') (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [usN us q sc i] := by
  have hsc := E.hsc
  have h0 := ctx_keep (E.W01 V) (fun j hj => nUS hsc (by simp at hj; omega) (by simp at hj; omega)) (hold i hi)
  have h1 := mSq_us (m := m0.write64 (usageA sc) V) q sc
    (fun j hj => (E.W01 V).isRw_q837l (E.rC j (by omega))) hi h0
  exact ctx_keep (E.W2f V q) (fun j hj => nHQ E.hHW (by simp at hj; omega) (by simp at hj; omega)) h1

/-- `free_meta_head` after `gE`. -/
theorem gE_head (E : EV X M m0 sc H P H') (V : BitVec 64) (q : BitVec 8)
    (hH : H = X.freeMetaRing.headD 0#64) (hnz : ∀ f ∈ X.freeMetaRing, f ≠ 0#64)
    (hold : U64At m0 (mallocCtxAddr + 0x10#64) (X.freeMetaRing.headD 0#64)) :
    U64At (gE m0 sc V q M H P H') (mallocCtxAddr + 0x10#64) ((X.freeMetaRing ++ [M]).headD 0#64) := by
  have hsc := E.hsc
  have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
  have W01 := E.W01 V
  have W12 := E.W12 V q
  by_cases h0 : H = 0#64
  · have hnil : X.freeMetaRing = [] := by
      cases hf : X.freeMetaRing with
      | nil => rfl
      | cons f l =>
        exfalso; rw [hf] at hH; simp at hH
        exact hnz f (by rw [hf]; exact List.mem_cons_self) (by rw [← hH, h0])
    rw [hnil]
    have hrM2 : ∀ y, y < 40 → IsRw (mSq (m0.write64 (usageA sc) V) q sc) (M + BitVec.ofNat 64 y) :=
      fun y hy => W12.isRw_q837l (W01.isRw_q837l (E.rM y hy))
    have WY := mQE0_wrote (X := X) hrM2
    unfold gE fqM
    rw [if_pos h0]
    unfold mQE
    exact u64w (fun i hi => WY.isRw_q837l (W12.isRw_q837l (W01.isRw_q837l (by rw [e10, ctx_off]; exact E.rC _ (by omega)))))
  · obtain ⟨hPm, hH'm⟩ := E.hP h0
    have hne : X.freeMetaRing ≠ [] := by
      intro hn; rw [hn] at hH; exact h0 hH
    have ehd : (X.freeMetaRing ++ [M]).headD 0#64 = X.freeMetaRing.headD 0#64 := by
      cases hf : X.freeMetaRing with
      | nil => exact absurd hf hne
      | cons f l => rfl
    rw [ehd, e10]
    rw [e10] at hold
    have h1 := ctx_keep W01 (fun i hi => nUS hsc (by simp [leBytes64] at hi; omega)
      (by simp [leBytes64] at hi; omega)) hold
    have h2 := ctx_keep W12 (fun i hi => nSQ (by simp [leBytes64] at hi; omega)
      (by simp [leBytes64] at hi; omega)) h1
    have WN := fqM_wroteN (X := X) (M := M) (m := mSq (m0.write64 (usageA sc) V) q sc)
      (fun y hy => W12.isRw_q837l (W01.isRw_q837l (E.rM y hy))) (fun f hf y hy => W12.isRw_q837l (W01.isRw_q837l (E.rF f hf y hy)))
      h0 hPm hH'm
    exact ctx_keep WN (fun i hi => nHW E.hHW (by simp [leBytes64] at hi; omega)) h2

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R13
/-!
# q812 `nontrivial_free` (Brief S): word preservation lemmas for the free ring

`slot_word_ne`: words of distinct `meta` slots (or disjoint offsets of one slot) are apart.
`keepW`: a `meta` word survives a store to another `meta` word. `keepI`: a heap word survives
stores to image bytes. `keepZ`: a `meta` word of another slot survives `mZ'`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem slot_word_ne {a b : BitVec 64} (ha : MS a) (hb : MS b) {o1 o2 : Nat} (h1 : o1 + 8 ≤ 40)
    (h2 : o2 + 8 ≤ 40) (hd : a ≠ b ∨ o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    a + BitVec.ofNat 64 (o1 + i) ≠ b + BitVec.ofNat 64 (o2 + j) := by
  intro he
  rcases hd with hd | hd
  · exact hd (ms_eq ha hb (by omega) (by omega) he)
  · obtain ⟨B, k, hB, hT, hk, rfl⟩ := ha
    obtain ⟨B', k', hB', hT', hk', rfl⟩ := hb
    have := (slot_eq hB hB' hT hT' hk hk' (by omega) (by omega) he).1
    omega

theorem off0 (x : BitVec 64) : ∀ i, x + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (0 + i) := by simp

theorem off8 (x : BitVec 64) : ∀ i, x + 8#64 + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (8 + i) :=
  fun i => add_ofNat_add_q837l _ _ _

/-- A `meta` word survives a store to another `meta` word. -/
theorem keepW {m : Memory} {x c a b : BitVec 64} (ha : MS a) (hb : MS b) {o1 o2 : Nat}
    (h1 : o1 + 8 ≤ 40) (h2 : o2 + 8 ≤ 40) (hd : a ≠ b ∨ o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1)
    (hx : ∀ i, x + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o1 + i))
    (hc : ∀ j, c + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (o2 + j))
    (hrw : Q772.RwN m c 8) (v : BitVec 64) {w : BitVec 64} (h : U64At m x w) :
    U64At (m.write64 c v) x w :=
  bytesAt_wr (Q772.Wrote.w64_q837l (A := fun z => ∃ j < 8, z = c + BitVec.ofNat 64 j) v
    (fun j hj => ⟨j, hj, rfl⟩) hrw)
    (fun i hi ⟨j, hj, he⟩ => slot_word_ne ha hb h1 h2 hd (i := i) (j := j)
      (by simp [leBytes64] at hi; omega) hj (by rw [← hx, ← hc]; exact he)) h

/-- A heap word survives stores to image bytes. -/
theorem keepI {A : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote A m m') (hA : ∀ a, A a → InImage a)
    {x w : BitVec 64} (hni : ∀ i, i < 8 → ¬ InImage (x + BitVec.ofNat 64 i)) (h : U64At m x w) :
    U64At m' x w :=
  bytesAt_wr W (fun i hi ha => hni i (by simp [leBytes64] at hi; omega) (hA _ ha)) h

/-- An image word survives stores to heap bytes. -/
theorem keepH {A : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote A m m') (hA : ∀ a, A a → ¬ InImage a)
    {x w : BitVec 64} (hi : ∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) (h : U64At m x w) :
    U64At m' x w :=
  bytesAt_wr W (fun i hi' ha => hA _ ha (hi i (by simp [leBytes64] at hi'; omega))) h

theorem mZ'_wroteM {m : Memory} {M : BitVec 64} (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y)) :
    Q772.Wrote (MB M) m (mZ' m M) := by
  have inM : ∀ o, o + 8 ≤ 40 → Q772.InSet (MB M) (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact ⟨_, by omega, rfl⟩
  have rM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hrM _ (by omega)
  have inM0 : Q772.InSet (MB M) M 8 := fun i hi => ⟨i, by omega, rfl⟩
  have rM0 : Q772.RwN m M 8 := fun i hi => hrM i (by omega)
  have e24 : M + 0x10#64 + 8#64 = M + BitVec.ofNat 64 24 := by
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l]
  have W1 := wstep (Q772.Wrote.refl _ m) inM0 rM0 0#64
  have W2 := wstep W1 (inM 8 (by omega)) (rM 8 (by omega)) 0#64
  have W3 := wstep W2 (inM 16 (by omega)) (rM 16 (by omega)) 0#64
  have W4 := wstep W3 (inM 24 (by omega)) (rM 24 (by omega)) 0#64
  have W5 := wstep W4 (inM 32 (by omega)) (rM 32 (by omega)) 0#64
  unfold mZ' mZ
  rw [e24]
  exact W5

/-- A word of another `meta` slot survives `mZ'`. -/
theorem keepZ {m : Memory} {M a x : BitVec 64} (hM : MS M) (ha : MS a) (hne : a ≠ M) {o1 : Nat}
    (h1 : o1 + 8 ≤ 40) (hx : ∀ i, x + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o1 + i))
    (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y)) {w : BitVec 64} (h : U64At m x w) :
    U64At (mZ' m M) x w :=
  bytesAt_wr (mZ'_wroteM hrM) (fun i hi ⟨y, hy, he⟩ => by
    rw [hx] at he
    exact hne (ms_eq ha hM (by simp [leBytes64] at hi; omega) hy he)) h

theorem ringPrev_zero' {F : List (BitVec 64)} (hF : F ≠ []) (d : BitVec 64) :
    ringPrev F 0 = F.getLast?.getD d := by
  unfold ringPrev
  have hl : 0 < F.length := List.length_pos_iff.2 hF
  rw [isEmpty_ne hl]
  simp only [Bool.false_eq_true, if_false]
  rw [show 0 + F.length - 1 = F.length - 1 by omega, Nat.mod_eq_of_lt (by omega),
    List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp [List.getD, List.getElem?_eq_getElem (show F.length - 1 < F.length by omega)]

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R14
/-!
# q812 `nontrivial_free` (Brief S): the free ring after `free_meta`

`fqM_free`: after `fqM m M H P H'` on a memory `m` holding the free ring `F` (with `H` its head,
`P` its tail, `H' = H`), every `meta` of `F ++ [M]` has the links of the ring with `M` appended.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem tW {m m' : Memory} (W : Q772.Wrote (fun _ => True) m m') {c : BitVec 64} (hr : Q772.RwN m c 8)
    (v : BitVec 64) : Q772.Wrote (fun _ => True) m (m'.write64 c v) :=
  wstep W (fun _ _ => trivial) hr v

theorem fqM_free {F : List (BitVec 64)} {M : BitVec 64} {m : Memory} {H P H' : BitVec 64}
    (Q : FQ F M m H P H') (ctxW : ∀ j, j < 8 → InImage (mallocCtxAddr + 0x10#64 + BitVec.ofNat 64 j))
    (hni : ∀ a, (∃ y < 40, a = M + BitVec.ofNat 64 y) ∨ (∃ f ∈ F, ∃ y < 16, a = f + BitVec.ofNat 64 y) →
      ¬ InImage a)
    (hrC : Q772.RwN m (mallocCtxAddr + 0x10#64) 8) :
    ∀ i (h : i < (F ++ [M]).length),
      FreeMetaRep (fqM m M H P H') (F ++ [M]) i ((F ++ [M])[i]'h) := by
  have rwM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact Q.rM _ (by omega)
  have rwM0 : Q772.RwN m M 8 := fun i hi => Q.rM i (by omega)
  have rwM8 : Q772.RwN m (M + 8#64) 8 := rwM 8 (by omega)
  have rwF0 : ∀ f ∈ F, Q772.RwN m f 8 := fun f hf i hi => Q.rF f hf i (by omega)
  have rwF8 : ∀ f ∈ F, Q772.RwN m (f + 8#64) 8 :=
    fun f hf i hi => by rw [off8]; exact Q.rF f hf _ (by omega)
  have WZ : Q772.Wrote (fun _ => True) m (mZ' m M) := (mZ'_wroteM Q.rM).mono_q837l (fun _ _ => trivial)
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  unfold fqM
  by_cases h0 : H = 0#64
  · -- empty free ring
    have hnil : F = [] := by
      cases hf : F with
      | nil => rfl
      | cons f l =>
        exfalso
        have := Q.hH; rw [hf] at this; simp at this
        exact Q.nz f (by rw [hf]; exact List.mem_cons_self) (by rw [← this, h0])
    subst hnil
    simp at hi; subst hi
    rw [if_pos h0]
    unfold mQE
    have W1 := tW WZ rwM0 M
    have W2 := tW W1 rwM8 M
    have hC : Q772.Wrote (fun z => ∃ j < 8, z = mallocCtxAddr + 0x10#64 + BitVec.ofNat 64 j)
        (((mZ' m M).write64 M M).write64 (M + 8#64) M)
        ((((mZ' m M).write64 M M).write64 (M + 8#64) M).write64 (mallocCtxAddr + 0x10#64) M) :=
      Q772.Wrote.w64_q837l M (fun j hj => ⟨j, hj, rfl⟩) (W2.rwN hrC)
    have hCi : ∀ a, (∃ j < 8, a = mallocCtxAddr + 0x10#64 + BitVec.ofNat 64 j) → InImage a := by
      rintro a ⟨j, hj, rfl⟩; exact ctxW j hj
    refine ⟨?_, ?_⟩
    · show U64At _ (([] : List (BitVec 64)) ++ [M])[0] (ringPrev ([] ++ [M]) 0)
      rw [ringPrev_app0]
      simp only [List.nil_append, List.getElem_singleton]
      refine keepI hC hCi (fun j hj => hni _ (Or.inl ⟨j, by omega, rfl⟩)) ?_
      refine keepW Q.mms Q.mms (o1 := 0) (o2 := 8) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
        (off0 M) (off8 M) (W1.rwN rwM8) M ?_
      exact u64w (WZ.rwN rwM0)
    · show U64At _ ((([] : List (BitVec 64)) ++ [M])[0] + 8#64) (ringNext ([] ++ [M]) 0)
      have e := ringNext_appN ([] : List (BitVec 64)) M
      simp only [List.length_nil, List.head?_nil, Option.getD_none] at e
      rw [e]
      simp only [List.nil_append, List.getElem_singleton]
      refine keepI hC hCi (fun j hj => hni _ (Or.inl ⟨8 + j, by omega, (off8 M j)⟩)) ?_
      exact u64w (W1.rwN rwM8)
  · -- non-empty free ring
    rw [if_neg h0]
    have hne : F ≠ [] := by intro hn; rw [hn] at Q; exact h0 Q.hH
    have hn : 0 < F.length := List.length_pos_iff.2 hne
    have hF0 : F[0] = H := by
      rw [Q.hH]; cases F with
      | nil => exact absurd rfl hne
      | cons f l => rfl
    have hFl : F[F.length - 1] = P := by
      rw [Q.hP hne, ringPrev_zero' hne 0#64, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)]
      rfl
    have hHm : H ∈ F := by rw [← hF0]; exact List.getElem_mem _
    have hPm : P ∈ F := by rw [← hFl]; exact List.getElem_mem _
    have hH'm : H' ∈ F := by rw [Q.hH']; exact hHm
    have hMH : M ≠ H := fun e => Q.mF (e ▸ hHm)
    have hMP : M ≠ P := fun e => Q.mF (e ▸ hPm)
    have hMH' : M ≠ H' := fun e => Q.mF (e ▸ hH'm)
    unfold mQN mQ6 mQ4
    have W1 := tW WZ rwM8 H
    have W2 := tW W1 rwM0 P
    have W3 := tW W2 (rwF8 P hPm) M
    have msH' := Q.fms H' hH'm
    have msP := Q.fms P hPm
    by_cases hiN : i = F.length
    · -- the new meta M
      subst hiN
      have eM : (F ++ [M])[F.length] = M := by simp
      refine ⟨?_, ?_⟩
      · rw [eM, ringPrev_appN, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp only [Option.getD_some]
        rw [hFl]
        refine keepW Q.mms msH' (o1 := 0) (o2 := 0) (by omega) (by omega) (Or.inl hMH')
          (off0 M) (off0 H') (W3.rwN (rwF0 H' hH'm)) M ?_
        refine keepW Q.mms msP (o1 := 0) (o2 := 8) (by omega) (by omega) (Or.inl hMP)
          (off0 M) (off8 P) (W2.rwN (rwF8 P hPm)) M ?_
        exact u64w (W1.rwN rwM0)
      · rw [eM, ringNext_appN]
        have : F.head?.getD M = H := by
          cases F with
          | nil => exact absurd rfl hne
          | cons f l => simpa using hF0
        rw [this]
        refine keepW Q.mms msH' (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inl hMH')
          (off8 M) (off0 H') (W3.rwN (rwF0 H' hH'm)) M ?_
        refine keepW Q.mms msP (o1 := 8) (o2 := 8) (by omega) (by omega) (Or.inl hMP)
          (off8 M) (off8 P) (W2.rwN (rwF8 P hPm)) M ?_
        refine keepW Q.mms Q.mms (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
          (off8 M) (off0 M) (W1.rwN rwM0) P ?_
        exact u64w (WZ.rwN rwM8)
    · -- an old free meta
      have hi' : i < F.length := by omega
      have eF : (F ++ [M])[i] = F[i] := List.getElem_append_left hi'
      rw [eF]
      have hfm : F[i] ∈ F := List.getElem_mem _
      have msf := Q.fms _ hfm
      have hfM : F[i] ≠ M := fun e => Q.mF (e ▸ hfm)
      obtain ⟨o1, o2⟩ := Q.hold i hi'
      have rwZ : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y) := Q.rM
      refine ⟨?_, ?_⟩
      · by_cases hi0 : i = 0
        · subst hi0
          rw [ringPrev_app0]
          have e : F[0] = H' := by rw [Q.hH']; exact hF0
          rw [e]
          exact u64w (W3.rwN (rwF0 H' hH'm))
        · rw [ringPrev_app _ _ (by omega) hi']
          have hfH' : F[i] ≠ H' := by
            rw [Q.hH', ← hF0]; intro e; exact hi0 (nodup_idx Q.nd hi' hn e)
          refine keepW msf msH' (o1 := 0) (o2 := 0) (by omega) (by omega) (Or.inl hfH')
            (off0 _) (off0 H') (W3.rwN (rwF0 H' hH'm)) M ?_
          refine keepW msf msP (o1 := 0) (o2 := 8) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
            (off0 _) (off8 P) (W2.rwN (rwF8 P hPm)) M ?_
          refine keepW msf Q.mms (o1 := 0) (o2 := 0) (by omega) (by omega) (Or.inl hfM)
            (off0 _) (off0 M) (W1.rwN rwM0) P ?_
          refine keepW msf Q.mms (o1 := 0) (o2 := 8) (by omega) (by omega) (Or.inl hfM)
            (off0 _) (off8 M) (WZ.rwN rwM8) H ?_
          exact keepZ Q.mms msf hfM (o1 := 0) (by omega) (off0 _) rwZ o1
      · by_cases hiL : i = F.length - 1
        · subst hiL
          rw [ringNext_appL _ _ hn]
          rw [hFl]
          refine keepW msP msH' (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
            (off8 P) (off0 H') (W3.rwN (rwF0 H' hH'm)) M ?_
          exact u64w (W2.rwN (rwF8 P hPm))
        · rw [ringNext_app _ _ (by omega)]
          have hfP : F[i] ≠ P := by
            rw [← hFl]; intro e; exact hiL (nodup_idx Q.nd hi' (by omega) e)
          refine keepW msf msH' (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
            (off8 _) (off0 H') (W3.rwN (rwF0 H' hH'm)) M ?_
          refine keepW msf msP (o1 := 8) (o2 := 8) (by omega) (by omega) (Or.inl hfP)
            (off8 _) (off8 P) (W2.rwN (rwF8 P hPm)) M ?_
          refine keepW msf Q.mms (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inl hfM)
            (off8 _) (off0 M) (W1.rwN rwM0) P ?_
          refine keepW msf Q.mms (o1 := 8) (o2 := 8) (by omega) (by omega) (Or.inl hfM)
            (off8 _) (off8 M) (WZ.rwN rwM8) H ?_
          exact keepZ Q.mms msf hfM (o1 := 8) (by omega) (off8 _) rwZ o2

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R15
/-!
# q812 `nontrivial_free` (Brief S): the free ring in `gE m0 …`

`gE_free`: the new free ring `fmr ++ [M]` is represented in the post memory `gE m0 sc V q M H P H'`
(`H` the old head, `P` the old tail, `H' = H`), from the entry facts `EV` and the old ring's
FreeMetaRep at entry.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem us_img {sc : Nat} (hsc : sc < 48) {a : BitVec 64} (h : US sc a) : InImage a := by
  obtain ⟨i, hi, rfl⟩ := h
  rw [usageA, ctx_off]; exact heapStatic_image (ctx_hs _ (by omega))

theorem sq_img {a : BitVec 64} (h : SQ a) : InImage a := by
  obtain ⟨j, hj, rfl⟩ := h
  exact heapStatic_image (ctx_hs _ (by omega))

section
variable {X : MallocngState} {M : BitVec 64} {m0 : Memory} {sc : Nat} {H P H' : BitVec 64}

/-- A heap word (not image) survives the usage and seq stores. -/
theorem EV.keep2 (E : EV X M m0 sc H P H') (V : BitVec 64) (q : BitVec 8) {x w : BitVec 64}
    (hni : ∀ i, i < 8 → ¬ InImage (x + BitVec.ofNat 64 i)) (h : U64At m0 x w) :
    U64At (mSq (m0.write64 (usageA sc) V) q sc) x w :=
  keepI (E.W12 V q) (fun _ => sq_img) hni (keepI (E.W01 V) (fun _ => us_img E.hsc) hni h)

theorem gE_free (E : EV X M m0 sc H P H') (V : BitVec 64) (q : BitVec 8)
    (hFms : ∀ f ∈ X.freeMetaRing, MS f) (hMs : MS M) (hMF : M ∉ X.freeMetaRing)
    (hnd : X.freeMetaRing.Nodup) (hnz : ∀ f ∈ X.freeMetaRing, f ≠ 0#64)
    (hold : ∀ i (h : i < X.freeMetaRing.length), FreeMetaRep m0 X.freeMetaRing i (X.freeMetaRing[i]'h))
    (hH : H = X.freeMetaRing.headD 0#64) (hP : X.freeMetaRing ≠ [] → P = ringPrev X.freeMetaRing 0)
    (hH' : H' = H) :
    ∀ i (h : i < (X.freeMetaRing ++ [M]).length),
      FreeMetaRep (gE m0 sc V q M H P H') (X.freeMetaRing ++ [M]) i ((X.freeMetaRing ++ [M])[i]'h) := by
  have hsc := E.hsc
  have W01 := E.W01 V
  have W12 := E.W12 V q
  have hF0 : ∀ f ∈ X.freeMetaRing, ∀ i, i < 8 → ¬ InImage (f + BitVec.ofNat 64 i) :=
    fun f hf i hi => E.hHW _ (Or.inr ⟨f, hf, i, by omega, rfl⟩)
  have hF8 : ∀ f ∈ X.freeMetaRing, ∀ i, i < 8 → ¬ InImage (f + 8#64 + BitVec.ofNat 64 i) :=
    fun f hf i hi => by rw [off8]; exact E.hHW _ (Or.inr ⟨f, hf, 8 + i, by omega, rfl⟩)
  have Q : FQ X.freeMetaRing M (mSq (m0.write64 (usageA sc) V) q sc) H P H' :=
    { fms := hFms, mms := hMs, mF := hMF, nd := hnd, nz := hnz
      hold := fun i h => by
        have hm : X.freeMetaRing[i] ∈ X.freeMetaRing := List.getElem_mem _
        obtain ⟨h1, h2⟩ := hold i h
        exact ⟨E.keep2 V q (hF0 _ hm) h1, E.keep2 V q (hF8 _ hm) h2⟩
      hH := hH, hP := hP, hH' := hH'
      rM := fun y hy => W12.isRw_q837l (W01.isRw_q837l (E.rM y hy))
      rF := fun f hf y hy => W12.isRw_q837l (W01.isRw_q837l (E.rF f hf y hy)) }
  exact fqM_free Q (fun j hj => heapStatic_image (by rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, ctx_off]; exact ctx_hs _ (by omega)))
    (fun a ha => E.hHW a ha)
    (fun j hj => W12.isRw_q837l (W01.isRw_q837l (by rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, ctx_off]; exact E.rC _ (by omega))))

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R16
/-!
# q812 `nontrivial_free` (Brief S): the post clauses for a group on no ring

`NC.evW`: the entry facts `EV` on any memory the frame stores led to. `NC.postOB`: TailH.hPost's
conjunction for the store chain `gE` over the prologue's frame (`next = 0` / `sc > 47`, given
the usage value `Vv`), with the post state `postE` (group erased, meta appended to the free ring,
usage entry replaced, seq / unmap_seq advanced).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem si_fnd {st : MallocngState} (hsi : StateInv st) : st.freeMetaRing.Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_fnm {st : MallocngState} (hsi : StateInv st) :
    ∀ m ∈ st.freeMetaRing, m ∉ st.groups.map GroupDesc.metaAddr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem head_last_mem {F : List (BitVec 64)} (h : F.headD 0#64 ≠ 0#64) :
    ringPrev F 0 ∈ F ∧ F.headD 0#64 ∈ F := by
  cases F with
  | nil => exact absurd rfl h
  | cons f l =>
    refine ⟨?_, List.mem_cons_self⟩
    rw [ringPrev_zero' (List.cons_ne_nil f l) 0#64, List.getLast?_eq_getLast (List.cons_ne_nil f l)]
    exact List.getLast_mem _

theorem VD.eF (V : VD p.st p.gPos p.idx g h3 req off) :
    (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]

theorem NC.evW (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {m0 : Memory}
    (hW : Q772.Wrote (Win (s false).sp 0x20) (s b).mem m0) (hsc : g.sc < 48) :
    EV (withUserSlot p.st p.gPos p.idx req off) g.metaAddr m0 g.sc (p.st.freeMetaRing.headD 0#64)
      (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64) where
  hsc := hsc
  rC := fun j hj => hW.isRw_q837l (c.ewA V b (Or.inr ⟨j, hj, rfl⟩)).2.1
  rM := fun y hy => hW.isRw_q837l (c.ewA V b (Or.inl (Or.inl ⟨y, hy, rfl⟩))).2.1
  rF := fun f hf y hy => hW.isRw_q837l (c.ewA V b (Or.inl (Or.inr ⟨f, hf, y, hy, rfl⟩))).2.1
  hP := fun h => by rw [V.eF]; exact head_last_mem h
  hHW := fun a ha => hw_img V.hsi (c.msepW V) ⟨V.gW, V.wmem, rfl⟩ ha

/-- The facts on the free ring `gE_free` needs, from `StateInv`. -/
theorem VD.fq (V : VD p.st p.gPos p.idx g h3 req off) :
    (∀ f ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing, MS f) ∧ MS g.metaAddr ∧
    g.metaAddr ∉ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing ∧
    (withUserSlot p.st p.gPos p.idx req off).freeMetaRing.Nodup ∧
    (∀ f ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing, f ≠ 0#64) := by
  refine ⟨fun f hf => freeForm V.hsi hf, by have := metaForm V.hsi V.wmem; exact this,
    fun hm => si_fnm V.hsi _ hm (List.mem_map.2 ⟨V.gW, V.wmem, rfl⟩), si_fnd V.hsi,
    fun f hf => (si_freeMeta V.hsi f hf).1⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R17
/-!
# q812 `nontrivial_free` (Brief S): `NC.postOB`, TailH.hPost for a group on no ring
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- `MRep` of the post state on the entry memory with the store chain applied (no frame). -/
theorem NC.mrep1 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    (hoff : V.gW.sc ≥ 48 ∨
      ∀ (hsc : V.gW.sc < (withUserSlot p.st p.gPos p.idx req off).activeRings.length),
        V.gW.groupId ∉ (withUserSlot p.st p.gPos p.idx req off).activeRings[V.gW.sc]'hsc)
    (hsc : g.sc < 48) (Vv : BitVec 64) (u1 : State)
    (hu1 : u1.mem = gE (s b).mem g.sc Vv p.st.seq g.metaAddr (p.st.freeMetaRing.headD 0#64)
      (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64))
    (hos : u1.os = (s b).os) :
    Q772.Wrote (EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr) (s b).mem u1.mem ∧
    MRep u1 (postE p.st p.gPos p.idx req off g.metaAddr (p.st.usageByClass.set g.sc Vv)
      (seqN p.st.seq) (usL p.st.unmapSeq p.st.seq g.sc)) := by
  have E := c.evW V b (Q772.Wrote.refl _ _) hsc
  have R : ERw (withUserSlot p.st p.gPos p.idx req off) g.metaAddr (s b).mem g.sc :=
    ⟨E.hsc, E.rC, E.rM, E.rF⟩
  have W1 := gE_wrote R Vv p.st.seq E.hP
  rw [← hu1] at W1
  refine ⟨W1, ?_⟩
  have hrep := (c.mb b).1
  have hctx := hrep.1
  have hl : p.st.usageByClass.length = 48 := by
    have := V.hsi.2.2.1; rw [V.w] at this; exact this
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  have hfree := gE_free E Vv p.st.seq Fms Mms MF Fnd Fnz
    (by rw [V.eF]; exact hrep.2.2.1) (by rw [V.eF]) (by rw [V.eF]; intro _; rfl) rfl
  rw [V.eF] at hfree
  refine V.mrepE (c.msepW V) (V.offR hoff) hrep W1 ?_ ?_ ?_ ?_ ?_ (by rw [hos]) (by rw [hos])
  · rw [hu1]
    have := gE_head E Vv p.st.seq (by rw [V.eF]) Fnz (by rw [V.eF]; exact hctx.2.2.2.1)
    rw [V.eF] at this; exact this
  · intro sc' hsc'
    rw [hu1]
    exact gE_usage E Vv p.st.seq hl hctx.2.2.2.2.2.2.2.2.2.2.2.2.1 hsc'
  · intro i hi
    rw [hu1, usL_get _ _ _ hi]
    exact gE_us E Vv p.st.seq hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hi
  · rw [hu1]; exact gE_seq E Vv p.st.seq
  · intro i hi; rw [hu1]; exact hfree i hi

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R18
/-!
# q812 `nontrivial_free` (Brief S): `NC.postOB`, TailH.hPost for a group on no ring

The store chain `gE` over the prologue's frame memory `nM`: the post clauses at the chain on the
entry memory (`NC.mrep1`, `postEp`), then the frame on top (`HeapFrame`, `mbody_frame`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem NC.postOB (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (hoff : V.gW.sc ≥ 48 ∨
      ∀ (hsc : V.gW.sc < (withUserSlot p.st p.gPos p.idx req off).activeRings.length),
        V.gW.groupId ∉ (withUserSlot p.st p.gPos p.idx req off).activeRings[V.gW.sc]'hsc)
    (hsc : g.sc < 48) (Vv : BitVec 64) {len : BitVec 64} (hlen : len.toNat = g.mapPages * 4096)
    (u : State)
    (hu : u.mem = gE (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.sc Vv p.st.seq g.metaAddr
      (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64))
    (hos : u.os = (s b).os) (htp : u.tpidrEl0 = (s b).tpidrEl0) :
    let st' := postE p.st p.gPos p.idx req off g.metaAddr (p.st.usageByClass.set g.sc Vv)
      (seqN p.st.seq) (usL p.st.unmapSeq p.st.seq g.sc)
    StateInv st' ∧ AvailNotLazy u st' ∧ MExtraInv st' ∧ NoEmptyTrimmed st' ∧
      MBody env p.L st' p.rs p.fl u ∧ FreedMap env p.L p.st st' p.rs g.groupAddr len := by
  intro st'
  let m1 := gE (s b).mem g.sc Vv p.st.seq g.metaAddr (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64)
  let u1 : State := { s b with mem := m1 }
  obtain ⟨W1, hrep1⟩ := c.mrep1 V b hoff hsc Vv u1 rfl rfl
  have hl : p.st.usageByClass.length = 48 := by
    have := V.hsi.2.2.1; rw [V.w] at this; exact this
  have hpv1 : ∀ a, u1.mem.perm a = (s b).mem.perm a ∧ u1.mem.vmMeta a = (s b).mem.vmMeta a :=
    fun a => ⟨W1.perm a, W1.vm a⟩
  have himg1 : ∀ a, InImage a → ¬ HeapStatic a → u1.mem.read8 a = (s b).mem.read8 a := by
    intro a ha hn
    refine W1.rd a (fun hw => ?_)
    rcases hw with hh | ⟨j, hj, rfl⟩
    · exact hw_img V.hsi (c.msepW V) ⟨V.gW, V.wmem, rfl⟩ hh ha
    · exact hn (ctx_hs _ (by omega))
  have P1 := postEp c V b hmp hfull hoff (by rw [List.length_set]; exact hl) (usL_len _ _ _) hrep1
    hpv1 himg1 hlen
  -- the frame on top
  have WF := c.frw V b
  have EF := c.evW V b WF hsc
  have W2 := gE_wrote (⟨EF.hsc, EF.rC, EF.rM, EF.rF⟩ : ERw _ _ _ _) Vv p.st.seq EF.hP
  rw [← hu] at W2
  have hF : HeapFrame env p.L u1 u := by
    refine ⟨fun a => ?_, fun a hl ho _ => ?_, by rw [hos], by rw [hos],
      by show u.os.physMemAvail = (s b).os.physMemAvail; rw [hos], htp⟩
    · exact ⟨((W2.perm a).trans (WF.perm a)).trans (W1.perm a).symm,
        ((W2.vm a).trans (WF.vm a)).trans (W1.vm a).symm⟩
    · rw [hu]
      exact gE_congr (WF.rd a (fun hw => ho ((c.win V).2 b a hw).2.2.2)) _ _ _ _ _ _ _
  have hB := mbody_frame P1.1 P1.2.2.2.2.1 hF
  exact ⟨P1.1, Q812X4.availNotLazy_pv P1.2.1 hF.1, P1.2.2.1, P1.2.2.2.1, hB, P1.2.2.2.2.2⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R19
/-!
# q812 `nontrivial_free` (Brief S): TailH's read fields before `free_meta` (group on no ring)

On `m b = (nM (s b) B).write64 (usage[sc]) Vv` and `mSq (m b) q sc`: the flags word, the seq byte,
the unmap_seq bytes, the group pointer and the read-write `meta` words.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem e24M (M : BitVec 64) : M + 0x10#64 + 8#64 = M + BitVec.ofNat 64 24 := by
  rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l]

section
variable {X : MallocngState} {M : BitVec 64} {m0 : Memory} {sc : Nat} {H P H' : BitVec 64}

theorem EV.keep1 (E : EV X M m0 sc H P H') (V : BitVec 64) {x w : BitVec 64}
    (hni : ∀ i, i < 8 → ¬ InImage (x + BitVec.ofNat 64 i)) (h : U64At m0 x w) :
    U64At (m0.write64 (usageA sc) V) x w :=
  keepI (E.W01 V) (fun _ => us_img E.hsc) hni h

theorem EV.niM (E : EV X M m0 sc H P H') (o : Nat) (ho : o + 8 ≤ 40) :
    ∀ i, i < 8 → ¬ InImage (M + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
  fun i hi => by rw [add_ofNat_add_q837l]; exact E.hHW _ (Or.inl ⟨_, by omega, rfl⟩)

theorem EV.rw2 (E : EV X M m0 sc H P H') (V : BitVec 64) (q : BitVec 8) {a : BitVec 64}
    (h : IsRw m0 a) : IsRw (mSq (m0.write64 (usageA sc) V) q sc) a :=
  (E.W12 V q).isRw_q837l ((E.W01 V).isRw_q837l h)

theorem EV.rwM2 (E : EV X M m0 sc H P H') (V : BitVec 64) (q : BitVec 8) (o : Nat) (ho : o + 8 ≤ 40) :
    Q772.RwN (mSq (m0.write64 (usageA sc) V) q sc) (M + BitVec.ofNat 64 o) 8 :=
  fun i hi => by rw [add_ofNat_add_q837l]; exact E.rw2 V q (E.rM _ (by omega))

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The read fields of TailH up to `mSq`. -/
theorem NC.tailR1 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (hsc : g.sc < 48)
    (Vv : BitVec 64) (b : Bool) :
    let m1 := (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vv
    ((m1.read64 (g.metaAddr + 32#64) = Q812C.zF g ∧ m1.canRead (g.metaAddr + 32#64) 8 = true) ∧
    BytesAt m1 (mallocCtxAddr + 0x390#64) [p.st.seq] ∧
    (∀ j, j < 32 → IsRw m1 (mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 j)) ∧
    (7 ≤ g.sc → g.sc ≤ 38 → Q772.RwN m1 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7))) 1)) ∧
    ((mSq m1 p.st.seq g.sc).read64 (g.metaAddr + 0x20#64) = Q812C.zF g ∧
      (mSq m1 p.st.seq g.sc).canRead (g.metaAddr + 0x20#64) 8 = true) ∧
    ((mSq m1 p.st.seq g.sc).read64 (g.metaAddr + 0x10#64) = g.groupAddr ∧
      (mSq m1 p.st.seq g.sc).canRead (g.metaAddr + 0x10#64) 8 = true) ∧
    Q772.RwN (mSq m1 p.st.seq g.sc) g.metaAddr 8 ∧
    Q772.RwN (mSq m1 p.st.seq g.sc) (g.metaAddr + 8#64) 8 ∧
    Q772.RwN (mSq m1 p.st.seq g.sc) (g.metaAddr + 0x10#64) 8 ∧
    Q772.RwN (mSq m1 p.st.seq g.sc) (g.metaAddr + 0x10#64 + 8#64) 8 ∧
    Q772.RwN (mSq m1 p.st.seq g.sc) (g.metaAddr + 0x20#64) 8 := by
  intro m1
  have WF := c.frw V b
  have E := c.evW V b WF hsc
  have hz := E.keep1 Vv (E.niM 32 (by omega)) (c.meta V b).1
  have hrep := (c.mb b).1
  -- seq byte through the frame
  have hseq0 : BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + 0x390#64)
      [p.st.seq] :=
    bytesAt_wr WF (fun i hi => by
      simp at hi; subst hi; rw [BitVec.add_zero]
      exact c.ewWin V b (Or.inr ⟨0x390, Or.inr (Or.inr rfl), rfl⟩)) hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hseq1 : BytesAt m1 (mallocCtxAddr + 0x390#64) [p.st.seq] := by
    rw [c390] at hseq0 ⊢
    exact ctx_keep (E.W01 Vv) (fun i hi => nUS hsc (by simp at hi; omega) (by simp at hi; omega)) hseq0
  -- the group pointer through the frame
  have hgr := hrep.2.2.2.1 g V.mem
  have hg0 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 16#64) g.groupAddr :=
    bytesAt_wr WF (fun i hi => c.metaWin' V 16 (n := 8) (by omega) i (by simpa [leBytes64] using hi))
      hgr.2.2.1
  have hg2 := E.keep2 Vv p.st.seq (E.niM 16 (by omega)) hg0
  refine ⟨⟨Q812C.u64_read hz, hseq1, fun j hj => ?_, fun _ _ i hi => ?_⟩,
    Q812C.u64_read (keepI (E.W12 Vv p.st.seq) (fun _ => sq_img) (E.niM 32 (by omega)) hz),
    Q812C.u64_read hg2,
    fun i hi => E.rw2 Vv p.st.seq (E.rM i (by omega)),
    E.rwM2 Vv p.st.seq 8 (by omega), E.rwM2 Vv p.st.seq 16 (by omega), ?_,
    E.rwM2 Vv p.st.seq 32 (by omega)⟩
  · rw [c350]; exact (E.W01 Vv).isRw_q837l (E.rC _ (by omega))
  · rw [add_ofNat_add_q837l]; exact (E.W01 Vv).isRw_q837l (E.rC _ (by omega))
  · rw [e24M]; exact E.rwM2 Vv p.st.seq 24 (by omega)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R20
/-!
# q812 `nontrivial_free` (Brief S): TailH's read fields in `free_meta` (group on no ring)

`free_meta_head`, the old head's `prev` (the tail), `m->next` after the stores, and the
read-write words, on `mSq (m b) q sc` and the `queue` stages after it.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem mZ_wroteM {m : Memory} {M : BitVec 64} (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y)) :
    Q772.Wrote (MB M) m (mZ m M) := by
  have inM : ∀ o, o + 8 ≤ 40 → Q772.InSet (MB M) (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact ⟨_, by omega, rfl⟩
  have rM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hrM _ (by omega)
  have inM0 : Q772.InSet (MB M) M 8 := fun i hi => ⟨i, by omega, rfl⟩
  have rM0 : Q772.RwN m M 8 := fun i hi => hrM i (by omega)
  have W1 := wstep (Q772.Wrote.refl _ m) inM0 rM0 0#64
  have W2 := wstep W1 (inM 8 (by omega)) (rM 8 (by omega)) 0#64
  have W3 := wstep W2 (inM 16 (by omega)) (rM 16 (by omega)) 0#64
  have W4 := wstep W3 (inM 24 (by omega)) (rM 24 (by omega)) 0#64
  unfold mZ
  rw [e24M]
  exact W4

theorem getElem0_headD {F : List (BitVec 64)} (h : 0 < F.length) : F[0] = F.headD 0#64 := by
  cases F with
  | nil => simp at h
  | cons f l => rfl

theorem headD_ne_nil {F : List (BitVec 64)} (h : F.headD 0#64 ≠ 0#64) : 0 < F.length := by
  cases F with
  | nil => exact absurd rfl h
  | cons f l => simp

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem NC.tailR2 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (hsc : g.sc < 48)
    (Vv : BitVec 64) (b : Bool) :
    let m2 := mSq ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vv)
      p.st.seq g.sc
    let H := p.st.freeMetaRing.headD 0#64
    let P := ringPrev p.st.freeMetaRing 0
    ((mZ m2 g.metaAddr).read64 (mallocCtxAddr + 0x10#64) = H ∧
      (mZ m2 g.metaAddr).canRead (mallocCtxAddr + 0x10#64) 8 = true) ∧
    (H = 0#64 → Q772.RwN m2 (mallocCtxAddr + 0x10#64) 8) ∧
    (H ≠ 0#64 → (mQ4 m2 g.metaAddr H).read64 H = P ∧ (mQ4 m2 g.metaAddr H).canRead H 8 = true) ∧
    (H ≠ 0#64 → Q772.RwN m2 (P + 8#64) 8) ∧
    (H ≠ 0#64 → (mQ6 m2 g.metaAddr H P).read64 (g.metaAddr + 8#64) = H ∧
      (mQ6 m2 g.metaAddr H P).canRead (g.metaAddr + 8#64) 8 = true) ∧
    (H ≠ 0#64 → Q772.RwN m2 H 8) := by
  intro m2 H P
  have WF := c.frw V b
  have E := c.evW V b WF hsc
  have hrep := (c.mb b).1
  have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
  have rM2 : ∀ y, y < 40 → IsRw m2 (g.metaAddr + BitVec.ofNat 64 y) :=
    fun y hy => E.rw2 Vv p.st.seq (E.rM y hy)
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  -- free_meta_head
  have hh0 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + BitVec.ofNat 64 0x10) H := by
    have := hrep.1.2.2.2.1
    rw [e10] at this
    exact bytesAt_wr WF (fun i hi => c.ewWin V b (Or.inr ⟨0x10 + i, Or.inl ⟨by omega, by simp [leBytes64] at hi; omega⟩,
      ctx_off _ _⟩)) this
  have hh1 := ctx_keep (E.W01 Vv) (fun i hi => nUS hsc (by simp [leBytes64] at hi; omega)
    (by simp [leBytes64] at hi; omega)) hh0
  have hh2 := ctx_keep (E.W12 Vv p.st.seq) (fun i hi => nSQ (by simp [leBytes64] at hi; omega)
    (by simp [leBytes64] at hi; omega)) hh1
  have hh3 : U64At (mZ m2 g.metaAddr) (mallocCtxAddr + BitVec.ofNat 64 0x10) H :=
    keepH (mZ_wroteM rM2) (fun a ⟨y, hy, he⟩ => E.hHW a (Or.inl ⟨y, hy, he⟩))
      (fun i hi => by rw [ctx_off]; exact heapStatic_image (ctx_hs _ (by omega))) hh2
  refine ⟨by rw [e10]; exact Q812C.u64_read hh3, fun _ i hi => by
      rw [e10, ctx_off]; exact E.rw2 Vv p.st.seq (E.rC _ (by omega)), ?_⟩
  -- the non-empty ring
  have WZ : Q772.Wrote (fun _ => True) m2 (mZ' m2 g.metaAddr) := (mZ'_wroteM rM2).mono_q837l (fun _ _ => trivial)
  have rwM0 : Q772.RwN m2 g.metaAddr 8 := fun i hi => rM2 i (by omega)
  have rwM8 : Q772.RwN m2 (g.metaAddr + 8#64) 8 := E.rwM2 Vv p.st.seq 8 (by omega)
  have hF : ∀ hH : H ≠ 0#64, P ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing ∧
      H ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := fun hH => E.hP hH
  have rwP8 : H ≠ 0#64 → Q772.RwN m2 (P + 8#64) 8 := fun hH i hi => by
    rw [off8]; exact E.rw2 Vv p.st.seq (E.rF P (hF hH).1 _ (by omega))
  refine ⟨fun hH => ?_, rwP8, fun hH => ?_, fun hH i hi => E.rw2 Vv p.st.seq (E.rF H (hF hH).2 i (by omega))⟩
  · have hl := headD_ne_nil hH
    have hw0 := (hrep.2.2.1 0 hl).1
    rw [getElem0_headD hl] at hw0
    have hHX := (hF hH).2
    have hni : ∀ i, i < 8 → ¬ InImage (H + BitVec.ofNat 64 i) :=
      fun i hi => E.hHW _ (Or.inr ⟨H, hHX, i, by omega, rfl⟩)
    have hw1 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) H P :=
      bytesAt_wr WF (fun i hi => c.ewWin V b (Or.inl (Or.inr ⟨H, hHX, i, by simp [leBytes64] at hi; omega, rfl⟩))) hw0
    have hw2 := E.keep2 Vv p.st.seq hni hw1
    have hHM : H ≠ g.metaAddr := fun e => MF (e ▸ hHX)
    have hw3 := keepZ Mms (Fms H hHX) hHM (o1 := 0) (by omega) (off0 H) rM2 hw2
    exact Q812C.u64_read (keepW (Fms H hHX) Mms (o1 := 0) (o2 := 8) (by omega) (by omega) (Or.inl hHM)
      (off0 H) (off8 _) (WZ.rwN rwM8) H hw3)
  · have hPX := (hF hH).1
    have hMP : g.metaAddr ≠ P := fun e => MF (e ▸ hPX)
    have W1 := tW WZ rwM8 H
    have W2 := tW W1 rwM0 P
    have h1 : U64At (mQ4 m2 g.metaAddr H) (g.metaAddr + 8#64) H := u64w (WZ.rwN rwM8)
    have h2 := keepW Mms Mms (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
      (off8 _) (off0 _) (W1.rwN rwM0) P h1
    exact Q812C.u64_read (keepW Mms (Fms P hPX) (o1 := 8) (o2 := 8) (by omega) (by omega) (Or.inl hMP)
      (off8 _) (off8 P) (W2.rwN (rwP8 hH)) g.metaAddr h2)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R21
/-!
# q812 `nontrivial_free` (Brief S): `NC.tailOB`, the whole TailH for a group on no ring

The frame words after the store chain, the written set (frame window ∨ `EW`), low-equivalence,
and the post clauses (`NC.postOB`), with the read fields of `NC.tailR1`/`NC.tailR2`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The frame's words survive stores off the window. -/
theorem NC.frRdA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    {A : BitVec 64 → Prop} (hA : ∀ a, A a → ¬ Win (s false).sp 0x20 a) {m' : Memory}
    (hW : Q772.Wrote A (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) m') :
    m'.read64 ((s false).sp + 0xffffffffffffffe0#64) = (s b).regs.read 29 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) = (s b).regs.read 30 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) = (s b).regs.read 19 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) = (s b).regs.read 20 := by
  have hP : ∀ a, Win (s false).sp 0x20 a →
      m'.read8 a = (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).read8 a :=
    fun a hw => hW.rd a (fun h => hA a h hw)
  have h32 := (c.win V).1
  have R := nM_rd (s b) ((s false).sp + 0xffffffffffffffe0#64)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => by
      have := win32_set h32 0 (by omega) i hi; rwa [BitVec.add_zero] at this)]
    exact R.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => win32_set h32 8 (by omega) i hi)]
    exact R.2.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => win32_set h32 16 (by omega) i hi)]
    exact R.2.2.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => by
      have := win32_set h32 24 (by omega) i hi; rwa [← add_ofNat_add_q837l _ 16 8] at this)]
    exact R.2.2.2

/-- TailH for the `next = 0` join (own mapping, `sc < 48`, group on no ring). -/
theorem NC.tailOB (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (hoff : V.gW.sc ≥ 48 ∨
      ∀ (hsc : V.gW.sc < (withUserSlot p.st p.gPos p.idx req off).activeRings.length),
        V.gW.groupId ∉ (withUserSlot p.st p.gPos p.idx req off).activeRings[V.gW.sc]'hsc)
    (hsc : g.sc < 48) (Vv : BitVec 64) :
    ∃ w A, TailH env p s (fun b => (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64
      (usageA g.sc) Vv) g g.metaAddr p.st.seq (p.st.freeMetaRing.headD 0#64)
      (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64) w A := by
  obtain ⟨_, _, _, _, _, hli, _, hfr, hsc9, _, _, hmpw, _⟩ := V.vs.wf
  have hli' : g.lastIdx < 32 := hli
  have hfr' : g.freeable = true := hfr
  have hsc' : g.sc < 64 := by omega
  have hmp40 : g.mapPages < 2 ^ 40 := by
    have h : g.groupAddr.toNat + g.mapPages * 4096 ≤ PURE_USER_VA_LIMIT := (hmpw hmp).2.2.2.2
    unfold PURE_USER_VA_LIMIT at h
    omega
  have W2 : ∀ b, Q772.Wrote (EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      (gE (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.sc Vv p.st.seq g.metaAddr
        (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64)) :=
    fun b => by
      have EF := c.evW V b (c.frw V b) hsc
      exact gE_wrote (⟨EF.hsc, EF.rC, EF.rM, EF.rF⟩ : ERw _ _ _ _) Vv p.st.seq EF.hP
  have FR := fun b => c.frRdA V b (fun a h => c.ewWin V b h) (W2 b)
  refine ⟨⟨postE p.st p.gPos p.idx req off g.metaAddr (p.st.usageByClass.set g.sc Vv)
      (seqN p.st.seq) (usL p.st.unmapSeq p.st.seq g.sc), p.rs, p.gPos, p.idx⟩,
    fun b a => Win (s false).sp 0x20 a ∨ EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a,
    { h32 := (c.win V).1, hli := hli', hsc := hsc', hfr := hfr', hmp := hmp, hmp40 := hmp40,
      hF := fun b => (c.tailR1 V hsc Vv b).1.1
      hq := fun b => (c.tailR1 V hsc Vv b).1.2.1
      hus := fun _ b j hj => (c.tailR1 V hsc Vv b).1.2.2.1 j hj
      hrec := fun h1 h2 b => (c.tailR1 V hsc Vv b).1.2.2.2 h1 h2
      hF2 := fun b => (c.tailR1 V hsc Vv b).2.1
      hG := fun b => (c.tailR1 V hsc Vv b).2.2.1
      r0 := fun b => (c.tailR1 V hsc Vv b).2.2.2.1
      r8 := fun b => (c.tailR1 V hsc Vv b).2.2.2.2.1
      r16 := fun b => (c.tailR1 V hsc Vv b).2.2.2.2.2.1
      r24 := fun b => (c.tailR1 V hsc Vv b).2.2.2.2.2.2.1
      r32 := fun b => (c.tailR1 V hsc Vv b).2.2.2.2.2.2.2
      hH := fun b => (c.tailR2 V hsc Vv b).1
      rH := fun h b => (c.tailR2 V hsc Vv b).2.1 h
      hP := fun h b => (c.tailR2 V hsc Vv b).2.2.1 h
      rP := fun h b => (c.tailR2 V hsc Vv b).2.2.2.1 h
      hH' := fun h b => (c.tailR2 V hsc Vv b).2.2.2.2.1 h
      rH' := fun h b => (c.tailR2 V hsc Vv b).2.2.2.2.2 h
      hfr' := fun b o ho => (W2 b).rwN (c.frRw V b o ho)
      hf0 := fun b => (FR b).1
      hf8 := fun b => (FR b).2.1
      hf16 := fun b => (FR b).2.2.1
      hf24 := fun b => (FR b).2.2.2
      hW := fun b => ((c.frw V b).mono_q837l (fun _ h => Or.inl h)).trans_q837l ((W2 b).mono_q837l (fun _ h => Or.inr h))
      hA := fun b a h => h.elim (c.winA V b) (c.ewA V b)
      hML := fun a ha => gE_congr (c.frML V a ha) _ _ _ _ _ _ _
      hrs := rfl
      hPost := fun b u hu hos htp => c.postOB V b hmp hfull hoff hsc Vv
        (zF_page52 hli' hsc' hfr' hmp40) u hu hos htp }⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R22
/-!
# q812 `nontrivial_free` (Brief S): the obligation `OB` (`next = 0`, own mapping, `sc < 48`)
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem ob_all (k : State → State) : OB k := by
  intro env p s g h3 req off J h48 hmp hnx
  obtain ⟨c, V, hfull, -, -⟩ := J
  obtain ⟨w, A, T⟩ := c.tailOB V hmp hfull (V.offB hnx) h48
    (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))
  exact ⟨_, _, _, _, w, A, T⟩

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R23
/-!
# q812 `nontrivial_free` (Brief S): the store chain without the usage store (`sc > 47`)

`EV0`: the entry facts on the memory `m1` the chain `fqM (mSq m1 q sc) …` starts from. The written
set, the ctx words (usage unchanged, seq, unmap_seq, head) and the free ring after the chain.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {M : BitVec 64} {m1 : Memory} {H P H' : BitVec 64}

theorem EV0.W12 (E : EV0 X M m1 H P H') (q : BitVec 8) (sc : Nat) : Q772.Wrote SQ m1 (mSq m1 q sc) :=
  mSq_wroteS q sc (fun j hj => E.rC j (by omega))

theorem EV0.rw2 (E : EV0 X M m1 H P H') (q : BitVec 8) (sc : Nat) {a : BitVec 64} (h : IsRw m1 a) :
    IsRw (mSq m1 q sc) a := (E.W12 q sc).isRw_q837l h

theorem EV0.W2f (E : EV0 X M m1 H P H') (q : BitVec 8) (sc : Nat) :
    Q772.Wrote (HQ X M) (mSq m1 q sc) (fqM (mSq m1 q sc) M H P H') :=
  fqM_wroteH (fun y hy => E.rw2 q sc (E.rM y hy)) (fun f hf y hy => E.rw2 q sc (E.rF f hf y hy))
    (fun j hj => E.rw2 q sc (E.rC j (by omega))) E.hP

theorem EV0.wrote (E : EV0 X M m1 H P H') (q : BitVec 8) (sc : Nat) :
    Q772.Wrote (EW X M) m1 (fqM (mSq m1 q sc) M H P H') :=
  ((E.W12 q sc).mono_q837l (fun a ⟨j, hj, he⟩ => Or.inr ⟨j, by omega, he⟩)).trans_q837l
    ((E.W2f q sc).mono_q837l (fun a h => h.elim Or.inl (fun ⟨j, hj, he⟩ => Or.inr ⟨j, Or.inl hj, he⟩)))

theorem EV0.seq (E : EV0 X M m1 H P H') (q : BitVec 8) (sc : Nat) :
    BytesAt (fqM (mSq m1 q sc) M H P H') (mallocCtxAddr + 0x390#64) [seqN q] := by
  have h1 := mSq_seq (m := m1) q sc (fun j hj => E.rC j (by omega))
  rw [c390] at h1 ⊢
  exact ctx_keep (E.W2f q sc) (fun i hi => nHQ E.hHW (by simp at hi; omega) (by simp at hi; omega)) h1

theorem EV0.us (E : EV0 X M m1 H P H') (q : BitVec 8) (sc : Nat) {us : List (BitVec 8)}
    (hold : ∀ i, i < 32 → BytesAt m1 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [us.getD i 0#8])
    {i : Nat} (hi : i < 32) :
    BytesAt (fqM (mSq m1 q sc) M H P H') (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [usN us q sc i] := by
  have h1 := mSq_us (m := m1) q sc (fun j hj => E.rC j (by omega)) hi (hold i hi)
  exact ctx_keep (E.W2f q sc) (fun j hj => nHQ E.hHW (by simp at hj; omega) (by simp at hj; omega)) h1

theorem EV0.usage (E : EV0 X M m1 H P H') (q : BitVec 8) (sc : Nat) {sc' : Nat} (hsc' : sc' < 48)
    {v : BitVec 64} (h : U64At m1 (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc')) v) :
    U64At (fqM (mSq m1 q sc) M H P H') (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc')) v :=
  ctx_keep (E.W2f q sc) (fun i hi => nHQ E.hHW (by simp [leBytes64] at hi; omega)
    (by simp [leBytes64] at hi; omega))
    (ctx_keep (E.W12 q sc) (fun i hi => nSQ (by simp [leBytes64] at hi; omega)
      (by simp [leBytes64] at hi; omega)) h)

theorem EV0.head (E : EV0 X M m1 H P H') (q : BitVec 8) (sc : Nat)
    (hH : H = X.freeMetaRing.headD 0#64) (hnz : ∀ f ∈ X.freeMetaRing, f ≠ 0#64)
    (hold : U64At m1 (mallocCtxAddr + 0x10#64) (X.freeMetaRing.headD 0#64)) :
    U64At (fqM (mSq m1 q sc) M H P H') (mallocCtxAddr + 0x10#64) ((X.freeMetaRing ++ [M]).headD 0#64) := by
  have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
  have W12 := E.W12 q sc
  by_cases h0 : H = 0#64
  · have hnil : X.freeMetaRing = [] := by
      cases hf : X.freeMetaRing with
      | nil => rfl
      | cons f l =>
        exfalso; rw [hf] at hH; simp at hH
        exact hnz f (by rw [hf]; exact List.mem_cons_self) (by rw [← hH, h0])
    rw [hnil]
    have hrM2 : ∀ y, y < 40 → IsRw (mSq m1 q sc) (M + BitVec.ofNat 64 y) :=
      fun y hy => W12.isRw_q837l (E.rM y hy)
    have WY := mQE0_wrote (X := X) hrM2
    unfold fqM
    rw [if_pos h0]
    unfold mQE
    exact u64w (fun i hi => WY.isRw_q837l (W12.isRw_q837l (by rw [e10, ctx_off]; exact E.rC _ (by omega))))
  · obtain ⟨hPm, hH'm⟩ := E.hP h0
    have hne : X.freeMetaRing ≠ [] := by
      intro hn; rw [hn] at hH; exact h0 hH
    have ehd : (X.freeMetaRing ++ [M]).headD 0#64 = X.freeMetaRing.headD 0#64 := by
      cases hf : X.freeMetaRing with
      | nil => exact absurd hf hne
      | cons f l => rfl
    rw [ehd, e10]
    rw [e10] at hold
    have h2 := ctx_keep W12 (fun i hi => nSQ (by simp [leBytes64] at hi; omega)
      (by simp [leBytes64] at hi; omega)) hold
    have WN := fqM_wroteN (X := X) (M := M) (m := mSq m1 q sc)
      (fun y hy => W12.isRw_q837l (E.rM y hy)) (fun f hf y hy => W12.isRw_q837l (E.rF f hf y hy))
      h0 hPm hH'm
    exact ctx_keep WN (fun i hi => nHW E.hHW (by simp [leBytes64] at hi; omega)) h2

theorem EV0.free (E : EV0 X M m1 H P H') (q : BitVec 8) (sc : Nat)
    (hFms : ∀ f ∈ X.freeMetaRing, MS f) (hMs : MS M) (hMF : M ∉ X.freeMetaRing)
    (hnd : X.freeMetaRing.Nodup) (hnz : ∀ f ∈ X.freeMetaRing, f ≠ 0#64)
    (hold : ∀ i (h : i < X.freeMetaRing.length), FreeMetaRep m1 X.freeMetaRing i (X.freeMetaRing[i]'h))
    (hH : H = X.freeMetaRing.headD 0#64) (hP : X.freeMetaRing ≠ [] → P = ringPrev X.freeMetaRing 0)
    (hH' : H' = H) :
    ∀ i (h : i < (X.freeMetaRing ++ [M]).length),
      FreeMetaRep (fqM (mSq m1 q sc) M H P H') (X.freeMetaRing ++ [M]) i ((X.freeMetaRing ++ [M])[i]'h) := by
  have W12 := E.W12 q sc
  have k2 : ∀ {x w : BitVec 64}, (∀ i, i < 8 → ¬ InImage (x + BitVec.ofNat 64 i)) → U64At m1 x w →
      U64At (mSq m1 q sc) x w := fun hni h => keepI W12 (fun _ => sq_img) hni h
  have hF0 : ∀ f ∈ X.freeMetaRing, ∀ i, i < 8 → ¬ InImage (f + BitVec.ofNat 64 i) :=
    fun f hf i hi => E.hHW _ (Or.inr ⟨f, hf, i, by omega, rfl⟩)
  have hF8 : ∀ f ∈ X.freeMetaRing, ∀ i, i < 8 → ¬ InImage (f + 8#64 + BitVec.ofNat 64 i) :=
    fun f hf i hi => by rw [off8]; exact E.hHW _ (Or.inr ⟨f, hf, 8 + i, by omega, rfl⟩)
  have Q : FQ X.freeMetaRing M (mSq m1 q sc) H P H' :=
    { fms := hFms, mms := hMs, mF := hMF, nd := hnd, nz := hnz
      hold := fun i h => by
        have hm : X.freeMetaRing[i] ∈ X.freeMetaRing := List.getElem_mem _
        obtain ⟨h1, h2⟩ := hold i h
        exact ⟨k2 (hF0 _ hm) h1, k2 (hF8 _ hm) h2⟩
      hH := hH, hP := hP, hH' := hH'
      rM := fun y hy => W12.isRw_q837l (E.rM y hy)
      rF := fun f hf y hy => W12.isRw_q837l (E.rF f hf y hy) }
  exact fqM_free Q (fun j hj => heapStatic_image (by rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, ctx_off]; exact ctx_hs _ (by omega)))
    (fun a ha => E.hHW a ha)
    (fun j hj => W12.isRw_q837l (by rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, ctx_off]; exact E.rC _ (by omega)))

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R24
/-!
# q812 `nontrivial_free` (Brief S): `NC.postOE`, TailH.hPost for `sc > 47`
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem fq0_congr {m₁ m₂ : Memory} {a : BitVec 64} (h1 : m₁.read8 a = m₂.read8 a) {sc : Nat}
    {q : BitVec 8} {M H P H' : BitVec 64} :
    (fqM (mSq m₁ q sc) M H P H').read8 a = (fqM (mSq m₂ q sc) M H P H').read8 a := by
  have h2 : (mSq m₁ q sc).read8 a = (mSq m₂ q sc).read8 a := by
    unfold mSq mWrap mRec mSeq
    simp only [ws8_eq]
    split
    · split
      · exact rd_w8_congr (rd_w8_congr (rd_zz_congr h1 _ _) _ _) _ _
      · exact rd_w8_congr (rd_zz_congr h1 _ _) _ _
    · split
      · exact rd_w8_congr (rd_w8_congr h1 _ _) _ _
      · exact rd_w8_congr h1 _ _
  unfold fqM mQE mQN mQ6 mQ4 mZ' mZ
  split
  · exact rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr
      (rd_w64_congr (rd_w64_congr h2 _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
  · exact rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr
      (rd_w64_congr (rd_w64_congr (rd_w64_congr h2 _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem NC.ev0 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {m0 : Memory}
    (hW : Q772.Wrote (Win (s false).sp 0x20) (s b).mem m0) :
    EV0 (withUserSlot p.st p.gPos p.idx req off) g.metaAddr m0 (p.st.freeMetaRing.headD 0#64)
      (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64) where
  rC := fun j hj => hW.isRw_q837l (c.ewA V b (Or.inr ⟨j, hj, rfl⟩)).2.1
  rM := fun y hy => hW.isRw_q837l (c.ewA V b (Or.inl (Or.inl ⟨y, hy, rfl⟩))).2.1
  rF := fun f hf y hy => hW.isRw_q837l (c.ewA V b (Or.inl (Or.inr ⟨f, hf, y, hy, rfl⟩))).2.1
  hP := fun h => by rw [V.eF]; exact head_last_mem h
  hHW := fun a ha => hw_img V.hsi (c.msepW V) ⟨V.gW, V.wmem, rfl⟩ ha

theorem NC.mrep0 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    (hoff : V.gW.sc ≥ 48 ∨
      ∀ (hsc : V.gW.sc < (withUserSlot p.st p.gPos p.idx req off).activeRings.length),
        V.gW.groupId ∉ (withUserSlot p.st p.gPos p.idx req off).activeRings[V.gW.sc]'hsc)
    (u1 : State)
    (hu1 : u1.mem = fqM (mSq (s b).mem p.st.seq g.sc) g.metaAddr (p.st.freeMetaRing.headD 0#64)
      (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64))
    (hos : u1.os = (s b).os) :
    Q772.Wrote (EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr) (s b).mem u1.mem ∧
    MRep u1 (postE p.st p.gPos p.idx req off g.metaAddr p.st.usageByClass
      (seqN p.st.seq) (usL p.st.unmapSeq p.st.seq g.sc)) := by
  have E := c.ev0 V b (Q772.Wrote.refl _ _)
  have W1 := E.wrote p.st.seq g.sc
  rw [← hu1] at W1
  refine ⟨W1, ?_⟩
  have hrep := (c.mb b).1
  have hctx := hrep.1
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  have hfree := E.free p.st.seq g.sc Fms Mms MF Fnd Fnz
    (by rw [V.eF]; exact hrep.2.2.1) (by rw [V.eF]) (by rw [V.eF]; intro _; rfl) rfl
  rw [V.eF] at hfree
  refine V.mrepE (c.msepW V) (V.offR hoff) hrep W1 ?_ ?_ ?_ ?_ ?_ (by rw [hos]) (by rw [hos])
  · rw [hu1]
    have := E.head p.st.seq g.sc (by rw [V.eF]) Fnz (by rw [V.eF]; exact hctx.2.2.2.1)
    rw [V.eF] at this; exact this
  · intro sc' hsc'
    rw [hu1]
    exact E.usage p.st.seq g.sc hsc' (hctx.2.2.2.2.2.2.2.2.2.2.2.2.1 sc' hsc')
  · intro i hi
    rw [hu1, usL_get _ _ _ hi]
    exact E.us p.st.seq g.sc hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hi
  · rw [hu1]; exact E.seq p.st.seq g.sc
  · intro i hi; rw [hu1]; exact hfree i hi

theorem NC.postOE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (hoff : V.gW.sc ≥ 48 ∨
      ∀ (hsc : V.gW.sc < (withUserSlot p.st p.gPos p.idx req off).activeRings.length),
        V.gW.groupId ∉ (withUserSlot p.st p.gPos p.idx req off).activeRings[V.gW.sc]'hsc)
    {len : BitVec 64} (hlen : len.toNat = g.mapPages * 4096)
    (u : State)
    (hu : u.mem = fqM (mSq (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) p.st.seq g.sc) g.metaAddr
      (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64))
    (hos : u.os = (s b).os) (htp : u.tpidrEl0 = (s b).tpidrEl0) :
    let st' := postE p.st p.gPos p.idx req off g.metaAddr p.st.usageByClass
      (seqN p.st.seq) (usL p.st.unmapSeq p.st.seq g.sc)
    StateInv st' ∧ AvailNotLazy u st' ∧ MExtraInv st' ∧ NoEmptyTrimmed st' ∧
      MBody env p.L st' p.rs p.fl u ∧ FreedMap env p.L p.st st' p.rs g.groupAddr len := by
  intro st'
  let m1 := fqM (mSq (s b).mem p.st.seq g.sc) g.metaAddr (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64)
  let u1 : State := { s b with mem := m1 }
  obtain ⟨W1, hrep1⟩ := c.mrep0 V b hoff u1 rfl rfl
  have hl : p.st.usageByClass.length = 48 := by
    have := V.hsi.2.2.1; rw [V.w] at this; exact this
  have hpv1 : ∀ a, u1.mem.perm a = (s b).mem.perm a ∧ u1.mem.vmMeta a = (s b).mem.vmMeta a :=
    fun a => ⟨W1.perm a, W1.vm a⟩
  have himg1 : ∀ a, InImage a → ¬ HeapStatic a → u1.mem.read8 a = (s b).mem.read8 a := by
    intro a ha hn
    refine W1.rd a (fun hw => ?_)
    rcases hw with hh | ⟨j, hj, rfl⟩
    · exact hw_img V.hsi (c.msepW V) ⟨V.gW, V.wmem, rfl⟩ hh ha
    · exact hn (ctx_hs _ (by omega))
  have P1 := postEp c V b hmp hfull hoff hl (usL_len _ _ _) hrep1 hpv1 himg1 hlen
  have WF := c.frw V b
  have EF := c.ev0 V b WF
  have W2 := EF.wrote p.st.seq g.sc
  rw [← hu] at W2
  have hF : HeapFrame env p.L u1 u := by
    refine ⟨fun a => ?_, fun a hl ho _ => ?_, by rw [hos], by rw [hos],
      by show u.os.physMemAvail = (s b).os.physMemAvail; rw [hos], htp⟩
    · exact ⟨((W2.perm a).trans (WF.perm a)).trans (W1.perm a).symm,
        ((W2.vm a).trans (WF.vm a)).trans (W1.vm a).symm⟩
    · rw [hu]
      exact fq0_congr (WF.rd a (fun hw => ho ((c.win V).2 b a hw).2.2.2))
  have hB := mbody_frame P1.1 P1.2.2.2.2.1 hF
  exact ⟨P1.1, Q812X4.availNotLazy_pv P1.2.1 hF.1, P1.2.2.1, P1.2.2.2.1, hB, P1.2.2.2.2.2⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R25
/-!
# q812 `nontrivial_free` (Brief S): TailH's read fields for `sc > 47` (no usage store)
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {X : MallocngState} {M : BitVec 64} {m1 : Memory} {H P H' : BitVec 64}

theorem EV0.niM (E : EV0 X M m1 H P H') (o : Nat) (ho : o + 8 ≤ 40) :
    ∀ i, i < 8 → ¬ InImage (M + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
  fun i hi => by rw [add_ofNat_add_q837l]; exact E.hHW _ (Or.inl ⟨_, by omega, rfl⟩)

theorem EV0.rwM2 (E : EV0 X M m1 H P H') (q : BitVec 8) (sc : Nat) (o : Nat) (ho : o + 8 ≤ 40) :
    Q772.RwN (mSq m1 q sc) (M + BitVec.ofNat 64 o) 8 :=
  fun i hi => by rw [add_ofNat_add_q837l]; exact E.rw2 q sc (E.rM _ (by omega))

theorem EV0.keep2 (E : EV0 X M m1 H P H') (q : BitVec 8) (sc : Nat) {x w : BitVec 64}
    (hni : ∀ i, i < 8 → ¬ InImage (x + BitVec.ofNat 64 i)) (h : U64At m1 x w) :
    U64At (mSq m1 q sc) x w :=
  keepI (E.W12 q sc) (fun _ => sq_img) hni h

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem NC.tailR10 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : 47 < g.sc) (b : Bool) :
    let m1 := nM (s b) ((s false).sp + 0xffffffffffffffe0#64)
    ((m1.read64 (g.metaAddr + 32#64) = Q812C.zF g ∧ m1.canRead (g.metaAddr + 32#64) 8 = true) ∧
    BytesAt m1 (mallocCtxAddr + 0x390#64) [p.st.seq] ∧
    (∀ j, j < 32 → IsRw m1 (mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 j)) ∧
    (7 ≤ g.sc → g.sc ≤ 38 → Q772.RwN m1 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7))) 1)) ∧
    ((mSq m1 p.st.seq g.sc).read64 (g.metaAddr + 0x20#64) = Q812C.zF g ∧
      (mSq m1 p.st.seq g.sc).canRead (g.metaAddr + 0x20#64) 8 = true) ∧
    ((mSq m1 p.st.seq g.sc).read64 (g.metaAddr + 0x10#64) = g.groupAddr ∧
      (mSq m1 p.st.seq g.sc).canRead (g.metaAddr + 0x10#64) 8 = true) ∧
    Q772.RwN (mSq m1 p.st.seq g.sc) g.metaAddr 8 ∧
    Q772.RwN (mSq m1 p.st.seq g.sc) (g.metaAddr + 8#64) 8 ∧
    Q772.RwN (mSq m1 p.st.seq g.sc) (g.metaAddr + 0x10#64) 8 ∧
    Q772.RwN (mSq m1 p.st.seq g.sc) (g.metaAddr + 0x10#64 + 8#64) 8 ∧
    Q772.RwN (mSq m1 p.st.seq g.sc) (g.metaAddr + 0x20#64) 8 := by
  intro m1
  have WF := c.frw V b
  have E := c.ev0 V b WF
  have hz := (c.meta V b).1
  have hrep := (c.mb b).1
  have hseq0 : BytesAt m1 (mallocCtxAddr + 0x390#64) [p.st.seq] :=
    bytesAt_wr WF (fun i hi => by
      simp at hi; subst hi; rw [BitVec.add_zero]
      exact c.ewWin V b (Or.inr ⟨0x390, Or.inr (Or.inr rfl), rfl⟩)) hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgr := hrep.2.2.2.1 g V.mem
  have hg0 : U64At m1 (g.metaAddr + 16#64) g.groupAddr :=
    bytesAt_wr WF (fun i hi => c.metaWin' V 16 (n := 8) (by omega) i (by simpa [leBytes64] using hi))
      hgr.2.2.1
  have hg2 := E.keep2 p.st.seq g.sc (E.niM 16 (by omega)) hg0
  refine ⟨⟨Q812C.u64_read hz, hseq0, fun j hj => ?_, fun _ h => absurd h (by omega)⟩,
    Q812C.u64_read (E.keep2 p.st.seq g.sc (E.niM 32 (by omega)) hz),
    Q812C.u64_read hg2,
    fun i hi => E.rw2 p.st.seq g.sc (E.rM i (by omega)),
    E.rwM2 p.st.seq g.sc 8 (by omega), E.rwM2 p.st.seq g.sc 16 (by omega), ?_,
    E.rwM2 p.st.seq g.sc 32 (by omega)⟩
  · rw [c350]; exact E.rC _ (by omega)
  · rw [e24M]; exact E.rwM2 p.st.seq g.sc 24 (by omega)

theorem NC.tailR20 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    let m2 := mSq (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) p.st.seq g.sc
    let H := p.st.freeMetaRing.headD 0#64
    let P := ringPrev p.st.freeMetaRing 0
    ((mZ m2 g.metaAddr).read64 (mallocCtxAddr + 0x10#64) = H ∧
      (mZ m2 g.metaAddr).canRead (mallocCtxAddr + 0x10#64) 8 = true) ∧
    (H = 0#64 → Q772.RwN m2 (mallocCtxAddr + 0x10#64) 8) ∧
    (H ≠ 0#64 → (mQ4 m2 g.metaAddr H).read64 H = P ∧ (mQ4 m2 g.metaAddr H).canRead H 8 = true) ∧
    (H ≠ 0#64 → Q772.RwN m2 (P + 8#64) 8) ∧
    (H ≠ 0#64 → (mQ6 m2 g.metaAddr H P).read64 (g.metaAddr + 8#64) = H ∧
      (mQ6 m2 g.metaAddr H P).canRead (g.metaAddr + 8#64) 8 = true) ∧
    (H ≠ 0#64 → Q772.RwN m2 H 8) := by
  intro m2 H P
  have WF := c.frw V b
  have E := c.ev0 V b WF
  have hrep := (c.mb b).1
  have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
  have rM2 : ∀ y, y < 40 → IsRw m2 (g.metaAddr + BitVec.ofNat 64 y) :=
    fun y hy => E.rw2 p.st.seq g.sc (E.rM y hy)
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  have hh0 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + BitVec.ofNat 64 0x10) H := by
    have := hrep.1.2.2.2.1
    rw [e10] at this
    exact bytesAt_wr WF (fun i hi => c.ewWin V b (Or.inr ⟨0x10 + i, Or.inl ⟨by omega, by simp [leBytes64] at hi; omega⟩,
      ctx_off _ _⟩)) this
  have hh2 := ctx_keep (E.W12 p.st.seq g.sc) (fun i hi => nSQ (by simp [leBytes64] at hi; omega)
    (by simp [leBytes64] at hi; omega)) hh0
  have hh3 : U64At (mZ m2 g.metaAddr) (mallocCtxAddr + BitVec.ofNat 64 0x10) H :=
    keepH (mZ_wroteM rM2) (fun a ⟨y, hy, he⟩ => E.hHW a (Or.inl ⟨y, hy, he⟩))
      (fun i hi => by rw [ctx_off]; exact heapStatic_image (ctx_hs _ (by omega))) hh2
  refine ⟨by rw [e10]; exact Q812C.u64_read hh3, fun _ i hi => by
      rw [e10, ctx_off]; exact E.rw2 p.st.seq g.sc (E.rC _ (by omega)), ?_⟩
  have WZ : Q772.Wrote (fun _ => True) m2 (mZ' m2 g.metaAddr) := (mZ'_wroteM rM2).mono_q837l (fun _ _ => trivial)
  have rwM0 : Q772.RwN m2 g.metaAddr 8 := fun i hi => rM2 i (by omega)
  have rwM8 : Q772.RwN m2 (g.metaAddr + 8#64) 8 := E.rwM2 p.st.seq g.sc 8 (by omega)
  have hF : ∀ hH : H ≠ 0#64, P ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing ∧
      H ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := fun hH => E.hP hH
  have rwP8 : H ≠ 0#64 → Q772.RwN m2 (P + 8#64) 8 := fun hH i hi => by
    rw [off8]; exact E.rw2 p.st.seq g.sc (E.rF P (hF hH).1 _ (by omega))
  refine ⟨fun hH => ?_, rwP8, fun hH => ?_, fun hH i hi => E.rw2 p.st.seq g.sc (E.rF H (hF hH).2 i (by omega))⟩
  · have hl := headD_ne_nil hH
    have hw0 := (hrep.2.2.1 0 hl).1
    rw [getElem0_headD hl] at hw0
    have hHX := (hF hH).2
    have hni : ∀ i, i < 8 → ¬ InImage (H + BitVec.ofNat 64 i) :=
      fun i hi => E.hHW _ (Or.inr ⟨H, hHX, i, by omega, rfl⟩)
    have hw1 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) H P :=
      bytesAt_wr WF (fun i hi => c.ewWin V b (Or.inl (Or.inr ⟨H, hHX, i, by simp [leBytes64] at hi; omega, rfl⟩))) hw0
    have hw2 := E.keep2 p.st.seq g.sc hni hw1
    have hHM : H ≠ g.metaAddr := fun e => MF (e ▸ hHX)
    have hw3 := keepZ Mms (Fms H hHX) hHM (o1 := 0) (by omega) (off0 H) rM2 hw2
    exact Q812C.u64_read (keepW (Fms H hHX) Mms (o1 := 0) (o2 := 8) (by omega) (by omega) (Or.inl hHM)
      (off0 H) (off8 _) (WZ.rwN rwM8) H hw3)
  · have hPX := (hF hH).1
    have hMP : g.metaAddr ≠ P := fun e => MF (e ▸ hPX)
    have W1 := tW WZ rwM8 H
    have W2 := tW W1 rwM0 P
    have h1 : U64At (mQ4 m2 g.metaAddr H) (g.metaAddr + 8#64) H := u64w (WZ.rwN rwM8)
    have h2 := keepW Mms Mms (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
      (off8 _) (off0 _) (W1.rwN rwM0) P h1
    exact Q812C.u64_read (keepW Mms (Fms P hPX) (o1 := 8) (o2 := 8) (by omega) (by omega) (Or.inl hMP)
      (off8 _) (off8 P) (W2.rwN (rwP8 hH)) g.metaAddr h2)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R26
/-!
# q812 `nontrivial_free` (Brief S): `NC.tailOE` and the obligation `OE` (`sc > 47`)
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem NC.tailOE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (h48 : 47 < g.sc) :
    ∃ w A, TailH env p s (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g g.metaAddr
      p.st.seq (p.st.freeMetaRing.headD 0#64)
      (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64) w A := by
  obtain ⟨_, _, _, _, _, hli, _, hfr, hsc9, hmm, _, hmpw, _⟩ := V.vs.wf
  have hli' : g.lastIdx < 32 := hli
  have hfr' : g.freeable = true := hfr
  have hsc63 : g.sc = MMAP_SC := by
    have : g.sc < 48 ∨ g.sc = MMAP_SC := hsc9
    omega
  have hsc' : g.sc < 64 := by unfold MMAP_SC at hsc63; omega
  have hmp : 0 < g.mapPages := (hmm hsc63).2.1
  have hmp40 : g.mapPages < 2 ^ 40 := by
    have h : g.groupAddr.toNat + g.mapPages * 4096 ≤ PURE_USER_VA_LIMIT := (hmpw hmp).2.2.2.2
    unfold PURE_USER_VA_LIMIT at h
    omega
  have hoff := V.offE h48
  have W2 : ∀ b, Q772.Wrote (EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      (fqM (mSq (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) p.st.seq g.sc) g.metaAddr
        (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64)) :=
    fun b => (c.ev0 V b (c.frw V b)).wrote p.st.seq g.sc
  have FR := fun b => c.frRdA V b (fun a h => c.ewWin V b h) (W2 b)
  refine ⟨⟨postE p.st p.gPos p.idx req off g.metaAddr p.st.usageByClass
      (seqN p.st.seq) (usL p.st.unmapSeq p.st.seq g.sc), p.rs, p.gPos, p.idx⟩,
    fun b a => Win (s false).sp 0x20 a ∨ EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a,
    { h32 := (c.win V).1, hli := hli', hsc := hsc', hfr := hfr', hmp := hmp, hmp40 := hmp40,
      hF := fun b => (c.tailR10 V h48 b).1.1
      hq := fun b => (c.tailR10 V h48 b).1.2.1
      hus := fun _ b j hj => (c.tailR10 V h48 b).1.2.2.1 j hj
      hrec := fun h1 h2 b => (c.tailR10 V h48 b).1.2.2.2 h1 h2
      hF2 := fun b => (c.tailR10 V h48 b).2.1
      hG := fun b => (c.tailR10 V h48 b).2.2.1
      r0 := fun b => (c.tailR10 V h48 b).2.2.2.1
      r8 := fun b => (c.tailR10 V h48 b).2.2.2.2.1
      r16 := fun b => (c.tailR10 V h48 b).2.2.2.2.2.1
      r24 := fun b => (c.tailR10 V h48 b).2.2.2.2.2.2.1
      r32 := fun b => (c.tailR10 V h48 b).2.2.2.2.2.2.2
      hH := fun b => (c.tailR20 V b).1
      rH := fun h b => (c.tailR20 V b).2.1 h
      hP := fun h b => (c.tailR20 V b).2.2.1 h
      rP := fun h b => (c.tailR20 V b).2.2.2.1 h
      hH' := fun h b => (c.tailR20 V b).2.2.2.2.1 h
      rH' := fun h b => (c.tailR20 V b).2.2.2.2.2 h
      hfr' := fun b o ho => (W2 b).rwN (c.frRw V b o ho)
      hf0 := fun b => (FR b).1
      hf8 := fun b => (FR b).2.1
      hf16 := fun b => (FR b).2.2.1
      hf24 := fun b => (FR b).2.2.2
      hW := fun b => ((c.frw V b).mono_q837l (fun _ h => Or.inl h)).trans_q837l ((W2 b).mono_q837l (fun _ h => Or.inr h))
      hA := fun b a h => h.elim (c.winA V b) (c.ewA V b)
      hML := fun a ha => fq0_congr (c.frML V a ha)
      hrs := rfl
      hPost := fun b u hu hos htp => c.postOE V b hmp hfull hoff
        (zF_page52 hli' hsc' hfr' hmp40) u hu hos htp }⟩

end

theorem oe_all (k : State → State) : OE k := by
  intro env p s g h3 req off J h48
  obtain ⟨c, V, hfull, -, -⟩ := J
  obtain ⟨w, A, T⟩ := c.tailOE V hfull h48
  exact ⟨_, _, _, _, w, A, T⟩

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R27
/-!
# q812 `nontrivial_free` (Brief S): the model for `next = m` (the group alone on its ring)

`ring_one`: a group whose `next` is its own meta is alone on its ring. `stD X i M sc`: `stE` with
ring `sc` emptied. `siD`: its `StateInv`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem ring_one {X : MallocngState} (hsi : StateInv X) {y : GroupDesc} (hy : y ∈ X.groups)
    (h48 : y.sc < 48) (hnm : y.nextMeta = y.metaAddr) :
    ∃ hsc : y.sc < X.activeRings.length, X.activeRings[y.sc]'hsc = [y.groupId] := by
  have h6 : X.activeRings.length = 48 := hsi.2.2.2.2.2.1
  have hsc : y.sc < X.activeRings.length := by omega
  refine ⟨hsc, ?_⟩
  have hon : y.groupId ∈ X.activeRings[y.sc]'hsc := by
    refine Classical.byContradiction (fun hoff => ?_)
    have h0 := (hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 y hy
      (Or.inr (fun _ => hoff))).2.1
    have hm0 := (si_wf hsi y hy).2.1
    exact hm0 (by rw [← hnm]; exact h0)
  obtain ⟨d1, d2, d3, d4⟩ := si_ring hsi y.sc hsc
  generalize hR : X.activeRings[y.sc]'hsc = R at hon d1 d2 d3 d4 ⊢
  obtain ⟨i, hi, hiy⟩ := List.getElem_of_mem hon
  have e := (d4 i hi y hy hiy.symm).2
  rw [hnm] at e
  by_cases hn : R.length = 1
  · match R, hn, hi, hiy with
    | [a], _, hi, hiy =>
      have : i = 0 := by simp at hi; omega
      subst this
      simp at hiy; rw [hiy]
  · exfalso
    have hj : (i + 1) % R.length < R.length := Nat.mod_lt _ (by omega)
    have hji : (i + 1) % R.length ≠ i := by
      intro h
      rcases Nat.lt_or_ge (i + 1) R.length with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at h; omega
      · have e1 : i + 1 = R.length := by omega
        rw [e1, Nat.mod_self] at h; omega
    unfold ringNext at e
    rw [isEmpty_ne (by simp; omega)] at e
    simp only [Bool.false_eq_true, if_false, List.length_map] at e
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at e
    simp only [Option.map_some, Option.getD_some] at e
    obtain ⟨z, hz, ez1, ez2⟩ := d2 _ (List.getElem_mem hj)
    rw [← ez1, fmeta_mem (si_ids hsi) hz] at e
    have hyz := nodup_map_inj (si_metas' hsi) hy hz e
    have e2 : R[i] = R[(i + 1) % R.length] := by rw [hiy, ← ez1, hyz]
    exact hji (nodup_idx d1 hi hj e2).symm

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {M : BitVec 64}

theorem siD (hsi : StateInv X) (hy : X.groups[i]? = some y) (hM : y.metaAddr = M)
    (hps : y.parentSlot = none)
    (hns : ∀ j (h : j < y.slots.length) c pr o, y.slots[j]'h ≠ .nestedGroup c pr o)
    {sc : Nat} (hR : ∀ h : sc < X.activeRings.length, X.activeRings[sc]'h = [y.groupId])
    (hr : ∀ sc' (h : sc' < X.activeRings.length), sc' ≠ sc → y.groupId ∉ X.activeRings[sc']'h) :
    StateInv (stD X i M sc) := by
  have hn := si_metas' hsi
  have hids := si_ids hsi
  have hmem := fun {g : GroupDesc} => mem_erase_iff' GroupDesc.metaAddr hy hn (g := g)
  have hyl : y ∈ X.groups := List.mem_of_getElem? hy
  have hwy := si_wf hsi y hyl
  have hsi' := hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi'
  have hsub : ∀ {g}, g ∈ (stD X i M sc).groups → g ∈ X.groups := fun hg => (hmem.1 hg).2
  have hgne : ∀ {g}, g ∈ (stD X i M sc).groups → g.groupId ≠ y.groupId := fun hg e =>
    (hmem.1 hg).1 (nodup_map_inj hids (hsub hg) hyl e)
  have hlen : (X.activeRings.set sc []).length = X.activeRings.length := List.length_set
  refine ⟨c1, c2, c3, c4, c5, by show (X.activeRings.set sc []).length = 48; rw [hlen]; exact c6,
    fun h0 => ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (c7 h0).2.2.2.2.2.1
    rw [this] at hyl; cases hyl
  · show (X.freeMetaRing ++ [M]).Nodup
    refine List.nodup_append.2 ⟨c19, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb; subst hab
    exact c23 _ ha (hM ▸ List.mem_map_of_mem hyl)
  · intro m hm
    rcases List.mem_append.1 hm with h | h
    · exact c20 m h
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact ⟨hwy.2.1, hwy.2.2.1⟩
  · exact map_erase_nodup _ hy hids
  · exact map_erase_nodup _ hy hn
  · intro m hm
    rcases List.mem_append.1 hm with h | h
    · intro h'
      exact c23 m h ((List.Sublist.map _ (List.eraseIdx_sublist _ _)).subset h')
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact not_mem_erase_map _ hy hn
  · intro g hg
    exact wf_E hsi hy hps M (hsub hg)
  · intro g hg pid pidx hp
    obtain ⟨pg, hpg, h1, h2, preq, off, h3⟩ := c25 g (hsub hg) pid pidx hp
    refine ⟨pg, hmem.2 ⟨?_, hpg⟩, h1, h2, preq, off, h3⟩
    rintro rfl
    exact hns pidx h2 _ _ _ h3
  · intro sc' hsc'
    have hsc'' : sc' < X.activeRings.length := by
      have : sc' < (X.activeRings.set sc []).length := hsc'
      rwa [hlen] at this
    show RingOk (stD X i M sc) sc' ((X.activeRings.set sc [])[sc']'(by rw [hlen]; exact hsc''))
    by_cases e : sc' = sc
    · subst e
      rw [List.getElem_set_self]
      exact ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h, fun j hj => by simp at hj⟩
    · rw [List.getElem_set_ne (Ne.symm e)]
      obtain ⟨r1, r2, r3, r4⟩ := si_ring hsi sc' hsc''
      have hyr : y.groupId ∉ X.activeRings[sc']'hsc'' := hr sc' hsc'' e
      refine ⟨r1, fun gid hgid => ?_, fun gid hgid g hg => r3 gid hgid g (hsub hg), ?_⟩
      · obtain ⟨g, hg, e1, e2⟩ := r2 gid hgid
        refine ⟨g, hmem.2 ⟨?_, hg⟩, e1, e2⟩
        rintro rfl
        exact hyr (e1 ▸ hgid)
      · intro j hj g hg hgj
        have e' := r4 j hj g (hsub hg) hgj
        have hmap : (X.activeRings[sc']'hsc'').map (fmeta (stD X i M sc)) =
            (X.activeRings[sc']'hsc'').map (fmeta X) := by
          rw [List.map_inj_left]
          intro gid hgid
          have hne : (y.groupId == gid) = false := by
            rw [beq_eq_false_iff_ne]
            rintro rfl
            exact hyr hgid
          unfold fmeta
          rw [show (stD X i M sc).groups = X.groups.eraseIdx i from rfl,
            find_erase (p := fun x => x.groupId == gid) hy hne]
        rw [hmap]; exact e'
  · refine ⟨List.Nodup.sublist (flatMap_erase_sub _ hy) c27.1, fun g hg h => c27.2 g (hsub hg) ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr (fun hsc => ?_)
      by_cases e : g.sc = sc
      · have := hR (e ▸ hsc)
        intro hm
        have hm' : g.groupId ∈ X.activeRings[sc]'(e ▸ hsc) := by
          have : X.activeRings[g.sc]'hsc = X.activeRings[sc]'(e ▸ hsc) := by simp [e]
          rw [← this]; exact hm
        rw [this] at hm'
        exact hgne hg (List.mem_singleton.1 hm')
      · have := h (by show g.sc < (X.activeRings.set sc []).length; rw [hlen]; exact hsc)
        have e3 : (stD X i M sc).activeRings[g.sc]'(by show g.sc < (X.activeRings.set sc []).length; rw [hlen]; exact hsc) =
            X.activeRings[g.sc]'hsc := List.getElem_set_ne (Ne.symm e) _
        rwa [e3] at this
  · obtain ⟨e1, e2, e3, e4⟩ := c28
    exact ⟨e1, fun g hg => e2 g (hsub hg), fun g hg => e3 g (hsub hg), fun g hg => e4 g (hsub hg)⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R28
/-!
# q812 `nontrivial_free` (Brief S): the post state for `next = m`

`postD`: `postE` with ring `sc` emptied. `VD.siPostD`: its StateInv. `VD.mrepD`: its MRep from the
written set `EW ∨ ActW` and the new context words (active heads given).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem nAct {env : HeapEnv} {X : MallocngState} {rs : List (BitVec 64 × Nat)} (hsep : MSep env X rs)
    {a : BitVec 64} (h : InMRegion X rs a) : ¬ ActW a :=
  fun ha => (hsep.1 a h).2.2.2 (act_img ha)

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)} {M : BitVec 64}

theorem VD.postDEq (V : VD st gPos idx g h3 req off) (sc : Nat) :
    postD st gPos idx req off M u q us sc =
      { st with groups := st.groups.eraseIdx gPos, freeMetaRing := st.freeMetaRing ++ [M],
                usageByClass := u, seq := q, unmapSeq := us, activeRings := st.activeRings.set sc [] } := by
  unfold postD stD stE
  rw [V.w]
  simp only [List.eraseIdx_set_eq]

/-- The emptied group alone on its ring. -/
theorem VD.one (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (hnm : g.nextMeta = g.metaAddr) :
    ∃ hsc : g.sc < (withUserSlot st gPos idx req off).activeRings.length,
      (withUserSlot st gPos idx req off).activeRings[g.sc]'hsc = [g.groupId] :=
  by have := ring_one (y := V.gW) V.hsi V.wmem h48 hnm; exact this

theorem VD.siPostD (V : VD st gPos idx g h3 req off) (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (h48 : g.sc < 48) (hnm : g.nextMeta = g.metaAddr) (hu : u.length = 48) (hus : us.length = 32) :
    StateInv (postD st gPos idx req off g.metaAddr u q us g.sc) := by
  have hsi := V.hsi
  have hwf := si_wf hsi _ V.wmem
  have hps : V.gW.parentSlot = none := hwf.2.2.2.2.2.2.2.2.2.2.1.2 hmp
  obtain ⟨hsc, hR⟩ := V.one h48 hnm
  have hr : ∀ sc' (h : sc' < (withUserSlot st gPos idx req off).activeRings.length), sc' ≠ g.sc →
      V.gW.groupId ∉ (withUserSlot st gPos idx req off).activeRings[sc']'h := by
    intro sc' h hne hm
    obtain ⟨-, r2, -⟩ := si_ring hsi sc' h
    obtain ⟨z, hz, e1, e2⟩ := r2 _ hm
    have := nodup_map_inj (si_ids hsi) hz V.wmem e1
    subst this
    exact hne e2.symm
  have h1 := siD hsi V.wget rfl hps (V.nsW hfull) (sc := g.sc) (fun _ => hR) hr
  have h2 := si_lower h1 (V.aidsE g.metaAddr)
  exact si_fields h2 hu hus

theorem VD.mrepD (V : VD st gPos idx g h3 req off) {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (hsep : MSep env (withUserSlot st gPos idx req off) rs) (sc : Nat)
    {s1 s2 : State} (h1 : MRep s1 st)
    (W : Q772.Wrote (fun a => EW (withUserSlot st gPos idx req off) g.metaAddr a ∨ ActW a) s1.mem s2.mem)
    (hact : ∀ sc', sc' < 48 → U64At s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc'))
      (activeHeadMeta (postD st gPos idx req off g.metaAddr u q us sc) sc'))
    (hhead : U64At s2.mem (mallocCtxAddr + 0x10#64) ((st.freeMetaRing ++ [g.metaAddr]).headD 0#64))
    (husage : ∀ sc, sc < 48 →
      U64At s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) (u.getD sc 0#64))
    (hus : ∀ i, i < 32 → BytesAt s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [us.getD i 0#8])
    (hseq : BytesAt s2.mem (mallocCtxAddr + 0x390#64) [q])
    (hfree : ∀ i (h : i < (st.freeMetaRing ++ [g.metaAddr]).length),
      FreeMetaRep s2.mem (st.freeMetaRing ++ [g.metaAddr]) i ((st.freeMetaRing ++ [g.metaAddr])[i]'h))
    (hb : s2.os.brk = s1.os.brk) (hbs : s2.os.brkStart = s1.os.brkStart) :
    MRep s2 (postD st gPos idx req off g.metaAddr u q us sc) := by
  have hsi := V.hsi
  have hM : ∃ x ∈ (withUserSlot st gPos idx req off).groups, x.metaAddr = g.metaAddr :=
    ⟨V.gW, V.wmem, rfl⟩
  have hMs : MS g.metaAddr := by have := metaForm hsi V.wmem; exact this
  have hp : PV s1.mem s2.mem := fun a => ⟨W.perm a, W.vm a⟩
  have eMA : (withUserSlot st gPos idx req off).metaAreas = st.metaAreas := by rw [V.w]
  rw [V.postDEq] at hact ⊢
  obtain ⟨hctx, hmas, hfree0, hgroups, hav, hb1, hb2⟩ := h1
  have hC : ∀ o, (o < 0x3a0 ∧ ¬ ((0x10 ≤ o ∧ o < 0x18) ∨ (0x1d0 ≤ o ∧ o < 0x370) ∨ o = 0x390) ∧
      (o < 0x50 ∨ 0x1d0 ≤ o)) →
      s2.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) =
        s1.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) :=
    fun o ho => W.rd _ (fun h => h.elim
      (ew_img hsi hsep hM (heapStatic_image (ctx_hs o ho.1)) (ctx_notCW o ho.1 ho.2.1))
      (ctx_notAct o (by omega)))
  refine ⟨?_, fun ma hma' => ?_, hfree, fun y hy => ?_, fun i hi => by rw [(hp _).1]; exact hav i hi,
    by rw [hb]; exact hb1, by rw [hbs]; exact hb2⟩
  · dsimp only [CtxRep] at hctx ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20⟩ := hctx
    refine ⟨bytesAt_off0 hp _ hC (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c1,
      bytesAt_off hp _ hC 0x08 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c2,
      bytesAt_off hp _ hC 0x0c (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c3,
      hhead,
      bytesAt_off hp _ hC 0x18 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c5,
      bytesAt_off hp _ hC 0x20 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c6,
      bytesAt_off hp _ hC 0x28 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c7,
      bytesAt_off hp _ hC 0x30 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c8,
      bytesAt_off hp _ hC 0x38 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c9,
      bytesAt_off hp _ hC 0x40 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c10,
      bytesAt_off hp _ hC 0x48 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c11,
      hact, husage, hus,
      fun i hi => bytesAt_off hp _ hC _ (fun j hj => by simp at hj; omega) (c15 i hi),
      hseq,
      bytesAt_off hp _ hC 0x391 (fun j hj => by simp at hj; omega) c17,
      bytesAt_off hp _ hC 0x398 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c18,
      bytesAt_off0 hp mallocLockAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (fun h => h.elim
          (ew_img hsi hsep hM (heapStatic_image (lock_hs i hi)) (lock_notCW i hi)) (lock_notAct i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c19,
      bytesAt_off0 hp mallocReplacedAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (fun h => h.elim
          (ew_img hsi hsep hM (heapStatic_image (repl_hs i hi)) (repl_notCW i hi)) (repl_notAct i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c20⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hmas ma hma'
    have hma2 : ma ∈ (withUserSlot st gPos idx req off).metaAreas := by rw [eMA]; exact hma'
    have hc' := si_metaAreas hsi ma hma2
    unfold PURE_USER_VA_LIMIT at hc'
    have hQ : ∀ y, y < 24 →
        s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (fun h => h.elim (ew_hdr hsi hsep hMs hma2 hy)
        (nAct hsep (Or.inr (Or.inl (inMeta_of hsi hma2 (by omega))))))
    exact ⟨rwAt_tr hp m1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) m2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (m3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) m4⟩
  · have hyS : y ∈ st.groups := (List.eraseIdx_sublist _ _).subset hy
    have hyne : y ≠ g := ((mem_erase_iff' GroupDesc.groupId V.hg V.ids).1 hy).1
    have hid : y.groupId ≠ g.groupId := fun e => hyne (V.eq hyS e)
    have hyW := V.memW hyS hid
    have hmne : y.metaAddr ≠ g.metaAddr := by
      intro e
      have := nodup_map_inj (si_metas' hsi) hyW V.wmem e
      exact hid (by rw [this]; rfl)
    have Fx := gfacts (si_wf hsi y hyW)
    exact groupRep_tr hp Fx
      (fun z hz _ => W.rd _ (fun h => h.elim (ew_fp hsi hsep hM hyW hz) (nAct hsep (Or.inl (by
        have hfp : InFp y (y.groupAddr + BitVec.ofNat 64 z) := by
          have := Fx.bound
          unfold InFp InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega
        exact fp_top hsi _ y hyW (Nat.lt_succ_self _) hfp)))))
      (fun z hz => W.rd _ (fun h => h.elim (ew_meta hsi hsep hyW hmne hMs hz)
        (nAct hsep (meta_reg hsi hyW hz)))) (hgroups y hyS)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R29
/-!
# q812 `nontrivial_free` (Brief S): `postDp`, the post clauses for `next = m`

As `postEp`, for `postD` (ring `sc` emptied): StateInv, AvailNotLazy, MExtraInv, NoEmptyTrimmed,
MBody and FreedMap, from `MRep u postD`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)} {M : BitVec 64}

theorem VD.rangePostD (V : VD st gPos idx g h3 req off) (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)} {sc : Nat}
    (hsiE : StateInv (postD st gPos idx req off M u q us sc)) (hsep : MSep env st rs)
    (habs : MAbs st L) :
    ∀ a, InRange g.groupAddr (g.mapPages * 4096) a →
      ¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a ∧
        ¬ InMRegion (postD st gPos idx req off M u q us sc) rs a := by
  intro a ha
  have hsep' := hsep
  obtain ⟨s1, s2, s3, -, -, s6, -, -⟩ := hsep'
  have htop : InTopGroup st a := ⟨g, V.mem, hmp, ha⟩
  have hreg : InMRegion st rs a := Or.inl htop
  obtain ⟨-, -, ho, hi⟩ := s1 a hreg
  have notTop : ∀ t ∈ (postD st gPos idx req off M u q us sc).groups, 0 < t.mapPages →
      ¬ InRange t.groupAddr (t.mapPages * 4096) a := by
    intro t ht htm htr
    obtain ⟨hne, htS⟩ := (V.memE (M := M) (u := u) (q := q) (us := us)).1 ht
    exact s2 g V.mem t htS hmp htm (fun e => hne (V.eq htS e.symm)) a ha htr
  refine ⟨fun hl => ?_, ho, hi, fun hr => ?_⟩
  · have habsE : MAbs (postD st gPos idx req off M u q us sc) L :=
      V.absPost hfull (M := M) (u := u) (q := q) (us := us) habs
    obtain ⟨h, hh, j, hj, aid, req', off', hs, hb, hin⟩ := live_slot hsiE habsE hl
    have hfh := slotInt_fp hsiE hh hj hb hin
    obtain ⟨t, ht, htm, htr⟩ := fp_top hsiE _ h hh (Nat.lt_succ_self _) hfh
    exact notTop t ht htm htr
  · obtain ⟨hnr, hnb⟩ := s3 a htop
    rw [V.postDEq] at hr
    rcases hr with ⟨t, ht, htm, htr⟩ | h | h | h
    · exact notTop t (by rw [V.postDEq]; exact ht) htm htr
    · rcases s6 a h with h' | h'
      · exact hnr h'
      · exact hnb h'
    · exact hnr h
    · exact hnb h

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem postDp (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (h48 : g.sc < 48) (hnm : g.nextMeta = g.metaAddr)
    {us8 : List (BitVec 8)} {u64 : List (BitVec 64)} {q : BitVec 8}
    (hu : u64.length = 48) (hus : us8.length = 32)
    {u : State} (hrep : MRep u (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc))
    (hpv : ∀ a, u.mem.perm a = (s b).mem.perm a ∧ u.mem.vmMeta a = (s b).mem.vmMeta a)
    (himg : ∀ a, InImage a → ¬ HeapStatic a → u.mem.read8 a = (s b).mem.read8 a)
    {len : BitVec 64} (hlen : len.toNat = g.mapPages * 4096) :
    StateInv (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc) ∧
      AvailNotLazy u (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc) ∧
      MExtraInv (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc) ∧
      NoEmptyTrimmed (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc) ∧
      MBody env p.L (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc) p.rs p.fl u ∧
      FreedMap env p.L p.st (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc) p.rs
        g.groupAddr len := by
  have hsiD := V.siPostD hmp hfull h48 hnm (q := q) hu hus
  have hb := c.mb b
  have R : RT p.st (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc) := by
    rw [V.postDEq]
    exact ⟨fun y hy => ⟨y, (List.eraseIdx_sublist _ _).subset hy, rfl⟩, rfl, rfl, rfl, rfl⟩
  have hav1 : (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc).availMetaAreas =
      p.st.availMetaAreas := by rw [V.postDEq]
  have hav2 : (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc).availMetaAreaBrk =
      p.st.availMetaAreaBrk := by rw [V.postDEq]
  have hinit : (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc).initDone ≠ 0 := by
    rw [V.postDEq]; exact V.init
  have hmx : MExtraInv (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc) :=
    V.mxPost (M := g.metaAddr) (u := u64) (q := q) (us := us8)
  have hnet : NoEmptyTrimmed (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc) :=
    V.netPost (M := g.metaAddr) (u := u64) (q := q) (us := us8)
  have hbl : userBlocks (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc) = userBlocks p.st :=
    V.blocksPost hfull (M := g.metaAddr) (u := u64) (q := q) (us := us8)
  have hcnt := V.cntPost (M := g.metaAddr) (u := u64) (q := q) (us := us8) hb.2.2.2.2.2.2.2.2.2.1
  have hfl : FlightOk (postD p.st p.gPos p.idx req off g.metaAddr u64 q us8 g.sc) p.fl :=
    V.flightPost (u := u64) (q := q) (us := us8) hb.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hsiD, Q812X4.availNotLazy_pure (Q812X4.availNotLazy_pv (c.anl b) hpv) hav1 hav2,
    hmx, hnet, ?_, ?_⟩
  · exact mbody_tr hb R hrep hbl hav1 hav2 hinit hcnt hfl hpv himg
  · have := V.fmE (M := g.metaAddr) (u := u64) (q := q) (us := us8) hmp hlen
      (fun a ha => V.rangePostD hmp hfull hsiD hb.2.1 hb.2.2.1 a (by rw [← hlen]; exact ha))
    exact this

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R30
/-!
# q812 `nontrivial_free` (Brief S): TailH's read fields on any base memory; the `mJD` stores

`tR1G`, `tR2G`: the read fields of TailH for `(m0.write64 usage Vv)` and its `mSq`, from `EV` at
`m0` and the words at `m0`. `JW`, `mJD_wrote`: `mJD` writes `active[sc]` and the first 16 bytes of
the meta.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {M : BitVec 64} {m0 : Memory} {sc : Nat} {H P : BitVec 64}

theorem tR1G (E : EV X M m0 sc H P H) (Vv : BitVec 64) (q : BitVec 8) {zf gA : BitVec 64}
    (hz : U64At m0 (M + 32#64) zf) (hseq : BytesAt m0 (mallocCtxAddr + 0x390#64) [q])
    (hg : U64At m0 (M + 16#64) gA) :
    let m1 := m0.write64 (usageA sc) Vv
    ((m1.read64 (M + 32#64) = zf ∧ m1.canRead (M + 32#64) 8 = true) ∧
    BytesAt m1 (mallocCtxAddr + 0x390#64) [q] ∧
    (∀ j, j < 32 → IsRw m1 (mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 j)) ∧
    (7 ≤ sc → sc ≤ 38 → Q772.RwN m1 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (sc - 7))) 1)) ∧
    ((mSq m1 q sc).read64 (M + 0x20#64) = zf ∧ (mSq m1 q sc).canRead (M + 0x20#64) 8 = true) ∧
    ((mSq m1 q sc).read64 (M + 0x10#64) = gA ∧ (mSq m1 q sc).canRead (M + 0x10#64) 8 = true) ∧
    Q772.RwN (mSq m1 q sc) M 8 ∧ Q772.RwN (mSq m1 q sc) (M + 8#64) 8 ∧
    Q772.RwN (mSq m1 q sc) (M + 0x10#64) 8 ∧ Q772.RwN (mSq m1 q sc) (M + 0x10#64 + 8#64) 8 ∧
    Q772.RwN (mSq m1 q sc) (M + 0x20#64) 8 := by
  intro m1
  have hsc := E.hsc
  have hz1 := E.keep1 Vv (E.niM 32 (by omega)) hz
  have hseq1 : BytesAt m1 (mallocCtxAddr + 0x390#64) [q] := by
    rw [c390] at hseq ⊢
    exact ctx_keep (E.W01 Vv) (fun i hi => nUS hsc (by simp at hi; omega) (by simp at hi; omega)) hseq
  have hg2 := E.keep2 Vv q (E.niM 16 (by omega)) hg
  refine ⟨⟨Q812C.u64_read hz1, hseq1, fun j hj => ?_, fun _ _ i hi => ?_⟩,
    Q812C.u64_read (keepI (E.W12 Vv q) (fun _ => sq_img) (E.niM 32 (by omega)) hz1),
    Q812C.u64_read hg2,
    fun i hi => E.rw2 Vv q (E.rM i (by omega)),
    E.rwM2 Vv q 8 (by omega), E.rwM2 Vv q 16 (by omega), ?_,
    E.rwM2 Vv q 32 (by omega)⟩
  · rw [c350]; exact (E.W01 Vv).isRw_q837l (E.rC _ (by omega))
  · rw [add_ofNat_add_q837l]; exact (E.W01 Vv).isRw_q837l (E.rC _ (by omega))
  · rw [e24M]; exact E.rwM2 Vv q 24 (by omega)

theorem tR2G (E : EV X M m0 sc H P H) (Vv : BitVec 64) (q : BitVec 8)
    (Fms : ∀ f ∈ X.freeMetaRing, MS f) (Mms : MS M) (MF : M ∉ X.freeMetaRing)
    (hh0 : U64At m0 (mallocCtxAddr + BitVec.ofNat 64 0x10) H) (hw0 : H ≠ 0#64 → U64At m0 H P) :
    let m2 := mSq (m0.write64 (usageA sc) Vv) q sc
    ((mZ m2 M).read64 (mallocCtxAddr + 0x10#64) = H ∧
      (mZ m2 M).canRead (mallocCtxAddr + 0x10#64) 8 = true) ∧
    (H = 0#64 → Q772.RwN m2 (mallocCtxAddr + 0x10#64) 8) ∧
    (H ≠ 0#64 → (mQ4 m2 M H).read64 H = P ∧ (mQ4 m2 M H).canRead H 8 = true) ∧
    (H ≠ 0#64 → Q772.RwN m2 (P + 8#64) 8) ∧
    (H ≠ 0#64 → (mQ6 m2 M H P).read64 (M + 8#64) = H ∧ (mQ6 m2 M H P).canRead (M + 8#64) 8 = true) ∧
    (H ≠ 0#64 → Q772.RwN m2 H 8) := by
  intro m2
  have hsc := E.hsc
  have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
  have rM2 : ∀ y, y < 40 → IsRw m2 (M + BitVec.ofNat 64 y) := fun y hy => E.rw2 Vv q (E.rM y hy)
  have hh1 := ctx_keep (E.W01 Vv) (fun i hi => nUS hsc (by simp [leBytes64] at hi; omega)
    (by simp [leBytes64] at hi; omega)) hh0
  have hh2 := ctx_keep (E.W12 Vv q) (fun i hi => nSQ (by simp [leBytes64] at hi; omega)
    (by simp [leBytes64] at hi; omega)) hh1
  have hh3 : U64At (mZ m2 M) (mallocCtxAddr + BitVec.ofNat 64 0x10) H :=
    keepH (mZ_wroteM rM2) (fun a ⟨y, hy, he⟩ => E.hHW a (Or.inl ⟨y, hy, he⟩))
      (fun i hi => by rw [ctx_off]; exact heapStatic_image (ctx_hs _ (by omega))) hh2
  refine ⟨by rw [e10]; exact Q812C.u64_read hh3, fun _ i hi => by
      rw [e10, ctx_off]; exact E.rw2 Vv q (E.rC _ (by omega)), ?_⟩
  have WZ : Q772.Wrote (fun _ => True) m2 (mZ' m2 M) := (mZ'_wroteM rM2).mono_q837l (fun _ _ => trivial)
  have rwM0 : Q772.RwN m2 M 8 := fun i hi => rM2 i (by omega)
  have rwM8 : Q772.RwN m2 (M + 8#64) 8 := E.rwM2 Vv q 8 (by omega)
  have rwP8 : H ≠ 0#64 → Q772.RwN m2 (P + 8#64) 8 := fun hH i hi => by
    rw [off8]; exact E.rw2 Vv q (E.rF P (E.hP hH).1 _ (by omega))
  refine ⟨fun hH => ?_, rwP8, fun hH => ?_, fun hH i hi => E.rw2 Vv q (E.rF H (E.hP hH).2 i (by omega))⟩
  · have hHX := (E.hP hH).2
    have hni : ∀ i, i < 8 → ¬ InImage (H + BitVec.ofNat 64 i) :=
      fun i hi => E.hHW _ (Or.inr ⟨H, hHX, i, by omega, rfl⟩)
    have hw2 := E.keep2 Vv q hni (hw0 hH)
    have hHM : H ≠ M := fun e => MF (e ▸ hHX)
    have hw3 := keepZ Mms (Fms H hHX) hHM (o1 := 0) (by omega) (off0 H) rM2 hw2
    exact Q812C.u64_read (keepW (Fms H hHX) Mms (o1 := 0) (o2 := 8) (by omega) (by omega) (Or.inl hHM)
      (off0 H) (off8 _) (WZ.rwN rwM8) H hw3)
  · have hPX := (E.hP hH).1
    have hMP : M ≠ P := fun e => MF (e ▸ hPX)
    have W1 := tW WZ rwM8 H
    have W2 := tW W1 rwM0 P
    have h1 : U64At (mQ4 m2 M H) (M + 8#64) H := u64w (WZ.rwN rwM8)
    have h2 := keepW Mms Mms (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
      (off8 _) (off0 _) (W1.rwN rwM0) P h1
    exact Q812C.u64_read (keepW Mms (Fms P hPX) (o1 := 8) (o2 := 8) (by omega) (by omega) (Or.inl hMP)
      (off8 _) (off8 P) (W2.rwN (rwP8 hH)) M h2)

end

/-! ## `mJD` -/

theorem mJD_wrote {m : Memory} {M : BitVec 64} {sc : Nat} (hA : Q772.RwN m (activeA sc) 8)
    (h0 : Q772.RwN m M 8) (h8 : Q772.RwN m (M + 8#64) 8) : Q772.Wrote (JW sc M) m (mJD m M sc) := by
  have W1 := wstep (Q772.Wrote.refl (JW sc M) m) (fun j hj => Or.inl ⟨j, hj, rfl⟩) hA 0#64
  have W2 := wstep W1 (fun j hj => Or.inr ⟨j, by omega, rfl⟩) h0 0#64
  exact wstep W2 (fun j hj => Or.inr ⟨8 + j, by omega, off8 M j⟩) h8 0#64

theorem ms_off {M : BitVec 64} (hM : MS M) {y y' : Nat} (hy : y < 40) (hy' : y' < 40)
    (h : M + BitVec.ofNat 64 y = M + BitVec.ofNat 64 y') : y = y' := by
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := hM
  have := congrArg BitVec.toNat h
  rw [add_ofNat_add_q837l, add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega), toNat_add_ofNat_q837l _ _ (by omega)] at this
  omega

/-- A heap byte (not image) of the meta at offset ≥ 16, or of another meta slot, is not in `JW`. -/
theorem jw_heap {sc : Nat} (hsc : sc < 48) {M a : BitVec 64} (hMs : MS M) (ha : MS a) {o : Nat}
    (ho : o < 40) (hd : a ≠ M ∨ 16 ≤ o) (hni : ¬ InImage (a + BitVec.ofNat 64 o)) :
    ¬ JW sc M (a + BitVec.ofNat 64 o) := by
  rintro (⟨j, hj, he⟩ | ⟨y, hy, he⟩)
  · exact hni (by rw [he, activeA, ctx_off]; exact heapStatic_image (ctx_hs _ (by omega)))
  · rcases hd with hd | hd
    · exact hd (ms_eq ha hMs ho (by omega) he)
    · have e := ms_eq ha hMs ho (by omega) he
      subst e
      have := ms_off hMs ho (by omega) he
      omega

/-- A context byte off `active[sc]` is not in `JW` (the meta is off the image). -/
theorem jw_ctx {sc : Nat} {M : BitVec 64} (hMni : ∀ y, y < 40 → ¬ InImage (M + BitVec.ofNat 64 y))
    {o : Nat} (ho : o < 0x3a0) (hn : o < 0x50 + 8 * sc ∨ 0x50 + 8 * sc + 8 ≤ o) (hsc : sc < 48) :
    ¬ JW sc M (mallocCtxAddr + BitVec.ofNat 64 o) := by
  rintro (⟨j, hj, he⟩ | ⟨y, hy, he⟩)
  · rw [activeA, ctx_off] at he
    have := ctx_inj ho (by omega) he
    omega
  · exact hMni y (by omega) (by rw [← he]; exact heapStatic_image (ctx_hs o ho))

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R31
/-!
# q812 `nontrivial_free` (Brief S): `next = m` — active heads, the entry facts after `mJD`, `JDH`
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)} {M : BitVec 64}

theorem VD.ringG (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (hnm : g.nextMeta = g.metaAddr) :
    st.activeRings.getD g.sc [] = [g.groupId] := by
  obtain ⟨hsc, hR⟩ := V.one h48 hnm
  have e : (withUserSlot st gPos idx req off).activeRings = st.activeRings := by rw [V.w]
  rw [← e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc, hR]; rfl

theorem VD.ahmG (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (hnm : g.nextMeta = g.metaAddr) :
    activeHeadMeta st g.sc = g.metaAddr := by
  rw [ahm_eq, V.ringG h48 hnm]
  show fmeta st g.groupId = g.metaAddr
  exact fmeta_mem V.ids V.mem

theorem VD.ahmD0 (V : VD st gPos idx g h3 req off) (sc : Nat) :
    activeHeadMeta (postD st gPos idx req off M u q us sc) sc = 0#64 := by
  rw [V.postDEq]
  unfold activeHeadMeta
  dsimp only
  have e : (st.activeRings.set sc []).getD sc [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases h : sc < st.activeRings.length <;> simp [h]
  rw [e]; rfl

theorem VD.ahmD (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (hnm : g.nextMeta = g.metaAddr)
    {sc' : Nat} (hne : sc' ≠ g.sc) :
    activeHeadMeta (postD st gPos idx req off M u q us g.sc) sc' = activeHeadMeta st sc' := by
  rw [V.postDEq]
  have hr : g.groupId ∉ st.activeRings.getD sc' [] := by
    intro hm
    have e : (withUserSlot st gPos idx req off).activeRings = st.activeRings := by rw [V.w]
    by_cases h : sc' < st.activeRings.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] at hm
      have h' : sc' < (withUserSlot st gPos idx req off).activeRings.length := by rw [e]; exact h
      obtain ⟨-, r2, -⟩ := si_ring V.hsi sc' h'
      have hm' : g.groupId ∈ (withUserSlot st gPos idx req off).activeRings[sc']'h' := by
        simp only [e]; exact hm
      obtain ⟨z, hz, e1, e2⟩ := r2 _ hm'
      have := nodup_map_inj (si_ids V.hsi) hz V.wmem e1
      subst this
      exact hne e2.symm
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hm
      simp at hm
  unfold activeHeadMeta
  dsimp only
  have es : (st.activeRings.set g.sc []).getD sc' [] = st.activeRings.getD sc' [] := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
  rw [es]
  cases hh : (st.activeRings.getD sc' []).head? with
  | none => rfl
  | some gid =>
    have hm : gid ∈ st.activeRings.getD sc' [] := List.mem_of_mem_head? (by rw [hh]; rfl)
    have hne' : (fun x : GroupDesc => x.groupId == gid) g = false := by
      simp only [beq_eq_false_iff_ne]
      rintro rfl; exact hr hm
    dsimp only
    rw [find_erase V.hg hne']

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The meta bytes are off the image. -/
theorem NC.mni (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) :
    ∀ y, y < 40 → ¬ InImage (g.metaAddr + BitVec.ofNat 64 y) :=
  fun y hy => (c.metaFp V hy).2.2

/-- `mJD` on a memory the frame stores led to: its written set and the entry facts after it. -/
theorem NC.evD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {m0 : Memory}
    (hW : Q772.Wrote (Win (s false).sp 0x20) (s b).mem m0) (hsc : g.sc < 48) :
    Q772.RwN m0 (activeA g.sc) 8 ∧
    Q772.Wrote (JW g.sc g.metaAddr) m0 (mJD m0 g.metaAddr g.sc) ∧
    EV (withUserSlot p.st p.gPos p.idx req off) g.metaAddr (mJD m0 g.metaAddr g.sc) g.sc
      (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64) := by
  have E0 := c.evW V b hW hsc
  have hA : Q772.RwN m0 (activeA g.sc) 8 := fun i hi => hW.isRw_q837l (by
    have := (c.actS b hsc) i (by simp [leBytes64]; omega)
    exact this.1)
  have WJ := mJD_wrote hA (fun i hi => E0.rM i (by omega)) (fun i hi => by rw [off8]; exact E0.rM _ (by omega))
  exact ⟨hA, WJ, ⟨hsc, fun j hj => WJ.isRw_q837l (E0.rC j hj), fun y hy => WJ.isRw_q837l (E0.rM y hy),
    fun f hf y hy => WJ.isRw_q837l (E0.rF f hf y hy), E0.hP, E0.hHW⟩⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R32
/-!
# q812 `nontrivial_free` (Brief S): `NC.postOD`, TailH.hPost for `next = m`
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem mJD_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a) (M : BitVec 64) (sc : Nat) :
    (mJD m₁ M sc).read8 a = (mJD m₂ M sc).read8 a := by
  unfold mJD; exact rd_w64_congr (rd_w64_congr (rd_w64_congr h _ _) _ _) _ _

theorem act_img' {sc : Nat} (hsc : sc < 48) : ∀ i, i < 8 → InImage (activeA sc + BitVec.ofNat 64 i) :=
  fun i hi => by rw [activeA, ctx_off]; exact heapStatic_image (ctx_hs _ (by omega))

theorem jd_act0 {m : Memory} {M : BitVec 64} {sc : Nat} (hsc : sc < 48) (hA : Q772.RwN m (activeA sc) 8)
    (h0 : Q772.RwN m M 8) (h8 : Q772.RwN m (M + 8#64) 8)
    (hMni : ∀ y, y < 40 → ¬ InImage (M + BitVec.ofNat 64 y)) :
    U64At (mJD m M sc) (activeA sc) 0#64 := by
  have W1 : Q772.Wrote (fun _ => True) m (m.write64 (activeA sc) 0#64) :=
    Q772.Wrote.w64_q837l 0#64 (fun _ _ => trivial) hA
  have h1 : U64At (m.write64 (activeA sc) 0#64) (activeA sc) 0#64 := u64w hA
  have W2 : Q772.Wrote (MB M) (m.write64 (activeA sc) 0#64) ((m.write64 (activeA sc) 0#64).write64 M 0#64) :=
    Q772.Wrote.w64_q837l 0#64 (fun j hj => ⟨j, by omega, rfl⟩) (W1.rwN h0)
  have h2 := keepH W2 (fun a ⟨y, hy, he⟩ => he ▸ hMni y hy) (act_img' hsc) h1
  have W3 : Q772.Wrote (MB M) ((m.write64 (activeA sc) 0#64).write64 M 0#64)
      (((m.write64 (activeA sc) 0#64).write64 M 0#64).write64 (M + 8#64) 0#64) :=
    Q772.Wrote.w64_q837l 0#64 (fun j hj => ⟨8 + j, by omega, off8 M j⟩) ((W1.trans_q837l (W2.mono_q837l (fun _ _ => trivial))).rwN h8)
  have h3 := keepH W3 (fun a ⟨y, hy, he⟩ => he ▸ hMni y hy) (act_img' hsc) h2
  unfold mJD; exact h3

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem jw_sub {X : MallocngState} {M : BitVec 64} {sc : Nat} (hsc : sc < 48) {a : BitVec 64}
    (h : JW sc M a) : EW X M a ∨ ActW a := by
  rcases h with ⟨j, hj, he⟩ | ⟨y, hy, he⟩
  · exact Or.inr ⟨8 * sc + j, by omega, by rw [he, activeA, ctx_off, Nat.add_assoc]⟩
  · exact Or.inl (Or.inl (Or.inl ⟨y, by omega, he⟩))

/-- Words at `m0` survive `mJD`: free metas' words, ctx words off `active[sc]`. -/
theorem NC.jdF (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (hsc : g.sc < 48) {m0 : Memory}
    (WJ : Q772.Wrote (JW g.sc g.metaAddr) m0 (mJD m0 g.metaAddr g.sc))
    {f : BitVec 64} (hf : f ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing) {o : Nat} (ho : o + 8 ≤ 16)
    {w : BitVec 64} (h : U64At m0 (f + BitVec.ofNat 64 o) w) :
    U64At (mJD m0 g.metaAddr g.sc) (f + BitVec.ofNat 64 o) w := by
  obtain ⟨Fms, Mms, MF, -, -⟩ := V.fq
  refine bytesAt_wr WJ (fun i hi => ?_) h
  have hi' : i < 8 := by simp [leBytes64] at hi; omega
  rw [add_ofNat_add_q837l]
  exact jw_heap hsc Mms (Fms f hf) (by omega) (Or.inl (fun e => MF (e ▸ hf)))
    (hw_img V.hsi (c.msepW V) ⟨V.gW, V.wmem, rfl⟩ (Or.inr ⟨f, hf, o + i, by omega, rfl⟩))

theorem NC.jdC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (hsc : g.sc < 48) {m0 : Memory}
    (WJ : Q772.Wrote (JW g.sc g.metaAddr) m0 (mJD m0 g.metaAddr g.sc))
    {o : Nat} {bs : List (BitVec 8)} (ho : o + bs.length ≤ 0x3a0)
    (hn : o + bs.length ≤ 0x50 + 8 * g.sc ∨ 0x50 + 8 * g.sc + 8 ≤ o)
    (h : BytesAt m0 (mallocCtxAddr + BitVec.ofNat 64 o) bs) :
    BytesAt (mJD m0 g.metaAddr g.sc) (mallocCtxAddr + BitVec.ofNat 64 o) bs :=
  ctx_keep WJ (fun i hi => jw_ctx (c.mni V) (by omega) (by omega) hsc) h

theorem NC.postOD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (hsc : g.sc < 48) (hnm : g.nextMeta = g.metaAddr) (Vv : BitVec 64) {len : BitVec 64}
    (hlen : len.toNat = g.mapPages * 4096) (u : State)
    (hu : u.mem = gE (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc) g.sc Vv
      p.st.seq g.metaAddr (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0)
      (p.st.freeMetaRing.headD 0#64))
    (hos : u.os = (s b).os) (htp : u.tpidrEl0 = (s b).tpidrEl0) :
    let st' := postD p.st p.gPos p.idx req off g.metaAddr (p.st.usageByClass.set g.sc Vv)
      (seqN p.st.seq) (usL p.st.unmapSeq p.st.seq g.sc) g.sc
    StateInv st' ∧ AvailNotLazy u st' ∧ MExtraInv st' ∧ NoEmptyTrimmed st' ∧
      MBody env p.L st' p.rs p.fl u ∧ FreedMap env p.L p.st st' p.rs g.groupAddr len := by
  intro st'
  obtain ⟨hA1, WJ1, E1⟩ := c.evD V b (Q772.Wrote.refl _ _) hsc
  let m1 := gE (mJD (s b).mem g.metaAddr g.sc) g.sc Vv p.st.seq g.metaAddr (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64)
  let u1 : State := { s b with mem := m1 }
  have W1g : Q772.Wrote (EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr)
      (mJD (s b).mem g.metaAddr g.sc) u1.mem :=
    gE_wrote (⟨E1.hsc, E1.rC, E1.rM, E1.rF⟩ : ERw _ _ _ _) Vv p.st.seq E1.hP
  have W1 : Q772.Wrote (fun a => EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a ∨ ActW a)
      (s b).mem u1.mem :=
    (WJ1.mono_q837l (fun a h => jw_sub hsc h)).trans_q837l (W1g.mono_q837l (fun a h => Or.inl h))
  have hrep := (c.mb b).1
  have hctx := hrep.1
  have hl : p.st.usageByClass.length = 48 := by
    have := V.hsi.2.2.1; rw [V.w] at this; exact this
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  -- the ctx words through mJD
  have hhead0 : U64At (mJD (s b).mem g.metaAddr g.sc) (mallocCtxAddr + BitVec.ofNat 64 0x10)
      ((withUserSlot p.st p.gPos p.idx req off).freeMetaRing.headD 0#64) := by
    rw [V.eF]
    exact c.jdC V hsc WJ1 (by simp [leBytes64]) (by simp [leBytes64]; omega) hctx.2.2.2.1
  have husage0 : ∀ sc', sc' < 48 → U64At (mJD (s b).mem g.metaAddr g.sc)
      (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc')) (p.st.usageByClass.getD sc' 0#64) :=
    fun sc' h => c.jdC V hsc WJ1 (by simp [leBytes64]; omega) (by simp [leBytes64]; omega)
      (hctx.2.2.2.2.2.2.2.2.2.2.2.2.1 sc' h)
  have hus0 : ∀ i, i < 32 → BytesAt (mJD (s b).mem g.metaAddr g.sc)
      (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [p.st.unmapSeq.getD i 0#8] :=
    fun i h => c.jdC V hsc WJ1 (by simp; omega) (by simp; omega)
      (hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i h)
  have hfree0 : ∀ i (h : i < (withUserSlot p.st p.gPos p.idx req off).freeMetaRing.length),
      FreeMetaRep (mJD (s b).mem g.metaAddr g.sc) (withUserSlot p.st p.gPos p.idx req off).freeMetaRing i
        ((withUserSlot p.st p.gPos p.idx req off).freeMetaRing[i]'h) := by
    intro i h
    have hm := List.getElem_mem h
    have e := V.eF
    have h' : i < p.st.freeMetaRing.length := by rw [← e]; exact h
    obtain ⟨r1, r2⟩ := hrep.2.2.1 i h'
    have ee : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing[i]'h = p.st.freeMetaRing[i]'h' := by
      simp only [e]
    rw [ee] at hm ⊢
    rw [e]
    have hm' : p.st.freeMetaRing[i] ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := by
      rw [e]; exact List.getElem_mem h'
    refine ⟨?_, ?_⟩
    · have := c.jdF V hsc WJ1 hm' (o := 0) (by omega) (by rw [BitVec.add_zero]; exact r1)
      rwa [BitVec.add_zero] at this
    · exact c.jdF V hsc WJ1 hm' (o := 8) (by omega) r2
  have hfree := gE_free E1 Vv p.st.seq Fms Mms MF Fnd Fnz hfree0 (by rw [V.eF]) (by rw [V.eF]; intro _; rfl) rfl
  rw [V.eF] at hfree
  have hrep1 : MRep u1 st' := by
    refine V.mrepD (c.msepW V) g.sc hrep W1 ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl
    · intro sc' hsc'
      have hnA : ∀ i, i < 8 → ¬ EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr
          (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc') + BitVec.ofNat 64 i) := by
        intro i hi
        rw [ctx_off]
        exact ew_img V.hsi (c.msepW V) ⟨V.gW, V.wmem, rfl⟩ (heapStatic_image (ctx_hs _ (by omega)))
          (ctx_notCW _ (by omega) (by omega))
      by_cases e : sc' = g.sc
      · subst e
        rw [V.ahmD0]
        exact bytesAt_wr W1g (fun i hi => hnA i (by simpa [leBytes64] using hi))
          (jd_act0 hsc hA1 (fun i hi => (c.evW V b (Q772.Wrote.refl _ _) hsc).rM i (by omega))
            (fun i hi => by rw [off8]; exact (c.evW V b (Q772.Wrote.refl _ _) hsc).rM _ (by omega)) (c.mni V))
      · rw [V.ahmD hsc hnm e]
        refine bytesAt_wr W1g (fun i hi => hnA i (by simpa [leBytes64] using hi)) ?_
        refine c.jdC V hsc WJ1 (by simp [leBytes64]; omega) ?_ (c.actS b hsc')
        simp [leBytes64]; omega
    · have := gE_head E1 Vv p.st.seq (by rw [V.eF]) Fnz (by have := hhead0; rw [V.eF] at this ⊢; exact this)
      rw [V.eF] at this; exact this
    · intro sc' hsc'
      exact gE_usage E1 Vv p.st.seq hl husage0 hsc'
    · intro i hi
      rw [usL_get _ _ _ hi]
      exact gE_us E1 Vv p.st.seq hus0 hi
    · exact gE_seq E1 Vv p.st.seq
    · intro i hi; exact hfree i hi
  have hpv1 : ∀ a, u1.mem.perm a = (s b).mem.perm a ∧ u1.mem.vmMeta a = (s b).mem.vmMeta a :=
    fun a => ⟨W1.perm a, W1.vm a⟩
  have himg1 : ∀ a, InImage a → ¬ HeapStatic a → u1.mem.read8 a = (s b).mem.read8 a := by
    intro a ha hn
    refine W1.rd a (fun hw => ?_)
    rcases hw with (hh | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · exact hw_img V.hsi (c.msepW V) ⟨V.gW, V.wmem, rfl⟩ hh ha
    · exact hn (ctx_hs _ (by omega))
    · exact hn (ctx_hs _ (by omega))
  have P1 := postDp c V b hmp hfull hsc hnm (by rw [List.length_set]; exact hl) (usL_len _ _ _) hrep1
    hpv1 himg1 hlen
  -- the frame on top
  have WF := c.frw V b
  obtain ⟨hAF, WJF, EF⟩ := c.evD V b WF hsc
  have W2g := gE_wrote (⟨EF.hsc, EF.rC, EF.rM, EF.rF⟩ : ERw _ _ _ _) Vv p.st.seq EF.hP
  rw [← hu] at W2g
  have hF : HeapFrame env p.L u1 u := by
    refine ⟨fun a => ?_, fun a hl ho _ => ?_, by rw [hos], by rw [hos],
      by show u.os.physMemAvail = (s b).os.physMemAvail; rw [hos], htp⟩
    · exact ⟨(((W2g.perm a).trans (WJF.perm a)).trans (WF.perm a)).trans (W1.perm a).symm,
        (((W2g.vm a).trans (WJF.vm a)).trans (WF.vm a)).trans (W1.vm a).symm⟩
    · rw [hu]
      exact gE_congr (mJD_congr (WF.rd a (fun hw => ho ((c.win V).2 b a hw).2.2.2)) _ _) _ _ _ _ _ _ _
  have hB := mbody_frame P1.1 P1.2.2.2.2.1 hF
  exact ⟨P1.1, Q812X4.availNotLazy_pv P1.2.1 hF.1, P1.2.2.1, P1.2.2.2.1, hB, P1.2.2.2.2.2⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R33
/-!
# q812 `nontrivial_free` (Brief S): `JDH`, `NC.tailOD` and the obligation `OD` (`next = m`)
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The words `mJD` and the tail read, on the frame memory after `mJD`. -/
theorem NC.jdWords (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (hsc : g.sc < 48) (b : Bool) :
    let m0 := mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc
    U64At m0 (g.metaAddr + 32#64) (Q812C.zF g) ∧
    BytesAt m0 (mallocCtxAddr + 0x390#64) [p.st.seq] ∧
    U64At m0 (g.metaAddr + 16#64) g.groupAddr ∧
    U64At m0 (mallocCtxAddr + BitVec.ofNat 64 0x10) (p.st.freeMetaRing.headD 0#64) ∧
    (p.st.freeMetaRing.headD 0#64 ≠ 0#64 →
      U64At m0 (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0)) ∧
    U64At m0 (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64) := by
  intro m0
  have WF := c.frw V b
  obtain ⟨hAF, WJF, EF⟩ := c.evD V b WF hsc
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  have hrep := (c.mb b).1
  have hM : ∀ o, 16 ≤ o → o + 8 ≤ 40 → ∀ {w}, U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      (g.metaAddr + BitVec.ofNat 64 o) w → U64At m0 (g.metaAddr + BitVec.ofNat 64 o) w :=
    fun o h1 h2 w h => bytesAt_wr WJF (fun i hi => by
      have hi' : i < 8 := by simp [leBytes64] at hi; omega
      rw [add_ofNat_add_q837l]
      exact jw_heap hsc Mms Mms (by omega) (Or.inr (by omega)) (c.mni V _ (by omega))) h
  have hz := hM 32 (by omega) (by omega) (c.meta V b).1
  have hseq0 : BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + 0x390#64)
      [p.st.seq] :=
    bytesAt_wr WF (fun i hi => by
      simp at hi; subst hi; rw [BitVec.add_zero]
      exact c.ewWin V b (Or.inr ⟨0x390, Or.inr (Or.inr rfl), rfl⟩)) hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hseq : BytesAt m0 (mallocCtxAddr + 0x390#64) [p.st.seq] := by
    rw [c390] at hseq0 ⊢
    exact c.jdC V hsc WJF (by simp) (by simp; omega) hseq0
  have hgr := hrep.2.2.2.1 g V.mem
  have hg0 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 16#64) g.groupAddr :=
    bytesAt_wr WF (fun i hi => c.metaWin' V 16 (n := 8) (by omega) i (by simpa [leBytes64] using hi))
      hgr.2.2.1
  have hg := hM 16 (by omega) (by omega) hg0
  have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
  have hh0 : U64At m0 (mallocCtxAddr + BitVec.ofNat 64 0x10) (p.st.freeMetaRing.headD 0#64) := by
    have := hrep.1.2.2.2.1
    rw [e10] at this
    exact c.jdC V hsc WJF (by simp [leBytes64]) (by simp [leBytes64]; omega)
      (c.ctx64 V b (by omega) this)
  have hw0 : p.st.freeMetaRing.headD 0#64 ≠ 0#64 →
      U64At m0 (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) := by
    intro hH
    have hl := headD_ne_nil hH
    have hw := (hrep.2.2.1 0 hl).1
    rw [getElem0_headD hl] at hw
    have hHX : p.st.freeMetaRing.headD 0#64 ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := by
      rw [V.eF]; exact (head_last_mem hH).2
    have hw1 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (p.st.freeMetaRing.headD 0#64)
        (ringPrev p.st.freeMetaRing 0) :=
      bytesAt_wr WF (fun i hi => c.ewWin V b (Or.inl (Or.inr ⟨_, hHX, i, by simp [leBytes64] at hi; omega, rfl⟩))) hw
    have := c.jdF V hsc WJF hHX (o := 0) (by omega) (by rw [BitVec.add_zero]; exact hw1)
    rwa [BitVec.add_zero] at this
  have hU : U64At m0 (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64) :=
    c.jdC V hsc WJF (by simp [leBytes64]; omega) (by simp [leBytes64]; omega)
      (c.ctx64 V b (by omega) (hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc hsc))
  exact ⟨hz, hseq, hg, hh0, hw0, hU⟩

theorem NC.jdh (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (hsc : g.sc < 48)
    (hnm : g.nextMeta = g.metaAddr) :
    JDH (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g g.metaAddr
      (p.st.usageByClass.getD g.sc 0#64) := by
  have hAct : ∀ b, U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (activeA g.sc) g.metaAddr :=
    fun b => by
      have := c.ctx64 V b (j := 0x50 + 8 * g.sc) (by omega) (c.actS b hsc)
      rw [V.ahmG hsc hnm] at this; exact this
  have E0 := fun b => c.evW V b (c.frw V b) hsc
  have rA := fun b => (c.evD V b (c.frw V b) hsc).1
  refine ⟨fun b => Q812C.u64_read (hAct b), rA, fun b i hi => (E0 b).rM i (by omega),
    fun b i hi => by rw [off8]; exact (E0 b).rM _ (by omega), fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => Q812C.u64_read (c.jdWords V hsc b).2.2.2.2.2,
    fun b => Q812C.rwN_of (c.jdWords V hsc b).2.2.2.2.2 8 (by simp [leBytes64])⟩
  · exact Q812C.u64_read (jd_act0 hsc (rA b) (fun i hi => (E0 b).rM i (by omega))
      (fun i hi => by rw [off8]; exact (E0 b).rM _ (by omega)) (c.mni V))
  · have := Q812C.u64_low (c.jdWords V hsc b).1
    exact ⟨this.1, this.2.1⟩
  · have := Q812C.u64_low (c.jdWords V hsc b).1
    exact ⟨this.2.2.1, this.2.2.2⟩

/-- TailH for the `next = m` join. -/
theorem NC.tailOD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (hsc : g.sc < 48) (hnm : g.nextMeta = g.metaAddr) (Vv : BitVec 64) :
    ∃ w A, TailH env p s (fun b => (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
      (usageA g.sc) Vv) g g.metaAddr p.st.seq (p.st.freeMetaRing.headD 0#64)
      (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64) w A := by
  obtain ⟨_, _, _, _, _, hli, _, hfr, hsc9, _, _, hmpw, _⟩ := V.vs.wf
  have hli' : g.lastIdx < 32 := hli
  have hfr' : g.freeable = true := hfr
  have hsc' : g.sc < 64 := by omega
  have hmp40 : g.mapPages < 2 ^ 40 := by
    have h : g.groupAddr.toNat + g.mapPages * 4096 ≤ PURE_USER_VA_LIMIT := (hmpw hmp).2.2.2.2
    unfold PURE_USER_VA_LIMIT at h
    omega
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  have EF := fun (b : Bool) => (c.evD V b (c.frw V b) hsc).2.2
  have WJF := fun (b : Bool) => (c.evD V b (c.frw V b) hsc).2.1
  have W2 : ∀ b, Q772.Wrote (EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr)
      (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc)
      (gE (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc) g.sc Vv p.st.seq
        g.metaAddr (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0)
        (p.st.freeMetaRing.headD 0#64)) :=
    fun b => gE_wrote (⟨(EF b).hsc, (EF b).rC, (EF b).rM, (EF b).rF⟩ : ERw _ _ _ _) Vv p.st.seq (EF b).hP
  have WC := fun (b : Bool) => ((WJF b).mono_q837l (fun a h => Or.inl h)).trans_q837l ((W2 b).mono_q837l (fun a h => Or.inr h))
  have hJWin : ∀ (b : Bool) a, JW g.sc g.metaAddr a ∨ EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a →
      ¬ Win (s false).sp 0x20 a := by
    intro b a h
    rcases h with (⟨j, hj, rfl⟩ | ⟨y, hy, rfl⟩) | h
    · rw [activeA, ctx_off]; exact c.ctxW V b _ (by omega)
    · exact c.metaWin V (by omega)
    · exact c.ewWin V b h
  have FR := fun (b : Bool) => c.frRdA V b (hJWin b) (WC b)
  have R1 := fun (b : Bool) => tR1G (EF b) Vv p.st.seq (c.jdWords V hsc b).1 (c.jdWords V hsc b).2.1
    (c.jdWords V hsc b).2.2.1
  have R2 := fun (b : Bool) => tR2G (EF b) Vv p.st.seq Fms Mms MF (c.jdWords V hsc b).2.2.2.1
    (c.jdWords V hsc b).2.2.2.2.1
  refine ⟨⟨postD p.st p.gPos p.idx req off g.metaAddr (p.st.usageByClass.set g.sc Vv)
      (seqN p.st.seq) (usL p.st.unmapSeq p.st.seq g.sc) g.sc, p.rs, p.gPos, p.idx⟩,
    fun b a => Win (s false).sp 0x20 a ∨ (JW g.sc g.metaAddr a ∨
      EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a),
    { h32 := (c.win V).1, hli := hli', hsc := hsc', hfr := hfr', hmp := hmp, hmp40 := hmp40,
      hF := fun b => (R1 b).1.1
      hq := fun b => (R1 b).1.2.1
      hus := fun _ b j hj => (R1 b).1.2.2.1 j hj
      hrec := fun h1 h2 b => (R1 b).1.2.2.2 h1 h2
      hF2 := fun b => (R1 b).2.1
      hG := fun b => (R1 b).2.2.1
      r0 := fun b => (R1 b).2.2.2.1
      r8 := fun b => (R1 b).2.2.2.2.1
      r16 := fun b => (R1 b).2.2.2.2.2.1
      r24 := fun b => (R1 b).2.2.2.2.2.2.1
      r32 := fun b => (R1 b).2.2.2.2.2.2.2
      hH := fun b => (R2 b).1
      rH := fun h b => (R2 b).2.1 h
      hP := fun h b => (R2 b).2.2.1 h
      rP := fun h b => (R2 b).2.2.2.1 h
      hH' := fun h b => (R2 b).2.2.2.2.1 h
      rH' := fun h b => (R2 b).2.2.2.2.2 h
      hfr' := fun b o ho => (WC b).rwN (c.frRw V b o ho)
      hf0 := fun b => (FR b).1
      hf8 := fun b => (FR b).2.1
      hf16 := fun b => (FR b).2.2.1
      hf24 := fun b => (FR b).2.2.2
      hW := fun b => ((c.frw V b).mono_q837l (fun _ h => Or.inl h)).trans_q837l ((WC b).mono_q837l (fun _ h => Or.inr h))
      hA := fun b a h => by
        rcases h with h | (⟨j, hj, rfl⟩ | ⟨y, hy, rfl⟩) | h
        · exact c.winA V b h
        · exact c.lwA V b (Or.inr ⟨8 * g.sc + j, by omega, by rw [activeA, ctx_off, Nat.add_assoc]⟩)
        · exact c.ewA V b (Or.inl (Or.inl ⟨y, by omega, rfl⟩))
        · exact c.ewA V b h
      hML := fun a ha => gE_congr (mJD_congr (c.frML V a ha) _ _) _ _ _ _ _ _ _
      hrs := rfl
      hPost := fun b u hu hos htp => c.postOD V b hmp hfull hsc hnm Vv
        (zF_page52 hli' hsc' hfr' hmp40) u hu hos htp }⟩

end

theorem od_all (k : State → State) : OD k := by
  intro env p s g h3 req off J h48 hmp hnm
  obtain ⟨c, V, hfull, -, -⟩ := J
  obtain ⟨w, A, T⟩ := c.tailOD V hmp hfull h48 hnm
    (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))
  exact ⟨_, _, _, _, _, w, A, c.jdh V h48 hnm, T⟩

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R34
/-!
# q812 `nontrivial_free` (Brief S): the published statement from `JAz` and `OC`

`OB` (`ob_all`), `OD` (`od_all`) and `OE` (`oe_all`) are proved; what is left is the nested case
`JAz` and the `next ∉ {0, m}` join `OC`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

namespace Q812NF

/-- The published statement's type from the nested case and the ring-dequeue join. -/
theorem nf_of_zc (h : ∀ k, Arm64Ct.KernelOk k → JAz k ∧ OC k) :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
        (Arm64Ct.kernelProgram k) 0x100b320#64
        (fun (p : MArgs) s =>
          Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧
            MSecPre env p s ∧
          ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧
          ∃ g, p.st.groups[p.gPos]? = some g ∧ s.regs.read 0 = g.metaAddr ∧
            s.regs.read 1 = BitVec.ofNat 64 p.idx ∧ StackOk p.stackLo (ntFreeStack g.sc) s)
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5 ∨ i = 1#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
          s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
          w.rs = p.rs ∧
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
          MBody env p.L w.st p.rs p.fl s ∧
          FreedMap env p.L p.st w.st p.rs (s.regs.read 0) (s.regs.read 1)) :=
  nf_of_obl_q837l (fun k hk => ⟨(h k hk).1, ob_all k, (h k hk).2, od_all k, oe_all k⟩)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R35
/-!
# q812 `nontrivial_free` (Brief S): rings with one member erased

`ringNext_erase`, `ringPrev_erase`: the neighbours in `A.eraseIdx i` of the entry at position `j`
(position `oj` in `A`): those of `A`, except that the entry before `i` now points to `i`'s next
and the entry after `i` to `i`'s prev.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false

namespace Q812NF

theorem getD_eraseIdx {α : Type} (l : List α) (i k : Nat) (d : α) :
    (l.eraseIdx i).getD k d = if k < i then l.getD k d else l.getD (k + 1) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  split <;> rfl

theorem mod_cases {x m : Nat} (hx : x ≤ m) (hm : 0 < m) :
    (x < m ∧ x % m = x) ∨ (x = m ∧ x % m = 0) := by
  by_cases h : x < m
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · have e : x = m := by omega
    exact Or.inr ⟨e, by rw [e, Nat.mod_self]⟩

theorem pred_cases {i n : Nat} (hi : i < n) :
    (i = 0 ∧ (i + n - 1) % n = n - 1) ∨ (0 < i ∧ (i + n - 1) % n = i - 1) := by
  by_cases h : i = 0
  · subst h; exact Or.inl ⟨rfl, by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [show i + n - 1 = (i - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem ringNext_erase {A : List (BitVec 64)} {i j : Nat} (hn : 2 ≤ A.length) (hi : i < A.length)
    (hj : j < A.length - 1) :
    ringNext (A.eraseIdx i) j =
      if (if j < i then j else j + 1) = (i + A.length - 1) % A.length then ringNext A i
      else ringNext A (if j < i then j else j + 1) := by
  have hl : (A.eraseIdx i).length = A.length - 1 := by rw [List.length_eraseIdx, if_pos hi]
  unfold ringNext
  rw [isEmpty_ne (by omega), isEmpty_ne (by omega), hl]
  simp only [Bool.false_eq_true, if_false]
  rw [getD_eraseIdx]
  generalize A.length = n at *
  rcases pred_cases hi with ⟨h3, e3⟩ | ⟨h3, e3⟩ <;> rw [e3] <;>
  rcases mod_cases (x := j + 1) (m := n - 1) (by omega) (by omega) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rw [e1] <;>
  rcases mod_cases (x := i + 1) (m := n) (by omega) (by omega) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e2] <;>
  by_cases h4 : j < i <;> simp only [h4, if_true, if_false]
  all_goals
    try rw [Nat.mod_eq_of_lt (show j + 1 < n by omega)]
  all_goals
    try (rcases mod_cases (x := j + 1 + 1) (m := n) (by omega) (by omega) with ⟨h5, e5⟩ | ⟨h5, e5⟩ <;>
      rw [e5])
  all_goals (repeat' split)
  all_goals first | rfl | omega | exact congrArg (fun k => A.getD k 0#64) (by omega)

theorem ringPrev_erase {A : List (BitVec 64)} {i j : Nat} (hn : 2 ≤ A.length) (hi : i < A.length)
    (hj : j < A.length - 1) :
    ringPrev (A.eraseIdx i) j =
      if (if j < i then j else j + 1) = (i + 1) % A.length then ringPrev A i
      else ringPrev A (if j < i then j else j + 1) := by
  have hl : (A.eraseIdx i).length = A.length - 1 := by rw [List.length_eraseIdx, if_pos hi]
  unfold ringPrev
  rw [isEmpty_ne (by omega), isEmpty_ne (by omega), hl]
  simp only [Bool.false_eq_true, if_false]
  rw [getD_eraseIdx]
  generalize A.length = n at *
  rcases pred_cases hi with ⟨h3, e3⟩ | ⟨h3, e3⟩ <;> rw [e3] <;>
  rcases pred_cases (i := j) (n := n - 1) (by omega) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rw [e1] <;>
  rcases mod_cases (x := i + 1) (m := n) (by omega) (by omega) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e2] <;>
  by_cases h4 : j < i <;> simp only [h4, if_true, if_false]
  all_goals
    try (rcases pred_cases (i := j + 1) (n := n) (by omega) with ⟨h5, e5⟩ | ⟨h5, e5⟩ <;> rw [e5])
  all_goals
    try (rcases pred_cases (i := j) (n := n) (by omega) with ⟨h5, e5⟩ | ⟨h5, e5⟩ <;> rw [e5])
  all_goals (repeat' split)
  all_goals first | rfl | omega | exact congrArg (fun k => A.getD k 0#64) (by omega)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R36
/-!
# q812 `nontrivial_free` (Brief S): the survivors after an unlink from a ring with other groups

`fixC Pv N hd x`: the group with meta `N` gets `prev := Pv`, the one with meta `Pv` gets
`next := N`, and (when the freed group headed its ring, `hd`) the group with meta `N` is
activated (`avail := act &&& freed`, `freed &&&= ~act`). `act_*`: the activation's mask facts.
`wf_upd`: `GroupWf` of a group with new links and masks, given the mask facts.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem nact32 : ∀ ai, ai < 32 → 0#32 - 2#32 <<< ai = ~~~(actM ai) := by decide

theorem actM_bit {ai : Nat} (h : ai < 32) (j : Nat) : (actM ai).getLsbD j = decide (j < ai + 1) := by
  rw [← BitVec.testBit_toNat, show actM ai = 2#32 <<< ai - 1#32 from rfl, all_ones32 ai h,
    Nat.testBit_two_pow_sub_one]

section
variable {ai : Nat} {F : BitVec 32}

theorem act_and (h : ai < 32) : (actM ai &&& F) &&& (F &&& (0#32 - 2#32 <<< ai)) = 0#32 := by
  rw [nact32 ai h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
  cases (actM ai).getLsbD j <;> cases F.getLsbD j <;> simp [hj]

theorem act_or (h : ai < 32) : (actM ai &&& F) ||| (F &&& (0#32 - 2#32 <<< ai)) = F := by
  rw [nact32 ai h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not]
  cases (actM ai).getLsbD j <;> cases F.getLsbD j <;> simp [hj]

theorem act_lt (h : ai < 32) : (actM ai &&& F).toNat < 2 ^ (ai + 1) := by
  rw [BitVec.toNat_and]
  have := Nat.and_le_left (n := (actM ai).toNat) (m := F.toNat)
  have e : (actM ai).toNat = 2 ^ (ai + 1) - 1 := all_ones32 ai h
  have : 0 < 2 ^ (ai + 1) := Nat.two_pow_pos _
  omega

theorem act_le : (F &&& (0#32 - 2#32 <<< ai)).toNat ≤ F.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_left

theorem act_hi (h : ai < 32) {j : Nat} (hj : ai < j) :
    (F &&& (0#32 - 2#32 <<< ai)).getLsbD j = F.getLsbD j := by
  rw [nact32 ai h, BitVec.getLsbD_and, BitVec.getLsbD_not, actM_bit h]
  by_cases h32 : j < 32
  · simp [h32, show ¬ j < ai + 1 by omega]
  · simp [BitVec.getLsbD_of_ge F j (by omega)]

theorem act_nz (h : ai < 32) (hn : (actM ai &&& F) ≠ 0#32 ∨ (F &&& (0#32 - 2#32 <<< ai)) ≠ 0#32) :
    F ≠ 0#32 := by
  rintro rfl
  simp at hn

end

/-- `GroupWf` of `x` with new links and masks. -/
theorem wf_upd {X Y : MallocngState} {x : GroupDesc} (hwf : GroupWf X x) {p n : BitVec 64}
    {a f : BitVec 32} (hng : Y.nextGroupId = X.nextGroupId) (hma : Y.metaAreas = X.metaAreas)
    (hna : Y.nextAllocId = X.nextAllocId)
    (hor : (a ||| f) = (x.availMask ||| x.freedMask)) (hand : a &&& f = 0#32)
    (ha : a.toNat < 2 ^ (x.activeIdx + 1)) (hf : f.toNat < 2 ^ (x.lastIdx + 1))
    (hfb : ∀ j, x.activeIdx < j → j ≤ x.lastIdx → f.getLsbD j = true)
    (hnz : a ≠ 0#32 ∨ f ≠ 0#32 → x.availMask ≠ 0#32 ∨ x.freedMask ≠ 0#32)
    (hback : ∀ g2 ∈ Y.groups, ∃ z ∈ X.groups, z.groupId = g2.groupId ∧ z.sc = g2.sc ∧
      z.activeIdx = g2.activeIdx ∧ z.lastIdx = g2.lastIdx)
    (hfwd : ∀ cg ∈ X.groups, cg.mapPages = 0 → ∃ cg' ∈ Y.groups, cg'.groupId = cg.groupId ∧
      cg'.sc = cg.sc ∧ cg'.mapPages = cg.mapPages ∧ cg'.parentSlot = cg.parentSlot ∧
      cg'.nestingDepth = cg.nestingDepth ∧ cg'.groupAddr = cg.groupAddr ∧
      cg'.nestedBytes = cg.nestedBytes) :
    GroupWf Y { x with prevMeta := p, nextMeta := n, availMask := a, freedMask := f } := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24⟩ := hwf
  have hwf : GroupWf X x := ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16,
    d17, d18, d19, d20, d21, d22, d23, d24⟩
  refine ⟨by rw [hng]; exact d1, d2, by rw [hma]; exact d3, d4, d5, d6, d7, d8, d9, d10, d11, d12,
    d13, fun h1 h2 => d14 h1 (hnz h2), d15, d16, d17, hand, ha,
    Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (n := 2) (by omega)
      (show x.activeIdx + 1 ≤ x.lastIdx + 1 by omega)), hf, hfb, ?_, ?_⟩
  · intro h1 h2 g2 hg2 h3 h4
    obtain ⟨z, hz, e1, e2, e3, e4⟩ := hback g2 hg2
    rw [← e1]
    exact d23 h1 h2 z hz (by rw [e2]; exact h3) (by rw [e3, e4]; exact h4)
  · intro j hj
    show SC Y { x with prevMeta := p, nextMeta := n, availMask := a, freedMask := f } j
      (((a ||| f).getLsbD j) || decide (x.activeIdx < j)) (x.slots[j]'hj)
    rw [hor]
    have hs := sc_of hwf j hj
    unfold SC at hs ⊢
    split at hs
    · exact hs
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
      exact ⟨a1, by rw [hna]; exact a2, a3, a4, a5, a6⟩
    · obtain ⟨a1, a2, a3, a4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := hs
      obtain ⟨cg', hcg', e1, e2, e3, e4, e5, e6, e7⟩ := hfwd cg hcg c3
      exact ⟨a1, a2, a3, a4, cg', hcg', by rw [e1]; exact c1, by rw [e2]; exact c2,
        by rw [e3]; exact c3, by rw [e4]; exact c4, by rw [e5]; exact c5, by rw [e6]; exact c6,
        by rw [e7]; exact c7⟩

theorem fixC_eq (Pv N : BitVec 64) (hd : Bool) (x : GroupDesc) :
    fixC Pv N hd x = { x with prevMeta := (fixC Pv N hd x).prevMeta, nextMeta := (fixC Pv N hd x).nextMeta, availMask := (fixC Pv N hd x).availMask, freedMask := (fixC Pv N hd x).freedMask } := rfl

/-- `GroupWf` of a survivor after `fixC`; the activated group had `avail = 0`. -/
theorem wf_fixC {X Y : MallocngState} {x : GroupDesc} (hwf : GroupWf X x) (Pv N : BitVec 64)
    (hd : Bool) (hng : Y.nextGroupId = X.nextGroupId) (hma : Y.metaAreas = X.metaAreas)
    (hna : Y.nextAllocId = X.nextAllocId)
    (h0 : hd = true → x.metaAddr = N → x.availMask = 0#32)
    (hback : ∀ g2 ∈ Y.groups, ∃ z ∈ X.groups, z.groupId = g2.groupId ∧ z.sc = g2.sc ∧
      z.activeIdx = g2.activeIdx ∧ z.lastIdx = g2.lastIdx)
    (hfwd : ∀ cg ∈ X.groups, cg.mapPages = 0 → ∃ cg' ∈ Y.groups, cg'.groupId = cg.groupId ∧
      cg'.sc = cg.sc ∧ cg'.mapPages = cg.mapPages ∧ cg'.parentSlot = cg.parentSlot ∧
      cg'.nestingDepth = cg.nestingDepth ∧ cg'.groupAddr = cg.groupAddr ∧
      cg'.nestedBytes = cg.nestedBytes) :
    GroupWf Y (fixC Pv N hd x) := by
  rw [fixC_eq]
  have hli : x.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hai : x.activeIdx ≤ x.lastIdx := hwf.2.2.2.2.2.2.1
  have hand0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ha0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfb0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases hc : hd = true ∧ x.metaAddr = N
  · have hav := h0 hc.1 hc.2
    have ea : (fixC Pv N hd x).availMask = actM x.activeIdx &&& x.freedMask := if_pos hc
    have ef : (fixC Pv N hd x).freedMask = x.freedMask &&& (0#32 - 2#32 <<< x.activeIdx) := if_pos hc
    rw [ea, ef]
    refine wf_upd hwf hng hma hna ?_ (act_and (by omega)) (act_lt (by omega))
      (Nat.lt_of_le_of_lt act_le hf0) (fun j h1 h2 => by rw [act_hi (by omega) h1]; exact hfb0 j h1 h2)
      (fun h => Or.inr (act_nz (by omega) h)) hback hfwd
    rw [act_or (by omega), hav, BitVec.zero_or]
  · have ea : (fixC Pv N hd x).availMask = x.availMask := if_neg hc
    have ef : (fixC Pv N hd x).freedMask = x.freedMask := if_neg hc
    rw [ea, ef]
    exact wf_upd hwf hng hma hna rfl hand0 ha0 hf0 hfb0 id hback hfwd

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R37
/-!
# q812 `nontrivial_free` (Brief S): the model for `next ∉ {0, m}`

`CI X i y ri`: group `y` (position `i`) is entry `ri` of its ring, which has another member.
`stC X i M y ri`: `y` erased, the survivors relinked/activated by `fixC`, `y` erased from its
ring, `M` pushed on the free-meta ring. Basic facts: membership, ids, metas, `fmeta`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat} {M : BitVec 64}

theorem CI.R_eq (C : CI X i y ri) : cR X y = X.activeRings[y.sc]'C.hsc := by
  simp [cR, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem C.hsc]

theorem CI.ring (C : CI X i y ri) : RingOk X y.sc (cR X y) := by
  rw [C.R_eq]; exact si_ring C.hsi y.sc C.hsc

theorem CI.yl (C : CI X i y ri) : y ∈ X.groups := List.mem_of_getElem? C.hy

/-- Groups of the ring by entry. -/
theorem CI.grp (C : CI X i y ri) {gid : Nat} (h : gid ∈ cR X y) :
    ∃ g ∈ X.groups, g.groupId = gid ∧ g.sc = y.sc := C.ring.2.1 gid h

theorem CI.A_get (C : CI X i y ri) {k : Nat} (hk : k < (cR X y).length) {g : GroupDesc}
    (hg : g ∈ X.groups) (e : g.groupId = (cR X y)[k]) :
    (cA X y)[k]'(by rw [C.A_len]; exact hk) = g.metaAddr := by
  simp only [cA, List.getElem_map]
  rw [← e]; exact fmeta_mem (si_ids C.hsi) hg

theorem CI.A_nodup (C : CI X i y ri) : (cA X y).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  refine C.ring.1.imp_of_mem (fun {a b} ha hb hne e => hne ?_)
  obtain ⟨g, hg, e1, -⟩ := C.grp ha
  obtain ⟨g', hg', e1', -⟩ := C.grp hb
  rw [← e1, ← e1', fmeta_mem (si_ids C.hsi) hg, fmeta_mem (si_ids C.hsi) hg'] at e
  rw [← e1, ← e1', nodup_map_inj (si_metas' C.hsi) hg hg' e]

theorem CI.links (C : CI X i y ri) : y.prevMeta = cPv X y ri ∧ y.nextMeta = cN X y ri :=
  C.ring.2.2.2 ri C.hri y C.yl C.hR.symm

theorem mem_stC {g : GroupDesc} (C : CI X i y ri) :
    g ∈ (stC X i M y ri).groups ↔ ∃ z ∈ X.groups, z ≠ y ∧ fixC (cPv X y ri) (cN X y ri) (decide (ri = 0)) z = g := by
  have hmem := fun {g : GroupDesc} => mem_erase_iff' GroupDesc.metaAddr C.hy (si_metas' C.hsi) (g := g)
  show g ∈ (X.groups.eraseIdx i).map _ ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, (hmem.1 hz).2, (hmem.1 hz).1, rfl⟩
  · rintro ⟨z, hz, hne, rfl⟩
    exact ⟨z, hmem.2 ⟨hne, hz⟩, rfl⟩

theorem stC_map {β : Type} (f : GroupDesc → β)
    (hf : ∀ x, f (fixC (cPv X y ri) (cN X y ri) (decide (ri = 0)) x) = f x) :
    (stC X i M y ri).groups.map f = (X.groups.eraseIdx i).map f := by
  show ((X.groups.eraseIdx i).map _).map f = _
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => hf x)

theorem fmeta_stC (C : CI X i y ri) {gid : Nat} (hne : gid ≠ y.groupId) :
    fmeta (stC X i M y ri) gid = fmeta X gid := by
  unfold fmeta
  rw [show (stC X i M y ri).groups = (X.groups.eraseIdx i).map
      (fixC (cPv X y ri) (cN X y ri) (decide (ri = 0))) from rfl, List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == gid) ∘ fixC (cPv X y ri) (cN X y ri) (decide (ri = 0))) =
      (fun x => x.groupId == gid) := rfl
  rw [this]
  have hp : (y.groupId == gid) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => hne h.symm
  rw [find_erase (p := fun x => x.groupId == gid) C.hy hp]
  cases X.groups.find? (fun x => x.groupId == gid) <;> rfl

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R38
/-!
# q812 `nontrivial_free` (Brief S): the ring of the freed group after the unlink

`CI.ringSelf`: `RingOk` of `stC` for ring `y.sc` with `y`'s entry erased: the survivors keep their
links except the neighbours (`ringNext_erase`/`ringPrev_erase` match `fixC`), and the non-heads
keep `avail = 0`, `freed ≠ 0` (the activated group is the new head).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem map_eraseIdx' {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.map_append,
    List.map_take, List.map_drop]

theorem eidx_get {α : Type} {l : List α} {i j : Nat} (hi : i < l.length)
    (hj : j < (l.eraseIdx i).length) :
    (l.eraseIdx i)[j] = l[if j < i then j else j + 1]'(by
      rw [List.length_eraseIdx, if_pos hi] at hj; split <;> omega) := by
  rw [List.getElem_eraseIdx]
  by_cases h : j < i <;> simp [h]

theorem eidx_get' {α : Type} {l : List α} {i j : Nat} (hi : i < l.length)
    (hj : j < (l.eraseIdx i).length) :
    ∃ o, ∃ ho : o < l.length, (l.eraseIdx i)[j] = l[o] ∧ o = if j < i then j else j + 1 :=
  ⟨_, _, eidx_get hi hj, rfl⟩

theorem ringNext_get {A : List (BitVec 64)} (hn : 0 < A.length) (k : Nat) :
    ringNext A k = A[(k + 1) % A.length]'(Nat.mod_lt _ hn) := by
  unfold ringNext
  rw [isEmpty_ne hn]
  simp only [Bool.false_eq_true, if_false]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hn)]

theorem ringPrev_get {A : List (BitVec 64)} (hn : 0 < A.length) (k : Nat) :
    ringPrev A k = A[(k + A.length - 1) % A.length]'(Nat.mod_lt _ hn) := by
  unfold ringPrev
  rw [isEmpty_ne hn]
  simp only [Bool.false_eq_true, if_false]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hn)]

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat} {M : BitVec 64}

/-- A group's meta is ring entry `p` iff the group is entry `p`. -/
theorem CI.meta_iff (C : CI X i y ri) {z : GroupDesc} (hz : z ∈ X.groups) {o : Nat}
    (ho : o < (cR X y).length) (e : z.groupId = (cR X y)[o]) {p : Nat} (hp : p < (cR X y).length) :
    z.metaAddr = (cA X y)[p]'(by rw [C.A_len]; exact hp) ↔ o = p := by
  rw [← C.A_get ho hz e]
  constructor
  · intro h; exact nodup_idx C.A_nodup _ _ h
  · rintro rfl; rfl

theorem CI.entry_ne (C : CI X i y ri) {o : Nat} (ho : o < (cR X y).length) (hne : o ≠ ri) :
    (cR X y)[o] ≠ y.groupId := by
  rw [← C.hR]; intro h; exact hne (nodup_idx C.ring.1 ho C.hri h)

theorem CI.fm_erase (C : CI X i y ri) :
    ((cR X y).eraseIdx ri).map (fmeta (stC X i M y ri)) = (cA X y).eraseIdx ri := by
  rw [List.map_congr_left (g := fmeta X) (fun gid hgid => ?_)]
  · exact map_eraseIdx' _ _ _
  · obtain ⟨o, ho, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hgid
    exact fmeta_stC C (C.entry_ne ho hne)

theorem CI.ringSelf (C : CI X i y ri) :
    RingOk (stC X i M y ri) y.sc ((cR X y).eraseIdx ri) := by
  have hn := C.h2
  have hri := C.hri
  have hl : ((cR X y).eraseIdx ri).length = (cR X y).length - 1 := by
    rw [List.length_eraseIdx, if_pos hri]
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  refine ⟨C.ring.1.eraseIdx ri, fun gid hgid => ?_, fun gid hgid g hg hgg => ?_, fun j hj g hg hgj => ?_⟩
  · obtain ⟨o, ho, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hgid
    obtain ⟨z, hz, e1, e2⟩ := C.grp (List.getElem_mem ho)
    refine ⟨fixC (cPv X y ri) (cN X y ri) (decide (ri = 0)) z, (mem_stC C).2 ⟨z, hz, ?_, rfl⟩, e1, e2⟩
    rintro rfl
    exact C.entry_ne ho hne e1.symm
  · obtain ⟨z, hz, hzy, rfl⟩ := (mem_stC C).1 hg
    obtain ⟨j, hj, hjg⟩ := List.getElem_of_mem hgid
    rw [List.getElem_drop] at hjg
    have hj' : 1 + j < ((cR X y).eraseIdx ri).length := by
      have := List.length_drop (l := (cR X y).eraseIdx ri) (i := 1); omega
    obtain ⟨o, ho, eo, hO⟩ := eidx_get' hri hj'
    rw [eo] at hjg
    have ho1 : 1 ≤ o := by rw [hO]; split <;> omega
    have hzg : z.groupId = (cR X y)[o] := hgg.trans hjg.symm
    have hin : gid ∈ (cR X y).drop 1 := by
      rw [← hjg]
      have : (cR X y)[o] = ((cR X y).drop 1)[o - 1]'(by rw [List.length_drop]; omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [this]; exact List.getElem_mem _
    obtain ⟨a0, f0⟩ := C.ring.2.2.1 gid hin z hz (by rw [hzg, hjg])
    show (if decide (ri = 0) = true ∧ z.metaAddr = cN X y ri then _ else z.availMask) = 0#32 ∧
      (if decide (ri = 0) = true ∧ z.metaAddr = cN X y ri then _ else z.freedMask) ≠ 0#32
    have hc : ¬ (decide (ri = 0) = true ∧ z.metaAddr = cN X y ri) := by
      rintro ⟨h1, h2⟩
      have h0 : ri = 0 := of_decide_eq_true h1
      rw [show cN X y ri = ringNext (cA X y) ri from rfl, ringNext_get hA0] at h2
      simp only [C.A_len] at h2
      have := (C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).1 h2
      rw [h0, Nat.mod_eq_of_lt (by omega)] at this
      rw [h0] at hO
      have : ¬ (1 + j < 0) := by omega
      simp only [this, if_false] at hO
      omega
    rw [if_neg hc, if_neg hc]
    exact ⟨a0, f0⟩
  · obtain ⟨z, hz, hzy, rfl⟩ := (mem_stC C).1 hg
    have hj' : j < (cR X y).length - 1 := hl ▸ hj
    rw [C.fm_erase, ringPrev_erase (by rw [C.A_len]; omega) (by rw [C.A_len]; exact hri)
      (by rw [C.A_len]; exact hj'),
      ringNext_erase (by rw [C.A_len]; omega) (by rw [C.A_len]; exact hri) (by rw [C.A_len]; exact hj')]
    obtain ⟨o, ho, eo, hO⟩ := eidx_get' hri hj
    rw [eo] at hgj
    simp only [C.A_len]
    rw [← hO]
    have hzg : z.groupId = (cR X y)[o] := hgj
    obtain ⟨l1, l2⟩ := C.ring.2.2.2 o ho z hz hzg
    have hN : cN X y ri = (cA X y)[(ri + 1) % (cR X y).length]'(by rw [C.A_len]; exact Nat.mod_lt _ (by omega)) := by
      show ringNext (cA X y) ri = _
      rw [ringNext_get hA0]; simp only [C.A_len]
    have hP : cPv X y ri = (cA X y)[(ri + (cR X y).length - 1) % (cR X y).length]'(by
        rw [C.A_len]; exact Nat.mod_lt _ (by omega)) := by
      show ringPrev (cA X y) ri = _
      rw [ringPrev_get hA0]; simp only [C.A_len]
    constructor
    · show (if z.metaAddr = cN X y ri then cPv X y ri else z.prevMeta) = _
      by_cases h : o = (ri + 1) % (cR X y).length
      · rw [if_pos h, if_pos (by rw [hN]; exact (C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).2 h)]
      · rw [if_neg h, if_neg (by rw [hN]; exact fun e => h ((C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).1 e))]
        exact l1
    · show (if z.metaAddr = cPv X y ri then cN X y ri else z.nextMeta) = _
      by_cases h : o = (ri + (cR X y).length - 1) % (cR X y).length
      · rw [if_pos h, if_pos (by rw [hP]; exact (C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).2 h)]
      · rw [if_neg h, if_neg (by rw [hP]; exact fun e => h ((C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).1 e))]
        exact l2

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R39
/-!
# q812 `nontrivial_free` (Brief S): the other rings after the unlink

`CI.np`: a group whose meta is `cN` or `cPv` is on `y`'s ring. `fixC_id`: `fixC` leaves the
others alone. `CI.ringOther`: `RingOk` of `stC` for every other ring.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem fixC_id {Pv N : BitVec 64} {hd : Bool} {z : GroupDesc} (hN : z.metaAddr ≠ N) (hP : z.metaAddr ≠ Pv) :
    fixC Pv N hd z = z := by
  unfold fixC
  rw [if_neg hN, if_neg hP, if_neg (fun h => hN h.2), if_neg (fun h => hN h.2)]

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat} {M : BitVec 64}

theorem CI.np (C : CI X i y ri) {z : GroupDesc} (hz : z ∈ X.groups)
    (h : z.metaAddr = cN X y ri ∨ z.metaAddr = cPv X y ri) : z.groupId ∈ cR X y ∧ z.sc = y.sc := by
  have hn := C.h2
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  have key : ∀ p (hp : p < (cR X y).length), z.metaAddr = (cA X y)[p]'(by rw [C.A_len]; exact hp) →
      z.groupId ∈ cR X y ∧ z.sc = y.sc := by
    intro p hp e
    obtain ⟨g, hg, e1, e2⟩ := C.grp (List.getElem_mem hp)
    rw [C.A_get hp hg e1] at e
    have := nodup_map_inj (si_metas' C.hsi) hz hg e
    subst this
    exact ⟨e1 ▸ List.getElem_mem hp, e2⟩
  rcases h with h | h
  · rw [show cN X y ri = ringNext (cA X y) ri from rfl, ringNext_get hA0] at h
    simp only [C.A_len] at h
    exact key _ (Nat.mod_lt _ (by omega)) h
  · rw [show cPv X y ri = ringPrev (cA X y) ri from rfl, ringPrev_get hA0] at h
    simp only [C.A_len] at h
    exact key _ (Nat.mod_lt _ (by omega)) h

/-- `fixC` leaves groups off `y`'s ring alone. -/
theorem CI.fix_off (C : CI X i y ri) {z : GroupDesc} (hz : z ∈ X.groups)
    (h : z.groupId ∉ cR X y ∨ z.sc ≠ y.sc) :
    fixC (cPv X y ri) (cN X y ri) (decide (ri = 0)) z = z := by
  refine fixC_id (fun e => ?_) (fun e => ?_)
  · have := C.np hz (Or.inl e)
    rcases h with h | h
    · exact h this.1
    · exact h this.2
  · have := C.np hz (Or.inr e)
    rcases h with h | h
    · exact h this.1
    · exact h this.2

theorem CI.ring_ne (C : CI X i y ri) {sc : Nat} (hsc : sc < X.activeRings.length) (hne : sc ≠ y.sc) :
    (stC X i M y ri).activeRings[sc]'(by rw [C.stC_len]; exact hsc) = X.activeRings[sc]'hsc :=
  List.getElem_set_ne (Ne.symm hne) _

theorem CI.ring_eq (C : CI X i y ri) :
    (stC X i M y ri).activeRings[y.sc]'(by rw [C.stC_len]; exact C.hsc) = (cR X y).eraseIdx ri :=
  List.getElem_set_self _

/-- Groups on another ring. -/
theorem CI.ringOther (C : CI X i y ri) {sc : Nat} (hsc : sc < X.activeRings.length) (hne : sc ≠ y.sc) :
    RingOk (stC X i M y ri) sc (X.activeRings[sc]'hsc) := by
  obtain ⟨r1, r2, r3, r4⟩ := si_ring C.hsi sc hsc
  have hids := si_ids C.hsi
  have hsc' : ∀ {z : GroupDesc}, z ∈ X.groups → z.groupId ∈ X.activeRings[sc]'hsc → z.sc = sc := by
    intro z hz hgid
    obtain ⟨g, hg, e1, e2⟩ := r2 _ hgid
    rw [nodup_map_inj hids hz hg e1.symm]; exact e2
  have hzy : ∀ {z : GroupDesc}, z ∈ X.groups → z.groupId ∈ X.activeRings[sc]'hsc → z ≠ y := by
    rintro z hz hgid rfl
    exact hne (hsc' hz hgid).symm
  refine ⟨r1, fun gid hgid => ?_, fun gid hgid g hg hgg => ?_, fun j hj g hg hgj => ?_⟩
  · obtain ⟨g, hg, e1, e2⟩ := r2 gid hgid
    have hgy := hzy hg (e1 ▸ hgid)
    refine ⟨g, (mem_stC C).2 ⟨g, hg, hgy, C.fix_off hg (Or.inr (by rw [e2]; exact hne))⟩, e1, e2⟩
  · obtain ⟨z, hz, -, rfl⟩ := (mem_stC C).1 hg
    have hin : z.groupId ∈ X.activeRings[sc]'hsc := by
      rw [show z.groupId = gid from hgg]; exact List.mem_of_mem_drop hgid
    rw [C.fix_off hz (Or.inr (by rw [hsc' hz hin]; exact hne))]
    exact r3 gid hgid z hz hgg
  · obtain ⟨z, hz, -, rfl⟩ := (mem_stC C).1 hg
    have hin : z.groupId ∈ X.activeRings[sc]'hsc := by
      rw [show z.groupId = _ from hgj]; exact List.getElem_mem hj
    rw [C.fix_off hz (Or.inr (by rw [hsc' hz hin]; exact hne))]
    have hmap : (X.activeRings[sc]'hsc).map (fmeta (stC X i M y ri)) =
        (X.activeRings[sc]'hsc).map (fmeta X) := by
      refine List.map_congr_left (fun gid hgid => fmeta_stC C (fun e => ?_))
      obtain ⟨g, hg, e1, e2⟩ := r2 gid hgid
      have : g = y := nodup_map_inj hids hg C.yl (e1.trans e)
      rw [this] at e2
      exact hne e2.symm
    rw [hmap]
    exact r4 j hj z hz hgj

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R40
/-!
# q812 `nontrivial_free` (Brief S): `StateInv` of the model for `next ∉ {0, m}`

`siC`: `StateInv (stC X i M y ri)` for `CI X i y ri` with `M = y.metaAddr`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat} {M : BitVec 64}

/-- The activated group (the new head, entry 1 when `y` heads its ring) had `avail = 0`. -/
theorem CI.h0 (C : CI X i y ri) {z : GroupDesc} (hz : z ∈ X.groups) :
    decide (ri = 0) = true → z.metaAddr = cN X y ri → z.availMask = 0#32 := by
  intro h1 e
  have h0 : ri = 0 := of_decide_eq_true h1
  have hn := C.h2
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  rw [show cN X y ri = ringNext (cA X y) ri from rfl, ringNext_get hA0] at e
  simp only [C.A_len, h0, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < (cR X y).length by omega)] at e
  obtain ⟨g, hg, e1, e2⟩ := C.grp (List.getElem_mem (show 1 < (cR X y).length by omega))
  rw [C.A_get (show 1 < (cR X y).length by omega) hg e1] at e
  have := nodup_map_inj (si_metas' C.hsi) hz hg e
  subst this
  have hin : z.groupId ∈ (cR X y).drop 1 := by
    rw [e1]
    have : (cR X y)[1]'(by omega) = ((cR X y).drop 1)[0]'(by rw [List.length_drop]; omega) := by
      rw [List.getElem_drop]
    rw [this]; exact List.getElem_mem _
  exact (C.ring.2.2.1 _ hin z hz rfl).1

theorem CI.si (C : CI X i y ri) (hym : 0 < y.mapPages) (hM : y.metaAddr = M) : StateInv (stC X i M y ri) := by
  have hn := si_metas' C.hsi
  have hids := si_ids C.hsi
  have hy := C.hy
  have hyl := C.yl
  have hwy := si_wf C.hsi y hyl
  have hsi' := C.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi'
  have hmeta : (stC X i M y ri).groups.map GroupDesc.metaAddr = (X.groups.eraseIdx i).map GroupDesc.metaAddr :=
    stC_map _ (fun _ => rfl)
  have hgid : (stC X i M y ri).groups.map GroupDesc.groupId = (X.groups.eraseIdx i).map GroupDesc.groupId :=
    stC_map _ (fun _ => rfl)
  have hfix : ∀ {cg : GroupDesc}, cg ∈ X.groups → cg ≠ y →
      fixC (cPv X y ri) (cN X y ri) (decide (ri = 0)) cg ∈ (stC X i M y ri).groups :=
    fun hcg hne => (mem_stC C).2 ⟨_, hcg, hne, rfl⟩
  refine ⟨c1, c2, c3, c4, c5, by rw [C.stC_len]; exact c6, fun h0 => ?_, c8, c9, c10, c11, c12, c13,
    c14, c15, c16, c17, c18, ?_, ?_, by rw [hgid]; exact map_erase_nodup _ hy hids,
    by rw [hmeta]; exact map_erase_nodup _ hy hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (c7 h0).2.2.2.2.2.1
    rw [this] at hyl; cases hyl
  · show (X.freeMetaRing ++ [M]).Nodup
    refine List.nodup_append.2 ⟨c19, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb; subst hab
    exact c23 _ ha (hM ▸ List.mem_map_of_mem hyl)
  · intro m hm
    rcases List.mem_append.1 hm with h | h
    · exact c20 m h
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact ⟨hwy.2.1, hwy.2.2.1⟩
  · intro m hm
    rw [hmeta]
    rcases List.mem_append.1 hm with h | h
    · intro h'
      exact c23 m h ((List.Sublist.map _ (List.eraseIdx_sublist _ _)).subset h')
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact not_mem_erase_map _ hy hn
  · intro g hg
    obtain ⟨z, hz, hzy, rfl⟩ := (mem_stC C).1 hg
    refine wf_fixC (si_wf C.hsi z hz) _ _ _ rfl rfl rfl (C.h0 hz) (fun g2 hg2 => ?_) (fun cg hcg hmp => ?_)
    · obtain ⟨z2, hz2, -, rfl⟩ := (mem_stC C).1 hg2
      exact ⟨z2, hz2, rfl, rfl, rfl, rfl⟩
    · refine ⟨_, hfix hcg ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rintro rfl
      omega
  · intro g hg pid pidx hp
    obtain ⟨z, hz, hzy, rfl⟩ := (mem_stC C).1 hg
    obtain ⟨pg, hpg, h1, h2, preq, off, h3⟩ := c25 z hz pid pidx hp
    refine ⟨_, hfix hpg ?_, h1, h2, preq, off, h3⟩
    rintro rfl
    exact C.hns pidx h2 _ _ _ h3
  · intro sc hsc
    have hsc' : sc < X.activeRings.length := by rw [← C.stC_len (M := M)]; exact hsc
    show RingOk (stC X i M y ri) sc ((stC X i M y ri).activeRings[sc]'hsc)
    by_cases e : sc = y.sc
    · subst e
      rw [C.ring_eq]
      exact C.ringSelf
    · rw [C.ring_ne hsc' e]
      exact C.ringOther hsc' e
  · refine ⟨?_, fun g hg h => ?_⟩
    · have e : (stC X i M y ri).groups.flatMap userAllocIds = (X.groups.eraseIdx i).flatMap userAllocIds := by
        show ((X.groups.eraseIdx i).map _).flatMap userAllocIds = _
        rw [List.flatMap_map]
        rfl
      rw [e]
      exact List.Nodup.sublist (flatMap_erase_sub _ hy) c27.1
    · obtain ⟨z, hz, hzy, rfl⟩ := (mem_stC C).1 hg
      have hoff : z.sc ≥ 48 ∨ ∀ (hsc : z.sc < X.activeRings.length), z.groupId ∉ X.activeRings[z.sc]'hsc := by
        rcases h with h | h
        · exact Or.inl h
        · refine Or.inr (fun hsc hin => ?_)
          have hsc2 : z.sc < (stC X i M y ri).activeRings.length := by rw [C.stC_len]; exact hsc
          have hh : z.groupId ∉ (stC X i M y ri).activeRings[z.sc]'hsc2 := h hsc2
          by_cases e : z.sc = y.sc
          · have e2 : (stC X i M y ri).activeRings[z.sc]'hsc2 = (cR X y).eraseIdx ri := by
              have := C.ring_eq (M := M)
              simp only [e]; exact this
            rw [e2] at hh
            have hin' : z.groupId ∈ cR X y := by
              rw [C.R_eq]
              have : X.activeRings[z.sc]'hsc = X.activeRings[y.sc]'C.hsc := by simp only [e]
              rw [← this]; exact hin
            obtain ⟨o, ho, eo⟩ := List.getElem_of_mem hin'
            refine hh (List.mem_eraseIdx_iff_getElem.2 ⟨o, ho, fun h' => hzy ?_, eo⟩)
            subst h'
            exact nodup_map_inj hids hz C.yl (eo.symm.trans C.hR)
          · exact hh (by rw [C.ring_ne hsc e]; exact hin)
      have hnr : z.groupId ∉ cR X y ∨ z.sc ≠ y.sc := by
        rcases hoff with h1 | h1
        · exact Or.inr (fun e => by have := C.h48; omega)
        · refine Or.inl (fun hin => ?_)
          by_cases e : z.sc = y.sc
          · have hsc : z.sc < X.activeRings.length := by rw [e]; exact C.hsc
            apply h1 hsc
            have : X.activeRings[z.sc]'hsc = X.activeRings[y.sc]'C.hsc := by simp only [e]
            rw [this, ← C.R_eq]; exact hin
          · obtain ⟨g, hg, e1, e2⟩ := C.grp hin
            have := nodup_map_inj hids hz hg e1.symm
            subst this
            exact e e2
      rw [C.fix_off hz hnr]
      exact c27.2 z hz hoff
  · obtain ⟨e1, e2, e3, e4⟩ := c28
    refine ⟨e1, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_⟩ <;>
    · obtain ⟨z, hz, -, rfl⟩ := (mem_stC C).1 hg
      first
        | exact e2 z hz
        | exact e3 z hz
        | exact e4 z hz

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R41
/-!
# q812 `nontrivial_free` (Brief S): the post model for `next ∉ {0, m}`

`ring_two`: a group whose `next` is neither `0` nor its own meta is entry `ri` of a ring with
another member. `postC`: `stC` on the vacated state with `nextAllocId`, usage, seq, unmap_seq.
`VD.ci`, `VD.siPostC`: its `StateInv`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem ring_two {X : MallocngState} (hsi : StateInv X) {y : GroupDesc} (hy : y ∈ X.groups)
    (h48 : y.sc < 48) (hn0 : y.nextMeta ≠ 0#64) (hnm : y.nextMeta ≠ y.metaAddr) :
    ∃ ri, ∃ hri : ri < (cR X y).length, (cR X y)[ri] = y.groupId ∧ 2 ≤ (cR X y).length := by
  have h6 : X.activeRings.length = 48 := hsi.2.2.2.2.2.1
  have hsc : y.sc < X.activeRings.length := by omega
  have eR : cR X y = X.activeRings[y.sc]'hsc := by
    simp [cR, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc]
  have hon : y.groupId ∈ cR X y := by
    refine Classical.byContradiction (fun hoff => ?_)
    have h0 := (hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 y hy
      (Or.inr (fun _ => by rw [← eR]; exact hoff))).2.1
    exact hn0 h0
  obtain ⟨ri, hri, e⟩ := List.getElem_of_mem hon
  refine ⟨ri, hri, e, ?_⟩
  have hR := si_ring hsi y.sc hsc
  rw [← eR] at hR
  have hl := (hR.2.2.2 ri hri y hy e.symm).2
  by_cases h1 : (cR X y).length = 1
  · exfalso
    have hA0 : 0 < ((cR X y).map (fmeta X)).length := by rw [List.length_map]; omega
    rw [ringNext_get hA0] at hl
    simp only [List.length_map, h1, Nat.mod_one, List.getElem_map] at hl
    have hri0 : ri = 0 := by omega
    subst hri0
    rw [e, fmeta_mem (si_ids hsi) hy] at hl
    exact hnm hl
  · have : 0 < (cR X y).length := List.length_pos_of_mem hon
    omega

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)} {M : BitVec 64}

theorem VD.ci (V : VD st gPos idx g h3 req off) (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (h48 : g.sc < 48) (hn0 : g.nextMeta ≠ 0#64) (hnm : g.nextMeta ≠ g.metaAddr) :
    ∃ ri, CI (withUserSlot st gPos idx req off) gPos V.gW ri := by
  have hsi := V.hsi
  have hwf := si_wf hsi _ V.wmem
  have hps : V.gW.parentSlot = none := hwf.2.2.2.2.2.2.2.2.2.2.1.2 hmp
  obtain ⟨ri, hri, e, h2⟩ := by
    have := ring_two (y := V.gW) hsi V.wmem h48 hn0 hnm; exact this
  exact ⟨ri, ⟨hsi, V.wget, V.nsW hfull, h48, hri, e, h2⟩⟩

/-- `CI` without an own mapping (the nested case). -/
theorem VD.ciZ (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (h48 : g.sc < 48) (hn0 : g.nextMeta ≠ 0#64) (hnm : g.nextMeta ≠ g.metaAddr) :
    ∃ ri, CI (withUserSlot st gPos idx req off) gPos V.gW ri := by
  have hsi := V.hsi
  obtain ⟨ri, hri, e, h2⟩ := by
    have := ring_two (y := V.gW) hsi V.wmem h48 hn0 hnm; exact this
  exact ⟨ri, ⟨hsi, V.wget, V.nsW hfull, h48, hri, e, h2⟩⟩

theorem VD.aidsC (V : VD st gPos idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot st gPos idx req off) gPos V.gW ri) :
    ∀ y ∈ (stC (withUserSlot st gPos idx req off) gPos M V.gW ri).groups,
      ∀ a ∈ userAllocIds y, a < st.nextAllocId := by
  intro y hy a ha
  obtain ⟨z, hz, hzy, rfl⟩ := (mem_stC C).1 hy
  exact V.aidsE M z ((mem_erase_iff' GroupDesc.metaAddr V.wget (si_metas' V.hsi)).2 ⟨hzy, hz⟩) a ha

theorem VD.siPostC (V : VD st gPos idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot st gPos idx req off) gPos V.gW ri) (hym : 0 < g.mapPages)
    (hu : u.length = 48) (hus : us.length = 32) :
    StateInv (postC st gPos idx req off g.metaAddr u q us V.gW ri) := by
  have h1 := C.si (M := g.metaAddr) hym rfl
  have h2 := si_lower h1 (V.aidsC C)
  exact si_fields h2 hu hus

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R42
/-!
# q812 `nontrivial_free` (Brief S): states that differ by `fixC` on the groups

`FX X Y Pv N hd`: `Y`'s groups are `X`'s mapped by `fixC Pv N hd`, the other fields `postE`'s
post lemmas read are equal. `FX.mx/net/blocks/cnt/flight/region/fm/rt`: `MExtraInv`,
`NoEmptyTrimmed`, `userBlocks`, the meta count, `FlightOk`, `InMRegion`, `FreedMap` and `RT`
carry over. `postC_fx`: `postC` is `postE` up to `fixC`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X Y : MallocngState} {Pv N : BitVec 64} {hd : Bool}

theorem FX.mem (F : FX X Y Pv N hd) {y : GroupDesc} : y ∈ Y.groups ↔ ∃ z ∈ X.groups, fixC Pv N hd z = y := by
  rw [F.gr, List.mem_map]

theorem FX.mx (F : FX X Y Pv N hd) (h : MExtraInv X) : MExtraInv Y := by
  obtain ⟨m1, m2, m3⟩ := h
  refine ⟨fun y hy => ?_, fun y1 hy1 y2 hy2 => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := F.mem.1 hy; exact m1 z hz
  · obtain ⟨z1, hz1, rfl⟩ := F.mem.1 hy1
    obtain ⟨z2, hz2, rfl⟩ := F.mem.1 hy2
    exact m2 z1 hz1 z2 hz2
  · obtain ⟨z, hz, rfl⟩ := F.mem.1 hy; exact m3 z hz

theorem FX.net (F : FX X Y Pv N hd) (h : NoEmptyTrimmed X) : NoEmptyTrimmed Y := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := F.mem.1 hy
  exact h z hz

theorem FX.blocks (F : FX X Y Pv N hd) : userBlocks Y = userBlocks X := by
  unfold userBlocks
  rw [F.gr, List.flatMap_map]
  rfl

theorem FX.cnt (F : FX X Y Pv N hd) {fl : List (BitVec 64)}
    (h : 101 * X.metaAreas.length = X.groups.length + X.freeMetaRing.length + X.availMetaCount + fl.length) :
    101 * Y.metaAreas.length = Y.groups.length + Y.freeMetaRing.length + Y.availMetaCount + fl.length := by
  rw [F.ma, F.gr, F.fm, F.amc, List.length_map]; exact h

theorem FX.metas (F : FX X Y Pv N hd) : Y.groups.map GroupDesc.metaAddr = X.groups.map GroupDesc.metaAddr := by
  rw [F.gr, List.map_map]; rfl

theorem FX.ids (F : FX X Y Pv N hd) : Y.groups.map GroupDesc.groupId = X.groups.map GroupDesc.groupId := by
  rw [F.gr, List.map_map]; rfl

theorem FX.flight (F : FX X Y Pv N hd) {fl : List (BitVec 64)} (h : FlightOk X fl) : FlightOk Y fl := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun m hm => ?_⟩
  rw [F.ma, F.fm, F.metas]
  exact h2 m hm

theorem FX.region (F : FX X Y Pv N hd) {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion Y rs a ↔ InMRegion X rs a := by
  unfold InMRegion InTopGroup InMetaArea InBrkArea
  rw [F.ma, F.bs, F.bc]
  constructor
  · rintro (⟨y, hy, h1, h2⟩ | h | h | h)
    · obtain ⟨z, hz, rfl⟩ := F.mem.1 hy
      exact Or.inl ⟨z, hz, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (⟨z, hz, h1, h2⟩ | h | h | h)
    · exact Or.inl ⟨_, F.mem.2 ⟨z, hz, rfl⟩, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem FX.phys (F : FX X Y Pv N hd) : mPhys Y = mPhys X := by
  unfold mPhys
  rw [F.ma, F.gr, List.map_map]
  rfl

theorem FX.fm' (F : FX X Y Pv N hd) {env : HeapEnv} {L : Live} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {base len : BitVec 64}
    (h : FreedMap env L st X rs base len) : FreedMap env L st Y rs base len := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h
  refine ⟨by rw [F.phys]; exact f1, by rw [F.ma]; exact f2, by rw [F.init]; exact f3,
    by rw [F.nai]; exact f4, by rw [F.sh]; exact f5, fun a ha => ?_, ?_⟩
  · rcases f6 a ha with h | h
    · exact Or.inl (F.region.2 h)
    · exact Or.inr h
  · rcases f7 with h | ⟨g, hg, hmp, hb, hl, hn, hr⟩
    · exact Or.inl h
    · refine Or.inr ⟨g, hg, hmp, hb, hl, by rw [F.ids]; exact hn, fun a ha => ?_⟩
      obtain ⟨r1, r2, r3, r4⟩ := hr a ha
      exact ⟨r1, r2, r3, fun h => r4 (F.region.1 h)⟩

theorem FX.rt (F : FX X Y Pv N hd) {st : MallocngState} (R : RT st X) : RT st Y := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := R
  refine ⟨fun y hy => ?_, by rw [F.ma]; exact r2, by rw [F.bs]; exact r3, by rw [F.bc]; exact r4,
    by rw [F.sh]; exact r5⟩
  obtain ⟨z, hz, rfl⟩ := F.mem.1 hy
  exact r1 z hz

end

section
variable {st : MallocngState} {gPos idx req off : Nat} {M : BitVec 64} {u : List (BitVec 64)}
  {q : BitVec 8} {us : List (BitVec 8)} {y : GroupDesc} {ri : Nat}

theorem postC_fx :
    FX (postE st gPos idx req off M u q us) (postC st gPos idx req off M u q us y ri)
      (cPv (withUserSlot st gPos idx req off) y ri) (cN (withUserSlot st gPos idx req off) y ri)
      (decide (ri = 0)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R43
/-!
# q812 `nontrivial_free` (Brief S): `postCp`, the post clauses for `next ∉ {0, m}`

As `postDp`, for `postC`: StateInv, AvailNotLazy, MExtraInv, NoEmptyTrimmed, MBody and FreedMap,
from `MRep u postC`; the group-reading clauses come from `postE`'s through `FX`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)} {M : BitVec 64}
  {ri : Nat}

theorem VD.rangePostC (V : VD st gPos idx g h3 req off) (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)}
    (hsiC : StateInv (postC st gPos idx req off M u q us V.gW ri)) (hsep : MSep env st rs)
    (habs : MAbs st L) :
    ∀ a, InRange g.groupAddr (g.mapPages * 4096) a →
      ¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a ∧
        ¬ InMRegion (postE st gPos idx req off M u q us) rs a := by
  have F := postC_fx (st := st) (gPos := gPos) (idx := idx) (req := req) (off := off) (M := M) (u := u)
    (q := q) (us := us) (y := V.gW) (ri := ri)
  intro a ha
  have hsep' := hsep
  obtain ⟨s1, s2, s3, -, -, s6, -, -⟩ := hsep'
  have htop : InTopGroup st a := ⟨g, V.mem, hmp, ha⟩
  have hreg : InMRegion st rs a := Or.inl htop
  obtain ⟨-, -, ho, hi⟩ := s1 a hreg
  have notTopE : ∀ t ∈ (postE st gPos idx req off M u q us).groups, 0 < t.mapPages →
      ¬ InRange t.groupAddr (t.mapPages * 4096) a := by
    intro t ht htm htr
    obtain ⟨hne, htS⟩ := (V.memE (M := M) (u := u) (q := q) (us := us)).1 ht
    exact s2 g V.mem t htS hmp htm (fun e => hne (V.eq htS e.symm)) a ha htr
  refine ⟨fun hl => ?_, ho, hi, fun hr => ?_⟩
  · have habsC : MAbs (postC st gPos idx req off M u q us V.gW ri) L := by
      have := V.absPost hfull (M := M) (u := u) (q := q) (us := us) habs
      unfold MAbs at this ⊢
      rw [F.blocks]; exact this
    obtain ⟨h, hh, j, hj, aid, req', off', hs, hb, hin⟩ := live_slot hsiC habsC hl
    have hfh := slotInt_fp hsiC hh hj hb hin
    obtain ⟨t, ht, htm, htr⟩ := fp_top hsiC _ h hh (Nat.lt_succ_self _) hfh
    obtain ⟨z, hz, rfl⟩ := F.mem.1 ht
    exact notTopE z hz htm htr
  · obtain ⟨hnr, hnb⟩ := s3 a htop
    rw [V.postEq] at hr
    rcases hr with ⟨t, ht, htm, htr⟩ | h | h | h
    · exact notTopE t (by rw [V.postEq]; exact ht) htm htr
    · rcases s6 a h with h' | h'
      · exact hnr h'
      · exact hnb h'
    · exact hnr h
    · exact hnb h

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem postCp (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {ri : Nat} (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri)
    {us8 : List (BitVec 8)} {u64 : List (BitVec 64)} {q : BitVec 8}
    (hu : u64.length = 48) (hus : us8.length = 32)
    {u : State} (hrep : MRep u (postC p.st p.gPos p.idx req off g.metaAddr u64 q us8 V.gW ri))
    (hpv : ∀ a, u.mem.perm a = (s b).mem.perm a ∧ u.mem.vmMeta a = (s b).mem.vmMeta a)
    (himg : ∀ a, InImage a → ¬ HeapStatic a → u.mem.read8 a = (s b).mem.read8 a)
    {len : BitVec 64} (hlen : len.toNat = g.mapPages * 4096) :
    StateInv (postC p.st p.gPos p.idx req off g.metaAddr u64 q us8 V.gW ri) ∧
      AvailNotLazy u (postC p.st p.gPos p.idx req off g.metaAddr u64 q us8 V.gW ri) ∧
      MExtraInv (postC p.st p.gPos p.idx req off g.metaAddr u64 q us8 V.gW ri) ∧
      NoEmptyTrimmed (postC p.st p.gPos p.idx req off g.metaAddr u64 q us8 V.gW ri) ∧
      MBody env p.L (postC p.st p.gPos p.idx req off g.metaAddr u64 q us8 V.gW ri) p.rs p.fl u ∧
      FreedMap env p.L p.st (postC p.st p.gPos p.idx req off g.metaAddr u64 q us8 V.gW ri) p.rs
        g.groupAddr len := by
  have F := postC_fx (st := p.st) (gPos := p.gPos) (idx := p.idx) (req := req) (off := off)
    (M := g.metaAddr) (u := u64) (q := q) (us := us8) (y := V.gW) (ri := ri)
  have hsiC := V.siPostC C (q := q) hmp hu hus
  have hb := c.mb b
  have RE : RT p.st (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8) := by
    rw [V.postEq]
    exact ⟨fun y hy => ⟨y, (List.eraseIdx_sublist _ _).subset hy, rfl⟩, rfl, rfl, rfl, rfl⟩
  have R := F.rt RE
  have hav1 : (postC p.st p.gPos p.idx req off g.metaAddr u64 q us8 V.gW ri).availMetaAreas =
      p.st.availMetaAreas := by
    show (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8).availMetaAreas = _
    rw [V.postEq]
  have hav2 : (postC p.st p.gPos p.idx req off g.metaAddr u64 q us8 V.gW ri).availMetaAreaBrk =
      p.st.availMetaAreaBrk := by
    show (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8).availMetaAreaBrk = _
    rw [V.postEq]
  have hinit : (postC p.st p.gPos p.idx req off g.metaAddr u64 q us8 V.gW ri).initDone ≠ 0 := by
    show (postE p.st p.gPos p.idx req off g.metaAddr u64 q us8).initDone ≠ 0
    rw [V.postEq]; exact V.init
  have hmx := F.mx (V.mxPost (M := g.metaAddr) (u := u64) (q := q) (us := us8))
  have hnet := F.net (V.netPost (M := g.metaAddr) (u := u64) (q := q) (us := us8))
  have hbl : userBlocks (postC p.st p.gPos p.idx req off g.metaAddr u64 q us8 V.gW ri) = userBlocks p.st := by
    rw [F.blocks]; exact V.blocksPost hfull (M := g.metaAddr) (u := u64) (q := q) (us := us8)
  have hcnt := F.cnt (V.cntPost (M := g.metaAddr) (u := u64) (q := q) (us := us8) hb.2.2.2.2.2.2.2.2.2.1)
  have hfl := F.flight (V.flightPost (u := u64) (q := q) (us := us8) hb.2.2.2.2.2.2.2.2.2.2.1)
  refine ⟨hsiC, Q812X4.availNotLazy_pure (Q812X4.availNotLazy_pv (c.anl b) hpv) hav1 hav2,
    hmx, hnet, ?_, ?_⟩
  · exact mbody_tr hb R hrep hbl hav1 hav2 hinit hcnt hfl hpv himg
  · have := V.fmE (M := g.metaAddr) (u := u64) (q := q) (us := us8) hmp hlen
      (fun a ha => V.rangePostC hmp hfull hsiC hb.2.1 hb.2.2.1 a (by rw [← hlen]; exact ha))
    exact F.fm' this

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R44
/-!
# q812 `nontrivial_free` (Brief S): `MRep` after stores to ring links, both masks and active heads

As `NtFree_E4` (`LW`, `mrepL`), with the `avail_mask` word too (`LW2`, `LkOnly2`, `mrepL2`): the
activation in `free_group`'s dequeue (`activate_group`) stores `avail_mask` and `freed_mask`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)}

theorem lw2_meta (hsi : StateInv st) {a : BitVec 64} (h : LW2 st a) : InMetaArea st a := by
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact metaIn hsi hx (by omega)

theorem lw2_img (hsi : StateInv st) (hsep : MSep env st rs) {a : BitVec 64} (h : LW2 st a) :
    ¬ InImage a :=
  (hsep.1 a (Or.inr (Or.inl (lw2_meta hsi h)))).2.2.2

/-- Not a changed byte: neither in the image nor a link byte. -/
theorem notA2_img (hsi : StateInv st) (hsep : MSep env st rs) {a : BitVec 64} (h : InImage a)
    (hn : ¬ ActW a) : ¬ (LW2 st a ∨ ActW a) := fun h' =>
  h'.elim (fun hl => lw2_img hsi hsep hl h) hn

theorem notA2_reg (hsi : StateInv st) (hsep : MSep env st rs) {a : BitVec 64}
    (h : InMRegion st rs a) (hl : ¬ LW2 st a) : ¬ (LW2 st a ∨ ActW a) := fun h' =>
  h'.elim hl (fun ha => (hsep.1 a h).2.2.2 (act_img ha))

theorem lw2_other (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat} (hy : y < 40)
    (hy' : (16 ≤ y ∧ y < 24) ∨ 32 ≤ y) : ¬ LW2 st (x.metaAddr + BitVec.ofNat 64 y) := by
  rintro ⟨z, hz, y', hy'', he⟩
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hx
  obtain ⟨B', k', hB', hT', hk', hM'⟩ := metaForm hsi hz
  rw [hM, hM'] at he
  have e := (slot_eq hB hB' hT hT' hk hk' hy (by omega) he).1
  omega

theorem lw2_free (hsi : StateInv st) {x : BitVec 64} (hx : x ∈ st.freeMetaRing) {y : Nat}
    (hy : y < 16) : ¬ LW2 st (x + BitVec.ofNat 64 y) := by
  rintro ⟨z, hz, y', hy'', he⟩
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := freeForm hsi hx
  obtain ⟨B', k', hB', hT', hk', hM⟩ := metaForm hsi hz
  rw [hM] at he
  have e := (slot_eq hB hB' hT hT' hk hk' (by omega) (by omega) he).2
  rw [← hM] at e
  have c23 : ∀ m ∈ st.freeMetaRing, m ∉ st.groups.map GroupDesc.metaAddr := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
    exact h
  exact c23 _ hx (by rw [e]; exact List.mem_map_of_mem hz)

theorem lw2_hdr (hsi : StateInv st) {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) {y : Nat}
    (hy : y < 24) : ¬ LW2 st (ma.base + BitVec.ofNat 64 y) := by
  rintro ⟨z, hz, y', hy'', he⟩
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hz
  have hc' := si_metaAreas hsi ma hma
  unfold PURE_USER_VA_LIMIT at hc'
  rw [hM, add_ofNat_add_q837l] at he
  have := pg_eq hc'.2.1 hB hc'.2.2.2.1 hT (by omega) (by omega) he
  omega

theorem lw2_fp (hsi : StateInv st) (hsep : MSep env st rs) {x : GroupDesc} (hx : x ∈ st.groups)
    {a : BitVec 64} (hfp : InFp x a) : ¬ (LW2 st a ∨ ActW a) := by
  have htop := fp_top hsi _ x hx (Nat.lt_succ_self _) hfp
  refine notA2_reg hsi hsep (Or.inl htop) (fun h => ?_)
  have h3 := hsep.2.2.1 _ htop
  rcases hsep.2.2.2.2.2.1 _ (lw2_meta hsi h) with h' | h'
  · exact h3.1 h'
  · exact h3.2 h'

theorem lw2_fpY (hsi : StateInv st) (hsep : MSep env st rs) {x : GroupDesc} (hx : x ∈ st.groups)
    {y : Nat} (hy : y < fpLen x) : ¬ (LW2 st (x.groupAddr + BitVec.ofNat 64 y) ∨
      ActW (x.groupAddr + BitVec.ofNat 64 y)) := by
  have Fx := gfacts (si_wf hsi x hx)
  refine lw2_fp hsi hsep hx ?_
  have := Fx.bound
  unfold InFp InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

/-- `MRep` after stores to ring links, `freed_mask` words and active heads. -/
theorem mrepL2 {X : MallocngState} (hsi : StateInv X) (hsep : MSep env X rs)
    (hma : X.metaAreas = st.metaAreas) (hfr : X.freeMetaRing = st.freeMetaRing)
    (hgeo : ∀ x ∈ st.groups, ∃ x' ∈ X.groups, x'.metaAddr = x.metaAddr ∧
      x'.groupAddr = x.groupAddr ∧ fpLen x' = fpLen x)
    (hF : ∀ x ∈ st.groups, GFacts x) {f : GroupDesc → GroupDesc}
    {ar : List (List Nat)}
    (hf : ∀ x ∈ st.groups, f x = LkOnly2 f x)
    {s1 s2 : State} (h1 : MRep s1 st)
    (W : Q772.Wrote (fun a => LW2 X a ∨ ActW a) s1.mem s2.mem)
    (hv : ∀ x ∈ st.groups, U64At s2.mem x.metaAddr (f x).prevMeta ∧
      U64At s2.mem (x.metaAddr + 8#64) (f x).nextMeta ∧
      U32At s2.mem (x.metaAddr + 24#64) (f x).availMask ∧
      U32At s2.mem (x.metaAddr + 28#64) (f x).freedMask)
    (hact : ∀ sc, sc < 48 →
      U64At s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) (activeHeadMeta (stM st f ar) sc))
    (hb : s2.os.brk = s1.os.brk) (hbs : s2.os.brkStart = s1.os.brkStart) :
    MRep s2 (stM st f ar) := by
  have hp : PV s1.mem s2.mem := fun a => ⟨W.perm a, W.vm a⟩
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := h1
  have hC : ∀ o, (o < 0x50 ∨ (0x1d0 ≤ o ∧ o < 0x3a0)) →
      s2.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) = s1.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) :=
    fun o ho => W.rd _ (notA2_img hsi hsep (heapStatic_image (ctx_hs o (by omega))) (ctx_notAct o ho))
  refine ⟨?_, fun ma hma' => ?_, fun i hi => ?_, fun y hy => ?_, fun i hi => by rw [(hp _).1]; exact hav i hi,
    by rw [hb]; exact hb1, by rw [hbs]; exact hb2⟩
  · dsimp only [CtxRep] at hctx ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20⟩ := hctx
    have L8 : ∀ i, i < (leBytes64 0#64).length → i < 8 := fun i hi => by
      rw [len_leBytes64_q837l] at hi; exact hi
    refine ⟨bytesAt_off0 hp _ hC (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c1,
      bytesAt_off hp _ hC 0x08 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c2,
      bytesAt_off hp _ hC 0x0c (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c3,
      bytesAt_off hp _ hC 0x10 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c4,
      bytesAt_off hp _ hC 0x18 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c5,
      bytesAt_off hp _ hC 0x20 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c6,
      bytesAt_off hp _ hC 0x28 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c7,
      bytesAt_off hp _ hC 0x30 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c8,
      bytesAt_off hp _ hC 0x38 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c9,
      bytesAt_off hp _ hC 0x40 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c10,
      bytesAt_off hp _ hC 0x48 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c11,
      hact,
      fun sc hsc => bytesAt_off hp _ hC _ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (c13 sc hsc),
      fun i hi => bytesAt_off hp _ hC _ (fun j hj => by simp at hj; omega) (c14 i hi),
      fun i hi => bytesAt_off hp _ hC _ (fun j hj => by simp at hj; omega) (c15 i hi),
      bytesAt_off hp _ hC 0x390 (fun j hj => by simp at hj; omega) c16,
      bytesAt_off hp _ hC 0x391 (fun j hj => by simp at hj; omega) c17,
      bytesAt_off hp _ hC 0x398 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c18,
      bytesAt_off0 hp mallocLockAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (notA2_img hsi hsep (heapStatic_image (lock_hs i hi)) (lock_notAct i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c19,
      bytesAt_off0 hp mallocReplacedAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (notA2_img hsi hsep (heapStatic_image (repl_hs i hi)) (repl_notAct i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c20⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hmas ma hma'
    have hma2 : ma ∈ X.metaAreas := by rw [hma]; exact hma'
    have hQ : ∀ y, y < 24 →
        s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (notA2_reg hsi hsep (Or.inr (Or.inl (inMeta_of hsi hma2 (by omega))))
        (lw2_hdr hsi hma2 hy))
    exact ⟨rwAt_tr hp m1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) m2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (m3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) m4⟩
  · have hx : st.freeMetaRing[i] ∈ X.freeMetaRing := by rw [hfr]; exact List.getElem_mem hi
    obtain ⟨f1, f2⟩ := hfree i hi
    have hreg : ∀ y, y < 16 → InMRegion X rs (st.freeMetaRing[i] + BitVec.ofNat 64 y) := by
      intro y hy
      obtain ⟨_, ma, hma, k, hk, he⟩ := si_freeMeta hsi _ hx
      have hk' := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hk'
      rw [he, add_ofNat_add_q837l]
      exact Or.inr (Or.inl (inMeta_of hsi hma (by omega)))
    have hQ : ∀ y, y < 16 → s2.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) =
        s1.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (notA2_reg hsi hsep (hreg y hy) (lw2_free hsi hx hy))
    refine ⟨bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) f1, ?_⟩
    have f2' : BytesAt s1.mem (st.freeMetaRing[i] + BitVec.ofNat 64 8)
        (leBytes64 (ringNext st.freeMetaRing i)) := f2
    exact bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) f2'
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have Fx := hF x hx
    have hg0 := hgroups x hx
    obtain ⟨v1, v2, v4, v3⟩ := hv x hx
    obtain ⟨x', hx', e1, e2, e3⟩ := hgeo x hx
    rw [hf x hx]
    unfold LkOnly2
    have hbF : ∀ y, y < fpLen x → s2.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) =
        s1.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (by rw [← e2]; exact lw2_fpY hsi hsep hx' (by rw [e3]; exact hy))
    have hmF : ∀ y, (y < 40 ∧ ((16 ≤ y ∧ y < 24) ∨ 32 ≤ y)) →
        s2.mem.read8 (x.metaAddr + BitVec.ofNat 64 y) = s1.mem.read8 (x.metaAddr + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (by
        rw [← e1]; exact notA2_reg hsi hsep (meta_reg hsi hx' hy.1) (lw2_other hsi hx' hy.1 hy.2))
    have hfp := Fx.fp
    have hS := Fx.stride
    dsimp only [GroupRep] at hg0 ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hg0
    refine ⟨v1, v2,
      bytesAt_off hp _ hmF 16 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h3,
      v4, v3,
      bytesAt_off hp _ hmF 32 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h6,
      bytesAt_off0 hp _ (Q := fun y => y < fpLen x) hbF (fun i hi => by
        rw [len_leBytes64_q837l] at hi; omega) h7,
      isRw_tr hp h8, by
        show s2.mem.read8 (x.groupAddr + 8#64) &&& 31#8 = BitVec.ofNat 8 (x.activeIdx % 32)
        rw [hbF 8 (by omega)]; exact h9, rwAt_tr hp h10, fun j hj => ?_, ?_, ?_⟩
    · exact slotRep_tr hp Fx hj (fun y hy => hbF y (by
        obtain ⟨y1, y2, -⟩ := hy
        have y2' : y < 12 + j * x.stride + x.stride := y2
        have := mul_succ_le (S := x.stride) (show j < x.lastIdx + 1 by have := Fx.len; omega)
        omega)) (h11 j hj)
    · intro hpos
      obtain ⟨e1, e2⟩ := h12 hpos
      refine ⟨bytesAt_off hp _ (Q := fun y => y < fpLen x) hbF _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
      simp at hi; subst hi
      have := Fx.top hpos
      show 12 + (x.lastIdx + 1) * x.stride + 0 < fpLen x
      omega
    · intro h0 hlt
      refine bytesAt_off hp _ (Q := fun y => y < fpLen x) hbF _ (fun i hi => ?_) (h13 h0 hlt)
      simp at hi; subst hi
      have : fpLen x = x.nestedBytes := by unfold fpLen; simp [show x.mapPages = 0 from h0]
      have hlt' : 12 + (x.lastIdx + 1) * x.stride < x.nestedBytes := hlt
      show 12 + (x.lastIdx + 1) * x.stride + 0 < fpLen x
      omega

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R45
/-!
# q812 `nontrivial_free` (Brief S): `MRep` of the model for `next ∉ {0, m}`

`fZ`, `stZ`: the state after the dequeue stores (`mJC`): the survivors `fixC`ed, the freed group
with zero links, `y`'s ring entry erased. `VD.postCEq`: `postC` as an update of `st`.
`VD.mrepC`: `MRep` of `postC` from `MRep` of `stZ` and the stores of `gE` (`EW ∨ ActW`) with the new
context words, as `VD.mrepD`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)} {M : BitVec 64}
  {ri : Nat}

theorem VD.postCEq (V : VD st gPos idx g h3 req off) {y : GroupDesc} :
    postC st gPos idx req off M u q us y ri =
      { st with groups := (st.groups.eraseIdx gPos).map (fixC (cPv (withUserSlot st gPos idx req off) y ri) (cN (withUserSlot st gPos idx req off) y ri) (decide (ri = 0))), freeMetaRing := st.freeMetaRing ++ [M], usageByClass := u, seq := q, unmapSeq := us, activeRings := st.activeRings.set y.sc ((cR (withUserSlot st gPos idx req off) y).eraseIdx ri) } := by
  have e1 : (withUserSlot st gPos idx req off).groups.eraseIdx gPos = st.groups.eraseIdx gPos := by
    rw [V.w]; exact List.eraseIdx_set_eq
  have e2 : (withUserSlot st gPos idx req off).activeRings = st.activeRings := by rw [V.w]
  have e3 : (withUserSlot st gPos idx req off).freeMetaRing = st.freeMetaRing := by rw [V.w]
  unfold postC stC
  rw [e1, e2, e3]
  generalize cPv (withUserSlot st gPos idx req off) y ri = A
  generalize cN (withUserSlot st gPos idx req off) y ri = B
  generalize cR (withUserSlot st gPos idx req off) y = R
  rw [V.w]

theorem VD.mrepC (V : VD st gPos idx g h3 req off) {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (hsep : MSep env (withUserSlot st gPos idx req off) rs)
    {s1 s2 : State} (h1 : MRep s1 (stZ st (withUserSlot st gPos idx req off) V.gW ri))
    (W : Q772.Wrote (fun a => EW (withUserSlot st gPos idx req off) g.metaAddr a ∨ ActW a) s1.mem s2.mem)
    (hact : ∀ sc', sc' < 48 → U64At s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc'))
      (activeHeadMeta (postC st gPos idx req off g.metaAddr u q us V.gW ri) sc'))
    (hhead : U64At s2.mem (mallocCtxAddr + 0x10#64) ((st.freeMetaRing ++ [g.metaAddr]).headD 0#64))
    (husage : ∀ sc, sc < 48 →
      U64At s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) (u.getD sc 0#64))
    (hus : ∀ i, i < 32 → BytesAt s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [us.getD i 0#8])
    (hseq : BytesAt s2.mem (mallocCtxAddr + 0x390#64) [q])
    (hfree : ∀ i (h : i < (st.freeMetaRing ++ [g.metaAddr]).length),
      FreeMetaRep s2.mem (st.freeMetaRing ++ [g.metaAddr]) i ((st.freeMetaRing ++ [g.metaAddr])[i]'h))
    (hb : s2.os.brk = s1.os.brk) (hbs : s2.os.brkStart = s1.os.brkStart) :
    MRep s2 (postC st gPos idx req off g.metaAddr u q us V.gW ri) := by
  have hsi := V.hsi
  have hM : ∃ x ∈ (withUserSlot st gPos idx req off).groups, x.metaAddr = g.metaAddr :=
    ⟨V.gW, V.wmem, rfl⟩
  have hMs : MS g.metaAddr := by have := metaForm hsi V.wmem; exact this
  have hp : PV s1.mem s2.mem := fun a => ⟨W.perm a, W.vm a⟩
  have eMA : (withUserSlot st gPos idx req off).metaAreas = st.metaAreas := by rw [V.w]
  obtain ⟨hctx, hmas, hfree0, hgroups, hav, hb1, hb2⟩ := h1
  rw [V.postCEq] at hact ⊢
  have hC : ∀ o, (o < 0x3a0 ∧ ¬ ((0x10 ≤ o ∧ o < 0x18) ∨ (0x1d0 ≤ o ∧ o < 0x370) ∨ o = 0x390) ∧
      (o < 0x50 ∨ 0x1d0 ≤ o)) →
      s2.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) =
        s1.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) :=
    fun o ho => W.rd _ (fun h => h.elim
      (ew_img hsi hsep hM (heapStatic_image (ctx_hs o ho.1)) (ctx_notCW o ho.1 ho.2.1))
      (ctx_notAct o (by omega)))
  refine ⟨?_, fun ma hma' => ?_, hfree, fun y hy => ?_, fun i hi => by rw [(hp _).1]; exact hav i hi,
    by rw [hb]; exact hb1, by rw [hbs]; exact hb2⟩
  · dsimp only [CtxRep] at hctx ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20⟩ := hctx
    refine ⟨bytesAt_off0 hp _ hC (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c1,
      bytesAt_off hp _ hC 0x08 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c2,
      bytesAt_off hp _ hC 0x0c (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c3,
      hhead,
      bytesAt_off hp _ hC 0x18 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c5,
      bytesAt_off hp _ hC 0x20 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c6,
      bytesAt_off hp _ hC 0x28 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c7,
      bytesAt_off hp _ hC 0x30 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c8,
      bytesAt_off hp _ hC 0x38 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c9,
      bytesAt_off hp _ hC 0x40 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c10,
      bytesAt_off hp _ hC 0x48 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c11,
      hact, husage, hus,
      fun i hi => bytesAt_off hp _ hC _ (fun j hj => by simp at hj; omega) (c15 i hi),
      hseq,
      bytesAt_off hp _ hC 0x391 (fun j hj => by simp at hj; omega) c17,
      bytesAt_off hp _ hC 0x398 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c18,
      bytesAt_off0 hp mallocLockAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (fun h => h.elim
          (ew_img hsi hsep hM (heapStatic_image (lock_hs i hi)) (lock_notCW i hi)) (lock_notAct i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c19,
      bytesAt_off0 hp mallocReplacedAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (fun h => h.elim
          (ew_img hsi hsep hM (heapStatic_image (repl_hs i hi)) (repl_notCW i hi)) (repl_notAct i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c20⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hmas ma hma'
    have hma2 : ma ∈ (withUserSlot st gPos idx req off).metaAreas := by rw [eMA]; exact hma'
    have hc' := si_metaAreas hsi ma hma2
    unfold PURE_USER_VA_LIMIT at hc'
    have hQ : ∀ y, y < 24 →
        s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (fun h => h.elim (ew_hdr hsi hsep hMs hma2 hy)
        (nAct hsep (Or.inr (Or.inl (inMeta_of hsi hma2 (by omega))))))
    exact ⟨rwAt_tr hp m1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) m2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (m3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) m4⟩
  · obtain ⟨z, hzE, rfl⟩ := List.mem_map.1 hy
    have hzS : z ∈ st.groups := (List.eraseIdx_sublist _ _).subset hzE
    have hzne : z ≠ g := ((mem_erase_iff' GroupDesc.groupId V.hg V.ids).1 hzE).1
    have hid : z.groupId ≠ g.groupId := fun e => hzne (V.eq hzS e)
    have hzW := V.memW hzS hid
    have hmne : z.metaAddr ≠ g.metaAddr := by
      intro e
      have := nodup_map_inj (si_metas' hsi) hzW V.wmem e
      exact hid (by rw [this]; rfl)
    have hZ : fixC (cPv (withUserSlot st gPos idx req off) V.gW ri) (cN (withUserSlot st gPos idx req off) V.gW ri)
        (decide (ri = 0)) z ∈ (st.groups.map (fZ (withUserSlot st gPos idx req off) V.gW ri)) := by
      have e : fZ (withUserSlot st gPos idx req off) V.gW ri z =
          fixC (cPv (withUserSlot st gPos idx req off) V.gW ri) (cN (withUserSlot st gPos idx req off) V.gW ri)
            (decide (ri = 0)) z := by
        unfold fZ; rw [if_neg (show ¬ z.groupId = V.gW.groupId from hid)]
      rw [← e]; exact List.mem_map_of_mem hzS
    have Fx : GFacts (fixC (cPv (withUserSlot st gPos idx req off) V.gW ri)
        (cN (withUserSlot st gPos idx req off) V.gW ri) (decide (ri = 0)) z) := by
      have F0 := gfacts (si_wf hsi z hzW)
      exact ⟨F0.stride, F0.len, F0.fp, F0.top, F0.bound, F0.slot⟩
    have F0 := gfacts (si_wf hsi z hzW)
    exact groupRep_tr hp Fx
      (fun y hy _ => W.rd _ (fun h => h.elim (ew_fp hsi hsep hM hzW hy) (nAct hsep (Or.inl (by
        have hy' : y < fpLen z := hy
        have hfp : InFp z (z.groupAddr + BitVec.ofNat 64 y) := by
          have := F0.bound
          unfold InFp InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; exact ⟨by omega, by omega⟩
        exact fp_top hsi _ z hzW (Nat.lt_succ_self _) hfp)))))
      (fun y hy => W.rd _ (fun h => h.elim (ew_meta hsi hsep hzW hmne hMs hy)
        (nAct hsep (meta_reg hsi hzW hy)))) (hgroups _ hZ)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R46
/-!
# q812 `nontrivial_free` (Brief S): the stores of `mJC` (dequeue from a ring with other groups)

`CJ sc M Pv N hd`: the bytes `mJC` writes (`Pv->next`, `N->prev`, `active[sc]` and `N`'s masks
when `hd`, `M`'s links). `mJC_wrote`. `md`: equal meta-slot addresses have equal slot and offset.
`cj_meta`/`cj_ctx`: bytes `mJC` leaves alone.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem wstep32 {A : BitVec 64 → Prop} {m0 m : Memory} (W : Q772.Wrote A m0 m) {a : BitVec 64}
    (hin : Q772.InSet A a 4) (hr : Q772.RwN m0 a 4) (v : BitVec 32) :
    Q772.Wrote A m0 (m.write32 a v) :=
  W.trans_q837l (Q772.Wrote.w32 v hin (W.rwN hr))

theorem e18 (N : BitVec 64) : N + 0x18#64 = N + BitVec.ofNat 64 24 := rfl
theorem e1c (N : BitVec 64) : N + 0x1c#64 = N + BitVec.ofNat 64 28 := rfl

theorem mJC_wrote {m : Memory} {M Pv N AH : BitVec 64} {sc : Nat} (FR : BitVec 32) (ai : Nat)
    (hP8 : Q772.RwN m (Pv + 8#64) 8) (hN : Q772.RwN m N 8) (hA : M = AH → Q772.RwN m (activeA sc) 8)
    (h0 : Q772.RwN m M 8) (h8 : Q772.RwN m (M + 8#64) 8)
    (hN18 : M = AH → Q772.RwN m (N + 0x18#64) 4) (hN1c : M = AH → Q772.RwN m (N + 0x1c#64) 4) :
    Q772.Wrote (CJ sc M Pv N (decide (M = AH))) m (mJC m M Pv N AH sc FR ai) := by
  have W1 := wstep (Q772.Wrote.refl (CJ sc M Pv N (decide (M = AH))) m)
    (fun j hj => Or.inr (Or.inr (Or.inl ⟨8 + j, by omega, by omega, off8 Pv j⟩))) hP8 N
  have W2 := wstep W1 (fun j hj => Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))) hN Pv
  have W3 : Q772.Wrote (CJ sc M Pv N (decide (M = AH))) m
      (if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N) := by
    by_cases h : M = AH
    · rw [if_pos h]
      exact wstep W2 (fun j hj => Or.inl ⟨decide_eq_true h, j, hj, rfl⟩) (hA h) N
    · rw [if_neg h]; exact W2
  have W4 := wstep W3 (fun j hj => Or.inr (Or.inl ⟨j, by omega, rfl⟩)) h0 0#64
  have W5 := wstep W4 (fun j hj => Or.inr (Or.inl ⟨8 + j, by omega, off8 M j⟩)) h8 0#64
  unfold mJC
  by_cases h : M = AH
  · rw [if_pos h]
    unfold mAct mDq
    rw [if_pos h] at W5
    rw [if_pos h]
    have W6 := wstep32 W5 (fun j hj => Or.inr (Or.inr (Or.inr (Or.inr ⟨decide_eq_true h, 28 + j,
      by omega, by omega, by rw [e1c, add_ofNat_add_q837l]⟩)))) (hN1c h) (FR &&& (0#32 - 2#32 <<< ai))
    exact wstep32 W6 (fun j hj => Or.inr (Or.inr (Or.inr (Or.inr ⟨decide_eq_true h, 24 + j,
      by omega, by omega, by rw [e18, add_ofNat_add_q837l]⟩)))) (hN18 h) (actM ai &&& FR)
  · rw [if_neg h]; unfold mDq; rw [if_neg h]; rw [if_neg h] at W5; exact W5

theorem md {a b : BitVec 64} (ha : MS a) (hb : MS b) {o1 o2 : Nat} (h1 : o1 < 40) (h2 : o2 < 40)
    (h : a + BitVec.ofNat 64 o1 = b + BitVec.ofNat 64 o2) : a = b ∧ o1 = o2 := by
  have e := ms_eq ha hb h1 h2 h
  subst e
  exact ⟨rfl, ms_off ha h1 h2 h⟩

/-- A meta-slot byte `mJC` leaves alone. -/
theorem cj_meta {sc : Nat} (hsc : sc < 48) {M Pv N S : BitVec 64} {hd : Bool} (hM : MS M) (hPv : MS Pv)
    (hN : MS N) (hS : MS S) {o : Nat} (ho : o < 40) (hni : ¬ InImage (S + BitVec.ofNat 64 o))
    (c1 : S ≠ M ∨ 16 ≤ o) (c2 : S ≠ Pv ∨ o < 8 ∨ 16 ≤ o) (c3 : S ≠ N ∨ 8 ≤ o)
    (c4 : hd = true → S ≠ N ∨ o < 24 ∨ 32 ≤ o) :
    ¬ CJ sc M Pv N hd (S + BitVec.ofNat 64 o) := by
  rintro (⟨h1, j, hj, he⟩ | ⟨y, hy, he⟩ | ⟨y, hy1, hy2, he⟩ | ⟨y, hy, he⟩ | ⟨h1, y, hy1, hy2, he⟩)
  · exact hni (by rw [he, activeA, ctx_off]; exact heapStatic_image (ctx_hs _ (by omega)))
  · obtain ⟨e1, e2⟩ := md hS hM ho (by omega) he
    rcases c1 with c | c
    · exact c e1
    · omega
  · obtain ⟨e1, e2⟩ := md hS hPv ho (by omega) he
    rcases c2 with c | c | c
    · exact c e1
    · omega
    · omega
  · obtain ⟨e1, e2⟩ := md hS hN ho (by omega) he
    rcases c3 with c | c
    · exact c e1
    · omega
  · obtain ⟨e1, e2⟩ := md hS hN ho (by omega) he
    rcases c4 h1 with c | c | c
    · exact c e1
    · omega
    · omega

/-- A context byte off `active[sc]` is not in `CJ`. -/
theorem cj_ctx {sc : Nat} {M Pv N : BitVec 64} {hd : Bool}
    (hni : ∀ S, (S = M ∨ S = Pv ∨ S = N) → ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y))
    {o : Nat} (ho : o < 0x3a0) (hn : o < 0x50 + 8 * sc ∨ 0x50 + 8 * sc + 8 ≤ o) (hsc : sc < 48) :
    ¬ CJ sc M Pv N hd (mallocCtxAddr + BitVec.ofNat 64 o) := by
  have himg := heapStatic_image (ctx_hs o ho)
  rintro (⟨-, j, hj, he⟩ | ⟨y, hy, he⟩ | ⟨y, hy1, hy2, he⟩ | ⟨y, hy, he⟩ | ⟨-, y, hy1, hy2, he⟩)
  · rw [activeA, ctx_off] at he
    have := ctx_inj ho (by omega) he
    omega
  · exact hni M (Or.inl rfl) y (by omega) (he ▸ himg)
  · exact hni Pv (Or.inr (Or.inl rfl)) y (by omega) (he ▸ himg)
  · exact hni N (Or.inr (Or.inr rfl)) y (by omega) (he ▸ himg)
  · exact hni N (Or.inr (Or.inr rfl)) y (by omega) (he ▸ himg)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R47
/-!
# q812 `nontrivial_free` (Brief S): the words `mJC` leaves

`JCR m M Pv N AH sc`: the entry facts for `mJC` (meta slots, distinctness, read-write words, the
metas off the image). `JCR.wN`, `wP`, `wM0`, `wM8`, `wAv`, `wFr`, `wA`: the words it stores, as read
at the end. `JCR.wrote`, `JCR.keep`: the written set and the bytes it leaves.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem kw64 {m : Memory} {c a : BitVec 64} {bs : List (BitVec 8)} (hrw : Q772.RwN m c 8) (v : BitVec 64)
    (hd : ∀ i < bs.length, ∀ j < 8, a + BitVec.ofNat 64 i ≠ c + BitVec.ofNat 64 j)
    (h : BytesAt m a bs) : BytesAt (m.write64 c v) a bs :=
  bytesAt_wr (Q772.Wrote.w64_q837l (A := fun z => ∃ j < 8, z = c + BitVec.ofNat 64 j) v
    (fun j hj => ⟨j, hj, rfl⟩) hrw) (fun i hi ⟨j, hj, he⟩ => hd i hi j hj he) h

theorem kw32 {m : Memory} {c a : BitVec 64} {bs : List (BitVec 8)} (hrw : Q772.RwN m c 4) (v : BitVec 32)
    (hd : ∀ i < bs.length, ∀ j < 4, a + BitVec.ofNat 64 i ≠ c + BitVec.ofNat 64 j)
    (h : BytesAt m a bs) : BytesAt (m.write32 c v) a bs :=
  bytesAt_wr (Q772.Wrote.w32 (A := fun z => ∃ j < 4, z = c + BitVec.ofNat 64 j) v
    (fun j hj => ⟨j, hj, rfl⟩) hrw) (fun i hi ⟨j, hj, he⟩ => hd i hi j hj he) h

theorem mne {S T : BitVec 64} (hS : MS S) (hT : MS T) {o1 o2 : Nat} (h1 : o1 < 40) (h2 : o2 < 40)
    (h : S ≠ T ∨ o1 ≠ o2) : S + BitVec.ofNat 64 o1 ≠ T + BitVec.ofNat 64 o2 := fun e => by
  obtain ⟨a, b⟩ := md hS hT h1 h2 e
  rcases h with h | h
  · exact h a
  · exact h b

section
variable {m : Memory} {M Pv N AH : BitVec 64} {sc : Nat}

theorem JCR.wrote (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) :
    Q772.Wrote (CJ sc M Pv N (decide (M = AH))) m (mJC m M Pv N AH sc FR ai) :=
  mJC_wrote FR ai J.rP8 J.rN J.rA J.r0 J.r8 J.r18 J.r1c

theorem img_ne {S : BitVec 64} (hni : ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y)) {o : Nat} (ho : o < 40)
    {c : BitVec 64} (hc : ∀ j, j < 8 → InImage (c + BitVec.ofNat 64 j)) {j : Nat} (hj : j < 8) :
    S + BitVec.ofNat 64 o ≠ c + BitVec.ofNat 64 j := fun e => hni o ho (e ▸ hc j hj)

theorem e8 (S : BitVec 64) (j : Nat) : S + 8#64 + BitVec.ofNat 64 j = S + BitVec.ofNat 64 (8 + j) := off8 S j
theorem e18' (S : BitVec 64) (j : Nat) : S + 0x18#64 + BitVec.ofNat 64 j = S + BitVec.ofNat 64 (24 + j) := by
  rw [e18, add_ofNat_add_q837l]
theorem e1c' (S : BitVec 64) (j : Nat) : S + 0x1c#64 + BitVec.ofNat 64 j = S + BitVec.ofNat 64 (28 + j) := by
  rw [e1c, add_ofNat_add_q837l]

theorem len8 {i : Nat} {v : BitVec 64} (hi : i < (leBytes64 v).length) : i < 8 := by
  simp [leBytes64] at hi; omega

/-- The tail of `mJC` after the stores to `M`: `mAct` when `M = AH`. -/
theorem JCR.tailAct (J : JCR m M Pv N AH sc) {m5 : Memory} (W5 : Q772.Wrote (fun _ => True) m m5)
    (FR : BitVec 32) (ai : Nat) {S : BitVec 64} (hS : MS S) {o : Nat} {w : BitVec 64} (ho : o + 8 ≤ 40)
    (hd : S ≠ N ∨ o + 8 ≤ 24) (h : U64At m5 (S + BitVec.ofNat 64 o) w) (hMA : M = AH) :
    U64At (mAct m5 N FR ai) (S + BitVec.ofNat 64 o) w := by
  unfold mAct
  have h1 := kw32 (W5.rwN (J.r1c hMA)) (FR &&& (0#32 - 2#32 <<< ai)) (fun i hi j hj => by
    rw [add_ofNat_add_q837l, e1c']
    exact mne hS J.hN (by have := len8 hi; omega) (by omega) (by
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by have := len8 hi; omega))) h
  have W6 := W5.trans_q837l (Q772.Wrote.w32 (A := fun _ => True) (FR &&& (0#32 - 2#32 <<< ai)) (fun _ _ => trivial)
    (W5.rwN (J.r1c hMA)))
  exact kw32 (W6.rwN (J.r18 hMA)) (actM ai &&& FR) (fun i hi j hj => by
    rw [add_ofNat_add_q837l, e18']
    exact mne hS J.hN (by have := len8 hi; omega) (by omega) (by
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by have := len8 hi; omega))) h1

/-- A word of a meta slot after the two stores to `M`, from the memory before them. -/
theorem JCR.keepM (J : JCR m M Pv N AH sc) {m3 : Memory} (W3 : Q772.Wrote (fun _ => True) m m3)
    {S : BitVec 64} (hS : MS S) {o : Nat} {w : BitVec 64} (ho : o + 8 ≤ 40) (hd : S ≠ M ∨ 16 ≤ o)
    (h : U64At m3 (S + BitVec.ofNat 64 o) w) :
    U64At ((m3.write64 M 0#64).write64 (M + 8#64) 0#64) (S + BitVec.ofNat 64 o) w := by
  have h1 := kw64 (W3.rwN J.r0) 0#64 (fun i hi j hj => by
    rw [add_ofNat_add_q837l]
    have := mne hS J.hM (o1 := o + i) (o2 := 0 + j) (by have := len8 hi; omega) (by omega) (by
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by omega))
    simpa using this) h
  have W4 := W3.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) 0#64 (fun _ _ => trivial) (W3.rwN J.r0))
  exact kw64 (W4.rwN J.r8) 0#64 (fun i hi j hj => by
    rw [add_ofNat_add_q837l, e8]
    exact mne hS J.hM (by have := len8 hi; omega) (by omega) (by
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by omega))) h1

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R48
/-!
# q812 `nontrivial_free` (Brief S): the words `mJC` stores, read at the end

`JCR.fin`: a meta word after the unlink survives the rest of `mJC` (off `M`'s links and, when
`M = AH`, off `N`'s masks). `JCR.wN` (`N->prev = Pv`), `wP` (`Pv->next = N`), `wM0`/`wM8` (`M`'s
links zero), `wAv`/`wFr` (`N`'s masks after the activation), `wA` (`active[sc] = N`), `keep`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {m : Memory} {M Pv N AH : BitVec 64} {sc : Nat}

theorem JCR.W2 (J : JCR m M Pv N AH sc) : Q772.Wrote (fun _ => True) m (mD1 m Pv N) := by
  have W1 := Q772.Wrote.w64_q837l (A := fun _ => True) N (fun _ _ => trivial) J.rP8
  exact W1.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) Pv (fun _ _ => trivial) (W1.rwN J.rN))

theorem JCR.W3 (J : JCR m M Pv N AH sc) :
    Q772.Wrote (fun _ => True) m (if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N) := by
  by_cases h : M = AH
  · rw [if_pos h]
    exact J.W2.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) N (fun _ _ => trivial) (J.W2.rwN (J.rA h)))
  · rw [if_neg h]; exact J.W2

theorem JCR.W5 (J : JCR m M Pv N AH sc) : Q772.Wrote (fun _ => True) m (mDq m M Pv N AH sc) := by
  have W4 := J.W3.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) 0#64 (fun _ _ => trivial) (J.W3.rwN J.r0))
  exact W4.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) 0#64 (fun _ _ => trivial) (W4.rwN J.r8))

/-- A meta word after the unlink survives the rest of `mJC`. -/
theorem JCR.fin (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) {S : BitVec 64} (hS : MS S) {o : Nat}
    {w : BitVec 64} (ho : o + 8 ≤ 40) (hdM : S ≠ M ∨ 16 ≤ o) (hdN : M = AH → S ≠ N ∨ o + 8 ≤ 24)
    (hSni : ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y))
    (h : U64At (mD1 m Pv N) (S + BitVec.ofNat 64 o) w) :
    U64At (mJC m M Pv N AH sc FR ai) (S + BitVec.ofNat 64 o) w := by
  have h3 : U64At (if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N)
      (S + BitVec.ofNat 64 o) w := by
    by_cases hA : M = AH
    · rw [if_pos hA]
      exact kw64 (J.W2.rwN (J.rA hA)) N (fun i hi j hj => by
        rw [add_ofNat_add_q837l]
        exact img_ne hSni (by have := len8 hi; omega) (act_img' J.hsc) hj) h
    · rw [if_neg hA]; exact h
  have h5 := J.keepM J.W3 hS ho hdM h3
  have e5 : ((if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N).write64 M 0#64).write64
      (M + 8#64) 0#64 = mDq m M Pv N AH sc := rfl
  rw [e5] at h5
  unfold mJC
  by_cases hA : M = AH
  · rw [if_pos hA]
    exact J.tailAct J.W5 FR ai hS ho (hdN hA) h5 hA
  · rw [if_neg hA]; exact h5

theorem a0 (S : BitVec 64) : S = S + BitVec.ofNat 64 0 := by simp

theorem JCR.wN (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) :
    U64At (mJC m M Pv N AH sc FR ai) N Pv := by
  have h : U64At (mD1 m Pv N) (N + BitVec.ofNat 64 0) Pv := by
    rw [← a0]; unfold mD1
    exact u64w ((Q772.Wrote.w64_q837l (A := fun _ => True) N (fun _ _ => trivial) J.rP8).rwN J.rN)
  have := J.fin FR ai J.hN (by omega) (Or.inl (Ne.symm J.hMN)) (fun _ => Or.inr (by omega))
    (J.ni N (Or.inr (Or.inr rfl))) h
  rwa [← a0] at this

theorem JCR.wP (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) :
    U64At (mJC m M Pv N AH sc FR ai) (Pv + 8#64) N := by
  have h : U64At (mD1 m Pv N) (Pv + BitVec.ofNat 64 8) N := by
    have h1 : U64At (m.write64 (Pv + 8#64) N) (Pv + BitVec.ofNat 64 8) N := u64w J.rP8
    unfold mD1
    exact kw64 ((Q772.Wrote.w64_q837l (A := fun _ => True) N (fun _ _ => trivial) J.rP8).rwN J.rN) Pv
      (fun i hi j hj => by
        rw [add_ofNat_add_q837l]
        have := mne J.hPv J.hN (o1 := 8 + i) (o2 := 0 + j) (by have := len8 hi; omega) (by omega)
          (by by_cases e : Pv = N
              · exact Or.inr (by omega)
              · exact Or.inl e)
        simpa using this) h1
  have := J.fin FR ai J.hPv (by omega) (Or.inl (Ne.symm J.hMP)) (fun _ => by
      by_cases e : Pv = N
      · exact Or.inr (by omega)
      · exact Or.inl e)
    (J.ni Pv (Or.inr (Or.inl rfl))) h
  exact this

theorem JCR.wM (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) :
    U64At (mJC m M Pv N AH sc FR ai) M 0#64 ∧ U64At (mJC m M Pv N AH sc FR ai) (M + 8#64) 0#64 := by
  have W4 := J.W3.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) 0#64 (fun _ _ => trivial) (J.W3.rwN J.r0))
  have h0 : U64At (mDq m M Pv N AH sc) (M + BitVec.ofNat 64 0) 0#64 := by
    rw [← a0]
    have h1 : U64At ((if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N).write64 M 0#64)
        M 0#64 := u64w (J.W3.rwN J.r0)
    unfold mDq
    exact kw64 (W4.rwN J.r8) 0#64 (fun i hi j hj => by
      rw [e8]
      have := mne J.hM J.hM (o1 := 0 + i) (o2 := 8 + j) (by have := len8 hi; omega) (by omega)
        (Or.inr (by have := len8 hi; omega))
      simpa using this) h1
  have h8 : U64At (mDq m M Pv N AH sc) (M + BitVec.ofNat 64 8) 0#64 := u64w (W4.rwN J.r8)
  unfold mJC
  by_cases hA : M = AH
  · rw [if_pos hA]
    have r0 := J.tailAct J.W5 FR ai J.hM (by omega) (Or.inl J.hMN) h0 hA
    have r8 := J.tailAct J.W5 FR ai J.hM (by omega) (Or.inl J.hMN) h8 hA
    rw [← a0] at r0
    exact ⟨r0, r8⟩
  · rw [if_neg hA]
    rw [← a0] at h0
    exact ⟨h0, h8⟩

theorem JCR.wMask (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) (hA : M = AH) :
    U32At (mJC m M Pv N AH sc FR ai) (N + 0x18#64) (actM ai &&& FR) ∧
    U32At (mJC m M Pv N AH sc FR ai) (N + 0x1c#64) (FR &&& (0#32 - 2#32 <<< ai)) := by
  unfold mJC mAct
  rw [if_pos hA]
  have W6 := J.W5.trans_q837l (Q772.Wrote.w32 (A := fun _ => True) (FR &&& (0#32 - 2#32 <<< ai))
    (fun _ _ => trivial) (J.W5.rwN (J.r1c hA)))
  refine ⟨u32w _ (W6.rwN (J.r18 hA)), ?_⟩
  have h1 : U32At ((mDq m M Pv N AH sc).write32 (N + 0x1c#64) (FR &&& (0#32 - 2#32 <<< ai))) (N + 0x1c#64)
      (FR &&& (0#32 - 2#32 <<< ai)) := u32w _ (J.W5.rwN (J.r1c hA))
  exact kw32 (W6.rwN (J.r18 hA)) (actM ai &&& FR) (fun i hi j hj => by
    have hi4 : i < 4 := by simp [leBytes32] at hi; omega
    rw [e1c', e18']
    exact mne J.hN J.hN (by omega) (by omega) (Or.inr (by omega))) h1

theorem JCR.wA (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) (hA : M = AH) :
    U64At (mJC m M Pv N AH sc FR ai) (activeA sc) N := by
  have hni : ∀ S, (S = M ∨ S = Pv ∨ S = N) → ∀ y, y < 40 → ∀ j, j < 8 →
      activeA sc + BitVec.ofNat 64 j ≠ S + BitVec.ofNat 64 y :=
    fun S hS y hy j hj e => J.ni S hS y hy (e ▸ act_img' J.hsc j hj)
  have h3 : U64At (if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N) (activeA sc) N := by
    rw [if_pos hA]; exact u64w (J.W2.rwN (J.rA hA))
  have W4 := J.W3.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) 0#64 (fun _ _ => trivial) (J.W3.rwN J.r0))
  have h4 := kw64 (J.W3.rwN J.r0) 0#64 (fun i hi j hj => by
    have := hni M (Or.inl rfl) (0 + j) (by omega) i (len8 hi)
    simpa using this) h3
  have h5 := kw64 (W4.rwN J.r8) 0#64 (fun i hi j hj => by
    rw [e8]; exact hni M (Or.inl rfl) _ (by omega) i (len8 hi)) h4
  have e5 : ((if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N).write64 M 0#64).write64
      (M + 8#64) 0#64 = mDq m M Pv N AH sc := rfl
  rw [e5] at h5
  unfold mJC mAct
  rw [if_pos hA]
  have W6 := J.W5.trans_q837l (Q772.Wrote.w32 (A := fun _ => True) (FR &&& (0#32 - 2#32 <<< ai))
    (fun _ _ => trivial) (J.W5.rwN (J.r1c hA)))
  have h6 := kw32 (J.W5.rwN (J.r1c hA)) (FR &&& (0#32 - 2#32 <<< ai)) (fun i hi j hj => by
    rw [e1c']; exact hni N (Or.inr (Or.inr rfl)) _ (by omega) i (len8 hi)) h5
  exact kw32 (W6.rwN (J.r18 hA)) (actM ai &&& FR) (fun i hi j hj => by
    rw [e18']; exact hni N (Or.inr (Or.inr rfl)) _ (by omega) i (len8 hi)) h6

theorem JCR.keep (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) {a : BitVec 64} {bs : List (BitVec 8)}
    (hn : ∀ i, i < bs.length → ¬ CJ sc M Pv N (decide (M = AH)) (a + BitVec.ofNat 64 i))
    (h : BytesAt m a bs) : BytesAt (mJC m M Pv N AH sc FR ai) a bs :=
  bytesAt_wr (J.wrote FR ai) hn h

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R49
/-!
# q812 `nontrivial_free` (Brief S): active heads after the unlink

`CI.hd_iff`: `y` heads its ring (`M = AH`) iff `ri = 0`. `fmeta_stM`. `hdv`: the active head words
after the dequeue (`N` for `y`'s class when `y` was the head, else unchanged). `CI.ahmY`: any
state with `y`'s ring entry erased and the other metas found as in `X` has those heads.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat}

theorem CI.ahm_self (C : CI X i y ri) :
    activeHeadMeta X y.sc = (cA X y)[0]'(by rw [C.A_len]; have := C.h2; omega) := by
  rw [ahm_eq]
  have h0 : 0 < (cR X y).length := by have := C.h2; omega
  have hh : (X.activeRings.getD y.sc []).head? = some ((cR X y)[0]'h0) := by
    show (cR X y).head? = _
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  rw [hh]
  simp [cA]

theorem CI.hd_iff (C : CI X i y ri) : y.metaAddr = activeHeadMeta X y.sc ↔ ri = 0 := by
  rw [C.ahm_self]
  have h0 : 0 < (cR X y).length := by have := C.h2; omega
  exact C.meta_iff C.yl C.hri C.hR.symm h0

theorem fmeta_stM {st : MallocngState} {f : GroupDesc → GroupDesc} {ar : List (List Nat)}
    (h1 : ∀ x, (f x).groupId = x.groupId) (h2 : ∀ x, (f x).metaAddr = x.metaAddr) (gid : Nat) :
    fmeta (stM st f ar) gid = fmeta st gid := by
  unfold fmeta
  show (match (st.groups.map f).find? (fun x => x.groupId == gid) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == gid) ∘ f) = (fun x => x.groupId == gid) := by
    funext x; show ((f x).groupId == gid) = _; rw [h1]
  rw [this]
  cases st.groups.find? (fun x => x.groupId == gid) with
  | none => rfl
  | some x => exact h2 x

theorem CI.ahmY (C : CI X i y ri) {Y : MallocngState}
    (har : Y.activeRings = X.activeRings.set y.sc ((cR X y).eraseIdx ri))
    (hfm : ∀ gid, gid ≠ y.groupId → fmeta Y gid = fmeta X gid) (sc : Nat) :
    activeHeadMeta Y sc = hdv X y ri sc := by
  have hn := C.h2
  have hri := C.hri
  unfold hdv
  rw [ahm_eq, ahm_eq, har]
  by_cases e : sc = y.sc
  · subst e
    have eg : (X.activeRings.set y.sc ((cR X y).eraseIdx ri)).getD y.sc [] = (cR X y).eraseIdx ri := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self C.hsc]; rfl
    rw [eg]
    by_cases h0 : ri = 0
    · subst h0
      rw [if_pos ⟨rfl, rfl⟩]
      have hh : ((cR X y).eraseIdx 0).head? = some ((cR X y)[1]'(by omega)) := by
        rw [List.head?_eq_getElem?, List.getElem?_eraseIdx]
        simp [List.getElem?_eq_getElem (show 1 < (cR X y).length by omega)]
      rw [hh]
      simp only [Option.map_some, Option.getD_some]
      rw [hfm _ (C.entry_ne (by omega) (by omega))]
      have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
      show _ = ringNext (cA X y) 0
      rw [ringNext_get hA0]
      have e1 : 1 % (cA X y).length = 1 := by rw [C.A_len]; exact Nat.mod_eq_of_lt (by omega)
      simp only [Nat.zero_add, e1]
      simp only [cA, List.getElem_map]
    · rw [if_neg (fun h => h0 h.2)]
      have hh : ((cR X y).eraseIdx ri).head? = some ((cR X y)[0]'(by omega)) := by
        rw [List.head?_eq_getElem?, List.getElem?_eraseIdx]
        simp [show 0 < ri by omega, List.getElem?_eq_getElem (show 0 < (cR X y).length by omega)]
      have hh' : (X.activeRings.getD y.sc []).head? = some ((cR X y)[0]'(by omega)) := by
        show (cR X y).head? = _
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < (cR X y).length by omega)]
      rw [hh, hh']
      simp only [Option.map_some, Option.getD_some]
      exact hfm _ (C.entry_ne (by omega) (fun h => h0 h.symm))
  · rw [if_neg (fun h => e h.1)]
    have eg : (X.activeRings.set y.sc ((cR X y).eraseIdx ri)).getD sc [] = X.activeRings.getD sc [] := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
    rw [eg]
    cases hh : (X.activeRings.getD sc []).head? with
    | none => rfl
    | some gid =>
      simp only [Option.map_some, Option.getD_some]
      refine hfm gid (fun hg => ?_)
      have hm : gid ∈ X.activeRings.getD sc [] := List.mem_of_mem_head? (by rw [hh]; rfl)
      by_cases hs : sc < X.activeRings.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs] at hm
        obtain ⟨-, r2, -⟩ := si_ring C.hsi sc hs
        obtain ⟨z, hz, e1, e2⟩ := r2 _ hm
        have := nodup_map_inj (si_ids C.hsi) hz C.yl (e1.trans hg)
        subst this
        exact e e2.symm
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hm
        simp at hm

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R50
/-!
# q812 `nontrivial_free` (Brief S): `MRep` after the dequeue stores (`mJC`)

`VD.mrepMid`: from `MRep s1 st`, `MRep` of `{s1 with mem := mJC …}` for `stZ` (survivors
`fixC`ed, the freed group's links zero, its ring entry erased), by `mrepL2`: the links, masks and
active heads `mJC` stores (`JCR.wN/wP/wM/wMask/wA`), every other word kept (`cj_meta`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem cj_ctx2 {sc : Nat} {M Pv N : BitVec 64} {hd : Bool}
    (hni : ∀ S, (S = M ∨ S = Pv ∨ S = N) → ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y))
    {o : Nat} (ho : o < 0x3a0) (hn : hd = true → o < 0x50 + 8 * sc ∨ 0x50 + 8 * sc + 8 ≤ o) (hsc : sc < 48) :
    ¬ CJ sc M Pv N hd (mallocCtxAddr + BitVec.ofNat 64 o) := by
  have himg := heapStatic_image (ctx_hs o ho)
  rintro (⟨h1, j, hj, he⟩ | ⟨y, hy, he⟩ | ⟨y, hy1, hy2, he⟩ | ⟨y, hy, he⟩ | ⟨-, y, hy1, hy2, he⟩)
  · rw [activeA, ctx_off] at he
    have := ctx_inj ho (by omega) he
    have := hn h1
    omega
  · exact hni M (Or.inl rfl) y (by omega) (he ▸ himg)
  · exact hni Pv (Or.inr (Or.inl rfl)) y (by omega) (he ▸ himg)
  · exact hni N (Or.inr (Or.inr rfl)) y (by omega) (he ▸ himg)
  · exact hni N (Or.inr (Or.inr rfl)) y (by omega) (he ▸ himg)

theorem fZ_lk (X : MallocngState) (y : GroupDesc) (ri : Nat) (x : GroupDesc) :
    fZ X y ri x = LkOnly2 (fZ X y ri) x := by
  unfold LkOnly2 fZ; split <;> rfl

theorem fZ_gid (X : MallocngState) (y : GroupDesc) (ri : Nat) (x : GroupDesc) :
    (fZ X y ri x).groupId = x.groupId := by unfold fZ; split <;> rfl

theorem fZ_meta (X : MallocngState) (y : GroupDesc) (ri : Nat) (x : GroupDesc) :
    (fZ X y ri x).metaAddr = x.metaAddr := by unfold fZ; split <;> rfl

theorem keepJ {m : Memory} {M Pv N AH : BitVec 64} {sc : Nat} (J : JCR m M Pv N AH sc) (FR : BitVec 32)
    (ai : Nat) {S : BitVec 64} (hS : MS S) (hSni : ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y)) {o : Nat}
    {bs : List (BitVec 8)} (ho : o + bs.length ≤ 40)
    (c : ∀ k, o ≤ k → k < o + bs.length → (S ≠ M ∨ 16 ≤ k) ∧ (S ≠ Pv ∨ k < 8 ∨ 16 ≤ k) ∧ (S ≠ N ∨ 8 ≤ k) ∧
      (decide (M = AH) = true → S ≠ N ∨ k < 24 ∨ 32 ≤ k))
    (h : BytesAt m (S + BitVec.ofNat 64 o) bs) : BytesAt (mJC m M Pv N AH sc FR ai) (S + BitVec.ofNat 64 o) bs :=
  J.keep FR ai (fun i hi => by
    rw [add_ofNat_add_q837l]
    obtain ⟨c1, c2, c3, c4⟩ := c (o + i) (by omega) (by omega)
    exact cj_meta J.hsc J.hM J.hPv J.hN hS (by omega) (hSni _ (by omega)) c1 c2 c3 c4) h

theorem and1f (A : BitVec 8) {k : Nat} (hk : k < 32) (h : A &&& 0x1f#8 = BitVec.ofNat 8 (k % 32)) :
    A.toNat % 32 = k := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at this
  have e : (0x1f#8 : BitVec 8).toNat = 2 ^ 5 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod] at this
  simp at this
  omega

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {ri : Nat}

theorem VD.mrepMid (V : VD st gPos idx g h3 req off)
    (C : CI (withUserSlot st gPos idx req off) gPos V.gW ri) {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (hsep : MSep env (withUserSlot st gPos idx req off) rs) {s1 : State} (h1 : MRep s1 st)
    (J : JCR s1.mem g.metaAddr (cPv (withUserSlot st gPos idx req off) V.gW ri)
      (cN (withUserSlot st gPos idx req off) V.gW ri) (activeHeadMeta st g.sc) g.sc)
    (hPvG : ∃ x ∈ (withUserSlot st gPos idx req off).groups, x.metaAddr = cPv (withUserSlot st gPos idx req off) V.gW ri)
    (hNG : ∃ x ∈ (withUserSlot st gPos idx req off).groups, x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri)
    {FR : BitVec 32} {ai : Nat}
    (hFR : g.metaAddr = activeHeadMeta st g.sc → ∀ x ∈ st.groups,
      x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri → x.freedMask = FR ∧ x.activeIdx = ai) :
    MRep { s1 with mem := mJC s1.mem g.metaAddr (cPv (withUserSlot st gPos idx req off) V.gW ri) (cN (withUserSlot st gPos idx req off) V.gW ri) (activeHeadMeta st g.sc) g.sc FR ai } (stZ st (withUserSlot st gPos idx req off) V.gW ri) := by
  have hsi := V.hsi
  have hidsW := si_ids hsi
  have hmetW := si_metas' hsi
  have hAHW : activeHeadMeta (withUserSlot st gPos idx req off) g.sc = activeHeadMeta st g.sc := by
    rw [ahm_eq, ahm_eq]
    have e : (withUserSlot st gPos idx req off).activeRings = st.activeRings := by rw [V.w]
    rw [e]
    congr 1
    exact Option.map_congr (fun gid _ => V.fmetaW gid)
  have hhd : g.metaAddr = activeHeadMeta st g.sc ↔ ri = 0 := by
    rw [← hAHW]; have := C.hd_iff; exact this
  have mniW : ∀ x ∈ (withUserSlot st gPos idx req off).groups, ∀ y, y < 40 →
      ¬ InImage (x.metaAddr + BitVec.ofNat 64 y) :=
    fun x hx y hy => (hsep.1 _ (meta_reg hsi hx hy)).2.2.2
  have Wc := (J.wrote FR ai).mono_q837l (fun a (h : CJ _ _ _ _ _ a) => (by
    rcases h with ⟨-, j, hj, he⟩ | ⟨y, hy, he⟩ | ⟨y, hy1, hy2, he⟩ | ⟨y, hy, he⟩ | ⟨-, y, hy1, hy2, he⟩
    · exact Or.inr ⟨8 * g.sc + j, by have := J.hsc; omega, by rw [he, activeA, ctx_off, Nat.add_assoc]⟩
    · exact Or.inl ⟨V.gW, V.wmem, y, Or.inl hy, he⟩
    · obtain ⟨x, hx, ex⟩ := hPvG
      exact Or.inl ⟨x, hx, y, Or.inl hy2, by rw [ex]; exact he⟩
    · obtain ⟨x, hx, ex⟩ := hNG
      exact Or.inl ⟨x, hx, y, Or.inl (by omega), by rw [ex]; exact he⟩
    · obtain ⟨x, hx, ex⟩ := hNG
      exact Or.inl ⟨x, hx, y, Or.inr ⟨hy1, hy2⟩, by rw [ex]; exact he⟩ :
    LW2 (withUserSlot st gPos idx req off) a ∨ ActW a))
  refine mrepL2 hsi hsep (by rw [V.w]) (by rw [V.w]) (fun x hx => V.geo hx) (fun x hx => V.gfX hx)
    (fun x _ => fZ_lk _ _ _ x) h1 Wc (fun x hx => ?_) (fun sc hsc => ?_) rfl rfl
  · -- the words of `fZ x`
    obtain ⟨x', hx', ex1, -, -⟩ := V.geo hx
    have hxS : MS x.metaAddr := by have := metaForm hsi hx'; rw [ex1] at this; exact this
    have hxni : ∀ y, y < 40 → ¬ InImage (x.metaAddr + BitVec.ofNat 64 y) := by
      intro y hy; rw [← ex1]; exact mniW x' hx' y hy
    have hg := h1.2.2.2.1 x hx
    dsimp only [GroupRep] at hg
    obtain ⟨g1, g2, -, g4, g5, -⟩ := hg
    have g1' : U64At s1.mem (x.metaAddr + BitVec.ofNat 64 0) x.prevMeta := by rw [← a0]; exact g1
    by_cases hxg : x.groupId = V.gW.groupId
    · have exg : x = g := V.eq hx hxg
      subst exg
      have ef : fZ (withUserSlot st gPos idx req off) V.gW ri x = { x with prevMeta := 0#64, nextMeta := 0#64 } := by
        unfold fZ; rw [if_pos hxg]
      rw [ef]
      have hc : ∀ k, 24 ≤ k → k < 32 → (x.metaAddr ≠ x.metaAddr ∨ 16 ≤ k) ∧
          (x.metaAddr ≠ cPv (withUserSlot st gPos idx req off) V.gW ri ∨ k < 8 ∨ 16 ≤ k) ∧
          (x.metaAddr ≠ cN (withUserSlot st gPos idx req off) V.gW ri ∨ 8 ≤ k) ∧
          (decide (x.metaAddr = activeHeadMeta st x.sc) = true →
            x.metaAddr ≠ cN (withUserSlot st gPos idx req off) V.gW ri ∨ k < 24 ∨ 32 ≤ k) :=
        fun k h1 h2 => ⟨Or.inr (by omega), Or.inl J.hMP, Or.inl J.hMN, fun _ => Or.inl J.hMN⟩
      exact ⟨(J.wM FR ai).1, (J.wM FR ai).2,
        keepJ J FR ai hxS hxni (o := 24) (by simp [leBytes32]) (fun k h1 h2 => hc k h1 (by simp [leBytes32] at h2; omega)) g4,
        keepJ J FR ai hxS hxni (o := 28) (by simp [leBytes32]) (fun k h1 h2 => hc k (by omega) (by simp [leBytes32] at h2; omega)) g5⟩
    · have ef : fZ (withUserSlot st gPos idx req off) V.gW ri x =
          fixC (cPv (withUserSlot st gPos idx req off) V.gW ri) (cN (withUserSlot st gPos idx req off) V.gW ri)
            (decide (ri = 0)) x := by
        unfold fZ; rw [if_neg hxg]
      rw [ef]
      have hxW : x ∈ (withUserSlot st gPos idx req off).groups := V.memW hx hxg
      have hxM : x.metaAddr ≠ g.metaAddr := by
        intro e
        exact hxg (by rw [nodup_map_inj hmetW hxW V.wmem e])
      refine ⟨?_, ?_, ?_, ?_⟩
      · show U64At _ x.metaAddr (if x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri then
          cPv (withUserSlot st gPos idx req off) V.gW ri else x.prevMeta)
        by_cases hN : x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri
        · rw [if_pos hN, hN]; exact J.wN FR ai
        · rw [if_neg hN]
          have := keepJ J FR ai hxS hxni (o := 0) (by simp [leBytes64])
            (fun k h1 h2 => by
              simp [leBytes64] at h2
              exact ⟨Or.inl hxM, Or.inr (Or.inl (by omega)), Or.inl hN, fun _ => Or.inl hN⟩) g1'
          rwa [← a0] at this
      · show U64At _ (x.metaAddr + 8#64) (if x.metaAddr = cPv (withUserSlot st gPos idx req off) V.gW ri then
          cN (withUserSlot st gPos idx req off) V.gW ri else x.nextMeta)
        by_cases hP : x.metaAddr = cPv (withUserSlot st gPos idx req off) V.gW ri
        · rw [if_pos hP, hP]; exact J.wP FR ai
        · rw [if_neg hP]
          exact keepJ J FR ai hxS hxni (o := 8) (by simp [leBytes64])
            (fun k h1 h2 => by
              simp [leBytes64] at h2
              exact ⟨Or.inl hxM, Or.inl hP, Or.inr (by omega), fun _ => Or.inr (Or.inl (by omega))⟩) g2
      · show U32At _ (x.metaAddr + 24#64) (if decide (ri = 0) = true ∧
          x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri then actM x.activeIdx &&& x.freedMask
          else x.availMask)
        by_cases hc : decide (ri = 0) = true ∧ x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri
        · rw [if_pos hc]
          have hA : g.metaAddr = activeHeadMeta st g.sc := hhd.2 (of_decide_eq_true hc.1)
          obtain ⟨e1, e2⟩ := hFR hA x hx hc.2
          rw [e1, e2, hc.2]
          exact (J.wMask FR ai hA).1
        · rw [if_neg hc]
          exact keepJ J FR ai hxS hxni (o := 24) (by simp [leBytes32])
            (fun k h1 h2 => by
              simp [leBytes32] at h2
              refine ⟨Or.inl hxM, Or.inr (Or.inr (by omega)), Or.inr (by omega), fun hd => ?_⟩
              have hA : ri = 0 := hhd.1 (of_decide_eq_true hd)
              exact Or.inl (fun e => hc ⟨decide_eq_true hA, e⟩)) g4
      · show U32At _ (x.metaAddr + 28#64) (if decide (ri = 0) = true ∧
          x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri then
          x.freedMask &&& (0#32 - 2#32 <<< x.activeIdx) else x.freedMask)
        by_cases hc : decide (ri = 0) = true ∧ x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri
        · rw [if_pos hc]
          have hA : g.metaAddr = activeHeadMeta st g.sc := hhd.2 (of_decide_eq_true hc.1)
          obtain ⟨e1, e2⟩ := hFR hA x hx hc.2
          rw [e1, e2, hc.2]
          exact (J.wMask FR ai hA).2
        · rw [if_neg hc]
          exact keepJ J FR ai hxS hxni (o := 28) (by simp [leBytes32])
            (fun k h1 h2 => by
              simp [leBytes32] at h2
              refine ⟨Or.inl hxM, Or.inr (Or.inr (by omega)), Or.inr (by omega), fun hd => ?_⟩
              have hA : ri = 0 := hhd.1 (of_decide_eq_true hd)
              exact Or.inl (fun e => hc ⟨decide_eq_true hA, e⟩)) g5
  · -- the active heads
    have hY := C.ahmY (Y := stZ st (withUserSlot st gPos idx req off) V.gW ri) rfl
      (fun gid _ => by
        rw [stZ, fmeta_stM (fZ_gid _ _ _) (fZ_meta _ _ _), V.fmetaW]) sc
    show U64At (mJC s1.mem g.metaAddr (cPv (withUserSlot st gPos idx req off) V.gW ri) (cN (withUserSlot st gPos idx req off) V.gW ri) (activeHeadMeta st g.sc) g.sc FR ai) _ (activeHeadMeta (stZ st (withUserSlot st gPos idx req off) V.gW ri) sc)
    rw [hY]
    unfold hdv
    have hact0 := ctx_act h1.1 sc hsc
    by_cases hs : sc = V.gW.sc ∧ ri = 0
    · rw [if_pos hs]
      have hA : g.metaAddr = activeHeadMeta st g.sc := hhd.2 hs.2
      have := J.wA FR ai hA
      have e : sc = g.sc := hs.1
      subst e
      exact this
    · rw [if_neg hs]
      have hAW : activeHeadMeta (withUserSlot st gPos idx req off) sc = activeHeadMeta st sc := by
        rw [ahm_eq, ahm_eq]
        have e : (withUserSlot st gPos idx req off).activeRings = st.activeRings := by rw [V.w]
        rw [e]
        congr 1
        exact Option.map_congr (fun gid _ => V.fmetaW gid)
      rw [hAW]
      refine J.keep FR ai (fun i hi => ?_) hact0
      have hi8 := len8 hi
      rw [ctx_off]
      refine cj_ctx2 J.ni (by omega) (fun hd => ?_) J.hsc
      have hA : ri = 0 := hhd.1 (of_decide_eq_true hd)
      have : sc ≠ g.sc := fun e => hs ⟨e, hA⟩
      omega

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R51
/-!
# q812 `nontrivial_free` (Brief S): the entry facts for `mJC` on the frame's memories

`CI.pvG`, `CI.nG`: the neighbours' groups (other than `y`). `NC.metaRw`: the first 32 bytes of a
group's meta are read-write. `NC.lw2A`: the bytes `LW2 ∨ ActW` may be written. `NC.jcr`: `JCR` on
any memory the frame stores led to. `NC.evC`: `EV` after `mJC`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat}

theorem CI.nbr (C : CI X i y ri) {p : Nat} (hp : p < (cR X y).length) (hne : p ≠ ri) :
    ∃ x ∈ X.groups, x.metaAddr = (cA X y)[p]'(by rw [C.A_len]; exact hp) ∧ x ≠ y ∧
      y.metaAddr ≠ (cA X y)[p]'(by rw [C.A_len]; exact hp) := by
  obtain ⟨x, hx, e1, -⟩ := C.grp (List.getElem_mem hp)
  refine ⟨x, hx, (C.A_get hp hx e1).symm, fun h => hne ?_, fun h => hne ?_⟩
  · subst h
    exact nodup_idx C.ring.1 hp C.hri (e1.symm.trans C.hR.symm)
  · exact ((C.meta_iff C.yl C.hri C.hR.symm hp).1 h).symm

theorem CI.pvG (C : CI X i y ri) :
    ∃ x ∈ X.groups, x.metaAddr = cPv X y ri ∧ x ≠ y ∧ y.metaAddr ≠ cPv X y ri := by
  have hn := C.h2
  have hri := C.hri
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  have hp : (ri + (cR X y).length - 1) % (cR X y).length < (cR X y).length := Nat.mod_lt _ (by omega)
  have hne : (ri + (cR X y).length - 1) % (cR X y).length ≠ ri := by
    rcases pred_cases hri with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> omega
  obtain ⟨x, hx, e, h1, h2⟩ := C.nbr hp hne
  have eP : cPv X y ri = (cA X y)[(ri + (cR X y).length - 1) % (cR X y).length]'(by rw [C.A_len]; exact hp) := by
    show ringPrev (cA X y) ri = _
    rw [ringPrev_get hA0]; simp only [C.A_len]
  rw [eP]
  exact ⟨x, hx, e, h1, h2⟩

theorem CI.nG (C : CI X i y ri) :
    ∃ x ∈ X.groups, x.metaAddr = cN X y ri ∧ x ≠ y ∧ y.metaAddr ≠ cN X y ri := by
  have hn := C.h2
  have hri := C.hri
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  have hp : (ri + 1) % (cR X y).length < (cR X y).length := Nat.mod_lt _ (by omega)
  have hne : (ri + 1) % (cR X y).length ≠ ri := by
    rcases mod_cases (x := ri + 1) (m := (cR X y).length) (by omega) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h2] <;> omega
  obtain ⟨x, hx, e, h1, h2⟩ := C.nbr hp hne
  have eN : cN X y ri = (cA X y)[(ri + 1) % (cR X y).length]'(by rw [C.A_len]; exact hp) := by
    show ringNext (cA X y) ri = _
    rw [ringNext_get hA0]; simp only [C.A_len]
  rw [eN]
  exact ⟨x, hx, e, h1, h2⟩

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- A group of the vacated state has a group of `p.st` with the same meta. -/
theorem VD.stOf (V : VD p.st p.gPos p.idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) :
    ∃ x0 ∈ p.st.groups, x0.metaAddr = x.metaAddr := by
  by_cases h : x.groupId = g.groupId
  · have := nodup_map_inj (si_ids V.hsi) hx V.wmem h
    subst this
    exact ⟨g, V.mem, rfl⟩
  · exact ⟨x, V.memSt hx h, rfl⟩

/-- The first 32 bytes of a group's meta are read-write. -/
theorem NC.metaRw (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) {y : Nat} (hy : y < 32) :
    IsRw (s b).mem (x.metaAddr + BitVec.ofNat 64 y) := by
  obtain ⟨x0, hx0, e⟩ := V.stOf hx
  rw [← e]
  have hg := (c.mb b).1.2.2.2.1 x0 hx0
  dsimp only [GroupRep] at hg
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := hg
  by_cases h8 : y < 8
  · have := (g1 y (by simp [leBytes64]; omega)).1; exact this
  · by_cases h16 : y < 16
    · have := (g2 (y - 8) (by simp [leBytes64]; omega)).1
      rw [add_ofNat_add_q837l, show 8 + (y - 8) = y by omega] at this; exact this
    · by_cases h24 : y < 24
      · have := (g3 (y - 16) (by simp [leBytes64]; omega)).1
        rw [add_ofNat_add_q837l, show 16 + (y - 16) = y by omega] at this; exact this
      · by_cases h28 : y < 28
        · have := (g4 (y - 24) (by simp [leBytes32]; omega)).1
          rw [add_ofNat_add_q837l, show 24 + (y - 24) = y by omega] at this; exact this
        · have := (g5 (y - 28) (by simp [leBytes32]; omega)).1
          rw [add_ofNat_add_q837l, show 28 + (y - 28) = y by omega] at this; exact this

/-- The bytes `LW2 ∨ ActW` may be written. -/
theorem NC.lw2A (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : LW2 (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  rcases ha with ⟨x, hx, y, hy, rfl⟩ | h
  · have hy40 : y < 40 := by omega
    obtain ⟨h1, -, h3'⟩ := c.metaFpX V hx hy40
    exact ⟨Or.inl h1, c.metaRw V b hx (by omega), fun hf => h3' (frozen_image hf),
      fun hg => h3' (frozen_image (Or.inl hg))⟩
  · exact c.lwA V b (Or.inr h)

theorem rwN_meta {m : Memory} {S : BitVec 64} (h : ∀ y, y < 32 → IsRw m (S + BitVec.ofNat 64 y)) {o n : Nat}
    (ho : o + n ≤ 32) : Q772.RwN m (S + BitVec.ofNat 64 o) n :=
  fun i hi => by rw [add_ofNat_add_q837l]; exact h _ (by omega)

/-- `JCR` on any memory the frame stores led to. -/
theorem NC.jcr (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (b : Bool) {m0 : Memory}
    (hW : Q772.Wrote (Win (s false).sp 0x20) (s b).mem m0) :
    JCR m0 g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc := by
  have hsi := V.hsi
  obtain ⟨xP, hxP, eP, -, hMP⟩ := C.pvG
  obtain ⟨xN, hxN, eN, -, hMN⟩ := C.nG
  have hrw : ∀ x ∈ (withUserSlot p.st p.gPos p.idx req off).groups, ∀ y, y < 32 →
      IsRw m0 (x.metaAddr + BitVec.ofNat 64 y) :=
    fun x hx y hy => hW.isRw_q837l (c.metaRw V b hx hy)
  have hsc : g.sc < 48 := C.h48
  refine ⟨?_, ?_, ?_, hMP, hMN, hsc, ?_, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_⟩
  · have := metaForm hsi V.wmem; exact this
  · rw [← eP]; exact metaForm hsi hxP
  · rw [← eN]; exact metaForm hsi hxN
  · rw [← eP]; exact rwN_meta (hrw xP hxP) (o := 8) (by omega)
  · rw [← eN, a0 xN.metaAddr]; exact rwN_meta (hrw xN hxN) (o := 0) (by omega)
  · rw [a0 g.metaAddr]; exact rwN_meta (hrw V.gW V.wmem) (o := 0) (by omega)
  · exact rwN_meta (hrw V.gW V.wmem) (o := 8) (by omega)
  · exact fun i hi => hW.isRw_q837l ((c.actS b hsc) i (by simp [leBytes64]; omega)).1
  · rw [← eN]; exact rwN_meta (hrw xN hxN) (o := 24) (by omega)
  · rw [← eN]; exact rwN_meta (hrw xN hxN) (o := 28) (by omega)
  · rintro S (rfl | rfl | rfl) y hy
    · exact (c.metaFpX V V.wmem hy).2.2
    · rw [← eP]; exact (c.metaFpX V hxP hy).2.2
    · rw [← eN]; exact (c.metaFpX V hxN hy).2.2

/-- `EV` after `mJC`. -/
theorem NC.evC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (b : Bool) {m0 : Memory}
    (hW : Q772.Wrote (Win (s false).sp 0x20) (s b).mem m0) (FR : BitVec 32) (ai : Nat) :
    EV (withUserSlot p.st p.gPos p.idx req off) g.metaAddr
      (mJC m0 g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai) g.sc
      (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64) := by
  have E0 := c.evW V b hW C.h48
  have WJ := (c.jcr V C b hW).wrote FR ai
  exact ⟨C.h48, fun j hj => WJ.isRw_q837l (E0.rC j hj), fun y hy => WJ.isRw_q837l (E0.rM y hy),
    fun f hf y hy => WJ.isRw_q837l (E0.rF f hf y hy), E0.hP, E0.hHW⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R52
/-!
# q812 `nontrivial_free` (Brief S): `NC.postOC`, TailH.hPost for `next ∉ {0, m}`

The model `postC` (with `usage[sc] := Vv`, `seqN`, `usL`) after `gE (mJC …)`: MRep in two steps
(`VD.mrepMid` for `mJC`, `VD.mrepC` for `gE`), `postCp` for the other clauses, the frame on top.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem mJC_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a) (M Pv N AH : BitVec 64)
    (sc : Nat) (FR : BitVec 32) (ai : Nat) :
    (mJC m₁ M Pv N AH sc FR ai).read8 a = (mJC m₂ M Pv N AH sc FR ai).read8 a := by
  have h2 : (mD1 m₁ Pv N).read8 a = (mD1 m₂ Pv N).read8 a := by
    unfold mD1; exact rd_w64_congr (rd_w64_congr h _ _) _ _
  have h3 : (mDq m₁ M Pv N AH sc).read8 a = (mDq m₂ M Pv N AH sc).read8 a := by
    unfold mDq
    refine rd_w64_congr (rd_w64_congr ?_ _ _) _ _
    split
    · exact rd_w64_congr h2 _ _
    · exact h2
  unfold mJC
  split
  · unfold mAct; exact rd_w32_congr (rd_w32_congr h3 _ _) _ _
  · exact h3

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem NC.postOC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {ri : Nat} (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri)
    {FR : BitVec 32} {ai : Nat}
    (hFR : g.metaAddr = activeHeadMeta p.st g.sc → ∀ x ∈ p.st.groups,
      x.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri → x.freedMask = FR ∧ x.activeIdx = ai)
    (Vv : BitVec 64) {len : BitVec 64} (hlen : len.toNat = g.mapPages * 4096) (u : State)
    (hu : u.mem = gE (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
      (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (activeHeadMeta p.st g.sc) g.sc FR ai) g.sc Vv
      p.st.seq g.metaAddr (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0)
      (p.st.freeMetaRing.headD 0#64))
    (hos : u.os = (s b).os) (htp : u.tpidrEl0 = (s b).tpidrEl0) :
    let st' := postC p.st p.gPos p.idx req off g.metaAddr (p.st.usageByClass.set g.sc Vv)
      (seqN p.st.seq) (usL p.st.unmapSeq p.st.seq g.sc) V.gW ri
    StateInv st' ∧ AvailNotLazy u st' ∧ MExtraInv st' ∧ NoEmptyTrimmed st' ∧
      MBody env p.L st' p.rs p.fl u ∧ FreedMap env p.L p.st st' p.rs g.groupAddr len := by
  intro st'
  have hsc : g.sc < 48 := C.h48
  have hsi := V.hsi
  have hsep := c.msepW V
  obtain ⟨xP, hxP, eP, -, -⟩ := C.pvG
  obtain ⟨xN, hxN, eN, -, -⟩ := C.nG
  have J1 := c.jcr V C b (Q772.Wrote.refl _ _)
  let mm := mJC (s b).mem g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai
  let um : State := { s b with mem := mm }
  have hrepM : MRep um (stZ p.st (withUserSlot p.st p.gPos p.idx req off) V.gW ri) :=
    V.mrepMid C hsep (c.mb b).1 J1 ⟨xP, hxP, eP⟩ ⟨xN, hxN, eN⟩ hFR
  have WJ1 := J1.wrote FR ai
  have E1 := c.evC V C b (Q772.Wrote.refl _ _) FR ai
  let m1 := gE mm g.sc Vv p.st.seq g.metaAddr (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64)
  let u1 : State := { s b with mem := m1 }
  have W1g : Q772.Wrote (EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr) mm u1.mem :=
    gE_wrote (⟨E1.hsc, E1.rC, E1.rM, E1.rF⟩ : ERw _ _ _ _) Vv p.st.seq E1.hP
  have hrep := (c.mb b).1
  have hctx := hrep.1
  have hl : p.st.usageByClass.length = 48 := by
    have := V.hsi.2.2.1; rw [V.w] at this; exact this
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  have hni3 : ∀ S, (S = g.metaAddr ∨ S = cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri ∨
      S = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) → ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y) :=
    J1.ni
  have kC : ∀ {o : Nat} {bs : List (BitVec 8)}, o + bs.length ≤ 0x3a0 →
      (o + bs.length ≤ 0x50 + 8 * g.sc ∨ 0x50 + 8 * g.sc + 8 ≤ o) →
      BytesAt (s b).mem (mallocCtxAddr + BitVec.ofNat 64 o) bs → BytesAt mm (mallocCtxAddr + BitVec.ofNat 64 o) bs :=
    fun ho hn h => J1.keep FR ai (fun i hi => by
      rw [ctx_off]; exact cj_ctx hni3 (by omega) (by omega) hsc) h
  have hhead0 : U64At mm (mallocCtxAddr + BitVec.ofNat 64 0x10)
      ((withUserSlot p.st p.gPos p.idx req off).freeMetaRing.headD 0#64) := by
    rw [V.eF]
    exact kC (by simp [leBytes64]) (by simp [leBytes64]; omega) hctx.2.2.2.1
  have husage0 : ∀ sc', sc' < 48 → U64At mm
      (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc')) (p.st.usageByClass.getD sc' 0#64) :=
    fun sc' h => kC (by simp [leBytes64]; omega) (by simp [leBytes64]; omega)
      (hctx.2.2.2.2.2.2.2.2.2.2.2.2.1 sc' h)
  have hus0 : ∀ i, i < 32 → BytesAt mm (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [p.st.unmapSeq.getD i 0#8] :=
    fun i h => kC (by simp; omega) (by simp; omega) (hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i h)
  have hfree0 : ∀ i (h : i < (withUserSlot p.st p.gPos p.idx req off).freeMetaRing.length),
      FreeMetaRep mm (withUserSlot p.st p.gPos p.idx req off).freeMetaRing i
        ((withUserSlot p.st p.gPos p.idx req off).freeMetaRing[i]'h) := by
    intro i h
    have e := V.eF
    have h' : i < p.st.freeMetaRing.length := by rw [← e]; exact h
    obtain ⟨r1, r2⟩ := hrep.2.2.1 i h'
    have ee : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing[i]'h = p.st.freeMetaRing[i]'h' := by
      simp only [e]
    rw [ee]
    rw [e]
    have hm' : p.st.freeMetaRing[i] ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := by
      rw [e]; exact List.getElem_mem h'
    have hfS := Fms _ hm'
    have hfn := si_fnm hsi _ hm'
    have hfM : p.st.freeMetaRing[i] ≠ g.metaAddr := fun e' => hfn (List.mem_map.2 ⟨V.gW, V.wmem, e'.symm⟩)
    have hfP : p.st.freeMetaRing[i] ≠ cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri :=
      fun e' => hfn (List.mem_map.2 ⟨xP, hxP, eP.trans e'.symm⟩)
    have hfN : p.st.freeMetaRing[i] ≠ cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri :=
      fun e' => hfn (List.mem_map.2 ⟨xN, hxN, eN.trans e'.symm⟩)
    have keepF : ∀ {o : Nat} {w : BitVec 64}, o + 8 ≤ 16 →
        U64At (s b).mem (p.st.freeMetaRing[i] + BitVec.ofNat 64 o) w →
        U64At mm (p.st.freeMetaRing[i] + BitVec.ofNat 64 o) w := fun {o} {w} ho h =>
      J1.keep FR ai (fun k hk => by
        have hk' : k < 8 := by simp [leBytes64] at hk; omega
        rw [add_ofNat_add_q837l]
        exact cj_meta hsc J1.hM J1.hPv J1.hN hfS (by omega)
          (hw_img hsi hsep ⟨V.gW, V.wmem, rfl⟩ (Or.inr ⟨_, hm', o + k, by omega, rfl⟩))
          (Or.inl hfM) (Or.inl hfP) (Or.inl hfN) (fun _ => Or.inl hfN)) h
    refine ⟨?_, ?_⟩
    · have := keepF (o := 0) (by omega) (by rw [BitVec.add_zero]; exact r1)
      rwa [BitVec.add_zero] at this
    · exact keepF (o := 8) (by omega) r2
  have hfree := gE_free E1 Vv p.st.seq Fms Mms MF Fnd Fnz hfree0 (by rw [V.eF]) (by rw [V.eF]; intro _; rfl) rfl
  rw [V.eF] at hfree
  have hahm : ∀ sc', activeHeadMeta st' sc' =
      activeHeadMeta (stZ p.st (withUserSlot p.st p.gPos p.idx req off) V.gW ri) sc' := by
    intro sc'
    have h1 := C.ahmY (Y := st') rfl (fun gid hne => fmeta_stC (M := g.metaAddr) C hne) sc'
    have h2 := C.ahmY (Y := stZ p.st (withUserSlot p.st p.gPos p.idx req off) V.gW ri) rfl
      (fun gid _ => by rw [stZ, fmeta_stM (fZ_gid _ _ _) (fZ_meta _ _ _), V.fmetaW]) sc'
    rw [h1, h2]
  have hrep1 : MRep u1 st' := by
    refine V.mrepC hsep hrepM (W1g.mono_q837l (fun a h => Or.inl h)) ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl
    · intro sc' hsc'
      rw [hahm]
      have hnA : ∀ i, i < 8 → ¬ EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr
          (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc') + BitVec.ofNat 64 i) := by
        intro i hi
        rw [ctx_off]
        exact ew_img hsi hsep ⟨V.gW, V.wmem, rfl⟩ (heapStatic_image (ctx_hs _ (by omega)))
          (ctx_notCW _ (by omega) (by omega))
      exact bytesAt_wr W1g (fun i hi => hnA i (by simpa [leBytes64] using hi)) (ctx_act hrepM.1 sc' hsc')
    · have := gE_head E1 Vv p.st.seq (by rw [V.eF]) Fnz (by have := hhead0; rw [V.eF] at this ⊢; exact this)
      rw [V.eF] at this; exact this
    · intro sc' hsc'
      exact gE_usage E1 Vv p.st.seq hl husage0 hsc'
    · intro i hi
      rw [usL_get _ _ _ hi]
      exact gE_us E1 Vv p.st.seq hus0 hi
    · exact gE_seq E1 Vv p.st.seq
    · intro i hi; exact hfree i hi
  have W1 : Q772.Wrote (fun a => CJ g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (g.metaAddr = activeHeadMeta p.st g.sc)) a ∨
      EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a) (s b).mem u1.mem :=
    (WJ1.mono_q837l (fun a h => Or.inl h)).trans_q837l (W1g.mono_q837l (fun a h => Or.inr h))
  have hpv1 : ∀ a, u1.mem.perm a = (s b).mem.perm a ∧ u1.mem.vmMeta a = (s b).mem.vmMeta a :=
    fun a => ⟨W1.perm a, W1.vm a⟩
  have himg1 : ∀ a, InImage a → ¬ HeapStatic a → u1.mem.read8 a = (s b).mem.read8 a := by
    intro a ha hn
    refine W1.rd a (fun hw => ?_)
    rcases hw with (⟨-, j, hj, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy1, hy2, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨-, y, hy1, hy2, rfl⟩) |
      (hh | ⟨j, hj, rfl⟩)
    · rw [activeA, ctx_off] at hn; exact hn (ctx_hs _ (by omega))
    · exact hni3 _ (Or.inl rfl) y (by omega) ha
    · exact hni3 _ (Or.inr (Or.inl rfl)) y (by omega) ha
    · exact hni3 _ (Or.inr (Or.inr rfl)) y (by omega) ha
    · exact hni3 _ (Or.inr (Or.inr rfl)) y (by omega) ha
    · exact hw_img hsi hsep ⟨V.gW, V.wmem, rfl⟩ hh ha
    · exact hn (ctx_hs _ (by omega))
  have P1 := postCp c V b hmp hfull C (by rw [List.length_set]; exact hl) (usL_len _ _ _) hrep1
    hpv1 himg1 hlen
  -- the frame on top
  have WF := c.frw V b
  have JF := c.jcr V C b WF
  have WJF := JF.wrote FR ai
  have EF := c.evC V C b WF FR ai
  have W2g := gE_wrote (⟨EF.hsc, EF.rC, EF.rM, EF.rF⟩ : ERw _ _ _ _) Vv p.st.seq EF.hP
  rw [← hu] at W2g
  have hF : HeapFrame env p.L u1 u := by
    refine ⟨fun a => ?_, fun a hl ho _ => ?_, by rw [hos], by rw [hos],
      by show u.os.physMemAvail = (s b).os.physMemAvail; rw [hos], htp⟩
    · exact ⟨(((W2g.perm a).trans (WJF.perm a)).trans (WF.perm a)).trans (W1.perm a).symm,
        (((W2g.vm a).trans (WJF.vm a)).trans (WF.vm a)).trans (W1.vm a).symm⟩
    · rw [hu]
      exact gE_congr (mJC_congr (WF.rd a (fun hw => ho ((c.win V).2 b a hw).2.2.2)) _ _ _ _ _ _ _) _ _ _ _ _ _ _
  have hB := mbody_frame P1.1 P1.2.2.2.2.1 hF
  exact ⟨P1.1, Q812X4.availNotLazy_pv P1.2.1 hF.1, P1.2.2.1, P1.2.2.2.1, hB, P1.2.2.2.2.2⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R53
/-!
# q812 `nontrivial_free` (Brief S): the activated group's header byte is public

`top_notMeta`: a top-group byte is in no `meta_area`. `NC.hdrPub`: the byte at `x.groupAddr + 8` of a
group of `W` is in a top group, off the image, and not secret after the call (neither live, nor
`others`, nor stack). `NC.hdrEq`: it reads the same in both runs' frame memories. `NC.hdrCJ`: `mJC`
does not write it.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem top_notMeta {env : HeapEnv} {X : MallocngState} {rs : List (BitVec 64 × Nat)} (hsep : MSep env X rs)
    {a : BitVec 64} (ht : InTopGroup X a) (hm : InMetaArea X a) : False := by
  have h1 := hsep.2.2.1 a ht
  rcases hsep.2.2.2.2.2.1 a hm with h | h
  · exact h1.1 h
  · exact h1.2 h

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem NC.hdrPub (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) :
    InTopGroup (withUserSlot p.st p.gPos p.idx req off) (x.groupAddr + 8#64) ∧
      ¬ InImage (x.groupAddr + 8#64) ∧ ¬ (nSecOut p (s false)).mem (x.groupAddr + 8#64) := by
  have F := gfacts (si_wf V.hsi x hx)
  have hy : 8 < fpLen x := by have := F.fp; omega
  have hn : NIX x 8 := fun k hk o r _ h => by omega
  have hsep := c.msepW V
  obtain ⟨hnl, htop⟩ := frame_noLive V.hsi hsep (V.mabsW (c.mb false).2.2.1) hx hy hn
  have hR := hsep.1 _ (Or.inl htop)
  have hno : ¬ env.others (x.groupAddr + BitVec.ofNat 64 8) := hR.2.2.1
  refine ⟨htop, hR.2.2.2, ?_⟩
  rintro (hs | hb)
  · rcases (c.sec false).1 _ hs with hl | ho
    · obtain ⟨e, he, hr⟩ := hl
      exact hnl ⟨e, List.mem_append_left _ he, hr⟩
    · exact hno ho
  · exact hno ((c.sec false).2.2 _ hb)

theorem NC.hdrEq (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) (b : Bool) :
    (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).read8 (x.groupAddr + 8#64) =
      (nM (s false) ((s false).sp + 0xffffffffffffffe0#64)).read8 (x.groupAddr + 8#64) := by
  cases b
  · rfl
  · exact (c.frML V _ (c.hdrPub V hx).2.2).symm

/-- `mJC` (for metas of groups of `W`) leaves the header byte alone. -/
theorem NC.hdrCJ (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) (hsc : g.sc < 48) {M Pv N : BitVec 64} {hd : Bool}
    (hM : ∃ z ∈ (withUserSlot p.st p.gPos p.idx req off).groups, z.metaAddr = M)
    (hPv : ∃ z ∈ (withUserSlot p.st p.gPos p.idx req off).groups, z.metaAddr = Pv)
    (hN : ∃ z ∈ (withUserSlot p.st p.gPos p.idx req off).groups, z.metaAddr = N) :
    ¬ CJ g.sc M Pv N hd (x.groupAddr + 8#64) := by
  obtain ⟨ht, hni, -⟩ := c.hdrPub V hx
  have hsep := c.msepW V
  have hmeta : ∀ S, (∃ z ∈ (withUserSlot p.st p.gPos p.idx req off).groups, z.metaAddr = S) →
      ∀ y, y < 40 → x.groupAddr + 8#64 ≠ S + BitVec.ofNat 64 y := by
    rintro S ⟨z, hz, rfl⟩ y hy e
    exact top_notMeta hsep ht (e ▸ metaIn V.hsi hz hy)
  rintro (⟨-, j, hj, he⟩ | ⟨y, hy, he⟩ | ⟨y, hy1, hy2, he⟩ | ⟨y, hy, he⟩ | ⟨-, y, hy1, hy2, he⟩)
  · exact hni (by rw [he]; exact act_img' hsc j hj)
  · exact hmeta M hM y (by omega) he
  · exact hmeta Pv hPv y (by omega) he
  · exact hmeta N hN y (by omega) he
  · exact hmeta N hN y (by omega) he

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R54
/-!
# q812 `nontrivial_free` (Brief S): `JCH` for `next ∉ {0, m}`

`DQ`: the bytes `mDq` writes (`mJC` without the activation's mask stores). `JCR.wDq`, `JCR.wAq`
(`active[sc] = N` after the dequeue), `kmm`/`kimg` (a store to a meta word or an image word keeps
another's bytes), `VD.ahmW`. `NC.jch`: every `JCH` field on the frame memories.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem dq_cj {sc : Nat} {M Pv N : BitVec 64} {hd : Bool} {a : BitVec 64} (h : DQ sc M Pv N hd a) :
    CJ sc M Pv N hd a := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem dq_meta {sc : Nat} (hsc : sc < 48) {M Pv N S : BitVec 64} {hd : Bool} (hM : MS M) (hPv : MS Pv)
    (hN : MS N) (hS : MS S) {o : Nat} (ho : o < 40) (hni : ¬ InImage (S + BitVec.ofNat 64 o))
    (c1 : S ≠ M ∨ 16 ≤ o) (c2 : S ≠ Pv ∨ o < 8 ∨ 16 ≤ o) (c3 : S ≠ N ∨ 8 ≤ o) :
    ¬ DQ sc M Pv N hd (S + BitVec.ofNat 64 o) := by
  rintro (⟨-, j, hj, he⟩ | h)
  · exact hni (by rw [he]; exact act_img' hsc j hj)
  · refine cj_meta hsc hM hPv hN hS (hd := false) ho hni c1 c2 c3 (fun h => by cases h) (Or.inr ?_)
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

section
variable {m : Memory} {M Pv N AH : BitVec 64} {sc : Nat}

theorem JCR.wDq (J : JCR m M Pv N AH sc) :
    Q772.Wrote (DQ sc M Pv N (decide (M = AH))) m (mDq m M Pv N AH sc) := by
  have W1 := wstep (Q772.Wrote.refl (DQ sc M Pv N (decide (M = AH))) m)
    (fun j hj => Or.inr (Or.inr (Or.inl ⟨8 + j, by omega, by omega, off8 Pv j⟩))) J.rP8 N
  have W2 := wstep W1 (fun j hj => Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))) J.rN Pv
  have W3 : Q772.Wrote (DQ sc M Pv N (decide (M = AH))) m
      (if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N) := by
    by_cases h : M = AH
    · rw [if_pos h]
      exact wstep W2 (fun j hj => Or.inl ⟨decide_eq_true h, j, hj, rfl⟩) (J.rA h) N
    · rw [if_neg h]; exact W2
  have W4 := wstep W3 (fun j hj => Or.inr (Or.inl ⟨j, by omega, rfl⟩)) J.r0 0#64
  have W5 := wstep W4 (fun j hj => Or.inr (Or.inl ⟨8 + j, by omega, off8 M j⟩)) J.r8 0#64
  unfold mDq
  exact W5

theorem JCR.wAq (J : JCR m M Pv N AH sc) (hA : M = AH) : U64At (mDq m M Pv N AH sc) (activeA sc) N := by
  have hni : ∀ S, (S = M ∨ S = Pv ∨ S = N) → ∀ y, y < 40 → ∀ j, j < 8 →
      activeA sc + BitVec.ofNat 64 j ≠ S + BitVec.ofNat 64 y :=
    fun S hS y hy j hj e => J.ni S hS y hy (e ▸ act_img' J.hsc j hj)
  have h3 : U64At (if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N) (activeA sc) N := by
    rw [if_pos hA]; exact u64w (J.W2.rwN (J.rA hA))
  have W4 := J.W3.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) 0#64 (fun _ _ => trivial) (J.W3.rwN J.r0))
  have h4 := kw64 (J.W3.rwN J.r0) 0#64 (fun i hi j hj => by
    have := hni M (Or.inl rfl) (0 + j) (by omega) i (len8 hi)
    simpa using this) h3
  have h5 := kw64 (W4.rwN J.r8) 0#64 (fun i hi j hj => by
    rw [e8]; exact hni M (Or.inl rfl) _ (by omega) i (len8 hi)) h4
  exact h5

end

/-- A store to a meta word keeps another meta's bytes. -/
theorem kmm {m : Memory} {S T : BitVec 64} (hS : MS S) (hT : MS T) {o t : Nat} {bs : List (BitVec 8)}
    {c : BitVec 64} (hc : c = T + BitVec.ofNat 64 t) (hrw : Q772.RwN m c 8) (v : BitVec 64)
    (ho : o + bs.length ≤ 40) (ht : t + 8 ≤ 40) (hne : S ≠ T ∨ o + bs.length ≤ t ∨ t + 8 ≤ o)
    (h : BytesAt m (S + BitVec.ofNat 64 o) bs) : BytesAt (m.write64 c v) (S + BitVec.ofNat 64 o) bs := by
  subst hc
  refine kw64 hrw v (fun i hi j hj => ?_) h
  rw [add_ofNat_add_q837l, add_ofNat_add_q837l]
  refine mne hS hT (by omega) (by omega) ?_
  rcases hne with h | h | h
  · exact Or.inl h
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)

/-- A store off the image keeps image bytes. -/
theorem kimg {m : Memory} {T a : BitVec 64} {bs : List (BitVec 8)} (hrw : Q772.RwN m T 8) (v : BitVec 64)
    (hT : ∀ j, j < 8 → ¬ InImage (T + BitVec.ofNat 64 j)) (ha : ∀ i, i < bs.length → InImage (a + BitVec.ofNat 64 i))
    (h : BytesAt m a bs) : BytesAt (m.write64 T v) a bs :=
  kw64 hrw v (fun i hi j hj e => hT j hj (e ▸ ha i hi)) h

theorem VD.ahmW {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
    {req off : Nat} (V : VD st gPos idx g h3 req off) (sc : Nat) :
    activeHeadMeta (withUserSlot st gPos idx req off) sc = activeHeadMeta st sc := by
  rw [ahm_eq, ahm_eq]
  have e : (withUserSlot st gPos idx req off).activeRings = st.activeRings := by rw [V.w]
  rw [e]
  congr 1
  exact Option.map_congr (fun gid _ => V.fmetaW gid)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The activated group is a group of `st` other than `g`. -/
theorem NC.nSt (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) {xN : GroupDesc}
    (hxN : xN ∈ (withUserSlot p.st p.gPos p.idx req off).groups)
    (eN : xN.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) :
    xN ∈ p.st.groups ∧ xN.groupId ≠ g.groupId := by
  have hMN : g.metaAddr ≠ cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri := (c.jcr V C false
    (Q772.Wrote.refl _ _)).hMN
  have hne : xN.groupId ≠ g.groupId := fun h => by
    have := V.idW hxN h
    subst this
    exact hMN eN
  exact ⟨V.memSt hxN hne, hne⟩

theorem NC.jch (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) {xN : GroupDesc}
    (hxN : xN ∈ (withUserSlot p.st p.gPos p.idx req off).groups)
    (eN : xN.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) :
    JCH (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g g.metaAddr (activeHeadMeta p.st g.sc)
      (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      xN.groupAddr (p.st.usageByClass.getD g.sc 0#64) xN.freedMask
      ((nM (s false) ((s false).sp + 0xffffffffffffffe0#64)).read8 (xN.groupAddr + 8#64)) := by
  have hsc : g.sc < 48 := C.h48
  have J := fun b => c.jcr V C b (c.frw V b)
  obtain ⟨xP, hxP, eP, -, -⟩ := C.pvG
  obtain ⟨hxS, -⟩ := c.nSt V C hxN eN
  have hgr := fun b => (c.mb b).1.2.2.2.1 xN hxS
  -- the words in the frame memories
  have sPv : ∀ b, U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + BitVec.ofNat 64 0)
      (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) := fun b => by
    have := (c.lkN V b V.wmem).1; rw [C.links.1] at this; exact this
  have sN8 : ∀ b, U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + BitVec.ofNat 64 8)
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) := fun b => by
    have := (c.lkN V b V.wmem).2.1; rw [C.links.2] at this; exact this
  have sA : ∀ b, U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (activeA g.sc)
      (activeHeadMeta p.st g.sc) := fun b => c.ctx64 V b (j := 0x50 + 8 * g.sc) (by omega) (c.actS b hsc)
  have sG : ∀ b, U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri + BitVec.ofNat 64 16) xN.groupAddr := fun b => by
    rw [← eN]; exact c.nmX V b hxN (o := 16) (by omega) (len_leBytes64_q837l _) (hgr b).2.2.1
  have sAv : ∀ b, U32At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri + BitVec.ofNat 64 24) xN.availMask := fun b => by
    rw [← eN]; exact c.nmX V b hxN (o := 24) (by omega) (len_leBytes32_q837l _) (hgr b).2.2.2.1
  have sF : ∀ b, U32At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri + BitVec.ofNat 64 28) xN.freedMask := fun b => by
    rw [← eN]; exact c.nmX V b hxN (o := 28) (by omega) (len_leBytes32_q837l _) (hgr b).2.2.2.2.1
  have sU : ∀ b, U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (usageA g.sc)
      (p.st.usageByClass.getD g.sc 0#64) := fun b =>
    c.ctx64 V b (by omega) ((c.mb b).1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc hsc)
  have hno : ¬ env.others (xN.groupAddr + 8#64) :=
    ((c.msepW V).1 _ (Or.inl (c.hdrPub V hxN).1)).2.2.1
  have sH : ∀ b, BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (xN.groupAddr + 8#64)
      [(nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).read8 (xN.groupAddr + 8#64)] := fun b i hi => by
    simp at hi; subst hi; rw [BitVec.add_zero]
    exact ⟨(c.frw V b).isRw_q837l (hgr b).2.2.2.2.2.2.2.1, rfl⟩
  -- keeps
  have dqN : ∀ b {o : Nat} {bs : List (BitVec 8)}, 16 ≤ o → o + bs.length ≤ 40 →
      BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
        (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri + BitVec.ofNat 64 o) bs →
      BytesAt (mDq (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
        (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (activeHeadMeta p.st g.sc) g.sc)
        (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri + BitVec.ofNat 64 o) bs :=
    fun b {o} {bs} h1 h2 h => bytesAt_wr (J b).wDq (fun i hi => by
      rw [add_ofNat_add_q837l]
      exact dq_meta hsc (J b).hM (J b).hPv (J b).hN (J b).hN (by omega)
        ((J b).ni _ (Or.inr (Or.inr rfl)) _ (by omega)) (Or.inl (Ne.symm (J b).hMN))
        (Or.inr (Or.inr (by omega))) (Or.inr (by omega))) h
  have hPvW : ∃ z ∈ (withUserSlot p.st p.gPos p.idx req off).groups,
      z.metaAddr = cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri := ⟨xP, hxP, eP⟩
  have hNW : ∃ z ∈ (withUserSlot p.st p.gPos p.idx req off).groups,
      z.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri := ⟨xN, hxN, eN⟩
  have hri : g.metaAddr = activeHeadMeta p.st g.sc → ri = 0 := fun hA =>
    C.hd_iff.1 (by rw [V.ahmW]; exact hA)
  have hni : ∀ b, ∀ S, (S = g.metaAddr ∨ S = cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri ∨
      S = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) → ∀ y, y < 40 →
      ¬ InImage (S + BitVec.ofNat 64 y) := fun b => (J b).ni
  have W1 := fun b => Q772.Wrote.w64_q837l (A := fun _ => True) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
    (fun _ _ => trivial) (J b).rP8
  have hM32 : ∀ b, U64At (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
      (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (activeHeadMeta p.st g.sc) g.sc xN.freedMask
      (((nM (s false) ((s false).sp + 0xffffffffffffffe0#64)).read8 (xN.groupAddr + 8#64)).toNat % 32))
      (g.metaAddr + 32#64) (Q812C.zF g) := fun b =>
    keepJ (J b) _ _ (J b).hM ((J b).ni _ (Or.inl rfl)) (o := 32) (by simp [leBytes64])
      (fun k h1 h2 => ⟨Or.inr (by omega), Or.inr (Or.inr (by omega)), Or.inr (by omega),
        fun _ => Or.inr (Or.inr (by simp [leBytes64] at h2; omega))⟩) (c.meta V b).1
  have hUJ : ∀ b, U64At (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
      (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (activeHeadMeta p.st g.sc) g.sc xN.freedMask
      (((nM (s false) ((s false).sp + 0xffffffffffffffe0#64)).read8 (xN.groupAddr + 8#64)).toNat % 32))
      (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64) := fun b =>
    (J b).keep _ _ (fun i hi => by
      have hi' := len8 hi
      show ¬ CJ _ _ _ _ _ (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * g.sc) + BitVec.ofNat 64 i)
      rw [ctx_off]
      exact cj_ctx (J b).ni (by omega) (by omega) hsc) (sU b)
  refine
    { hPv0 := fun b => ?_
      rPv8 := fun b => (J b).rP8
      hPv1 := fun b => ?_
      rN := fun b => (J b).rN
      hAH2 := fun b => ?_
      hN2 := fun hA b => ?_
      rA := fun b => Q812C.rwN_of (sA b) 8 (by simp [leBytes64])
      r0 := fun b => (J b).r0
      r8 := fun b => (J b).r8
      hA4 := fun hA b => Q812C.u64_read ((J b).wAq hA)
      hAv := fun hA b => ?_
      hG := fun hA b => Q812C.u64_read (dqN b (o := 16) (by omega) (by simp [leBytes64]) (sG b))
      hI := fun hA b => ?_
      hF := fun hA b => Q812C.u32_read (dqN b (o := 28) (by omega) (by simp [leBytes32]) (sF b))
      hal := ?_
      rF := fun hA b => Q812C.rwN_of (dqN b (o := 28) (by omega) (by simp [leBytes32]) (sF b)) 4
        (by simp [leBytes32])
      rV := fun hA b => Q812C.rwN_of (dqN b (o := 24) (by omega) (by simp [leBytes32]) (sAv b)) 4
        (by simp [leBytes32])
      hF16 := fun b => ?_
      hF8 := fun b => ?_
      hU := fun b => Q812C.u64_read (hUJ b)
      rU := fun b => Q812C.rwN_of (hUJ b) 8 (by simp [leBytes64]) }
  · have := sPv b; rw [← a0] at this; exact Q812C.u64_read this
  · have := kmm (J b).hM (J b).hPv (o := 0) (t := 8) rfl (J b).rP8
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (by simp [leBytes64]) (by omega)
      (Or.inl (J b).hMP) (sPv b)
    rw [← a0] at this; exact Q812C.u64_read this
  · have h1 := kimg (J b).rP8 (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (fun j hj => by rw [e8]; exact hni b _ (Or.inr (Or.inl rfl)) _ (by omega))
      (fun i hi => act_img' hsc i (len8 hi)) (sA b)
    have h2 := kimg ((W1 b).rwN (J b).rN) (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (fun j hj => hni b _ (Or.inr (Or.inr rfl)) j (by omega))
      (fun i hi => act_img' hsc i (len8 hi)) h1
    exact Q812C.u64_read h2
  · have h1 := kmm (J b).hM (J b).hPv (o := 8) (t := 8) rfl (J b).rP8
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (by simp [leBytes64]) (by omega)
      (Or.inl (J b).hMP) (sN8 b)
    have h2 := kmm (J b).hM (J b).hN (o := 8) (t := 0) (a0 _) ((W1 b).rwN (J b).rN)
      (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (by simp [leBytes64]) (by omega)
      (Or.inl (J b).hMN) h1
    exact Q812C.u64_read h2
  · have h0 : xN.availMask = 0#32 := C.h0 hxN (decide_eq_true (hri hA)) eN
    have := dqN b (o := 24) (by omega) (by simp [leBytes32]) (sAv b)
    rw [h0] at this
    exact Q812C.u32_read this
  · have h := bytesAt_wr (J b).wDq (fun i hi => by
      simp at hi; subst hi; rw [BitVec.add_zero]
      exact fun hq => c.hdrCJ V hxN hsc ⟨V.gW, V.wmem, rfl⟩ hPvW hNW (dq_cj hq)) (sH b)
    have := Q812C.u8_read h
    rw [c.hdrEq V hxN b] at this
    exact this
  · rw [← eN]; exact meta_al V.hsi hxN
  · have := Q812C.u64_low (hM32 b)
    exact ⟨this.1, this.2.1⟩
  · have := Q812C.u64_low (hM32 b)
    exact ⟨this.2.2.1, this.2.2.2⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R55
/-!
# q812 `nontrivial_free` (Brief S): `NC.tailOC` and the obligation `OC` (`next ∉ {0, m}`)

`NC.jcWords`: the words the tail reads, on the frame memory after `mJC`. `NC.hFRc`: the activated
group's masks and active index as `postOC` needs them. `NC.tailOC`: `TailH`. `oc_all`: `OC k`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The words the tail reads, on the frame memory after `mJC`. -/
theorem NC.jcWords (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (FR : BitVec 32) (ai : Nat) (b : Bool) :
    let m0 := mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
      (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (activeHeadMeta p.st g.sc) g.sc FR ai
    U64At m0 (g.metaAddr + 32#64) (Q812C.zF g) ∧
    BytesAt m0 (mallocCtxAddr + 0x390#64) [p.st.seq] ∧
    U64At m0 (g.metaAddr + 16#64) g.groupAddr ∧
    U64At m0 (mallocCtxAddr + BitVec.ofNat 64 0x10) (p.st.freeMetaRing.headD 0#64) ∧
    (p.st.freeMetaRing.headD 0#64 ≠ 0#64 →
      U64At m0 (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0)) := by
  intro m0
  have hsc : g.sc < 48 := C.h48
  have WF := c.frw V b
  have J := c.jcr V C b WF
  obtain ⟨xP, hxP, eP, -, -⟩ := C.pvG
  obtain ⟨xN, hxN, eN, -, -⟩ := C.nG
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  have hrep := (c.mb b).1
  have kC : ∀ {o : Nat} {bs : List (BitVec 8)}, o + bs.length ≤ 0x3a0 →
      (o + bs.length ≤ 0x50 + 8 * g.sc ∨ 0x50 + 8 * g.sc + 8 ≤ o) →
      BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + BitVec.ofNat 64 o) bs →
      BytesAt m0 (mallocCtxAddr + BitVec.ofNat 64 o) bs :=
    fun ho hn h => J.keep FR ai (fun i hi => by
      rw [ctx_off]; exact cj_ctx J.ni (by omega) (by omega) hsc) h
  have hz : U64At m0 (g.metaAddr + 32#64) (Q812C.zF g) :=
    keepJ J _ _ J.hM (J.ni _ (Or.inl rfl)) (o := 32) (by simp [leBytes64])
      (fun k h1 h2 => ⟨Or.inr (by omega), Or.inr (Or.inr (by omega)), Or.inr (by omega),
        fun _ => Or.inr (Or.inr (by simp [leBytes64] at h2; omega))⟩) (c.meta V b).1
  have hseq0 : BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + 0x390#64)
      [p.st.seq] :=
    bytesAt_wr WF (fun i hi => by
      simp at hi; subst hi; rw [BitVec.add_zero]
      exact c.ewWin V b (Or.inr ⟨0x390, Or.inr (Or.inr rfl), rfl⟩)) hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hseq : BytesAt m0 (mallocCtxAddr + 0x390#64) [p.st.seq] := by
    rw [c390] at hseq0 ⊢
    exact kC (by simp) (by simp; omega) hseq0
  have hgr := hrep.2.2.2.1 g V.mem
  have hg0 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 16#64) g.groupAddr :=
    bytesAt_wr WF (fun i hi => c.metaWin' V 16 (n := 8) (by omega) i (by simpa [leBytes64] using hi))
      hgr.2.2.1
  have hg : U64At m0 (g.metaAddr + 16#64) g.groupAddr :=
    keepJ J _ _ J.hM (J.ni _ (Or.inl rfl)) (o := 16) (by simp [leBytes64])
      (fun k h1 h2 => ⟨Or.inr (by omega), Or.inr (Or.inr (by omega)), Or.inl J.hMN,
        fun _ => Or.inl J.hMN⟩) hg0
  have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
  have hh0 : U64At m0 (mallocCtxAddr + BitVec.ofNat 64 0x10) (p.st.freeMetaRing.headD 0#64) := by
    have := hrep.1.2.2.2.1
    rw [e10] at this
    exact kC (by simp [leBytes64]) (by simp [leBytes64]; omega) (c.ctx64 V b (by omega) this)
  have hw0 : p.st.freeMetaRing.headD 0#64 ≠ 0#64 →
      U64At m0 (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) := by
    intro hH
    have hl := headD_ne_nil hH
    have hw := (hrep.2.2.1 0 hl).1
    rw [getElem0_headD hl] at hw
    have hHX : p.st.freeMetaRing.headD 0#64 ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := by
      rw [V.eF]; exact (head_last_mem hH).2
    have hw1 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (p.st.freeMetaRing.headD 0#64)
        (ringPrev p.st.freeMetaRing 0) :=
      bytesAt_wr WF (fun i hi => c.ewWin V b (Or.inl (Or.inr ⟨_, hHX, i, by simp [leBytes64] at hi; omega, rfl⟩))) hw
    have hfn := si_fnm V.hsi _ hHX
    have hfM : p.st.freeMetaRing.headD 0#64 ≠ g.metaAddr := fun e' => hfn (List.mem_map.2 ⟨V.gW, V.wmem, e'.symm⟩)
    have hfP : p.st.freeMetaRing.headD 0#64 ≠ cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri :=
      fun e' => hfn (List.mem_map.2 ⟨xP, hxP, eP.trans e'.symm⟩)
    have hfN : p.st.freeMetaRing.headD 0#64 ≠ cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri :=
      fun e' => hfn (List.mem_map.2 ⟨xN, hxN, eN.trans e'.symm⟩)
    refine J.keep FR ai (fun k hk => ?_) hw1
    have hk' : k < 8 := by simp [leBytes64] at hk; omega
    have e0 : p.st.freeMetaRing.headD 0#64 + BitVec.ofNat 64 k =
        p.st.freeMetaRing.headD 0#64 + BitVec.ofNat 64 (0 + k) := by simp
    rw [e0]
    exact cj_meta hsc J.hM J.hPv J.hN (Fms _ hHX) (by omega)
      (hw_img V.hsi (c.msepW V) ⟨V.gW, V.wmem, rfl⟩ (Or.inr ⟨_, hHX, 0 + k, by omega, rfl⟩))
      (Or.inl hfM) (Or.inl hfP) (Or.inl hfN) (fun _ => Or.inl hfN)
  exact ⟨hz, hseq, hg, hh0, hw0⟩

/-- The activated group's masks and active index, for `postOC`. -/
theorem NC.hFRc (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) {xN : GroupDesc}
    (hxN : xN ∈ (withUserSlot p.st p.gPos p.idx req off).groups)
    (eN : xN.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) :
    ∀ x ∈ p.st.groups, x.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri →
      x.freedMask = xN.freedMask ∧
      x.activeIdx = ((nM (s false) ((s false).sp + 0xffffffffffffffe0#64)).read8 (xN.groupAddr + 8#64)).toNat % 32 := by
  intro x hx ex
  have hMN : g.metaAddr ≠ cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri :=
    (c.jcr V C false (Q772.Wrote.refl _ _)).hMN
  have hne : x.groupId ≠ g.groupId := fun h => by
    have := V.eq hx h
    subst this
    exact hMN ex
  have hxW := V.memW hx hne
  have := V.metaInj hxW hxN (ex.trans eN.symm)
  subst this
  refine ⟨rfl, ?_⟩
  obtain ⟨hxS, -⟩ := c.nSt V C hxN eN
  have hno : ¬ env.others (x.groupAddr + 8#64) :=
    ((c.msepW V).1 _ (Or.inl (c.hdrPub V hxN).1)).2.2.1
  have e : (nM (s false) ((s false).sp + 0xffffffffffffffe0#64)).read8 (x.groupAddr + 8#64) =
      (s false).mem.read8 (x.groupAddr + 8#64) :=
    (c.frw V false).rd _ (fun hw => hno ((c.win V).2 false _ hw).2.2.2)
  rw [e]
  have hgr := (c.mb false).1.2.2.2.1 x hxS
  have hwf := si_wf V.hsi x hxN
  have hli : x.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hai : x.activeIdx ≤ x.lastIdx := hwf.2.2.2.2.2.2.1
  exact (and1f _ (by omega) hgr.2.2.2.2.2.2.2.2.1).symm

/-- TailH for the `next ∉ {0, m}` join. -/
theorem NC.tailOC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hmp : 0 < g.mapPages)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {ri : Nat} (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri)
    {FR : BitVec 32} {ai : Nat}
    (hFR : g.metaAddr = activeHeadMeta p.st g.sc → ∀ x ∈ p.st.groups,
      x.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri → x.freedMask = FR ∧ x.activeIdx = ai)
    (Vv : BitVec 64) :
    ∃ w A, TailH env p s (fun b => (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
      (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vv) g g.metaAddr p.st.seq
      (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64) w A := by
  have hsc : g.sc < 48 := C.h48
  obtain ⟨_, _, _, _, _, hli, _, hfr, hsc9, _, _, hmpw, _⟩ := V.vs.wf
  have hli' : g.lastIdx < 32 := hli
  have hfr' : g.freeable = true := hfr
  have hsc' : g.sc < 64 := by omega
  have hmp40 : g.mapPages < 2 ^ 40 := by
    have h : g.groupAddr.toNat + g.mapPages * 4096 ≤ PURE_USER_VA_LIMIT := (hmpw hmp).2.2.2.2
    unfold PURE_USER_VA_LIMIT at h
    omega
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  obtain ⟨xP, hxP, eP, -, -⟩ := C.pvG
  obtain ⟨xN, hxN, eN, -, -⟩ := C.nG
  have EF := fun (b : Bool) => c.evC V C b (c.frw V b) FR ai
  have WJF := fun (b : Bool) => (c.jcr V C b (c.frw V b)).wrote FR ai
  have W2 : ∀ b, Q772.Wrote (EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr)
      (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
        (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (activeHeadMeta p.st g.sc) g.sc FR ai)
      (gE (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
        (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (activeHeadMeta p.st g.sc) g.sc FR ai) g.sc Vv p.st.seq
        g.metaAddr (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0)
        (p.st.freeMetaRing.headD 0#64)) :=
    fun b => gE_wrote (⟨(EF b).hsc, (EF b).rC, (EF b).rM, (EF b).rF⟩ : ERw _ _ _ _) Vv p.st.seq (EF b).hP
  have WC := fun (b : Bool) => ((WJF b).mono_q837l (fun a h => Or.inl h)).trans_q837l ((W2 b).mono_q837l (fun a h => Or.inr h))
  have hCJ : ∀ a, CJ g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (g.metaAddr = activeHeadMeta p.st g.sc)) a →
      ActW a ∨ ∃ x ∈ (withUserSlot p.st p.gPos p.idx req off).groups, ∃ y, y < 32 ∧
        (y < 16 ∨ (24 ≤ y ∧ y < 32)) ∧ a = x.metaAddr + BitVec.ofNat 64 y := by
    rintro a (⟨-, j, hj, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy1, hy2, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨-, y, hy1, hy2, rfl⟩)
    · exact Or.inl ⟨8 * g.sc + j, by omega, by rw [activeA, ctx_off, Nat.add_assoc]⟩
    · exact Or.inr ⟨V.gW, V.wmem, y, by omega, Or.inl hy, rfl⟩
    · exact Or.inr ⟨xP, hxP, y, by omega, Or.inl hy2, by rw [eP]⟩
    · exact Or.inr ⟨xN, hxN, y, by omega, Or.inl (by omega), by rw [eN]⟩
    · exact Or.inr ⟨xN, hxN, y, by omega, Or.inr ⟨hy1, hy2⟩, by rw [eN]⟩
  have hJWin : ∀ (b : Bool) a, CJ g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (g.metaAddr = activeHeadMeta p.st g.sc)) a ∨
      EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a → ¬ Win (s false).sp 0x20 a := by
    intro b a h
    rcases h with h | h
    · rcases hCJ a h with ⟨j, hj, rfl⟩ | ⟨x, hx, y, hy, -, rfl⟩
      · exact c.ctxW V b _ (by omega)
      · exact c.metaWinX V hx (by omega)
    · exact c.ewWin V b h
  have FRd := fun (b : Bool) => c.frRdA V b (hJWin b) (WC b)
  have JW := fun (b : Bool) => c.jcWords V C FR ai b
  have R1 := fun (b : Bool) => tR1G (EF b) Vv p.st.seq (JW b).1 (JW b).2.1 (JW b).2.2.1
  have R2 := fun (b : Bool) => tR2G (EF b) Vv p.st.seq Fms Mms MF (JW b).2.2.2.1 (JW b).2.2.2.2
  refine ⟨⟨postC p.st p.gPos p.idx req off g.metaAddr (p.st.usageByClass.set g.sc Vv)
      (seqN p.st.seq) (usL p.st.unmapSeq p.st.seq g.sc) V.gW ri, p.rs, p.gPos, p.idx⟩,
    fun b a => Win (s false).sp 0x20 a ∨ (CJ g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (g.metaAddr = activeHeadMeta p.st g.sc)) a ∨
      EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a),
    { h32 := (c.win V).1, hli := hli', hsc := hsc', hfr := hfr', hmp := hmp, hmp40 := hmp40,
      hF := fun b => (R1 b).1.1
      hq := fun b => (R1 b).1.2.1
      hus := fun _ b j hj => (R1 b).1.2.2.1 j hj
      hrec := fun h1 h2 b => (R1 b).1.2.2.2 h1 h2
      hF2 := fun b => (R1 b).2.1
      hG := fun b => (R1 b).2.2.1
      r0 := fun b => (R1 b).2.2.2.1
      r8 := fun b => (R1 b).2.2.2.2.1
      r16 := fun b => (R1 b).2.2.2.2.2.1
      r24 := fun b => (R1 b).2.2.2.2.2.2.1
      r32 := fun b => (R1 b).2.2.2.2.2.2.2
      hH := fun b => (R2 b).1
      rH := fun h b => (R2 b).2.1 h
      hP := fun h b => (R2 b).2.2.1 h
      rP := fun h b => (R2 b).2.2.2.1 h
      hH' := fun h b => (R2 b).2.2.2.2.1 h
      rH' := fun h b => (R2 b).2.2.2.2.2 h
      hfr' := fun b o ho => (WC b).rwN (c.frRw V b o ho)
      hf0 := fun b => (FRd b).1
      hf8 := fun b => (FRd b).2.1
      hf16 := fun b => (FRd b).2.2.1
      hf24 := fun b => (FRd b).2.2.2
      hW := fun b => ((c.frw V b).mono_q837l (fun _ h => Or.inl h)).trans_q837l ((WC b).mono_q837l (fun _ h => Or.inr h))
      hA := fun b a h => by
        rcases h with h | h | h
        · exact c.winA V b h
        · rcases hCJ a h with h' | ⟨x, hx, y, -, hy, rfl⟩
          · exact c.lw2A V b (Or.inr h')
          · exact c.lw2A V b (Or.inl ⟨x, hx, y, hy, rfl⟩)
        · exact c.ewA V b h
      hML := fun a ha => gE_congr (mJC_congr (c.frML V a ha) _ _ _ _ _ _ _) _ _ _ _ _ _ _
      hrs := rfl
      hPost := fun b u hu hos htp => c.postOC V b hmp hfull C hFR Vv
        (zF_page52 hli' hsc' hfr' hmp40) u hu hos htp }⟩

end

theorem oc_all (k : State → State) : OC k := by
  intro env p s g h3 req off J h48 hmp hnm hn0
  obtain ⟨c, V, hfull, -, -⟩ := J
  obtain ⟨ri, C⟩ := V.ci hmp hfull h48 hn0 hnm
  obtain ⟨xN, hxN, eN, -, -⟩ := C.nG
  have eNM : g.nextMeta = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri := C.links.2
  rw [eNM]
  obtain ⟨w, A, T⟩ := c.tailOC V hmp hfull C (fun _ => c.hFRc V C hxN eN)
    (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))
  exact ⟨_, _, _, _, _, _, _, _, _, w, A,
    fun b => Q812C.u64_read (c.ctx64 V b (j := 0x50 + 8 * g.sc) (by omega) (c.actS b h48)),
    c.jch V C hxN eN, T⟩

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R56
/-!
# q812 `nontrivial_free` (Brief S): the nested case `JAz` reduced to its tails

`TZ k env p s g m`: from any state at `0x100b4f4` (the shared tail after `usage_by_class[sc] -= cnt`,
memory `m`) the run reaches the stop with `QN`; for `maplen = 0` this is the nested branch
(`get_meta(g->mem)`, `g->mem->meta = 0`, the recursive `nontrivial_free`, `free_meta`). `JAz_of`:
`JAz k` from the three dequeue paths' obligations (as in `JA_of`, with `TZ` for `TailH`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

/-- `JAz` from the three paths' obligations for groups without their own mapping, each ending in `TZ`. -/
theorem JAz_of
    (hB : ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → g.mapPages = 0 →
      g.nextMeta = 0#64 →
      TZ k env p s g (fun b => (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64
        (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))))
    (hD : ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → g.mapPages = 0 →
      g.nextMeta = g.metaAddr →
      ∃ U, JDH (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g g.metaAddr U ∧
        TZ k env p s g (fun b => (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
          (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))))
    (hC : ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → g.mapPages = 0 →
      g.nextMeta ≠ g.metaAddr → g.nextMeta ≠ 0#64 →
      ∃ Pv GN U FR AI,
        (∀ b, (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).read64 (activeA g.sc) =
          activeHeadMeta p.st g.sc ∧
          (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).canRead (activeA g.sc) 8 = true) ∧
        JCH (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g g.metaAddr
          (activeHeadMeta p.st g.sc) Pv g.nextMeta GN U FR AI ∧
        TZ k env p s g (fun b => (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr Pv
          g.nextMeta (activeHeadMeta p.st g.sc) g.sc FR (AI.toNat % 32)).write64
          (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1)))) :
    JAz k := by
  intro env p s g h3 req off J h48 hmp T hT
  obtain ⟨c, V, -, -, -⟩ := id J
  obtain ⟨_, _, _, _, _, hli0, _, hfr0, _⟩ := V.vs.wf
  have hli : g.lastIdx < 32 := hli0
  have hfr : g.freeable = true := hfr0
  obtain ⟨v, hV⟩ := Q812CF4.bchoose hT
  have hS := fun b => (hV b).1
  have v19 : ∀ b, v b 19#5 = g.metaAddr := fun b => ((hV b).2.1).2.1
  have vh := fun b => ((hV b).2.1).2.2
  have v4 : ∀ b, v b 4#5 = g.nextMeta := fun b => (hV b).2.2.2.1
  have v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 g.sc := fun b => (hV b).2.2.2.2.2
  by_cases hn0 : g.nextMeta = 0#64
  · have TH := hB env p s g h3 req off J h48 hmp hn0
    have hlt := c.hlt (c.win V).1
    refine stJ_q837l hS hlt 0xa3d8 (.cbz .W64 true (.gpr 4#5) 0xc4#64) 0x100b3dc#64 rfl
      (fun b => by rw [x_cbnz64F _ 4#5 _ rfl (by rw [(hS b).regs, v4 b, hn0]), (hS b).pc]; rfl)
      (fun T1 hT1 => ?_)
    have hU := fun b => Q812C.u64_read (c.ctx64 V b (j := 0x1d0 + 8 * g.sc) (by omega)
      (ctx_use (c.mb b).1.1 g.sc h48))
    have rU := fun b => Q812C.rwN_of (c.ctx64 V b (j := 0x1d0 + 8 * g.sc) (by omega)
      (ctx_use (c.mb b).1.1 g.sc h48)) 8 (by simp [leBytes64])
    refine usageRun hT1 hlt h48 hli v8 (fun b => (hV b).2.2.2.2.1) hU rU (fun T2 hT2 => ?_)
    obtain ⟨u, hu⟩ := Q812CF4.bchoose hT2
    exact TH _ _ _ _ (fun b => ⟨rfl, rfl, rfl⟩) (c.excl true).symm (fun b => (hu b).1)
      (fun b => by rw [(hu b).2.2 0#5 (by decide) (by decide) (by decide) (by decide)]; exact (hV b).2.2.1)
      (fun b => by rw [(hu b).2.2 19#5 (by decide) (by decide) (by decide) (by decide)]; exact v19 b)
      (fun b j h21 h29 => by
        have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
        rw [(hu b).2.2 j (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide))]
        exact vh b j h21 h29)
  -- `g->next != 0`: to `0x100b49c`
  have hlt := c.hlt (c.win V).1
  refine stJ_q837l hS hlt 0xa3d8 (.cbz .W64 true (.gpr 4#5) 0xc4#64) 0x100b49c#64 rfl
    (fun b => by rw [x_cbnz64T _ 4#5 _ rfl (by rw [(hS b).regs, v4 b]; exact hn0), (hS b).pc]; rfl)
    (fun T1 hT1 => ?_)
  refine stR_q837l hT1 hlt 0xa49c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 0x00a#12 false) 0x100b4a0#64 0#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT1 b).regs, (hT1 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T2 hT2 => ?_)
  refine stR_q837l hT2 hlt 0xa4a0 (.adr true (.gpr 20#5) 0x6000#64) 0x100b4a4#64 20#5
    (fun _ => 0x1011000#64) rfl (fun b => by rw [x_adrp _ _ _ rfl, (hT2 b).pc]; rfl) (fun T3 hT3 => ?_)
  refine stR_q837l hT3 hlt 0xa4a4 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100b4a8#64 1#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT3 b).regs, (hT3 b).pc]; simp [upd]) (fun T4 hT4 => ?_)
  refine Q812L2.stF hT4 hlt 0xa4a8 (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 4#5) .LSL 0)
    0x100b4ac#64 (fun _ => fsub64 g.metaAddr g.nextMeta) rfl
    (fun b => by simp [(hT4 b).regs, (hT4 b).pc, fsub64, upd, v19, v4]) (fun T5 hT5 => ?_)
  have eA : ∀ x : BitVec 64, x = BitVec.ofNat 64 (g.sc + 10) →
      0x1011218#64 + (x <<< 3) = activeA g.sc := by
    rintro x rfl
    simp [activeA, mallocCtxAddr]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  by_cases hnm : g.nextMeta = g.metaAddr
  · obtain ⟨U, D, TH⟩ := hD env p s g h3 req off J h48 hmp hnm
    refine Q812CF4.sLd hT5 hlt 0xa4ac .W64 .X64 0#5 (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTX 3)
      (activeA g.sc) (fun _ => g.metaAddr) rfl
      (fun b => by simp [(hT5 b).regs, upd]; exact eA _ rfl)
      (fun b => (D.hA b).2) (fun b => by simp [(D.hA b).1]) (fun T6 hT6 => ?_)
    refine Q812CF4.sBc hT6 hlt 0xa4b0 .EQ 0xffffffffffffff90#64 0x100b440#64 rfl
      (by rw [Q812C.c_eq64]; simp [hnm]) (fun T7 hT7 => ?_)
    refine jd440 hT7 hlt hli h48 hfr (fun b => by simp [upd]) (fun b => by simp [upd, v8 b])
      (fun b => by simp [upd, v19 b]) (fun b => by simp [upd]) D (fun T8 hT8 => ?_)
    obtain ⟨u, hu⟩ := Q812CF4.bchoose hT8
    exact TH _ _ _ _ (fun b => ⟨rfl, rfl, rfl⟩) (c.excl true).symm (fun b => (hu b).1)
      (fun b => (hu b).2.1) (fun b => (hu b).2.2.1)
      (fun b j h21 h29 => by
        have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
        rw [(hu b).2.2.2 j h21]; simp [upd, this 0#5 (by decide), this 1#5 (by decide),
          this 20#5 (by decide)]; exact vh b j h21 h29)
  · obtain ⟨Pv, GN, U, FR, AI, hAH, D, TH⟩ := hC env p s g h3 req off J h48 hmp hnm hn0
    refine Q812CF4.sLd hT5 hlt 0xa4ac .W64 .X64 0#5 (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTX 3)
      (activeA g.sc) (fun _ => activeHeadMeta p.st g.sc) rfl
      (fun b => by simp [(hT5 b).regs, upd]; exact eA _ rfl)
      (fun b => (hAH b).2) (fun b => by simp [(hAH b).1]) (fun T6 hT6 => ?_)
    refine Q812CF4.sBc hT6 hlt 0xa4b0 .EQ 0xffffffffffffff90#64 0x100b4b4#64 rfl
      (by rw [Q812C.c_eq64]; simp [Ne.symm hnm]) (fun T7 hT7 => ?_)
    refine jcRun (E0 := s) (l := (s false).exclFails)
      (fun b => SV.rebase (hT7 b) rfl rfl rfl (c.excl b).symm) hlt hli h48 hfr
      (fun b => by simp [upd]) (fun b => by simp [upd, v4 b]) (fun b => by simp [upd, v8 b])
      (fun b => by simp [upd, v19 b]) (fun b => by simp [upd])
      D.hPv0 D.rPv8 D.hPv1 D.rN D.hAH2 D.hN2 D.rA D.r0 D.r8 hn0 D.hA4 D.hAv D.hG D.hI D.hF D.hal D.rF D.rV
      D.hF16 D.hF8 D.hU D.rU (fun l' T8 hT8 => ?_)
    obtain ⟨u, hu⟩ := Q812CF4.bchoose hT8
    exact TH (fun b => eB (s b) l') _ _ _ (fun b => ⟨rfl, rfl, rfl⟩) rfl (fun b => (hu b).1)
      (fun b => (hu b).2.1) (fun b => (hu b).2.2.1)
      (fun b j h21 h29 => by
        have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
        rw [(hu b).2.2.2 j h21]; simp [upd, this 0#5 (by decide), this 1#5 (by decide),
          this 20#5 (by decide)]; exact vh b j h21 h29)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R57
/-!
# q812 `nontrivial_free` (Brief S): the goal from the nested tails alone

`NZ k`: for a group without its own mapping, `TZ` (from `0x100b4f4` to the stop) after each of the
three dequeue paths (`next = 0`; `next = m`; otherwise, with the ring neighbours of `CI`).
`jaz_of_nz`: `JAz k` from `NZ k` (the dequeue facts `JDH`/`JCH` are proved for any mapping).
`nf_of_nz`: the published statement's type from `∀ k, KernelOk k → NZ k` (the cases with their own
mapping, `OB`/`OC`/`OD`/`OE`, are all proved).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem jaz_of_nz {k : State → State} (h : NZ k) : JAz k := by
  refine JAz_of (fun env p s g h3 req off J h48 hmp hn0 => ?_) (fun env p s g h3 req off J h48 hmp hnm => ?_)
    (fun env p s g h3 req off J h48 hmp hnm hn0 => ?_)
  · obtain ⟨c, V, -, -, -⟩ := id J
    exact (h env p s g h3 req off J h48 hmp V).1 hn0
  · obtain ⟨c, V, -, -, -⟩ := id J
    exact ⟨_, c.jdh V h48 hnm, (h env p s g h3 req off J h48 hmp V).2.1 hnm⟩
  · obtain ⟨c, V, hfull, -, -⟩ := id J
    obtain ⟨ri, C⟩ := V.ciZ hfull h48 hn0 hnm
    obtain ⟨xN, hxN, eN, -, -⟩ := C.nG
    have eNM : g.nextMeta = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri := C.links.2
    have T := (h env p s g h3 req off J h48 hmp V).2.2 ri C xN hxN eN eNM hnm hn0
    rw [eNM]
    exact ⟨_, _, _, _, _,
      fun b => Q812C.u64_read (c.ctx64 V b (j := 0x50 + 8 * g.sc) (by omega) (c.actS b h48)),
      c.jch V C hxN eN, T⟩

/-- The goal's type from the nested tails. -/
theorem nf_of_nz (h : ∀ k, Arm64Ct.KernelOk k → NZ k) :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
        (Arm64Ct.kernelProgram k) 0x100b320#64
        (fun (p : MArgs) s =>
          Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
          ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧
          ∃ g, p.st.groups[p.gPos]? = some g ∧ s.regs.read 0 = g.metaAddr ∧
            s.regs.read 1 = BitVec.ofNat 64 p.idx ∧ StackOk p.stackLo (ntFreeStack g.sc) s)
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5 ∨ i = 1#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
          s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
          w.rs = p.rs ∧
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
          MBody env p.L w.st p.rs p.fl s ∧
          FreedMap env p.L p.st w.st p.rs (s.regs.read 0) (s.regs.read 1)) :=
  nf_of_zc (fun k hk => ⟨jaz_of_nz (h k hk), oc_all k⟩)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R58
/-!
# q812 `nontrivial_free` (Brief S): the nested tail to `0x100b624`

`zRun`: `0x100b4f4`–`0x100b4fc` with `maplen = 0` (`ldr x1, [x19, #32]`; `ands x1, x1, #~0xfff`;
`b.eq` taken to `0x100b624`, the nested branch `get_meta(g->mem)`). `TZ6`: from `0x100b624` to the stop.
`TZ_of`: `TZ` from `TZ6` and the flags word of `g`'s meta in the memory at `0x100b4f4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

/-- `0x100b4f4`–`0x100b4fc` with `maplen = 0`: to `0x100b624`, only `x1` and the flags changed. -/
theorem zRun {g : GroupDesc} {M : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b4f4#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hli : g.lastIdx < 32) (hsc : g.sc < 64) (hfr : g.freeable = true) (hmp : g.mapPages = 0)
    (v19 : ∀ b, v b 19#5 = M)
    (hF : ∀ b, (m b).read64 (M + 32#64) = Q812C.zF g ∧ (m b).canRead (M + 32#64) 8 = true)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b624#64 SP (m b) w (some (flog 0#64)) (O b) ∧ ∀ j, j ≠ 1#5 → w j = v b j) →
      TR k s T Q) :
    TR k s S Q := by
  have hpg := zF_page52 hli hsc hfr (by omega)
  have hpg0 : Q812C.zF g &&& 0xfffffffffffff000#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [hpg, hmp]; rfl
  refine Q812CF4.sLd hS hlt 0xa4f4 .W64 .X64 1#5 (.Offset (.gpr 19#5) 0x20#64) (M + 32#64)
    (fun _ => Q812C.zF g) rfl (fun b => by simp [(hS b).regs, v19]) (fun b => (hF b).2)
    (fun b => by simp [(hF b).1]) (fun T1 hT1 => ?_)
  refine stRF hT1 hlt 0xa4f8 (.logicalImm .W64 .ANDS (.gpr 1#5) (.gpr 1#5) 0xfffffffffffff000#64)
    0x100b4fc#64 1#5 (fun _ => Q812C.zF g &&& 0xfffffffffffff000#64)
    (fun _ => flog (Q812C.zF g &&& 0xfffffffffffff000#64)) rfl
    (fun b => by simp [(hT1 b).regs, (hT1 b).pc, flog]) (fun T2 hT2 => ?_)
  refine Q812CF4.sBc hT2 hlt 0xa4fc .EQ 0x128#64 0x100b624#64 rfl
    (by rw [Q812C.c_eq_log, decide_eq_true hpg0]; rfl) (fun T3 hT3 => ?_)
  refine H T3 (fun b => ⟨upd (upd (v b) 1#5 (Q812C.zF g)) 1#5 0#64, ?_,
    fun j hj => by simp only [upd, if_neg hj]⟩)
  have := hT3 b
  rw [hpg0] at this
  exact this

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State}

theorem TZ_of {g : GroupDesc} {h3 : BitVec 8 × BitVec 16} {req off : Nat} (c : NC env p s)
    (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) (hmp : g.mapPages = 0) {m : Bool → Memory}
    (hF : ∀ b, (m b).read64 (g.metaAddr + 32#64) = Q812C.zF g ∧ (m b).canRead (g.metaAddr + 32#64) 8 = true)
    (h : TZ6 k env p s g m) : TZ k env p s g m := by
  intro E S v ps hE hEx hS v0 v19 hv
  obtain ⟨_, _, _, _, _, hli0, _, hfr0, _⟩ := V.vs.wf
  have hli : g.lastIdx < 32 := hli0
  have hfr : g.freeable = true := hfr0
  have hsc : g.sc < 64 := by omega
  refine zRun hS (c.hlt (c.win V).1) hli hsc hfr hmp v19 hF (fun T hT => ?_)
  obtain ⟨w, hw⟩ := Q812CF4.bchoose hT
  exact h E T w hE hEx (fun b => (hw b).1)
    (fun b => by rw [(hw b).2 0#5 (by decide)]; exact v0 b)
    (fun b => by rw [(hw b).2 19#5 (by decide)]; exact v19 b)
    (fun b j h21 h29 => by
      rw [(hw b).2 j (by rintro rfl; simp at h21)]; exact hv b j h21 h29)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R59
/-!
# q812 `nontrivial_free` (Brief S): the goal from the nested tails at `0x100b624`

`kzF`: the flags word of `g`'s meta survives the usage store. `NZ6 k`: `NZ` with `TZ6` (from
`0x100b624`, the nested branch) for `TZ`. `nz_of_nz6`, `nf_of_nz6`: the published statement's type
from `∀ k, KernelOk k → NZ6 k`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem kzF {m0 : Memory} {M : BitVec 64} {sc : Nat} (hsc : sc < 48) (hrw : Q772.RwN m0 (usageA sc) 8)
    (Vv : BitVec 64) (hni : ∀ y, y < 40 → ¬ InImage (M + BitVec.ofNat 64 y)) {zf : BitVec 64}
    (h : U64At m0 (M + 32#64) zf) :
    (m0.write64 (usageA sc) Vv).read64 (M + 32#64) = zf ∧
      (m0.write64 (usageA sc) Vv).canRead (M + 32#64) 8 = true := by
  refine Q812C.u64_read (kw64 hrw Vv (fun i hi j hj e => ?_) h)
  have hi' := len8 hi
  have himg : InImage (usageA sc + BitVec.ofNat 64 j) := by
    show InImage (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc) + BitVec.ofNat 64 j)
    rw [ctx_off]; exact heapStatic_image (ctx_hs _ (by omega))
  refine hni (32 + i) (by omega) ?_
  rw [← add_ofNat_add_q837l]
  exact e ▸ himg

theorem nz_of_nz6 {k : State → State} (h : NZ6 k) : NZ k := by
  intro env p s g h3 req off J h48 hmp V
  obtain ⟨c, -, -, -, -⟩ := id J
  have H := h env p s g h3 req off J h48 hmp V
  have rU : ∀ b, Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (usageA g.sc) 8 := fun b =>
    Q812C.rwN_of (c.ctx64 V b (by omega) ((c.mb b).1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc h48)) 8
      (by simp [leBytes64])
  refine ⟨fun hn0 => TZ_of c V h48 hmp (fun b => kzF h48 (rU b) _ (c.mni V) (c.meta V b).1) (H.1 hn0),
    fun hnm => TZ_of c V h48 hmp (fun b => kzF h48
      (Q812C.rwN_of (c.jdWords V h48 b).2.2.2.2.2 8 (by simp [leBytes64])) _ (c.mni V)
      (c.jdWords V h48 b).1) (H.2.1 hnm),
    fun ri C xN hxN eN eNM hnm hn0 => TZ_of c V h48 hmp (fun b => kzF h48
      (((c.jcr V C b (c.frw V b)).wrote _ _).rwN (rU b)) _ (c.mni V)
      (c.jcWords V C _ _ b).1) (H.2.2 ri C xN hxN eN eNM hnm hn0)⟩

/-- The goal's type from the nested tails at `0x100b624`. -/
theorem nf_of_nz6 (h : ∀ k, Arm64Ct.KernelOk k → NZ6 k) :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
        (Arm64Ct.kernelProgram k) 0x100b320#64
        (fun (p : MArgs) s =>
          Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
          ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧
          ∃ g, p.st.groups[p.gPos]? = some g ∧ s.regs.read 0 = g.metaAddr ∧
            s.regs.read 1 = BitVec.ofNat 64 p.idx ∧ StackOk p.stackLo (ntFreeStack g.sc) s)
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5 ∨ i = 1#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
          s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
          w.rs = p.rs ∧
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
          MBody env p.L w.st p.rs p.fl s ∧
          FreedMap env p.L p.st w.st p.rs (s.regs.read 0) (s.regs.read 1)) :=
  nf_of_nz (fun k hk => nz_of_nz6 (h k hk))

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N38
/-!
# q812 `nontrivial_free` (Brief S): `ChachaPolyCt.ml2_nontrivialFreeOk_v2_dev`

`nz6_all`: the three dequeue paths of the nested branch (`nzE`: on no ring, `nzD`: alone on its
ring, `nzC`: on a ring with others) give `NZ6` for every kernel; `nf_of_nz6` assembles the contract.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

open ChachaPolyCt

theorem ChachaPolyCt.ml2_nontrivialFreeOk_v2_dev :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
        (Arm64Ct.kernelProgram k) 0x100b320#64
        (fun (p : MArgs) s =>
          Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
          ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧
          ∃ g, p.st.groups[p.gPos]? = some g ∧ s.regs.read 0 = g.metaAddr ∧
            s.regs.read 1 = BitVec.ofNat 64 p.idx ∧ StackOk p.stackLo (ntFreeStack g.sc) s)
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5 ∨ i = 1#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
          s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
          w.rs = p.rs ∧
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
          MBody env p.L w.st p.rs p.fl s ∧
          FreedMap env p.L p.st w.st p.rs (s.regs.read 0) (s.regs.read 1)) :=
  Q812NF.nf_of_nz6 Q812NF.nz6_all_q837l
end

theorem solution : type_of% @ChachaPolyCt.ml2_nontrivialFreeOk_v2_dev := @ChachaPolyCt.ml2_nontrivialFreeOk_v2_dev
