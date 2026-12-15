-- Prove2me | solution 1 for Q812AM3.mRun_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T16:19:40.403838+00:00
-- url     : https://prove2.me/submissions/df7acc9e-a62f-4019-aff3-6ac77c93b4b5

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_dd.hex_31.Thm_Arm64Ct_ctTraceEquiv_append
import Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_87.hex_c1.Thm_Q772_Wrote_isRw_q837l
import Theorems.hex_7b.hex_70.Thm_Q772_Wrote_mono_q837l
import Theorems.hex_27.hex_4b.Thm_Q772_Wrote_trans_q837l
import Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
import Theorems.hex_ae.hex_24.Thm_Q772_code_write64_q837l
import Theorems.hex_e6.hex_23.Thm_Q772_isRw_congr_q837l
import Theorems.hex_44.hex_b0.Thm_Q772_read64_congr_q837l
import Theorems.hex_a2.hex_b7.Thm_Q772_rwN_write64_q837l
import Theorems.hex_bc.hex_c7.Thm_Q812AM3_ctxB_img_q837l
import Theorems.hex_b4.hex_19.Thm_Q812AM3_ctxB_q837l
import Theorems.hex_43.hex_3f.Thm_Q812AM3_inRange_add_q837l
import Theorems.hex_9c.hex_03.Thm_Q812AM3_mz_cells_out_q837l
import Theorems.hex_86.hex_b1.Thm_Q812AM3_mz_out_q837l
import Theorems.hex_16.hex_82.Thm_Q812AM3_mz_perm_in_q837l
import Theorems.hex_7f.hex_20.Thm_Q812AM3_mz_rd_in_q837l
import Theorems.hex_d4.hex_2c.Thm_Q812AM3_mz_vm_in_q837l
import Theorems.hex_2d.hex_2c.Thm_Q812AM3_spnf_perm_q837l
import Theorems.hex_d6.hex_35.Thm_Q812AM3_spnf_rd_q837l
import Theorems.hex_7b.hex_fb.Thm_Q812AM3_spnf_vm_q837l
import Theorems.hex_7d.hex_18.Thm_Q812AM3_u64_rwN_q837l
import Theorems.hex_c2.hex_6f.Thm_Q812AM3_u64_w64_q837l
import Theorems.hex_aa.hex_29.Thm_Q812AM3_valid_none_q837l
import Theorems.hex_b0.hex_86.Thm_Q812CF4_sSt_q837l
import Theorems.hex_92.hex_e0.Thm_Q812Fr2_add_ofNat_add_q837l
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l
import Theorems.hex_12.hex_fa.Thm_Q812L2_SV_cast_q837l
import Theorems.hex_cd.hex_b8.Thm_Q812L2_stJ_q837l
import Theorems.hex_4e.hex_52.Thm_Q812L2_stR_q837l
import Theorems.hex_2e.hex_42.Thm_Q812L2_valid_congr_q837l
import Theorems.hex_67.hex_a1.Thm_Q812L2_x_addi_q837l
import Theorems.hex_5a.hex_40.Thm_Q812L2_x_b_q837l

section
-- module Solutions.Q837L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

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

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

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
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw_q837l (hx i hi)


end Q772
end

section
-- module Solutions.Q837L.Q812.Wrap2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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

theorem x_stpPre (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read 29)).write64 (u.sp + off + 8#64)
          (u.regs.read 30)), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PreIndex .sp off) = (u.sp + off, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.writeReg64]
  rfl

theorem e_stpPre (u u' : State) (off : BitVec 64) (hd : u.dit = true) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.PreIndex .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_stp (u : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false) :
    execInstPure (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read r1)).write64 (u.sp + off + 8#64)
          (u.regs.read r2)), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, h1, h2]

theorem e_stp (u u' : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_ldp (u : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)) u
      = { u with regs := ((u.regs.write d1 (u.mem.read64 (u.sp + off))).write d2
          (u.mem.read64 (u.sp + off + 8#64))), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1, h2]

theorem e_ldp (u u' : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off))
      = [.memRead (u.sp + off) 8, .memRead (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_ldpPost (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    execInstPure (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) u
      = { u with regs := ((u.regs.write 29 (u.mem.read64 u.sp)).write 30
          (u.mem.read64 (u.sp + 8#64))), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PostIndex .sp off) = (u.sp, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

theorem e_ldpPost (u u' : State) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off))
      = [.memRead u.sp 8, .memRead (u.sp + 8#64) 8] := by
  have e : (evalAddrMode u (.PostIndex .sp off)).1 = u.sp := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_movsp (u : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) u
      = { u with regs := u.regs.write 29 u.sp, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [addWC_add, BitVec.add_zero]

theorem x_movx (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm,
    shift64]

/-! ## The states of the prefix -/

theorem al16 (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 15#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem spAl (u : State) (h : u.sp.toNat % 16 = 0) : u.spAligned = true := by
  unfold CpuState.spAligned
  rw [show (0b1111#64 : BitVec 64) = 15#64 from rfl, al16 _ h]
  rfl

theorem wrote_w64' {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') (a v : BitVec 64)
    (ha : Q772.InSet A a 8) (h : Q772.RwN m a 8) : Q772.Wrote A m (m'.write64 a v) :=
  w.trans_q837l (Q772.Wrote.w64_q837l v ha (w.rwN h))

/-! ## What the stack writes keep -/

/-! ## `realloc(NULL, n)` -/

end Q812W2
end

section
-- module Solutions.Q837L.Q812.Calloc1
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

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).fst = x - y := by
  unfold AddWithCarry64; simp; bv_omega

end Q812C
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

/-! ## The flags word of a `meta` -/

/-! ## Read-only data: the size-class table -/

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q837L.Q812.ReallocFlags
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `__libc_realloc`: flag and instruction lemmas

Condition flags of `subs`/`cmp` (`AddWithCarry` with the second operand inverted and carry in
set) in terms of the operands' natural values, and closed forms of `execInstPure` for some of
the register-only instructions of `__libc_realloc` (0x100cd24–0x100d114). Building blocks for the
lockstep proof of `minv_reallocOk_v2`.
-/

open Arm64 ChachaPolyCt

namespace Q812Re

theorem awc64_c (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  rw [BitVec.msb_eq_decide]
  congr 1
  apply propext
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth]
  omega

theorem awc64_res (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth, BitVec.toNat_sub]
  omega

theorem awc64_z (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  have h := awc64_res x y
  simp only [AddWithCarry64, if_true] at h ⊢
  rw [h]
  by_cases e : x = y
  · subst e; simp
  · simp only [decide_eq_false e]
    rw [beq_eq_false_iff_ne]
    intro h0
    apply e
    have := congrArg BitVec.toNat h0
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    apply BitVec.eq_of_toNat_eq
    omega

theorem x_cmp64 (u : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) u
      = { u with pstate := (AddWithCarry64 (u.regs.read n) (~~~(u.regs.read m)) true).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm]


theorem toNat_eq_iff {w : Nat} (x y : BitVec w) : x = y ↔ x.toNat = y.toNat :=
  ⟨fun h => h ▸ rfl, BitVec.eq_of_toNat_eq⟩

/-- `cmp x, y; b.hi`: taken iff `y < x`. -/
theorem c_hi64 (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  have hc := awc64_c x y; have hz := awc64_z x y
  simp only [ConditionHolds, hc, hz, toNat_eq_iff]
  by_cases h : y.toNat < x.toNat
  · simp [h, Nat.le_of_lt h, Nat.ne_of_gt h]
  · simp [h]; omega

end Q812Re
end

section
-- module Solutions.Q837L.Q812.Svc
/-!
# q812: one lockstep `svc #0` step

`stSvc`: one `svc #0`, the same in both runs, under `kernelProgram k`: the next states are the
kernel's results `wrapSvcState (S b) (k (S b))`, the step's effects those of `linuxSvcEffects`.
`stSvcRet`: the register-only system calls (`brk`, `munmap`, `mremap`, `mmap`, `madvise`) when
both runs agree on the arguments, on the result `x0`, and the kernel returns normally.
`stPlace`: a placing call (`mmap`, `mremap`) under `KernelOk k` and the two runs' `PlacementView`.
`stMremap`: the `svc` of the `mremap` wrapper at `0x100d244`, with the kernel's normal return
derived from `execMremapRel` (pc + 4, only `x0`, memory and the budget changed).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Sv

open Q812C (TR)

/-! ## The `svc` instruction and its effects -/

theorem instEffects_svc (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  unfold instEffects
  split
  · rfl
  · rfl

theorem readReg64_gpr (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.read i := by
  unfold CpuState.readReg64
  simp [h]

theorem svcArgs_eq {s₁ s₂ s₁' s₂' : State} (nr : BitVec 64) (ha : ArgEq s₁ s₂)
    (hr : s₁'.regs.read 0 = s₂'.regs.read 0) : svcArgs s₁ s₁' nr = svcArgs s₂ s₂' nr := by
  unfold svcArgs
  rw [ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
    ha 5 (by decide), hr]

theorem clean_svcObs (nr : BitVec 64) (l : List (BitVec 64)) : Arm64Ct.Clean [.svcObs nr l] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  rfl

/-! ## The kernel's result -/

theorem wrap_cells (s r : State) (a : BitVec 64) :
    (wrapSvcState s r).mem.cells a = if (s.mem.perm a).frozen then s.mem.cells a else r.mem.cells a :=
  rfl

/-! ## One `svc #0` in both runs -/

/-! ## `mremap` -/

theorem status_setStatus (s : State) (e : ExecStatus) (h : (s.setStatus e).status = .Running) :
    e = .Running := h

theorem ite_or {c : Prop} [Decidable c] {a b : Prop} (h : if c then a else b) : a ∨ b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

theorem ite_eq_or {c : Prop} [Decidable c] {x a b : State} (h : x = if c then a else b) :
    x = a ∨ x = b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

/-! ## Normal returns -/

end Q812Sv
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


theorem x_bcT (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = true) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, h, CpuState.setPC]

theorem x_bcN (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = false) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, h, CpuState.advancePC]

theorem x_cmn4096 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 4096#64 false).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]


/-! ## Memory helpers -/


theorem code_wrap {S r : State} (h : Q772.Code S.mem) : Q772.Code (wrapSvcState S r).mem := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  have hf : (S.mem.perm (0x1001000#64 + BitVec.ofNat 64 i)).frozen = true := by rw [h1]; rfl
  have hc : (wrapSvcState S r).mem.cells (0x1001000#64 + BitVec.ofNat 64 i) =
      S.mem.cells (0x1001000#64 + BitVec.ofNat 64 i) := by
    rw [Q812Sv.wrap_cells, if_pos hf]
  refine ⟨?_, ?_⟩
  · unfold Mem.perm at h1 ⊢; rw [hc]; exact h1
  · unfold Mem.read8 at h2 ⊢; rw [hc]; exact h2


/-! ## More instruction forms -/

theorem x_stsp (u : State) (r : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw : Q772.RwN u.mem (u.sp + off) 8) (hr : (r == 31#5) = false) :
    execInstPure (.str .X64 (.gpr r) (.Offset .sp off)) u
      = { u with mem := u.mem.write64 (u.sp + off) (u.regs.read r), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw, Bool.not_true,
    Bool.false_eq_true, if_false, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, hr]

theorem e_stsp (u u' : State) (r : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true) (hw : Q772.RwN u.mem (u.sp + off) 8) :
    instEffects u u' (.str .X64 (.gpr r) (.Offset .sp off)) = [.memWrite (u.sp + off) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self, if_true]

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

theorem awc_add_c (x y : BitVec 64) : (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry64, Bool.false_eq_true, if_false]
  rw [BitVec.msb_eq_decide]
  congr 1
  apply propext
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth]
  omega

theorem c_hi_cmnF (x : BitVec 64) (h : x.toNat + 4096 < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 x 4096#64 false).2 = false := by
  simp only [ConditionHolds, awc_add_c]
  simp; omega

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

theorem x_adrp (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr true (.gpr d) off) u
      = { u with regs := u.regs.write d ((u.pc &&& 0xfffffffffffff000#64) + off), pc := u.pc + 4#64 } :=
  Q772.exec_adrp u d off u.pc _ hd rfl rfl

theorem x_bl (u : State) (off : BitVec 64) :
    execInstPure (.bl off) u = { u with regs := u.regs.write 30 (u.pc + 4#64), pc := u.pc + off } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.setPC]

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem x_movz (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d (imm.zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_movz32 (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d ((imm.zeroExtend 32).zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_subi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n - BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Q812C.awc_sub]

theorem x_addr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n + u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Q812W2.addWC_add]

theorem x_subr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n - u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Q812C.awc_sub]

theorem x_neg (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (-u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, Q812C.awc_sub]

theorem x_andr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .AND (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n &&& u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm,
    shift64]

theorem x_movw (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (((u.regs.read m).setWidth 32).setWidth 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm,
    shift32]

theorem x_sxtw (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .SBFM (.gpr d) (.gpr n) 0 31) u
      = { u with regs := u.regs.write d (sxtwV (u.regs.read n)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execBitfield, CpuState.readReg, CpuState.readReg64, hd, hn,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

/-! ## Stores and loads at the stack pointer -/

section mem

variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

theorem sv_spAl (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) (hal : SP.toNat % 16 = 0)
    (b : Bool) : (S b).spAligned = true := Q812W2.spAl _ (by rw [(hS b).sp]; exact hal)

theorem sv_rwN (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) {a : BitVec 64} {n : Nat}
    (h : ∀ b, Q772.RwN (m b) a n) (b : Bool) : Q772.RwN (S b).mem a n := by
  rw [(hS b).mem]; exact h b

/-- `stp x29, x30, [sp, #off]!` -/
theorem stStpPre (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off)
      (((m b).write64 (SP + off) (v b 29)).write64 (SP + off + 8#64) (v b 30)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have r1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine stM hS hlt o _ X' (SP + off) _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stpPre _ _ (hal' b) (r1 b) (r2 b), (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stpPre _ _ _ (hS b).dit (hal' b) (r1 b) (r2 b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

/-- `stp xr1, xr2, [sp, #off]` -/
theorem stStp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (r1 r2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP
      (((m b).write64 (SP + off) (v b r1)).write64 (SP + off + 8#64) (v b r2)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hr1 : (r1 == 31#5) = false := by decide) (hr2 : (r2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine stM hS hlt o _ X' SP _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stp _ _ _ _ (hal' b) (q1 b) (q2 b) hr1 hr2, (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

/-- `str xr, [sp, #off]` -/
theorem stStr (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (r : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.str .X64 (.gpr r) (.Offset .sp off)))
    (hw : ∀ b, Q772.RwN (m b) (SP + off) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP
      ((m b).write64 (SP + off) (v b r)) (v b) (ps b) (O b)) → TR k s T Q)
    (hr : (r == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw b
  refine stM hS hlt o _ X' SP _ [.memWrite (SP + off) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812R3S.x_stsp _ _ _ (hal' b) (q b) hr, (hS b).sp, (hS b).mem, (hS b).regs, (hS b).pc, hX']
  · rw [Q812R3S.e_stsp _ _ _ _ (hS b).dit (hal' b) (q b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (hS b).code (hw b)

/-- `ldp xd1, xd2, [sp, #off]` -/
theorem stLdp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (d1 d2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (upd (v b) d1 ((m b).read64 (SP + off))) d2 ((m b).read64 (SP + off + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hd1 : (d1 == 31#5) = false := by decide) (hd2 : (d2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' SP
    (fun b => ((S b).regs.write d1 ((S b).mem.read64 (SP + off))).write d2 ((S b).mem.read64 (SP + off + 8#64)))
    _ [.memRead (SP + off) 8, .memRead (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldp _ _ _ _ (hal' b) (q1 b) (q2 b) hd1 hd2, (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write d1 _).write d2 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

/-- `ldp x29, x30, [sp], #off` -/
theorem stLdpPost (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) SP 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off) (m b)
      (upd (upd (v b) 29 ((m b).read64 SP)) 30 ((m b).read64 (SP + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem (S b).sp 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' (SP + off)
    (fun b => ((S b).regs.write 29 ((S b).mem.read64 SP)).write 30 ((S b).mem.read64 (SP + 8#64)))
    _ [.memRead SP 8, .memRead (SP + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldpPost _ _ (hal' b) (q1 b) (q2 b), (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write 29 _).write 30 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldpPost _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

/-- `ldr xd, [sp, #off]` -/
theorem stLdrSp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (d : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr .W64 .X64 false (.gpr d) (.Offset .sp off)))
    (hr : ∀ b, Q772.RwN (m b) (SP + off) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (v b) d ((m b).read64 (SP + off))) (ps b) (O b)) → TR k s T Q)
    (hd : (d == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr b
  have hea : ∀ b, evalAddrMode (S b) (.Offset .sp off) = (SP + off, none) := fun b => by
    simp only [evalAddrMode, CpuState.readReg64, (hS b).sp]
  have hca : ∀ b, checkAddrSPAligned (S b) (.Offset .sp off) = true := fun b => by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hal' b]
  refine stL hS hlt o _ X' SP (fun b => (S b).regs.write d ((S b).mem.read64 (SP + off)))
    (fun b => upd (v b) d ((m b).read64 (SP + off)))
    [.memRead (SP + off) 8] hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_)
    (Q772.clean_read _ _) h ha ho h4 hpv (fun e => by cases e)
  · rw [Q772.exec_ldr (S b) .W64 .X64 d _ (SP + off) ((S b).mem.read64 (SP + off)) hd (hca b) (hea b)
      (by rw [(hS b).mem]; exact Q772.canRead_rw (hr b)) rfl, (hS b).pc, hX', (hS b).sp]
  · show ((S b).regs.write d _).read j = _
    rw [rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · exact (hS b).regs j
  · rw [Q772.eff_ldr _ _ _ _ _ _ (SP + off) (hS b).dit (hca b) (by rw [hea b])
      (by rw [(hS b).mem]; exact Q772.canRead_rw (hr b))]

end mem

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

theorem win_mono {B B' : BitVec 64} {n n' : Nat} (h1 : B.toNat ≤ B'.toNat)
    (h2 : B'.toNat - n' ≤ B.toNat - n) {a : BitVec 64} (h : Win B n a) : Win B' n' a := by
  unfold Win at *; omega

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

/-- Reads of a 3-slot frame `[A, A + 24)` after writing it. -/
theorem rd_frame3 (m : Memory) (A v0 v8 v16 : BitVec 64) (hA : A.toNat + 24 ≤ 2 ^ 64) :
    let M := ((m.write64 A v0).write64 (A + 8#64) v8).write64 (A + 16#64) v16
    M.read64 A = v0 ∧ M.read64 (A + 8#64) = v8 ∧ M.read64 (A + 16#64) = v16 := by
  intro M
  refine ⟨?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Sub
/-!
# q812 level 2: `__syscall_ret`, `__errno_location` and `__vm_wait` in both runs (Brief K, item 3)

- `sysretRun`: `__syscall_ret` (`0x100b1fc`) entered with a result `x0` below `-4096` (every
  system call the allocator makes returns normally): back at the return address with every
  register as at the entry, the 32 bytes below the entry stack pointer written.
- `errnoRun`: `__errno_location` (`0x100b0f0`): `x0 := errnoAddr`.
- `vmwaitRun`: `__vm_wait` (`0x100e948`) with `vmlock` zero (`EnvOk`): `x0`–`x3` set to
  `vmlockAddr`, `vmlockAddr + 4`, `0`, `1`, the 32 bytes below the entry stack pointer written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

theorem upd_apply (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5) :
    upd v d x j = if j = d then x else v j := rfl

theorem upd_restore (v : BitVec 5 → BitVec 64) (a x y z w : BitVec 64) (hy : y = v 19)
    (hz : z = v 29) (hw : w = v 30) (j : BitVec 5) :
    upd (upd (upd (upd (upd v 29 a) 19 x) 19 y) 29 z) 30 w j = v j := by
  simp only [upd_apply]
  by_cases h30 : j = 30#5
  · subst h30; simp [hw]
  by_cases h29 : j = 29#5
  · subst h29; simp [hz]
  by_cases h19 : j = 19#5
  · subst h19; simp [hy]
  simp [h30, h29, h19]

theorem c_hi_cmn (x : BitVec 64) (h : x.toNat + 4096 < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 x 4096#64 false).2 = false := Q812R3S.c_hi_cmnF x h

theorem x_cmn4096 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 4096#64 false).2, pc := u.pc + 4#64 } :=
  Q812R3S.x_cmn4096 u

/-- `__syscall_ret` entered at `0x100b1fc` with stack pointer `SP`, return address `r` and a
result `x` with `x + 4096 < 2^64`: back at `r`, every register as at the entry, the 32 bytes below
`SP` written. -/
theorem sysretRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {r x : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100b1fc#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0) (h20 : 0x20 ≤ SP.toNat)
    (hW : ∀ b a, Win SP 0x20 a → IsRw (m b) a)
    (hr : ∀ b, v b 30 = r) (hx : ∀ b, v b 0#5 = x) (hx4 : x.toNat + 4096 < 2 ^ 64)
    (h : ∀ (T : Bool → State) (M : Bool → Memory), (∀ b, Q772.Wrote (Win SP 0x20) (m b) (M b)) →
      (∀ b, SV (E b) (T b) r SP (M b) (v b) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have hAn : (SP + 0xffffffffffffffe0#64).toNat = SP.toNat - 0x20 :=
    toNat_subc SP 0x20 h20 (by decide) (by decide)
  have hA8 : (SP + 0xffffffffffffffe0#64 + 8#64).toNat = SP.toNat - 0x20 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hA16 : (SP + 0xffffffffffffffe0#64 + 16#64).toNat = SP.toNat - 0x20 + 16 := by
    rw [toNat_addc _ 16 (by omega), hAn]
  have hAl : (SP + 0xffffffffffffffe0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (SP + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have w0 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64) 8 := fun b =>
    win_rw (o := 0) (hW b) (by rw [hAn]; rfl) (by omega) h20
  have w8 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 8#64) 8 := fun b =>
    win_rw (o := 8) (hW b) hA8 (by omega) h20
  have w16 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 16#64) 8 := fun b =>
    win_rw (o := 16) (hW b) hA16 (by omega) h20
  -- stp x29, x30, [sp, #-0x20]!
  refine stStpPre hS hlt hal 0xa1fc 0xffffffffffffffe0#64 0x100b200#64 rfl w0 w8 (fun T1 h1 => ?_)
  -- cmn x0, #0x1000
  refine stF h1 hlA 0xa200 (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) 0x100b204#64 (fun _ => (AddWithCarry64 x 4096#64 false).2) rfl
    (fun b => by rw [x_cmn4096, (h1 b).regs, hx b, (h1 b).pc]; rfl) (fun T2 h2 => ?_)
  -- mov x29, sp
  refine stR_q837l h2 hlA 0xa204 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100b208#64 29 (fun b => (T2 b).sp) rfl
    (fun b => by rw [Q812W2.x_movsp]; rw [(h2 b).pc]; rfl) (fun T3 h3 => ?_)
    (hi := fun e => by cases e)
  -- str x19, [sp, #0x10]
  refine stStr h3 hlA hAl 0xa208 19 16#64 0x100b20c#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w16 b))) (fun T4 h4 => ?_)
  -- mov x19, x0
  refine stR_q837l h4 hlA 0xa20c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) 0x100b210#64 19 (fun _ => x) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (h4 b).regs]; simp only [upd_apply]; rw [hx b, (h4 b).pc]; rfl)
    (fun T5 h5 => ?_)
  -- b.hi (not taken)
  refine stJ_q837l h5 hlA 0xa210 (.bCond .HI 16#64) 0x100b214#64 rfl
    (fun b => by rw [Q812R3S.x_bcN _ _ _ (by rw [(h5 b).fl _ rfl]; exact c_hi_cmn x hx4), (h5 b).pc]; rfl)
    (fun T6 h6 => ?_)
  -- the frame's memory
  have F := fun b => rd_frame3 (m b) (SP + 0xffffffffffffffe0#64) (v b 29) (v b 30) (v b 19)
    (by rw [hAn]; omega)
  -- ldr x19, [sp, #0x10]
  refine stLdrSp h6 hlA hAl 0xa214 19 16#64 0x100b218#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w16 b))))
    (fun T7 h7 => ?_)
  -- ldp x29, x30, [sp], #0x20
  refine stLdpPost h7 hlA hAl 0xa218 0x20#64 0x100b21c#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w0 b))))
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w8 b))))
    (fun T8 h8 => ?_)
  have hSP : SP + 0xffffffffffffffe0#64 + 0x20#64 = SP := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero SP
  have H8 := fun b => (h8 b).cast_q837l rfl hSP rfl (upd_restore (v b) _ _ _ _ _ (F b).2.2 (F b).1 (F b).2.1)
  -- ret
  refine stJ_q837l H8 hlt 0xa21c (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H8 b).regs, hr b]) (fun T9 h9 => ?_)
  refine h T9 _ (fun b => ?_) (fun b => (h9 b).weak)
  have i0 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) h20
  have i8 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 8#64) 8 :=
    win_set (o := 8) hA8 (by omega) h20
  have i16 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 16#64) 8 :=
    win_set (o := 16) hA16 (by omega) h20
  exact Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b))
    _ _ i8 (w8 b)) _ _ i16 (w16 b)

/-! ## `__errno_location` -/

/-! ## `__vm_wait` (the short path: `vmlock` zero) -/

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Kern
/-!
# q812 level 2: the kernel's allocator calls under `KernelOk` (Brief K, item 3)

- `k_brk`, `k_munmap`, `k_mprotect`: under `KernelOk k` the kernel's result at a `brk`, `munmap`,
  `mprotect` call is the deterministic function of upstream's table; `k_mmap`: at an `mmap` call
  it is a transition of `execMmapRel`.
- `KRet s s'`: `s'` is a normal return of a system call at `s` (only `x0`, memory and the OS
  state changed, pc + 4); `mmap_ret`, `munmap_ret`, `mprotect_ret`, `brk_ret`: every outcome of
  these calls in which the process keeps running is a `KRet`.
- `munmap_eq`, `mprotect_eq`, `brk_eq`: the cross-run equality of the returned `x0` and of the
  status of the non-placing calls, from the two runs' agreement on what the call reads (the
  `PlacementView`: arguments, perms, VM metadata, `physMemAvail`, status; for `brk` also `brk`
  and `brkStart`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## The kernel's relation at each call -/

theorem k_mprotect {k : State → State} (hk : KernelOk k) (s : State) (h8 : s.regs.read 8 = 226#64) :
    k s = execMprotect s := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 226#64 from h8, show Syscall.standardTable.find? (·.1 == 226#64) =
    some (226#64, SvcRel.ofFn execMprotect) from rfl] at hs
  exact hs

theorem k_mmap {k : State → State} (hk : KernelOk k) (s : State) (h8 : s.regs.read 8 = 222#64) :
    execMmapRel s (k s) := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 222#64 from h8, show Syscall.standardTable.find? (·.1 == 222#64) =
    some (222#64, execMmapRel) from rfl] at hs
  exact hs

/-! ## Normal returns -/

theorem kret_x (s : State) (x : BitVec 64) : KRet s ((s.writeReg64 Reg.x0 x).advancePC) :=
  ⟨s.mem, s.os, x, rfl⟩

theorem kret_m (s : State) (m : Memory) (x : BitVec 64) :
    KRet s (((s.setMem m).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, s.os, x, rfl⟩

theorem kret_mp (s : State) (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s ((((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, { s.os with physMemAvail := n }, x, rfl⟩

theorem kret_ite (s : State) (c : Prop) [Decidable c] (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s (((if c then s.setMem m else (s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) := by
  by_cases hc : c
  · rw [if_pos hc]; exact kret_m _ _ _
  · rw [if_neg hc]; exact kret_mp _ _ _ _

theorem kret_svcRet {s r : State} (h : KRet s r) : Q812Sv.SvcRet s (wrapSvcState s r) := by
  obtain ⟨m, o, x, rfl⟩ := h
  refine ⟨rfl, rfl, fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show (s.regs.write 0#5 x).read i = s.regs.read i
  rw [rd_wr, if_neg hi]

/-- Every outcome of `mmap` in which the process keeps running is a normal return. -/
theorem mmap_ret {s s' : State} (h : execMmapRel s s') (hr : s'.status = .Running) : KRet s s' := by
  unfold execMmapRel execMmapAt at h
  simp only at h
  repeat' (first
    | (refine Or.elim (Q812Sv.ite_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim (Q812Sv.ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim h (fun h => ?_) (fun h => ?_))
    | (refine Exists.elim h (fun _ h => ?_))
    | (refine And.elim (fun _ h => ?_) h)
    | (subst h
       first
        | exact kret_x _ _
        | exact kret_m _ _ _
        | exact kret_mp _ _ _ _
        | exact kret_ite _ _ _ _ _
        | exact absurd (Q812Sv.status_setStatus _ _ hr) (by intro h; cases h)))

theorem kret_tac_mprotect {s s' : State} (h : s' = execMprotect s) (hr : s'.status = .Running) :
    KRet s s' := by
  unfold execMprotect at h
  simp only at h
  repeat' (first
    | (refine Or.elim (Q812Sv.ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (subst h
       first
        | exact kret_x _ _
        | exact kret_m _ _ _
        | exact kret_mp _ _ _ _
        | exact absurd (Q812Sv.status_setStatus _ _ hr) (by intro h; cases h)))

/-- `mprotect`'s outcomes in which the process keeps running are normal returns. -/
theorem mprotect_ret (s : State) (hr : (execMprotect s).status = .Running) :
    KRet s (execMprotect s) :=
  kret_tac_mprotect rfl hr

/-! ## Cross-run equality of the non-placing calls -/

/-! ## One allocator `svc #0` in both runs, on the `SV` view -/

theorem eff_regOnly' (s s' : State) (nr : BitVec 64) (hnr : s.regs.read 8 = nr) (ho : RegOnly' nr)
    (hst : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs nr (Q812Sv.svcArgs s s' nr)] := by
  have r8 : s.readReg64 Reg.x8 = nr := by rw [← hnr]; rfl
  unfold linuxSvcEffects Q812Sv.svcArgs
  rw [r8, hst]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Wrap
/-!
# q812 level 2: the `munmap` wrapper in both runs (Brief K, item 3)

`munmapRun`: musl's `munmap` (`0x100d2a4`: frame, `__vm_wait`, `svc #0` with `x8 = 215`,
`__syscall_ret`, epilogue) entered in both runs with the same registers, a call the kernel
accepts (page-aligned address, non-zero length inside the user VA space, no frozen byte, the
stack frames outside the range): back at the return address with `x0 = 0`, the kernel's `munmap`
applied to the memory at the `svc` (which differs from the entry memory only in the 64 bytes
below the entry stack pointer), and those 64 bytes written once more.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## The kernel's successful `munmap` -/

theorem cells_read8 {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by
  unfold Mem.read8; rw [h]

theorem cells_isRw {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) (hr : IsRw m a) :
    IsRw m' a := by
  unfold IsRw Mem.perm Mem.metaReadable at *; rw [h]; exact hr

/-! ## `mprotect` -/

theorem ite_cells {c : Prop} [Decidable c] {a b : State} {x : BitVec 64} {y : Option (Option (Perm × LinuxVmMeta) × BitVec 8)}
    (h₁ : c → a.mem.cells x = y) (h₂ : ¬ c → b.mem.cells x = y) :
    (if c then a else b).mem.cells x = y := by
  by_cases hc : c
  · rw [if_pos hc]; exact h₁ hc
  · rw [if_neg hc]; exact h₂ hc

/-- Outside its range, `mprotect` keeps every cell. -/
theorem mprotect_cells_out (u : State) (a : BitVec 64)
    (ha : ¬ (a - untaggedAddr (u.regs.read 0#5)).toNat < pageAlignUp (u.regs.read 1#5).toNat) :
    (execMprotect u).mem.cells a = u.mem.cells a := by
  have r0 : u.readReg64 Reg.x0 = u.regs.read 0#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have r1 : u.readReg64 Reg.x1 = u.regs.read 1#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have hs : ∀ p, (u.mem.setPermNonFrozen (untaggedAddr (u.regs.read 0#5))
      (pageAlignUp (u.regs.read 1#5).toNat) p).cells a = u.mem.cells a := fun p => by
    show (if _ then _ else u.mem.cells a) = _
    rw [if_neg (by intro hc; rw [Bool.and_eq_true, Bool.and_eq_true] at hc; exact ha (of_decide_eq_true hc.1.1))]
  unfold execMprotect
  simp only [r0, r1]
  repeat' (first
    | (refine ite_cells (fun _ => ?_) (fun _ => ?_))
    | rfl
    | exact hs _)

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

end

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.L2Mmap
/-!
# q812 level 2: the `mmap` wrapper in both runs (Brief K, item 3)

The instruction lemmas of musl's `mmap` (`0x100d114`), the kernel's non-fixed anonymous `mmap`
outcome (`mmap_place`), and `mmapRun`: the non-`MAP_FIXED` path in both runs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## Instructions -/

theorem x_tst5 (u : State) :
    execInstPure (.logicalImm .W64 .ANDS .xzr (.gpr 5#5) 0xfff#64) u
      = { u with pstate := tstP (u.regs.read 5#5 &&& 0xfff#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, tstP]

theorem c_ne_tst (x : BitVec 64) (h : x = 0#64) : ConditionHolds .NE (tstP x) = false := by
  subst h; rfl

theorem x_movImm (u : State) :
    execInstPure (.logicalImm .W64 .ORR (.gpr 0#5) .xzr 0x7ffffffffffffffe#64) u
      = { u with regs := u.regs.write 0 0x7ffffffffffffffe#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem x_tbnz4N (u : State) (t : BitVec 5) (ht : (t == 31#5) = false)
    (h : (u.regs.read t).getLsbD 4 = false) (off : BitVec 64) :
    execInstPure (.tbz .W32 true (.gpr t) 4 off) u = { u with pc := u.pc + 4#64 } := by
  have h' : ((u.regs.read t).getLsbD 4 == true) = false := by rw [h]; rfl
  simp only [execInstPure, CpuState.readReg64, ht, h', Bool.false_eq_true, if_false,
    CpuState.advancePC]

theorem x_cmp0 (u : State) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0#12 false) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 20#5) (~~~0#64) true).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]

theorem x_ccmn (u : State) :
    execInstPure (.condCompareImm .W64 false (.gpr 0#5) 1#5 0#4 .EQ) u
      = { u with pstate := (if ConditionHolds .EQ u.pstate = true then
          (AddWithCarry64 (u.regs.read 0#5) 1#64 false).2 else PState.ofBits4 0#4), pc := u.pc + 4#64 } := by
  simp only [execInstPure, execCondCompare]
  split
  · simp [CpuState.readReg, CpuState.readReg64, evalAddSub, CpuState.setPState, CpuState.advancePC, *]
  · simp [CpuState.setPState, CpuState.advancePC, *]

/-! ## The kernel's non-fixed anonymous `mmap` -/

theorem ofNat_succ_add (a : BitVec 64) (j : Nat) :
    a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem allPerm_at {m : Memory} {p : Option Perm → Bool} :
    ∀ {n : Nat} {a : BitVec 64}, m.allPerm p a n = true → ∀ i, i < n →
      p (m.perm (a + BitVec.ofNat 64 i)) = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, a, h, i, hi => by
    unfold Mem.allPerm at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]; exact h.1
    | succ j =>
      rw [← ofNat_succ_add]
      exact allPerm_at h.2 j (by omega)

theorem add_ofNat_sub (a base : BitVec 64) : base + BitVec.ofNat 64 (a - base).toNat = a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := base.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

/-- A byte mapped before a valid placement is outside it. -/
theorem mapped_not_in {m : Memory} {base a : BitVec 64} {size : Nat} (hv : ValidMmapAddr m base size)
    (ha : (m.perm a).mapped = true) : ¬ (a - base).toNat < size := by
  intro hlt
  have h := allPerm_at hv.2.2.2.2.2 _ hlt
  rw [add_ofNat_sub] at h
  rw [ha] at h
  cases h

/-- The outcome of a placement in which the process keeps running: memory, `x0`. -/
theorem mmapAt_run (u : State) (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (hr : (execMmapAt u base size prot).status = .Running) :
    (execMmapAt u base size prot).regs.read 0 = base ∧
      ((execMmapAt u base size prot).mem = (u.mem.mapZero base size).setPermNonFrozen base size Perm.protNone ∨
       (execMmapAt u base size prot).mem = u.mem.mapZero base size) := by
  unfold execMmapAt at hr ⊢
  by_cases hp : (prot == MMAP_PROT_NONE) = true
  · rw [if_pos hp] at hr ⊢
    exact ⟨rfl, Or.inl rfl⟩
  · rw [if_neg hp] at hr ⊢
    by_cases hq : (!decide (size ≤ u.physMemAvail + 0)) = true
    · rw [if_pos hq] at hr; cases hr
    · rw [if_neg hq]
      exact ⟨rfl, Or.inr rfl⟩

/-- A placement keeps the cells of every byte mapped before it. -/
theorem mmapAt_cells (u : State) (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (hv : ValidMmapAddr u.mem base size) (hr : (execMmapAt u base size prot).status = .Running)
    (a : BitVec 64) (ha : (u.mem.perm a).mapped = true) :
    (execMmapAt u base size prot).mem.cells a = u.mem.cells a := by
  have hn := mapped_not_in hv ha
  have hz : (u.mem.mapZero base size).cells a = u.mem.cells a := by
    show (if (a - base).toNat < size && !(u.mem.perm a).mapped then _ else u.mem.cells a) = _
    rw [if_neg (by intro hc; rw [Bool.and_eq_true] at hc; exact hn (of_decide_eq_true hc.1))]
  rcases (mmapAt_run u base size prot hr).2 with e | e <;> rw [e]
  · show (if (a - base).toNat < size && _ && _ then _ else (u.mem.mapZero base size).cells a) = _
    rw [if_neg (by intro hc; rw [Bool.and_eq_true, Bool.and_eq_true] at hc; exact hn (of_decide_eq_true hc.1.1))]
    exact hz
  · exact hz

/-- The non-fixed anonymous `mmap` the wrapper issues (`prot` none or read-write, flags private
anonymous with or without `MAP_STACK`, offset 0, non-zero length): every running outcome is a
placement at a valid address; if a valid address exists and (for read-write) the physical budget
suffices, every outcome is running. -/
theorem mmap_place {u u' : State} (h : execMmapRel u u')
    (hp : u.regs.read 2#5 = MMAP_PROT_RW ∨ u.regs.read 2#5 = MMAP_PROT_NONE)
    (hf : u.regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON ∨ u.regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (h5 : u.regs.read 5#5 = 0#64) (hl : (u.regs.read 1#5).toNat ≠ 0) :
    ((∃ base, ValidMmapAddr u.mem base (pageAlignUp (u.regs.read 1#5).toNat) ∧
        u' = execMmapAt u base (pageAlignUp (u.regs.read 1#5).toNat) (u.regs.read 2#5)) ∨
      ((¬ ∃ base, ValidMmapAddr u.mem base (pageAlignUp (u.regs.read 1#5).toNat)) ∧
        u' = u.setStatus .OutOfMemory)) := by
  have r1 : u.readReg64 Reg.x1 = u.regs.read 1#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have r2 : u.readReg64 Reg.x2 = u.regs.read 2#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have r3 : u.readReg64 Reg.x3 = u.regs.read 3#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have r5 : u.readReg64 Reg.x5 = u.regs.read 5#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  unfold execMmapRel at h
  simp only [r1, r2, r3, r5] at h
  rw [if_neg (by rcases hp with e | e <;> rcases hf with f | f <;> rw [e, f, h5] <;> decide),
    if_neg (by simp [hl]), if_neg (by rcases hf with f | f <;> rw [f] <;> decide)] at h
  exact h

theorem mmap_running {u u' : State} (h : execMmapRel u u')
    (hp : u.regs.read 2#5 = MMAP_PROT_RW ∨ u.regs.read 2#5 = MMAP_PROT_NONE)
    (hf : u.regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON ∨ u.regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (h5 : u.regs.read 5#5 = 0#64) (hl : (u.regs.read 1#5).toNat ≠ 0)
    (hex : ∃ base, ValidMmapAddr u.mem base (pageAlignUp (u.regs.read 1#5).toNat))
    (hph : u.regs.read 2#5 = MMAP_PROT_RW → pageAlignUp (u.regs.read 1#5).toNat ≤ u.physMemAvail)
    (hrun : u.status = .Running) :
    u'.status = .Running := by
  rcases mmap_place h hp hf h5 hl with ⟨base, hv, rfl⟩ | ⟨hne, _⟩
  · unfold execMmapAt
    by_cases hq : (u.regs.read 2#5 == MMAP_PROT_NONE) = true
    · rw [if_pos hq]; exact hrun
    · rw [if_neg hq]
      have e : u.regs.read 2#5 = MMAP_PROT_RW := by
        rcases hp with e | e
        · exact e
        · rw [e] at hq; exact absurd rfl hq
      rw [if_neg (by simp [hph e])]
      exact hrun
  · exact absurd hex hne

theorem c_ne_ccmn (y x : BitVec 64) (hx : x.toNat < 2 ^ 48) :
    ConditionHolds .NE (if ConditionHolds .EQ (AddWithCarry64 y (~~~0#64) true).2 = true then
      (AddWithCarry64 x 1#64 false).2 else PState.ofBits4 0#4) = true := by
  split
  · unfold ConditionHolds AddWithCarry64
    simp only [Bool.false_eq_true, if_false]
    simp
    intro e
    have := congrArg BitVec.toNat e
    simp at this
    omega
  · rfl

theorem rd_frame6 (m : Memory) (A v0 v8 v16 v24 v32 v40 : BitVec 64) :
    let M := (((((m.write64 A v0).write64 (A + 8#64) v8).write64 (A + 16#64) v16).write64
      (A + 16#64 + 8#64) v24).write64 (A + 32#64) v32).write64 (A + 32#64 + 8#64) v40
    M.read64 A = v0 ∧ M.read64 (A + 8#64) = v8 ∧ M.read64 (A + 16#64) = v16 ∧
      M.read64 (A + 16#64 + 8#64) = v24 ∧ M.read64 (A + 32#64) = v32 ∧
      M.read64 (A + 32#64 + 8#64) = v40 := by
  intro M
  refine ⟨?_, ?_, ?_, ?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffd8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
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

theorem zx_def (x : BitVec 64) : zx x = (x.setWidth 32).setWidth 64 := rfl

attribute [local irreducible] sxtwV zx

theorem restore6 (w t : BitVec 5 → BitVec 64) (y19 y20 y21 y22 y29 y30 : BitVec 64)
    (hw : ∀ j, j ≠ 19#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 22#5 → j ≠ 29#5 → j ≠ 30#5 → w j = t j)
    (h19 : y19 = t 19#5) (h20 : y20 = t 20#5) (h21 : y21 = t 21#5) (h22 : y22 = t 22#5)
    (h29 : y29 = t 29#5) (h30 : y30 = t 30#5) (j : BitVec 5) :
    upd (upd (upd (upd (upd (upd w 19#5 y19) 20#5 y20) 21#5 y21) 22#5 y22) 29#5 y29) 30#5 y30 j = t j := by
  simp only [upd_apply]
  by_cases a30 : j = 30#5
  · subst a30; simp [h30]
  by_cases a29 : j = 29#5
  · subst a29; simp [h29]
  by_cases a22 : j = 22#5
  · subst a22; simp [h22]
  by_cases a21 : j = 21#5
  · subst a21; simp [h21]
  by_cases a20 : j = 20#5
  · subst a20; simp [h20]
  by_cases a19 : j = 19#5
  · subst a19; simp [h19]
  simp only [a30, a29, a22, a21, a20, a19, if_false]
  exact hw j a19 a20 a21 a22 a29 a30

end Q812L2
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_B
/-!
# q812 `__malloc_alloc_meta` (Brief R): words, slots and rings

Generic word facts (`u64_w64`, `u32_w32`, `bytesAt_wrote`), the geometry of carved `meta` slots
(`SlotOf`: 40-byte slots of distinct addresses are apart, off every `meta_area` header, inside a
`meta_area` page, off groups' mappings, live blocks, `others` and the image), and the free ring with
its head removed (`ringPrev_tail`, `ringNext_tail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag)

/-! ## Words -/

theorem bytesAt_wrote {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (W : Q772.Wrote A m m') (h : ∀ i, i < bs.length → ¬ A (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨W.isRw_q837l (hb i hi).1, by rw [W.rd _ (h i hi)]; exact (hb i hi).2⟩

/-! ## Ranges -/

/-! ## Carved `meta` slots -/

/-! ## The free ring without its head -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_D
/-!
# q812 `__malloc_alloc_meta` (Brief R): the free ring's head handed out (representation)

`popBody`: from the free ring `h :: t`, the head `h` taken off: its neighbours relinked
(`t[0].prev = t.last`, `t.last.next = t[0]`), the context's ring head `t.headD 0`, and `h`'s
`prev`/`next` zeroed. The pure state is `st` with ring `t`, and `h` is in flight.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag )

theorem ctx_in (c k o : Nat) (hc : c + k ≤ 0x3a0) (ho : o < 0x3a0) :
    InRange (mallocCtxAddr + BitVec.ofNat 64 c) k (mallocCtxAddr + BitVec.ofNat 64 o) ↔
      c ≤ o ∧ o < c + k := by
  have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
  unfold InRange
  rw [toNat_add_ofNat_q837l _ _ (by omega), toNat_add_ofNat_q837l _ _ (by omega), e]
  omega

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_G
/-!
# q812 `__malloc_alloc_meta` (Brief R): the prologue, `0x100bb2c`–`0x100bb44`

`stp x29, x30, [sp, #-0x50]!; mov x29, sp; stp x19, x20, [sp, #0x10]; adrp x20, ctx; add x0,
x20, #0x218; ldr w0, [x0, #8]; cbz w0` — the frame, then `init_done` read: on to `0x100bb48`
(initialized) or `0x100bb88` (the first call's initialization). Also a pair store through a
general register (`sStpG`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## A pair store through a register -/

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
  refine stM hS hlt o _ (X + 4#64) SP (fun b => ((m b).write64 ea (x1 b)).write64 (ea + 8#64) (x2 b))
    [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec (fun b => ?_) (fun b => ?_)
    (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv (fun e => by cases e)
  · rw [x_stpG (S b) rt1 rt2 addr ea (hal _) (hea b) (r1 b) (r2 b), hv1 b, hv2 b, (hS b).mem,
      (hS b).pc, ← (hS b).sp]
  · exact e_stpG _ _ rt1 rt2 addr ea (hS b).dit (hal _) (by rw [hea b]) (r1 b) (r2 b)
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

end

/-! ## The frame -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_H
/-!
# q812 `__malloc_alloc_meta` (Brief R): the return, `0x100bda4`–`0x100bdb4`, and the stop of a
path without system calls

* `retRun`: `stp xzr, xzr, [x19]; mov x0, x19; ldp x19, x20, [sp, #0x10];
  ldp x29, x30, [sp], #0x50; ret`;
* `finNS`: `QA` at the return of a path that only wrote the frame and bytes `HW` of the
  allocator's footprint, with no system call.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag sLd sSt_q837l ML)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## Memory helpers -/

/-- A word kept by a write of a word apart from it. -/
theorem u64_wa {m : Memory} {a x v : BitVec 64} (w : BitVec 64) (ha : Q772.RwN m a 8)
    (hof : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ i, i < 8 → ¬ InRange a 8 (x + BitVec.ofNat 64 i))
    (h : U64At m x v) : U64At (m.write64 a w) x v :=
  bytesAt_wrote (Q772.Wrote.w64_q837l (A := InRange a 8) w (fun i hi => inRange_add_q837l hof hi) ha)
    (fun i hi => hd i (by rw [len_leBytes64_q837l] at hi; exact hi)) h

/-! ## The return -/

/-! ## The stop of a path without system calls -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_J
/-!
# q812 `__malloc_alloc_meta` (Brief R): word bookkeeping and the registers at the return

* slot and context words: their bytes, their writability, and when two of them are apart;
* `frameRd`: the frame read back through writes off `others`;
* `retRegs`: the callee-saved registers at the return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

/-! ## Words -/

theorem ctx_of8 {c0 : Nat} (hc : c0 + 8 ≤ 0x3a0) :
    (mallocCtxAddr + BitVec.ofNat 64 c0).toNat + 8 ≤ 2 ^ 64 := by
  have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
  rw [toNat_add_ofNat_q837l _ _ (by omega), e]; omega

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_O
/-!
# q812 `__malloc_alloc_meta` (Brief R): the carve run, `0x100bd90`–`0x100bdb4`

`x19 = ctx.avail_meta`, `x0 = avail_meta_count - 1`, the tail stores (`tailRun`), the return and
`QA` (`carveFin`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- Two context words apart. -/
theorem cc_ap {c1 c2 : Nat} (h1 : c1 + 8 ≤ 0x3a0) (h2 : c2 + 8 ≤ 0x3a0)
    (h : c1 + 8 ≤ c2 ∨ c2 + 8 ≤ c1) :
    ∀ i, i < 8 → ¬ InRange (mallocCtxAddr + BitVec.ofNat 64 c2) 8
      (mallocCtxAddr + BitVec.ofNat 64 c1 + BitVec.ofNat 64 i) := by
  intro i hi ha
  rw [add_ofNat_add_q837l, ctx_in c2 8 (c1 + i) (by omega) (by omega)] at ha
  omega

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.CoreImplS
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

theorem stSvcI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (eff : List Effect)
    (hdec : decode (Q772.word o) = some (.system false 0#16)) (hg : Q772.Good S)
    (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) = eff)
    (hc : Arm64Ct.Clean eff)
    (h : TR k s (fun b => wrapSvcState (S b) (k (S b))) Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide) :
    TR k s S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some (.system false 0#16) := by
    intro b
    rw [hpc b, Arm64Ct.fetch_of_codeAt (kernelProgram k) (base := 0x1001000#64)
      (code := scriptElfAt) (len := 0xe000) (hg b).1 pcv o ha ho h4 (by decide) (by decide)]
    exact hdec
  have hcl' : Arm64Ct.Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_,
    Arm64Ct.ctTraceEquiv_append (Arm64Ct.ctTraceEquiv_of_clean hcl') hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) :=
    Step.exec_svc (hg b).2.1 (hf b) ⟨k (S b), rfl, rfl⟩
  have e : stepEffects (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) =
      .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [Q812Sv.instEffects_svc, he b, hpc b]
  rw [← e]
  exact .step (Q812R3S.nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hstep (hr b)

theorem svKI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hsp : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (nr x : BitVec 64) (hnro : RegOnly' nr)
    (hdec : decode (Q772.word o) = some (.system false 0#16))
    (hnr : ∀ b, v b 8 = nr)
    (harg : ∀ i : BitVec 5, (i.toNat ≤ 5 ∨ i.toNat = 8) → v false i = v true i)
    (hkr : ∀ b, KRet (S b) (k (S b))) (hx : ∀ b, (k (S b)).regs.read 0 = x)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : ∀ T : Bool → State, (∀ b, T b = wrapSvcState (S b) (k (S b))) →
      (∀ b, SV (E b) (T b) (X + 4#64) SP (wrapSvcState (S b) (k (S b))).mem (upd (v b) 0 x) (ps b)
        (k (S b)).os) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hargS : Q812Sv.ArgEq (S false) (S true) := fun i hi => by
    rw [(hS false).regs, (hS true).regs]; exact harg i hi
  have he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) =
      [.svcObs nr (Q812Sv.svcArgs (S false) (wrapSvcState (S false) (k (S false))) nr)] := by
    intro b
    rw [eff_regOnly' _ _ nr (by rw [(hS b).regs]; exact hnr b) hnro (by rw [Q812Sv.wrap_status]; exact hrun b)]
    cases b
    · rfl
    · exact congrArg (fun l => [Effect.svcObs nr l])
        (Q812Sv.svcArgs_eq (s₁' := wrapSvcState (S false) (k (S false)))
          (s₂' := wrapSvcState (S true) (k (S true))) nr hargS
          (by show (k (S false)).regs.read 0 = (k (S true)).regs.read 0; rw [hx, hx])).symm
  refine stSvcI X o _ hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hsp b) he (Q812Sv.clean_svcObs _ _)
    (h _ (fun _ => rfl) (fun b => ?_)) ha ho h4 hpv
  have H := hS b
  have R := kret_svcRet (hkr b)
  exact ⟨by rw [R.pc, H.pc], by rw [R.sp, H.sp], rfl, fun j => by
      by_cases hj : j = 0#5
      · subst hj; show (k (S b)).regs.read 0 = _; rw [hx b]; rfl
      · rw [R.regs j hj, H.regs j]; unfold upd; exact (if_neg hj).symm,
    fun p hp => by rw [R.pstate]; exact H.fl p hp, by rw [R.vregs]; exact H.vregs,
    by rw [R.status]; exact H.status, by rw [R.dit]; exact H.dit, by rw [R.tp]; exact H.tp,
    by rw [R.fpsr]; exact H.fpsr, by rw [R.excl]; exact H.excl, rfl,
    Q812R3S.code_wrap (by rw [H.mem]; exact H.code)⟩

attribute [local irreducible] sxtwV zx

theorem mmapRunI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64} {av : BitVec 5 → BitVec 64} {r : BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} (hk : KernelOk k)
    (hS : ∀ b, SV (E b) (S b) 0x100d114#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x40 ≤ B.toNat)
    (hW : ∀ b a, Win B 0x40 a → IsRw (m b) a)
    (hva : ∀ b (i : BitVec 5), i.toNat ≤ 5 → v b i = av i) (hr : ∀ b, v b 30 = r)
    (h5 : av 5#5 = 0#64) (hlen : (av 1#5).toNat ≤ 0x7ffffffffffffffe) (hl0 : (av 1#5).toNat ≠ 0)
    (hfx : (zx (av 3#5)).getLsbD 4 = false)
    (hp : sxtwV (zx (av 2#5)) = MMAP_PROT_RW ∨ sxtwV (zx (av 2#5)) = MMAP_PROT_NONE)
    (hf : sxtwV (zx (av 3#5)) = MMAP_FLAGS_PRIVATE_ANON ∨
      sxtwV (zx (av 3#5)) = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hgap : ∀ b, ∃ base, ValidMmapAddr (m b) base (pageAlignUp (av 1#5).toNat))
    (hph : sxtwV (zx (av 2#5)) = MMAP_PROT_RW → ∀ b, pageAlignUp (av 1#5).toNat ≤ (O b).physMemAvail)
    (hpe : ∀ a, (m false).perm a = (m true).perm a) (hve : ∀ a, (m false).vmMeta a = (m true).vmMeta a)
    (hpo : (O false).physMemAvail = (O true).physMemAvail)
    (h : ∀ (T U : Bool → State) (M : Bool → Memory) (x : BitVec 64),
      (∀ b, Q772.Wrote (Win B 0x40) (m b) (U b).mem) →
      (∀ b, (U b).regs.read 0#5 = av 0#5 ∧ (U b).regs.read 1#5 = av 1#5 ∧
        (U b).regs.read 2#5 = sxtwV (zx (av 2#5)) ∧ (U b).regs.read 3#5 = sxtwV (zx (av 3#5))) →
      (∀ b, (U b).os = O b) →
      (∀ b, ValidMmapAddr (U b).mem x (pageAlignUp (av 1#5).toNat) ∧
        k (U b) = execMmapAt (U b) x (pageAlignUp (av 1#5).toNat) (sxtwV (zx (av 2#5)))) →
      (∀ b, Q772.Wrote (Win B 0x40) (wrapSvcState (U b) (k (U b))).mem (M b)) →
      (∀ b, SV (E b) (T b) r B (M b) (mmRegsI (v b) av x) none (k (U b)).os) → TR k s T Q) :
    TR k s S Q := by
  have hAn : (B + 0xffffffffffffffc0#64).toNat = B.toNat - 0x40 :=
    toNat_subc B 0x40 hB (by decide) (by decide)
  have hA8 : (B + 0xffffffffffffffc0#64 + 8#64).toNat = B.toNat - 0x40 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hA16 : (B + 0xffffffffffffffc0#64 + 16#64).toNat = B.toNat - 0x40 + 16 := by
    rw [toNat_addc _ 16 (by omega), hAn]
  have hA24 : (B + 0xffffffffffffffc0#64 + 16#64 + 8#64).toNat = B.toNat - 0x40 + 24 := by
    rw [toNat_addc _ 8 (by omega), hA16]
  have hA32 : (B + 0xffffffffffffffc0#64 + 32#64).toNat = B.toNat - 0x40 + 32 := by
    rw [toNat_addc _ 32 (by omega), hAn]
  have hA40 : (B + 0xffffffffffffffc0#64 + 32#64 + 8#64).toNat = B.toNat - 0x40 + 40 := by
    rw [toNat_addc _ 8 (by omega), hA32]
  have hAl : (B + 0xffffffffffffffc0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (B + 0xffffffffffffffc0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have sBB : ∀ a, Win B 0x20 a → Win B 0x40 a := fun a => win_mono (Nat.le_refl _) (by omega)
  have w0 := fun b => win_rw (o := 0) (hW b) (by rw [hAn]; rfl) (by omega) hB
  have w8 := fun b => win_rw (o := 8) (hW b) hA8 (by omega) hB
  have w16 := fun b => win_rw (o := 16) (hW b) hA16 (by omega) hB
  have w24 := fun b => win_rw (o := 24) (hW b) hA24 (by omega) hB
  have w32 := fun b => win_rw (o := 32) (hW b) hA32 (by omega) hB
  have w40 := fun b => win_rw (o := 40) (hW b) hA40 (by omega) hB
  have i0 : Q772.InSet (Win B 0x40) (B + 0xffffffffffffffc0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) hB
  have i8 := win_set (B := B) (n := 0x40) (o := 8) hA8 (by omega) hB
  have i16 := win_set (B := B) (n := 0x40) (o := 16) hA16 (by omega) hB
  have i24 := win_set (B := B) (n := 0x40) (o := 24) hA24 (by omega) hB
  have i32 := win_set (B := B) (n := 0x40) (o := 32) hA32 (by omega) hB
  have i40 := win_set (B := B) (n := 0x40) (o := 40) hA40 (by omega) hB
  -- stp x29, x30, [sp, #-0x40]!
  refine stStpPre hS hlt hal 0xc114 0xffffffffffffffc0#64 0x100d118#64 rfl (w0 ·) (w8 ·) (fun T1 h1 => ?_)
  -- tst x5, #0xfff
  refine stF h1 hlA 0xc118 (.logicalImm .W64 .ANDS .xzr (.gpr 5#5) 0xfff#64) 0x100d11c#64
    (fun _ => tstP (av 5#5 &&& 0xfff#64)) rfl
    (fun b => by
      rw [x_tst5, show (T1 b).regs.read 5#5 = av 5#5 from ((h1 b).regs 5#5).trans (hva b 5#5 (by decide)), (h1 b).pc]; rfl)
    (fun T2 h2 => ?_) (hi := fun e => by cases e)
  -- mov x29, sp
  refine stR_q837l h2 hlA 0xc11c (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100d120#64 29
    (fun _ => B + 0xffffffffffffffc0#64) rfl
    (fun b => by
      rw [Q812W2.x_movsp, show (T2 b).regs.write 29 (T2 b).sp =
        (T2 b).regs.write 29 (B + 0xffffffffffffffc0#64) by rw [(h2 b).sp], (h2 b).pc]
      rfl) (fun T3 h3 => ?_)
    (hi := fun e => by cases e)
  -- b.ne (not taken)
  refine stJ_q837l h3 hlA 0xc120 (.bCond .NE 0x70#64) 0x100d124#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcN _ _ _ (by rw [(h3 b).fl _ rfl]; exact c_ne_tst _ (by rw [h5]; rfl)), (h3 b).pc]
      rfl) (fun T4 h4 => ?_)
  -- stp x19, x20, [sp, #0x10]
  refine stStp h4 hlA hAl 0xc124 19 20 16#64 0x100d128#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w16 b)))
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w24 b))) (fun T5 h5' => ?_)
  -- mov x20, x0
  refine stR_q837l h5' hlA 0xc128 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) 0x100d12c#64 20
    (fun _ => av 0#5) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T5 b).regs.read 0#5 = av 0#5 from ((h5' b).regs 0#5).trans (hva b 0#5 (by decide)), (h5' b).pc]
      rfl) (fun T6 h6 => ?_)
  -- mov x0, #0x7ffffffffffffffe
  refine stR_q837l h6 hlA 0xc12c (.logicalImm .W64 .ORR (.gpr 0#5) .xzr 0x7ffffffffffffffe#64) 0x100d130#64 0
    (fun _ => 0x7ffffffffffffffe#64) rfl
    (fun b => by rw [x_movImm, (h6 b).pc]; rfl) (fun T7 h7 => ?_)
  -- cmp x1, x0
  refine stF h7 hlA 0xc130 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0) 0x100d134#64
    (fun _ => (AddWithCarry64 (av 1#5) (~~~0x7ffffffffffffffe#64) true).2) rfl
    (fun b => by
      rw [Q812Re.x_cmp64 _ _ _ rfl rfl, show (T7 b).regs.read 1#5 = av 1#5 from ((h7 b).regs 1#5).trans (hva b 1#5 (by decide)),
        show (T7 b).regs.read 0#5 = 0x7ffffffffffffffe#64 from (h7 b).regs 0#5, (h7 b).pc]
      rfl) (fun T8 h8 => ?_) (hi := fun e => by cases e)
  -- b.hi (not taken)
  refine stJ_q837l h8 hlA 0xc134 (.bCond .HI 0x74#64) 0x100d138#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcN _ _ _ (by
        rw [(h8 b).fl _ rfl, Q812Re.c_hi64]
        exact decide_eq_false (by show ¬ (9223372036854775806 < (av 1#5).toNat); omega)), (h8 b).pc]
      rfl) (fun T9 h9 => ?_)
  -- stp x21, x22, [sp, #0x20]
  refine stStp h9 hlA hAl 0xc138 21 22 32#64 0x100d13c#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _
      (Q772.rwN_write64_q837l _ _ (w32 b)))))
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _
      (Q772.rwN_write64_q837l _ _ (w40 b))))) (fun T10 h10 => ?_)
  have W3 : ∀ b, Q772.Wrote (Win B 0x40) (m b) (((((((m b).write64 (B + 0xffffffffffffffc0#64) (v b 29)).write64
      (B + 0xffffffffffffffc0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffc0#64 + 16#64)
      (v b 19)).write64 (B + 0xffffffffffffffc0#64 + 16#64 + 8#64) (v b 20)).write64
      (B + 0xffffffffffffffc0#64 + 32#64) (v b 21)).write64 (B + 0xffffffffffffffc0#64 + 32#64 + 8#64) (v b 22)) :=
    fun b => Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64'
      (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b)) _ _ i8 (w8 b))
      _ _ i16 (w16 b)) _ _ i24 (w24 b)) _ _ i32 (w32 b)) _ _ i40 (w40 b)
  -- mov w19, w3
  refine stR_q837l h10 hlA 0xc13c (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0) 0x100d140#64 19
    (fun _ => zx (av 3#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T10 b).regs.read 3#5 = av 3#5 from ((h10 b).regs 3#5).trans (hva b 3#5 (by decide)), (h10 b).pc]
      rfl) (fun T11 h11 => ?_)
  -- mov w22, w2
  refine stR_q837l h11 hlA 0xc140 (.logicalShift .W32 .ORR (.gpr 22#5) .xzr (.gpr 2#5) .LSL 0) 0x100d144#64 22
    (fun _ => zx (av 2#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T11 b).regs.read 2#5 = av 2#5 from ((h11 b).regs 2#5).trans (hva b 2#5 (by decide)), (h11 b).pc]
      rfl) (fun T12 h12 => ?_)
  -- mov w21, w4
  refine stR_q837l h12 hlA 0xc144 (.logicalShift .W32 .ORR (.gpr 21#5) .xzr (.gpr 4#5) .LSL 0) 0x100d148#64 21
    (fun _ => zx (av 4#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T12 b).regs.read 4#5 = av 4#5 from ((h12 b).regs 4#5).trans (hva b 4#5 (by decide)), (h12 b).pc]
      rfl) (fun T13 h13 => ?_)
  -- tbnz w19, #4 (not taken)
  refine stJ_q837l h13 hlA 0xc148 (.tbz .W32 true (.gpr 19#5) 4 0x74#64) 0x100d14c#64 rfl
    (fun b => by
      rw [x_tbnz4N _ 19#5 rfl (by rw [show (T13 b).regs.read 19#5 = zx (av 3#5) from (h13 b).regs 19#5]; exact hfx),
        (h13 b).pc]
      rfl) (fun T14 h14 => ?_)
  -- sxtw x2, w22
  refine stR_q837l h14 hlA 0xc14c (.bitfield .W64 .SBFM (.gpr 2#5) (.gpr 22#5) 0 31) 0x100d150#64 2
    (fun _ => sxtwV (zx (av 2#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T14 b).regs.read 22#5 = zx (av 2#5) from (h14 b).regs 22#5, (h14 b).pc]
      rfl) (fun T15 h15 => ?_)
  -- sxtw x4, w21
  refine stR_q837l h15 hlA 0xc150 (.bitfield .W64 .SBFM (.gpr 4#5) (.gpr 21#5) 0 31) 0x100d154#64 4
    (fun _ => sxtwV (zx (av 4#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T15 b).regs.read 21#5 = zx (av 4#5) from (h15 b).regs 21#5, (h15 b).pc]
      rfl) (fun T16 h16 => ?_)
  -- mov x0, x20
  refine stR_q837l h16 hlA 0xc154 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) 0x100d158#64 0
    (fun _ => av 0#5) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T16 b).regs.read 20#5 = av 0#5 from (h16 b).regs 20#5, (h16 b).pc]
      rfl) (fun T17 h17 => ?_)
  -- sxtw x3, w19
  refine stR_q837l h17 hlA 0xc158 (.bitfield .W64 .SBFM (.gpr 3#5) (.gpr 19#5) 0 31) 0x100d15c#64 3
    (fun _ => sxtwV (zx (av 3#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T17 b).regs.read 19#5 = zx (av 3#5) from (h17 b).regs 19#5, (h17 b).pc]
      rfl) (fun T18 h18 => ?_)
  -- movz x8, #222
  refine stR_q837l h18 hlA 0xc15c (.moveWide .W64 .MOVZ (.gpr 8#5) 0xde#16 0) 0x100d160#64 8
    (fun _ => 222#64) rfl
    (fun b => by rw [x_movz _ _ _ rfl, (h18 b).pc]; rfl) (fun T19 h19 => ?_)
  -- the kernel's mmap at the svc
  have WU : ∀ b, Q772.Wrote (Win B 0x40) (m b) (T19 b).mem := fun b => by rw [(h19 b).mem]; exact W3 b
  have e0 : ∀ b, (T19 b).regs.read 0#5 = av 0#5 := fun b => (h19 b).regs 0#5
  have e1 : ∀ b, (T19 b).regs.read 1#5 = av 1#5 := fun b => ((h19 b).regs 1#5).trans (hva b 1#5 (by decide))
  have e2 : ∀ b, (T19 b).regs.read 2#5 = sxtwV (zx (av 2#5)) := fun b => (h19 b).regs 2#5
  have e3 : ∀ b, (T19 b).regs.read 3#5 = sxtwV (zx (av 3#5)) := fun b => (h19 b).regs 3#5
  have e5 : ∀ b, (T19 b).regs.read 5#5 = 0#64 := fun b => (((h19 b).regs 5#5).trans (hva b 5#5 (by decide))).trans h5
  have e8 : ∀ b, (T19 b).regs.read 8#5 = 222#64 := fun b => (h19 b).regs 8#5
  have KR : ∀ b, execMmapRel (T19 b) (k (T19 b)) := fun b => k_mmap hk _ (e8 b)
  have hp' : ∀ b, (T19 b).regs.read 2#5 = MMAP_PROT_RW ∨ (T19 b).regs.read 2#5 = MMAP_PROT_NONE :=
    fun b => by rw [e2]; exact hp
  have hf' : ∀ b, (T19 b).regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON ∨
      (T19 b).regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON_STACK := fun b => by rw [e3]; exact hf
  have hl' : ∀ b, ((T19 b).regs.read 1#5).toNat ≠ 0 := fun b => by rw [e1]; exact hl0
  have RUN : ∀ b, (k (T19 b)).status = .Running := fun b =>
    mmap_running (KR b) (hp' b) (hf' b) (e5 b) (hl' b)
      (by rw [e1]; obtain ⟨base, hb⟩ := hgap b; exact ⟨base, valid_congr_q837l (fun a => (WU b).perm a) hb⟩)
      (fun e => by
        rw [e1]
        show _ ≤ (T19 b).os.physMemAvail
        rw [(h19 b).os]; exact hph (by rw [← e2 b]; exact e) b)
      (h19 b).status
  have PV : PlacementView (T19 false) (T19 true) :=
    ⟨fun i hi => by
      rw [(h19 false).regs, (h19 true).regs]
      rcases hi with hi | hi
      · simp only [upd, hva false i hi, hva true i hi]
      · have e : i = 8#5 := BitVec.eq_of_toNat_eq (by rw [hi]; rfl)
        subst e; simp [upd],
     fun a => ((WU false).perm a).trans ((hpe a).trans ((WU true).perm a).symm),
     fun a => ((WU false).vm a).trans ((hve a).trans ((WU true).vm a).symm),
     by show (T19 false).os.physMemAvail = (T19 true).os.physMemAvail
        rw [(h19 false).os, (h19 true).os]; exact hpo,
     by rw [(h19 false).status, (h19 true).status]⟩
  have X0E : ∀ b, (k (T19 b)).regs.read 0 = (k (T19 false)).regs.read 0 := fun b => by
    cases b
    · rfl
    · exact (hk.2 _ _ (Or.inl (e8 false)) PV).1.symm
  have PL : ∀ b, ValidMmapAddr (T19 b).mem ((k (T19 false)).regs.read 0) (pageAlignUp (av 1#5).toNat) ∧
      k (T19 b) = execMmapAt (T19 b) ((k (T19 false)).regs.read 0) (pageAlignUp (av 1#5).toNat)
        (sxtwV (zx (av 2#5))) := fun b => by
    rcases mmap_place (KR b) (hp' b) (hf' b) (e5 b) (hl' b) with ⟨base, hv, he⟩ | ⟨_, he⟩
    · have hx : base = (k (T19 false)).regs.read 0 := by
        rw [← X0E b, he]
        exact ((mmapAt_run _ _ _ _ (by rw [← he]; exact RUN b)).1).symm
      rw [e1, e2] at *
      rw [← hx]; exact ⟨hv, he⟩
    · have := RUN b; rw [he] at this; cases this
  have X48 : ((k (T19 false)).regs.read 0).toNat < 2 ^ 48 := by
    obtain ⟨h1, -, -, -, h5v, -⟩ := (PL false).1
    unfold USER_VA_LIMIT at h5v
    omega
  -- svc #0
  refine svKI h19 hlA 0xc160 222#64 ((k (T19 false)).regs.read 0)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl (fun b => rfl)
    (fun i hi => by
      rcases hi with hi | hi
      · simp only [upd, hva false i hi, hva true i hi]
      · have e : i = 8#5 := BitVec.eq_of_toNat_eq (by rw [hi]; rfl)
        subst e; simp [upd])
    (fun b => mmap_ret (KR b) (RUN b)) X0E RUN
    (fun T20 hT20 h20 => ?_)
  -- the kernel's memory on the stack
  have CK : ∀ b a, Win B 0x40 a → (wrapSvcState (T19 b) (k (T19 b))).mem.cells a = (T19 b).mem.cells a :=
    fun b a ha => by
      rw [Q812Sv.wrap_cells]
      split
      · rfl
      · rw [(PL b).2]
        refine mmapAt_cells _ _ _ _ (PL b).1 (by rw [← (PL b).2]; exact RUN b) a ?_
        rw [((WU b).isRw_q837l (hW b a ha)).1]; rfl
  have WK : ∀ b a, Win B 0x40 a → IsRw (wrapSvcState (T19 b) (k (T19 b))).mem a := fun b a ha =>
    cells_isRw (CK b a ha) ((WU b).isRw_q837l (hW b a ha))
  -- cmp x20, #0
  refine stF h20 hlA 0xc164 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0#12 false) 0x100d168#64
    (fun _ => (AddWithCarry64 (av 0#5) (~~~0#64) true).2) rfl
    (fun b => by
      rw [x_cmp0, show (T20 b).regs.read 20#5 = av 0#5 from (h20 b).regs 20#5, (h20 b).pc]; rfl)
    (fun T21 h21 => ?_) (hi := fun e => by cases e)
  -- ccmn x0, #1, #0, eq
  refine stF h21 hlA 0xc168 (.condCompareImm .W64 false (.gpr 0#5) 1#5 0#4 .EQ) 0x100d16c#64
    (fun _ => if ConditionHolds .EQ (AddWithCarry64 (av 0#5) (~~~0#64) true).2 = true then
      (AddWithCarry64 ((k (T19 false)).regs.read 0) 1#64 false).2 else PState.ofBits4 0#4) rfl
    (fun b => by
      rw [x_ccmn, (h21 b).fl _ rfl, show (T21 b).regs.read 0#5 = (k (T19 false)).regs.read 0 from
        (h21 b).regs 0#5, (h21 b).pc]; rfl)
    (fun T22 h22 => ?_) (hi := fun e => by cases e)
  -- b.ne 0x100d180 (taken)
  refine stJ_q837l h22 hlA 0xc16c (.bCond .NE 0x14#64) 0x100d180#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcT _ _ _ (by rw [(h22 b).fl _ rfl]; exact c_ne_ccmn _ _ X48), (h22 b).pc]
      rfl) (fun T23 h23 => ?_)
  -- the frame's bytes
  have R : ∀ b a, Win B 0x40 a → (wrapSvcState (T19 b) (k (T19 b))).mem.read8 a =
      (((((((m b).write64 (B + 0xffffffffffffffc0#64) (v b 29)).write64
      (B + 0xffffffffffffffc0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffc0#64 + 16#64)
      (v b 19)).write64 (B + 0xffffffffffffffc0#64 + 16#64 + 8#64) (v b 20)).write64
      (B + 0xffffffffffffffc0#64 + 32#64) (v b 21)).write64 (B + 0xffffffffffffffc0#64 + 32#64 + 8#64)
      (v b 22)).read8 a := fun b a ha => by
    rw [cells_read8 (CK b a ha), (h19 b).mem]; rfl
  have rd : ∀ b (x : BitVec 64), Q772.InSet (Win B 0x40) x 8 →
      (wrapSvcState (T19 b) (k (T19 b))).mem.read64 x =
      (((((((m b).write64 (B + 0xffffffffffffffc0#64) (v b 29)).write64
      (B + 0xffffffffffffffc0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffc0#64 + 16#64)
      (v b 19)).write64 (B + 0xffffffffffffffc0#64 + 16#64 + 8#64) (v b 20)).write64
      (B + 0xffffffffffffffc0#64 + 32#64) (v b 21)).write64 (B + 0xffffffffffffffc0#64 + 32#64 + 8#64)
      (v b 22)).read64 x := fun b x hx =>
    Q772.read64_congr_q837l (P := Win B 0x40) (fun a ha => R b a ha) x hx
  have F := fun b => rd_frame6 (m b) (B + 0xffffffffffffffc0#64) (v b 29) (v b 30) (v b 19) (v b 20) (v b 21) (v b 22)
  have rw8 : ∀ b x, Q772.InSet (Win B 0x40) x 8 → Q772.RwN (wrapSvcState (T19 b) (k (T19 b))).mem x 8 :=
    fun b x hx i hi => WK b _ (hx i hi)
  -- ldp x19, x20, [sp, #0x10]
  refine stLdp h23 hlA hAl 0xc180 19 20 16#64 0x100d184#64 rfl
    (fun b => rw8 b _ i16) (fun b => rw8 b _ i24) (fun T24 h24 => ?_)
  -- ldp x21, x22, [sp, #0x20]
  refine stLdp h24 hlA hAl 0xc184 21 22 32#64 0x100d188#64 rfl
    (fun b => rw8 b _ i32) (fun b => rw8 b _ i40) (fun T25 h25 => ?_)
  -- ldp x29, x30, [sp], #0x40
  refine stLdpPost h25 hlA hAl 0xc188 0x40#64 0x100d18c#64 rfl
    (fun b => rw8 b _ i0) (fun b => rw8 b _ i8) (fun T26 h26 => ?_)
  have hSP : B + 0xffffffffffffffc0#64 + 0x40#64 = B := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero B
  have H26 := fun b => (h26 b).cast_q837l rfl hSP rfl
    (fun j => by
      refine restore6 _ (mmRegsI (v b) av ((k (T19 false)).regs.read 0)) _ _ _ _ _ _ ?_
        ((rd b _ i16).trans (F b).2.2.1) ((rd b _ i24).trans (F b).2.2.2.1)
        ((rd b _ i32).trans (F b).2.2.2.2.1) ((rd b _ i40).trans (F b).2.2.2.2.2)
        ((rd b _ i0).trans (F b).1) ((rd b _ i8).trans (F b).2.1) j
      intro j n19 n20 n21 n22 n29 n30
      simp only [upd_apply, mmRegsI]
      by_cases a0 : j = 0#5
      · subst a0; simp
      by_cases a2 : j = 2#5
      · subst a2; simp
      by_cases a3 : j = 3#5
      · subst a3; simp
      by_cases a4 : j = 4#5
      · subst a4; simp
      by_cases a8 : j = 8#5
      · subst a8; simp
      simp [a0, a2, a3, a4, a8, n19, n20, n21, n22, n29, n30])
  -- b __syscall_ret
  refine stJ_q837l H26 hlt 0xc18c (.b 0xffffffffffffe070#64) 0x100b1fc#64 rfl
    (fun b => by rw [x_b_q837l, (H26 b).pc]; rfl) (fun T27 h27 => ?_)
  have X4 : ((k (T19 false)).regs.read 0).toNat + 4096 < 2 ^ 64 := by omega
  refine sysretRun (r := r) (x := (k (T19 false)).regs.read 0) h27 hlt hal (by omega)
    (fun b a ha => WK b a (sBB a ha)) (fun b => by simp only [mmRegsI, upd]; exact hr b) (fun b => rfl) X4 (fun T28 M28 W28 h28 => ?_)
  exact h T28 T19 M28 _ WU (fun b => ⟨e0 b, e1 b, e2 b, e3 b⟩) (fun b => (h19 b).os) PL
    (fun b => (W28 b).mono_q837l sBB) h28

end Q812CI
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_X
/-!
# q812 `__malloc_alloc_meta` (Brief R): `mprotect` from `__malloc_alloc_meta`

`svKI3`: the `svc` step for `mprotect` (`x8 = 226`) with the stack pointer below the entry's and
only the three recorded arguments equal in both runs. `mprotectRunI`: `L2Wrap.mprotectRun` with
per-run registers (`x3`..`x7` and the callee-saved registers may differ) and no bound on the
entry's return address.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd)
open Q812L2

theorem bv5_le2 (i : BitVec 5) (h : i.toNat ≤ 2) : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by
  have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
  rcases this with h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [h]; rfl)))
  · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by rw [h]; rfl)))

theorem svcArgs226 (u u' : State) :
    Q812Sv.svcArgs u u' 226#64 = [u.regs.read 0, u.regs.read 1, u.regs.read 2, u'.regs.read 0] := by
  unfold Q812Sv.svcArgs; simp

theorem svKI3 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hsp : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (x : BitVec 64)
    (hdec : decode (Q772.word o) = some (.system false 0#16))
    (hnr : ∀ b, v b 8 = 226#64)
    (harg : ∀ i : BitVec 5, i.toNat ≤ 2 → v false i = v true i)
    (hkr : ∀ b, KRet (S b) (k (S b))) (hx : ∀ b, (k (S b)).regs.read 0 = x)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : ∀ T : Bool → State, (∀ b, T b = wrapSvcState (S b) (k (S b))) →
      (∀ b, SV (E b) (T b) (X + 4#64) SP (wrapSvcState (S b) (k (S b))).mem (upd (v b) 0 x) (ps b)
        (k (S b)).os) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) =
      [.svcObs 226#64 (Q812Sv.svcArgs (S false) (wrapSvcState (S false) (k (S false))) 226#64)] := by
    intro b
    rw [eff_regOnly' _ _ 226#64 (by rw [(hS b).regs]; exact hnr b)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by rw [Q812Sv.wrap_status]; exact hrun b)]
    cases b
    · rfl
    · have e : ∀ b, (wrapSvcState (S b) (k (S b))).regs.read 0 = x := fun b => hx b
      rw [svcArgs226, svcArgs226, e, e]
      simp only [(hS false).regs, (hS true).regs, harg 0 (by decide), harg 1 (by decide),
        harg 2 (by decide)]
  refine Q812CI.stSvcI X o _ hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hsp b) he (Q812Sv.clean_svcObs _ _)
    (h _ (fun _ => rfl) (fun b => ?_)) ha ho h4 hpv
  have H := hS b
  have R := kret_svcRet (hkr b)
  exact ⟨by rw [R.pc, H.pc], by rw [R.sp, H.sp], rfl, fun j => by
      by_cases hj : j = 0#5
      · subst hj; show (k (S b)).regs.read 0 = _; rw [hx b]; rfl
      · rw [R.regs j hj, H.regs j]; unfold upd; exact (if_neg hj).symm,
    fun p hp => by rw [R.pstate]; exact H.fl p hp, by rw [R.vregs]; exact H.vregs,
    by rw [R.status]; exact H.status, by rw [R.dit]; exact H.dit, by rw [R.tp]; exact H.tp,
    by rw [R.fpsr]; exact H.fpsr, by rw [R.excl]; exact H.excl, rfl,
    Q812R3S.code_wrap (by rw [H.mem]; exact H.code)⟩

theorem mp_restoreI (v av : BitVec 5 → BitVec 64) (A y29 y30 : BitVec 64)
    (h29 : y29 = v 29) (h30 : y30 = v 30) (j : BitVec 5) :
    upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd v 4 0x1010000#64)
      3 (av 0#5)) 29 A) 4 4096#64) 8 226#64) 2 (sxtwV (av 2#5))) 0 0xfff#64) 4 0xfffffffffffff000#64)
      1 (0xfff#64 + av 1#5)) 0 (av 0#5 &&& 0xfffffffffffff000#64)) 3 (av 0#5 + (0xfff#64 + av 1#5))) 1
      ((av 0#5 + (0xfff#64 + av 1#5)) &&& 0xfffffffffffff000#64)) 1 (mpL av)) 0 0#64) 30 0x100d20c#64)
      29 y29) 30 y30 j = mpRegsI v av j := by
  unfold mpRegsI
  simp only [upd_apply]
  by_cases a30 : j = 30#5
  · subst a30; simp [h30]
  by_cases a29 : j = 29#5
  · subst a29; simp [h29]
  by_cases a8 : j = 8#5
  · subst a8; simp
  by_cases a4 : j = 4#5
  · subst a4; simp
  by_cases a3 : j = 3#5
  · subst a3; simp
  by_cases a0 : j = 0#5
  · subst a0; simp
  by_cases a1 : j = 1#5
  · subst a1; simp
  by_cases a2 : j = 2#5
  · subst a2; simp
  simp [a30, a29, a8, a4, a3, a0, a1, a2]

theorem mprotectRunI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64} {av : BitVec 5 → BitVec 64} {r : BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} (hk : KernelOk k)
    (hS : ∀ b, SV (E b) (S b) 0x100d1cc#64 B (m b) (v b) (ps b) (O b))
    (hva : ∀ b (i : BitVec 5), i.toNat ≤ 2 → v b i = av i) (hr30 : ∀ b, v b 30 = r)
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x30 ≤ B.toNat)
    (hpw : ∀ i, i < 8 → ¬ Win B 0x10 (BitVec.ofNat 64 0x1010fa8 + BitVec.ofNat 64 i))
    (hW : ∀ b a, Win B 0x30 a → IsRw (m b) a)
    (hpg : ∀ b, (m b).read64 0x1010fa8#64 = 4096#64) (hpr : ∀ b, Q772.RwN (m b) 0x1010fa8#64 8)
    (hok : ∀ b (u : State), u.regs.read 0#5 = mpA av → u.regs.read 1#5 = mpL av →
      u.regs.read 2#5 = sxtwV (av 2#5) → u.regs.read 8#5 = 226#64 →
      Q772.Wrote (Win B 0x30) (m b) u.mem → u.os = O b → u.status = .Running →
      (execMprotect u).regs.read 0 = 0#64 ∧ (execMprotect u).status = .Running)
    (hD : ∀ a, Win B 0x30 a → ¬ (a - untaggedAddr (mpA av)).toNat < pageAlignUp (mpL av).toNat)
    (h : ∀ (T U : Bool → State) (M : Bool → Memory),
      (∀ b, Q772.Wrote (Win B 0x30) (m b) (U b).mem) →
      (∀ b, (U b).regs.read 0#5 = mpA av ∧ (U b).regs.read 1#5 = mpL av ∧
        (U b).regs.read 2#5 = sxtwV (av 2#5)) → (∀ b, (U b).os = O b) →
      (∀ b, k (U b) = execMprotect (U b)) →
      (∀ b, Q772.Wrote (Win B 0x30) (wrapSvcState (U b) (k (U b))).mem (M b)) →
      (∀ b, SV (E b) (T b) r B (M b) (mpRegsI (v b) av) none (k (U b)).os) → TR k s T Q) :
    TR k s S Q := by
  have h10 : 0x10 ≤ B.toNat := by omega
  have hAn : (B + 0xfffffffffffffff0#64).toNat = B.toNat - 0x10 :=
    toNat_subc B 0x10 h10 (by decide) (by decide)
  have hA8 : (B + 0xfffffffffffffff0#64 + 8#64).toNat = B.toNat - 0x10 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hAl : (B + 0xfffffffffffffff0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (B + 0xfffffffffffffff0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have hA20 : 0x20 ≤ (B + 0xfffffffffffffff0#64).toNat := by rw [hAn]; omega
  have sAB : ∀ a, Win (B + 0xfffffffffffffff0#64) 0x20 a → Win B 0x30 a :=
    fun a => win_mono (by rw [hAn]; omega) (by rw [hAn]; omega)
  have sBB : ∀ a, Win B 0x10 a → Win B 0x30 a := fun a => win_mono (Nat.le_refl _) (by omega)
  have nAB : ∀ a, Win B 0x10 a → ¬ Win (B + 0xfffffffffffffff0#64) 0x20 a := by
    intro a h1 h2; unfold Win at h1 h2; rw [hAn] at h2; omega
  have w0 : ∀ b, Q772.RwN (m b) (B + 0xfffffffffffffff0#64) 8 := fun b =>
    win_rw (o := 0) (fun a ha => hW b a (sBB a ha)) (by rw [hAn]; rfl) (by omega) h10
  have w8 : ∀ b, Q772.RwN (m b) (B + 0xfffffffffffffff0#64 + 8#64) 8 := fun b =>
    win_rw (o := 8) (fun a ha => hW b a (sBB a ha)) hA8 (by omega) h10
  have i0 : Q772.InSet (Win B 0x10) (B + 0xfffffffffffffff0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) h10
  have i8 : Q772.InSet (Win B 0x10) (B + 0xfffffffffffffff0#64 + 8#64) 8 :=
    win_set (o := 8) hA8 (by omega) h10
  -- stp x29, x30, [sp, #-0x10]!
  refine stStpPre hS hlt hal 0xc1cc 0xfffffffffffffff0#64 0x100d1d0#64 rfl w0 w8 (fun T1 h1 => ?_)
  have W1 : ∀ b, Q772.Wrote (Win B 0x10) (m b) (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)) := fun b =>
    Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b)) _ _ i8 (w8 b)
  -- adrp x4, 0x1010000
  refine stR_q837l h1 hlA 0xc1d0 (.adr true (.gpr 4#5) 0x3000#64) 0x100d1d4#64 4 (fun _ => 0x1010000#64) rfl
    (fun b => by
      rw [x_adrp _ _ _ rfl, (h1 b).pc,
        show (0x100d1d0#64 &&& 0xfffffffffffff000#64) + 0x3000#64 = 0x1010000#64 by decide]
      rfl) (fun T2 h2 => ?_)
  -- mov x3, x0
  refine stR_q837l h2 hlA 0xc1d4 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 0#5) .LSL 0) 0x100d1d8#64 3
    (fun _ => av 0#5) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T2 b).regs.read 0#5 = av 0#5 from ((h2 b).regs 0#5).trans (hva b 0#5 (by decide)), (h2 b).pc]
      rfl) (fun T3 h3 => ?_)
  -- mov x29, sp
  refine stR_q837l h3 hlA 0xc1d8 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100d1dc#64 29
    (fun _ => B + 0xfffffffffffffff0#64) rfl
    (fun b => by
      rw [Q812W2.x_movsp, show (T3 b).regs.write 29 (T3 b).sp =
        (T3 b).regs.write 29 (B + 0xfffffffffffffff0#64) by rw [(h3 b).sp], (h3 b).pc]
      rfl) (fun T4 h4 => ?_)
    (hi := fun e => by cases e)
  -- ldr x4, [x4, #0xfa8]
  have hpg1 : ∀ b, (T4 b).mem.read64 0x1010fa8#64 = 4096#64 := fun b => by
    rw [(h4 b).mem]
    exact (Q772.read64_congr_q837l (P := fun x => ¬ Win B 0x10 x) (fun x hx => (W1 b).rd x hx) _
      (fun i hi => hpw i hi)).trans (hpg b)
  have hal4 : ∀ b, checkAddrSPAligned (T4 b) (.Offset (.gpr 4#5) 0xfa8#64) = true := fun b => rfl
  have hea4 : ∀ b, evalAddrMode (T4 b) (.Offset (.gpr 4#5) 0xfa8#64) = (0x1010fa8#64, none) := fun b => by
    show ((T4 b).readReg64 (.gpr 4#5) + 0xfa8#64, none) = _
    rw [Q812Sv.readReg64_gpr _ _ (by decide), show (T4 b).regs.read 4#5 = 0x1010000#64 from (h4 b).regs 4#5]
    rfl
  have hr4 : ∀ b, (T4 b).mem.canRead 0x1010fa8#64 MemWidth.X64.bytes = true := fun b => by
    rw [(h4 b).mem]; exact Q772.canRead_rw ((W1 b).rwN (hpr b))
  refine stL h4 hlA 0xc1dc (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 4#5) 0xfa8#64)) 0x100d1e0#64
    (B + 0xfffffffffffffff0#64) (fun b => (T4 b).regs.write 4 4096#64)
    (fun b => upd (upd (upd (upd (v b) 4 0x1010000#64) 3 (av 0#5)) 29 (B + 0xfffffffffffffff0#64)) 4 4096#64)
    [.memRead 0x1010fa8#64 MemWidth.X64.bytes] rfl
    (fun b => by
      rw [Q772.exec_ldr (T4 b) .W64 .X64 4#5 _ 0x1010fa8#64 4096#64 rfl (hal4 b) (hea4 b) (hr4 b) (hpg1 b),
        (h4 b).sp, (h4 b).pc]
      rfl)
    (fun b j => by
      show ((T4 b).regs.write 4 4096#64).read j = _
      rw [rd_wr, (h4 b).regs]; rfl)
    (fun b => Q772.eff_ldr _ _ .W64 .X64 _ _ 0x1010fa8#64 (h4 b).dit (hal4 b) (by rw [hea4 b]) (hr4 b))
    (Q772.clean_read _ _) (fun T5 h5 => ?_)
  -- movz x8, #226
  refine stR_q837l h5 hlA 0xc1e0 (.moveWide .W64 .MOVZ (.gpr 8#5) 0xe2#16 0) 0x100d1e4#64 8
    (fun _ => 226#64) rfl
    (fun b => by rw [x_movz _ _ _ rfl, (h5 b).pc]; rfl) (fun T6 h6 => ?_)
  -- sxtw x2, w2
  refine stR_q837l h6 hlA 0xc1e4 (.bitfield .W64 .SBFM (.gpr 2#5) (.gpr 2#5) 0 31) 0x100d1e8#64 2
    (fun _ => sxtwV (av 2#5)) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T6 b).regs.read 2#5 = av 2#5 from ((h6 b).regs 2#5).trans (hva b 2#5 (by decide)), (h6 b).pc]
      rfl) (fun T7 h7 => ?_)
  -- sub x0, x4, #1
  refine stR_q837l h7 hlA 0xc1e8 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 4#5) 1#12 false) 0x100d1ec#64 0
    (fun _ => 0xfff#64) rfl
    (fun b => by
      rw [x_subi _ _ _ _ rfl rfl, show (T7 b).regs.read 4#5 = 4096#64 from (h7 b).regs 4#5, (h7 b).pc,
        show (4096#64 : BitVec 64) - BitVec.setWidth 64 1#12 = 0xfff#64 by decide]
      rfl) (fun T8 h8 => ?_)
  -- neg x4, x4
  refine stR_q837l h8 hlA 0xc1ec (.addSubShift .W64 .SUB (.gpr 4#5) .xzr (.gpr 4#5) .LSL 0) 0x100d1f0#64 4
    (fun _ => 0xfffffffffffff000#64) rfl
    (fun b => by
      rw [x_neg _ _ _ rfl rfl, show (T8 b).regs.read 4#5 = 4096#64 from (h8 b).regs 4#5, (h8 b).pc,
        show -(4096#64 : BitVec 64) = 0xfffffffffffff000#64 by decide]
      rfl) (fun T9 h9 => ?_)
  -- add x1, x0, x1
  refine stR_q837l h9 hlA 0xc1f0 (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) 0x100d1f4#64 1
    (fun _ => 0xfff#64 + av 1#5) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, show (T9 b).regs.read 0#5 = 0xfff#64 from (h9 b).regs 0#5,
        show (T9 b).regs.read 1#5 = av 1#5 from ((h9 b).regs 1#5).trans (hva b 1#5 (by decide)), (h9 b).pc]
      rfl) (fun T10 h10 => ?_)
  -- and x0, x3, x4
  refine stR_q837l h10 hlA 0xc1f4 (.logicalShift .W64 .AND (.gpr 0#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) 0x100d1f8#64 0
    (fun _ => av 0#5 &&& 0xfffffffffffff000#64) rfl
    (fun b => by
      rw [x_andr _ _ _ _ rfl rfl rfl, show (T10 b).regs.read 3#5 = av 0#5 from (h10 b).regs 3#5,
        show (T10 b).regs.read 4#5 = 0xfffffffffffff000#64 from (h10 b).regs 4#5, (h10 b).pc]
      rfl) (fun T11 h11 => ?_)
  -- add x3, x3, x1
  refine stR_q837l h11 hlA 0xc1f8 (.addSubShift .W64 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 1#5) .LSL 0) 0x100d1fc#64 3
    (fun _ => av 0#5 + (0xfff#64 + av 1#5)) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, show (T11 b).regs.read 3#5 = av 0#5 from (h11 b).regs 3#5,
        show (T11 b).regs.read 1#5 = 0xfff#64 + av 1#5 from (h11 b).regs 1#5, (h11 b).pc]
      rfl) (fun T12 h12 => ?_)
  -- and x1, x3, x4
  refine stR_q837l h12 hlA 0xc1fc (.logicalShift .W64 .AND (.gpr 1#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) 0x100d200#64 1
    (fun _ => (av 0#5 + (0xfff#64 + av 1#5)) &&& 0xfffffffffffff000#64) rfl
    (fun b => by
      rw [x_andr _ _ _ _ rfl rfl rfl, show (T12 b).regs.read 3#5 = av 0#5 + (0xfff#64 + av 1#5) from
        (h12 b).regs 3#5, show (T12 b).regs.read 4#5 = 0xfffffffffffff000#64 from (h12 b).regs 4#5,
        (h12 b).pc]
      rfl) (fun T13 h13 => ?_)
  -- sub x1, x1, x0
  refine stR_q837l h13 hlA 0xc200 (.addSubShift .W64 .SUB (.gpr 1#5) (.gpr 1#5) (.gpr 0#5) .LSL 0) 0x100d204#64 1
    (fun _ => mpL av) rfl
    (fun b => by
      rw [x_subr _ _ _ _ rfl rfl rfl, show (T13 b).regs.read 1#5 =
        (av 0#5 + (0xfff#64 + av 1#5)) &&& 0xfffffffffffff000#64 from (h13 b).regs 1#5,
        show (T13 b).regs.read 0#5 = av 0#5 &&& 0xfffffffffffff000#64 from (h13 b).regs 0#5, (h13 b).pc]
      rfl) (fun T14 h14 => ?_)
  -- the kernel's mprotect at the svc
  have W14 : ∀ b, Q772.Wrote (Win B 0x30) (m b) (T14 b).mem := fun b => by
    rw [(h14 b).mem]; exact (W1 b).mono_q837l sBB
  have e0 : ∀ b, (T14 b).regs.read 0#5 = mpA av := fun b => (h14 b).regs 0#5
  have e1 : ∀ b, (T14 b).regs.read 1#5 = mpL av := fun b => (h14 b).regs 1#5
  have e2 : ∀ b, (T14 b).regs.read 2#5 = sxtwV (av 2#5) := fun b => (h14 b).regs 2#5
  have e8 : ∀ b, (T14 b).regs.read 8#5 = 226#64 := fun b => (h14 b).regs 8#5
  have KM : ∀ b, k (T14 b) = execMprotect (T14 b) := fun b => k_mprotect hk _ (e8 b)
  have OK := fun b => hok b (T14 b) (e0 b) (e1 b) (e2 b) (e8 b) (W14 b) (h14 b).os (h14 b).status
  -- svc #0
  refine svKI3 h14 hlA 0xc204 0#64 rfl
    (fun b => rfl) (fun i hi => by rcases bv5_le2 i hi with rfl | rfl | rfl <;> rfl)
    (fun b => by rw [KM b]; exact mprotect_ret _ (OK b).2)
    (fun b => by rw [KM b]; exact (OK b).1)
    (fun b => by rw [KM b]; exact (OK b).2)
    (fun T15 hT15 h15 => ?_)
  -- the kernel's memory on the stack
  have CK : ∀ b a, Win B 0x30 a → (wrapSvcState (T14 b) (k (T14 b))).mem.cells a = (T14 b).mem.cells a :=
    fun b a ha => by
      rw [Q812Sv.wrap_cells]
      split
      · rfl
      · rw [KM b]; exact mprotect_cells_out _ a (by rw [e0, e1]; exact hD a ha)
  have WK : ∀ b a, Win B 0x30 a → IsRw (wrapSvcState (T14 b) (k (T14 b))).mem a := fun b a ha =>
    cells_isRw (CK b a ha) ((W14 b).isRw_q837l (hW b a ha))
  -- bl __syscall_ret
  refine stR_q837l h15 hlA 0xc208 (.bl 0xffffffffffffdff4#64) 0x100b1fc#64 30 (fun _ => 0x100d20c#64) rfl
    (fun b => by rw [x_bl, (h15 b).pc]; rfl) (fun T16 h16 => ?_)
  refine sysretRun (r := 0x100d20c#64) (x := 0#64) h16 hlA hAl hA20 (fun b a ha => WK b a (sAB a ha))
    (fun b => rfl) (fun b => rfl) (by decide) (fun T17 M17 W17 h17 => ?_)
  have R17 : ∀ b a, Win B 0x10 a → (M17 b).read8 a = (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read8 a := fun b a ha => by
    rw [(W17 b).rd a (nAB a ha), cells_read8 (CK b a (sBB a ha)), (h14 b).mem]
  have rd : ∀ b (x : BitVec 64), Q772.InSet (Win B 0x10) x 8 → (M17 b).read64 x =
      (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read64 x := fun b x hx =>
    Q772.read64_congr_q837l (P := Win B 0x10) (fun a ha => R17 b a ha) x hx
  have F := fun b => rd_frame3 (m b) (B + 0xfffffffffffffff0#64) (v b 29) (v b 30) 0#64 (by rw [hAn]; omega)
  have F0 : ∀ b, (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read64 (B + 0xfffffffffffffff0#64) = v b 29 := fun b => by
    rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  have F8 : ∀ b, (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read64 (B + 0xfffffffffffffff0#64 + 8#64) = v b 30 :=
    fun b => Q772.read64_write64_same _ _ _
  have WM : ∀ b a, Win B 0x30 a → IsRw (M17 b) a := fun b a ha => (W17 b).isRw_q837l (WK b a ha)
  have rw8 : ∀ b x, Q772.InSet (Win B 0x10) x 8 → Q772.RwN (M17 b) x 8 :=
    fun b x hx i hi => WM b _ (sBB _ (hx i hi))
  -- ldp x29, x30, [sp], #0x10
  refine stLdpPost h17 hlA hAl 0xc20c 0x10#64 0x100d210#64 rfl
    (fun b => rw8 b _ i0) (fun b => rw8 b _ i8) (fun T18 h18 => ?_)
  have hSP : B + 0xfffffffffffffff0#64 + 0x10#64 = B := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero B
  have H18 := fun b => (h18 b).cast_q837l rfl hSP rfl
    (mp_restoreI (v b) av _ _ _ ((rd b _ i0).trans (F0 b)) ((rd b _ i8).trans (F8 b)))
  -- ret
  refine stJ_q837l H18 hlt 0xc210 (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H18 b).regs, show mpRegsI (v b) av 30 = r from hr30 b])
    (fun T19 h19 => h T19 T14 M17 W14 (fun b => ⟨e0 b, e1 b, e2 b⟩) (fun b => (h14 b).os) KM
      (fun b => (W17 b).mono_q837l sAB) (fun b => (h19 b).weak))


end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Y
/-!
# q812 `__malloc_alloc_meta` (Brief R): a successful `mprotect(P, 4096, PROT_READ|PROT_WRITE)`

`mprotect_ok`: on a page-aligned, all-`protNone` page below `2^48` with `4096` bytes of budget,
`execMprotect` sets the page read-write, charges `4096`, and returns `0`.
Projections of `setPermNonFrozen` (`spnf_perm`, `spnf_vm`, `spnf_rd`), `wrote_spnf`, and the
wrapped memory (`wrap_mp`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem untag_lt' {a : BitVec 64} (h : a.toNat < 2 ^ 48) : untaggedAddr a = a := by
  unfold untaggedAddr
  have h55 : a.getLsbD 55 = false := by
    rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (by omega)
  rw [h55]
  simp only [Bool.false_eq_true, if_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem countPerm_none {m : Memory} {p : Option Perm → Bool} :
    ∀ {n : Nat} {a : BitVec 64}, (∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = false) →
      m.countPerm p a n = 0
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold Mem.countPerm
    rw [show p (m.perm a) = false by simpa using h 0 (by omega)]
    rw [countPerm_none (fun i hi => ?_)]
    · rfl
    have := h (i + 1) (by omega)
    rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem allPerm_of' {m : Memory} {p : Option Perm → Bool} :
    ∀ (n : Nat) (addr : BitVec 64), (∀ i < n, p (m.perm (addr + BitVec.ofNat 64 i)) = true) →
      m.allPerm p addr n = true
  | 0, _, _ => by simp [Mem.allPerm]
  | n + 1, addr, h => by
    simp only [Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of' n _ fun i hi => ?_⟩
    have := h (i + 1) (by omega)
    rw [BitVec.add_assoc, BitVec.ofNat_add, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      BitVec.add_comm (BitVec.ofNat 64 1)] at *
    simpa [BitVec.ofNat_add, Nat.add_comm] using this

theorem mprotect_ok (u : State) {P : BitVec 64} (h0 : u.regs.read 0#5 = P)
    (h1 : u.regs.read 1#5 = 4096#64) (h2 : u.regs.read 2#5 = 3#64) (hal : P.toNat % 4096 = 0)
    (hhi : P.toNat + 4096 ≤ 2 ^ 48)
    (hpn : ∀ i, i < 4096 → u.mem.perm (P + BitVec.ofNat 64 i) = some Perm.protNone)
    (hph : 4096 ≤ u.physMemAvail) :
    execMprotect u = (((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC := by
  have r0 : u.readReg64 Reg.x0 = P := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h0
  have r1 : u.readReg64 Reg.x1 = 4096#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h1
  have r2 : u.readReg64 Reg.x2 = 3#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h2
  have hu : untaggedAddr P = P := untag_lt' (by omega)
  have hfz : u.mem.allPerm (fun p => !p.frozen) P 4096 = true :=
    allPerm_of' 4096 P (fun i hi => by rw [hpn i hi]; rfl)
  have hmp : u.mem.allPerm (·.mapped) P 4096 = true :=
    allPerm_of' 4096 P (fun i hi => by rw [hpn i hi]; rfl)
  have hcr : u.mem.countRw P 4096 = 0 :=
    countPerm_none (fun i hi => by rw [hpn i hi]; rfl)
  have hP1 : P.toNat % PAGE_SIZE = 0 := hal
  have hP2 : P.toNat + 4096 < 2 ^ 64 := by omega
  have hph' : 4096 ≤ u.os.physMemAvail := hph
  unfold execMprotect
  simp only [r0, r1, r2, hu, show pageAlignUp (4096#64 : BitVec 64).toNat = 4096 from rfl, hfz, hmp,
    hcr, hP1]
  simp [MMAP_PROT_NONE, MMAP_PROT_RW, MMAP_PROT_RX, hP2, hhi, hph, hph', CpuState.physMemAvail, PAGE_SIZE]

theorem spnf_cells_neg {m : Memory} {P : BitVec 64} {n : Nat} {q : Perm} {a : BitVec 64}
    (h : ¬ (decide ((a - P).toNat < n) && (m.perm a).mapped && !(m.perm a).frozen) = true) :
    (m.setPermNonFrozen P n q).cells a = m.cells a := by
  unfold Mem.setPermNonFrozen; dsimp only; rw [if_neg h]

theorem wrote_spnf {A : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote A m m') (P : BitVec 64)
    (n : Nat) (q : Perm) : Q772.Wrote A (m.setPermNonFrozen P n q) (m'.setPermNonFrozen P n q) :=
  ⟨fun x => by rw [spnf_perm_q837l, spnf_perm_q837l, W.perm], fun x => by rw [spnf_vm_q837l, spnf_vm_q837l, W.vm],
    fun x hx => by rw [spnf_rd_q837l, spnf_rd_q837l, W.rd x hx]⟩

theorem wrap_mp (u : State) {P : BitVec 64} (n : Nat) (r : State)
    (hr : r.mem = u.mem.setPermNonFrozen P n Perm.rw) :
    (wrapSvcState u r).mem = u.mem.setPermNonFrozen P n Perm.rw := by
  show Mem.mk (fun a => if (u.mem.perm a).frozen then u.mem.cells a else r.mem.cells a) = _
  rw [hr]
  unfold Mem.setPermNonFrozen
  congr 1; funext a
  by_cases hf : (u.mem.perm a).frozen = true
  · simp [hf]
  · simp [hf]

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Z
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `avail_meta_areas` branch to `0x100bdcc`

`rRun`: from `0x100bc10` with `ctx.avail_meta_area_count = W ≠ 0` and `ctx.avail_meta_areas = P`
(page-aligned, all `protNone`): the two pair stores of `x21`–`x24` (`rM1`), the page-size load,
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` (`mprotectRunI`, `mprotect_ok`), on to `0x100bdcc` with
`x21 = P`, the memory `rM1` with the page read-write, and `4096` bytes charged (`mpOs`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_tstP (u : State) {P : BitVec 64} (h21 : u.regs.read 21#5 = P)
    (h0 : u.regs.read 0#5 = 0xfff#64) (hP : P &&& 0xfff#64 = 0#64) :
    ConditionHolds .NE
      (execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) u).pstate = false ∧
    execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) u
      = { u with pstate := (execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0)
          u).pstate, pc := u.pc + 4#64 } := by
  constructor
  · simp [execLogicalShift, h21, h0, hP]
  · simp [execLogicalShift]

theorem x_csincNE (u : State) (h : ConditionHolds .NE u.pstate = false) :
    execInstPure (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) u
      = { u with regs := u.regs.write 0 1#64, pc := u.pc + 4#64 } := by
  simp only [ConditionHolds] at h
  simp [execCondSelect, h]

theorem page_and {P : BitVec 64} (h : P.toNat % 4096 = 0) : P &&& 0xfffffffffffff000#64 = P := by
  apply BitVec.eq_of_toNat_eq; rw [Q812C.toNat_page]; omega

theorem page_low {P : BitVec 64} (h : P.toNat % 4096 = 0) : P &&& 0xfff#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp; omega

theorem rAv_A {P : BitVec 64} (h : P.toNat % 4096 = 0) : mpA (rAv P) = P := by
  unfold mpA rAv; simp only [if_true]; exact page_and h

theorem rAv_L {P : BitVec 64} (h : P.toNat % 4096 = 0) (hhi : P.toNat + 4096 ≤ 2 ^ 48) :
    mpL (rAv P) = 4096#64 := by
  unfold mpL
  rw [show rAv P 0#5 = P by simp [rAv], show rAv P 1#5 = 4096#64 by simp [rAv], page_and h]
  apply BitVec.eq_of_toNat_eq
  have e1 : (P + (0xfff#64 + 4096#64)).toNat = P.toNat + 0x1fff := by
    rw [show (0xfff#64 : BitVec 64) + 4096#64 = BitVec.ofNat 64 0x1fff by rfl,
      toNat_add_ofNat_q837l _ _ (by omega)]
  have e2 : ((P + (0xfff#64 + 4096#64)) &&& 0xfffffffffffff000#64).toNat = P.toNat + 4096 := by
    rw [Q812C.toNat_page, e1]; omega
  rw [BitVec.toNat_sub, e2]
  simp; omega

theorem rAv_2 (P : BitVec 64) : sxtwV (rAv P 2#5) = 3#64 := by
  simp only [rAv, show (2#5 : BitVec 5) ≠ 0#5 by decide, show (2#5 : BitVec 5) ≠ 1#5 by decide, if_false]
  unfold sxtwV; decide

theorem os_mp (u : State) {P : BitVec 64} :
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).os = mpOs u.os := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail, mpOs, CpuState.physMemAvail]

theorem mem_mp (u : State) {P : BitVec 64} :
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).mem =
      u.mem.setPermNonFrozen P 4096 Perm.rw := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail]

theorem reg0_mp (u : State) {P : BitVec 64} :
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).regs.read 0 = 0#64 ∧
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).status = u.status := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail, rd_wr]

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZA
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `avail_meta_areas` branch

`isRw_of_lazy`, `bytes_tr` (bytes kept through equal permissions, metadata and contents),
`pg_bytes` (the page-size word `libc.page_size = 4096` from `readLe`), `rM1_rd` and `rM1_wrote`
(the two pair stores of `x21`–`x24`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem bytes_tr {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (hP : ∀ x, IsRw m x → m'.perm x = m.perm x) (hV : ∀ x, m'.vmMeta x = m.vmMeta x)
    (hR : ∀ i, i < bs.length → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i))
    (h : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨Q772.isRw_congr_q837l ⟨hP _ (h i hi).1, hV _⟩ (h i hi).1, (hR i hi).trans (h i hi).2⟩

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZC
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch

`nimg_page`: a page-aligned unmapped range misses the image (every image page has a mapped byte).
`mz_*`: the memory of a `PROT_NONE` anonymous mapping over unmapped bytes. `wrap_eq`: the wrapped
`svc` memory when frozen cells are kept. `mpTail`: `0x100bdc8` (`cbnz w0`) through
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` to `0x100bdcc`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The wrapped `svc` memory is the raw one when the raw call keeps every frozen cell. -/
theorem wrap_eq (u r : State) (h : ∀ a, (u.mem.perm a).frozen = true → r.mem.cells a = u.mem.cells a) :
    (wrapSvcState u r).mem = r.mem := by
  show Mem.mk (fun a => if (u.mem.perm a).frozen then u.mem.cells a else r.mem.cells a) = _
  cases hm : r.mem with
  | mk f =>
    congr 1; funext a
    by_cases hf : (u.mem.perm a).frozen = true
    · rw [if_pos hf, ← h a hf, hm]
    · rw [if_neg hf]

section
variable {s : Bool → State}

/-- `0x100bdc8` (`cbnz w0` with `w0 = 1`) through the `mprotect` of the page `P = x21` to
`0x100bdcc`. -/
theorem mpTail {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B P : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} (hk : KernelOk k)
    (hS : ∀ b, SV (s b) (S b) 0x100bdc8#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x30 ≤ B.toNat)
    (h0 : ∀ b, v b 0#5 = 1#64) (h24 : ∀ b, v b 24#5 = 4096#64) (h21 : ∀ b, v b 21#5 = P)
    (hW : ∀ b a, Win B 0x30 a → IsRw (m b) a)
    (hpw : ∀ i, i < 8 → ¬ Win B 0x10 (BitVec.ofNat 64 0x1010fa8 + BitVec.ofNat 64 i))
    (hpg : ∀ b, U64At (m b) 0x1010fa8#64 4096#64)
    (hPal : P.toNat % 4096 = 0) (hPhi : P.toNat + 4096 ≤ 2 ^ 48)
    (hpn : ∀ b i, i < 4096 → (m b).perm (P + BitVec.ofNat 64 i) = some Perm.protNone)
    (hph : ∀ b, 4096 ≤ (O b).physMemAvail)
    (hD : ∀ a, Win B 0x30 a → ¬ InRange P 4096 a)
    (H : ∀ (T : Bool → State) (Mt : Bool → Memory) (v' : Bool → BitVec 5 → BitVec 64),
      (∀ b, Q772.Wrote (Win B 0x30) ((m b).setPermNonFrozen P 4096 Perm.rw) (Mt b)) →
      (∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 8#5 →
        j ≠ 30#5 → v' b j = v b j) →
      (∀ b, SV (s b) (T b) 0x100bdcc#64 B (Mt b) (v' b) none (mpOs (O b))) → TR k s T Q) :
    TR k s S Q := by
  -- cbnz w0, 0x100bd50
  refine stJ_q837l hS hlt 0xadc8 (.cbz .W32 true (.gpr 0#5) 0xffffffffffffff88#64) 0x100bd50#64 rfl
    (fun b => by simp [(hS b).regs, (hS b).pc, h0 b]) (fun T hT' => ?_)
  -- mov x1, x24
  refine stR_q837l hT' hlt 0xad50 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 24#5) .LSL 0) 0x100bd54#64 1
    (fun _ => 4096#64) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T b).regs.read 24#5 = 4096#64 by
        rw [(hT' b).regs]; exact h24 b, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- mov x0, x21
  refine stR_q837l hT hlt 0xad54 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0) 0x100bd58#64 0
    (fun _ => P) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T b).regs.read 21#5 = P by
        rw [(hT b).regs]; simp [h21 b], (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- mov w2, #3
  refine stR_q837l hT' hlt 0xad58 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0003#16 0) 0x100bd5c#64 2
    (fun _ => 3#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- bl mprotect
  refine stR_q837l hT hlt 0xad5c (.bl 0x1470#64) 0x100d1cc#64 30 (fun _ => 0x100bd60#64) rfl
    (fun b => by rw [x_bl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  refine mprotectRunI (av := rAv P) (r := 0x100bd60#64) hk hT'
    (fun b i hi => by rcases bv5_le2 i hi with rfl | rfl | rfl <;> simp [rAv])
    (fun b => by simp) hlt hal hB hpw hW (fun b => (Q812C.u64_read (hpg b)).1)
    (fun b => u64_rwN_q837l (hpg b))
    (fun b u e0 e1 e2 e8 Wu Ou Su => by
      rw [mprotect_ok u (P := P) (e0.trans (rAv_A hPal)) (e1.trans (rAv_L hPal hPhi))
        (e2.trans (rAv_2 P)) hPal hPhi (fun i hi => by rw [Wu.perm]; exact hpn b i hi)
        (by show 4096 ≤ u.os.physMemAvail; rw [Ou]; exact hph b)]
      exact ⟨(reg0_mp u).1, (reg0_mp u).2.trans Su⟩)
    (fun a ha hl => by
      rw [rAv_A hPal, untag_lt' (by omega), rAv_L hPal hPhi,
        show pageAlignUp (4096#64 : BitVec 64).toNat = 4096 from rfl, BitVec.toNat_sub] at hl
      refine hD a ha ?_
      unfold InRange
      have := a.isLt
      omega)
    (fun T U M WU RU OU KM WM hT => ?_)
  have KE : ∀ b, k (U b) = ((((U b).setMem ((U b).mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      ((U b).physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC := fun b => by
    obtain ⟨e0, e1, e2⟩ := RU b
    rw [KM b, mprotect_ok (U b) (P := P) (e0.trans (rAv_A hPal)) (e1.trans (rAv_L hPal hPhi))
      (e2.trans (rAv_2 P)) hPal hPhi (fun i hi => by rw [(WU b).perm]; exact hpn b i hi)
      (by show 4096 ≤ (U b).os.physMemAvail; rw [OU b]; exact hph b)]
  have Mm : ∀ b, (wrapSvcState (U b) (k (U b))).mem = (U b).mem.setPermNonFrozen P 4096 Perm.rw :=
    fun b => wrap_mp (U b) 4096 _ (by rw [KE b]; exact mem_mp _)
  have Os : ∀ b, (k (U b)).os = mpOs (O b) := fun b => by rw [KE b, os_mp, OU b]
  have Wt : ∀ b, Q772.Wrote (Win B 0x30) ((m b).setPermNonFrozen P 4096 Perm.rw) (M b) :=
    fun b => (wrote_spnf (WU b) P 4096 Perm.rw).trans_q837l (by rw [← Mm b]; exact WM b)
  have hT2 : ∀ b, SV (s b) (T b) 0x100bd60#64 B (M b) (mpRegsI _ (rAv P)) none (mpOs (O b)) :=
    fun b => Os b ▸ hT b
  -- cbz w0, 0x100bdcc
  refine stJ_q837l hT2 hlt 0xad60 (.cbz .W32 false (.gpr 0#5) 0x6c#64) 0x100bdcc#64 rfl
    (fun b => by simp [(hT2 b).regs, (hT2 b).pc, mpRegsI]) (fun T' hT3 => ?_)
  refine H T' M _ Wt (fun b j j0 j1 j2 j3 j4 j8 j30 => ?_) hT3
  simp [mpRegsI, j0, j1, j2, j3, j4, j8, j30]

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZD
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `mmap` branch, `0x100bc70` to `0x100bdcc`

`mRun`: `mmap(0, 4096 << (shift + 1), PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)` through the
wrapper (`mmapRunI`), the failure check (not taken), `ctx.avail_meta_area_count = (2 << shift) - 1`,
`ctx.meta_alloc_shift = shift + 1`, `ctx.avail_meta_areas = x + 4096`, then `mpTail` (the
`mprotect` of the page `x + 4096`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_movn4' (u : State) :
    execInstPure (.moveWide .W32 .MOVN (.gpr 4#5) 0x0000#16 0) u
      = { u with regs := u.regs.write 4#5 0xffffffff#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem x_lslv (u : State) :
    execInstPure (.dataProc2 .W64 .LSLV (.gpr 22#5) (.gpr 22#5) (.gpr 1#5)) u
      = { u with regs := u.regs.write 22#5 (shift64 (u.regs.read 22#5) ShiftType.LSL
            (BitVec.toNat (u.regs.read 1#5))), pc := u.pc + 4#64 } := by
  simp only [execInstPure, execDataProc2, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC]
  rfl

theorem x_madd (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr m) .xzr) u
      = { u with regs := u.regs.write d (u.regs.read n * u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execDataProc3, hd, hn, hm]

theorem x_lsr12' (u : State) :
    execInstPure (.bitfield .W64 .UBFM (.gpr 22#5) (.gpr 24#5) 12 63) u =
      { u with regs := u.regs.write 22#5 (u.regs.read 24#5 >>> 12), pc := u.pc + 4#64 } := by
  simp
  rw [if_pos (by decide)]

theorem x_cmn1' (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 false) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 1#64 false).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]

theorem c_eq_cmn1' (x : BitVec 64) (h : x ≠ 0xffffffffffffffff#64) :
    ConditionHolds .EQ (AddWithCarry64 x 1#64 false).2 = false := by
  have e : (AddWithCarry64 x 1#64 false).2.z = ((AddWithCarry64 x 1#64 false).1 == 0#64) := rfl
  simp only [ConditionHolds, e, Q812W2.addWC_add]
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h'; apply h; bv_omega

theorem x_bcEqN (u : State) (off : BitVec 64) (h : u.pstate.z = false) :
    execInstPure (.bCond .EQ off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, h, CpuState.advancePC]

theorem pg_toNat {i : Nat} (hi : i < 8) : (0x1010fa8#64 + BitVec.ofNat 64 i).toNat = 0x1010fa8 + i := by
  rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; rfl

theorem ctxW_toNat {a : BitVec 64} (h : CtxW a) : 0x1011240 ≤ a.toNat ∧ a.toNat < 0x1011268 := by
  unfold CtxW InRange at h
  have e1 : (mallocCtxAddr + 0x28#64 : BitVec 64).toNat = 0x1011240 := rfl
  have e2 : (mallocCtxAddr + 0x48#64 : BitVec 64).toNat = 0x1011260 := rfl
  rw [e1, e2] at h; omega

theorem lsl_val {sh N : Nat} (hN : N = 2 ^ (sh + 1)) (hs : sh < 64) :
    shift64 2#64 ShiftType.LSL (BitVec.toNat (BitVec.ofNat 64 sh)) = BitVec.ofNat 64 N := by
  have e1 : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
    rw [BitVec.toNat_ofNat]; omega
  show (2#64 : BitVec 64) <<< ((BitVec.ofNat 64 sh).toNat % 64) = _
  rw [e1, hN]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 < 2 ^ 64 by decide), show 2 ^ (sh + 1) = 2 * 2 ^ sh by
      rw [Nat.pow_succ, Nat.mul_comm]]

theorem mul_val {N : Nat} (h : 4096 * N < 2 ^ 64) :
    (4096#64 : BitVec 64) * BitVec.ofNat 64 N = BitVec.ofNat 64 (4096 * N) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem sub1_val {N : Nat} (h1 : 1 ≤ N) (h : N < 2 ^ 64) :
    BitVec.ofNat 64 N - BitVec.setWidth 64 (1#12) = BitVec.ofNat 64 (N - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem add1_val {sh : Nat} (h : sh + 1 < 2 ^ 64) :
    BitVec.ofNat 64 sh + BitVec.setWidth 64 (1#12) = BitVec.ofNat 64 (sh + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem pau_4096 (N : Nat) : pageAlignUp (4096 * N) = 4096 * N := by
  unfold pageAlignUp PAGE_SIZE; omega

theorem bv5_le5 (i : BitVec 5) (h : i.toNat ≤ 5) :
    i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 := by
  have h : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 := by
    omega
  rcases h with h | h | h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))))

/-! ## Memory of the mapping -/

theorem mz_keep {m : Memory} {x a : BitVec 64} {n : Nat}
    (hv : ∀ a, (a - x).toNat < n → m.perm a = none) (ha : m.perm a ≠ none) :
    (mzM m x n).perm a = m.perm a ∧ (mzM m x n).vmMeta a = m.vmMeta a ∧
      (mzM m x n).read8 a = m.read8 a :=
  mz_out_q837l (fun h => ha (hv a h))

theorem mz_isRw {m : Memory} {x a : BitVec 64} {n : Nat}
    (hv : ∀ a, (a - x).toNat < n → m.perm a = none) (h : IsRw m a) : IsRw (mzM m x n) a := by
  have hn : m.perm a ≠ none := by rw [h.1]; simp
  obtain ⟨e1, e2, -⟩ := mz_keep hv hn
  exact Q772.isRw_congr_q837l ⟨e1, e2⟩ h

theorem mz_bytes {m : Memory} {x a : BitVec 64} {n : Nat} {bs : List (BitVec 8)}
    (hv : ∀ a, (a - x).toNat < n → m.perm a = none) (h : BytesAt m a bs) :
    BytesAt (mzM m x n) a bs := fun i hi => by
  have hn : m.perm (a + BitVec.ofNat 64 i) ≠ none := by rw [(h i hi).1.1]; simp
  obtain ⟨e1, e2, e3⟩ := mz_keep hv hn
  exact ⟨Q772.isRw_congr_q837l ⟨e1, e2⟩ (h i hi).1, e3.trans (h i hi).2⟩

theorem wrote_mz {A : BitVec 64 → Prop} {m m' : Memory} {x : BitVec 64} {n : Nat}
    (hv : ∀ a, (a - x).toNat < n → m.perm a = none) (W : Q772.Wrote A m m') :
    Q772.Wrote A (mzM m x n) (mzM m' x n) := by
  have hv' : ∀ a, (a - x).toNat < n → m'.perm a = none := fun a h => by rw [W.perm]; exact hv a h
  refine ⟨fun a => ?_, fun a => ?_, fun a ha => ?_⟩
  · by_cases h : (a - x).toNat < n
    · rw [mz_perm_in_q837l (hv' a h) h, mz_perm_in_q837l (hv a h) h]
    · rw [(mz_out_q837l h).1, (mz_out_q837l h).1, W.perm]
  · by_cases h : (a - x).toNat < n
    · rw [mz_vm_in_q837l (hv' a h) h, mz_vm_in_q837l (hv a h) h]
    · rw [(mz_out_q837l h).2.1, (mz_out_q837l h).2.1, W.vm]
  · by_cases h : (a - x).toNat < n
    · rw [mz_rd_in_q837l (hv' a h) h, mz_rd_in_q837l (hv a h) h]
    · rw [(mz_out_q837l h).2.2, (mz_out_q837l h).2.2, W.rd a ha]

theorem mmap_none_mem (u : State) (x : BitVec 64) (n : Nat) :
    (execMmapAt u x n MMAP_PROT_NONE).mem = mzM u.mem x n := by
  unfold execMmapAt mzM; rw [if_pos (beq_self_eq_true _)]; rfl

theorem mmap_none_os (u : State) (x : BitVec 64) (n : Nat) :
    (execMmapAt u x n MMAP_PROT_NONE).os = u.os := by
  unfold execMmapAt; rw [if_pos (beq_self_eq_true _)]; rfl

theorem wrap_mz (u : State) {x : BitVec 64} {n : Nat}
    (hv : ∀ a, (a - x).toNat < n → u.mem.perm a = none) :
    (wrapSvcState u (execMmapAt u x n MMAP_PROT_NONE)).mem = mzM u.mem x n := by
  rw [wrap_eq u _ (fun a hf => ?_), mmap_none_mem]
  rw [mmap_none_mem]
  have hn : ¬ (a - x).toNat < n := fun h => by rw [hv a h] at hf; cases hf
  unfold mzM
  rw [spnf_cells_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h' => hn h'.1.1),
    mz_cells_out_q837l hn]

theorem spnf_rw_keep (m : Memory) (P : BitVec 64) (n : Nat) {y : BitVec 64} (h : IsRw m y) :
    (m.setPermNonFrozen P n Perm.rw).perm y = m.perm y := by
  rw [spnf_perm_q837l]; split
  · exact h.1.symm
  · rfl

theorem bytes_spnf {m : Memory} {P a : BitVec 64} {n : Nat} {bs : List (BitVec 8)}
    (h : BytesAt m a bs) : BytesAt (m.setPermNonFrozen P n Perm.rw) a bs :=
  bytes_tr (fun y hy => spnf_rw_keep m P n hy) (fun y => spnf_vm_q837l _ _ _ _ _)
    (fun i _ => spnf_rd_q837l _ _ _ _ _) h

theorem ctxW_set (o : Nat) (h : (0x28 ≤ o ∧ o + 8 ≤ 0x38) ∨ o = 0x48) :
    Q772.InSet CtxW (mallocCtxAddr + BitVec.ofNat 64 o) 8 := fun i hi => by
  unfold CtxW InRange
  have e1 : (mallocCtxAddr + 0x28#64 : BitVec 64).toNat = 0x1011240 := rfl
  have e2 : (mallocCtxAddr + 0x48#64 : BitVec 64).toNat = 0x1011260 := rfl
  rw [ctxB_q837l o i (by omega), e1, e2]; omega

section
variable {s : Bool → State}

theorem mRun_q837l_oai {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {sh N : Nat} (hk : KernelOk k)
    (hS : ∀ b, SV (s b) (S b) 0x100bc70#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x40 ≤ B.toNat)
    (hW : ∀ b a, Win B 0x40 a → IsRw (m b) a) (hWi : ∀ a, Win B 0x40 a → ¬ InImage a)
    (h20 : ∀ b, v b 20#5 = 0x1011000#64) (h24 : ∀ b, v b 24#5 = 4096#64)
    (c28 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x28#64) 8)
    (c30 : ∀ b, U64At (m b) (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 sh))
    (c48 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x48#64) 8)
    (hpg : ∀ b, U64At (m b) 0x1010fa8#64 4096#64)
    (hN : N = 2 ^ (sh + 1)) (hs : sh < 64) (hN48 : 4096 * N < 2 ^ 48)
    (hgap : ∃ base, ValidMmapAddr (m false) base (4096 * N))
    (hpe : ∀ a, (m false).perm a = (m true).perm a) (hve : ∀ a, (m false).vmMeta a = (m true).vmMeta a)
    (hpo : (O false).physMemAvail = (O true).physMemAvail)
    (hph : ∀ b, 4096 ≤ (O b).physMemAvail)
    (H : ∀ (T : Bool → State) (Mt : Bool → Memory) (x : BitVec 64)
        (v' : Bool → BitVec 5 → BitVec 64),
      ValidMmapAddr (m false) x (4096 * N) →
      (∀ b, Q772.Wrote (fun a => Win B 0x40 a ∨ CtxW a)
        ((mzM (m b) x (4096 * N)).setPermNonFrozen (x + 4096#64) 4096 Perm.rw) (Mt b)) →
      (∀ b, U64At (Mt b) (mallocCtxAddr + 0x28#64) (BitVec.ofNat 64 (N - 1))) →
      (∀ b, U64At (Mt b) (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 (sh + 1))) →
      (∀ b, U64At (Mt b) (mallocCtxAddr + 0x48#64) (x + 4096#64)) →
      (∀ b (j : BitVec 5), 25 ≤ j.toNat → j ≠ 30#5 → v' b j = v b j) →
      (∀ b, v' b 20#5 = 0x1011000#64) → (∀ b, v' b 21#5 = x + 4096#64) →
      (∀ b, SV (s b) (T b) 0x100bdcc#64 B (Mt b) (v' b) none (mpOs (O b))) → TR k s T Q) :
    TR k s S Q := by
  have hN2 : 2 ≤ N := by
    rw [hN, Nat.pow_succ]; have := Nat.one_le_two_pow (n := sh); omega
  have hgapb : ∀ b, ∃ base, ValidMmapAddr (m b) base (4096 * N) := fun b => by
    obtain ⟨base, hb⟩ := hgap
    cases b
    · exact ⟨base, hb⟩
    · exact ⟨base, valid_congr_q837l (fun a => (hpe a).symm) hb⟩
  -- add x23, x20, #0x218
  refine stR_q837l hS hlt 0xac70 (.addSubImm .W64 .ADD (.gpr 23#5) (.gpr 20#5) 0x218#12 false) 0x100bc74#64
    23 (fun _ => mallocCtxAddr) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, h20 b, (hS b).pc,
        show (0x1011000#64 : BitVec 64) + BitVec.setWidth 64 0x218#12 = mallocCtxAddr by decide]
      rfl) (fun T hT => ?_)
  -- mov x22, #2
  refine stR_q837l hT hlt 0xac74 (.moveWide .W64 .MOVZ (.gpr 22#5) 0x0002#16 0) 0x100bc78#64 22
    (fun _ => 2#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- mov x5, #0
  refine stR_q837l hT' hlt 0xac78 (.moveWide .W64 .MOVZ (.gpr 5#5) 0x0000#16 0) 0x100bc7c#64 5
    (fun _ => 0#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- mov w4, #-1
  refine stR_q837l hT hlt 0xac7c (.moveWide .W32 .MOVN (.gpr 4#5) 0x0000#16 0) 0x100bc80#64 4
    (fun _ => 0xffffffff#64) rfl (fun b => by rw [x_movn4', (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- mov w3, #0x22
  refine stR_q837l hT' hlt 0xac80 (.moveWide .W32 .MOVZ (.gpr 3#5) 0x0022#16 0) 0x100bc84#64 3
    (fun _ => 0x22#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- mov w2, #0
  refine stR_q837l hT hlt 0xac84 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0000#16 0) 0x100bc88#64 2
    (fun _ => 0#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- ldr x1, [x23, #0x30]
  refine sLd hT' hlt 0xac88 .W64 .X64 1 (.Offset (.gpr 23#5) 0x30#64) (mallocCtxAddr + 0x30#64)
    (fun _ => BitVec.ofNat 64 sh) rfl (fun b => by simp [(hT' b).regs, Q812CI.mmRegsI])
    (fun b => (Q812C.u64_read (c30 b)).2) (fun b => by simp [(Q812C.u64_read (c30 b)).1])
    (fun T hT => ?_)
  clear hT'
  -- mov x0, #0
  refine stR_q837l hT hlt 0xac8c (.moveWide .W64 .MOVZ (.gpr 0#5) 0x0000#16 0) 0x100bc90#64 0
    (fun _ => 0#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- lsl x22, x22, x1
  refine stR_q837l hT' hlt 0xac90 (.dataProc2 .W64 .LSLV (.gpr 22#5) (.gpr 22#5) (.gpr 1#5)) 0x100bc94#64 22
    (fun _ => BitVec.ofNat 64 N) rfl
    (fun b => by
      rw [x_lslv, show (T b).regs.read 22#5 = 2#64 by simp [(hT' b).regs, Q812CI.mmRegsI],
        show (T b).regs.read 1#5 = BitVec.ofNat 64 sh by simp [(hT' b).regs, Q812CI.mmRegsI], lsl_val hN hs,
        (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- mul x1, x24, x22
  refine stR_q837l hT hlt 0xac94 (.dataProc3 .W64 .MADD (.gpr 1#5) (.gpr 24#5) (.gpr 22#5) .xzr) 0x100bc98#64 1
    (fun _ => BitVec.ofNat 64 (4096 * N)) rfl
    (fun b => by
      rw [x_madd _ _ _ _ rfl rfl rfl, show (T b).regs.read 24#5 = 4096#64 by simp [(hT b).regs, h24 b],
        show (T b).regs.read 22#5 = BitVec.ofNat 64 N by simp [(hT b).regs, Q812CI.mmRegsI], mul_val (by omega),
        (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- bl mmap
  refine stR_q837l hT' hlt 0xac98 (.bl 0x147c#64) 0x100d114#64 30 (fun _ => 0x100bc9c#64) rfl
    (fun b => by rw [x_bl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  have e1 : (mAv N 1#5).toNat = 4096 * N := by
    simp only [mAv, if_true, BitVec.toNat_ofNat]; omega
  have e2 : sxtwV (zx (mAv N 2#5)) = MMAP_PROT_NONE := by
    simp only [mAv, show (2#5 : BitVec 5) ≠ 1#5 by decide, show (2#5 : BitVec 5) ≠ 3#5 by decide,
      show (2#5 : BitVec 5) ≠ 4#5 by decide, if_false]; decide
  refine Q812CI.mmapRunI (av := mAv N) (r := 0x100bc9c#64) hk hT hlt hal hB hW
    (fun b i hi => by
      rcases bv5_le5 i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mAv])
    (fun b => by simp) (by simp [mAv]) (by rw [e1]; omega) (by rw [e1]; omega)
    (by simp [mAv]; decide) (Or.inr e2) (Or.inl (by simp [mAv]; rfl))
    (fun b => by rw [e1, pau_4096]; exact hgapb b)
    (fun h => absurd (e2.symm.trans h) (by decide)) hpe hve hpo
    (fun T U M x WU RU OU VK WM hT' => ?_)
  clear hT
  rw [e1, pau_4096, e2] at VK
  have hvU : ∀ b a, (a - x).toNat < 4096 * N → (U b).mem.perm a = none := fun b a h =>
    valid_none_q837l (VK b).1 h
  have hvm : ∀ b a, (a - x).toNat < 4096 * N → (m b).perm a = none := fun b a h => by
    rw [← (WU b).perm]; exact hvU b a h
  have hx0 : ValidMmapAddr (m false) x (4096 * N) :=
    valid_congr_q837l (fun a => ((WU false).perm a).symm) (VK false).1
  obtain ⟨-, -, hxlo, hxal, hxhi, -⟩ := hx0
  unfold MMAP_MIN_ADDR at hxlo; unfold USER_VA_LIMIT at hxhi; unfold PAGE_SIZE at hxal
  have Mm : ∀ b, (wrapSvcState (U b) (k (U b))).mem = mzM (U b).mem x (4096 * N) := fun b => by
    rw [(VK b).2]; exact wrap_mz (U b) (hvU b)
  have Os : ∀ b, (k (U b)).os = O b := fun b => by rw [(VK b).2, mmap_none_os, OU b]
  have WMb : ∀ b, Q772.Wrote (Win B 0x40) (mzM (m b) x (4096 * N)) (M b) := fun b =>
    (wrote_mz (hvm b) (WU b)).trans_q837l (by rw [← Mm b]; exact WM b)
  have hT : ∀ b, SV (s b) (T b) 0x100bc9c#64 B (M b) (Q812CI.mmRegsI _ (mAv N) x) none (O b) :=
    fun b => Os b ▸ hT' b
  clear hT'
  -- the context words in `M b`
  have nW : ∀ (c0 : Nat), c0 + 8 ≤ 0x3a0 → ∀ i, i < 8 →
      ¬ Win B 0x40 (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun c0 hc i hi hw =>
    hWi _ hw (ctxB_img_q837l c0 i (by omega))
  have M30 : ∀ b, U64At (M b) (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 sh) := fun b =>
    bytesAt_wrote (WMb b) (fun i hi => nW 0x30 (by omega) i (by rw [len_leBytes64_q837l] at hi; exact hi))
      (mz_bytes (hvm b) (c30 b))
  have M28 : ∀ b, Q772.RwN (M b) (mallocCtxAddr + 0x28#64) 8 := fun b i hi =>
    (WMb b).isRw_q837l (mz_isRw (hvm b) (c28 b i hi))
  have M48 : ∀ b, Q772.RwN (M b) (mallocCtxAddr + 0x48#64) 8 := fun b i hi =>
    (WMb b).isRw_q837l (mz_isRw (hvm b) (c48 b i hi))
  have xne : x ≠ 0xffffffffffffffff#64 := fun h => by
    have e := congrArg BitVec.toNat h; simp at e; omega
  -- cmn x0, #1
  refine stF hT hlt 0xac9c (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 0x001#12 false) 0x100bca0#64
    (fun _ => (AddWithCarry64 x 1#64 false).2) rfl
    (fun b => by rw [x_cmn1', (hT b).regs, (hT b).pc]; simp [Q812CI.mmRegsI])
    (fun T hT' => ?_) (hi := fun e => by cases e)
  clear hT
  -- b.eq (not taken)
  refine stJ_q837l hT' hlt 0xaca0 (.bCond .EQ 0xd4#64) 0x100bca4#64 rfl
    (fun b => by rw [x_bcEqN _ _ (by rw [(hT' b).fl _ rfl]; exact c_eq_cmn1' x xne), (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  -- sub x1, x22, #1
  refine stR_q837l hT hlt 0xaca4 (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 22#5) 1#12 false) 0x100bca8#64 1
    (fun _ => BitVec.ofNat 64 (N - 1)) rfl
    (fun b => by
      rw [x_subi _ _ _ _ rfl rfl, show (T b).regs.read 22#5 = BitVec.ofNat 64 N by
        simp [(hT b).regs, Q812CI.mmRegsI], sub1_val (by omega) (by omega), (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  -- lsr x22, x24, #12
  refine stR_q837l hT' hlt 0xaca8 (.bitfield .W64 .UBFM (.gpr 22#5) (.gpr 24#5) 12 63) 0x100bcac#64 22
    (fun _ => 1#64) rfl
    (fun b => by
      rw [x_lsr12', show (T b).regs.read 24#5 = 4096#64 by simp [(hT' b).regs, Q812CI.mmRegsI, h24 b],
        (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- ldr x2, [x23, #0x30]
  refine sLd hT hlt 0xacac .W64 .X64 2 (.Offset (.gpr 23#5) 0x30#64) (mallocCtxAddr + 0x30#64)
    (fun _ => BitVec.ofNat 64 sh) rfl (fun b => by simp [(hT b).regs, Q812CI.mmRegsI])
    (fun b => (Q812C.u64_read (M30 b)).2) (fun b => by simp [(Q812C.u64_read (M30 b)).1])
    (fun T hT' => ?_)
  clear hT
  -- add x21, x0, x24
  refine stR_q837l hT' hlt 0xacb0 (.addSubShift .W64 .ADD (.gpr 21#5) (.gpr 0#5) (.gpr 24#5) .LSL 0)
    0x100bcb4#64 21 (fun _ => x + 4096#64) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, show (T b).regs.read 0#5 = x by simp [(hT' b).regs, Q812CI.mmRegsI],
        show (T b).regs.read 24#5 = 4096#64 by simp [(hT' b).regs, Q812CI.mmRegsI, h24 b], (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  -- sub x0, x24, #1
  refine stR_q837l hT hlt 0xacb4 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 24#5) 1#12 false) 0x100bcb8#64 0
    (fun _ => 0xfff#64) rfl
    (fun b => by
      rw [x_subi _ _ _ _ rfl rfl, show (T b).regs.read 24#5 = 4096#64 by
        simp [(hT b).regs, Q812CI.mmRegsI, h24 b],
        (hT b).pc, show (4096#64 : BitVec 64) - BitVec.setWidth 64 1#12 = 0xfff#64 by decide]
      rfl) (fun T hT' => ?_)
  clear hT
  -- mul x22, x1, x22
  refine stR_q837l hT' hlt 0xacb8 (.dataProc3 .W64 .MADD (.gpr 22#5) (.gpr 1#5) (.gpr 22#5) .xzr) 0x100bcbc#64
    22 (fun _ => BitVec.ofNat 64 (N - 1)) rfl
    (fun b => by
      rw [x_madd _ _ _ _ rfl rfl rfl, show (T b).regs.read 1#5 = BitVec.ofNat 64 (N - 1) by
        simp [(hT' b).regs, Q812CI.mmRegsI], show (T b).regs.read 22#5 = 1#64 by simp [(hT' b).regs, Q812CI.mmRegsI],
        BitVec.mul_one, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  have hPal : (x + 4096#64).toNat % 4096 = 0 := by
    rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega
  -- tst x21, x0
  have hX := fun b => x_tstP (T b) (P := x + 4096#64) (by simp [(hT b).regs, Q812CI.mmRegsI])
    (by simp [(hT b).regs, Q812CI.mmRegsI]) (page_low hPal)
  refine stF hT hlt 0xacbc (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) 0x100bcc0#64
    (fun b => (execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) (T b)).pstate)
    rfl (fun b => by rw [(hX b).2, (hT b).pc]; rfl) (fun T' hT' => ?_) (hi := fun e => by cases e)
  -- add x1, x2, #1
  refine stR_q837l hT' hlt 0xacc0 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 2#5) 1#12 false) 0x100bcc4#64 1
    (fun _ => BitVec.ofNat 64 (sh + 1)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, show (T' b).regs.read 2#5 = BitVec.ofNat 64 sh by
        simp [(hT' b).regs, Q812CI.mmRegsI], add1_val (by omega), (hT' b).pc]; rfl) (fun T2 hT2 => ?_)
  -- cset w0, eq
  refine stR_q837l hT2 hlt 0xacc4 (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) 0x100bcc8#64 0
    (fun _ => 1#64) rfl
    (fun b => by
      rw [x_csincNE _ (by rw [(hT2 b).fl _ rfl]; exact (hX b).1), (hT2 b).pc]; rfl)
    (fun T3 hT3 => ?_)
  clear hT hT' hT2
  -- stp x22, x1, [x23, #0x28]
  have e30 : (mallocCtxAddr + 0x28#64 + 8#64 : BitVec 64) = mallocCtxAddr + 0x30#64 := by
    rw [BitVec.add_assoc]; rfl
  refine sStpG hT3 hlt 0xacc8 (.gpr 22#5) (.gpr 1#5) (.Offset (.gpr 23#5) 0x28#64)
    (mallocCtxAddr + 0x28#64) (fun _ => BitVec.ofNat 64 (N - 1)) (fun _ => BitVec.ofNat 64 (sh + 1)) rfl
    (fun b => by simp [(hT3 b).regs, Q812CI.mmRegsI]) M28
    (fun b => by rw [e30]; exact u64_rwN_q837l (M30 b))
    (fun b => by simp [(hT3 b).regs, Q812CI.mmRegsI]) (fun b => by simp [(hT3 b).regs, Q812CI.mmRegsI]) (fun T4 hT4 => ?_)
  clear hT3
  have q48 : ∀ b, Q772.RwN (((M b).write64 (mallocCtxAddr + 0x28#64) (BitVec.ofNat 64 (N - 1))).write64
      (mallocCtxAddr + 0x28#64 + 8#64) (BitVec.ofNat 64 (sh + 1))) (mallocCtxAddr + 0x48#64) 8 :=
    fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (M48 b))
  -- str x21, [x23, #0x48]
  refine sSt_q837l hT4 hlt 0xaccc .X64 (.gpr 21#5) (.Offset (.gpr 23#5) 0x48#64) (mallocCtxAddr + 0x48#64)
    (fun _ => x + 4096#64) rfl (fun b => by simp [(hT4 b).regs, Q812CI.mmRegsI]) q48
    (fun b => by simp [(hT4 b).regs, Q812CI.mmRegsI])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT4 b).code (q48 b))
    (fun T5 hT5 => ?_)
  clear hT4
  -- b 0x100bdc8
  refine stJ_q837l hT5 hlt 0xacd0 (.b 0xf8#64) 0x100bdc8#64 rfl
    (fun b => by rw [x_b_q837l, (hT5 b).pc]; rfl) (fun T6 hT6 => ?_)
  clear hT5
  -- the memory before the `mprotect`
  have hT7 := fun b => (hT6 b).cast_q837l (m' := mM3 (M b) N sh x) rfl rfl rfl (fun _ => rfl)
  clear hT6
  have W3 : ∀ b, Q772.Wrote CtxW (M b) (mM3 (M b) N sh x) := fun b => by
    unfold mM3; simp only [Mem.writeSized]
    refine ((Q772.Wrote.w64_q837l _ (ctxW_set 0x28 (by omega)) (M28 b)).trans_q837l
      (Q772.Wrote.w64_q837l _ ?_ (Q772.rwN_write64_q837l _ _ ?_))).trans_q837l
      (Q772.Wrote.w64_q837l _ (ctxW_set 0x48 (by omega)) (q48 b))
    · rw [e30]; exact ctxW_set 0x30 (by omega)
    · rw [e30]; exact u64_rwN_q837l (M30 b)
  have WA : ∀ b, Q772.Wrote (fun a => Win B 0x40 a ∨ CtxW a) (mzM (m b) x (4096 * N)) (mM3 (M b) N sh x) :=
    fun b => ((WMb b).mono_q837l (fun a h => Or.inl h)).trans_q837l ((W3 b).mono_q837l (fun a h => Or.inr h))
  have U28 : ∀ b, U64At (mM3 (M b) N sh x) (mallocCtxAddr + 0x28#64) (BitVec.ofNat 64 (N - 1)) := fun b => by
    unfold mM3; simp only [Mem.writeSized]
    refine u64_wa _ (q48 b) (ctx_of8 (c0 := 0x48) (by omega))
      (cc_ap (c1 := 0x28) (c2 := 0x48) (by omega) (by omega) (by omega)) ?_
    refine u64_wa _ (by rw [e30]; exact Q772.rwN_write64_q837l _ _ (u64_rwN_q837l (M30 b)))
      (by rw [e30]; exact ctx_of8 (c0 := 0x30) (by omega)) (by
        rw [e30]; exact cc_ap (c1 := 0x28) (c2 := 0x30) (by omega) (by omega) (by omega)) ?_
    exact u64_w64_q837l (M28 b)
  have U30 : ∀ b, U64At (mM3 (M b) N sh x) (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 (sh + 1)) := fun b => by
    unfold mM3; simp only [Mem.writeSized]
    refine u64_wa _ (q48 b) (ctx_of8 (c0 := 0x48) (by omega))
      (cc_ap (c1 := 0x30) (c2 := 0x48) (by omega) (by omega) (by omega)) ?_
    rw [← e30]
    exact u64_w64_q837l (by rw [e30]; exact Q772.rwN_write64_q837l _ _ (u64_rwN_q837l (M30 b)))
  have U48 : ∀ b, U64At (mM3 (M b) N sh x) (mallocCtxAddr + 0x48#64) (x + 4096#64) := fun b => by
    unfold mM3; simp only [Mem.writeSized]; exact u64_w64_q837l (q48 b)
  have hpn : ∀ b i, i < 4096 → (mM3 (M b) N sh x).perm (x + 4096#64 + BitVec.ofNat 64 i) = some Perm.protNone :=
    fun b i hi => by
      have hin : ((x + 4096#64 + BitVec.ofNat 64 i) - x).toNat < 4096 * N := by
        rw [add_ofNat_add_q837l, show (x + BitVec.ofNat 64 (4096 + i) - x) = BitVec.ofNat 64 (4096 + i) by
          bv_omega]
        simp; omega
      rw [(WA b).perm]; exact mz_perm_in_q837l (hvm b _ hin) hin
  have pgI : ∀ i, i < 8 → InImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have hpg3 : ∀ b, U64At (mM3 (M b) N sh x) 0x1010fa8#64 4096#64 := fun b =>
    bytesAt_wrote (WA b) (fun i hi h => h.elim (fun hw => hWi _ hw (pgI i (by
        rw [len_leBytes64_q837l] at hi; exact hi))) (fun hc => by
      have := ctxW_toNat hc; rw [len_leBytes64_q837l] at hi; rw [pg_toNat hi] at this; omega))
      (mz_bytes (hvm b) (hpg b))
  refine mpTail (P := x + 4096#64) hk hT7 hlt hal (by omega) (fun b => by simp [Q812CI.mmRegsI])
    (fun b => by simp [Q812CI.mmRegsI, h24 b]) (fun b => by simp [Q812CI.mmRegsI])
    (fun b a ha => (WA b).isRw_q837l (mz_isRw (hvm b) (hW b a (win_mono (Nat.le_refl _) (by omega) ha))))
    (fun i hi hw => hWi _ (win_mono (Nat.le_refl _) (by omega) hw) (pgI i hi)) hpg3 hPal
    (by rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega) hpn hph
    (fun a ha hr => by
      have hrw := hW false a (win_mono (Nat.le_refl _) (by omega) ha)
      have hin : (a - x).toNat < 4096 * N := by
        unfold InRange at hr; rw [toNat_add_ofNat_q837l _ _ (by omega)] at hr
        rw [BitVec.toNat_sub]; omega
      have h1 := hrw.1; rw [hvm false a hin] at h1; cases h1)
    (fun T Mt v' Wt hv hT => ?_)
  refine H T Mt x v' ⟨by omega, by unfold PAGE_SIZE; omega, by unfold MMAP_MIN_ADDR; omega, by
      unfold PAGE_SIZE; omega, by unfold USER_VA_LIMIT; omega, ?_⟩
    (fun b => (wrote_spnf (WA b) _ _ _).trans_q837l (Wt b |>.mono_q837l
      (fun a h => Or.inl (win_mono (Nat.le_refl _) (by omega) h))))
    (fun b => bytesAt_wrote (Wt b) (fun i hi hw => nW 0x28 (by omega) i
      (by rw [len_leBytes64_q837l] at hi; exact hi) (win_mono (Nat.le_refl _) (by omega) hw))
      (bytes_spnf (U28 b)))
    (fun b => bytesAt_wrote (Wt b) (fun i hi hw => nW 0x30 (by omega) i
      (by rw [len_leBytes64_q837l] at hi; exact hi) (win_mono (Nat.le_refl _) (by omega) hw))
      (bytes_spnf (U30 b)))
    (fun b => bytesAt_wrote (Wt b) (fun i hi hw => nW 0x48 (by omega) i
      (by rw [len_leBytes64_q837l] at hi; exact hi) (win_mono (Nat.le_refl _) (by omega) hw))
      (bytes_spnf (U48 b)))
    (fun b j h25 h30 => ?_) (fun b => ?_) (fun b => ?_) hT
  · exact (valid_congr_q837l (fun a => ((WU false).perm a).symm) (VK false).1).2.2.2.2.2
  · have hne : ∀ c : BitVec 5, c.toNat < 25 → j ≠ c := fun c hc e => by subst e; omega
    rw [hv b j (hne 0#5 (by decide)) (hne 1#5 (by decide)) (hne 2#5 (by decide)) (hne 3#5 (by decide))
      (hne 4#5 (by decide)) (hne 8#5 (by decide)) h30]
    simp [Q812CI.mmRegsI, hne 0#5 (by decide), hne 1#5 (by decide), hne 2#5 (by decide),
      hne 3#5 (by decide), hne 4#5 (by decide), hne 5#5 (by decide), hne 8#5 (by decide),
      hne 21#5 (by decide), hne 22#5 (by decide), hne 23#5 (by decide), h30]
  · rw [hv b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [Q812CI.mmRegsI, h20 b]
  · rw [hv b 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [Q812CI.mmRegsI]

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.mRun_q837l_oai := @Q812AM3.mRun_q837l_oai
