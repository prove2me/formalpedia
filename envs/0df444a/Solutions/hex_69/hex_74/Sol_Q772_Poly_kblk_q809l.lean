-- Prove2me | solution 1 for Q772.Poly.kblk_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:55.644272+00:00
-- url     : https://prove2.me/submissions/ec119f28-401e-4a7e-b112-d156fdf3bd24

import Std.Tactic.BVDecide
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l

section
-- module Solutions.Q809L.Q772.PolySem
attribute [-simp] _root_.Q772.Poly.setPs_m _root_.Q772.Poly.setPs_ps _root_.Q772.Poly.setPs_r _root_.Q772.Poly.setPs_sp _root_.Q772.Poly.setPs_v _root_.Q772.Poly.setR_ps _root_.Q772.Poly.setSp_m _root_.Q772.Poly.setSp_r _root_.Q772.Poly.setSp_sp _root_.Q772.Poly.setSp_v
/-!
# q772 Poly1305: straight-line runs of register instructions

`sem i V` is what the semantics itself does to the registers, `sp` and flags for a register
instruction `i`; `kblk` runs a whole list of them in one step.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem exec_pure (i : Instr) (h : isPure i = true) (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure i (mk E V pc) = mk E (sem i V) (pc + 4#64) ∧ (sem i V).m = V.m := by
  cases i <;> simp only [isPure, Bool.false_eq_true] at h
  case addSubImm w op rd rn imm sh => cases w <;> cases op <;> exact ⟨rfl, rfl⟩
  case addSubShift w op rd rn rm sh a => cases w <;> cases op <;> exact ⟨rfl, rfl⟩
  case addSubExt w op rd rn rm ext a => cases w <;> cases op <;> exact ⟨rfl, rfl⟩
  case addSubCarry w op rd rn rm => cases w <;> cases op <;> exact ⟨rfl, rfl⟩
  case logicalImm w op rd rn mask => cases w <;> cases op <;> exact ⟨rfl, rfl⟩
  case logicalShift w op rd rn rm sh a => cases w <;> cases op <;> exact ⟨rfl, rfl⟩
  case moveWide w op rd imm hw => cases w <;> cases op <;> exact ⟨rfl, rfl⟩
  case bitfield w op rd rn r s => cases w <;> cases op <;> exact ⟨rfl, rfl⟩
  case condSelect w op rd rn rm c => cases w <;> exact ⟨rfl, rfl⟩
  case dataProc3 w op rd rn rm ra => cases w <;> cases op <;> exact ⟨rfl, rfl⟩

theorem sem_sp (i : Instr) (h : isPure i = true) (V : Vw) : (sem i V).sp = V.sp := by
  cases i <;> simp only [isPure, Bool.false_eq_true, decide_eq_true_eq] at h
  case addSubImm w op rd rn imm sh =>
    cases rd <;> simp only [ne_eq, not_true_eq_false] at h <;>
      simp only [sem, ofState, mk, execInstPure, execAddSubImm, CpuState.writeReg64,
        CpuState.writeReg, CpuState.advancePC] <;> (repeat' split) <;> rfl
  case addSubShift w op rd rn rm sh a =>
    cases rd <;> simp only [ne_eq, not_true_eq_false] at h <;>
      simp only [sem, ofState, mk, execInstPure, execAddSubShift, CpuState.writeReg64,
        CpuState.writeReg, CpuState.advancePC] <;> (repeat' split) <;> rfl
  case addSubExt w op rd rn rm ext a =>
    cases rd <;> simp only [ne_eq, not_true_eq_false] at h <;>
      simp only [sem, ofState, mk, execInstPure, execAddSubExt, CpuState.writeReg64,
        CpuState.writeReg, CpuState.advancePC] <;> (repeat' split) <;> rfl
  case addSubCarry w op rd rn rm =>
    cases rd <;> simp only [ne_eq, not_true_eq_false] at h <;>
      simp only [sem, ofState, mk, execInstPure, execAddSubCarry, CpuState.writeReg64,
        CpuState.writeReg, CpuState.advancePC] <;> (repeat' split) <;> rfl
  case logicalImm w op rd rn mask =>
    cases rd <;> simp only [ne_eq, not_true_eq_false] at h <;>
      simp only [sem, ofState, mk, execInstPure, execLogicalImm, CpuState.writeReg64,
        CpuState.writeReg, CpuState.advancePC] <;> (repeat' split) <;> rfl
  case logicalShift w op rd rn rm sh a =>
    cases rd <;> simp only [ne_eq, not_true_eq_false] at h <;>
      simp only [sem, ofState, mk, execInstPure, execLogicalShift, CpuState.writeReg64,
        CpuState.writeReg, CpuState.advancePC] <;> (repeat' split) <;> rfl
  case moveWide w op rd imm hw =>
    cases rd <;> simp only [ne_eq, not_true_eq_false] at h <;>
      simp only [sem, ofState, mk, execInstPure, execMoveWide, CpuState.writeReg64,
        CpuState.writeReg, CpuState.advancePC] <;> (repeat' split) <;> rfl
  case bitfield w op rd rn r s =>
    cases rd <;> simp only [ne_eq, not_true_eq_false] at h <;>
      simp only [sem, ofState, mk, execInstPure, execBitfield, CpuState.writeReg64,
        CpuState.writeReg, CpuState.advancePC] <;> (repeat' split) <;> rfl
  case condSelect w op rd rn rm c =>
    cases rd <;> simp only [ne_eq, not_true_eq_false] at h <;>
      simp only [sem, ofState, mk, execInstPure, execCondSelect, CpuState.writeReg64,
        CpuState.writeReg, CpuState.advancePC] <;> (repeat' split) <;> rfl
  case dataProc3 w op rd rn rm ra =>
    cases rd <;> simp only [ne_eq, not_true_eq_false] at h <;>
      simp only [sem, ofState, mk, execInstPure, execDataProc3, CpuState.writeReg64,
        CpuState.writeReg, CpuState.advancePC] <;> (repeat' split) <;> rfl

theorem pure_cov (i : Instr) (h : isPure i = true) :
    isDitCovered i = true ∧ (∀ s s' : State, instEffectsBase s s' i = []) ∧
      i ≠ .system false 0#16 := by
  cases i <;> simp only [isPure, Bool.false_eq_true] at h <;>
    exact ⟨rfl, fun _ _ => rfl, by simp⟩

/-- Run the register instructions `is`, which sit at offsets `o, o + 4, …`. -/
theorem kblk_q809l_oai {E : Bool → State} (hR : Run E s₀) :
    ∀ (is : List Instr), is.all isPure = true → ∀ (o : Nat) (V : Bool → Vw)
      (pc pc' : BitVec 64),
    (List.range is.length).map (fun n => decode (word (o + 4 * n))) = is.map some →
    (∀ b, Code (V b).m) →
    (∀ n, n < is.length → ∀ b, pc + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30) →
    pc = BitVec.ofNat 64 (0x1001000 + o) → o + 4 * is.length ≤ 0xe000 ∧ (o + 4 * is.length ≤ 0x704 ∨ 0x197c ≤ o) → o % 4 = 0 →
    pc' = pc + BitVec.ofNat 64 (4 * is.length) →
    Reach k s₀ (fun b => mk (E b) (blk is (V b)) pc') Q →
    Reach k s₀ (fun b => mk (E b) (V b) pc) Q := by
  intro is
  induction is with
  | nil =>
    intro _ o V pc pc' _ _ _ _ _ _ hpc' h
    rw [show pc' = pc by rw [hpc']; exact BitVec.add_zero _] at h
    exact h
  | cons i is ih =>
    intro hp o V pc pc' hd hc hra ha ho h4 hpc' h
    rw [List.all_cons, Bool.and_eq_true] at hp
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons.injEq] at hd
    obtain ⟨hd0, hd⟩ := hd
    obtain ⟨c1, c2, c3⟩ := pure_cov i hp.1
    simp only [List.length_cons] at ho hpc' hra
    refine kpure_q809l hR (fun b => sem i (V b)) pc (pc + 4#64) o i (by simpa using hd0) hc
      (fun b => by simpa using hra 0 (by omega) b)
      (fun b => (exec_pure i hp.1 (E b) (V b) pc).1) ?_ ha (by omega) h4 c3 c1 c2
      (fun b hb => by rw [sem_sp i hp.1]; exact hb)
    refine ih hp.2 (o + 4) _ (pc + 4#64) pc' ?_ ?_ ?_ ?_ (by omega) (by omega) ?_ h
    · rw [← hd]
      refine List.map_congr_left fun n _ => ?_
      show decode (word (o + 4 + 4 * n)) = decode (word (o + 4 * (n + 1)))
      rw [show o + 4 + 4 * n = o + 4 * (n + 1) by omega]
    · intro b
      rw [(exec_pure i hp.1 default (V b) 0#64).2]
      exact hc b
    · intro n hn b
      rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
        ← BitVec.ofNat_add, show 4 + 4 * n = 4 * (n + 1) by omega]
      exact hra (n + 1) (by omega) b
    · rw [ha, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
      rfl
    · rw [hpc', BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
        ← BitVec.ofNat_add, show 4 + 4 * is.length = 4 * (is.length + 1) by omega]

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.kblk_q809l_oai := @Q772.Poly.kblk_q809l_oai
