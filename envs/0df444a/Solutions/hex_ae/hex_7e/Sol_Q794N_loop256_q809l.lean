-- Prove2me | solution 1 for Q794N.loop256_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:57.175787+00:00
-- url     : https://prove2.me/submissions/b5ccae0c-7021-4b1b-a8fe-f6bac7601693

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_e4.hex_0d.Thm_Q772_Poly_cmpf_c_q809l
import Theorems.hex_10.hex_e8.Thm_Q772_Poly_code_wrote_q809l
import Theorems.hex_a0.hex_5a.Thm_Q772_Poly_ex_bcond_q809l
import Theorems.hex_08.hex_9f.Thm_Q772_Poly_ex_cmpi_q809l
import Theorems.hex_8a.hex_50.Thm_Q772_Poly_ex_ret_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
import Theorems.hex_5a.hex_aa.Thm_Q772_Reach_done_q809l
import Theorems.hex_ea.hex_e7.Thm_Q772_Wrote_refl_q809l
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l
import Theorems.hex_b0.hex_1a.Thm_Q772_Wrote_w64_q809l
import Theorems.hex_90.hex_97.Thm_Q772_canWrite_rw_q809l
import Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
import Theorems.hex_69.hex_bd.Thm_Q772_clean_read_q809l
import Theorems.hex_26.hex_ec.Thm_Q772_clean_write2_q809l
import Theorems.hex_b0.hex_2d.Thm_Q772_clean_write_q809l
import Theorems.hex_c7.hex_a8.Thm_Q772_code_write64_q809l
import Theorems.hex_a8.hex_07.Thm_Q772_ext_read64_q809l
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_fd.hex_70.Thm_Q772_read8_write64_in_q809l
import Theorems.hex_13.hex_00.Thm_Q772_read8_write64_off_q809l
import Theorems.hex_3b.hex_fa.Thm_Q772_rwN_write64_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l
import Theorems.hex_2a.hex_29.Thm_Q783_ChN_Cx_frw_q809l
import Theorems.hex_12.hex_9b.Thm_Q783_ChN_canRead_rwN_q809l
import Theorems.hex_cc.hex_d5.Thm_Q783_ChN_enc_len_q809l
import Theorems.hex_99.hex_34.Thm_Q783_ChN_ex_addsp_q809l
import Theorems.hex_c8.hex_76.Thm_Q783_ChN_tail_q809l
import Theorems.hex_04.hex_c4.Thm_Q794N_RaOutN_at_q809l
import Theorems.hex_1a.hex_a1.Thm_Q794N_RaOutN_seg_q809l
import Theorems.hex_9c.hex_76.Thm_Q794N_dec_mi_q809l
import Theorems.hex_e7.hex_61.Thm_Q794N_exb_q809l
import Theorems.hex_4d.hex_6a.Thm_Q794N_foldl_mi_q809l
import Theorems.hex_25.hex_91.Thm_Q794N_kmi_q809l
import Theorems.hex_bb.hex_10.Thm_Q794N_shv_r_q809l

section
-- module Solutions.Q809L.Q772.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) := by
  have e : a.toNat = 0x1001000 + o := by rw [ha, BitVec.toNat_ofNat]; omega
  have key : ∀ j, j < 4 → m.perm (a + BitVec.ofNat 64 j) = some ⟨true, false, true⟩ ∧
      m.read8 (a + BitVec.ofNat 64 j) = scriptElfAt (o + j) := by
    intro j hj
    have := hc (o + j) (by omega)
    have e' : a + BitVec.ofNat 64 j = 0x1001000#64 + BitVec.ofNat 64 (o + j) := by
      rw [ha, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e']; exact this
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 (by omega)
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [e0, Nat.add_zero] at k0
  have a1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have a2 : a + 1#64 + 1#64 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have a3 : a + BitVec.ofNat 64 2 + 1#64 = a + BitVec.ofNat 64 3 := by rw [BitVec.add_assoc]; rfl
  have hexec : m.canExec a 4 = true := by
    unfold Mem.canExec
    simp only [Mem.allPerm, a2, a3]
    rw [a1, k0.1, k1.1, k2.1, k3.1]
    rfl
  have hread : m.read32 a = word o := by
    unfold Mem.read32 word
    simp only []
    rw [e0]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k0.2, k1.2, k2.2, k3.2]
  unfold CpuProgram.fetchMem
  rw [e, if_neg (by omega), hexec, hread]
  rfl

end Q772
end

section
-- module Solutions.Q809L.Q772.Mem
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

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

end Q772
end

section
-- module Solutions.Q809L.Q772.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem not_inMain_of (o : Nat) (pcv : BitVec 64) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) : ¬ InMain pcv := by
  subst ha
  unfold InMain
  rw [BitVec.toNat_ofNat]
  omega

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  intro hS
  obtain ⟨tr, S', hr, hcl, hq⟩ := h (fun b => hspf b (hS b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho.1 h4, hdec]
  refine ⟨(.pc pcv :: eff) ++ tr, S', fun b => ?_, ?_, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    have ncs : ¬ CallStop (s₀ b) (S b) := by
      rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
      · rw [hpc b] at h1; exact hra b h1
      · rw [(hg b).2.1] at h1; cases h1
      · rw [(hg b).2.1] at h1; cases h1
    refine ⟨.step ncs hstep (hr b).1, .step ?_ hstep (hr b).2⟩
    rintro (h1 | h1 | h1)
    · exact ncs h1
    · exact absurd (hS b) (Nat.not_le.mpr h1)
    · rw [hpc b] at h1; exact not_inMain_of o pcv ha ho h1
  · intro e he'
    rw [List.cons_append, List.mem_cons, List.mem_append] at he'
    rcases he' with rfl | h | h
    · rfl
    · exact hc e h
    · exact hcl e h

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

end Q772
end

section
-- module Solutions.Q809L.Q772.Leaf
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem canRead1 {m : Memory} {a : BitVec 64} (h : IsReadable m a) : m.canRead a 1 = true := by
  obtain ⟨⟨p, hp, hr⟩, hm⟩ := h
  unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
  rw [hp]
  simp [Mem.allPerm, Mem.allMetaReadable, hr, hm]

/-! ## What a leaf call keeps -/

end Q772
end

section
-- module Solutions.Q809L.Q772.Alu
/-!
# q772: straight-line 32-bit ALU blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem rotR_eq (x : BitVec 32) (n : Nat) (h : 0 < n) (h' : n < 32) :
    x.rotateRight n = x.rotateLeft (32 - n) := by
  rw [BitVec.rotateRight_def, BitVec.rotateLeft_def]
  have e1 : n % 32 = n := Nat.mod_eq_of_lt h'
  have e2 : (32 - n) % 32 = 32 - n := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, show 32 - (32 - n) = n by omega, BitVec.or_comm]

theorem extr_ror (x : BitVec 32) (n : Nat) (h : 0 < n) (h' : n < 32) :
    ((x ++ x) >>> n).truncate 32 = x.rotateRight n := by
  rw [BitVec.rotateRight_def, show n % 32 = n from Nat.mod_eq_of_lt h']
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases hn : n + i < 32
  · simp [hn, show i < 32 - n by omega]
  · simp [hn, show ¬ i < 32 - n by omega, BitVec.getLsbD_of_ge x (n + i) (by omega),
      show n + i - 32 = i - (32 - n) by omega]

theorem rd32 (s : State) (j : BitVec 5) (h : (j == 31#5) = false) :
    s.readReg .W32 (.gpr j) = (view s.regs j).zeroExtend 64 := by
  simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h, view]

theorem tr_zx (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := v.isLt; omega

theorem wok_inv (i : Instr) (h : wok i = true) :
    (∃ d n m : BitVec 5, i = .addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0 ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ m ≠ 31#5) ∨
    (∃ d n m : BitVec 5, i = .logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0 ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ m ≠ 31#5) ∨
    (∃ (d n : BitVec 5) (lsb : Nat), i = .extr .W32 (.gpr d) (.gpr n) (.gpr n) lsb ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ 0 < lsb ∧ lsb < 32) ∨
    (∃ (d : BitVec 5) (imm : BitVec 16) (hw : Nat), i = .moveWide .W32 .MOVZ (.gpr d) imm hw ∧ d ≠ 31#5) ∨
    (∃ (d : BitVec 5) (imm : BitVec 16) (hw : Nat), i = .moveWide .W32 .MOVK (.gpr d) imm hw ∧ d ≠ 31#5) := by
  unfold wok at h
  split at h
  · rename_i d n m
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact Or.inl ⟨d, n, m, rfl, h.1.1, h.1.2, h.2⟩
  · rename_i d n m
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact Or.inr (Or.inl ⟨d, n, m, rfl, h.1.1, h.1.2, h.2⟩)
  · rename_i d n m lsb
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hd, hn⟩, rfl⟩, h0, h32⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨d, n, lsb, rfl, hd, hn, h0, h32⟩))
  · rename_i d imm hw
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, imm, hw, rfl, by simpa using h⟩)))
  · rename_i d imm hw
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, imm, hw, rfl, by simpa using h⟩)))
  · cases h

theorem wexec (i : Instr) (hw : wok i = true) (s : State) :
    execInstPure i s = { s with
      regs := s.regs.write (wd i) ((alu i (view s.regs) (wd i)).zeroExtend 64), pc := s.pc + 4#64 } := by
  rcases wok_inv i hw with ⟨d, n, m, rfl, hd, hn, hm⟩ | ⟨d, n, m, rfl, hd, hn, hm⟩ |
    ⟨d, n, lsb, rfl, hd, hn, h0, h32⟩ | ⟨d, imm, hh, rfl, hd⟩ | ⟨d, imm, hh, rfl, hd⟩
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hm' : (m == 31#5) = false := by simpa using hm
    have hd' : (d == 31#5) = false := by simpa using hd
    have e : shiftVal .W32 ((view s.regs m).zeroExtend 64) .LSL 0 = (view s.regs m).zeroExtend 64 := by
      simp [shiftVal, shift32, tr_zx]
    have a : (evalAddSub .W32 .ADD ((view s.regs n).zeroExtend 64) ((view s.regs m).zeroExtend 64) none)
        = ((view s.regs n + view s.regs m).zeroExtend 64, none) := by
      have : (AddWithCarry32 (view s.regs n) (view s.regs m) false).1 = view s.regs n + view s.regs m := by
        unfold AddWithCarry32
        apply BitVec.eq_of_toNat_eq
        simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_add, BitVec.toNat_ofNat]
        have := (view s.regs n).isLt; have := (view s.regs m).isLt
        omega
      unfold evalAddSub
      simp only [tr_zx, Bool.false_eq_true, if_false, this]
    simp only [execInstPure, execAddSubShift, rd32 s n hn', rd32 s m hm', e, a, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd,
      if_true, tr_zx]
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hm' : (m == 31#5) = false := by simpa using hm
    have hd' : (d == 31#5) = false := by simpa using hd
    have e : shiftVal .W32 ((view s.regs m).zeroExtend 64) .LSL 0 = (view s.regs m).zeroExtend 64 := by
      simp [shiftVal, shift32, tr_zx]
    have a : (evalLogical .W32 .EOR ((view s.regs n).zeroExtend 64) ((view s.regs m).zeroExtend 64)
        s.pstate) = ((view s.regs n ^^^ view s.regs m).zeroExtend 64, none) := by
      have : ((view s.regs n).zeroExtend 64 ^^^ (view s.regs m).zeroExtend 64).truncate 32
          = view s.regs n ^^^ view s.regs m := by
        rw [show (view s.regs n).zeroExtend 64 ^^^ (view s.regs m).zeroExtend 64
          = (view s.regs n ^^^ view s.regs m).zeroExtend 64 from (BitVec.setWidth_xor ..).symm, tr_zx]
      unfold evalLogical
      simp only [this, Bool.false_eq_true, if_false]
    simp only [execInstPure, execLogicalShift, rd32 s n hn', rd32 s m hm', e, a, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd,
      if_true, tr_zx]
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hd' : (d == 31#5) = false := by simpa using hd
    have r : s.readReg32 (.gpr n) = view s.regs n := by
      simp [CpuState.readReg32, CpuState.readReg64, hn', view]
    have e : (((view s.regs n ++ view s.regs n : BitVec 64) >>> (lsb % 32)).truncate 32)
        = (view s.regs n).rotateLeft (32 - lsb) := by
      rw [Nat.mod_eq_of_lt h32, extr_ror _ _ h0 h32, rotR_eq _ _ h0 h32]
    simp only [execInstPure, r, e, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd',
      Bool.false_eq_true, if_false, wd, alu, upd, if_true, tr_zx]
  · have hd' : (d == 31#5) = false := by simpa using hd
    simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
      CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd, if_true]
  · have hd' : (d == 31#5) = false := by simpa using hd
    have r : s.readReg .W32 (.gpr d) = (view s.regs d).zeroExtend 64 := rd32 s d hd'
    simp only [execInstPure, execMoveWide, r, CpuState.writeReg, CpuState.writeReg64,
      CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd, if_true]

end Q772
end

section
-- module Solutions.Q809L.Q772.ChachaRound
/-!
# ChaCha20_ctr32_nohw: the scalar double round (0x1009064 .. 0x10091e0) is `innerBlock`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Q772

theorem nbody_wok : nbody.all wok = true := by decide +kernel

theorem nbody_eq (f : BitVec 5 → BitVec 32) :
    nvec (nbody.foldl (fun f i => alu i f) f) = innerBlock (nvec f) := by
  unfold nvec nbody
  obtain ⟨x5, hx5⟩ : ∃ v, v = f 5#5 := ⟨_, rfl⟩
  obtain ⟨x6, hx6⟩ : ∃ v, v = f 6#5 := ⟨_, rfl⟩
  obtain ⟨x7, hx7⟩ : ∃ v, v = f 7#5 := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ v, v = f 8#5 := ⟨_, rfl⟩
  obtain ⟨x9, hx9⟩ : ∃ v, v = f 9#5 := ⟨_, rfl⟩
  obtain ⟨x10, hx10⟩ : ∃ v, v = f 10#5 := ⟨_, rfl⟩
  obtain ⟨x11, hx11⟩ : ∃ v, v = f 11#5 := ⟨_, rfl⟩
  obtain ⟨x12, hx12⟩ : ∃ v, v = f 12#5 := ⟨_, rfl⟩
  obtain ⟨x13, hx13⟩ : ∃ v, v = f 13#5 := ⟨_, rfl⟩
  obtain ⟨x14, hx14⟩ : ∃ v, v = f 14#5 := ⟨_, rfl⟩
  obtain ⟨x15, hx15⟩ : ∃ v, v = f 15#5 := ⟨_, rfl⟩
  obtain ⟨x16, hx16⟩ : ∃ v, v = f 16#5 := ⟨_, rfl⟩
  obtain ⟨x17, hx17⟩ : ∃ v, v = f 17#5 := ⟨_, rfl⟩
  obtain ⟨x19, hx19⟩ : ∃ v, v = f 19#5 := ⟨_, rfl⟩
  obtain ⟨x20, hx20⟩ : ∃ v, v = f 20#5 := ⟨_, rfl⟩
  obtain ⟨x21, hx21⟩ : ∃ v, v = f 21#5 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v, v = x5 + x9 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v, v = x6 + x10 := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v, v = x7 + x11 := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ v, v = x8 + x12 := ⟨_, rfl⟩
  obtain ⟨v4, hv4⟩ : ∃ v, v = x17 ^^^ v0 := ⟨_, rfl⟩
  obtain ⟨v5, hv5⟩ : ∃ v, v = x19 ^^^ v1 := ⟨_, rfl⟩
  obtain ⟨v6, hv6⟩ : ∃ v, v = x20 ^^^ v2 := ⟨_, rfl⟩
  obtain ⟨v7, hv7⟩ : ∃ v, v = x21 ^^^ v3 := ⟨_, rfl⟩
  obtain ⟨v8, hv8⟩ : ∃ v, v = BitVec.rotateLeft v4 16 := ⟨_, rfl⟩
  obtain ⟨v9, hv9⟩ : ∃ v, v = BitVec.rotateLeft v5 16 := ⟨_, rfl⟩
  obtain ⟨v10, hv10⟩ : ∃ v, v = BitVec.rotateLeft v6 16 := ⟨_, rfl⟩
  obtain ⟨v11, hv11⟩ : ∃ v, v = BitVec.rotateLeft v7 16 := ⟨_, rfl⟩
  obtain ⟨v12, hv12⟩ : ∃ v, v = x13 + v8 := ⟨_, rfl⟩
  obtain ⟨v13, hv13⟩ : ∃ v, v = x14 + v9 := ⟨_, rfl⟩
  obtain ⟨v14, hv14⟩ : ∃ v, v = x15 + v10 := ⟨_, rfl⟩
  obtain ⟨v15, hv15⟩ : ∃ v, v = x16 + v11 := ⟨_, rfl⟩
  obtain ⟨v16, hv16⟩ : ∃ v, v = x9 ^^^ v12 := ⟨_, rfl⟩
  obtain ⟨v17, hv17⟩ : ∃ v, v = x10 ^^^ v13 := ⟨_, rfl⟩
  obtain ⟨v18, hv18⟩ : ∃ v, v = x11 ^^^ v14 := ⟨_, rfl⟩
  obtain ⟨v19, hv19⟩ : ∃ v, v = x12 ^^^ v15 := ⟨_, rfl⟩
  obtain ⟨v20, hv20⟩ : ∃ v, v = BitVec.rotateLeft v16 12 := ⟨_, rfl⟩
  obtain ⟨v21, hv21⟩ : ∃ v, v = BitVec.rotateLeft v17 12 := ⟨_, rfl⟩
  obtain ⟨v22, hv22⟩ : ∃ v, v = BitVec.rotateLeft v18 12 := ⟨_, rfl⟩
  obtain ⟨v23, hv23⟩ : ∃ v, v = BitVec.rotateLeft v19 12 := ⟨_, rfl⟩
  obtain ⟨v24, hv24⟩ : ∃ v, v = v0 + v20 := ⟨_, rfl⟩
  obtain ⟨v25, hv25⟩ : ∃ v, v = v1 + v21 := ⟨_, rfl⟩
  obtain ⟨v26, hv26⟩ : ∃ v, v = v2 + v22 := ⟨_, rfl⟩
  obtain ⟨v27, hv27⟩ : ∃ v, v = v3 + v23 := ⟨_, rfl⟩
  obtain ⟨v28, hv28⟩ : ∃ v, v = v8 ^^^ v24 := ⟨_, rfl⟩
  obtain ⟨v29, hv29⟩ : ∃ v, v = v9 ^^^ v25 := ⟨_, rfl⟩
  obtain ⟨v30, hv30⟩ : ∃ v, v = v10 ^^^ v26 := ⟨_, rfl⟩
  obtain ⟨v31, hv31⟩ : ∃ v, v = v11 ^^^ v27 := ⟨_, rfl⟩
  obtain ⟨v32, hv32⟩ : ∃ v, v = BitVec.rotateLeft v28 8 := ⟨_, rfl⟩
  obtain ⟨v33, hv33⟩ : ∃ v, v = BitVec.rotateLeft v29 8 := ⟨_, rfl⟩
  obtain ⟨v34, hv34⟩ : ∃ v, v = BitVec.rotateLeft v30 8 := ⟨_, rfl⟩
  obtain ⟨v35, hv35⟩ : ∃ v, v = BitVec.rotateLeft v31 8 := ⟨_, rfl⟩
  obtain ⟨v36, hv36⟩ : ∃ v, v = v12 + v32 := ⟨_, rfl⟩
  obtain ⟨v37, hv37⟩ : ∃ v, v = v13 + v33 := ⟨_, rfl⟩
  obtain ⟨v38, hv38⟩ : ∃ v, v = v14 + v34 := ⟨_, rfl⟩
  obtain ⟨v39, hv39⟩ : ∃ v, v = v15 + v35 := ⟨_, rfl⟩
  obtain ⟨v40, hv40⟩ : ∃ v, v = v20 ^^^ v36 := ⟨_, rfl⟩
  obtain ⟨v41, hv41⟩ : ∃ v, v = v21 ^^^ v37 := ⟨_, rfl⟩
  obtain ⟨v42, hv42⟩ : ∃ v, v = v22 ^^^ v38 := ⟨_, rfl⟩
  obtain ⟨v43, hv43⟩ : ∃ v, v = v23 ^^^ v39 := ⟨_, rfl⟩
  obtain ⟨v44, hv44⟩ : ∃ v, v = BitVec.rotateLeft v40 7 := ⟨_, rfl⟩
  obtain ⟨v45, hv45⟩ : ∃ v, v = BitVec.rotateLeft v41 7 := ⟨_, rfl⟩
  obtain ⟨v46, hv46⟩ : ∃ v, v = BitVec.rotateLeft v42 7 := ⟨_, rfl⟩
  obtain ⟨v47, hv47⟩ : ∃ v, v = BitVec.rotateLeft v43 7 := ⟨_, rfl⟩
  obtain ⟨v48, hv48⟩ : ∃ v, v = v24 + v45 := ⟨_, rfl⟩
  obtain ⟨v49, hv49⟩ : ∃ v, v = v25 + v46 := ⟨_, rfl⟩
  obtain ⟨v50, hv50⟩ : ∃ v, v = v26 + v47 := ⟨_, rfl⟩
  obtain ⟨v51, hv51⟩ : ∃ v, v = v27 + v44 := ⟨_, rfl⟩
  obtain ⟨v52, hv52⟩ : ∃ v, v = v35 ^^^ v48 := ⟨_, rfl⟩
  obtain ⟨v53, hv53⟩ : ∃ v, v = v32 ^^^ v49 := ⟨_, rfl⟩
  obtain ⟨v54, hv54⟩ : ∃ v, v = v33 ^^^ v50 := ⟨_, rfl⟩
  obtain ⟨v55, hv55⟩ : ∃ v, v = v34 ^^^ v51 := ⟨_, rfl⟩
  obtain ⟨v56, hv56⟩ : ∃ v, v = BitVec.rotateLeft v52 16 := ⟨_, rfl⟩
  obtain ⟨v57, hv57⟩ : ∃ v, v = BitVec.rotateLeft v53 16 := ⟨_, rfl⟩
  obtain ⟨v58, hv58⟩ : ∃ v, v = BitVec.rotateLeft v54 16 := ⟨_, rfl⟩
  obtain ⟨v59, hv59⟩ : ∃ v, v = BitVec.rotateLeft v55 16 := ⟨_, rfl⟩
  obtain ⟨v60, hv60⟩ : ∃ v, v = v38 + v56 := ⟨_, rfl⟩
  obtain ⟨v61, hv61⟩ : ∃ v, v = v39 + v57 := ⟨_, rfl⟩
  obtain ⟨v62, hv62⟩ : ∃ v, v = v36 + v58 := ⟨_, rfl⟩
  obtain ⟨v63, hv63⟩ : ∃ v, v = v37 + v59 := ⟨_, rfl⟩
  obtain ⟨v64, hv64⟩ : ∃ v, v = v45 ^^^ v60 := ⟨_, rfl⟩
  obtain ⟨v65, hv65⟩ : ∃ v, v = v46 ^^^ v61 := ⟨_, rfl⟩
  obtain ⟨v66, hv66⟩ : ∃ v, v = v47 ^^^ v62 := ⟨_, rfl⟩
  obtain ⟨v67, hv67⟩ : ∃ v, v = v44 ^^^ v63 := ⟨_, rfl⟩
  obtain ⟨v68, hv68⟩ : ∃ v, v = BitVec.rotateLeft v64 12 := ⟨_, rfl⟩
  obtain ⟨v69, hv69⟩ : ∃ v, v = BitVec.rotateLeft v65 12 := ⟨_, rfl⟩
  obtain ⟨v70, hv70⟩ : ∃ v, v = BitVec.rotateLeft v66 12 := ⟨_, rfl⟩
  obtain ⟨v71, hv71⟩ : ∃ v, v = BitVec.rotateLeft v67 12 := ⟨_, rfl⟩
  obtain ⟨v72, hv72⟩ : ∃ v, v = v48 + v68 := ⟨_, rfl⟩
  obtain ⟨v73, hv73⟩ : ∃ v, v = v49 + v69 := ⟨_, rfl⟩
  obtain ⟨v74, hv74⟩ : ∃ v, v = v50 + v70 := ⟨_, rfl⟩
  obtain ⟨v75, hv75⟩ : ∃ v, v = v51 + v71 := ⟨_, rfl⟩
  obtain ⟨v76, hv76⟩ : ∃ v, v = v56 ^^^ v72 := ⟨_, rfl⟩
  obtain ⟨v77, hv77⟩ : ∃ v, v = v57 ^^^ v73 := ⟨_, rfl⟩
  obtain ⟨v78, hv78⟩ : ∃ v, v = v58 ^^^ v74 := ⟨_, rfl⟩
  obtain ⟨v79, hv79⟩ : ∃ v, v = v59 ^^^ v75 := ⟨_, rfl⟩
  obtain ⟨v80, hv80⟩ : ∃ v, v = BitVec.rotateLeft v76 8 := ⟨_, rfl⟩
  obtain ⟨v81, hv81⟩ : ∃ v, v = BitVec.rotateLeft v77 8 := ⟨_, rfl⟩
  obtain ⟨v82, hv82⟩ : ∃ v, v = BitVec.rotateLeft v78 8 := ⟨_, rfl⟩
  obtain ⟨v83, hv83⟩ : ∃ v, v = BitVec.rotateLeft v79 8 := ⟨_, rfl⟩
  obtain ⟨v84, hv84⟩ : ∃ v, v = v60 + v80 := ⟨_, rfl⟩
  obtain ⟨v85, hv85⟩ : ∃ v, v = v61 + v81 := ⟨_, rfl⟩
  obtain ⟨v86, hv86⟩ : ∃ v, v = v62 + v82 := ⟨_, rfl⟩
  obtain ⟨v87, hv87⟩ : ∃ v, v = v63 + v83 := ⟨_, rfl⟩
  obtain ⟨v88, hv88⟩ : ∃ v, v = v68 ^^^ v84 := ⟨_, rfl⟩
  obtain ⟨v89, hv89⟩ : ∃ v, v = v69 ^^^ v85 := ⟨_, rfl⟩
  obtain ⟨v90, hv90⟩ : ∃ v, v = v70 ^^^ v86 := ⟨_, rfl⟩
  obtain ⟨v91, hv91⟩ : ∃ v, v = v71 ^^^ v87 := ⟨_, rfl⟩
  obtain ⟨v92, hv92⟩ : ∃ v, v = BitVec.rotateLeft v88 7 := ⟨_, rfl⟩
  obtain ⟨v93, hv93⟩ : ∃ v, v = BitVec.rotateLeft v89 7 := ⟨_, rfl⟩
  obtain ⟨v94, hv94⟩ : ∃ v, v = BitVec.rotateLeft v90 7 := ⟨_, rfl⟩
  obtain ⟨v95, hv95⟩ : ∃ v, v = BitVec.rotateLeft v91 7 := ⟨_, rfl⟩
  simp (config := {decide := true}) only [List.foldl_cons, List.foldl_nil, alu, upd, BitVec.reduceEq, if_true, if_false, reduceIte, Nat.reduceSub, ← hx5, ← hx6, ← hx7, ← hx8, ← hx9, ← hx10, ← hx11, ← hx12, ← hx13, ← hx14, ← hx15, ← hx16, ← hx17, ← hx19, ← hx20, ← hx21, ← hv0, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, ← hv7, ← hv8, ← hv9, ← hv10, ← hv11, ← hv12, ← hv13, ← hv14, ← hv15, ← hv16, ← hv17, ← hv18, ← hv19, ← hv20, ← hv21, ← hv22, ← hv23, ← hv24, ← hv25, ← hv26, ← hv27, ← hv28, ← hv29, ← hv30, ← hv31, ← hv32, ← hv33, ← hv34, ← hv35, ← hv36, ← hv37, ← hv38, ← hv39, ← hv40, ← hv41, ← hv42, ← hv43, ← hv44, ← hv45, ← hv46, ← hv47, ← hv48, ← hv49, ← hv50, ← hv51, ← hv52, ← hv53, ← hv54, ← hv55, ← hv56, ← hv57, ← hv58, ← hv59, ← hv60, ← hv61, ← hv62, ← hv63, ← hv64, ← hv65, ← hv66, ← hv67, ← hv68, ← hv69, ← hv70, ← hv71, ← hv72, ← hv73, ← hv74, ← hv75, ← hv76, ← hv77, ← hv78, ← hv79, ← hv80, ← hv81, ← hv82, ← hv83, ← hv84, ← hv85, ← hv86, ← hv87, ← hv88, ← hv89, ← hv90, ← hv91, ← hv92, ← hv93, ← hv94, ← hv95]
  simp (config := {decide := true}) only [innerBlock, qround, quarterRound, List.set, List.getElem!_cons_zero,
    List.getElem!_cons_succ, ← hx5, ← hx6, ← hx7, ← hx8, ← hx9, ← hx10, ← hx11, ← hx12, ← hx13, ← hx14, ← hx15, ← hx16, ← hx17, ← hx19, ← hx20, ← hx21, ← hv0, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, ← hv7, ← hv8, ← hv9, ← hv10, ← hv11, ← hv12, ← hv13, ← hv14, ← hv15, ← hv16, ← hv17, ← hv18, ← hv19, ← hv20, ← hv21, ← hv22, ← hv23, ← hv24, ← hv25, ← hv26, ← hv27, ← hv28, ← hv29, ← hv30, ← hv31, ← hv32, ← hv33, ← hv34, ← hv35, ← hv36, ← hv37, ← hv38, ← hv39, ← hv40, ← hv41, ← hv42, ← hv43, ← hv44, ← hv45, ← hv46, ← hv47, ← hv48, ← hv49, ← hv50, ← hv51, ← hv52, ← hv53, ← hv54, ← hv55, ← hv56, ← hv57, ← hv58, ← hv59, ← hv60, ← hv61, ← hv62, ← hv63, ← hv64, ← hv65, ← hv66, ← hv67, ← hv68, ← hv69, ← hv70, ← hv71, ← hv72, ← hv73, ← hv74, ← hv75, ← hv76, ← hv77, ← hv78, ← hv79, ← hv80, ← hv81, ← hv82, ← hv83, ← hv84, ← hv85, ← hv86, ← hv87, ← hv88, ← hv89, ← hv90, ← hv91, ← hv92, ← hv93, ← hv94, ← hv95]

end Q772
end

section
-- module Solutions.Q809L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem isRw_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsRw m a) : IsRw m' a := by
  refine ⟨h.1.trans hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨hp0, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2


theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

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


end Q772
end

section
-- module Solutions.Q809L.Q772.HChacha
/-!
# q772: `CRYPTO_hchacha20` (M10)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Blocks that never touch `x8` -/

/-! ## The carry of `cmp x8, #18` -/

/-! ## Reading a word of bytes -/

theorem readable_congr {m m' : Memory} {a : BitVec 64}
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) :
    IsReadable m' a := by
  obtain ⟨⟨q, hq, hr⟩, hx⟩ := h
  refine ⟨⟨q, hp.trans hq, hr⟩, ?_⟩
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp hq
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;>
    rw [h1] at hx hp hv hq <;> rw [h2] at hp hv <;> simp at hp hv hq ⊢
  all_goals simp_all

theorem iter_succ (n : Nat) (st : List (BitVec 32)) : iter (n + 1) st = innerBlock (iter n st) := by
  simp [iter, List.range_succ]

theorem dec_of {o : Nat} {is : List Instr}
    (h : (List.range is.length).map (fun n => decode (word (o + 4 * n))) = is.map some) :
    ∀ n (hn : n < is.length), decode (word (o + 4 * n)) = some is[n] := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

end Q772
end

section
-- module Solutions.Q809L.Q772.CopyBase
/-!
# q772: copies between disjoint buffers
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {d s : BitVec 64} {n : Nat} {M0 M : Memory} {C : Nat → Prop}

/-! ## Bytes of words -/

/-! ## Stores of loaded source bytes -/

theorem off_of_out (d : BitVec 64) (o k j : Nat) (h : j < o ∨ o + k ≤ j) (ho : o + k < 2 ^ 63)
    (hj : j < 2 ^ 63) : Off (d + BitVec.ofNat 64 j) (d + BitVec.ofNat 64 o) k := by
  unfold Off
  have e : d + BitVec.ofNat 64 j - (d + BitVec.ofNat 64 o)
      = BitVec.ofNat 64 j - BitVec.ofNat 64 o := by bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end Q772
end

section
-- module Solutions.Q809L.Q772.PolyStep
attribute [-simp] _root_.Q772.Poly.setPs_m _root_.Q772.Poly.setPs_ps _root_.Q772.Poly.setPs_r _root_.Q772.Poly.setPs_sp _root_.Q772.Poly.setPs_v _root_.Q772.Poly.setR_ps _root_.Q772.Poly.setSp_m _root_.Q772.Poly.setSp_r _root_.Q772.Poly.setSp_sp _root_.Q772.Poly.setSp_v
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem good_mk {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (hc : ∀ b, Code (V b).m)
    (pc : BitVec 64) : Good (fun b => mk (E b) (V b) pc) :=
  fun b => ⟨hc b, hR.status b, hR.dit b⟩

theorem kstep {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (W : Bool → Vw)
    (pcv pc' : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (hdec : decode (word o) = some i) (hc : ∀ b, Code (V b).m)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (he : ∀ b, instEffects (mk (E b) (V b) pcv) (mk (E b) (W b) pc') i = eff)
    (hcl : Clean eff)
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q :=
  step (S := fun b => mk (E b) (V b) pcv) pcv o i eff (fun b _ => mk (E b) (W b) pc') hdec ha ho
    h4 hi (good_mk hR hc pcv) (fun _ => rfl) hra hx he hcl h hspf

/-! ## Register instructions

Each is stated as a new value of one register. -/

theorem toNat_zx (x : BitVec 32) : (zx x).toNat = x.toNat := by
  unfold zx
  rw [BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem toNat_lo32 (x : BitVec 64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
  unfold lo32
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]

theorem addc32 (a b : BitVec 32) : (AddWithCarry32 a b false).1 = a + b := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem addc64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem subc64 (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  omega

section
variable (E : State) (V : Vw) (pc pc' : BitVec 64) (d n m : BitVec 5)

theorem r32 (h : (n == 31#5) = false) :
    (mk E V pc).readReg .W32 (.gpr n) = zx (lo32 (V.r n)) := by
  simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h, Bool.false_eq_true,
    if_false]
  rfl

theorem w32 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W32 (.gpr d) x).advancePC
      = mk E (setR V d (zx (lo32 x))) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

theorem w64 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W64 (.gpr d) x).advancePC = mk E (setR V d x) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

variable (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
  (hpc : pc' = pc + 4#64)
include hd hn hpc

theorem ex_addi64 (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d (V.r n + imm.zeroExtend 64)) pc' := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, addc64]
  exact w64 E V pc pc' d _ hd hpc

theorem ex_subi64 (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d (V.r n - imm.zeroExtend 64)) pc' := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, subc64]
  exact w64 E V pc pc' d _ hd hpc

include hm

theorem ex_add32 (a : Nat) (x : BitVec 32) (hx : x = lo32 (V.r n) + (lo32 (V.r m) <<< (a % 32))) :
    execInstPure (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL a) (mk E V pc)
      = mk E (setR V d (zx x)) pc' := by
  have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL a = zx (lo32 (V.r m) <<< (a % 32)) := by
    show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL a) = _
    rw [lo32_zx_q809l]; rfl
  simp only [execInstPure, execAddSubShift, r32 E V pc n hn, r32 E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false]
  rw [w32 E V pc pc' d _ hd hpc]
  show mk E (setR V d (zx (lo32 (zx (AddWithCarry32 (lo32 (zx (lo32 (V.r n))))
    (lo32 (zx (lo32 (V.r m) <<< (a % 32)))) false).1)))) pc' = _
  rw [lo32_zx_q809l, lo32_zx_q809l, lo32_zx_q809l, addc32, hx]

theorem ex_add64 :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setR V d (V.r n + V.r m)) pc' := by
  have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
    show V.r m <<< (0 % 64) = V.r m
    simp
  simp only [execInstPure, execAddSubShift, r64_q809l E V pc n hn, r64_q809l E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false, addc64]
  exact w64 E V pc pc' d _ hd hpc

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyRep
/-!
# q772 Poly1305: the representation predicate

The layout of BoringSSL's `poly1305_state_st` at the first 64-byte-aligned address of the 512-byte
buffer: limbs `r` (bytes 0–19), `s = 5r` (20–35), `h` (36–55), `buf` (56–71), `buf_used` (72–79)
and the last 16 key bytes (80–95). (The same predicate as the earlier `Poly1305BoringsslV2.Rep`.)
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

/-! ## Slices of memory -/

theorem len_rb (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

theorem slice_rb (m : Memory) (a : BitVec 64) (n i k : Nat) (h : i + k ≤ n) :
    ((readBytes m a n).drop i).take k = readBytes m (a + BitVec.ofNat 64 i) k := by
  apply List.ext_getElem
  · simp [len_rb]; omega
  · intro j h1 h2
    simp [readBytes, BitVec.ofNat_add, BitVec.add_assoc]

theorem toNat_append' {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x ++ y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

theorem rb_add (m : Memory) (a : BitVec 64) (n k : Nat) :
    readBytes m a (n + k) = readBytes m a n ++ readBytes m (a + BitVec.ofNat 64 n) k := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  show m.read8 (a + BitVec.ofNat 64 (n + j)) = _
  rw [BitVec.ofNat_add, BitVec.add_assoc]

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyInit
/-!
# q772: `CRYPTO_poly1305_init` meets its contract with the representation `Q772.Poly.Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

theorem canRead_of {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  have key : ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    intro n
    induction n with
    | zero => intro a _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro a h
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      have ih' := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      obtain ⟨⟨p, hp, hr⟩, hm⟩ := h0
      refine ⟨?_, ?_⟩
      · unfold Mem.allPerm
        rw [hp, ih'.1]
        simp only [Bool.and_true]
        exact hr
      · unfold Mem.allMetaReadable
        rw [hm, ih'.2]
        rfl
  intro n a h
  unfold Mem.canRead
  rw [(key n a h).1, (key n a h).2]
  rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyBlkCall
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem alSp (E : State) (V : Vw) (pc off : BitVec 64) (h : (V.sp &&& 0b1111#64) = 0#64) :
    checkAddrSPAligned (mk E V pc) (.Offset .sp off) = true := by
  show ((V.sp &&& 0b1111#64) == 0#64) = true
  rw [h]; rfl

theorem align_iff (x : BitVec 64) : (x &&& 0b1111#64) = 0#64 ↔ x.toNat % 16 = 0 := by
  have e : (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h; rw [← e, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [e, h]; rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyCopy
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem sub_res (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := subc64 a b

theorem cmpf_z (a b : BitVec 64) : (cmpf a b).z = decide (a = b) := by
  show ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [sub_res, beq_eq_decide, decide_eq_decide]
  constructor
  · intro h; bv_omega
  · intro h; subst h; exact BitVec.sub_self _

theorem ex_subsi (E : State) (V : Vw) (pc : BitVec 64) (d n : BitVec 5) (imm : BitVec 12)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setPs (setR V d (V.r n - imm.zeroExtend 64)) (cmpf (V.r n) (imm.zeroExtend 64)))
        (pc + 4#64) := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, CpuState.writeReg, CpuState.writeReg64, hd, sub_res]
  rfl

/-! ## Copies into the buffer -/

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q783.ChNohwBase
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: instruction steps in the `Vw`/`mk` style
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only instructions as data -/

theorem ne31 {d : BitVec 5} (h : (d != 31#5) = true) : (d == 31#5) = false := by
  simpa using h

theorem op_exec (o : Op) (h : o.ok = true) (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure o.instr (mk E V pc) = mk E (o.f V) (pc + 4#64) := by
  cases o with
  | movw d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have z : (mk E V pc).readReg .W32 .xzr = 0#64 := rfl
    have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL 0 = zx (lo32 (V.r m)) := by
      show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL 0) = _
      rw [lo32_zx_q809l]; simp [shift32]
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, z, r32 E V pc m (ne31 h.2), s,
      evalLogical, BitVec.zero_or, Bool.false_eq_true, if_false]
    rw [w32 E V pc (pc + 4#64) d _ (ne31 h.1) rfl]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp only [lo32, zx, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    omega
  | lsr32 d n =>
    simp only [Op.ok, Bool.and_eq_true] at h
    simp only [Op.instr, Op.f, execInstPure, execBitfield, r64_q809l E V pc n (ne31 h.2), evalBitfield]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | movz d imm =>
    simp only [Op.ok] at h
    simp only [Op.instr, Op.f, execInstPure, execMoveWide]
    rw [w64 E V pc (pc + 4#64) d _ (ne31 h) rfl]
    simp
  | addi d n imm =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_addi64 E V pc (pc + 4#64) d n (ne31 h.1) (ne31 h.2) rfl imm
  | subi d n imm =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_subi64 E V pc (pc + 4#64) d n (ne31 h.1) (ne31 h.2) rfl imm
  | add32 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_add32 E V pc (pc + 4#64) d n m (ne31 h.1.1) (ne31 h.1.2) (ne31 h.2) rfl 0 _
      (by simp)
  | addLsr d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSR 32 = V.r m >>> 32 := rfl
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalAddSub, Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | addLsl d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSL 32 = V.r m <<< 32 := rfl
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalAddSub, Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | add64 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_add64 E V pc (pc + 4#64) d n m (ne31 h.1.1) (ne31 h.1.2) (ne31 h.2) rfl
  | eor64 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
      show V.r m <<< (0 % 64) = V.r m
      exact BitVec.shiftLeft_zero _
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalLogical, Bool.false_eq_true, if_false]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | eor32 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL 0 = zx (lo32 (V.r m)) := by
      show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL 0) = _
      rw [lo32_zx_q809l]; simp [shift32]
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, r32 E V pc n (ne31 h.1.2),
      r32 E V pc m (ne31 h.2), s, evalLogical, Bool.false_eq_true, if_false]
    rw [w32 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl]
    congr 3
    have e : zx (lo32 (V.r n)) ^^^ zx (lo32 (V.r m)) = zx (lo32 (V.r n) ^^^ lo32 (V.r m)) :=
      (BitVec.setWidth_xor ..).symm
    rw [e, show BitVec.truncate 32 (zx (lo32 (V.r n) ^^^ lo32 (V.r m))) = _ from lo32_zx_q809l _]
    exact lo32_zx_q809l _
  | neg d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have z : (mk E V pc).readReg .W64 .xzr = 0#64 := rfl
    have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
      show V.r m <<< (0 % 64) = V.r m
      exact BitVec.shiftLeft_zero _
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, z, r64_q809l E V pc m (ne31 h.2), s,
      evalAddSub, Bool.false_eq_true, if_false, if_true, subc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | addSp d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
    have e : extendVal .W64 ((mk E V pc).readReg64 (.gpr m)) .UXTX 0 = V.r m := by
      show extendVal .W64 ((mk E V pc).readReg .W64 (.gpr m)) .UXTX 0 = _
      rw [r64_q809l E V pc m (ne31 h.2)]
      simp [extendVal]
    simp only [Op.instr, Op.f, execInstPure, execAddSubExt, r, e, evalAddSub,
      Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | nop => rfl

theorem op_cov (o : Op) : isDitCovered o.instr = true ∧ (∀ s s' : State, instEffectsBase s s' o.instr = []) ∧
    o.instr ≠ .system false 0#16 := by
  cases o <;> exact ⟨rfl, fun _ _ => rfl, by simp [Op.instr]⟩

/-- Run a block of register-only instructions. -/
theorem kops {E : Bool → State} (hR : Run E s₀) (l : List Op) (hok : l.all Op.ok = true)
    (o : Nat) (pcv : BitVec 64) {V : Bool → Vw}
    (hdec : ∀ n (h : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 * l.length ≤ 0xe000 ∧ 0x197c ≤ o) (h4 : o % 4 = 0)
    (hc : ∀ b, Code (V b).m)
    (hra : ∀ b n, n < l.length → pcv + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30)
    (h : Reach k s₀ (fun b => mk (E b) (l.foldl (fun V op => op.f V) (V b))
      (pcv + BitVec.ofNat 64 (4 * l.length))) Q)
    (hsp : ∀ op ∈ l, ∀ W : Vw, (op.f W).sp = W.sp ∧ (op.f W).m = W.m) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  induction l generalizing pcv o V with
  | nil => simpa using h
  | cons op l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hok
    have c := op_cov op
    have d0 := hdec 0 (by simp)
    rw [show o + 4 * 0 = o from by omega] at d0
    have hs := hsp op List.mem_cons_self
    refine kpure_q809l hR (fun b => op.f (V b)) pcv (pcv + 4#64) o op.instr (by simpa using d0) hc
      (fun b => by have := hra b 0 (by simp); simpa using this)
      (fun b => op_exec op hok.1 _ _ _) ?_ ha (by simp at ho; omega) h4 c.2.2 c.1 c.2.1
      (fun b hb => by rw [(hs (V b)).1]; exact hb)
    refine ih hok.2 (o + 4) (pcv + 4#64) (fun n hn => ?_) ?_ (by simp at ho; omega) (by omega)
      (fun b => by rw [(hs (V b)).2]; exact hc b) (fun b n hn => ?_) ?_
      (fun op' h' => hsp op' (List.mem_cons_of_mem _ h'))
    · have := hdec (n + 1) (by simpa using hn)
      rw [show o + 4 + 4 * n = o + 4 * (n + 1) from by omega]
      simpa using this
    · rw [ha, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
        Nat.add_assoc]
    · have := hra b (n + 1) (by simpa using hn)
      rwa [show pcv + BitVec.ofNat 64 (4 * (n + 1)) = pcv + 4#64 + BitVec.ofNat 64 (4 * n) from by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
    · have e : pcv + 4#64 + BitVec.ofNat 64 (4 * l.length)
          = pcv + BitVec.ofNat 64 (4 * (op :: l).length) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
      rw [e]
      simpa using h

theorem dec_ops (o : Nat) (l : List Op)
    (h : (List.range l.length).map (fun n => decode (word (o + 4 * n))) = l.map (fun op => some op.instr)) :
    ∀ n (hn : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

theorem op_sp_m : ∀ (op : Op) (W : Vw), (op.f W).sp = W.sp ∧ (op.f W).m = W.m := by
  intro op W; cases op <;> exact ⟨rfl, rfl⟩

/-! ## Memory instructions -/

theorem kldpX {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hr1 : ∀ b, (V b).m.canRead ea 8 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 8#64) 8 = true)
    (hv1 : ∀ b, (V b).m.read64 ea = v1 b) (hv2 : ∀ b, (V b).m.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = true :=
    fun _ => rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 8 = true := hr1
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (ea + 8#64) 8 = true := hr2
  have rs : ∀ b (a : BitVec 64), (mk (E b) (V b) pcv).mem.readSized .X64 false a
      = (V b).m.read64 a := fun _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memRead ea 8, .memRead (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_read2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execLdp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rs b, hv1 b, hv2 b, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, h1, h2, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem kstpX {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (r1 r2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hv1 : ∀ b, (V b).r r1 = v1 b) (hv2 : ∀ b, (V b).r r2 = v2 b)
    (hw1 : ∀ b, RwN (V b).m ea 8) (hw2 : ∀ b, RwN (V b).m (ea + 8#64) 8)
    (hm : ∀ b, m' b = ((V b).m.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = true :=
    fun _ => rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 8 = true := fun b => canWrite_rw_q809l (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (ea + 8#64) 8 = true :=
    fun b => canWrite_rw_q809l (hw2 b)
  have rv : ∀ b (j : BitVec 5), (j == 31#5) = false →
      (mk (E b) (V b) pcv).readReg64 (.gpr j) = (V b).r j := fun b j hj => r64_q809l _ _ _ j hj
  have wz : ∀ (mm : Memory) (a x : BitVec 64), mm.writeSized .X64 a x = mm.write64 a x :=
    fun _ _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execStp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rv b r1 h1, rv b r2 h2, wz, hv1 b, hv2 b,
      hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `stp xzr, xzr, [sp, #off]`. -/
theorem kstpZ {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (off ea : BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.stp .W64 .xzr .xzr (.Offset .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hw1 : ∀ b, RwN (V b).m ea 8) (hw2 : ∀ b, RwN (V b).m (ea + 8#64) 8)
    (hm : ∀ b, m' b = ((V b).m.write64 ea 0#64).write64 (ea + 8#64) 0#64)
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset .sp off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 .sp = (V b).sp := rfl
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset .sp off) = true :=
    fun b => alSp _ _ _ _ (hsp b)
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 8 = true := fun b => canWrite_rw_q809l (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (ea + 8#64) 8 = true :=
    fun b => canWrite_rw_q809l (hw2 b)
  have rv : ∀ b, (mk (E b) (V b) pcv).readReg64 .xzr = 0#64 := fun b => rfl
  have wz : ∀ (mm : Memory) (a x : BitVec 64), mm.writeSized .X64 a x = mm.write64 a x :=
    fun _ _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execStp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rv b, wz, hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `ldp x_d1, x_d2, [sp], #off`. -/
theorem kldpPost {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hsp' : ∀ b, (V b).sp = sp) (hsp : (sp &&& 0b1111#64) = 0#64)
    (hr1 : ∀ b, (V b).m.canRead sp 8 = true) (hr2 : ∀ b, (V b).m.canRead (sp + 8#64) 8 = true)
    (hv1 : ∀ b, (V b).m.read64 sp = v1 b) (hv2 : ∀ b, (V b).m.read64 (sp + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b) (setSp (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) (sp + off)) pc') Q)
    (hspf : ∀ b, sp.toNat ≤ (s₀ b).sp.toNat → (sp + off).toNat ≤ (s₀ b).sp.toNat)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.PostIndex .sp off)
      = (sp, some (.sp, sp + off)) := fun b => by
    show ((V b).sp, some (Reg.sp, (V b).sp + off)) = _
    rw [hsp' b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.PostIndex .sp off) = true := by
    intro b
    show (((V b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp' b, hsp]; rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead sp 8 = true := hr1
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (sp + 8#64) 8 = true := hr2
  have rs : ∀ b (a : BitVec 64), (mk (E b) (V b) pcv).mem.readSized .X64 false a
      = (V b).m.read64 a := fun _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memRead sp 8, .memRead (sp + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_read2_q809l _ _ _ _) h ha ho h4 (by simp)
    (fun b hb => hspf b (by rw [← hsp' b]; exact hb))
  · simp only [execInstPure, execLdp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rs b, hv1 b, hv2 b, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, h1, h2, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `ldrb w_d, [x_n, x_m]`. -/
theorem kldrbR {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d n m : BitVec 5) (ea : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (hea : ∀ b, (V b).r n + (V b).r m = ea)
    (hr : ∀ b, IsReadable (V b).m ea)
    (h : Reach k s₀ (fun b => mk (E b) (setR (V b) d (((V b).m.read8 ea).zeroExtend 64)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.RegOffset (.gpr n) (.gpr m) .UXTX 0) = (ea, none) := by
    intro b
    have r1 : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    have r2 : (mk (E b) (V b) pcv).readReg64 (.gpr m) = (V b).r m := r64_q809l _ _ _ m hm
    simp only [evalAddrMode, r1, r2, extendVal, BitVec.shiftLeft_zero, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.RegOffset (.gpr n) (.gpr m) .UXTX 0) = true :=
    fun _ => rfl
  have c : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 1 = true := fun b => canRead1 (hr b)
  refine kstep hR _ pcv pc' o _ [.memRead ea 1] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_read_q809l _ _) h ha ho h4 (by simp)
  · have hv : (mk (E b) (V b) pcv).mem.readSized .B8 false ea = ((V b).m.read8 ea).zeroExtend 64 := rfl
    simp only [execInstPure, execLdr, hal b, hev b, MemWidth.bytes, c b, Bool.not_true,
      Bool.false_eq_true, if_false, hv]
    rw [w32 (E b) (V b) pcv pc' d _ hd hpc]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp only [lo32, zx, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := ((V b).m.read8 ea).isLt
    omega
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, c b, MemWidth.bytes, Bool.not_true,
      Bool.false_eq_true, if_false]

/-- `strb w_t, [x_n, x_m]`. -/
theorem kstrbR {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (t n m : BitVec 5) (ea : BitVec 64)
    (hdec : decode (word o) = some (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (ht : (t == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (hea : ∀ b, (V b).r n + (V b).r m = ea)
    (hw : ∀ b, IsRw (V b).m ea)
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) ((V b).m.write8 ea (((V b).r t).truncate 8))) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.RegOffset (.gpr n) (.gpr m) .UXTX 0) = (ea, none) := by
    intro b
    have r1 : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    have r2 : (mk (E b) (V b) pcv).readReg64 (.gpr m) = (V b).r m := r64_q809l _ _ _ m hm
    simp only [evalAddrMode, r1, r2, extendVal, BitVec.shiftLeft_zero, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.RegOffset (.gpr n) (.gpr m) .UXTX 0) = true :=
    fun _ => rfl
  have c : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 1 = true := fun b =>
    canWrite_rw_q809l (fun i hi => by
      have : i = 0 := by omega
      subst this
      have e : ea + BitVec.ofNat 64 0 = ea := BitVec.add_zero _
      rw [e]; exact hw b)
  have rt : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr t) = (V b).r t := fun b => r64_q809l _ _ _ t ht
  refine kstep hR _ pcv pc' o _ [.memWrite ea 1] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_write_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execStr, hal b, hev b, MemWidth.bytes, c b, Bool.not_true,
      Bool.false_eq_true, if_false, rt b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, c b, MemWidth.bytes, Bool.not_true,
      Bool.false_eq_true, if_false]

/-! ## Other register and control instructions -/

theorem ex_cbnz (E : State) (V : Vw) (pc off : BitVec 64) (n : BitVec 5) (h : (n == 31#5) = false)
    (tgt : BitVec 64) (ht : tgt = if V.r n = 0#64 then pc + 4#64 else pc + off) :
    execInstPure (.cbz .W64 true (.gpr n) off) (mk E V pc) = mk E V tgt := by
  have e : (mk E V pc).readReg .W64 (.gpr n) = V.r n := r64_q809l E V pc n h
  by_cases z : V.r n = 0#64
  · rw [if_pos z] at ht
    simp only [execInstPure, e, z, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true,
      if_true, if_false, ht]
    rfl
  · rw [if_neg z] at ht
    have z' : (V.r n == 0#64) = false := by simpa using z
    simp only [execInstPure, e, z', if_true, ht]
    rfl

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwRound
/-!
# q783 `ChaCha20_ctr32_nohw`: the ten double rounds (`0x1009060 .. 0x10091e4`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem iter_inner (n : Nat) (x : List (BitVec 32)) :
    Q772.iter n (innerBlock x) = Q772.iter (n + 1) x := by
  induction n with
  | zero => simp [Q772.iter]
  | succ n ih => rw [iter_succ, ih, ← iter_succ]

theorem nbody_dest : ∀ i ∈ nbody, wd i ∈ wregs := by
  have : nbody.all (fun i => decide (wd i ∈ wregs)) = true := by decide +kernel
  intro i hi
  simpa using List.all_eq_true.mp this i hi

theorem nbody_all : ∀ j ∈ wregs, ∃ i ∈ nbody, wd i = j := by
  have : wregs.all (fun j => nbody.any (fun i => wd i == j)) = true := by decide +kernel
  intro j hj
  have := List.all_eq_true.mp this j hj
  simpa using this

theorem nv_set4 (r : BitVec 5 → BitVec 64) (x : BitVec 64) : nv (set r 4#5 x) = nv r := by
  simp (config := { decide := true }) only [nv, nvec, Poly.set, if_false]

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwSpec
/-!
# q783 `ChaCha20_ctr32_nohw`: words, bytes and the RFC 8439 encryption
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

theorem toNat_pk (a b : BitVec 32) : (pk a b).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  unfold pk
  rw [toNat_append']
  omega

theorem lo32_pk (a b : BitVec 32) : lo32 (pk a b) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_lo32, toNat_pk]
  have := a.isLt
  omega

theorem hi_pk (a b : BitVec 32) : pk a b >>> 32 = zx b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_pk, toNat_zx, Nat.shiftRight_eq_div_pow]
  have := a.isLt
  omega

theorem merge (a b : BitVec 32) (y : BitVec 64) :
    zx a + ((zx b + (y >>> 32)) <<< 32) = pk a (b + lo32 (y >>> 32)) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_pk, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, toNat_zx, toNat_zx,
    BitVec.toNat_add, toNat_lo32, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := a.isLt
  have := b.isLt
  have := y.isLt
  omega

/-! ## The encryption, one block at a time -/

theorem enc_cons (key nonce P : List (BitVec 8)) (ctr : BitVec 32) (hP : P ≠ []) :
    chacha20Encrypt key ctr nonce P =
      xorBytes (P.take 64) (chacha20Block key ctr nonce) ++
        chacha20Encrypt key (ctr + 1#32) nonce (P.drop 64) := by
  unfold chacha20Encrypt
  generalize chacha20Block = F
  have hl : 0 < P.length := List.length_pos_iff.mpr hP
  have e : (P.length + 63) / 64 = ((P.drop 64).length + 63) / 64 + 1 := by
    rw [List.length_drop]; omega
  rw [e, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  have c0 : ctr + BitVec.ofNat 32 0 = ctr := BitVec.add_zero _
  rw [Nat.mul_zero, List.drop_zero, c0]
  congr 1
  unfold List.flatMap
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [List.drop_drop, show 64 * (j + 1) = 64 + 64 * j by omega, BitVec.add_assoc]
  congr 3
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem enc_nil (key nonce : List (BitVec 8)) (ctr : BitVec 32) :
    chacha20Encrypt key ctr nonce [] = [] := by
  simp [chacha20Encrypt]

theorem xorBytes_len (xs ks : List (BitVec 8)) (h : xs.length ≤ ks.length) :
    (xorBytes xs ks).length = xs.length := by
  simp [xorBytes, List.length_zipWith]; omega

/-- The block output from the final words. -/
theorem block_eq (key nonce : List (BitVec 8)) (ctr : BitVec 32) :
    chacha20Block key ctr nonce =
      serialize (List.zipWith (· + ·) (Q772.iter 10 (initState key ctr nonce)) (initState key ctr nonce)) := rfl

theorem serialize_cons (w : BitVec 32) (ws : List (BitVec 32)) :
    serialize (w :: ws) = le4 w ++ serialize ws := by
  simp [serialize, le4]

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwEpi
/-!
# q783 `ChaCha20_ctr32_nohw`: the context, the frame and the two epilogues
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem Cx.code' (X : Cx E F lo out inp n) {b : Bool} {m : Memory}
    (w : Wrote (Ar F lo out n) (E b).mem m) : Code m :=
  code_wrote_q809l (X.code b) w (fun x hx => by
    rcases hx with h | h
    · exact X.rwo b x h
    · exact X.srw b x h)

theorem Cx.fin (X : Cx E F lo out inp n) (c : Nat) (h : c < 160) :
    Ar F lo out n (F + BitVec.ofNat 64 c) := Or.inr (X.stk c h)

end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwTail
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: the loop invariants and the tail (`0x10092c4`)

Both are stated on register and stack contents only (`LH`, `TL`), so the NEON function, which
branches to `0x1009018` (at `0x100ab34`) and to `0x10092c4` (at `0x10098d0`), can reuse them.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem initState_eq (K N : List (BitVec 8)) (c : BitVec 32) : initState K c N =
    [0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32, leWord K 0, leWord K 1, leWord K 2,
      leWord K 3, leWord K 4, leWord K 5, leWord K 6, leWord K 7, c, leWord N 0, leWord N 1,
      leWord N 2] := rfl

theorem st16 (S : List (BitVec 32)) (h : S.length = 16) :
    S = [S.getD 0 0, S.getD 1 0, S.getD 2 0, S.getD 3 0, S.getD 4 0, S.getD 5 0, S.getD 6 0,
      S.getD 7 0, S.getD 8 0, S.getD 9 0, S.getD 10 0, S.getD 11 0, S.getD 12 0, S.getD 13 0,
      S.getD 14 0, S.getD 15 0] := by
  match S, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ => rfl

theorem initState_len (K N : List (BitVec 8)) (c : BitVec 32) : (initState K c N).length = 16 := by
  simp [initState, leWords, constants]

theorem iter_len (n : Nat) (S : List (BitVec 32)) (h : S.length = 16) : (Q772.iter n S).length = 16 := by
  induction n with
  | zero => simpa [Q772.iter] using h
  | succ n ih => rw [iter_succ]; simp only [innerBlock, qround, List.length_set]; exact ih

/-- The merged keystream from the registers after the final additions. -/
theorem ks_regs (R S : List (BitVec 32)) (hR : R.length = 16) (hS : S.length = 16) (q : Nat) (hq : q < 8) :
    sw (List.zipWith (· + ·) R S) q = pk (R.getD (2 * q) 0 + S.getD (2 * q) 0) (R.getD (2 * q + 1) 0 + S.getD (2 * q + 1) 0) := by
  rw [st16 R hR, st16 S hS]
  obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | rfl

theorem sreg_ok : ∀ j ∈ sreg, j ∉ wregs ∧ j ≠ 4#5 ∧ j ≠ 2#5 := by decide

theorem ks_q (a b y : BitVec 64) (ra rb s0 s1 : BitVec 32) (ha : lo32 a = ra) (hb : b = zx rb)
    (hy : y = pk s0 s1) : zx (lo32 a + lo32 y) + ((b + (y >>> 32)) <<< 32) = pk (ra + s0) (rb + s1) := by
  subst ha hb hy
  rw [merge, lo32_pk, hi_pk, lo32_zx_q809l]

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem adr_eq (A : BitVec 64) (j : Nat) (hj : j < 8) : adr A j = A + BitVec.ofNat 64 (8 * j) := by
  obtain _|_|_|_|_|_|_|_|j := j
  all_goals first
    | omega
    | rfl
    | (show A = _; simp)
    | (show A + BitVec.ofNat 64 _ + BitVec.ofNat 64 8 = _; rw [Cx.fadd_q809l])

theorem rd_wpre (m : Memory) (O : BitVec 64) (D : Nat → BitVec 64) (k : Nat) (hk : k < 64) :
    ∀ t, t ≤ 8 → (wpre m O D t).read8 (O + BitVec.ofNat 64 k) =
      if k / 8 < t then (D (k / 8)).extractLsb' (8 * (k % 8)) 8 else m.read8 (O + BitVec.ofNat 64 k) := by
  intro t ht
  induction t with
  | zero => simp [wpre]
  | succ t ih =>
    show ((wpre m O D t).write64 (adr O t) (D t)).read8 _ = _
    rw [adr_eq _ _ (by omega)]
    by_cases e : k / 8 = t
    · have ea : O + BitVec.ofNat 64 k = O + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 (k % 8) := by
        rw [Cx.fadd_q809l]; congr 2; omega
      rw [ea, read8_write64_in_q809l _ _ _ _ (by omega), if_pos (by omega), e]
    · rw [read8_write64_off_q809l _ _ _ _ (off_of_out O (8 * t) 8 k (by omega) (by omega) (by omega)), ih (by omega)]
      by_cases h2 : k / 8 < t
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

theorem ser_get (L : List (BitVec 32)) : ∀ k, k < 4 * L.length →
    (serialize L).getD k 0 = (L.getD (k / 4) 0).extractLsb' (8 * (k % 4)) 8 := by
  induction L with
  | nil => intro k hk; simp at hk
  | cons w ws ih =>
    intro k hk
    rw [serialize_cons]
    by_cases h4 : k < 4
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [le4]; omega)]
      simp [le4, h4, Nat.div_eq_of_lt h4, Nat.mod_eq_of_lt h4]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [le4]; omega)]
      simp only [le4, List.length_map, List.length_range]
      rw [← List.getD_eq_getElem?_getD, ih (k - 4) (by simp at hk; omega)]
      have e1 : k / 4 = (k - 4) / 4 + 1 := by omega
      have e2 : k % 4 = (k - 4) % 4 := by omega
      rw [e1, e2]; rfl

theorem blk_len (key nonce : List (BitVec 8)) (c : BitVec 32) : (chacha20Block key c nonce).length = 64 := by
  have hs : ∀ l, (serialize l).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons w ws ih => rw [serialize_cons, List.length_append, ih]; simp [le4]; omega
  rw [block_eq, hs, List.length_zipWith, iter_len _ _ (initState_len _ _ _), initState_len]; rfl

theorem enc_drop (key nonce P : List (BitVec 8)) (ctr : BitVec 32) : ∀ i, 64 * i ≤ P.length →
    (chacha20Encrypt key ctr nonce P).drop (64 * i) = chacha20Encrypt key (ctr + BitVec.ofNat 32 i) nonce (P.drop (64 * i)) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have hne : P.drop (64 * i) ≠ [] := by
      intro e; have := congrArg List.length e; simp at this; omega
    rw [show 64 * (i + 1) = 64 * i + 64 by omega, ← List.drop_drop, ih (by omega), enc_cons _ _ _ _ hne,
      List.drop_left' (xorBytes_len _ _ (by rw [blk_len]; simp) |>.trans (by simp; omega)), List.drop_drop]
    congr 1
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem rbD (m : Memory) (a : BitVec 64) (len j : Nat) (h : j < len) :
    (readBytes m a len).getD j 0 = m.read8 (a + BitVec.ofNat 64 j) := by
  rw [← List.getElem_eq_getD (h := by rw [len_rb]; exact h) 0]
  simp [readBytes]

theorem pk_byte (a b : BitVec 32) (c : Nat) (hc : c < 8) : (pk a b).extractLsb' (8 * c) 8 =
    if c < 4 then a.extractLsb' (8 * c) 8 else b.extractLsb' (8 * (c - 4)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold pk
  split
  · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
    rw [if_pos (by omega)]
  · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
    rw [if_neg (by omega)]; congr 1; omega

/-- The bytes of a full block: what the stores do to the output, the input still to come and the
frame. -/
theorem blk_mem (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {i : Nat} {V : Vw} (h : Sh (E b) F lo out inp n key nonce P ctr i V) (hge : 64 ≤ n - 64 * i)
    (D : Nat → BitVec 64)
    (hD : ∀ j, j < 8 → D j = sw (ks key nonce (ctr + BitVec.ofNat 32 i)) j ^^^
      V.m.read64 (adr (inp + BitVec.ofNat 64 (64 * i)) j)) :
    Wrote (Ar F lo out n) (E b).mem (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D) ∧
    (∀ q, q < 12 → (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D).read64 (F + BitVec.ofNat 64 (64 + 8 * q))
      = sav (E b) q) ∧
    readBytes (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D) out (64 * (i + 1))
      = (chacha20Encrypt key ctr nonce P).take (64 * (i + 1)) ∧
    readBytes (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D) (inp + BitVec.ofNat 64 (64 * (i + 1))) (n - 64 * (i + 1))
      = P.drop (64 * (i + 1)) := by
  obtain ⟨O, hO⟩ : ∃ O, O = out + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  rw [← hO]
  have hlt := h.lt
  have hon := X.on
  have hin := X.inn
  obtain ⟨A, hA⟩ : ∃ A : BitVec 64 → Prop, A = fun x => ∃ c, c < 64 ∧ x = O + BitVec.ofNat 64 c := ⟨_, rfl⟩
  have Otn : ∀ c, c < 64 → (O + BitVec.ofNat 64 c).toNat = out.toNat + 64 * i + c := fun c hc => by
    rw [hO, Cx.fadd_q809l, toNat_add_of_q809l _ _ (by omega)]; omega
  have Ain : ∀ x, A x → InBuf (out, n) x := fun x hx => by
    rw [hA] at hx; obtain ⟨c, hc, rfl⟩ := hx
    show out.toNat ≤ _ ∧ _ < out.toNat + n
    rw [Otn c hc]; omega
  have WA : ∀ k, k ≤ 8 → Wrote A V.m (wpre V.m O D k) ∧ ∀ j, j < 8 → RwN (wpre V.m O D k) (adr O j) 8 := by
    intro k hk
    have base : ∀ j, j < 8 → RwN V.m (adr O j) 8 := fun j hj c hc => by
      rw [adr_eq _ _ hj, Cx.fadd_q809l]
      exact h.frm.w.isRw (X.rwo b _ (Ain _ (by rw [hA]; exact ⟨_, by omega, rfl⟩)))
    induction k with
    | zero => exact ⟨Wrote.refl_q809l _ _, base⟩
    | succ k ih =>
      have ih := ih (by omega)
      have w := ih.1.trans_q809l (Wrote.w64_q809l (D k) (fun c hc => by
        rw [adr_eq _ _ (by omega), Cx.fadd_q809l, hA]; exact ⟨_, by omega, rfl⟩) (ih.2 k (by omega)))
      exact ⟨w, fun j hj c hc => w.isRw (base j hj c hc)⟩
  have W8 := (WA 8 le_rfl).1
  refine ⟨h.frm.w.trans_q809l (W8.mono fun x hx => Or.inl (Ain x hx)), fun q hq => ?_, ?_, ?_⟩
  · show (wpre V.m O D 8).read64 _ = _
    rw [read64_congr_q809l (P := fun x => ¬ A x) (fun x hx => W8.rd x hx) _ ?_]
    · exact h.frm.sv q hq
    · intro c hc hx
      rw [Cx.fadd_q809l] at hx
      exact X.nso _ (Ain _ hx) (X.stk _ (by omega))
  · show readBytes (wpre V.m O D 8) _ _ = _
    rw [show 64 * (i + 1) = 64 * i + 64 by omega, rb_add, List.take_add, ← hO]
    congr 1
    · rw [← h.outm]
      unfold readBytes
      refine List.map_congr_left fun c hc => W8.rd _ ?_
      have hc := List.mem_range.mp hc
      rw [hA]; rintro ⟨c', hc', e⟩
      have := congrArg BitVec.toNat e
      rw [Otn c' hc', toNat_add_of_q809l _ _ (by omega)] at this; omega
    · have hQ : P.drop (64 * i) ≠ [] := by
        intro e; have := congrArg List.length e; simp [h.plen] at this; omega
      have hQl : 64 ≤ (P.drop (64 * i)).length := by simp [h.plen]; omega
      rw [enc_drop _ _ _ _ i (by rw [h.plen]; omega), enc_cons _ _ _ _ hQ,
        List.take_left' (xorBytes_len _ _ (by rw [blk_len]; simp) |>.trans (by rw [List.length_take]; omega))]
      apply List.ext_getElem
      · rw [len_rb, xorBytes_len _ _ (by rw [blk_len]; simp), List.length_take]; omega
      intro c h1 h2
      rw [len_rb] at h1
      simp only [readBytes, List.getElem_map, List.getElem_range, xorBytes, List.getElem_zipWith]
      rw [rd_wpre _ _ _ c h1 8 le_rfl, if_pos (by omega), hD _ (by omega), BitVec.extractLsb'_xor,
        ext_read64_q809l _ _ _ (by omega), adr_eq _ _ (by omega), Cx.fadd_q809l, Cx.fadd_q809l,
        show 64 * i + (8 * (c / 8) + c % 8) = 64 * i + c by omega]
      have hq : (List.drop (64 * i) P).getD c 0 = V.m.read8 (inp + BitVec.ofNat 64 (64 * i + c)) := by
        rw [← h.inm, rbD _ _ _ _ (by omega), Cx.fadd_q809l]
      have key8 : ∀ L : List (BitVec 32), (sw L (c / 8)).extractLsb' (8 * (c % 8)) 8 =
          (L.getD (c / 4) 0).extractLsb' (8 * (c % 4)) 8 := by
        intro L
        unfold sw
        rw [pk_byte _ _ _ (by omega)]
        split
        · rw [show 2 * (c / 8) = c / 4 by omega, show c % 8 = c % 4 by omega]
        · rw [show 2 * (c / 8) + 1 = c / 4 by omega, show c % 8 - 4 = c % 4 by omega]
      rw [List.getElem_take, List.getElem_eq_getD 0, hq, List.getElem_eq_getD 0, block_eq,
        ser_get _ c (by rw [List.length_zipWith, iter_len _ _ (initState_len _ _ _), initState_len]; omega),
        key8]
      exact BitVec.xor_comm _ _
  · show readBytes (wpre V.m O D 8) _ _ = _
    have e : readBytes (wpre V.m O D 8) (inp + BitVec.ofNat 64 (64 * (i + 1))) (n - 64 * (i + 1)) =
        readBytes V.m (inp + BitVec.ofNat 64 (64 * (i + 1))) (n - 64 * (i + 1)) := by
      unfold readBytes
      refine List.map_congr_left fun c hc => W8.rd _ ?_
      have hc := List.mem_range.mp hc
      rw [hA]; rintro ⟨c', hc', e⟩
      have t1 : (inp + BitVec.ofNat 64 (64 * (i + 1)) + BitVec.ofNat 64 c).toNat = inp.toNat + 64 * (i + 1) + c := by
        rw [Cx.fadd_q809l, toNat_add_of_q809l _ _ (by omega)]; omega
      rcases X.sod with hs | hd
      · have := congrArg BitVec.toNat e
        rw [t1, Otn c' hc'] at this
        simp only at hs; rw [hs] at this; omega
      · refine hd (O + BitVec.ofNat 64 c') ?_ ?_
        · exact Ain _ (by rw [hA]; exact ⟨c', hc', rfl⟩)
        · rw [← e]; show inp.toNat ≤ _ ∧ _ < inp.toNat + n
          rw [t1]; omega
    rw [e, show 64 * (i + 1) = 64 * i + 64 by omega, ← Cx.fadd_q809l, show n - (64 * i + 64) = (n - 64 * i) - 64 by omega]
    rw [← slice_rb _ _ (n - 64 * i) 64 _ (by omega), h.inm, List.drop_drop, List.take_of_length_le]
    simp [h.plen]; omega

theorem sw_ctr (K N : List (BitVec 8)) (c c' : BitVec 32) (q : Nat) (hq : q < 8) (h6 : q ≠ 6) :
    sw (initState K c N) q = sw (initState K c' N) q := by
  rw [initState_eq, initState_eq]
  obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | rfl

theorem Sh.congr {E0 : State} {key nonce P : List (BitVec 8)} {ctr : BitVec 32} {i : Nat} {V V' : Vw}
    (h : Sh E0 F lo out inp n key nonce P ctr i V) (hm : V'.m = V.m) (hsp : V'.sp = V.sp) (hv : V'.v = V.v)
    (h0 : V'.r 0#5 = V.r 0#5) (h1 : V'.r 1#5 = V.r 1#5) (h29 : V'.r 29#5 = V.r 29#5)
    (h31 : V'.r 31#5 = V.r 31#5) : Sh E0 F lo out inp n key nonce P ctr i V' :=
  ⟨⟨h29.trans h.frm.x29, hsp.trans h.frm.sp, fun q hq => by rw [hm]; exact h.frm.sv q hq,
    h31.trans h.frm.r31, fun j a c => by rw [hv]; exact h.frm.v j a c, by rw [hm]; exact h.frm.w⟩,
    h0.trans h.x0, h1.trans h.x1, h.lt, h.plen, h.nw, by rw [hm]; exact h.outm, by rw [hm]; exact h.inm⟩

theorem tr8 (a c : BitVec 8) :
    BitVec.truncate 8 (zx (lo32 ((a.zeroExtend 64 : BitVec 64)) ^^^ lo32 ((c.zeroExtend 64 : BitVec 64)))) = a ^^^ c := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [zx, lo32, hj]

theorem tmW (X : Cx E F lo out inp n) (b : Bool) (i r : Nat) (hr : r = n - 64 * i) (hr64 : r < 64) (hlt : 64 * i < n)
    (m0 : Memory) (hm0 : Wrote (Ar F lo out n) (E b).mem m0) :
    ∀ j, j ≤ r → Wrote (Ar F lo out n) (E b).mem
      (tm m0 (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F j) := by
  have inO : ∀ j, j < r → InBuf (out, n) (out + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [Cx.fadd_q809l]; show out.toNat ≤ _ ∧ _ < out.toNat + n
    rw [toNat_add_of_q809l _ _ (by have := X.on; omega)]; omega
  intro j hj
  induction j with
  | zero => exact hm0
  | succ j ih =>
    have ih := ih (by omega)
    exact ih.trans_q809l (Wrote.w8 _ (Or.inl (inO j (by omega))) (ih.isRw (X.rwo b _ (inO j (by omega)))))

theorem wpreW (X : Cx E F lo out inp n) (b : Bool) (m : Memory) (D : Nat → BitVec 64)
    (hm : Wrote (Ar F lo out n) (E b).mem m) : ∀ k, k ≤ 8 → Wrote (Ar F lo out n) (E b).mem (wpre m F D k) ∧
      ∀ j, j < 8 → RwN (wpre m F D k) (adr F j) 8 := by
  intro k hk
  induction k with
  | zero => exact ⟨hm, fun j hj => by rw [adr_eq _ _ hj]; exact X.frw_q809l hm _ 8 (by omega)⟩
  | succ k ih =>
    have ih := ih (by omega)
    have w := ih.1.trans_q809l (Wrote.w64_q809l (D k) (fun c hc => by
      rw [adr_eq _ _ (by omega), Cx.fadd_q809l]; exact X.fin _ (by omega)) (ih.2 k (by omega)))
    exact ⟨w, fun j hj => by rw [adr_eq _ _ hj]; exact X.frw_q809l w _ 8 (by omega)⟩

theorem rd_wpre_out (m : Memory) (F : BitVec 64) (D : Nat → BitVec 64) (x : BitVec 64)
    (hx : ∀ k, k < 64 → x ≠ F + BitVec.ofNat 64 k) : ∀ t, t ≤ 8 → (wpre m F D t).read8 x = m.read8 x := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    show ((wpre m F D t).write64 (adr F t) (D t)).read8 _ = _
    rw [adr_eq _ _ (by omega), read8_write64_off_q809l, ih (by omega)]
    unfold Off
    apply Classical.byContradiction
    intro hlt
    refine hx (8 * t + (x - (F + BitVec.ofNat 64 (8 * t))).toNat) (by omega) ?_
    rw [← Cx.fadd_q809l, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega

theorem tm_rd' (m0 : Memory) (O I K x : BitVec 64) :
    ∀ t, (∀ j, j < t → x ≠ O + BitVec.ofNat 64 j) → (tm m0 O I K t).read8 x = m0.read8 x := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    show ((tm m0 O I K t).write8 _ _).read8 x = _
    rw [read8_write8, if_neg (h t (by omega)), ih (fun j hj => h j (by omega))]

theorem tm_val (m0 : Memory) (O I K : BitVec 64) (j : Nat) (hj : j < 64) :
    ∀ t, j < t → t ≤ 64 → O.toNat + t ≤ 2 ^ 64 → (tm m0 O I K t).read8 (O + BitVec.ofNat 64 j) =
      (tm m0 O I K j).read8 (I + BitVec.ofNat 64 j) ^^^ (tm m0 O I K j).read8 (K + BitVec.ofNat 64 j) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro h1 h2 hO
    show ((tm m0 O I K t).write8 _ _).read8 _ = _
    rw [read8_write8]
    by_cases e : j = t
    · subst e; rw [if_pos rfl]
    · rw [if_neg, ih (by omega) (by omega) (by omega)]
      intro e2
      have := congrArg BitVec.toNat e2
      rw [toNat_add_of_q809l _ _ (by omega), toNat_add_of_q809l _ _ (by omega)] at this
      omega

/-- The bytes of the tail: the keystream block on the stack, the output bytes, the scrub. -/
theorem tail_mem (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {i : Nat} {V : Vw} (h : TL (E b) F lo out inp n key nonce P ctr i V) :
    Wrote (Ar F lo out n) (E b).mem (wpre (tm (wpre V.m F (sw (ks key nonce (ctr + BitVec.ofNat 32 i))) 8)
      (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F (n - 64 * i)) F (fun _ => 0#64) 8) ∧
    (∀ q, q < 12 → (wpre (tm (wpre V.m F (sw (ks key nonce (ctr + BitVec.ofNat 32 i))) 8)
      (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F (n - 64 * i)) F (fun _ => 0#64) 8).read64
        (F + BitVec.ofNat 64 (64 + 8 * q)) = sav (E b) q) ∧
    readBytes (wpre (tm (wpre V.m F (sw (ks key nonce (ctr + BitVec.ofNat 32 i))) 8)
      (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F (n - 64 * i)) F (fun _ => 0#64) 8) out n
      = chacha20Encrypt key ctr nonce P := by
  obtain ⟨r, hr⟩ : ∃ r, r = n - 64 * i := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = out + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = inp + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = sw (ks key nonce (ctr + BitVec.ofNat 32 i)) := ⟨_, rfl⟩
  rw [← hr, ← hO, ← hI, ← hK]
  have hlt := h.sh.lt
  have hr64 : r < 64 := hr ▸ h.last
  have hon := X.on
  have hin := X.inn
  have hfs := X.fsz
  have W1 := (wpreW X b V.m K h.sh.frm.w 8 le_rfl).1
  have W2 := tmW X b i r hr hr64 hlt _ W1 r le_rfl
  rw [← hO, ← hI] at W2
  have W3 := (wpreW X b _ (fun _ => 0#64) W2 8 le_rfl).1
  -- the stack and the buffers apart
  have outT : ∀ c, c < n → (out + BitVec.ofNat 64 c).toNat = out.toNat + c := fun c hc => toNat_add_of_q809l _ _ (by omega)
  have Ot : ∀ j, j < 64 → O + BitVec.ofNat 64 j = out + BitVec.ofNat 64 (64 * i + j) := fun j hj => by rw [hO, Cx.fadd_q809l]
  have It : ∀ j, j < 64 → I + BitVec.ofNat 64 j = inp + BitVec.ofNat 64 (64 * i + j) := fun j hj => by rw [hI, Cx.fadd_q809l]
  have inOut : ∀ c, c < n → InBuf (out, n) (out + BitVec.ofNat 64 c) := fun c hc => by
    show out.toNat ≤ _ ∧ _ < out.toNat + n; rw [outT c hc]; omega
  have inInp : ∀ c, c < n → InBuf (inp, n) (inp + BitVec.ofNat 64 c) := fun c hc => by
    show inp.toNat ≤ _ ∧ _ < inp.toNat + n; rw [toNat_add_of_q809l _ _ (by omega)]; omega
  have stkNe : ∀ c k, c < n → k < 160 → out + BitVec.ofNat 64 c ≠ F + BitVec.ofNat 64 k := fun c k hc hk e =>
    X.nso _ (inOut c hc) (e ▸ X.stk k hk)
  have stkNeI : ∀ c k, c < n → k < 160 → inp + BitVec.ofNat 64 c ≠ F + BitVec.ofNat 64 k := fun c k hc hk e =>
    X.nsi _ (inInp c hc) (e ▸ X.stk k hk)
  have Ftn : ∀ k, k < 160 → (F + BitVec.ofNat 64 k).toNat = F.toNat + k := fun k hk => toNat_add_of_q809l _ _ (by omega)
  refine ⟨W3, fun q hq => ?_, ?_⟩
  · -- the saved registers
    show (wpre _ F _ 8).read64 _ = _
    rw [read64_congr_q809l (P := fun a => ∃ k, 64 ≤ k ∧ k < 160 ∧ a = F + BitVec.ofNat 64 k) (m := V.m) ?_ _ ?_]
    · exact h.sh.frm.sv q hq
    · rintro a ⟨k, hk1, hk2, rfl⟩
      rw [rd_wpre_out _ _ _ _ (fun k' hk' e => by
          have := congrArg BitVec.toNat e; rw [Ftn k hk2, Ftn k' (by omega)] at this; omega) 8 le_rfl,
        tm_rd' _ _ _ _ _ r (fun j hj e => stkNe (64 * i + j) k (by omega) hk2 (by rw [← Ot j (by omega)]; exact e.symm)),
        rd_wpre_out _ _ _ _ (fun k' hk' e => by
          have := congrArg BitVec.toNat e; rw [Ftn k hk2, Ftn k' (by omega)] at this; omega) 8 le_rfl]
    · intro c hc; rw [Cx.fadd_q809l]; exact ⟨_, by omega, by omega, rfl⟩
  · have hn : n = 64 * i + r := by omega
    have hQ : P.drop (64 * i) ≠ [] := by
      intro e; have := congrArg List.length e; simp [h.sh.plen] at this; omega
    have hQl : (P.drop (64 * i)).length = r := by simp [h.sh.plen]; omega
    have Otn : ∀ j, j < r → (O + BitVec.ofNat 64 j).toNat = out.toNat + 64 * i + j := fun j hj => by
      rw [Ot j (by omega), outT _ (by omega)]; omega
    have Itn : ∀ j, j < r → (I + BitVec.ofNat 64 j).toNat = inp.toNat + 64 * i + j := fun j hj => by
      rw [It j (by omega), toNat_add_of_q809l _ _ (by omega)]; omega
    rw [← List.take_append_drop (64 * i) (chacha20Encrypt key ctr nonce P), ← h.sh.outm]
    conv_lhs => rw [hn]
    rw [rb_add]
    congr 1
    · unfold readBytes
      refine List.map_congr_left fun c hc => ?_
      have hc := List.mem_range.mp hc
      rw [rd_wpre_out _ _ _ _ (fun k hk => stkNe c k (by omega) (by omega)) 8 le_rfl,
        tm_rd' _ _ _ _ _ r (fun j hj e => by
          have := congrArg BitVec.toNat e; rw [Otn j (by omega), outT c (by omega)] at this; omega),
        rd_wpre_out _ _ _ _ (fun k hk => stkNe c k (by omega) (by omega)) 8 le_rfl]
    · rw [← hO, enc_drop _ _ _ _ i (by rw [h.sh.plen]; omega), enc_cons _ _ _ _ hQ,
        List.drop_of_length_le (l := P.drop (64 * i)) (by rw [hQl]; omega), enc_nil, List.append_nil,
        List.take_of_length_le (l := P.drop (64 * i)) (by rw [hQl]; omega)]
      apply List.ext_getElem
      · rw [len_rb, xorBytes_len _ _ (by rw [blk_len]; omega), hQl]
      intro j h1 h2
      rw [len_rb] at h1
      simp only [readBytes, List.getElem_map, List.getElem_range, xorBytes, List.getElem_zipWith]
      have OF : ∀ j' k, j' < r → k < 160 → O + BitVec.ofNat 64 j' ≠ F + BitVec.ofNat 64 k := fun j' k hj hk => by
        rw [Ot j' (by omega)]; exact stkNe _ k (by omega) hk
      have IF : ∀ k, k < 160 → I + BitVec.ofNat 64 j ≠ F + BitVec.ofNat 64 k := fun k hk => by
        rw [It j (by omega)]; exact stkNeI _ k (by omega) hk
      have IO : ∀ j', j' < j → I + BitVec.ofNat 64 j ≠ O + BitVec.ofNat 64 j' := fun j' hj' e => by
        rcases X.sod with hs | hd
        · simp only at hs
          have := congrArg BitVec.toNat e
          rw [Itn j (by omega), Otn j' (by omega), hs] at this; omega
        · refine hd (O + BitVec.ofNat 64 j') ?_ ?_
          · show out.toNat ≤ _ ∧ _ < out.toNat + n; rw [Otn j' (by omega)]; omega
          · rw [← e]; show inp.toNat ≤ _ ∧ _ < inp.toNat + n; rw [Itn j (by omega)]; omega
      rw [rd_wpre_out _ _ _ _ (fun k hk => OF j k h1 (by omega)) 8 le_rfl,
        tm_val _ _ _ _ j (by omega) r h1 (by omega) (by rw [hO, toNat_add_of_q809l _ _ (by omega)]; omega),
        tm_rd' _ _ _ _ _ j IO,
        tm_rd' _ _ _ _ _ j (fun j' hj' e => OF j' j (by omega) (by omega) e.symm),
        rd_wpre_out _ _ _ _ (fun k hk => IF k (by omega)) 8 le_rfl,
        rd_wpre _ _ _ j (by omega) 8 le_rfl, if_pos (by omega)]
      have hq : (List.drop (64 * i) P).getD j 0 = V.m.read8 (I + BitVec.ofNat 64 j) := by
        rw [← h.sh.inm, rbD _ _ _ _ (by omega), ← hI]
      have key8 : ∀ L : List (BitVec 32), (sw L (j / 8)).extractLsb' (8 * (j % 8)) 8 =
          (L.getD (j / 4) 0).extractLsb' (8 * (j % 4)) 8 := by
        intro L
        unfold sw
        rw [pk_byte _ _ _ (by omega)]
        split
        · rw [show 2 * (j / 8) = j / 4 by omega, show j % 8 = j % 4 by omega]
        · rw [show 2 * (j / 8) + 1 = j / 4 by omega, show j % 8 - 4 = j % 4 by omega]
      rw [List.getElem_eq_getD 0, hq, List.getElem_eq_getD 0, block_eq,
        ser_get _ j (by rw [List.length_zipWith, iter_len _ _ (initState_len _ _ _), initState_len]; omega),
        hK, key8]
      rfl


end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q794N.Vec
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: 128-bit vector registers as four 32-bit lanes

`ln x j` is lane `j` of `x`, `P4 a b c d` the vector with lanes `a b c d`. The vector operations of
`ChaCha20_ctr32_neon` / `ChaCha20_512_neon` in lane form, and their `execInstPure` equations on the
`Vw`/`mk` view.
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

theorem toNat_P4 (a b c d : BitVec 32) :
    (P4 a b c d).toNat = a.toNat + 2 ^ 32 * b.toNat + 2 ^ 64 * c.toNat + 2 ^ 96 * d.toNat := by
  simp only [P4, toNat_append']; omega

theorem toNat_ln (x : BitVec 128) (j : Nat) : (ln x j).toNat = x.toNat / 2 ^ (32 * j) % 2 ^ 32 := by
  simp [ln, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

@[simp] theorem ln_P4_0 (a b c d : BitVec 32) : ln (P4 a b c d) 0 = a := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_1 (a b c d : BitVec 32) : ln (P4 a b c d) 1 = b := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_2 (a b c d : BitVec 32) : ln (P4 a b c d) 2 = c := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_3 (a b c d : BitVec 32) : ln (P4 a b c d) 3 = d := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega

theorem P4_eta (x : BitVec 128) : P4 (ln x 0) (ln x 1) (ln x 2) (ln x 3) = x := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_P4, toNat_ln, toNat_ln, toNat_ln, toNat_ln]
  have := x.isLt
  norm_num; omega

theorem P4_ext {x y : BitVec 128} (h0 : ln x 0 = ln y 0) (h1 : ln x 1 = ln y 1) (h2 : ln x 2 = ln y 2)
    (h3 : ln x 3 = ln y 3) : x = y := by
  rw [← P4_eta x, ← P4_eta y, h0, h1, h2, h3]

/-! ## Lane extraction from the semantics' masks and shifts -/

theorem M32 : (4294967295#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 32 - 1) := rfl

theorem lnM (x : BitVec 128) (a : Nat) : x >>> (a * 32) &&& 4294967295#128 = ze (ln x a) := by
  apply BitVec.eq_of_toNat_eq
  rw [M32, BitVec.toNat_and, BitVec.toNat_ofNat, ze, BitVec.toNat_setWidth, toNat_ln,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 < 2 ^ 128),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm a 32]
  have : x.toNat / 2 ^ (32 * a) % 2 ^ 32 < 2 ^ 128 := by omega
  rw [Nat.mod_eq_of_lt this]

theorem toNat_ze (a : BitVec 32) : (ze a).toNat = a.toNat := by
  simp only [ze, BitVec.toNat_setWidth]; have := a.isLt; omega

theorem ze_add (a b : BitVec 32) : ze a + ze b &&& 4294967295#128 = ze (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [M32, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_add, toNat_ze, toNat_ze, toNat_ze,
    BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 < 2 ^ 128), Nat.and_two_pow_sub_one_eq_mod]
  have := a.isLt; have := b.isLt
  omega

theorem ze_sub (a b : BitVec 32) : ze a - ze b &&& 4294967295#128 = ze (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [M32, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_sub, toNat_ze, toNat_ze, toNat_ze,
    BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 < 2 ^ 128), Nat.and_two_pow_sub_one_eq_mod]
  have := a.isLt; have := b.isLt
  omega

theorem mbit (i : Nat) (hi : i < 128) : (4294967295#128).getLsbD i = decide (i < 32) := by
  rw [show (4294967295#128 : BitVec 128) = (BitVec.allOnes 32).zeroExtend 128 from rfl,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : i < 32 <;> simp [h, hi]

theorem ze_shr (a : BitVec 32) (k : Nat) : ze a >>> k &&& 4294967295#128 = ze (a >>> k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : (4294967295#128).getLsbD i = decide (i < 32) := mbit i hi
  simp only [BitVec.getLsbD_and, m, ze, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
    intro h2; by_contra h3; rw [BitVec.getLsbD_of_ge a _ (by omega)] at h2; exact absurd h2 (by simp)
  · simp [h]
    intro _; exact BitVec.getLsbD_of_ge a _ (by omega)

theorem ze_shl (a : BitVec 32) (k : Nat) : ze a <<< k &&& 4294967295#128 = ze (a <<< k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : (4294967295#128).getLsbD i = decide (i < 32) := mbit i hi
  simp only [BitVec.getLsbD_and, m, ze, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 32
  · simp [h, hi, show i - k < 128 by omega]
  · simp [h]

theorem comb (a b c d : BitVec 32) :
    ze a ||| ze b <<< 32 ||| ze c <<< 64 ||| ze d <<< 96 = P4 a b c d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ze, P4, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append]
  rcases (show i < 32 ∨ (32 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 96) ∨ (96 ≤ i ∧ i < 128) by omega) with h | h | h | h
  · simp [hi, h, show i < 64 by omega, show i < 96 by omega]
  · simp [hi, show ¬ i < 32 by omega, show i < 64 by omega, show i < 96 by omega, show i - 32 < 128 by omega,
      BitVec.getLsbD_of_ge a i (by omega), show i - 32 < 32 by omega]
  · simp [hi, show ¬ i < 32 by omega, show ¬ i < 64 by omega, show i < 96 by omega, show i - 32 < 128 by omega,
      show i - 64 < 128 by omega, BitVec.getLsbD_of_ge a i (by omega), BitVec.getLsbD_of_ge b (i - 32) (by omega),
      show ¬ i - 32 < 32 by omega, show i - 64 < 32 by omega, show i - 32 - 32 = i - 64 by omega]
  · simp [hi, show ¬ i < 32 by omega, show ¬ i < 64 by omega, show ¬ i < 96 by omega, show i - 32 < 128 by omega,
      show i - 64 < 128 by omega, show i - 96 < 128 by omega, BitVec.getLsbD_of_ge a i (by omega),
      BitVec.getLsbD_of_ge b (i - 32) (by omega), BitVec.getLsbD_of_ge c (i - 64) (by omega),
      show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega, show i - 32 - 32 - 32 = i - 96 by omega]

/-- `SLI` on one lane: the shifted source over the destination's low `k` bits. -/
theorem ze_sli (u v : BitVec 32) (k : Nat) (hk : k < 32) :
    (ze u &&& ~~~((BitVec.allOnes (32 - k)).zeroExtend 128 <<< k) |||
      (ze v <<< k &&& 4294967295#128 &&& ((BitVec.allOnes (32 - k)).zeroExtend 128 <<< k))) &&& 4294967295#128
      = ze ((u &&& ~~~(BitVec.allOnes 32 <<< k)) ||| v <<< k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : (4294967295#128).getLsbD i = decide (i < 32) := mbit i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, m, ze, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  by_cases h : i < 32
  · by_cases h2 : i < k
    · simp [h, hi, h2]
    · simp [h, hi, h2, show i - k < 32 - k by omega, show i - k < 128 by omega, show i - k < 32 by omega]
  · simp [h]

/-! ## The lane-wise operations -/

theorem fold4 (F : Nat → BitVec 128) :
    List.foldl (fun b a => b ||| F a <<< (a * 32)) 0#128 (List.range' 0 4)
      = F 0 ||| F 1 <<< 32 ||| F 2 <<< 64 ||| F 3 <<< 96 := by
  simp [List.range', List.foldl]

/-! ## `execInstPure` in lane form -/

section
variable (E : State) (V : Vw) (pc : BitVec 64) (rm rn rd : BitVec 5)

theorem vx_add : execInstPure (.simdThreeSame true false 2#2 rm 0x10#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (vadd (V.v rn) (V.v rm))) (pc + 4#64) := by
  simp [execInstPure, zipSimdLanes]
  rw [fold4 (fun a => (CpuState.readVReg128 (mk E V pc) rn >>> (a * 32) &&& 4294967295#128) +
    (CpuState.readVReg128 (mk E V pc) rm >>> (a * 32) &&& 4294967295#128) &&& 4294967295#128)]
  simp only [lnM, ze_add, comb]
  rfl

theorem vx_sub : execInstPure (.simdThreeSame true true 2#2 rm 0x10#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (vsub (V.v rn) (V.v rm))) (pc + 4#64) := by
  simp [execInstPure, zipSimdLanes]
  rw [fold4 (fun a => (CpuState.readVReg128 (mk E V pc) rn >>> (a * 32) &&& 4294967295#128) -
    (CpuState.readVReg128 (mk E V pc) rm >>> (a * 32) &&& 4294967295#128) &&& 4294967295#128)]
  simp only [lnM, ze_sub, comb]
  rfl

theorem vx_eor : execInstPure (.simdThreeSame true true 0#2 rm 3#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (V.v rn ^^^ V.v rm)) (pc + 4#64) := by
  simp [execInstPure]; rfl

theorem vx_mov : execInstPure (.simdThreeSame true false 2#2 rn 3#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (V.v rn)) (pc + 4#64) := by
  simp [execInstPure]; rfl

theorem vx_shr (immh : BitVec 4) (immb : BitVec 3) (k : Nat) (h : (immh, immb, k) ∈
    [(0x4#4, 0x7#3, 25), (0x5#4, 0x0#3, 24), (0x5#4, 0x4#3, 20), (0x7#4, 0x6#3, 2)]) :
    execInstPure (.simdImmShift true true immh immb 0x00#5 rn rd) (mk E V pc)
      = mk E (setVr V rd (vshr (V.v rn) k)) (pc + 4#64) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp [execInstPure, mapSimdLanes]
    rw [fold4]
    simp only [lnM, ze_shr, comb]
    rfl

theorem vx_shl (immh : BitVec 4) (immb : BitVec 3) (k : Nat) (h : (immh, immb, k) ∈
    [(0x4#4, 0x1#3, 1), (0x4#4, 0x2#3, 2)]) :
    execInstPure (.simdImmShift true false immh immb 0x0a#5 rn rd) (mk E V pc)
      = mk E (setVr V rd (vshl (V.v rn) k)) (pc + 4#64) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp [execInstPure, mapSimdLanes]
    rw [fold4]
    simp only [lnM, ze_shl, comb]
    rfl

theorem vx_sli (immh : BitVec 4) (immb : BitVec 3) (k : Nat) (h : (immh, immb, k) ∈
    [(0x4#4, 0x7#3, 7), (0x5#4, 0x0#3, 8), (0x5#4, 0x4#3, 12)]) :
    execInstPure (.simdImmShift true true immh immb 0x0a#5 rn rd) (mk E V pc)
      = mk E (setVr V rd (vsli (V.v rd) (V.v rn) k)) (pc + 4#64) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp [execInstPure, zipSimdLanes]
    rw [show (340282366920938463463374607427473244287#128 : BitVec 128) =
      ~~~((BitVec.allOnes (32 - 7)).zeroExtend 128 <<< 7) by decide,
      show (4294967168#128 : BitVec 128) = (BitVec.allOnes (32 - 7)).zeroExtend 128 <<< 7 by decide, fold4]
    simp only [lnM, ze_sli _ _ 7 (by omega), comb]
    rfl
  · simp [execInstPure, zipSimdLanes]
    rw [show (340282366920938463463374607427473244415#128 : BitVec 128) =
      ~~~((BitVec.allOnes (32 - 8)).zeroExtend 128 <<< 8) by decide,
      show (4294967040#128 : BitVec 128) = (BitVec.allOnes (32 - 8)).zeroExtend 128 <<< 8 by decide, fold4]
    simp only [lnM, ze_sli _ _ 8 (by omega), comb]
    rfl
  · simp [execInstPure, zipSimdLanes]
    rw [show (340282366920938463463374607427473248255#128 : BitVec 128) =
      ~~~((BitVec.allOnes (32 - 12)).zeroExtend 128 <<< 12) by decide,
      show (4294963200#128 : BitVec 128) = (BitVec.allOnes (32 - 12)).zeroExtend 128 <<< 12 by decide, fold4]
    simp only [lnM, ze_sli _ _ 12 (by omega), comb]
    rfl

end

theorem rev16 (w : BitVec 32) :
    List.foldl (fun b a => b ||| (w >>> (a * 16) &&& 65535#32) <<< ((1 - a) * 16)) 0#32 (List.range' 0 2)
      = w.rotateLeft 16 := by
  simp only [List.range', List.foldl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : ∀ j, (65535#32).getLsbD j = decide (j < 16) := by
    intro j
    rw [show (65535#32 : BitVec 32) = (BitVec.allOnes 16).zeroExtend 32 from rfl,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    by_cases h : j < 16 <;> simp [h]; omega
  rw [BitVec.getLsbD_rotateLeft]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_zero, Bool.false_or, m]
  by_cases h : i < 16
  · have e1 : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < (1 - 0) * 16) = true := by simp; omega
    have e3 : decide (i < (1 - 1) * 16) = false := by simp
    have e4 : decide (i - (1 - 1) * 16 < 16) = true := by simp; omega
    rw [e1, e2, e3, e4]
    simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or, Bool.not_false, Bool.and_true,
      cond_true, cond_false, Bool.or_false, Bool.and_false]
    rfl
  · have e1 : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < (1 - 0) * 16) = false := by simp; omega
    have e3 : decide (i < (1 - 1) * 16) = false := by simp
    have e4 : decide (i - (1 - 1) * 16 < 16) = false := by simp; omega
    have e5 : decide (i - (1 - 0) * 16 < 16) = true := by simp; omega
    rw [e1, e2, e3, e4, e5]
    simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or, Bool.not_false, Bool.and_true,
      cond_true, cond_false, Bool.or_false, Bool.and_false]
    congr 1; omega

theorem ext_bit (x : BitVec 128) (j i : Nat) (hj : j < 4) (hi : i < 128) :
    (BitVec.setWidth 128 ((x ++ x) >>> (32 * j))).getLsbD i = x.getLsbD ((32 * j + i) % 128) := by
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases h : 32 * j + i < 128
  · simp [hi, h, Nat.mod_eq_of_lt h]
  · simp [hi, h]; congr 1; omega

theorem vext_bit (x : BitVec 128) (j i : Nat) (_hj : j < 4) (hi : i < 128) :
    (vext x j).getLsbD i = x.getLsbD ((32 * j + i) % 128) := by
  unfold vext P4 ln
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (show i < 32 ∨ (32 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 96) ∨ (96 ≤ i ∧ i < 128) by omega) with h | h | h | h
  · rw [if_pos (by omega)]; simp [show i < 32 by omega]; congr 1; omega
  · rw [if_neg (by omega), if_pos (by omega)]; simp [show i - 32 < 32 by omega]; congr 1; omega
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp [show i - 32 - 32 < 32 by omega]
    congr 1; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp [show i - 32 - 32 - 32 < 32 by omega]
    congr 1; omega

theorem ext_eq (x : BitVec 128) (j : Nat) (hj : j < 4) :
    BitVec.setWidth 128 ((x ++ x) >>> (32 * j)) = vext x j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ext_bit x j i hj hi, vext_bit x j i hj hi]

theorem ext1 (x : BitVec 128) : BitVec.setWidth 128 ((x ++ x) >>> 32) = vext x 1 := ext_eq x 1 (by omega)
theorem ext2 (x : BitVec 128) : BitVec.setWidth 128 ((x ++ x) >>> 64) = vext x 2 := ext_eq x 2 (by omega)
theorem ext3 (x : BitVec 128) : BitVec.setWidth 128 ((x ++ x) >>> 96) = vext x 3 := ext_eq x 3 (by omega)

section
variable (E : State) (V : Vw) (pc : BitVec 64) (rm rn rd : BitVec 5)

theorem vx_rev32 : execInstPure (.simdTwoRegMisc true true 1#2 0#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (vrot (V.v rn) 16)) (pc + 4#64) := by
  simp [execInstPure]
  simp only [rev16]
  rfl

theorem vx_ext (imm : BitVec 4) (j : Nat) (h : (imm, j) ∈ [(4#4, 1), (8#4, 2), (0xc#4, 3)]) :
    execInstPure (.simdExt true rn imm rn rd) (mk E V pc) = mk E (setVr V rd (vext (V.v rn) j)) (pc + 4#64) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp [execInstPure]
    first
      | (rw [ext1]; rfl)
      | (rw [ext2]; rfl)
      | (rw [ext3]; rfl)
end

/-- `ushr t, #(32 - k)` then `sli t, #k`: a rotation. -/
theorem sli_rot (u : BitVec 32) (k : Nat) (h0 : 0 < k) (hk : k < 32) :
    sliL (u >>> (32 - k)) u k = u.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold sliL
  rw [BitVec.getLsbD_rotateLeft]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight]
  by_cases h : i < k
  · have e : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < k % 32) = true := by simp; rw [Nat.mod_eq_of_lt hk]; omega
    simp only [e, e2, h, decide_true, Bool.not_true, Bool.and_false, Bool.true_and, Bool.not_false,
      Bool.and_true, Bool.false_and, Bool.or_false, cond_true]
    all_goals (try rw [Nat.mod_eq_of_lt hk])
  · have e : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < k % 32) = false := by simp; rw [Nat.mod_eq_of_lt hk]; omega
    have e3 : decide (i - k < 32) = true := by simp; omega
    simp only [e, e2, e3, h, decide_false, Bool.not_true, Bool.and_false, Bool.true_and, Bool.not_false,
      Bool.and_true, Bool.false_and, Bool.false_or, cond_false]
    all_goals (try rw [Nat.mod_eq_of_lt hk])

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Mix
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: straight-line blocks mixing 32-bit scalar ALU and NEON lane instructions

`vop` reads a vector instruction as a `VOp`; `mf` is the effect of a mixed instruction on the
`Vw` view; `kmix` steps through a block of them.
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem vexec (i : Instr) (o : VOp) (h : vop i = some o) (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure i (mk E V pc) = mk E ⟨V.r, V.sp, V.ps, V.m, o.f V.v⟩ (pc + 4#64) := by
  cases i <;> simp only [vop, reduceCtorEq] at h
  case simdThreeSame q u size rm opc rn rd =>
    split_ifs at h with h1 h2 h3 h4 <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h1
      exact vx_add E V pc rm rn rd
    · simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h2
      exact vx_sub E V pc rm rn rd
    · simp only [Bool.and_eq_true, beq_iff_eq] at h3
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h3
      exact vx_eor E V pc rm rn rd
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h4
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h4
      exact vx_mov E V pc rn rd
  case simdTwoRegMisc q u size opc rn rd =>
    split_ifs at h with h1 <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h1
    exact vx_rev32 E V pc rn rd
  case simdImmShift q u immh immb opc rn rd =>
    split_ifs at h with h1 h2 h3 <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    · obtain ⟨kk, hk, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      refine vx_shr E V pc rn rd immh immb kk ?_
      unfold shrAmt at hk
      split_ifs at hk with a b c d <;> simp only [Option.some.injEq, reduceCtorEq] at hk <;> subst hk
      all_goals simp_all [Bool.and_eq_true, beq_iff_eq]
    · obtain ⟨kk, hk, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
      refine vx_sli E V pc rn rd immh immb kk ?_
      unfold sliAmt at hk
      split_ifs at hk with a b c <;> simp only [Option.some.injEq, reduceCtorEq] at hk <;> subst hk
      all_goals simp_all [Bool.and_eq_true, beq_iff_eq]
    · obtain ⟨kk, hk, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h3
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
      refine vx_shl E V pc rn rd immh immb kk ?_
      unfold shlAmt at hk
      split_ifs at hk with a b <;> simp only [Option.some.injEq, reduceCtorEq] at hk <;> subst hk
      all_goals simp_all [Bool.and_eq_true, beq_iff_eq]
  case simdExt q rn imm rm rd =>
    split_ifs at h with h1 <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨j, hj, rfl⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    refine vx_ext E V pc rn rd imm j ?_
    unfold extAmt at hj
    split_ifs at hj with a b c <;> simp only [Option.some.injEq, reduceCtorEq] at hj <;> subst hj
    all_goals simp_all

/-! ## Mixed instructions -/

theorem baseNil_ok (i : Instr) (h : baseNil i = true) : ∀ s s' : State, instEffectsBase s s' i = [] := by
  intro s s'
  cases i <;> simp_all [baseNil, instEffectsBase]

theorem baseNil_sys (i : Instr) (h : baseNil i = true) : i ≠ .system false 0#16 := by
  rintro rfl; simp [baseNil] at h

theorem mexec (i : Instr) (h : mok i = true) (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure i (mk E V pc) = mk E (mf i V) (pc + 4#64) := by
  unfold mf
  split
  · rename_i o ho; exact vexec i o ho E V pc
  · rename_i ho
    have hw : wok i = true := by simp [mok, ho] at h; exact h.1.1
    rw [if_pos hw, wexec i hw]
    rfl

theorem mf_sp (i : Instr) (V : Vw) : (mf i V).sp = V.sp ∧ (mf i V).m = V.m ∧ (mf i V).ps = V.ps := by
  unfold mf
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

theorem foldl_mf_sp (l : List Instr) (V : Vw) :
    (l.foldl (fun V i => mf i V) V).sp = V.sp ∧ (l.foldl (fun V i => mf i V) V).m = V.m ∧
      (l.foldl (fun V i => mf i V) V).ps = V.ps := by
  induction l generalizing V with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i l ih =>
    simp only [List.foldl_cons]
    obtain ⟨a, b, c⟩ := ih (mf i V)
    obtain ⟨a', b', c'⟩ := mf_sp i V
    exact ⟨a.trans a', b.trans b', c.trans c'⟩

theorem foldl_mf_v (l : List Instr) (V : Vw) :
    (l.foldl (fun V i => mf i V) V).v = vrun (l.filterMap vop) V.v := by
  induction l generalizing V with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, ih]
    unfold mf
    split
    · rename_i o ho; simp [List.filterMap_cons, ho, vrun]
    · rename_i ho
      simp only [List.filterMap_cons, ho]
      split <;> rfl

theorem foldl_mf_r (l : List Instr) (V : Vw) :
    (l.foldl (fun V i => mf i V) V).r = (sfilt l).foldl rstep V.r := by
  induction l generalizing V with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, ih, sfilt]
    unfold mf
    split
    · rename_i o ho; simp [List.filter_cons, ho]
    · rename_i ho
      by_cases hw : wok i = true
      · simp only [if_pos hw, List.filter_cons, ho, hw, Option.isNone_none, Bool.and_self, if_true,
          List.foldl_cons]
        rfl
      · simp only [if_neg hw, List.filter_cons, ho, Option.isNone_none, Bool.true_and, hw,
          Bool.false_eq_true, if_false]

theorem alu_upd (i : Instr) (hw : wok i = true) (f : BitVec 5 → BitVec 32) :
    alu i f = upd f (wd i) (alu i f (wd i)) := by
  funext j
  rcases wok_inv i hw with ⟨d, n, m, rfl, -⟩ | ⟨d, n, m, rfl, -⟩ | ⟨d, n, lsb, rfl, -⟩ |
    ⟨d, imm, hh, rfl, -⟩ | ⟨d, imm, hh, rfl, -⟩ <;>
  · simp only [alu, wd, upd]; split <;> simp_all

theorem rstep_view (l : List Instr) (hw : l.all wok = true) (r : BitVec 5 → BitVec 64) :
    (fun j => lo32 (l.foldl rstep r j)) = l.foldl (fun f i => alu i f) (fun j => lo32 (r j)) := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hw
    simp only [List.foldl_cons]
    rw [ih hw.2]
    congr 1
    rw [alu_upd i hw.1]
    funext j
    simp only [rstep, upd, Poly.set]
    split
    · exact lo32_zx_q809l _
    · rfl

theorem rstep_other (l : List Instr) (r : BitVec 5 → BitVec 64) (j : BitVec 5)
    (hj : ∀ i ∈ l, wd i ≠ j) : l.foldl rstep r j = r j := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun i' h' => hj i' (List.mem_cons_of_mem _ h'))]
    simp only [rstep, Poly.set]
    rw [if_neg (fun e => hj i List.mem_cons_self e.symm)]

theorem rstep_zx (l : List Instr) (r : BitVec 5 → BitVec 64) (j : BitVec 5)
    (hj : ∃ i ∈ l, wd i = j) : l.foldl rstep r j = zx (lo32 (l.foldl rstep r j)) := by
  induction l generalizing r with
  | nil => simp at hj
  | cons i l ih =>
    simp only [List.foldl_cons]
    by_cases h : ∃ i' ∈ l, wd i' = j
    · exact ih _ h
    · have hi : wd i = j := by
        obtain ⟨i', hi', e⟩ := hj
        rcases List.mem_cons.mp hi' with rfl | h'
        · exact e
        · exact absurd ⟨i', h', e⟩ h
      rw [rstep_other l _ j (fun i' hi' e => h ⟨i', hi', e⟩)]
      simp only [rstep, Poly.set, if_pos hi.symm, lo32_zx_q809l]

/-! ## Stepping through a mixed block -/

theorem mcov (i : Instr) (h : mok i = true) :
    isDitCovered i = true ∧ (∀ s s' : State, instEffectsBase s s' i = []) ∧ i ≠ .system false 0#16 := by
  simp only [mok, Bool.and_eq_true] at h
  exact ⟨h.1.2, baseNil_ok i h.2, baseNil_sys i h.2⟩

theorem kmix {E : Bool → State} (hR : Run E s₀) (l : List Instr) (hok : l.all mok = true)
    (o : Nat) (pcv : BitVec 64) {V : Bool → Vw}
    (hdec : ∀ n (h : n < l.length), decode (word (o + 4 * n)) = some l[n])
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 * l.length ≤ 0xe000 ∧ 0x197c ≤ o) (h4 : o % 4 = 0)
    (hc : ∀ b, Code (V b).m)
    (hra : ∀ b n, n < l.length → pcv + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30)
    (h : Reach k s₀ (fun b => mk (E b) (l.foldl (fun V i => mf i V) (V b))
      (pcv + BitVec.ofNat 64 (4 * l.length))) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  induction l generalizing pcv o V with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hok
    have c := mcov i hok.1
    have d0 := hdec 0 (by simp)
    rw [show o + 4 * 0 = o from by omega] at d0
    have hs := fun W => mf_sp i W
    refine kpure_q809l hR (fun b => mf i (V b)) pcv (pcv + 4#64) o i (by simpa using d0) hc
      (fun b => by have := hra b 0 (by simp); simpa using this)
      (fun b => mexec i hok.1 _ _ _) ?_ ha (by simp at ho; omega) h4 c.2.2 c.1 c.2.1
      (fun b hb => by rw [(hs (V b)).1]; exact hb)
    refine ih hok.2 (o + 4) (pcv + 4#64) (fun n hn => ?_) ?_ (by simp at ho; omega) (by omega)
      (fun b => by rw [(hs (V b)).2.1]; exact hc b) (fun b n hn => ?_) ?_
    · have := hdec (n + 1) (by simpa using hn)
      rw [show o + 4 + 4 * n = o + 4 * (n + 1) from by omega]
      simpa using this
    · rw [ha, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
        Nat.add_assoc]
    · have := hra b (n + 1) (by simpa using hn)
      rwa [show pcv + BitVec.ofNat 64 (4 * (n + 1)) = pcv + 4#64 + BitVec.ofNat 64 (4 * n) from by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
    · have e : pcv + 4#64 + BitVec.ofNat 64 (4 * l.length)
          = pcv + BitVec.ofNat 64 (4 * (i :: l).length) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
      rw [e]
      simpa using h

/-- The view after a mixed block. -/
theorem foldl_mf (l : List Instr) (V : Vw) :
    l.foldl (fun V i => mf i V) V = ⟨(sfilt l).foldl rstep V.r, V.sp, V.ps, V.m, vrun (l.filterMap vop) V.v⟩ := by
  obtain ⟨a, b, c⟩ := foldl_mf_sp l V
  rw [← foldl_mf_r, ← foldl_mf_v, ← a, ← b, ← c]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Thread
/-!
# q794n: one NEON thread of four row vectors computes ChaCha double rounds

A thread holds the rows `A B C D` of a ChaCha state (lane `j` of row `r` is word `4 r + j`) and a
scratch register `T`. `half` is the column (or diagonal) round on all four lanes at once; the `ext`s
between rotate the rows so that the second `half` works on the diagonals.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

/-! ## Lanes of the vector operations -/

theorem four (j : Nat) (hj : j < 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem ln_vadd (x y : BitVec 128) (j : Nat) (hj : j < 4) : ln (vadd x y) j = ln x j + ln y j := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vadd]

theorem ln_xor (x y : BitVec 128) (j : Nat) : ln (x ^^^ y) j = ln x j ^^^ ln y j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [ln, BitVec.getLsbD_extractLsb', hi]

theorem ln_vrot (x : BitVec 128) (k j : Nat) (hj : j < 4) : ln (vrot x k) j = (ln x j).rotateLeft k := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vrot]

theorem ln_vshr (x : BitVec 128) (k j : Nat) (hj : j < 4) : ln (vshr x k) j = ln x j >>> k := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vshr]

theorem ln_vsli (x y : BitVec 128) (k j : Nat) (hj : j < 4) :
    ln (vsli x y k) j = sliL (ln x j) (ln y j) k := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vsli]

theorem ln_vext (x : BitVec 128) (s j : Nat) (hj : j < 4) : ln (vext x s) j = ln x ((s + j) % 4) := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vext]

theorem sli12 (u : BitVec 32) : sliL (u >>> 20) u 12 = u.rotateLeft 12 := sli_rot u 12 (by omega) (by omega)
theorem sli8 (u : BitVec 32) : sliL (u >>> 24) u 8 = u.rotateLeft 8 := sli_rot u 8 (by omega) (by omega)
theorem sli7 (u : BitVec 32) : sliL (u >>> 25) u 7 = u.rotateLeft 7 := sli_rot u 7 (by omega) (by omega)

/-! ## The thread template -/

section
variable {a b c d t : BitVec 5} (h : Dist a b c d t) (v : BitVec 5 → BitVec 128)
include h

theorem half_a : vrun (half a b c d t) v a = qA (v a) (v b) (v c) (v d) := by
  have := h.ab; have := h.ac; have := h.ad; have := h.a_t; have := h.bc; have := h.bd; have := h.bt
  have := h.cd; have := h.ct; have := h.dt
  apply P4_ext <;>
  simp [vrun, half, VOp.f, vupd, Ne.symm, *, qA, qrl, quarterRound, ln_vadd, ln_xor, ln_vrot, ln_vshr,
    ln_vsli, sli12, sli8, sli7]

theorem half_b : vrun (half a b c d t) v b = qB (v a) (v b) (v c) (v d) := by
  have := h.ab; have := h.ac; have := h.ad; have := h.a_t; have := h.bc; have := h.bd; have := h.bt
  have := h.cd; have := h.ct; have := h.dt
  apply P4_ext <;>
  simp [vrun, half, VOp.f, vupd, Ne.symm, *, qB, qrl, quarterRound, ln_vadd, ln_xor, ln_vrot, ln_vshr,
    ln_vsli, sli12, sli8, sli7]

theorem half_c : vrun (half a b c d t) v c = qC (v a) (v b) (v c) (v d) := by
  have := h.ab; have := h.ac; have := h.ad; have := h.a_t; have := h.bc; have := h.bd; have := h.bt
  have := h.cd; have := h.ct; have := h.dt
  apply P4_ext <;>
  simp [vrun, half, VOp.f, vupd, Ne.symm, *, qC, qrl, quarterRound, ln_vadd, ln_xor, ln_vrot, ln_vshr,
    ln_vsli, sli12, sli8, sli7]

theorem half_d : vrun (half a b c d t) v d = qD (v a) (v b) (v c) (v d) := by
  have := h.ab; have := h.ac; have := h.ad; have := h.a_t; have := h.bc; have := h.bd; have := h.bt
  have := h.cd; have := h.ct; have := h.dt
  apply P4_ext <;>
  simp [vrun, half, VOp.f, vupd, Ne.symm, *, qD, qrl, quarterRound, ln_vadd, ln_xor, ln_vrot, ln_vshr,
    ln_vsli, sli12, sli8, sli7]

end

theorem vrun_append (l₁ l₂ : List VOp) (v : BitVec 5 → BitVec 128) :
    vrun (l₁ ++ l₂) v = vrun l₂ (vrun l₁ v) := by
  simp [vrun, List.foldl_append]

theorem vrun_other (l : List VOp) (v : BitVec 5 → BitVec 128) (j : BitVec 5) (hj : ∀ o ∈ l, o.d ≠ j) :
    vrun l v j = v j := by
  induction l generalizing v with
  | nil => rfl
  | cons o l ih =>
    simp only [vrun, List.foldl_cons] at ih ⊢
    rw [ih _ (fun o' h' => hj o' (List.mem_cons_of_mem _ h'))]
    have := hj o List.mem_cons_self
    cases o <;> simp only [VOp.f, vupd, VOp.d] at this ⊢ <;> rw [if_neg (Ne.symm this)]

theorem qround_eq (st : List (BitVec 32)) (x y z w : Nat) : qround st x y z w =
    (((st.set x (quarterRound st[x]! st[y]! st[z]! st[w]!).1).set y
      (quarterRound st[x]! st[y]! st[z]! st[w]!).2.1).set z
      (quarterRound st[x]! st[y]! st[z]! st[w]!).2.2.1).set w
      (quarterRound st[x]! st[y]! st[z]! st[w]!).2.2.2 := rfl

theorem dr_rows (A B C D : BitVec 128) :
    rows (drA A B C D) (drB A B C D) (drC A B C D) (drD A B C D) = innerBlock (rows A B C D) := by
  simp only [rows, drA, drB, drC, drD, innerBlock, qround_eq]
  simp [qA, qB, qC, qD, qrl, ln_vext]

section
variable {a b c d t : BitVec 5} (h : Dist a b c d t)
include h

theorem exts_eval (x y z : Nat) (w : BitVec 5 → BitVec 128) :
    vrun [.ext c c x, .ext d d y, .ext b b z] w a = w a ∧
    vrun [.ext c c x, .ext d d y, .ext b b z] w b = vext (w b) z ∧
    vrun [.ext c c x, .ext d d y, .ext b b z] w c = vext (w c) x ∧
    vrun [.ext c c x, .ext d d y, .ext b b z] w d = vext (w d) y := by
  have := h.ab; have := h.ac; have := h.ad; have := h.a_t; have := h.bc; have := h.bd; have := h.bt
  have := h.cd; have := h.ct; have := h.dt
  simp [vrun, VOp.f, vupd, Ne.symm, *]

theorem dround_eval (v : BitVec 5 → BitVec 128) :
    vrun (dround a b c d t) v a = drA (v a) (v b) (v c) (v d) ∧
    vrun (dround a b c d t) v b = drB (v a) (v b) (v c) (v d) ∧
    vrun (dround a b c d t) v c = drC (v a) (v b) (v c) (v d) ∧
    vrun (dround a b c d t) v d = drD (v a) (v b) (v c) (v d) := by
  simp only [dround, vrun_append]
  obtain ⟨e1, e2, e3, e4⟩ := exts_eval h 2 1 3 (vrun (half a b c d t)
    (vrun [.ext c c 2, .ext d d 3, .ext b b 1] (vrun (half a b c d t) v)))
  obtain ⟨f1, f2, f3, f4⟩ := exts_eval h 2 3 1 (vrun (half a b c d t) v)
  rw [e1, e2, e3, e4, half_a h, half_b h, half_c h, half_d h, f1, f2, f3, f4, half_a h, half_b h,
    half_c h, half_d h]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

/-! ## Projecting a block onto the registers of one thread -/

theorem VOp.f_ne (o : VOp) (v : BitVec 5 → BitVec 128) (j : BitVec 5) (hj : j ≠ o.d) : o.f v j = v j := by
  cases o <;> simp only [VOp.f, VOp.d, vupd] at hj ⊢ <;> rw [if_neg hj]

theorem VOp.f_dep (o : VOp) (v w : BitVec 5 → BitVec 128) (hs : ∀ s ∈ o.src, v s = w s) :
    o.f v o.d = o.f w o.d := by
  cases o <;> simp_all [VOp.f, VOp.d, VOp.src, vupd]

theorem vrun_proj (l : List VOp) (R : List (BitVec 5))
    (hcl : ∀ o ∈ l, o.d ∈ R → ∀ s ∈ o.src, s ∈ R) (f g : BitVec 5 → BitVec 128)
    (hfg : ∀ j ∈ R, f j = g j) :
    ∀ j ∈ R, vrun l f j = vrun (l.filter (fun o => decide (o.d ∈ R))) g j := by
  induction l generalizing f g with
  | nil => exact hfg
  | cons o l ih =>
    have hcl' := fun o' h' => hcl o' (List.mem_cons_of_mem _ h')
    by_cases hd : o.d ∈ R
    · rw [List.filter_cons_of_pos (by simpa using hd)]
      simp only [vrun, List.foldl_cons]
      refine ih hcl' _ _ (fun j hj => ?_)
      by_cases e : j = o.d
      · subst e
        exact VOp.f_dep o f g (fun s hs => hfg s (hcl o List.mem_cons_self hd s hs))
      · rw [VOp.f_ne o f j e, VOp.f_ne o g j e]; exact hfg j hj
    · rw [List.filter_cons_of_neg (by simpa using hd)]
      simp only [vrun, List.foldl_cons]
      refine ih hcl' _ _ (fun j hj => ?_)
      rw [VOp.f_ne o f j (fun e => hd (e ▸ hj))]; exact hfg j hj

/-- Projection, in the form used: the block restricted to `R` is `t`. -/
theorem vrun_proj' (l : List VOp) (R : List (BitVec 5))
    (hcl : (l.all fun o => !(decide (o.d ∈ R)) || o.src.all (fun s => decide (s ∈ R))) = true)
    (t : List VOp) (ht : l.filter (fun o => decide (o.d ∈ R)) = t) (f : BitVec 5 → BitVec 128) :
    ∀ j ∈ R, vrun l f j = vrun t f j := by
  rw [← ht]
  refine vrun_proj l R (fun o ho hd s hs => ?_) f f (fun _ _ => rfl)
  have := List.all_eq_true.mp hcl o ho
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
    decide_eq_true_eq] at this
  rcases this with h1 | h1
  · exact absurd hd h1
  · exact h1 s hs

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Body256
/-!
# q794n: the 256-byte loop body (`0x100943c .. 0x1009768`): one scalar and three NEON double rounds
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000

namespace Q794N


theorem body256_len : body256.length = 204 := by decide

theorem body256_dec : ∀ n (hn : n < body256.length), decode (word (0x843c + 4 * n)) = some body256[n] :=
  dec_of (by decide +kernel)

theorem body256_mok : body256.all mok = true := by decide +kernel

theorem body256_s : sfilt body256 = nbody := by decide +kernel

theorem body256_t1 : (body256.filterMap vop).filter (fun o => decide (o.d ∈ R1)) = dround 0 1 2 3 20 := by
  decide +kernel
theorem body256_t2 : (body256.filterMap vop).filter (fun o => decide (o.d ∈ R2)) = dround 4 5 6 7 21 := by
  decide +kernel
theorem body256_t3 : (body256.filterMap vop).filter (fun o => decide (o.d ∈ R3)) = dround 16 17 18 19 22 := by
  decide +kernel

theorem body256_c1 : ((body256.filterMap vop).all fun o => !(decide (o.d ∈ R1)) || o.src.all (fun s => decide (s ∈ R1))) = true := by
  decide +kernel
theorem body256_c2 : ((body256.filterMap vop).all fun o => !(decide (o.d ∈ R2)) || o.src.all (fun s => decide (s ∈ R2))) = true := by
  decide +kernel
theorem body256_c3 : ((body256.filterMap vop).all fun o => !(decide (o.d ∈ R3)) || o.src.all (fun s => decide (s ∈ R3))) = true := by
  decide +kernel

/-- Every vector destination is in one of the threads. -/
theorem body256_vd : ((body256.filterMap vop).all fun o => decide (o.d ∈ R1 ++ R2 ++ R3)) = true := by
  decide +kernel

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Round256
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the ten double rounds of the 256-byte loop (`0x1009438 .. 0x100976c`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem nv_rstep (r : BitVec 5 → BitVec 64) : nv (nbody.foldl rstep r) = innerBlock (nv r) := by
  unfold nv
  rw [rstep_view nbody nbody_wok r, nbody_eq]

theorem th_step (v : BitVec 5 → BitVec 128) (R : List (BitVec 5)) (a : Nat) (t : BitVec 5)
    (hR : R = [BitVec.ofNat 5 a, BitVec.ofNat 5 (a + 1), BitVec.ofNat 5 (a + 2), BitVec.ofNat 5 (a + 3), t])
    (hD : Dist (BitVec.ofNat 5 a) (BitVec.ofNat 5 (a + 1)) (BitVec.ofNat 5 (a + 2)) (BitVec.ofNat 5 (a + 3)) t)
    (l : List VOp)
    (hcl : (l.all fun o => !(decide (o.d ∈ R)) || o.src.all (fun s => decide (s ∈ R))) = true)
    (ht : l.filter (fun o => decide (o.d ∈ R)) = dround (BitVec.ofNat 5 a) (BitVec.ofNat 5 (a + 1))
      (BitVec.ofNat 5 (a + 2)) (BitVec.ofNat 5 (a + 3)) t) :
    th (vrun l v) a = innerBlock (th v a) := by
  have P := vrun_proj' l R hcl _ ht v
  obtain ⟨e1, e2, e3, e4⟩ := dround_eval hD v
  unfold th
  rw [P _ (by rw [hR]; simp), P _ (by rw [hR]; simp), P _ (by rw [hR]; simp), P _ (by rw [hR]; simp),
    e1, e2, e3, e4, dr_rows]

/-- One pass of the body. -/
theorem body256_run (V : Vw) :
    let T := body256.foldl (fun V i => mf i V) V
    nv T.r = innerBlock (nv V.r) ∧ (∀ j ∈ wregs, T.r j = zx (lo32 (T.r j))) ∧
    (∀ j, j ∉ wregs → T.r j = V.r j) ∧ T.sp = V.sp ∧ T.m = V.m ∧ T.ps = V.ps ∧
    th T.v 0 = innerBlock (th V.v 0) ∧ th T.v 4 = innerBlock (th V.v 4) ∧
    th T.v 16 = innerBlock (th V.v 16) ∧ (∀ j, j ∉ R1 ++ R2 ++ R3 → T.v j = V.v j) := by
  intro T
  have eT : T = _ := foldl_mf body256 V
  rw [body256_s] at eT
  rw [eT]
  refine ⟨nv_rstep _, fun j hj => rstep_zx _ _ j (nbody_all j hj),
    fun j hj => rstep_other _ _ j (fun i hi e => hj (e ▸ nbody_dest i hi)), rfl, rfl, rfl,
    th_step _ R1 0 _ rfl ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩ _ body256_c1 body256_t1,
    th_step _ R2 4 _ rfl ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩ _ body256_c2 body256_t2,
    th_step _ R3 16 _ rfl ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩ _ body256_c3 body256_t3, fun j hj => ?_⟩
  refine vrun_other _ _ j (fun o ho e => hj ?_)
  have := List.all_eq_true.mp body256_vd o ho
  simp only [decide_eq_true_eq] at this
  exact e ▸ this

/-- The double-round loop of the 256-byte path. -/
theorem rounds256 {E : Bool → State} (hR : Run E s₀) (hra : RaOutN s₀) :
    ∀ c (V : Bool → Vw), 1 ≤ c → c ≤ 10 → (∀ b, (V b).r 4#5 = BitVec.ofNat 64 c) →
      (∀ b, Code (V b).m) →
      (∀ T : Bool → Vw, (∀ b, RDoneV (V b) c (T b)) → Reach k s₀ (fun b => mk (E b) (T b) 0x1009770#64) Q) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x1009438#64) Q := by
  intro c
  induction c with
  | zero => intro V h; omega
  | succ c ih =>
    intro V _ hc10 h4 hc hQ
    -- sub x4, x4, #1
    refine kops hR [.subi 4#5 4#5 1#12] (by decide) 0x8438 0x1009438#64 (dec_ops _ _ (by decide +kernel))
      (by decide) (by decide) (by decide) hc (hra.seg_q809l _ 1 (by decide) (by decide)) ?_
      (fun op h => op_sp_m op)
    simp only [List.foldl, Op.f, List.length_cons, List.length_nil]
    obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => setR (V b) 4#5 ((V b).r 4#5 - (1#12).zeroExtend 64) :=
      ⟨_, rfl⟩
    rw [show (fun b => mk (E b) (setR (V b) 4#5 ((V b).r 4#5 - (1#12).zeroExtend 64))
      (0x1009438#64 + BitVec.ofNat 64 (4 * (0 + 1)))) = fun b => mk (E b) (V1 b) 0x100943c#64 by
        rw [hV1]; rfl]
    have x4_1 : ∀ b, (V1 b).r 4#5 = BitVec.ofNat 64 c := fun b => by
      rw [hV1]; simp only [setR_r, Poly.set, if_true, h4 b]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have : c < 2 ^ 64 := by omega
      show (2 ^ 64 - 1 + (c + 1) % 2 ^ 64) % 2 ^ 64 = c % 2 ^ 64
      omega
    have hc1 : ∀ b, Code (V1 b).m := fun b => by rw [hV1]; exact hc b
    -- the body
    refine kmix hR body256 body256_mok 0x843c 0x100943c#64 body256_dec rfl
      (by rw [body256_len]; decide) (by decide) hc1 (hra.seg_q809l _ _ (by decide) (by rw [body256_len]; decide)) ?_
    rw [body256_len]
    obtain ⟨V2, hV2⟩ : ∃ V2 : Bool → Vw, V2 = fun b => body256.foldl (fun V i => mf i V) (V1 b) := ⟨_, rfl⟩
    rw [show (fun b => mk (E b) (body256.foldl (fun V i => mf i V) (V1 b))
      (0x100943c#64 + BitVec.ofNat 64 (4 * 204))) = fun b => mk (E b) (V2 b) 0x100976c#64 by
        rw [hV2]; rfl]
    have K : ∀ b, _ := fun b => body256_run (V1 b)
    have v1v : ∀ b, (V1 b).v = (V b).v := fun b => by rw [hV1]; rfl
    have x42 : ∀ b, (V2 b).r 4#5 = BitVec.ofNat 64 c := fun b => by
      rw [hV2, (K b).2.2.1 4#5 (by decide)]; exact x4_1 b
    have rd : ∀ b, nv (V2 b).r = Q772.iter 1 (nv (V b).r) ∧ (∀ j ∈ wregs, (V2 b).r j = zx (lo32 ((V2 b).r j))) ∧
        (∀ j, j ∉ wregs → j ≠ 4#5 → (V2 b).r j = (V b).r j) ∧ (V2 b).sp = (V b).sp ∧ (V2 b).m = (V b).m ∧
        (V2 b).ps = (V b).ps ∧ th (V2 b).v 0 = Q772.iter 1 (th (V b).v 0) ∧
        th (V2 b).v 4 = Q772.iter 1 (th (V b).v 4) ∧ th (V2 b).v 16 = Q772.iter 1 (th (V b).v 16) ∧
        (∀ j, j ∉ R1 ++ R2 ++ R3 → (V2 b).v j = (V b).v j) := by
      intro b
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := K b
      have i1 : ∀ x, Q772.iter 1 x = innerBlock x := fun x => by simp [Q772.iter]
      simp only [i1]
      refine ⟨?_, fun j hj => by rw [hV2]; exact a2 j hj, fun j hj h4' => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun j hj => ?_⟩
      · rw [hV2]; simp only; rw [a1, hV1]; simp only [setR_r]
        exact congrArg innerBlock (nv_set4 _ _)
      · rw [hV2]; simp only; rw [a3 j hj, hV1]; simp only [setR_r, Poly.set, if_neg h4']
      · rw [hV2]; simp only; rw [a4, hV1]; rfl
      · rw [hV2]; simp only; rw [a5, hV1]; rfl
      · rw [hV2]; simp only; rw [a6, hV1]; rfl
      · rw [hV2]; simp only; rw [a7, v1v]
      · rw [hV2]; simp only; rw [a8, v1v]
      · rw [hV2]; simp only; rw [a9, v1v]
      · rw [hV2]; simp only; rw [a10 j hj, v1v]
    have dcb : decode (word 0x876c) = some (.cbz .W64 true (.gpr 4#5) 0xfffffffffffffccc#64) := by
      decide +kernel
    -- cbnz x4
    by_cases hc0 : c = 0
    · subst hc0
      refine kpure_q809l hR (fun b => V2 b) 0x100976c#64 0x1009770#64 0x876c _ dcb
        (fun b => by rw [(rd b).2.2.2.2.1]; exact hc b) (hra.at_q809l _)
        (fun b => ex_cbnz _ _ _ _ _ rfl _ (by rw [x42 b]; rfl)) ?_
      obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := rd true
      exact hQ V2 (fun b => ⟨x42 b, (rd b).1, (rd b).2.1, (rd b).2.2.1, (rd b).2.2.2.1, (rd b).2.2.2.2.1,
        (rd b).2.2.2.2.2.1, (rd b).2.2.2.2.2.2.1, (rd b).2.2.2.2.2.2.2.1, (rd b).2.2.2.2.2.2.2.2.1,
        (rd b).2.2.2.2.2.2.2.2.2⟩)
    · refine kpure_q809l hR (fun b => V2 b) 0x100976c#64 0x1009438#64 0x876c _ dcb
        (fun b => by rw [(rd b).2.2.2.2.1]; exact hc b) (hra.at_q809l _)
        (fun b => ex_cbnz _ _ _ _ _ rfl _ (by
          rw [x42 b, if_neg]
          · rfl
          · intro e
            have := congrArg BitVec.toNat e
            rw [BitVec.toNat_ofNat] at this
            simp at this; omega)) ?_
      refine ih V2 (by omega) (by omega) x42 (fun b => by rw [(rd b).2.2.2.2.1]; exact hc b)
        (fun T hT => hQ T (fun b => ?_))
      obtain ⟨v1, z1, o1, s1, m1, p1, t1, t2, t3, w1⟩ := rd b
      have i1 : ∀ x, Q772.iter 1 x = innerBlock x := fun x => by simp [Q772.iter]
      rw [i1] at v1 t1 t2 t3
      refine ⟨(hT b).x4, ?_, (hT b).zx, fun j hj h4' => ((hT b).oth j hj h4').trans (o1 j hj h4'),
        (hT b).sp.trans s1, (hT b).m.trans m1, (hT b).ps.trans p1, ?_, ?_, ?_,
        fun j hj => ((hT b).voth j hj).trans (w1 j hj)⟩
      · rw [(hT b).vec, v1, iter_inner]
      · rw [(hT b).t1, t1, iter_inner]
      · rw [(hT b).t2, t2, iter_inner]
      · rw [(hT b).t3, t3, iter_inner]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.EpiN
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the epilogues of the 256-byte path (`0x10098a8`, `0x10099ec`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem epiN_dec1 : ∀ j (h : j < epiL.length), decode (word (0x88a8 + 4 * j)) = some epiL[j] :=
  dec_of (by decide +kernel)
theorem epiN_dec2 : ∀ j (h : j < epiL.length), decode (word (0x89ec + 4 * j)) = some epiL[j] :=
  dec_of (by decide +kernel)

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem epiN (X : Cx E F lo out inp n) (raN : RaOutN E) (o : Nat) (ho : o = 0x88a8 ∨ o = 0x89ec)
    (hdec : ∀ j (h : j < epiL.length), decode (word (o + 4 * j)) = some epiL[j])
    (V : Bool → Vw) (hF : ∀ b, Frm (E b) F lo out n (V b)) (P : Bool → Memory → Prop)
    (hP : ∀ b, P b (V b).m) :
    Reach k E (fun b => mk (E b) (V b) (BitVec.ofNat 64 (0x1001000 + o + 4 * 0)))
      (fun T => ∀ b, Ret (Ar F lo out n) (E b) (T b) ∧ P b (T b).mem) := by
  have hR := X.hR
  have hra : ∀ j, j < 8 → ∀ b, BitVec.ofNat 64 (0x1001000 + o + 4 * j) ≠ (E b).regs.read 30 := by
    intro j hj
    refine raN _ ?_ ?_ <;> rw [BitVec.toNat_ofNat] <;> rcases ho with rfl | rfl <;> omega
  have pcs : ∀ j, BitVec.ofNat 64 (0x1001000 + o) + BitVec.ofNat 64 (4 * j) = BitVec.ofNat 64 (0x1001000 + o + 4 * j) := by
    intro j; rw [← BitVec.ofNat_add]
  have ho4 : ∀ j, j < 8 → o + 4 * j + 4 ≤ 0xe000 ∧ (o + 4 * j + 4 ≤ 0x704 ∨ 0x197c ≤ o + 4 * j) := by
    intro j hj; rcases ho with rfl | rfl <;> omega
  have h4 : ∀ j, (o + 4 * j) % 4 = 0 := by intro j; rcases ho with rfl | rfl <;> omega
  have hpc : ∀ j, BitVec.ofNat 64 (0x1001000 + o + 4 * j) = BitVec.ofNat 64 (0x1001000 + (o + 4 * j)) := by
    intro j; rw [Nat.add_assoc]
  have nxt : ∀ j, BitVec.ofNat 64 (0x1001000 + o + 4 * j) + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4 * (j + 1)) := by
    intro j; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1
  have rd : ∀ b (c : Nat), c + 8 ≤ 160 → (V b).m.canRead (F + BitVec.ofNat 64 c) 8 = true :=
    fun b c h => canRead_rwN_q809l (X.frw_q809l (hF b).w c 8 h)
  have sv : ∀ b q, q < 12 → (V b).m.read64 (F + BitVec.ofNat 64 (64 + 8 * q)) = sav (E b) q :=
    fun b => (hF b).sv
  have x29 : ∀ b, (V b).r 29#5 = F + 64#64 := fun b => (hF b).x29
  have e16 : ∀ c, F + 64#64 + BitVec.ofNat 64 c = F + BitVec.ofNat 64 (64 + c) := fun c => Cx.fadd_q809l 64 c F
  have e8 : ∀ c, F + BitVec.ofNat 64 c + 8#64 = F + BitVec.ofNat 64 (c + 8) := fun c => Cx.fadd_q809l c 8 F
  -- ldp x19, x20, [x29, #16]
  have d0 := hdec 0 (by simp [epiL])
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 0)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (0 + 1))) (o + 4 * 0) 19#5 20#5 29#5 0x10#64 (F + BitVec.ofNat 64 80) (fun b => sav (E b) 2)
    (fun b => sav (E b) 3) d0 (fun b => X.code' (hF b).w) (hra 0 (by decide)) rfl rfl rfl
    (fun b => by rw [x29 b]; exact e16 16) (fun b => rd b 80 (by omega))
    (fun b => by rw [e8]; exact rd b 88 (by omega)) (fun b => sv b 2 (by omega))
    (fun b => by rw [e8]; exact sv b 3 (by omega)) ?_ (hpc 0) (nxt 0).symm (ho4 0 (by omega)) (h4 0)
  -- add sp, sp, #0x40
  have d1 := hdec 1 (by simp [epiL])
  refine kpure_q809l hR (fun b => setSp (setR (setR (V b) 19#5 (sav (E b) 2)) 20#5 (sav (E b) 3)) (F + 64#64))
    (BitVec.ofNat 64 (0x1001000 + o + 4 * 1)) (BitVec.ofNat 64 (0x1001000 + o + 4 * 1) + 4#64) (o + 4 * 1) _ d1 (fun b => X.code' (hF b).w) (hra 1 (by decide))
    (fun b => by
      show execInstPure (.addSubImm .W64 .ADD .sp .sp 0x40#12 false) _ = _
      rw [Q783.ChN.ex_addsp_q809l]
      simp only [setR_sp, (hF b).sp]
      rfl) ?_ (hpc 1) (ho4 1 (by omega)) (h4 1) (by decide) rfl (fun _ _ => rfl)
    (fun b h => by
      show (F + 64#64).toNat ≤ (E b).sp.toNat
      rw [X.sp b, toNat_add_of_q809l F 64 (by have := X.fsz; omega), toNat_add_of_q809l F 160 (by have := X.fsz; omega)]
      omega)
  rw [nxt 1]
  -- ldp x21, x22 / x23, x24 / x25, x26 / x27, x28
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 2)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (2 + 1))) (o + 4 * 2) 21#5 22#5 29#5 0x20#64 (F + BitVec.ofNat 64 96) (fun b => sav (E b) 4)
    (fun b => sav (E b) 5) (hdec 2 (by simp [epiL])) (fun b => X.code' (hF b).w) (hra 2 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 32)
    (fun b => rd b 96 (by omega))
    (fun b => by rw [e8]; exact rd b 104 (by omega)) (fun b => sv b 4 (by omega))
    (fun b => by rw [e8]; exact sv b 5 (by omega)) ?_ (hpc 2) (nxt 2).symm (ho4 2 (by omega)) (h4 2)
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 3)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (3 + 1))) (o + 4 * 3) 23#5 24#5 29#5 0x30#64 (F + BitVec.ofNat 64 112) (fun b => sav (E b) 6)
    (fun b => sav (E b) 7) (hdec 3 (by simp [epiL])) (fun b => X.code' (hF b).w) (hra 3 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 48)
    (fun b => rd b 112 (by omega))
    (fun b => by rw [e8]; exact rd b 120 (by omega)) (fun b => sv b 6 (by omega))
    (fun b => by rw [e8]; exact sv b 7 (by omega)) ?_ (hpc 3) (nxt 3).symm (ho4 3 (by omega)) (h4 3)
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 4)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (4 + 1))) (o + 4 * 4) 25#5 26#5 29#5 0x40#64 (F + BitVec.ofNat 64 128) (fun b => sav (E b) 8)
    (fun b => sav (E b) 9) (hdec 4 (by simp [epiL])) (fun b => X.code' (hF b).w) (hra 4 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 64)
    (fun b => rd b 128 (by omega))
    (fun b => by rw [e8]; exact rd b 136 (by omega)) (fun b => sv b 8 (by omega))
    (fun b => by rw [e8]; exact sv b 9 (by omega)) ?_ (hpc 4) (nxt 4).symm (ho4 4 (by omega)) (h4 4)
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 5)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (5 + 1))) (o + 4 * 5) 27#5 28#5 29#5 0x50#64 (F + BitVec.ofNat 64 144) (fun b => sav (E b) 10)
    (fun b => sav (E b) 11) (hdec 5 (by simp [epiL])) (fun b => X.code' (hF b).w) (hra 5 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 80)
    (fun b => rd b 144 (by omega))
    (fun b => by rw [e8]; exact rd b 152 (by omega)) (fun b => sv b 10 (by omega))
    (fun b => by rw [e8]; exact sv b 11 (by omega)) ?_ (hpc 5) (nxt 5).symm (ho4 5 (by omega)) (h4 5)
  -- ldp x29, x30, [sp], #96
  have f64 : F + 64#64 = F + BitVec.ofNat 64 64 := rfl
  refine kldpPost hR (BitVec.ofNat 64 (0x1001000 + o + 4 * 6)) (BitVec.ofNat 64 (0x1001000 + o + 4 * (6 + 1))) (o + 4 * 6) 29#5 30#5 0x60#64 (F + 64#64) (fun b => sav (E b) 0)
    (fun b => sav (E b) 1) (hdec 6 (by simp [epiL])) (fun b => X.code' (hF b).w) (hra 6 (by decide)) rfl rfl
    (fun b => rfl) (by
      have := X.fal
      rw [align_iff] at this ⊢
      rw [toNat_add_of_q809l F 64 (by have := X.fsz; omega)]
      omega)
    (fun b => by rw [f64]; exact rd b 64 (by omega))
    (fun b => by rw [f64, e8]; exact rd b 72 (by omega))
    (fun b => by rw [f64]; exact sv b 0 (by omega))
    (fun b => by rw [f64, e8]; exact sv b 1 (by omega)) ?_
    (fun b h => by
      rw [X.sp b, BitVec.add_assoc]; exact Nat.le_refl _) (hpc 6) (nxt 6).symm (ho4 6 (by omega)) (h4 6)
  -- ret
  have ret : ∀ b, (E b).regs.read 30#5 = sav (E b) 1 := fun b => rfl
  refine kpure_q809l hR _ (BitVec.ofNat 64 (0x1001000 + o + 4 * 7)) ((E false).regs.read 30#5) (o + 4 * 7) _ (hdec 7 (by simp [epiL]))
    (fun b => X.code' (hF b).w) (hra 7 (by decide))
    (fun b => ?_) ?_ (hpc 7) (ho4 7 (by omega)) (h4 7)
  · show execInstPure (.ret (.gpr 30#5)) _ = _
    rw [ex_ret_q809l _ _ _ 30#5 rfl]
    congr 1
    simp (config := { decide := true }) only [setSp_r, setR_r, Poly.set, if_true, if_false]
    exact X.r30 b
  have hi19 : ∀ i : BitVec 5, 18 < i.toNat → i ∈ [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5,
      28#5, 29#5, 30#5, 31#5] := by decide
  refine Reach.done_q809l (fun b => Or.inl ⟨hR.status b, (X.r30 b).symm, ?_⟩) (fun b => ⟨⟨(X.r30 b).symm,
    fun i hi => ?_, ?_, fun j h1 h2 => (hF b).v j h1 h2, rfl, rfl, rfl, rfl, rfl, rfl, (hF b).w⟩, hP b⟩)
  · show F + 64#64 + 0x60#64 = (E b).sp
    rw [X.sp b, BitVec.add_assoc]; rfl
  · have h := hi19 i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rw [show ∀ E V pc i, (mk E V pc).regs.read i = V.r i from fun _ _ _ _ => rfl]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [setSp_r, setR_r, Poly.set, if_true, if_false] <;>
    first | rfl | exact (hF b).r31
  · show F + 64#64 + 0x60#64 = (E b).sp
    rw [X.sp b, BitVec.add_assoc]; rfl

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Head256
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the 256-byte loop from its head `0x10093c0` to the branch `0x10097e0`

The setup of the scalar block and the three NEON blocks, the ten double rounds, the final additions.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem setup256_ok : setup256.all MI.ok = true := by decide +kernel
theorem setup256_s : MI.sops setup256 = setupL := rfl
theorem setup256_v : MI.vops setup256 = [.mov 0 24, .mov 4 24, .mov 16 24, .mov 1 25, .mov 5 25,
    .mov 17 25, .mov 3 27, .mov 7 28, .mov 19 29, .mov 2 26, .mov 6 26, .mov 18 26] := by decide +kernel
theorem fin256_ok : fin256.all MI.ok = true := by decide +kernel
theorem fin256_s : MI.sops fin256 = seg2L := rfl
theorem fin256_v : MI.vops fin256 = [.add 0 0 24, .add 4 4 24, .add 16 16 24, .add 2 2 26, .add 6 6 26,
    .add 18 18 26, .add 3 3 27, .add 7 7 28, .add 19 19 29, .add 1 1 25, .add 5 5 25, .add 17 17 25] := by
  decide +kernel

theorem rows_vadd (A B C D A' B' C' D' : BitVec 128) :
    rows (vadd A A') (vadd B B') (vadd C C') (vadd D D') = List.zipWith (· + ·) (rows A B C D) (rows A' B' C' D') := by
  simp [rows, ln_vadd]

theorem setup256_eval (v : BitVec 5 → BitVec 128) :
    th (vrun (MI.vops setup256) v) 0 = rows (v 24#5) (v 25#5) (v 26#5) (v 27#5) ∧
    th (vrun (MI.vops setup256) v) 4 = rows (v 24#5) (v 25#5) (v 26#5) (v 28#5) ∧
    th (vrun (MI.vops setup256) v) 16 = rows (v 24#5) (v 25#5) (v 26#5) (v 29#5) ∧
    ∀ j, j ∉ R1 ++ R2 ++ R3 → vrun (MI.vops setup256) v j = v j := by
  rw [setup256_v]
  refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
  · simp [th, vrun, VOp.f, vupd]
  · simp [th, vrun, VOp.f, vupd]
  · simp [th, vrun, VOp.f, vupd]
  · simp only [R1, R2, R3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hj
    simp [vrun, VOp.f, vupd, hj]

theorem fin256_eval (v : BitVec 5 → BitVec 128) :
    th (vrun (MI.vops fin256) v) 0 = List.zipWith (· + ·) (th v 0) (rows (v 24#5) (v 25#5) (v 26#5) (v 27#5)) ∧
    th (vrun (MI.vops fin256) v) 4 = List.zipWith (· + ·) (th v 4) (rows (v 24#5) (v 25#5) (v 26#5) (v 28#5)) ∧
    th (vrun (MI.vops fin256) v) 16 = List.zipWith (· + ·) (th v 16) (rows (v 24#5) (v 25#5) (v 26#5) (v 29#5)) ∧
    ∀ j, j ∉ R1 ++ R2 ++ R3 → vrun (MI.vops fin256) v j = v j := by
  rw [fin256_v]
  refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
  · simp only [th]; rw [← rows_vadd]; simp [vrun, VOp.f, vupd]
  · simp only [th]; rw [← rows_vadd]; simp [vrun, VOp.f, vupd]
  · simp only [th]; rw [← rows_vadd]; simp [vrun, VOp.f, vupd]
  · simp only [R1, R2, R3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hj
    simp [vrun, VOp.f, vupd, hj]

theorem Sh.congr' {E0 : State} {F lo out inp : BitVec 64} {n : Nat} {key nonce P : List (BitVec 8)}
    {ctr : BitVec 32} {i : Nat} {V V' : Vw}
    (h : Sh E0 F lo out inp n key nonce P ctr i V) (hm : V'.m = V.m) (hsp : V'.sp = V.sp)
    (hv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat ≤ 15 → V'.v j = V.v j)
    (h0 : V'.r 0#5 = V.r 0#5) (h1 : V'.r 1#5 = V.r 1#5) (h29 : V'.r 29#5 = V.r 29#5)
    (h31 : V'.r 31#5 = V.r 31#5) : Sh E0 F lo out inp n key nonce P ctr i V' :=
  ⟨⟨h29.trans h.frm.x29, hsp.trans h.frm.sp, fun q hq => by rw [hm]; exact h.frm.sv q hq,
    h31.trans h.frm.r31, fun j a c => by rw [hv j a c]; exact h.frm.v j a c, by rw [hm]; exact h.frm.w⟩,
    h0.trans h.x0, h1.trans h.x1, h.lt, h.plen, h.nw, by rw [hm]; exact h.outm, by rw [hm]; exact h.inm⟩

theorem thr_v (j : BitVec 5) (h1 : 8 ≤ j.toNat) (h2 : j.toNat ≤ 15) : j ∉ R1 ++ R2 ++ R3 := by
  intro h
  simp only [R1, R2, R3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at h1 h2

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 4000000 in
/-- The 256-byte loop from its head to the branch on the bytes left. -/
theorem head256 (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, LH256 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b))
    {Q : (Bool → State) → Prop}
    (cont : ∀ W : Bool → Vw, (∀ b, AH (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x10097e0#64) Q) :
    Reach k E (fun b => mk (E b) (V b) 0x10093c0#64) Q := by
  have hR := X.hR
  have hc : ∀ b, Code (V b).m := fun b => X.code' (hV b).sh.frm.w
  obtain ⟨S, hS⟩ : ∃ S : Bool → List (BitVec 32), S = fun b => initState (key b) (ctr + BitVec.ofNat 32 i) (nonce b) :=
    ⟨_, rfl⟩
  have S16 : ∀ b, (S b).length = 16 := fun b => by rw [hS]; exact initState_len _ _ _
  have st : ∀ b q (h : q < 8), (V b).r (sreg[q]'(by simp [sreg]; omega)) = sw (S b) q := fun b q h => by
    rw [hS]; exact (hV b).st q h
  have stx : ∀ b (j : BitVec 5) q (h : q < 8), sreg[q]'(by simp [sreg]; omega) = j → (V b).r j = sw (S b) q :=
    fun b j q h e => e ▸ st b q h
  -- the setup
  refine kmi_q809l hR setup256 setup256_ok 0x83c0 0x10093c0#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hc (raN.seg_q809l _ 29 (by decide) (by decide)) ?_
  obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => setup256.foldl (fun V x => x.f V) (V b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setup256.foldl (fun V x => x.f V) (V b))
      (0x10093c0#64 + BitVec.ofNat 64 (4 * setup256.length))) = fun b => mk (E b) (V1 b) 0x1009434#64 by
    rw [hV1]; rfl]
  have e1 : ∀ b, V1 b = ⟨(setupL.foldl (fun V op => op.f V) (V b)).r, (V b).sp, (V b).ps, (V b).m,
      vrun (MI.vops setup256) (V b).v⟩ := fun b => by
    rw [hV1]; simp only; rw [foldl_mi_q809l, setup256_s]
  have r1 : ∀ b j, (V1 b).r j = if j = 4#5 then BitVec.ofNat 64 10 else if j ∈ wregs then
      (if j = 5#5 then zx (lo32 ((V b).r 22#5)) else if j = 6#5 then (V b).r 22#5 >>> 32 else
       if j = 7#5 then zx (lo32 ((V b).r 23#5)) else if j = 8#5 then (V b).r 23#5 >>> 32 else
       if j = 9#5 then zx (lo32 ((V b).r 24#5)) else if j = 10#5 then (V b).r 24#5 >>> 32 else
       if j = 11#5 then zx (lo32 ((V b).r 25#5)) else if j = 12#5 then (V b).r 25#5 >>> 32 else
       if j = 13#5 then zx (lo32 ((V b).r 26#5)) else if j = 14#5 then (V b).r 26#5 >>> 32 else
       if j = 15#5 then zx (lo32 ((V b).r 27#5)) else if j = 16#5 then (V b).r 27#5 >>> 32 else
       if j = 17#5 then zx (lo32 ((V b).r 28#5)) else if j = 19#5 then (V b).r 28#5 >>> 32 else
       if j = 20#5 then zx (lo32 ((V b).r 30#5)) else (V b).r 30#5 >>> 32)
      else (V b).r j := fun b j => by
    rw [e1]
    show (setupL.foldl (fun V op => op.f V) (V b)).r j = _
    simp only [setupL, List.foldl, Op.f, setR_r, Poly.set]
    by_cases h4 : j = 4#5
    · subst h4; simp (config := { decide := true })
    · by_cases hw : j ∈ wregs
      · simp only [wregs, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp (config := { decide := true })
      · have hw' := hw
        simp only [wregs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw'
        simp only [h4, hw, hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2.1, hw'.2.2.2.2.1, hw'.2.2.2.2.2.1,
          hw'.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.2.2.1,
          hw'.2.2.2.2.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hw'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hw'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, if_false]
  have m1 : ∀ b, (V1 b).m = (V b).m ∧ (V1 b).sp = (V b).sp ∧ (V1 b).ps = (V b).ps ∧
      (V1 b).v = vrun (MI.vops setup256) (V b).v :=
    fun b => by rw [e1]; exact ⟨rfl, rfl, rfl, rfl⟩
  have nv1 : ∀ b, nv (V1 b).r = S b := fun b => by
    unfold nv nvec
    simp (config := { decide := true }) only [r1, wregs, List.mem_cons, List.not_mem_nil, or_false,
      if_true, if_false, true_or, or_true]
    rw [stx b 22#5 0 (by omega) rfl, stx b 23#5 1 (by omega) rfl, stx b 24#5 2 (by omega) rfl, stx b 25#5 3 (by omega) rfl, stx b 26#5 4 (by omega) rfl,
      stx b 27#5 5 (by omega) rfl, stx b 28#5 6 (by omega) rfl, stx b 30#5 7 (by omega) rfl]
    simp only [sw, lo32_zx_q809l, lo32_pk, hi_pk]
    exact (st16 (S b) (S16 b)).symm
  have x2 : ∀ b, (V1 b).r 2#5 = BitVec.ofNat 64 (n - 64 * i) := fun b => by
    rw [r1]; simp (config := { decide := true }) only [wregs, List.mem_cons, List.not_mem_nil, or_false,
      if_false]; exact (hV b).x2
  have SE := fun b => setup256_eval (V b).v
  -- subs x2, x2, #0x100
  refine kpure_q809l hR _ 0x1009434#64 0x1009438#64 0x8434 _ (by decide +kernel)
    (fun b => by rw [(m1 b).1]; exact hc b) (raN.at_q809l _) (fun b => ex_subsi _ _ _ 2#5 2#5 0x100#12 rfl rfl) ?_
  -- the double rounds
  refine rounds256 hR raN 10 _ (by omega) (by omega) (fun b => by
      simp only [setPs_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [r1]; rfl)
    (fun b => by simp only [setPs_m, setR_m]; rw [(m1 b).1]; exact hc b) (fun T hT => ?_)
  have Tvec : ∀ b, nv (T b).r = Q772.iter 10 (S b) := fun b => by
    rw [(hT b).vec, ← nv1 b]
    simp only [setPs_r, setR_r]
    simp (config := { decide := true }) only [nv, nvec, Poly.set, if_false]
  have Toth : ∀ b j, j ∉ wregs → j ≠ 4#5 → j ≠ 2#5 → (T b).r j = (V b).r j := fun b j h1 h2 h3 => by
    rw [(hT b).oth j h1 h2]; simp only [setPs_r, setR_r, Poly.set, if_neg h3]; rw [r1, if_neg h2, if_neg h1]
  have Tc : ∀ b, Code (T b).m := fun b => by rw [(hT b).m]; simp only [setPs_m, setR_m]; rw [(m1 b).1]; exact hc b
  have Tv : ∀ b j, j ∉ R1 ++ R2 ++ R3 → (T b).v j = (V b).v j := fun b j hj => by
    rw [(hT b).voth j hj]; simp only [setPs_v, setR_v]; rw [(m1 b).2.2.2]; exact (SE b).2.2.2 j hj
  -- the final additions
  refine kmi_q809l hR fin256 fin256_ok 0x8770 0x1009770#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) Tc (raN.seg_q809l _ 28 (by decide) (by decide)) ?_
  obtain ⟨V3', hV3'⟩ : ∃ V3' : Bool → Vw, V3' = fun b => seg2L.foldl (fun V op => op.f V) (T b) := ⟨_, rfl⟩
  obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b => (⟨(V3' b).r, (T b).sp, (T b).ps, (T b).m,
      vrun (MI.vops fin256) (T b).v⟩ : Vw) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (fin256.foldl (fun V x => x.f V) (T b))
      (0x1009770#64 + BitVec.ofNat 64 (4 * fin256.length))) = fun b => mk (E b) (V3 b) 0x10097e0#64 by
    funext b; rw [foldl_mi_q809l, fin256_s, hV3, hV3']; rfl]
  have KS : ∀ b q (hq : q < 8), (V3' b).r (kra[q]'(by simp [kra]; omega)) + ((V3' b).r (krb[q]'(by simp [krb]; omega)) <<< 32)
      = sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i)) q := by
    intro b q hq
    have e : ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i) = List.zipWith (· + ·) (nv (T b).r) (S b) := by
      rw [Tvec, hS]; rfl
    rw [e, ks_regs _ _ (by simp [nv, nvec]) (S16 b) q hq]
    have zt : ∀ j ∈ wregs, (T b).r j = zx (lo32 ((T b).r j)) := (hT b).zx
    have so : ∀ (j : BitVec 5) (p : Nat) (hp : p < 8), sreg[p]'(by simp [sreg]; omega) = j → (T b).r j = sw (S b) p :=
      fun j p hp e => by
        have hj : j ∉ wregs ∧ j ≠ 4#5 ∧ j ≠ 2#5 := sreg_ok _ (e ▸ List.getElem_mem _)
        rw [Toth b j hj.1 hj.2.1 hj.2.2]
        exact stx b j p hp e
    rw [hV3']
    obtain _|_|_|_|_|_|_|_|q := q
    all_goals first
      | omega
      | simp (config := { decide := true }) only [seg2L, List.foldl, Op.f, setR_r, Poly.set, if_true, if_false]
        refine ks_q _ _ _ _ _ _ _ rfl (zt _ (by decide)) (so _ _ (by omega) rfl)
  have V3T : ∀ b j, j ∉ wregs → (V3 b).r j = (T b).r j := fun b j hj => by
    rw [hV3, hV3']
    simp only [wregs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [seg2L, List.foldl, Op.f, setR_r, Poly.set, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1,
      hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, if_false]
  have rr : ∀ b (j : BitVec 5), j ∉ wregs → j ≠ 4#5 → j ≠ 2#5 → (V3 b).r j = (V b).r j :=
    fun b j h1 h2 h3 => (V3T b j h1).trans (Toth b j h1 h2 h3)
  have FE := fun b => fin256_eval (T b).v
  have V3v : ∀ b j, j ∉ R1 ++ R2 ++ R3 → (V3 b).v j = (V b).v j := fun b j hj => by
    rw [hV3]; exact ((FE b).2.2.2 j hj).trans (Tv b j hj)
  have r24 : ∀ b, (T b).v 24#5 = (V b).v 24#5 := fun b => Tv b _ (by decide)
  have r25 : ∀ b, (T b).v 25#5 = (V b).v 25#5 := fun b => Tv b _ (by decide)
  have r26 : ∀ b, (T b).v 26#5 = (V b).v 26#5 := fun b => Tv b _ (by decide)
  have r27 : ∀ b, (T b).v 27#5 = (V b).v 27#5 := fun b => Tv b _ (by decide)
  have r28 : ∀ b, (T b).v 28#5 = (V b).v 28#5 := fun b => Tv b _ (by decide)
  have r29 : ∀ b, (T b).v 29#5 = (V b).v 29#5 := fun b => Tv b _ (by decide)
  have Tth : ∀ b, th (T b).v 0 = Q772.iter 10 (initState (key b) (ctr + BitVec.ofNat 32 (i + 1)) (nonce b)) ∧
      th (T b).v 4 = Q772.iter 10 (initState (key b) (ctr + BitVec.ofNat 32 (i + 2)) (nonce b)) ∧
      th (T b).v 16 = Q772.iter 10 (initState (key b) (ctr + BitVec.ofNat 32 (i + 3)) (nonce b)) := fun b => by
    refine ⟨?_, ?_, ?_⟩
    · rw [(hT b).t1]; simp only [setPs_v, setR_v]; rw [(m1 b).2.2.2, (SE b).1, (hV b).r1]
    · rw [(hT b).t2]; simp only [setPs_v, setR_v]; rw [(m1 b).2.2.2, (SE b).2.1, (hV b).r2]
    · rw [(hT b).t3]; simp only [setPs_v, setR_v]; rw [(m1 b).2.2.2, (SE b).2.2.1, (hV b).r3]
  refine cont V3 (fun b => ⟨?_, ?_, ?_, fun q hq => by rw [hV3]; exact KS b q hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · refine Sh.congr' (hV b).sh ?_ ?_ (fun j a c => V3v b j (thr_v j a c)) (rr b _ (by decide) (by decide) (by decide))
      (rr b _ (by decide) (by decide) (by decide)) (rr b _ (by decide) (by decide) (by decide))
      (rr b _ (by decide) (by decide) (by decide))
    · rw [hV3]; show (T b).m = _; rw [(hT b).m]; simp only [setPs_m, setR_m]; exact (m1 b).1
    · rw [hV3]; show (T b).sp = _; rw [(hT b).sp]; simp only [setPs_sp, setR_sp]; exact (m1 b).2.1
  · rw [V3T b _ (by decide), (hT b).oth 2#5 (by decide) (by decide)]
    simp only [setPs_r, setR_r, Poly.set, if_true]
    rw [x2 b]
  · rw [hV3]; show (T b).ps = _; rw [(hT b).ps]; simp only [setPs_ps]; rw [x2 b]
  · intro q hq
    have hj := sreg_ok _ (List.getElem_mem (show q < sreg.length by simp [sreg]; omega))
    rw [rr b _ hj.1 hj.2.1 hj.2.2, st b q hq, hS]
  · rw [hV3]; show th (vrun (MI.vops fin256) (T b).v) 0 = _
    rw [(FE b).1, (Tth b).1, r24, r25, r26, r27, (hV b).r1]; rfl
  · rw [hV3]; show th (vrun (MI.vops fin256) (T b).v) 4 = _
    rw [(FE b).2.1, (Tth b).2.1, r24, r25, r26, r28, (hV b).r2]; rfl
  · rw [hV3]; show th (vrun (MI.vops fin256) (T b).v) 16 = _
    rw [(FE b).2.2.1, (Tth b).2.2, r24, r25, r26, r29, (hV b).r3]; rfl
  · rw [V3v b _ (by decide), V3v b _ (by decide), V3v b _ (by decide), V3v b _ (by decide)]; exact (hV b).r1
  · rw [V3v b _ (by decide), V3v b _ (by decide), V3v b _ (by decide), V3v b _ (by decide)]; exact (hV b).r2
  · rw [V3v b _ (by decide), V3v b _ (by decide), V3v b _ (by decide), V3v b _ (by decide)]; exact (hV b).r3
  · rw [V3v b _ (by decide)]; exact (hV b).one

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Out
/-!
# q794n: the bytes of a NEON block (`st1` of four keystream-xor-input vectors) as a `wblk`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

theorem st4_wblk (v : BitVec 5 → BitVec 128) (vt : BitVec 5) (O : BitVec 64) (m : Memory) :
    simdStoreRegs .Q128 v 4 vt O m =
      wblk m O (dv (v vt) (v (vt + 1#5)) (v (vt + 1#5 + 1#5)) (v (vt + 1#5 + 1#5 + 1#5))) := by
  simp only [simdStoreRegs, Mem.writeSimdSized, Mem.write128, wblk, dv, adr, SimdMemSize.bytes]
  rw [Cx.fadd_q809l 16 16, Cx.fadd_q809l 32 16]

theorem lo_xor (x y : BitVec 128) : (x ^^^ y).extractLsb' 0 64 = x.extractLsb' 0 64 ^^^ y.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem hi_xor (x y : BitVec 128) : (x ^^^ y).extractLsb' 64 64 = x.extractLsb' 64 64 ^^^ y.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem lo_rd128 (m : Memory) (a : BitVec 64) : (m.read128 a).extractLsb' 0 64 = m.read64 a := by
  unfold Mem.read128
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, toNat_append']
  have := (m.read64 a).isLt; have := (m.read64 (a + 8#64)).isLt
  simp only [Nat.shiftRight_zero]; omega

theorem hi_rd128 (m : Memory) (a : BitVec 64) : (m.read128 a).extractLsb' 64 64 = m.read64 (a + 8#64) := by
  unfold Mem.read128
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, toNat_append', Nat.shiftRight_eq_div_pow]
  have := (m.read64 a).isLt; have := (m.read64 (a + 8#64)).isLt
  omega

theorem lo_ln (x : BitVec 128) : x.extractLsb' 0 64 = pk (ln x 0) (ln x 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_pk, toNat_ln, toNat_ln, BitVec.extractLsb'_toNat]
  have := x.isLt
  simp only [Nat.shiftRight_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one]; omega

theorem hi_ln (x : BitVec 128) : x.extractLsb' 64 64 = pk (ln x 2) (ln x 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_pk, toNat_ln, toNat_ln, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  norm_num
  omega

theorem rows_getD (A B C D : BitVec 128) :
    (rows A B C D).getD 0 0 = ln A 0 ∧ (rows A B C D).getD 1 0 = ln A 1 ∧ (rows A B C D).getD 2 0 = ln A 2 ∧
    (rows A B C D).getD 3 0 = ln A 3 ∧ (rows A B C D).getD 4 0 = ln B 0 ∧ (rows A B C D).getD 5 0 = ln B 1 ∧
    (rows A B C D).getD 6 0 = ln B 2 ∧ (rows A B C D).getD 7 0 = ln B 3 ∧ (rows A B C D).getD 8 0 = ln C 0 ∧
    (rows A B C D).getD 9 0 = ln C 1 ∧ (rows A B C D).getD 10 0 = ln C 2 ∧ (rows A B C D).getD 11 0 = ln C 3 ∧
    (rows A B C D).getD 12 0 = ln D 0 ∧ (rows A B C D).getD 13 0 = ln D 1 ∧ (rows A B C D).getD 14 0 = ln D 2 ∧
    (rows A B C D).getD 15 0 = ln D 3 := by
  simp [rows]

/-- The doublewords of the four vectors whose words are `W`. -/
theorem dv_rows (A B C D : BitVec 128) (W : List (BitVec 32)) (h : rows A B C D = W) (j : Nat) (hj : j < 8) :
    dv A B C D j = sw W j := by
  subst h
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ := rows_getD A B C D
  obtain _|_|_|_|_|_|_|_|j := j
  all_goals first
    | omega
    | simp only [dv, sw, lo_ln, hi_ln, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]

theorem dv_xor (A B C D A' B' C' D' : BitVec 128) (j : Nat) :
    dv (A ^^^ A') (B ^^^ B') (C ^^^ C') (D ^^^ D') j = dv A B C D j ^^^ dv A' B' C' D' j := by
  obtain _|_|_|_|_|_|_|_|j := j <;> simp only [dv, lo_xor, hi_xor]

/-- The input doublewords as `ld1` reads them. -/
theorem dv_rd (m : Memory) (I : BitVec 64) (j : Nat) (hj : j < 8) :
    dv (m.read128 I) (m.read128 (I + BitVec.ofNat 64 16)) (m.read128 (I + BitVec.ofNat 64 16 + BitVec.ofNat 64 16))
      (m.read128 (I + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) j = m.read64 (adr I j) := by
  rw [Cx.fadd_q809l 16 16, Cx.fadd_q809l 32 16]
  obtain _|_|_|_|_|_|_|_|j := j
  all_goals first
    | omega
    | simp only [dv, adr, lo_rd128, hi_rd128]

/-! ## Input bytes read before earlier output bytes are written -/

theorem read64_congr {m m' : Memory} {a a' : BitVec 64}
    (h : ∀ t, t < 8 → m.read8 (a + BitVec.ofNat 64 t) = m'.read8 (a' + BitVec.ofNat 64 t)) :
    m.read64 a = m'.read64 a' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e1 := ext_read64_q809l m a (i / 8) (by omega)
  have e2 := ext_read64_q809l m' a' (i / 8) (by omega)
  rw [h _ (by omega)] at e1
  have := congrArg (fun x => x.getLsbD (i % 8)) (e1.trans e2.symm)
  simp only [BitVec.getLsbD_extractLsb'] at this
  rw [show 8 * (i / 8) + i % 8 = i by omega] at this
  simpa [show i % 8 < 8 by omega] using this

theorem getD_drop' (P : List (BitVec 8)) (a x : Nat) : (P.drop a).getD x 0 = P.getD (a + x) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Two memories holding the same input bytes from `inp + 64 j` and `inp + 64 j'`. -/
theorem inm_read64 {m m' : Memory} {inp : BitVec 64} {n j j' : Nat} {P : List (BitVec 8)}
    (h : readBytes m (inp + BitVec.ofNat 64 (64 * j)) (n - 64 * j) = P.drop (64 * j))
    (h' : readBytes m' (inp + BitVec.ofNat 64 (64 * j')) (n - 64 * j') = P.drop (64 * j'))
    (hj : j ≤ j') (q : Nat) (hq : q < 8) (hn : 64 * j' + 64 ≤ n) :
    m.read64 (adr (inp + BitVec.ofNat 64 (64 * j')) q) = m'.read64 (adr (inp + BitVec.ofNat 64 (64 * j')) q) := by
  rw [adr_eq _ _ hq]
  refine read64_congr fun t ht => ?_
  have a1 := rbD m (inp + BitVec.ofNat 64 (64 * j)) (n - 64 * j) (64 * (j' - j) + 8 * q + t) (by omega)
  have a2 := rbD m' (inp + BitVec.ofNat 64 (64 * j')) (n - 64 * j') (8 * q + t) (by omega)
  rw [h, getD_drop'] at a1
  rw [h', getD_drop'] at a2
  have e1 : inp + BitVec.ofNat 64 (64 * j') + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 t
      = inp + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 (64 * (j' - j) + 8 * q + t) := by
    rw [Cx.fadd_q809l, Cx.fadd_q809l, Cx.fadd_q809l]; congr 2; omega
  have e2 : inp + BitVec.ofNat 64 (64 * j') + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 t
      = inp + BitVec.ofNat 64 (64 * j') + BitVec.ofNat 64 (8 * q + t) := by
    simp only [Cx.fadd_q809l, Nat.add_assoc]
  rw [e1, ← a1, e1.symm.trans e2, ← a2]
  congr 1; omega

end Q794N
end

section
-- module Solutions.Q809L.Q794N.VMem
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: `ld1`/`st1` (multiple structures, `.4s`/`.16b`, 128-bit registers) on the `Vw` view
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem loadRegs_mk (m : Memory) (k : Nat) : ∀ (vt : BitVec 5) (ea : BitVec 64) (E : State) (V : Vw)
    (pc : BitVec 64), simdLoadRegs .Q128 m k vt ea (mk E V pc) = mk E ⟨V.r, V.sp, V.ps, V.m, ldv m k vt ea V.v⟩ pc := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro vt ea E V pc
    show simdLoadRegs .Q128 m k (vt + 1#5) (ea + BitVec.ofNat 64 16) ((mk E V pc).writeVReg128 vt (m.read128 ea)) = _
    exact ih (vt + 1#5) (ea + BitVec.ofNat 64 16) E ⟨V.r, V.sp, V.ps, V.m, vupd V.v vt (m.read128 ea)⟩ pc

/-- `ld1 {vt..}, [xn]` / `ld1 {vt..}, [xn], #16k`. -/
theorem kld1 {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (size : BitVec 2) (nr : Nat) (n vt : BitVec 5) (post : Bool) (ea : BitVec 64)
    (hdec : decode (word o) = some (.simdLdSt1Multi true true size nr (.gpr n) post 31#5 vt))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n = ea)
    (hr : ∀ b, (V b).m.canRead ea (nr * 16) = true)
    (h : Reach k s₀ (fun b => mk (E b) ⟨if post then Poly.set (V b).r n (ea + BitVec.ofNat 64 (nr * 16)) else (V b).r,
      (V b).sp, (V b).ps, (V b).m, ldv (V b).m nr vt ea (V b).v⟩ pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have rr : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr n) = ea := fun b => by
    rw [← hea b]; exact r64_q809l _ _ _ n hn
  refine kstep hR _ pcv pc' o _ [.memRead ea (nr * 16)] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_read_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, checkRegSPAligned, Bool.not_true, Bool.false_eq_true, if_false, rr b,
      SimdMemSize.ofQ, if_true, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [loadRegs_mk]
    cases post
    · simp only [Bool.false_eq_true, if_false]; subst hpc; rfl
    · simp only [if_true, beq_self_eq_true, CpuState.writeReg64, hn, Bool.false_eq_true, if_false]
      subst hpc; rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkRegSPAligned, Bool.not_true, Bool.false_eq_true,
      if_false, rr b, SimdMemSize.ofQ, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    rfl

/-- `st1 {vt..}, [xn]` / `st1 {vt..}, [xn], #16k`. -/
theorem kst1 {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (size : BitVec 2) (nr : Nat) (n vt : BitVec 5) (post : Bool) (ea : BitVec 64)
    (hdec : decode (word o) = some (.simdLdSt1Multi false true size nr (.gpr n) post 31#5 vt))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n = ea)
    (hw : ∀ b, (V b).m.canWrite ea (nr * 16) = true)
    (h : Reach k s₀ (fun b => mk (E b) ⟨if post then Poly.set (V b).r n (ea + BitVec.ofNat 64 (nr * 16)) else (V b).r,
      (V b).sp, (V b).ps, simdStoreRegs .Q128 (V b).v nr vt ea (V b).m, (V b).v⟩ pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have rr : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr n) = ea := fun b => by
    rw [← hea b]; exact r64_q809l _ _ _ n hn
  refine kstep hR _ pcv pc' o _ [.memWrite ea (nr * 16)] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_write_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, checkRegSPAligned, Bool.not_true, Bool.false_eq_true, if_false, rr b,
      SimdMemSize.ofQ, if_true, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hw b]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    cases post
    · simp only [Bool.false_eq_true, if_false]; subst hpc; rfl
    · simp only [if_true, beq_self_eq_true, CpuState.writeReg64, hn, Bool.false_eq_true, if_false]
      subst hpc; rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkRegSPAligned, Bool.not_true, Bool.false_eq_true,
      if_false, rr b, SimdMemSize.ofQ, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hw b]
    rfl

/-- `st1 {vt..}, [sp]`. -/
theorem kst1sp {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (size : BitVec 2) (nr : Nat) (vt : BitVec 5) (ea : BitVec 64)
    (hdec : decode (word o) = some (.simdLdSt1Multi false true size nr .sp false 0#5 vt))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp = ea)
    (hw : ∀ b, (V b).m.canWrite ea (nr * 16) = true)
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (simdStoreRegs .Q128 (V b).v nr vt ea (V b).m)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have rr : ∀ b, (mk (E b) (V b) pcv).readReg64 .sp = ea := fun b => hea b
  have al : ∀ b, (mk (E b) (V b) pcv).spAligned = true := fun b => by
    simp only [CpuState.spAligned, beq_iff_eq]; exact hsp b
  refine kstep hR _ pcv pc' o _ [.memWrite ea (nr * 16)] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_write_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, checkRegSPAligned, al b, Bool.not_true, Bool.false_eq_true, if_false, rr b,
      SimdMemSize.ofQ, if_true, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hw b]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    subst hpc; rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkRegSPAligned, al b, Bool.not_true, Bool.false_eq_true,
      if_false, rr b, SimdMemSize.ofQ, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hw b]
    rfl

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FullA
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the 256-byte output, part A (`0x10097e0 .. 0x1009848`)

The branch on the bytes left, the scalar block's keystream xor input (into `kra`), and the first
NEON block's keystream xor input (into `v0..v3`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem eorA_ok : eorA.all MI.ok = true := by decide +kernel
theorem eorA_s : MI.sops eorA = [.eor64 5#5 5#5 6#5, .eor64 7#5 7#5 8#5, .eor64 9#5 9#5 10#5,
    .eor64 11#5 11#5 12#5, .eor64 13#5 13#5 14#5, .eor64 15#5 15#5 16#5, .eor64 17#5 17#5 19#5,
    .eor64 20#5 20#5 21#5] := rfl
theorem eorA_v : MI.vops eorA = [.eor 0 0 20, .eor 1 1 21, .eor 2 2 22, .eor 3 3 23] := by decide +kernel

theorem addz (x : BitVec 64) (a : Nat) (c : BitVec 12) :
    x + BitVec.ofNat 64 a + c.zeroExtend 64 = x + BitVec.ofNat 64 (a + c.toNat) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have := c.isLt
  rw [Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64)]; omega

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- Input bytes are readable. -/
theorem rdIn (X : Cx E F lo out inp n) (b : Bool) {m : Memory} (w : Wrote (Ar F lo out n) (E b).mem m)
    (a len : Nat) (h : a + len ≤ n) : m.canRead (inp + BitVec.ofNat 64 a) len = true := by
  refine canRead_of len _ (fun c hc => ?_)
  rw [Cx.fadd_q809l]
  refine readable_congr (w.perm _) (w.vm _) (X.rdi b _ ?_)
  show inp.toNat ≤ _ ∧ _ < inp.toNat + n
  rw [toNat_add_of_q809l _ _ (by have := X.inn; omega)]; omega

/-- Output bytes are writable. -/
theorem rwOut (X : Cx E F lo out inp n) (b : Bool) {m : Memory} (w : Wrote (Ar F lo out n) (E b).mem m)
    (a len : Nat) (h : a + len ≤ n) : RwN m (out + BitVec.ofNat 64 a) len := by
  intro c hc
  rw [Cx.fadd_q809l]
  refine w.isRw (X.rwo b _ ?_)
  show out.toNat ≤ _ ∧ _ < out.toNat + n
  rw [toNat_add_of_q809l _ _ (by have := X.on; omega)]; omega

theorem th0 (v : BitVec 5 → BitVec 128) : th v 0 = rows (v 0#5) (v 1#5) (v 2#5) (v 3#5) := rfl

set_option maxHeartbeats 4000000 in
theorem fullA (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, AH (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) (hge : 256 ≤ n - 64 * i)
    {Q : (Bool → State) → Prop}
    (cont : ∀ W : Bool → Vw, (∀ b, SA (inp := inp) (key b) (nonce b) ctr i (V b) (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x100984c#64) Q) :
    Reach k E (fun b => mk (E b) (V b) 0x10097e0#64) Q := by
  have hR := X.hR
  have hc : ∀ b, Code (V b).m := fun b => X.code' (hV b).sh.frm.w
  have nr : n - 64 * i < 2 ^ 64 := by have := X.hn; omega
  obtain ⟨I, hI⟩ : ∃ I, I = inp + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  have RDI : ∀ b j, j < 8 → (V b).m.canRead (adr I j) 8 = true := fun b j hj => by
    rw [adr_eq _ _ hj, hI, Cx.fadd_q809l]
    exact rdIn X b (hV b).sh.frm.w _ _ (by omega)
  have x1 : ∀ b, (V b).r 1#5 = I := fun b => by rw [(hV b).sh.x1, hI]
  have KSx : ∀ b (j1 j2 : BitVec 5) q (hq : q < 8), kra[q]'(by simp [kra]; omega) = j1 →
      krb[q]'(by simp [krb]; omega) = j2 →
      (V b).r j1 + ((V b).r j2 <<< 32) = sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i)) q :=
    fun b j1 j2 q hq e1 e2 => e1 ▸ e2 ▸ (hV b).kq q hq
  -- b.cc not taken
  refine kpure_q809l hR (fun b => V b) 0x10097e0#64 0x10097e4#64 0x87e0 _ (by decide +kernel) hc (raN.at_q809l _)
    (fun b => ex_bcond_q809l _ _ _ 0xe8#64 _ .CC false (by
      show (!(V b).ps.c) = false
      rw [(hV b).ps, cmpf_c_q809l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr]
      simp; show 256 ≤ n - 64 * i; omega) rfl) ?_
  refine kops hR [.addLsl 5#5 5#5 6#5, .addLsl 7#5 7#5 8#5] rfl 0x87e4 0x10097e4#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) hc
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x10097ec#64 0x10097f0#64 0x87ec 6#5 8#5 1#5 0#64 (adr I 0)
    (fun b => (V b).m.read64 (adr I 0)) (fun b => (V b).m.read64 (adr I 1)) (by decide +kernel)
    hc (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, Poly.set, if_false]; rw [x1 b]; exact BitVec.add_zero _)
    (fun b => RDI b 0 (by omega)) (fun b => RDI b 1 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kops hR [.addLsl 9#5 9#5 10#5, .addLsl 11#5 11#5 12#5] rfl 0x87f0 0x10097f0#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) hc
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x10097f8#64 0x10097fc#64 0x87f8 10#5 12#5 1#5 0x10#64 (adr I 2)
    (fun b => (V b).m.read64 (adr I 2)) (fun b => (V b).m.read64 (adr I 3)) (by decide +kernel)
    hc (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, Poly.set, if_false]; rw [x1 b]; rfl)
    (fun b => RDI b 2 (by omega)) (fun b => RDI b 3 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kops hR [.addLsl 13#5 13#5 14#5, .addLsl 15#5 15#5 16#5] rfl 0x87fc 0x10097fc#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) hc
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x1009804#64 0x1009808#64 0x8804 14#5 16#5 1#5 0x20#64 (adr I 4)
    (fun b => (V b).m.read64 (adr I 4)) (fun b => (V b).m.read64 (adr I 5)) (by decide +kernel)
    hc (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, Poly.set, if_false]; rw [x1 b]; rfl)
    (fun b => RDI b 4 (by omega)) (fun b => RDI b 5 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kops hR [.addLsl 17#5 17#5 19#5, .addLsl 20#5 20#5 21#5] rfl 0x8808 0x1009808#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) hc
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x1009810#64 0x1009814#64 0x8810 19#5 21#5 1#5 0x30#64 (adr I 6)
    (fun b => (V b).m.read64 (adr I 6)) (fun b => (V b).m.read64 (adr I 7)) (by decide +kernel)
    hc (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, Poly.set, if_false]; rw [x1 b]; rfl)
    (fun b => RDI b 6 (by omega)) (fun b => RDI b 7 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kops hR [.addi 1#5 1#5 0x040#12] rfl 0x8814 0x1009814#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) hc
    (raN.seg_q809l _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  have ea1 : I + (0x040#12).zeroExtend 64 = inp + BitVec.ofNat 64 (64 * (i + 1)) := by
    rw [hI, addz]; congr 2
  refine kld1 hR 0x1009818#64 0x100981c#64 0x8818 0#2 4 1#5 20#5 true (inp + BitVec.ofNat 64 (64 * (i + 1)))
    (by decide +kernel) hc (raN.at_q809l _) rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, Poly.set, if_true, if_false]; rw [x1 b, ea1])
    (fun b => rdIn X b (hV b).sh.frm.w _ _ (by omega)) ?_
  refine kmi_q809l hR eorA eorA_ok 0x881c 0x100981c#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hc (raN.seg_q809l _ 12 (by decide) (by decide)) ?_
  refine cont _ (fun b => ?_)
  rw [foldl_mi_q809l, eorA_s, eorA_v]
  have vv : ∀ (v : BitVec 5 → BitVec 128) (m : Memory) (ea : BitVec 64),
      vrun [.eor 0 0 20, .eor 1 1 21, .eor 2 2 22, .eor 3 3 23] (ldv m 4 20#5 ea v) =
        vupd (vupd (vupd (vupd (vupd (vupd (vupd (vupd v 20#5 (m.read128 ea)) 21#5 (m.read128 (ea + BitVec.ofNat 64 16)))
          22#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)))
          23#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)))
          0#5 (v 0#5 ^^^ m.read128 ea)) 1#5 (v 1#5 ^^^ m.read128 (ea + BitVec.ofNat 64 16)))
          2#5 (v 2#5 ^^^ m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)))
          3#5 (v 3#5 ^^^ m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) := by
    intro v m ea
    funext j
    simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, ldv, vupd]
    by_cases h0 : j = 0#5 <;> by_cases h1 : j = 1#5 <;> by_cases h2 : j = 2#5 <;> by_cases h3 : j = 3#5 <;>
      simp (config := { decide := true }) [h0, h1, h2, h3]
  refine ⟨rfl, rfl, rfl, fun q hq => ?_, ?_, fun j hj => ?_, fun q hq => ?_, fun j hj => ?_⟩
  · obtain _|_|_|_|_|_|_|_|q := q
    all_goals first
      | omega
      | simp (config := { decide := true }) only [kra, List.getElem_cons_zero, List.getElem_cons_succ,
          List.foldl, Op.f, setR_r, Poly.set, if_true, if_false]
    · rw [KSx b 5#5 6#5 0 (by omega) rfl rfl, hI]
    · rw [KSx b 7#5 8#5 1 (by omega) rfl rfl, hI]
    · rw [KSx b 9#5 10#5 2 (by omega) rfl rfl, hI]
    · rw [KSx b 11#5 12#5 3 (by omega) rfl rfl, hI]
    · rw [KSx b 13#5 14#5 4 (by omega) rfl rfl, hI]
    · rw [KSx b 15#5 16#5 5 (by omega) rfl rfl, hI]
    · rw [KSx b 17#5 19#5 6 (by omega) rfl rfl, hI]
    · rw [KSx b 20#5 21#5 7 (by omega) rfl rfl, hI]
  · simp (config := { decide := true }) only [List.foldl, Op.f, setR_r, Poly.set, if_true, if_false]
    rw [Cx.fadd_q809l]; congr 2 <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [List.foldl, Op.f, setR_r, Poly.set, if_true, if_false]
  · simp only [setR_v, setR_m]
    rw [vv]
    simp (config := { decide := true }) only [vupd, if_true, if_false]
    rw [dv_xor, dv_rows _ _ _ _ _ ((th0 _).symm.trans (hV b).k1) q hq, dv_rd _ _ q hq]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [setR_v]
    rw [vv]
    simp only [vupd, hj, if_false]

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FullB
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the 256-byte output, part B (`0x100984c .. 0x1009870`)

The second NEON block's input load, the scalar block's stores, the counter steps.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem vop27 : vop (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1b#5 0x1b#5) = some (.add 27 27 31) := by
  decide +kernel
theorem vop28 : vop (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1c#5 0x1c#5) = some (.add 28 28 31) := by
  decide +kernel
theorem vop29 : vop (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1d#5 0x1d#5) = some (.add 29 29 31) := by
  decide +kernel

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem ldv4 (v : BitVec 5 → BitVec 128) (m : Memory) (ea : BitVec 64) :
    ldv m 4 20#5 ea v = vupd (vupd (vupd (vupd v 20#5 (m.read128 ea)) 21#5 (m.read128 (ea + BitVec.ofNat 64 16)))
      22#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)))
      23#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) := rfl

set_option maxHeartbeats 4000000 in
theorem fullB (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V W : Bool → Vw)
    (hV : ∀ b, AH (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) (hge : 256 ≤ n - 64 * i)
    (hW : ∀ b, SA (inp := inp) (key b) (nonce b) ctr i (V b) (W b))
    {Q : (Bool → State) → Prop}
    (cont : ∀ U : Bool → Vw, (∀ b, SB (out := out) (inp := inp) (key b) (nonce b) ctr i (V b) (U b)) →
      Reach k E (fun b => mk (E b) (U b) 0x1009874#64) Q) :
    Reach k E (fun b => mk (E b) (W b) 0x100984c#64) Q := by
  have hR := X.hR
  have hc : ∀ b, Code (W b).m := fun b => by rw [(hW b).m]; exact X.code' (hV b).sh.frm.w
  obtain ⟨O, hO⟩ : ∃ O, O = out + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Bool → Nat → BitVec 64, D = fun b => dI (key b) (nonce b) ctr i (V b).m inp := ⟨_, rfl⟩
  have RWO : ∀ b j, j < 8 → RwN (W b).m (adr O j) 8 := fun b j hj => by
    rw [adr_eq _ _ hj, hO, Cx.fadd_q809l, (hW b).m]
    exact rwOut X b (hV b).sh.frm.w _ _ (by omega)
  have MC : ∀ b k, k ≤ 8 → Code (wpre (W b).m O (D b) k) ∧
      ∀ j, j < 8 → RwN (wpre (W b).m O (D b) k) (adr O j) 8 := by
    intro b k hk
    induction k with
    | zero => exact ⟨hc b, fun j hj => RWO b j hj⟩
    | succ k ih =>
      have ih := ih (by omega)
      exact ⟨code_write64_q809l _ ih.1 (ih.2 k (by omega)), fun j hj => rwN_write64_q809l _ _ (ih.2 j hj)⟩
  have x0 : ∀ b, (W b).r 0#5 = O := fun b => by
    rw [(hW b).oth 0#5 (by simp), (hV b).sh.x0, hO]
  have Dd : ∀ b (j : BitVec 5) q (hq : q < 8), kra[q]'(by simp [kra]; omega) = j → (W b).r j = D b q :=
    fun b j q hq e => by rw [← e, (hW b).d q hq, hD]; rfl
  refine kld1 hR 0x100984c#64 0x1009850#64 0x884c 0#2 4 1#5 20#5 true (inp + BitVec.ofNat 64 (64 * (i + 2)))
    (by decide +kernel) hc (raN.at_q809l _) rfl (fun b => (hW b).x1)
    (fun b => by rw [(hW b).m]; exact rdIn X b (hV b).sh.frm.w _ _ (by omega)) ?_
  refine kstpX hR 0x1009850#64 0x1009854#64 0x8850 5#5 7#5 0#5 0#64 (adr O 0)
    (fun b => D b 0) (fun b => D b 1) (fun b => wpre (W b).m O (D b) 2) (by decide +kernel) hc (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [Poly.set, if_true, if_false]; rw [x0 b]; exact BitVec.add_zero _)
    (fun b => by simp (config := { decide := true }) only [Poly.set, if_true, if_false]; exact Dd b 5#5 0 (by omega) rfl)
    (fun b => by simp (config := { decide := true }) only [Poly.set, if_true, if_false]; exact Dd b 7#5 1 (by omega) rfl)
    (fun b => (MC b 0 (by omega)).2 0 (by omega)) (fun b => (MC b 0 (by omega)).2 1 (by omega)) (fun b => rfl) ?_
  refine kmi_q809l hR [.s (.addi 28#5 28#5 0x004#12)] rfl 0x8854 0x1009854#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl
    (by decide) (by decide) (fun b => (MC b 2 (by omega)).1) (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  simp only [List.foldl, MI.f, Op.f]
  refine kstpX hR 0x1009858#64 0x100985c#64 0x8858 9#5 11#5 0#5 0x10#64 (adr O 2)
    (fun b => D b 2) (fun b => D b 3) (fun b => wpre (W b).m O (D b) 4) (by decide +kernel)
    (fun b => (MC b 2 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; rw [x0 b]; rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact Dd b 9#5 2 (by omega) rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact Dd b 11#5 3 (by omega) rfl)
    (fun b => (MC b 2 (by omega)).2 2 (by omega)) (fun b => (MC b 2 (by omega)).2 3 (by omega)) (fun b => rfl) ?_
  refine kmi_q809l hR [.v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1b#5 0x1b#5)] rfl 0x885c 0x100985c#64
    (dec_mi_q809l _ _ (by decide +kernel)) rfl
    (by decide) (by decide) (fun b => (MC b 4 (by omega)).1) (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  simp only [List.foldl, MI.f, vop27]
  refine kstpX hR 0x1009860#64 0x1009864#64 0x8860 13#5 15#5 0#5 0x20#64 (adr O 4)
    (fun b => D b 4) (fun b => D b 5) (fun b => wpre (W b).m O (D b) 6) (by decide +kernel)
    (fun b => (MC b 4 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; rw [x0 b]; rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact Dd b 13#5 4 (by omega) rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact Dd b 15#5 5 (by omega) rfl)
    (fun b => (MC b 4 (by omega)).2 4 (by omega)) (fun b => (MC b 4 (by omega)).2 5 (by omega)) (fun b => rfl) ?_
  refine kmi_q809l hR [.v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1c#5 0x1c#5)] rfl 0x8864 0x1009864#64
    (dec_mi_q809l _ _ (by decide +kernel)) rfl
    (by decide) (by decide) (fun b => (MC b 6 (by omega)).1) (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  simp only [List.foldl, MI.f, vop28]
  refine kstpX hR 0x1009868#64 0x100986c#64 0x8868 17#5 20#5 0#5 0x30#64 (adr O 6)
    (fun b => D b 6) (fun b => D b 7) (fun b => wpre (W b).m O (D b) 8) (by decide +kernel)
    (fun b => (MC b 6 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; rw [x0 b]; rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact Dd b 17#5 6 (by omega) rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact Dd b 20#5 7 (by omega) rfl)
    (fun b => (MC b 6 (by omega)).2 6 (by omega)) (fun b => (MC b 6 (by omega)).2 7 (by omega)) (fun b => rfl) ?_
  refine kmi_q809l hR [.v (Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1d#5 0x1d#5), .s (.addi 0#5 0#5 0x040#12)]
    rfl 0x886c 0x100986c#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl
    (by decide) (by decide) (fun b => (MC b 8 (by omega)).1) (raN.seg_q809l _ 2 (by decide) (by decide)) ?_
  simp only [List.foldl, MI.f, vop29, Op.f]
  refine cont _ (fun b => ⟨?_, (hW b).sp, (hW b).ps, ?_, ?_, ?_, fun j hj => ?_, fun q hq => ?_, fun q hq => ?_,
    fun j hj => ?_, fun j hj => ?_⟩)
  · show wpre (W b).m O (D b) 8 = _
    rw [(hW b).m, hD, hO]; rfl
  · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
    rw [x0 b, hO, addz]; congr 2
  · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
    rw [Cx.fadd_q809l]; congr 2 <;> omega
  · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
    rw [(hW b).oth 28#5 (by simp)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
      exact (hW b).oth _ (by simp)
  · simp (config := { decide := true }) only [setR_v, setM_v, VOp.f, vupd, ldv4, if_true, if_false]
    exact (hW b).v1 q hq
  · simp (config := { decide := true }) only [setR_v, setM_v, VOp.f, vupd, ldv4, if_true, if_false]
    rw [dv_rd _ _ q hq, (hW b).m]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl|rfl|rfl <;>
    · simp (config := { decide := true }) only [setR_v, setM_v, VOp.f, vupd, ldv4, if_true, if_false]
      rw [(hW b).vo _ (by simp)]; exact congrArg _ ((hW b).vo 31#5 (by simp))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [setR_v, setM_v, VOp.f, vupd, ldv4, show (27 : BitVec 5) = 27#5 from rfl,
      show (28 : BitVec 5) = 28#5 from rfl, show (29 : BitVec 5) = 29#5 from rfl, hj, if_false]
    exact (hW b).vo j (by simp [hj])

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FullC
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the 256-byte output, part C (`0x1009874 .. 0x10098a4`) and the loop branch

The three NEON blocks' stores (the third block's input loaded after the first two blocks'
outputs), then `b.hi` back to the loop head or on to the epilogue.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem eorB_ok : eorB.all MI.ok = true := by decide +kernel
theorem eorC_ok : eorC.all MI.ok = true := by decide +kernel
theorem eorB_s : MI.sops eorB = [] := rfl
theorem eorC_s : MI.sops eorC = [] := rfl
theorem eorB_v : MI.vops eorB = [.eor 4 4 20, .eor 5 5 21, .eor 6 6 22, .eor 7 7 23] := by decide +kernel
theorem eorC_v : MI.vops eorC = [.eor 16 16 0, .eor 17 17 1, .eor 18 18 2, .eor 19 19 3] := by decide +kernel

theorem pk_add4 (a b : BitVec 32) (h : a.toNat + 4 < 2 ^ 32) :
    pk a b + (4#12).zeroExtend 64 = pk (a + 4#32) b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_pk, toNat_pk, BitVec.toNat_add]
  have := b.isLt
  show (a.toNat + 2 ^ 32 * b.toNat + 4) % 2 ^ 64 = (a.toNat + 4) % 2 ^ 32 + 2 ^ 32 * b.toNat
  omega

theorem rows_add4 {A B C D : BitVec 128} {K N : List (BitVec 8)} {c : BitVec 32}
    (h : rows A B C D = initState K c N) :
    rows A B C (vadd D (P4 4#32 0#32 0#32 0#32)) = initState K (c + 4#32) N := by
  rw [initState_eq] at h ⊢
  simp only [rows, List.cons.injEq] at h ⊢
  rw [ln_vadd _ _ 0 (by omega), ln_vadd _ _ 1 (by omega), ln_vadd _ _ 2 (by omega), ln_vadd _ _ 3 (by omega)]
  simp only [ln_P4_0, ln_P4_1, ln_P4_2, ln_P4_3, BitVec.add_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, by rw [h12], h13, h14, h15, trivial⟩

theorem wblk_congr (m : Memory) (O : BitVec 64) {D D' : Nat → BitVec 64} (h : ∀ q, q < 8 → D q = D' q) :
    wblk m O D = wblk m O D' := by
  unfold wblk
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
    h 6 (by omega), h 7 (by omega)]

theorem th4 (v : BitVec 5 → BitVec 128) : th v 4 = rows (v 4#5) (v 5#5) (v 6#5) (v 7#5) := rfl
theorem th16 (v : BitVec 5 → BitVec 128) : th v 16 = rows (v 16#5) (v 17#5) (v 18#5) (v 19#5) := rfl

theorem ldv0 (v : BitVec 5 → BitVec 128) (m : Memory) (ea : BitVec 64) :
    ldv m 4 0#5 ea v = vupd (vupd (vupd (vupd v 0#5 (m.read128 ea)) 1#5 (m.read128 (ea + BitVec.ofNat 64 16)))
      2#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)))
      3#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) := rfl

/-- `st1 {vt..vt+3}, [xn], #64`, the memory named. -/
theorem kst1m {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (n vt : BitVec 5) (ea : BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.simdLdSt1Multi false true 0#2 4 (.gpr n) true 31#5 vt))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n = ea)
    (hw : ∀ b, (V b).m.canWrite ea 64 = true)
    (hm : ∀ b, simdStoreRegs .Q128 (V b).v 4 vt ea (V b).m = m' b)
    (h : Reach k s₀ (fun b => mk (E b) ⟨Poly.set (V b).r n (ea + BitVec.ofNat 64 64),
      (V b).sp, (V b).ps, m' b, (V b).v⟩ pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kst1 hR pcv pc' o 0#2 4 n vt true ea hdec hc hra hn hea hw ?_ ha hpc ho h4
  simp only [hm]
  exact h

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- The shape after a full block, for any view with the right memory and pointers. -/
theorem sh_next (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {i : Nat} {V W : Vw} (h : Sh (E b) F lo out inp n key nonce P ctr i V) (hlt : 64 * (i + 1) < n)
    (hm : W.m = wblk V.m (out + BitVec.ofNat 64 (64 * i)) (dI key nonce ctr i V.m inp))
    (hsp : W.sp = V.sp) (hv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat ≤ 15 → W.v j = V.v j)
    (h0 : W.r 0#5 = out + BitVec.ofNat 64 (64 * (i + 1))) (h1 : W.r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 1)))
    (h29 : W.r 29#5 = V.r 29#5) (h31 : W.r 31#5 = V.r 31#5) :
    Sh (E b) F lo out inp n key nonce P ctr (i + 1) W := by
  have BM := blk_mem X b h (by omega) _ (fun j _ => rfl)
  exact ⟨⟨h29.trans h.frm.x29, hsp.trans h.frm.sp, by rw [hm]; exact BM.2.1, h31.trans h.frm.r31,
    fun j a c => by rw [hv j a c]; exact h.frm.v j a c, by rw [hm]; exact BM.1⟩,
    h0, h1, hlt, h.plen, h.nw, by rw [hm]; exact BM.2.2.1, by rw [hm]; exact BM.2.2.2⟩

theorem sh_shv (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {i j : Nat} {V : Vw} (M : Memory) (h : Sh (E b) F lo out inp n key nonce P ctr (i + j) (shv out inp V (i + j) M))
    (hlt : 64 * (i + j + 1) < n) :
    Sh (E b) F lo out inp n key nonce P ctr (i + j + 1)
      (shv out inp V (i + j + 1) (wblk M (out + BitVec.ofNat 64 (64 * (i + j))) (dI key nonce ctr (i + j) M inp))) :=
  by
  refine sh_next X b h hlt ?_ rfl (fun _ _ _ => rfl) ?_ ?_ ?_ ?_
  · rfl
  all_goals simp (config := { decide := true }) only [shv, Poly.set, if_true, if_false]

set_option maxHeartbeats 4000000 in
theorem fullC (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V U : Bool → Vw)
    (hV : ∀ b, AH (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) (hge : 256 ≤ n - 64 * i)
    (hU : ∀ b, SB (out := out) (inp := inp) (key b) (nonce b) ctr i (V b) (U b))
    (IH : ∀ W : Bool → Vw, (∀ b, LH256 (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 4) (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x10093c0#64) (Fin E F lo out n key nonce P ctr)) :
    Reach k E (fun b => mk (E b) (U b) 0x1009874#64) (Fin E F lo out n key nonce P ctr) := by
  have hR := X.hR
  -- the block memories
  obtain ⟨M1, hM1⟩ : ∃ M1 : Bool → Memory, M1 = fun b =>
      wblk (V b).m (out + BitVec.ofNat 64 (64 * (i + 0))) (dI (key b) (nonce b) ctr (i + 0) (V b).m inp) := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M2 : Bool → Memory, M2 = fun b =>
      wblk (M1 b) (out + BitVec.ofNat 64 (64 * (i + 1))) (dI (key b) (nonce b) ctr (i + 1) (M1 b) inp) := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M3 : Bool → Memory, M3 = fun b =>
      wblk (M2 b) (out + BitVec.ofNat 64 (64 * (i + 2))) (dI (key b) (nonce b) ctr (i + 2) (M2 b) inp) := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M4 : Bool → Memory, M4 = fun b =>
      wblk (M3 b) (out + BitVec.ofNat 64 (64 * (i + 3))) (dI (key b) (nonce b) ctr (i + 3) (M3 b) inp) := ⟨_, rfl⟩
  have S0 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 0) (shv out inp (V b) (i + 0) (V b).m) :=
    fun b => Sh.congr' (hV b).sh rfl rfl (fun _ _ _ => rfl) ((shv_r_q809l ..).1.trans (hV b).sh.x0.symm)
      ((shv_r_q809l ..).2.1.trans (hV b).sh.x1.symm) (shv_r_q809l ..).2.2.1 (shv_r_q809l ..).2.2.2
  have S1 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 1) (shv out inp (V b) (i + 1) (M1 b)) :=
    fun b => by rw [hM1]; exact sh_shv X b _ (S0 b) (by omega)
  have S2 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 2) (shv out inp (V b) (i + 2) (M2 b)) :=
    fun b => by rw [hM2]; exact sh_shv X b _ (S1 b) (by omega)
  have S3 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 3) (shv out inp (V b) (i + 3) (M3 b)) :=
    fun b => by rw [hM3]; exact sh_shv X b _ (S2 b) (by omega)
  have B3 := fun b => blk_mem X b (S3 b) (by omega) _ (fun j _ => rfl)
  have Um : ∀ b, (U b).m = M1 b := fun b => by rw [(hU b).m, hM1]; rfl
  have C1 : ∀ b, Code (M1 b) := fun b => X.code' (S1 b).frm.w
  have C2 : ∀ b, Code (M2 b) := fun b => X.code' (S2 b).frm.w
  have C3 : ∀ b, Code (M3 b) := fun b => X.code' (S3 b).frm.w
  -- the stored doublewords
  have E1 : ∀ b q, q < 8 → dv ((U b).v 0#5) ((U b).v 1#5) ((U b).v 2#5) ((U b).v 3#5) q =
      dI (key b) (nonce b) ctr (i + 1) (M1 b) inp q := fun b q hq => by
    rw [(hU b).v1 q hq]; unfold dI; congr 1
    exact inm_read64 (m := (V b).m) (m' := M1 b) (S0 b).inm (S1 b).inm (by omega) q hq (by omega)
  have E2 : ∀ b q, q < 8 → dv ((U b).v 4#5 ^^^ (U b).v 20#5) ((U b).v 5#5 ^^^ (U b).v 21#5)
      ((U b).v 6#5 ^^^ (U b).v 22#5) ((U b).v 7#5 ^^^ (U b).v 23#5) q =
      dI (key b) (nonce b) ctr (i + 2) (M2 b) inp q := fun b q hq => by
    have k2 : rows ((U b).v 4#5) ((U b).v 5#5) ((U b).v 6#5) ((U b).v 7#5) =
        ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (i + 2)) := by
      rw [(hU b).vo 4#5 (by simp), (hU b).vo 5#5 (by simp), (hU b).vo 6#5 (by simp), (hU b).vo 7#5 (by simp)]
      exact (th4 _).symm.trans (hV b).k2
    rw [dv_xor, dv_rows _ _ _ _ _ k2 q hq, (hU b).v20 q hq]; unfold dI; congr 1
    exact inm_read64 (m := (V b).m) (m' := M2 b) (S0 b).inm (S2 b).inm (by omega) q hq (by omega)
  have E3 : ∀ b q, q < 8 → dv ((U b).v 16#5 ^^^ (M2 b).read128 (inp + BitVec.ofNat 64 (64 * (i + 3))))
      ((U b).v 17#5 ^^^ (M2 b).read128 (inp + BitVec.ofNat 64 (64 * (i + 3)) + BitVec.ofNat 64 16))
      ((U b).v 18#5 ^^^ (M2 b).read128 (inp + BitVec.ofNat 64 (64 * (i + 3)) + BitVec.ofNat 64 16 + BitVec.ofNat 64 16))
      ((U b).v 19#5 ^^^ (M2 b).read128 (inp + BitVec.ofNat 64 (64 * (i + 3)) + BitVec.ofNat 64 16 +
        BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) q =
      dI (key b) (nonce b) ctr (i + 3) (M3 b) inp q := fun b q hq => by
    have k3 : rows ((U b).v 16#5) ((U b).v 17#5) ((U b).v 18#5) ((U b).v 19#5) =
        ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (i + 3)) := by
      rw [(hU b).vo 16#5 (by simp), (hU b).vo 17#5 (by simp), (hU b).vo 18#5 (by simp), (hU b).vo 19#5 (by simp)]
      exact (th16 _).symm.trans (hV b).k3
    rw [dv_xor, dv_rows _ _ _ _ _ k3 q hq, dv_rd _ _ q hq]; unfold dI; congr 1
    exact inm_read64 (m := M2 b) (m' := M3 b) (S2 b).inm (S3 b).inm (by omega) q hq (by omega)
  suffices H : ∀ Z : Bool → Vw, (∀ b, (Z b).m = M4 b ∧ (Z b).sp = (V b).sp ∧ (Z b).ps = (V b).ps ∧
      (Z b).r 0#5 = out + BitVec.ofNat 64 (64 * (i + 4)) ∧ (Z b).r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 4)) ∧
      (∀ j : BitVec 5, j ∈ [2#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5] → (Z b).r j = (U b).r j) ∧
      (∀ j : BitVec 5, j ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5, 18#5, 19#5] → (Z b).v j = (U b).v j)) →
      Reach k E (fun b => mk (E b) (Z b) 0x10098a4#64) (Fin E F lo out n key nonce P ctr) by
    refine kst1m hR 0x1009874#64 0x1009878#64 0x8874 0#5 0#5 (out + BitVec.ofNat 64 (64 * (i + 1))) M2
      (by decide +kernel) (fun b => by rw [Um]; exact C1 b) (raN.at_q809l _) rfl (fun b => (hU b).x0)
      (fun b => by rw [Um]; exact canWrite_rw_q809l (rwOut X b (S1 b).frm.w _ _ (by omega)))
      (fun b => by rw [st4_wblk, Um, hM2]; exact wblk_congr _ _ (E1 b)) ?_
    refine kld1 hR 0x1009878#64 0x100987c#64 0x8878 0#2 4 1#5 0#5 true (inp + BitVec.ofNat 64 (64 * (i + 3)))
      (by decide +kernel) C2 (raN.at_q809l _) rfl
      (fun b => by simp (config := { decide := true }) only [Poly.set, if_false]; exact (hU b).x1)
      (fun b => rdIn X b (S2 b).frm.w _ _ (by omega)) ?_
    refine kmi_q809l hR eorB eorB_ok 0x887c 0x100987c#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
      (by decide) C2 (raN.seg_q809l _ 4 (by decide) (by decide)) ?_
    simp only [foldl_mi_q809l, eorB_s, eorB_v, List.foldl_nil]
    refine kst1m hR 0x100988c#64 0x1009890#64 0x888c 0#5 4#5 (out + BitVec.ofNat 64 (64 * (i + 2))) M3
      (by decide +kernel) C2 (raN.at_q809l _) rfl
      (fun b => by
        simp (config := { decide := true }) only [Poly.set, if_true, if_false]
        rw [Cx.fadd_q809l]; congr 2 <;> omega)
      (fun b => canWrite_rw_q809l (rwOut X b (S2 b).frm.w _ _ (by omega)))
      (fun b => by
        rw [st4_wblk, hM3]
        apply wblk_congr
        intro q hq
        rw [← E2 b q hq]
        congr 1 <;> simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, ldv0, if_true, if_false]) ?_
    refine kmi_q809l hR eorC eorC_ok 0x8890 0x1009890#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
      (by decide) C3 (raN.seg_q809l _ 4 (by decide) (by decide)) ?_
    simp only [foldl_mi_q809l, eorC_s, eorC_v, List.foldl_nil]
    refine kst1m hR 0x10098a0#64 0x10098a4#64 0x88a0 0#5 16#5 (out + BitVec.ofNat 64 (64 * (i + 3))) M4
      (by decide +kernel) C3 (raN.at_q809l _) rfl
      (fun b => by
        simp (config := { decide := true }) only [Poly.set, if_true, if_false]
        rw [Cx.fadd_q809l]; congr 2 <;> omega)
      (fun b => canWrite_rw_q809l (rwOut X b (S3 b).frm.w _ _ (by omega)))
      (fun b => by
        rw [st4_wblk, hM4]
        apply wblk_congr
        intro q hq
        rw [← E3 b q hq]
        congr 1 <;> simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, ldv0, if_true, if_false]) ?_
    refine H _ (fun b => ⟨rfl, (hU b).sp, (hU b).ps, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩)
    · simp (config := { decide := true }) only [Poly.set, if_true, if_false]
      rw [Cx.fadd_q809l]; congr 2 <;> omega
    · simp (config := { decide := true }) only [Poly.set, if_true, if_false]
      rw [Cx.fadd_q809l]; congr 2 <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp (config := { decide := true }) only [Poly.set, if_true, if_false]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp only [vrun, List.foldl, VOp.f, vupd, ldv0, show (4 : BitVec 5) = 4#5 from rfl,
        show (5 : BitVec 5) = 5#5 from rfl, show (6 : BitVec 5) = 6#5 from rfl, show (7 : BitVec 5) = 7#5 from rfl,
        show (16 : BitVec 5) = 16#5 from rfl, show (17 : BitVec 5) = 17#5 from rfl,
        show (18 : BitVec 5) = 18#5 from rfl, show (19 : BitVec 5) = 19#5 from rfl, hj, if_false]
  intro Z hZ
  subst hM4
  have nr : n - 64 * i < 2 ^ 64 := by have := X.hn; omega
  have Zc : ∀ b, Code (Z b).m := fun b => by rw [(hZ b).1]; exact X.code' (B3 b).1
  have psC : ∀ b, (Z b).ps = cmpf (BitVec.ofNat 64 (n - 64 * i)) ((0x100#12).zeroExtend 64) := fun b => by
    rw [(hZ b).2.2.1, (hV b).ps]
  have psc : ∀ b, (Z b).ps.c = true := fun b => by
    rw [psC, cmpf_c_q809l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr]; simp; show 256 ≤ n - 64 * i; omega
  have psZ : ∀ b, (Z b).ps.z = decide (n - 64 * i = 256) := fun b => by
    rw [psC, cmpf_z]
    apply decide_eq_decide.mpr
    constructor
    · intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr] at this; exact this
    · intro e; rw [e]; rfl
  have Zr : ∀ b (j : BitVec 5), j ∈ [2#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5, 30#5, 31#5] →
      (Z b).r j = (V b).r j := fun b j hj => by
    rw [(hZ b).2.2.2.2.2.1 j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    exact (hU b).oth j hj
  have Zv : ∀ b (j : BitVec 5), j ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5,
      22#5, 23#5, 27#5, 28#5, 29#5] → (Z b).v j = (V b).v j := fun b j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rw [(hZ b).2.2.2.2.2.2 j (by simp [hj])]
    exact (hU b).vo j (by simp [hj])
  have frm : ∀ b, Frm (E b) F lo out n (Z b) := fun b =>
    ⟨(Zr b 29#5 (by simp)).trans (hV b).sh.frm.x29, (hZ b).2.1.trans (hV b).sh.frm.sp,
      by rw [(hZ b).1]; exact (B3 b).2.1, (Zr b 31#5 (by simp)).trans (hV b).sh.frm.r31,
      fun j a c => by
        rw [Zv b j (fun h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at a c)]
        exact (hV b).sh.frm.v j a c,
      by rw [(hZ b).1]; exact (B3 b).1⟩
  by_cases heq : n - 64 * i = 256
  · refine kpure_q809l hR (fun b => Z b) _ 0x10098a8#64 0x88a4 _ (by decide +kernel) Zc (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0xfffffffffffffb1c#64 _ .HI false (by
        show ((Z b).ps.c && !(Z b).ps.z) = false; rw [psc, psZ]; simp [heq]) rfl) ?_
    refine epiN X raN 0x88a8 (Or.inl rfl) epiN_dec1 Z frm
      (fun b m => readBytes m out n = chacha20Encrypt (key b) ctr (nonce b) (P b)) (fun b => ?_)
    have h := (B3 b).2.2.1
    rw [show 64 * (i + 3 + 1) = n by omega] at h
    rw [(hZ b).1]
    refine h.trans (List.take_of_length_le ?_)
    rw [enc_len_q809l, (hV b).sh.plen]
  · refine kpure_q809l hR (fun b => Z b) _ 0x10093c0#64 0x88a4 _ (by decide +kernel) Zc (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0xfffffffffffffb1c#64 _ .HI true (by
        show ((Z b).ps.c && !(Z b).ps.z) = true; rw [psc, psZ]; simp [heq]) rfl) ?_
    have v24 : ∀ b, (Z b).v 24#5 = (V b).v 24#5 := fun b => Zv b _ (by decide)
    have v25 : ∀ b, (Z b).v 25#5 = (V b).v 25#5 := fun b => Zv b _ (by decide)
    have v26 : ∀ b, (Z b).v 26#5 = (V b).v 26#5 := fun b => Zv b _ (by decide)
    have v31 : ∀ b, (Z b).v 31#5 = (V b).v 31#5 := fun b => Zv b _ (by decide)
    have vA : ∀ b (j : BitVec 5), j ∈ [27#5, 28#5, 29#5] → (Z b).v j = vadd ((V b).v j) (P4 4#32 0#32 0#32 0#32) :=
      fun b j hj => by
        rw [(hZ b).2.2.2.2.2.2 j (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
          rcases hj with rfl|rfl|rfl <;> decide), (hU b).vA j hj, (hV b).one]
    have ctr4 : ∀ a, ctr + BitVec.ofNat 32 (i + a) + 4#32 = ctr + BitVec.ofNat 32 (i + 4 + a) := fun a => by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine IH Z (fun b => ⟨sh_next X b (S3 b) (by omega) (hZ b).1 (hZ b).2.1 (fun j a c => ?_) (hZ b).2.2.2.1
      (hZ b).2.2.2.2.1 ((Zr b 29#5 (by simp)).trans (shv_r_q809l ..).2.2.1.symm)
      ((Zr b 31#5 (by simp)).trans (shv_r_q809l ..).2.2.2.symm), ?_, fun q hq => ?_, ?_, ?_, ?_, ?_⟩)
    · rw [Zv b j (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at a c)]
      rfl
    · rw [Zr b 2#5 (by simp), (hV b).x2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr]
      show (2 ^ 64 - 256 + (n - 64 * i)) % 2 ^ 64 = (n - 64 * (i + 4)) % 2 ^ 64
      omega
    · by_cases h6 : q = 6
      · subst h6
        show (Z b).r 28#5 = _
        rw [(hZ b).2.2.2.2.2.1 28#5 (by decide), (hU b).x28, show (V b).r 28#5 = _ from (hV b).st 6 (by omega)]
        simp only [sw, initState_eq, List.getD]
        show pk (ctr + BitVec.ofNat 32 i) _ + _ = pk (ctr + BitVec.ofNat 32 (i + 4)) _
        rw [pk_add4 _ _ ?_]
        · congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · have := (hV b).sh.nw
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have : i + 4 < (n + 63) / 64 := by omega
          omega
      · have hm : sreg[q]'(by simp [sreg]; omega) ∈ [2#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5, 30#5, 31#5] := by
          obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | simp [sreg]
        rw [Zr b _ hm, (hV b).st q hq]
        exact sw_ctr _ _ _ _ q hq h6
    · rw [v24, v25, v26, vA b 27#5 (by simp), rows_add4 (hV b).r1, ctr4]
    · rw [v24, v25, v26, vA b 28#5 (by simp), rows_add4 (hV b).r2, ctr4]
    · rw [v24, v25, v26, vA b 29#5 (by simp), rows_add4 (hV b).r3, ctr4]
    · rw [v31]; exact (hV b).one

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.BLoop
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the tail of the 256-byte path: the byte loop copy (`0x10099c4`) and the scrub
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- The byte loop (`0x10099c4 .. 0x10099d8`). -/
theorem bloopN (X : Cx E F lo out inp n) (raN : RaOutN E) (i r : Nat) (hr : r = n - 64 * i) (hr0 : 0 < r) (hr64 : r < 64)
    (m0 : Bool → Memory) (hm0 : ∀ b, Wrote (Ar F lo out n) (E b).mem (m0 b))
    (R0 : Bool → BitVec 5 → BitVec 64) (v0 : Bool → BitVec 5 → BitVec 128) (G : (Bool → State) → Prop)
    (cont : ∀ W : Bool → Vw, (∀ b, (W b).m = tm (m0 b) (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F r ∧
      (W b).sp = F ∧ (W b).v = v0 b ∧
      ∀ j : BitVec 5, j ∉ [0#5, 1#5, 2#5, 4#5, 10#5, 11#5] → (W b).r j = R0 b j) →
      Reach k E (fun b => mk (E b) (W b) 0x10099dc#64) G) :
    ∀ d j (W : Bool → Vw), j + d = r → j < r →
      (∀ b, (W b).m = tm (m0 b) (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F j ∧
        (W b).sp = F ∧ (W b).v = v0 b ∧
        (∀ j : BitVec 5, j ∉ [0#5, 1#5, 2#5, 4#5, 10#5, 11#5] → (W b).r j = R0 b j) ∧
        (W b).r 0#5 = out + BitVec.ofNat 64 (64 * i) - 1#64 + BitVec.ofNat 64 r ∧
        (W b).r 1#5 = inp + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 r ∧
        (W b).r 4#5 = F + BitVec.ofNat 64 r ∧
        (W b).r 2#5 = BitVec.ofNat 64 j - BitVec.ofNat 64 r) →
      Reach k E (fun b => mk (E b) (W b) 0x10099c4#64) G := by
  have hR := X.hR
  have lt : 64 * i < n := by omega
  have inO : ∀ j, j < r → InBuf (out, n) (out + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [Cx.fadd_q809l]; show out.toNat ≤ _ ∧ _ < out.toNat + n
    rw [toNat_add_of_q809l _ _ (by have := X.on; omega)]; omega
  have inI : ∀ j, j < r → InBuf (inp, n) (inp + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [Cx.fadd_q809l]; show inp.toNat ≤ _ ∧ _ < inp.toNat + n
    rw [toNat_add_of_q809l _ _ (by have := X.inn; omega)]; omega
  have TW : ∀ b j, j ≤ r → Wrote (Ar F lo out n) (E b).mem
      (tm (m0 b) (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F j) := by
    intro b j hj
    induction j with
    | zero => exact hm0 b
    | succ j ih =>
      have ih := ih (by omega)
      exact ih.trans_q809l (Wrote.w8 _ (Or.inl (inO j (by omega))) (ih.isRw (X.rwo b _ (inO j (by omega)))))
  intro d
  induction d with
  | zero => intro j W h1 h2; omega
  | succ d ih =>
  intro j W hj hjr hW
  have Wc : ∀ b, Code (W b).m := fun b => by rw [(hW b).1]; exact X.code' (TW b j (by omega))
  have rdI : ∀ b, IsReadable (W b).m (inp + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j) := fun b => by
    rw [(hW b).1]
    exact readable_congr ((TW b j (by omega)).perm _) ((TW b j (by omega)).vm _) (X.rdi b _ (inI j hjr))
  have rdF : ∀ b, IsReadable (W b).m (F + BitVec.ofNat 64 j) := fun b => by
    rw [(hW b).1]
    have := (TW b j (by omega)).isRw (X.srw b _ (X.stk j (by omega)))
    exact ⟨⟨_, this.1, rfl⟩, this.2⟩
  have rwO : ∀ b, IsRw (W b).m (out + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j) := fun b => by
    rw [(hW b).1]; exact (TW b j (by omega)).isRw (X.rwo b _ (inO j hjr))
  refine Q783.ChN.kldrbR hR 0x10099c4#64 0x10099c8#64 0x89c4 10#5 1#5 2#5 (inp + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j)
    (by decide +kernel) Wc (raN.at_q809l _) rfl rfl rfl (fun b => by rw [(hW b).2.2.2.2.2.1, (hW b).2.2.2.2.2.2.2]; bv_omega)
    rdI ?_
  refine Q783.ChN.kldrbR hR 0x10099c8#64 0x10099cc#64 0x89c8 11#5 4#5 2#5 (F + BitVec.ofNat 64 j)
    (by decide +kernel) Wc (raN.at_q809l _) rfl rfl rfl (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hW b).2.2.2.2.2.2.1, (hW b).2.2.2.2.2.2.2]; bv_omega)
    rdF ?_
  refine kops hR [.addi 2#5 2#5 0x001#12, .eor32 10#5 10#5 11#5] rfl 0x89cc 0x10099cc#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) Wc
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine Q783.ChN.kstrbR hR 0x10099d4#64 0x10099d8#64 0x89d4 10#5 0#5 2#5 (out + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j)
    (by decide +kernel) Wc (raN.at_q809l _) rfl rfl rfl (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hW b).2.2.2.2.1, (hW b).2.2.2.2.2.2.2]; bv_omega)
    rwO ?_
  have x2z : (BitVec.ofNat 64 j - BitVec.ofNat 64 r + (0x001#12).zeroExtend 64 = 0#64) ↔ j + 1 = r := by
    rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl]
    constructor
    · intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
    · intro e; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have mem1 : ∀ b, ((W b).m.write8 (out + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j)
      (BitVec.truncate 8 (zx (lo32 (((W b).m.read8 (inp + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j)).zeroExtend 64) ^^^
        lo32 (((W b).m.read8 (F + BitVec.ofNat 64 j)).zeroExtend 64)))))
      = tm (m0 b) (out + BitVec.ofNat 64 (64 * i)) (inp + BitVec.ofNat 64 (64 * i)) F (j + 1) := fun b => by
    rw [tr8, (hW b).1]; rfl
  have dcb : decode (word 0x89d8) = some (.cbz .W64 true (.gpr 2#5) 0xffffffffffffffec#64) := by decide +kernel
  by_cases hl : j + 1 = r
  · refine kpure_q809l hR _ 0x10099d8#64 0x10099dc#64 0x89d8 _ dcb (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [mem1]; exact X.code' (TW b _ (by omega)))
      (raN.at_q809l _) (fun b => ex_cbnz _ _ _ _ 2#5 rfl _ (by
        simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hW b).2.2.2.2.2.2.2, if_pos (x2z.mpr hl)]; rfl)) ?_
    refine cont _ (fun b => ⟨by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [mem1, hl], by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.1, by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.2.1,
      fun q hq => ?_⟩)
    have hq' := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    simp only [setR_r, setM_r, Poly.set, hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2.1, hq'.2.2.2.2.1, hq'.2.2.2.2.2, if_false]
    exact (hW b).2.2.2.1 q hq
  · refine kpure_q809l hR _ 0x10099d8#64 0x10099c4#64 0x89d8 _ dcb (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [mem1]; exact X.code' (TW b _ (by omega)))
      (raN.at_q809l _) (fun b => ex_cbnz _ _ _ _ 2#5 rfl _ (by
        simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hW b).2.2.2.2.2.2.2, if_neg (fun e => hl (x2z.mp e))]; rfl)) ?_
    refine ih (j + 1) _ (by omega) (by omega) (fun b => ⟨by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [mem1], by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.1,
      by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.2.1, fun q hq => ?_, by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.2.2.2.1,
      by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.2.2.2.2.1, by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact (hW b).2.2.2.2.2.2.1, ?_⟩)
    · have hq' := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
      simp only [setR_r, setM_r, Poly.set, hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2.1, hq'.2.2.2.2.1, hq'.2.2.2.2.2, if_false]
      exact (hW b).2.2.2.1 q hq
    · simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; rw [(hW b).2.2.2.2.2.2.2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl]
      omega

theorem tl_of {b : Bool} {key nonce P : List (BitVec 8)} {ctr : BitVec 32} {j : Nat} {V : Vw}
    (h : Sh (E b) F lo out inp n key nonce P ctr j V) (hl : n - 64 * j < 64) :
    TL (E b) F lo out inp n key nonce P ctr j
      (tlv V (sw (ks key nonce (ctr + BitVec.ofNat 32 j))) (BitVec.ofNat 64 (n - 64 * j))) := by
  refine ⟨Sh.congr h rfl rfl rfl ?_ ?_ ?_ ?_, ?_, hl, fun q hq => ?_⟩
  all_goals try (simp (config := { decide := true }) [tlv, krb])
  obtain _|_|_|_|_|_|_|_|q := q
  all_goals first
    | omega
    | simp (config := { decide := true }) [tlv, kra, krb]

set_option maxHeartbeats 4000000 in
/-- From the byte-loop setup `0x10099b0`, the keystream of block `j` on the stack: the last
`n - 64 j < 64` bytes, the scrub, the epilogue. -/
theorem byteTail (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (j : Nat) (W : Bool → Vw) (M : Bool → Memory)
    (hS : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr j (setM (W b) (M b)))
    (hm : ∀ b, (W b).m = wpre (M b) F (sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 j))) 8)
    (hx2 : ∀ b, (W b).r 2#5 = BitVec.ofNat 64 (n - 64 * j)) (hl : n - 64 * j < 64) (h0 : 0 < n - 64 * j) :
    Reach k E (fun b => mk (E b) (W b) 0x10099b0#64) (Fin E F lo out n key nonce P ctr) := by
  have hR := X.hR
  obtain ⟨r, hr⟩ : ∃ r, r = n - 64 * j := ⟨_, rfl⟩
  have hlt := (hS false).lt
  obtain ⟨K, hK⟩ : ∃ K : Bool → Nat → BitVec 64, K = fun b => sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 j)) :=
    ⟨_, rfl⟩
  have WP := fun b => wpreW X b (M b) (K b) (hS b).frm.w
  have Wc : ∀ b, Code (W b).m := fun b => by have := (WP b 8 (by omega)).1; rw [hK] at this; rw [hm b]; exact X.code' this
  have spF : ∀ b, (W b).sp = F := fun b => (hS b).frm.sp
  refine kops hR [.subi 0#5 0#5 0x001#12, .add64 1#5 1#5 2#5, .add64 0#5 0#5 2#5, .addSp 4#5 2#5, .neg 2#5 2#5]
    rfl 0x89b0 0x10099b0#64 (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) Wc
    (raN.seg_q809l _ 5 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine bloopN X raN j r hr (by omega) (by omega) (fun b => wpre (M b) F (K b) 8) (fun b => (WP b 8 (by omega)).1)
    _ _ _ ?_ r 0 _ (by omega) (by omega) (fun b => ⟨by
      simp (config := { decide := true }) only [setR_m]; rw [hm b, hK]; rfl,
      by simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]; exact spF b, rfl, fun j _ => rfl, ?_, ?_, ?_, ?_⟩)
  rotate_left
  · simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]
    rw [show (W b).r 0#5 = _ from (hS b).x0, hx2 b, ← hr]; rfl
  · simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]
    rw [show (W b).r 1#5 = _ from (hS b).x1, hx2 b, ← hr]
  · simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]
    rw [spF b, hx2 b, ← hr]
  · simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]
    rw [hx2 b, ← hr]
  intro W' hW
  have TW := fun b => tmW X b j r hr (by omega) hlt _ (WP b 8 (by omega)).1
  have ZP := fun b => wpreW X b (W' b).m (fun _ => 0#64) (by rw [(hW b).1]; exact TW b r le_rfl)
  have Wsp : ∀ b, (W' b).sp = F := fun b => (hW b).2.1
  refine kstpZ hR 0x10099dc#64 0x10099e0#64 0x89dc 0#64 (adr F 0)
    (fun b => wpre (W' b).m F (fun _ => 0#64) 2) (by decide +kernel)
    (fun b => X.code' (ZP b 0 (by omega)).1) (raN.at_q809l _)
    (fun b => by show ((W' b).sp &&& _) = _; rw [Wsp b]; exact X.fal)
    (fun b => by show (W' b).sp + _ = _; rw [Wsp b]; exact BitVec.add_zero _)
    (fun b => (ZP b 0 (by omega)).2 0 (by omega)) (fun b => (ZP b 0 (by omega)).2 1 (by omega)) (fun b => rfl) ?_
  refine kstpZ hR 0x10099e0#64 0x10099e4#64 0x89e0 0x10#64 (adr F 2)
    (fun b => wpre (W' b).m F (fun _ => 0#64) 4) (by decide +kernel)
    (fun b => X.code' (ZP b 2 (by omega)).1) (raN.at_q809l _)
    (fun b => by show ((W' b).sp &&& _) = _; rw [Wsp b]; exact X.fal)
    (fun b => by show (W' b).sp + _ = _; rw [Wsp b]; rfl)
    (fun b => (ZP b 2 (by omega)).2 2 (by omega)) (fun b => (ZP b 2 (by omega)).2 3 (by omega)) (fun b => rfl) ?_
  refine kstpZ hR 0x10099e4#64 0x10099e8#64 0x89e4 0x20#64 (adr F 4)
    (fun b => wpre (W' b).m F (fun _ => 0#64) 6) (by decide +kernel)
    (fun b => X.code' (ZP b 4 (by omega)).1) (raN.at_q809l _)
    (fun b => by show ((W' b).sp &&& _) = _; rw [Wsp b]; exact X.fal)
    (fun b => by show (W' b).sp + _ = _; rw [Wsp b]; rfl)
    (fun b => (ZP b 4 (by omega)).2 4 (by omega)) (fun b => (ZP b 4 (by omega)).2 5 (by omega)) (fun b => rfl) ?_
  refine kstpZ hR 0x10099e8#64 0x10099ec#64 0x89e8 0x30#64 (adr F 6)
    (fun b => wpre (W' b).m F (fun _ => 0#64) 8) (by decide +kernel)
    (fun b => X.code' (ZP b 6 (by omega)).1) (raN.at_q809l _)
    (fun b => by show ((W' b).sp &&& _) = _; rw [Wsp b]; exact X.fal)
    (fun b => by show (W' b).sp + _ = _; rw [Wsp b]; rfl)
    (fun b => (ZP b 6 (by omega)).2 6 (by omega)) (fun b => (ZP b 6 (by omega)).2 7 (by omega)) (fun b => rfl) ?_
  have TM := fun b => tail_mem X b (tl_of (hS b) hl)
  refine epiN X raN 0x89ec (Or.inr rfl) epiN_dec2 _ (fun b => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)
    (fun b m => readBytes m out n = chacha20Encrypt (key b) ctr (nonce b) (P b)) (fun b => ?_)
  · show (W' b).r 29#5 = _
    rw [(hW b).2.2.2 29#5 (by decide)]
    simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]
    exact (hS b).frm.x29
  · exact Wsp b
  · intro q hq
    show (wpre (W' b).m F (fun _ => 0#64) 8).read64 _ = _
    rw [(hW b).1, hr, hK]; exact (TM b).2.1 q hq
  · show (W' b).r 31#5 = _
    rw [(hW b).2.2.2 31#5 (by decide)]
    simp (config := { decide := true }) only [setR_r, setM_r, setR_m, setM_m, setR_sp, setM_sp, setR_v, setM_v, Poly.set, if_true, if_false, List.foldl, Op.f]
    exact (hS b).frm.r31
  · intro q a c; show (W' b).v q = _; rw [(hW b).2.2.1]; exact (hS b).frm.v q a c
  · show Wrote _ _ (wpre (W' b).m F (fun _ => 0#64) 8)
    rw [(hW b).1, hr, hK]; exact (TM b).1
  · show readBytes (wpre (W' b).m F (fun _ => 0#64) 8) out n = _
    rw [(hW b).1, hr, hK]; exact (TM b).2.2

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Tail256
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the tail of the 256-byte path (`0x10098c8 ..`)

Fewer than 256 bytes left: the scalar block, up to two NEON blocks, then either the epilogue or
the keystream of the next block on the stack and the byte loop.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem eorD_ok : eorD.all MI.ok = true := by decide +kernel
theorem eorD_s : MI.sops eorD = [] := rfl
theorem eorD_v : MI.vops eorD = [.eor 0 0 20, .eor 1 1 21, .eor 2 2 22, .eor 3 3 23] := by decide +kernel

theorem ldv20 (v : BitVec 5 → BitVec 128) (m : Memory) (ea : BitVec 64) :
    ldv m 4 20#5 ea v = vupd (vupd (vupd (vupd v 20#5 (m.read128 ea)) 21#5 (m.read128 (ea + BitVec.ofNat 64 16)))
      22#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)))
      23#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) := rfl

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem frw64 (X : Cx E F lo out inp n) {b : Bool} {m : Memory} (w : Wrote (Ar F lo out n) (E b).mem m) :
    m.canWrite F 64 = true := by
  have := X.frw_q809l w 0 64 (by omega)
  rw [show F + BitVec.ofNat 64 0 = F from BitVec.add_zero _] at this
  exact canWrite_rw_q809l this

/-- `st1 {vt..}, [sp]; b 0x10099b0`, then the byte loop. -/
theorem stkTail (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (j : Nat) (Y : Bool → Vw) (o : Nat) (vt : BitVec 5) (off : BitVec 64)
    (hd1 : decode (word o) = some (.simdLdSt1Multi false true 0#2 4 .sp false 0#5 vt))
    (hd2 : decode (word (o + 4)) = some (.b off))
    (ho : o = 0x8998 ∨ o = 0x89a0 ∨ o = 0x89a8)
    (hoff : BitVec.ofNat 64 (0x1001000 + o) + 4#64 + off = 0x10099b0#64)
    (hS : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr j (Y b))
    (hx2 : ∀ b, (Y b).r 2#5 = BitVec.ofNat 64 (n - 64 * j)) (hl : n - 64 * j < 64) (h0 : 0 < n - 64 * j)
    (hk : ∀ b, rows ((Y b).v vt) ((Y b).v (vt + 1#5)) ((Y b).v (vt + 1#5 + 1#5)) ((Y b).v (vt + 1#5 + 1#5 + 1#5)) =
      ks (key b) (nonce b) (ctr + BitVec.ofNat 32 j)) :
    Reach k E (fun b => mk (E b) (Y b) (BitVec.ofNat 64 (0x1001000 + o))) (Fin E F lo out n key nonce P ctr) := by
  have hR := X.hR
  have hc : ∀ b, Code (Y b).m := fun b => X.code' (hS b).frm.w
  have hra : ∀ b, BitVec.ofNat 64 (0x1001000 + o) ≠ (E b).regs.read 30 := fun b =>
    raN _ (by rw [BitVec.toNat_ofNat]; rcases ho with rfl|rfl|rfl <;> omega)
      (by rw [BitVec.toNat_ofNat]; rcases ho with rfl|rfl|rfl <;> omega) b
  have hra' : ∀ b, BitVec.ofNat 64 (0x1001000 + o) + 4#64 ≠ (E b).regs.read 30 := fun b => by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    exact raN _ (by rw [BitVec.toNat_ofNat]; rcases ho with rfl|rfl|rfl <;> omega)
      (by rw [BitVec.toNat_ofNat]; rcases ho with rfl|rfl|rfl <;> omega) b
  refine kst1sp hR _ _ o 0#2 4 vt F hd1 hc hra
    (fun b => by rw [(hS b).frm.sp]; exact X.fal) (fun b => (hS b).frm.sp)
    (fun b => frw64 X (hS b).frm.w) ?_ rfl rfl (by rcases ho with rfl|rfl|rfl <;> decide)
    (by rcases ho with rfl|rfl|rfl <;> decide)
  refine kpure_q809l hR _ _ 0x10099b0#64 (o + 4) _ hd2
    (fun b => by
      show Code (simdStoreRegs .Q128 (Y b).v 4 vt F (Y b).m)
      rw [st4_wblk]
      exact X.code' (wpreW X b (Y b).m _ (hS b).frm.w 8 le_rfl).1) hra'
    (fun b => (exb_q809l _ _ _ _).trans (by rw [hoff])) ?_
    (by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc])
    (by rcases ho with rfl|rfl|rfl <;> decide) (by rcases ho with rfl|rfl|rfl <;> decide) (fun h => by cases h)
  refine byteTail X raN key nonce P ctr j _ (fun b => (Y b).m)
    (fun b => Sh.congr (hS b) rfl rfl rfl rfl rfl rfl rfl) (fun b => ?_) hx2 hl h0
  show simdStoreRegs .Q128 (Y b).v 4 vt F (Y b).m = _
  rw [st4_wblk]
  exact wblk_congr _ _ (fun q hq => dv_rows _ _ _ _ _ (hk b) q hq)

/-- The last block was full and ended the buffer: the epilogue at `0x10099ec`. -/
theorem exitN (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (j : Nat) (Y W : Bool → Vw)
    (hS : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr j (Y b)) (hn : n = 64 * (j + 1))
    (hm : ∀ b, (W b).m = wblk (Y b).m (out + BitVec.ofNat 64 (64 * j)) (dI (key b) (nonce b) ctr j (Y b).m inp))
    (hsp : ∀ b, (W b).sp = (Y b).sp) (hv : ∀ b (q : BitVec 5), 8 ≤ q.toNat → q.toNat ≤ 15 → (W b).v q = (Y b).v q)
    (h29 : ∀ b, (W b).r 29#5 = (Y b).r 29#5) (h31 : ∀ b, (W b).r 31#5 = (Y b).r 31#5) :
    Reach k E (fun b => mk (E b) (W b) 0x10099ec#64) (Fin E F lo out n key nonce P ctr) := by
  have BM := fun b => blk_mem X b (hS b) (by omega) _ (fun j _ => rfl)
  refine epiN X raN 0x89ec (Or.inr rfl) epiN_dec2 W (fun b => ⟨(h29 b).trans (hS b).frm.x29,
    (hsp b).trans (hS b).frm.sp, by rw [hm]; exact (BM b).2.1, (h31 b).trans (hS b).frm.r31,
    fun q a c => by rw [hv b q a c]; exact (hS b).frm.v q a c, by rw [hm]; exact (BM b).1⟩)
    (fun b m => readBytes m out n = chacha20Encrypt (key b) ctr (nonce b) (P b)) (fun b => ?_)
  have h := (BM b).2.2.1
  rw [← hn] at h
  rw [hm]
  refine h.trans (List.take_of_length_le ?_)
  rw [enc_len_q809l, (hS b).plen]

set_option maxHeartbeats 4000000 in
/-- At `0x1009978`: the NEON block `v4..v7` (block `j`), then the end or the next block's
keystream `v16..v19` to the byte loop. -/
theorem tail3 (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (j : Nat) (Y : Bool → Vw)
    (hS : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr j (Y b))
    (hx2 : ∀ b, (Y b).r 2#5 = BitVec.ofNat 64 (n - 64 * j))
    (hps : ∀ b, (Y b).ps = cmpf (BitVec.ofNat 64 (n - 64 * j)) ((0x040#12).zeroExtend 64))
    (h64 : 64 ≤ n - 64 * j) (h128 : n - 64 * j < 128)
    (hk2 : ∀ b, th (Y b).v 4 = ks (key b) (nonce b) (ctr + BitVec.ofNat 32 j))
    (hk3 : ∀ b, th (Y b).v 16 = ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (j + 1))) :
    Reach k E (fun b => mk (E b) (Y b) 0x1009978#64) (Fin E F lo out n key nonce P ctr) := by
  have hR := X.hR
  have hc : ∀ b, Code (Y b).m := fun b => X.code' (hS b).frm.w
  have nr : n - 64 * j < 2 ^ 64 := by have := X.hn; omega
  refine kld1 hR 0x1009978#64 0x100997c#64 0x8978 0#2 4 1#5 20#5 true (inp + BitVec.ofNat 64 (64 * j))
    (by decide +kernel) hc (raN.at_q809l _) rfl (fun b => (hS b).x1)
    (fun b => rdIn X b (hS b).frm.w _ _ (by omega)) ?_
  refine kmi_q809l hR eorB eorB_ok 0x897c 0x100997c#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hc (raN.seg_q809l _ 4 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, eorB_s, eorB_v, List.foldl_nil]
  refine kst1m hR 0x100998c#64 0x1009990#64 0x898c 0#5 4#5 (out + BitVec.ofNat 64 (64 * j))
    (fun b => wblk (Y b).m (out + BitVec.ofNat 64 (64 * j)) (dI (key b) (nonce b) ctr j (Y b).m inp))
    (by decide +kernel) hc (raN.at_q809l _) rfl
    (fun b => by simp (config := { decide := true }) only [Poly.set, if_true, if_false]; exact (hS b).x0)
    (fun b => canWrite_rw_q809l (rwOut X b (hS b).frm.w _ _ (by omega)))
    (fun b => by
      rw [st4_wblk]
      apply wblk_congr
      intro q hq
      have k2 := (th4 _).symm.trans (hk2 b)
      have e := dv_xor ((Y b).v 4#5) ((Y b).v 5#5) ((Y b).v 6#5) ((Y b).v 7#5)
        ((Y b).m.read128 (inp + BitVec.ofNat 64 (64 * j)))
        ((Y b).m.read128 (inp + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 16))
        ((Y b).m.read128 (inp + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 16 + BitVec.ofNat 64 16))
        ((Y b).m.read128 (inp + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 +
          BitVec.ofNat 64 16)) q
      rw [dv_rows _ _ _ _ _ k2 q hq, dv_rd _ _ q hq] at e
      refine Eq.trans ?_ e
      congr 1 <;> simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, ldv20, if_true, if_false]) ?_
  have psZ : ∀ b, (Y b).ps.z = decide (n - 64 * j = 64) := fun b => by
    rw [hps, cmpf_z]
    apply decide_eq_decide.mpr
    constructor
    · intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr] at this; exact this
    · intro e; rw [e]; rfl
  have Mc : ∀ b, Code (wblk (Y b).m (out + BitVec.ofNat 64 (64 * j)) (dI (key b) (nonce b) ctr j (Y b).m inp)) :=
    fun b => X.code' (blk_mem X b (hS b) (by omega) _ (fun j _ => rfl)).1
  by_cases heq : n - 64 * j = 64
  · refine kpure_q809l hR _ _ 0x10099ec#64 0x8990 _ (by decide +kernel) Mc (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0x5c#64 _ .EQ true (by show (Y b).ps.z = true; rw [psZ]; simp [heq]) rfl) ?_
    refine exitN X raN key nonce P ctr j Y _ hS (by omega) (fun b => rfl) (fun b => rfl) (fun b q a c => ?_)
      (fun b => by simp (config := { decide := true }) only [Poly.set, if_true, if_false])
      (fun b => by simp (config := { decide := true }) only [Poly.set, if_true, if_false])
    have : q ∉ [4#5, 5#5, 6#5, 7#5, 20#5, 21#5, 22#5, 23#5] := by
      intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at a c
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    simp only [vrun, List.foldl, VOp.f, vupd, ldv20, show (4 : BitVec 5) = 4#5 from rfl,
      show (5 : BitVec 5) = 5#5 from rfl, show (6 : BitVec 5) = 6#5 from rfl, show (7 : BitVec 5) = 7#5 from rfl,
      this, if_false]
  · refine kpure_q809l hR _ _ 0x1009994#64 0x8990 _ (by decide +kernel) Mc (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0x5c#64 _ .EQ false (by show (Y b).ps.z = false; rw [psZ]; simp [heq]) rfl) ?_
    refine kops hR [.subi 2#5 2#5 0x040#12] rfl 0x8994 0x1009994#64
      (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) Mc
      (raN.seg_q809l _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    simp only [List.foldl, Op.f]
    have vo : ∀ b (q : BitVec 5), q ∉ [4#5, 5#5, 6#5, 7#5, 20#5, 21#5, 22#5, 23#5] →
        vrun [.eor 4 4 20, .eor 5 5 21, .eor 6 6 22, .eor 7 7 23]
          (ldv (Y b).m 4 20#5 (inp + BitVec.ofNat 64 (64 * j)) (Y b).v) q = (Y b).v q := fun b q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp only [vrun, List.foldl, VOp.f, vupd, ldv20, show (4 : BitVec 5) = 4#5 from rfl,
        show (5 : BitVec 5) = 5#5 from rfl, show (6 : BitVec 5) = 6#5 from rfl, show (7 : BitVec 5) = 7#5 from rfl,
        hq, if_false]
    refine stkTail X raN key nonce P ctr (j + 1) _ 0x8998 16#5 0x14#64 (by decide +kernel) (by decide +kernel)
      (Or.inl rfl) (by decide) (fun b => sh_next X b (hS b) (by omega) rfl rfl (fun q a c => vo b q (by
        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at a c)) ?_ ?_ ?_ ?_) (fun b => ?_) (by omega) (by omega)
      (fun b => ?_)
    · simp (config := { decide := true }) only [setR_r, Poly.set, if_true, if_false]
      rw [Cx.fadd_q809l]; congr 2 <;> omega
    · simp (config := { decide := true }) only [setR_r, Poly.set, if_true, if_false]
      rw [Cx.fadd_q809l]; congr 2 <;> omega
    · simp (config := { decide := true }) only [setR_r, Poly.set, if_true, if_false]
    · simp (config := { decide := true }) only [setR_r, Poly.set, if_true, if_false]
    · simp (config := { decide := true }) only [setR_r, Poly.set, if_true, if_false]
      rw [hx2 b]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr]
      show (2 ^ 64 - 64 + (n - 64 * j)) % 2 ^ 64 = (n - 64 * (j + 1)) % 2 ^ 64
      omega
    · simp only [setR_v]
      rw [vo b 16#5 (by decide), vo b (16#5 + 1#5) (by decide), vo b (16#5 + 1#5 + 1#5) (by decide),
        vo b (16#5 + 1#5 + 1#5 + 1#5) (by decide)]
      exact (th16 _).symm.trans (hk3 b)

set_option maxHeartbeats 4000000 in
/-- At `0x1009950`: the NEON block `v0..v3` (block `j`), then the end, the next block's keystream
`v4..v7` to the byte loop, or the next NEON block. -/
theorem tail2 (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (j : Nat) (Y : Bool → Vw)
    (hS : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr j (Y b))
    (hx2 : ∀ b, (Y b).r 2#5 = BitVec.ofNat 64 (n - 64 * j))
    (hps : ∀ b, (Y b).ps = cmpf (BitVec.ofNat 64 (n - 64 * j)) ((0x040#12).zeroExtend 64))
    (h64 : 64 ≤ n - 64 * j) (h192 : n - 64 * j < 192)
    (hk1 : ∀ b, th (Y b).v 0 = ks (key b) (nonce b) (ctr + BitVec.ofNat 32 j))
    (hk2 : ∀ b, th (Y b).v 4 = ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (j + 1)))
    (hk3 : ∀ b, th (Y b).v 16 = ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (j + 2))) :
    Reach k E (fun b => mk (E b) (Y b) 0x1009950#64) (Fin E F lo out n key nonce P ctr) := by
  have hR := X.hR
  have hc : ∀ b, Code (Y b).m := fun b => X.code' (hS b).frm.w
  have nr : n - 64 * j < 2 ^ 64 := by have := X.hn; omega
  refine kld1 hR 0x1009950#64 0x1009954#64 0x8950 0#2 4 1#5 20#5 true (inp + BitVec.ofNat 64 (64 * j))
    (by decide +kernel) hc (raN.at_q809l _) rfl (fun b => (hS b).x1)
    (fun b => rdIn X b (hS b).frm.w _ _ (by omega)) ?_
  refine kmi_q809l hR eorD eorD_ok 0x8954 0x1009954#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hc (raN.seg_q809l _ 4 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, eorD_s, eorD_v, List.foldl_nil]
  refine kst1m hR 0x1009964#64 0x1009968#64 0x8964 0#5 0#5 (out + BitVec.ofNat 64 (64 * j))
    (fun b => wblk (Y b).m (out + BitVec.ofNat 64 (64 * j)) (dI (key b) (nonce b) ctr j (Y b).m inp))
    (by decide +kernel) hc (raN.at_q809l _) rfl
    (fun b => by simp (config := { decide := true }) only [Poly.set, if_true, if_false]; exact (hS b).x0)
    (fun b => canWrite_rw_q809l (rwOut X b (hS b).frm.w _ _ (by omega)))
    (fun b => by
      rw [st4_wblk]
      apply wblk_congr
      intro q hq
      have k1 := (th0 _).symm.trans (hk1 b)
      have e := dv_xor ((Y b).v 0#5) ((Y b).v 1#5) ((Y b).v 2#5) ((Y b).v 3#5)
        ((Y b).m.read128 (inp + BitVec.ofNat 64 (64 * j)))
        ((Y b).m.read128 (inp + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 16))
        ((Y b).m.read128 (inp + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 16 + BitVec.ofNat 64 16))
        ((Y b).m.read128 (inp + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 +
          BitVec.ofNat 64 16)) q
      rw [dv_rows _ _ _ _ _ k1 q hq, dv_rd _ _ q hq] at e
      refine Eq.trans ?_ e
      congr 1 <;> simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, ldv20, if_true, if_false]) ?_
  have psZ : ∀ b, (Y b).ps.z = decide (n - 64 * j = 64) := fun b => by
    rw [hps, cmpf_z]
    apply decide_eq_decide.mpr
    constructor
    · intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr] at this; exact this
    · intro e; rw [e]; rfl
  have Mc : ∀ b, Code (wblk (Y b).m (out + BitVec.ofNat 64 (64 * j)) (dI (key b) (nonce b) ctr j (Y b).m inp)) :=
    fun b => X.code' (blk_mem X b (hS b) (by omega) _ (fun j _ => rfl)).1
  have vo : ∀ b (q : BitVec 5), q ∉ [0#5, 1#5, 2#5, 3#5, 20#5, 21#5, 22#5, 23#5] →
      vrun [.eor 0 0 20, .eor 1 1 21, .eor 2 2 22, .eor 3 3 23]
        (ldv (Y b).m 4 20#5 (inp + BitVec.ofNat 64 (64 * j)) (Y b).v) q = (Y b).v q := fun b q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp only [vrun, List.foldl, VOp.f, vupd, ldv20, show (0 : BitVec 5) = 0#5 from rfl,
      show (1 : BitVec 5) = 1#5 from rfl, show (2 : BitVec 5) = 2#5 from rfl, show (3 : BitVec 5) = 3#5 from rfl,
      hq, if_false]
  have v815 : ∀ (q : BitVec 5), 8 ≤ q.toNat → q.toNat ≤ 15 → q ∉ [0#5, 1#5, 2#5, 3#5, 20#5, 21#5, 22#5, 23#5] :=
    fun q a c h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at a c
  by_cases heq : n - 64 * j = 64
  · refine kpure_q809l hR _ _ 0x10099ec#64 0x8968 _ (by decide +kernel) Mc (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0x84#64 _ .EQ true (by show (Y b).ps.z = true; rw [psZ]; simp [heq]) rfl) ?_
    exact exitN X raN key nonce P ctr j Y _ hS (by omega) (fun b => rfl) (fun b => rfl)
      (fun b q a c => vo b q (v815 q a c))
      (fun b => by simp (config := { decide := true }) only [Poly.set, if_true, if_false])
      (fun b => by simp (config := { decide := true }) only [Poly.set, if_true, if_false])
  refine kpure_q809l hR _ _ 0x100996c#64 0x8968 _ (by decide +kernel) Mc (raN.at_q809l _)
    (fun b => ex_bcond_q809l _ _ _ 0x84#64 _ .EQ false (by show (Y b).ps.z = false; rw [psZ]; simp [heq]) rfl) ?_
  refine kops hR [.subi 2#5 2#5 0x040#12] rfl 0x896c 0x100996c#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) Mc
    (raN.seg_q809l _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  have x2' : ∀ b, (Y b).r 2#5 - (0x040#12).zeroExtend 64 = BitVec.ofNat 64 (n - 64 * (j + 1)) := fun b => by
    rw [hx2 b]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr]
    show (2 ^ 64 - 64 + (n - 64 * j)) % 2 ^ 64 = (n - 64 * (j + 1)) % 2 ^ 64
    omega
  refine kpure_q809l hR _ _ 0x1009974#64 0x8970 _ (by decide +kernel) Mc (raN.at_q809l _)
    (fun b => ex_cmpi_q809l _ _ _ 2#5 0x040#12 rfl) ?_
  have nr' : n - 64 * (j + 1) < 2 ^ 64 := by omega
  have S1 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (j + 1)
      (setPs (setR ⟨Poly.set (Poly.set (Y b).r 1#5 (inp + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 (4 * 16))) 0#5
        (out + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 64), (Y b).sp, (Y b).ps,
        wblk (Y b).m (out + BitVec.ofNat 64 (64 * j)) (dI (key b) (nonce b) ctr j (Y b).m inp),
        vrun [.eor 0 0 20, .eor 1 1 21, .eor 2 2 22, .eor 3 3 23]
          (ldv (Y b).m 4 20#5 (inp + BitVec.ofNat 64 (64 * j)) (Y b).v)⟩ 2#5
        ((Y b).r 2#5 - (0x040#12).zeroExtend 64))
        (cmpf ((Y b).r 2#5 - (0x040#12).zeroExtend 64) ((0x040#12).zeroExtend 64))) := fun b =>
    sh_next X b (hS b) (by omega) rfl rfl (fun q a c => vo b q (v815 q a c))
      (by simp (config := { decide := true }) only [setPs_r, setR_r, Poly.set, if_true, if_false]
          rw [Cx.fadd_q809l]; congr 2 <;> omega)
      (by simp (config := { decide := true }) only [setPs_r, setR_r, Poly.set, if_true, if_false]
          rw [Cx.fadd_q809l]; congr 2 <;> omega)
      (by simp (config := { decide := true }) only [setPs_r, setR_r, Poly.set, if_true, if_false])
      (by simp (config := { decide := true }) only [setPs_r, setR_r, Poly.set, if_true, if_false])
  have psC : ∀ b, (cmpf ((Y b).r 2#5 - (0x040#12).zeroExtend 64) ((0x040#12).zeroExtend 64)).c =
      decide (64 ≤ n - 64 * (j + 1)) := fun b => by
    rw [x2' b, cmpf_c_q809l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr']; rfl
  have th' : ∀ b a, a = 4 ∨ a = 16 → th (vrun [.eor 0 0 20, .eor 1 1 21, .eor 2 2 22, .eor 3 3 23]
      (ldv (Y b).m 4 20#5 (inp + BitVec.ofNat 64 (64 * j)) (Y b).v)) a = th (Y b).v a := fun b a ha => by
    rcases ha with rfl | rfl
    · rw [th4, th4, vo b 4#5 (by decide), vo b 5#5 (by decide), vo b 6#5 (by decide), vo b 7#5 (by decide)]
    · rw [th16, th16, vo b 16#5 (by decide), vo b 17#5 (by decide), vo b 18#5 (by decide), vo b 19#5 (by decide)]
  by_cases hlt : n - 64 * (j + 1) < 64
  · refine kpure_q809l hR _ _ 0x10099a8#64 0x8974 _ (by decide +kernel) Mc (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0x34#64 _ .CC true (by
        show (!(cmpf ((Y b).r 2#5 - (0x040#12).zeroExtend 64) ((0x040#12).zeroExtend 64)).c) = true
        rw [psC b]; simp; omega) rfl) ?_
    refine stkTail X raN key nonce P ctr (j + 1) _ 0x89a8 4#5 4#64 (by decide +kernel) (by decide +kernel)
      (Or.inr (Or.inr rfl)) (by decide) S1 (fun b => ?_) hlt (by omega) (fun b => ?_)
    · simp (config := { decide := true }) only [setPs_r, setR_r, Poly.set, if_true, if_false]; exact x2' b
    · simp only [setPs_v, setR_v]
      exact (th4 _).symm.trans ((th' b 4 (Or.inl rfl)).trans (hk2 b))
  · refine kpure_q809l hR _ _ 0x1009978#64 0x8974 _ (by decide +kernel) Mc (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0x34#64 _ .CC false (by
        show (!(cmpf ((Y b).r 2#5 - (0x040#12).zeroExtend 64) ((0x040#12).zeroExtend 64)).c) = false
        rw [psC b]; simp; omega) rfl) ?_
    refine tail3 X raN key nonce P ctr (j + 1) _ S1 (fun b => ?_) (fun b => ?_) (by omega) (by omega)
      (fun b => ?_) (fun b => ?_)
    · simp (config := { decide := true }) only [setPs_r, setR_r, Poly.set, if_true, if_false]; exact x2' b
    · show cmpf ((Y b).r 2#5 - (0x040#12).zeroExtend 64) ((0x040#12).zeroExtend 64) = _; rw [x2' b]
    · simp only [setPs_v, setR_v]; exact (th' b 4 (Or.inl rfl)).trans (hk2 b)
    · simp only [setPs_v, setR_v]; exact (th' b 16 (Or.inr rfl)).trans (hk3 b)

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Tail1
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the tail of the 256-byte path from the branch `0x10097e0` (fewer than 256 bytes left)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 4000000 in
/-- After the scalar block of the tail (at `0x1009940`). -/
theorem tail1b (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, AH (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) (r : Nat) (hr : r = n - 64 * i)
    (h64 : 64 ≤ r) (hlt : r < 256) (Y : Bool → Vw)
    (hY : ∀ b, (Y b).m = wblk (V b).m (out + BitVec.ofNat 64 (64 * i)) (dI (key b) (nonce b) ctr i (V b).m inp) ∧
      (Y b).sp = (V b).sp ∧ (Y b).v = (V b).v ∧ (Y b).ps = cmpf (BitVec.ofNat 64 r) ((0x040#12).zeroExtend 64) ∧
      (Y b).r 0#5 = out + BitVec.ofNat 64 (64 * (i + 1)) ∧ (Y b).r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 1)) ∧
      (Y b).r 2#5 = BitVec.ofNat 64 r ∧ (Y b).r 29#5 = (V b).r 29#5 ∧ (Y b).r 31#5 = (V b).r 31#5) :
    Reach k E (fun b => mk (E b) (Y b) 0x1009940#64) (Fin E F lo out n key nonce P ctr) := by
  have hR := X.hR
  have nr : r < 2 ^ 64 := by omega
  have Yc : ∀ b, Code (Y b).m := fun b => by
    rw [(hY b).1]; exact X.code' (blk_mem X b (hV b).sh (by omega) _ (fun j _ => rfl)).1
  have psZ : ∀ b, (Y b).ps.z = decide (r = 64) := fun b => by
    rw [(hY b).2.2.2.1, cmpf_z]
    apply decide_eq_decide.mpr
    constructor
    · intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr] at this; exact this
    · intro e; rw [e]; rfl
  by_cases heq : r = 64
  · refine kpure_q809l hR Y 0x1009940#64 0x10099ec#64 0x8940 _ (by decide +kernel) Yc (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0xac#64 _ .EQ true (by show (Y b).ps.z = true; rw [psZ]; simp [heq]) rfl) ?_
    exact exitN X raN key nonce P ctr i V Y (fun b => (hV b).sh) (by omega) (fun b => (hY b).1)
      (fun b => (hY b).2.1) (fun b q _ _ => by rw [(hY b).2.2.1]) (fun b => (hY b).2.2.2.2.2.2.2.1)
      (fun b => (hY b).2.2.2.2.2.2.2.2)
  have S1 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 1) (Y b) := fun b =>
    sh_next X b (hV b).sh (by omega) (hY b).1 (hY b).2.1 (fun q _ _ => by rw [(hY b).2.2.1])
      (hY b).2.2.2.2.1 (hY b).2.2.2.2.2.1 (hY b).2.2.2.2.2.2.2.1 (hY b).2.2.2.2.2.2.2.2
  refine kpure_q809l hR Y 0x1009940#64 0x1009944#64 0x8940 _ (by decide +kernel) Yc (raN.at_q809l _)
    (fun b => ex_bcond_q809l _ _ _ 0xac#64 _ .EQ false (by show (Y b).ps.z = false; rw [psZ]; simp [heq]) rfl) ?_
  refine kops hR [.subi 2#5 2#5 0x040#12] rfl 0x8944 0x1009944#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) Yc
    (raN.seg_q809l _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  have ha : ∀ b, (Y b).r 2#5 - (0x040#12).zeroExtend 64 = BitVec.ofNat 64 (n - 64 * (i + 1)) := fun b => by
    rw [(hY b).2.2.2.2.2.2.1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr]
    show (2 ^ 64 - 64 + r) % 2 ^ 64 = (n - 64 * (i + 1)) % 2 ^ 64
    omega
  obtain ⟨Y1, hY1⟩ : ∃ Y1 : Bool → Vw, Y1 = fun b =>
      setPs (setR (Y b) 2#5 (BitVec.ofNat 64 (n - 64 * (i + 1))))
        (cmpf (BitVec.ofNat 64 (n - 64 * (i + 1))) ((0x040#12).zeroExtend 64)) := ⟨_, rfl⟩
  refine kpure_q809l hR Y1 0x1009948#64 0x100994c#64 0x8948 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x040#12 false)
    (by decide +kernel) Yc (raN.at_q809l _)
    (fun b => by rw [ex_cmpi_q809l _ _ _ 2#5 0x040#12 rfl]; simp only [setR_r, Poly.set, if_true, ha b, hY1]; rfl) ?_
  have r1 : ∀ b (j : BitVec 5), j ≠ 2#5 → (Y1 b).r j = (Y b).r j := fun b j hj => by
    rw [hY1]; simp only [setPs_r, setR_r, Poly.set, if_neg hj]
  have m1 : ∀ b, (Y1 b).m = (Y b).m ∧ (Y1 b).sp = (Y b).sp ∧ (Y1 b).v = (Y b).v ∧
      (Y1 b).r 2#5 = BitVec.ofNat 64 (n - 64 * (i + 1)) ∧
      (Y1 b).ps = cmpf (BitVec.ofNat 64 (n - 64 * (i + 1))) ((0x040#12).zeroExtend 64) :=
    fun b => by rw [hY1]; exact ⟨rfl, rfl, rfl, by simp only [setPs_r, setR_r, Poly.set, if_true], rfl⟩
  have c1 : ∀ b, Code (Y1 b).m := fun b => by rw [(m1 b).1]; exact Yc b
  have T1 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 1) (Y1 b) := fun b =>
    Sh.congr (S1 b) (m1 b).1 (m1 b).2.1 (m1 b).2.2.1 (r1 b _ (by decide)) (r1 b _ (by decide))
      (r1 b _ (by decide)) (r1 b _ (by decide))
  have psc : ∀ b, (Y1 b).ps.c = decide (64 ≤ n - 64 * (i + 1)) := fun b => by
    rw [(m1 b).2.2.2.2, cmpf_c_q809l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have vv : ∀ b, (Y1 b).v = (V b).v := fun b => (m1 b).2.2.1.trans (hY b).2.2.1
  by_cases hl : n - 64 * (i + 1) < 64
  · refine kpure_q809l hR Y1 0x100994c#64 0x10099a0#64 0x894c _ (by decide +kernel) c1 (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0x54#64 _ .CC true (by
        show (!(Y1 b).ps.c) = true; rw [psc b]; simp; omega) rfl) ?_
    refine stkTail X raN key nonce P ctr (i + 1) Y1 0x89a0 0#5 0xc#64 (by decide +kernel) (by decide +kernel)
      (Or.inr (Or.inl rfl)) (by decide) T1 (fun b => (m1 b).2.2.2.1) hl (by omega) (fun b => ?_)
    rw [vv]; exact (th0 _).symm.trans (hV b).k1
  · refine kpure_q809l hR Y1 0x100994c#64 0x1009950#64 0x894c _ (by decide +kernel) c1 (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0x54#64 _ .CC false (by
        show (!(Y1 b).ps.c) = false; rw [psc b]; simp; omega) rfl) ?_
    exact tail2 X raN key nonce P ctr (i + 1) Y1 T1 (fun b => (m1 b).2.2.2.1) (fun b => (m1 b).2.2.2.2)
      (by omega) (by omega) (fun b => by rw [vv]; exact (hV b).k1) (fun b => by rw [vv]; exact (hV b).k2)
      (fun b => by rw [vv]; exact (hV b).k3)

set_option maxHeartbeats 4000000 in
theorem tail256 (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, AH (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) (hlt : n - 64 * i < 256) :
    Reach k E (fun b => mk (E b) (V b) 0x10097e0#64) (Fin E F lo out n key nonce P ctr) := by
  have hR := X.hR
  have hc : ∀ b, Code (V b).m := fun b => X.code' (hV b).sh.frm.w
  have nr : n - 64 * i < 2 ^ 64 := by have := X.hn; omega
  have hli := (hV false).sh.lt
  obtain ⟨r, hr⟩ : ∃ r, r = n - 64 * i := ⟨_, rfl⟩
  -- b.cc taken
  refine kpure_q809l hR (fun b => V b) 0x10097e0#64 0x10098c8#64 0x87e0 _ (by decide +kernel) hc (raN.at_q809l _)
    (fun b => ex_bcond_q809l _ _ _ 0xe8#64 _ .CC true (by
      show (!(V b).ps.c) = true
      rw [(hV b).ps, cmpf_c_q809l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr]
      simp; show n - 64 * i < 256; omega) rfl) ?_
  refine kops hR [.addi 2#5 2#5 0x100#12] rfl 0x88c8 0x10098c8#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) hc
    (raN.seg_q809l _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  have ha : ∀ b, (V b).r 2#5 + (0x100#12).zeroExtend 64 = BitVec.ofNat 64 r := fun b => by
    rw [(hV b).x2, BitVec.sub_add_cancel, hr]
  obtain ⟨V0, hV0⟩ : ∃ V0 : Bool → Vw, V0 = fun b =>
      setPs (setR (V b) 2#5 (BitVec.ofNat 64 r)) (cmpf (BitVec.ofNat 64 r) ((0x040#12).zeroExtend 64)) := ⟨_, rfl⟩
  refine kpure_q809l hR V0 0x10098cc#64 0x10098d0#64 0x88cc (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x040#12 false)
    (by decide +kernel) hc (raN.at_q809l _)
    (fun b => by rw [ex_cmpi_q809l _ _ _ 2#5 0x040#12 rfl]; simp only [setR_r, Poly.set, if_true, ha b, hV0]; rfl) ?_
  have r0 : ∀ b (j : BitVec 5), j ≠ 2#5 → (V0 b).r j = (V b).r j := fun b j hj => by
    rw [hV0]; simp only [setPs_r, setR_r, Poly.set, if_neg hj]
  have m0 : ∀ b, (V0 b).m = (V b).m ∧ (V0 b).sp = (V b).sp ∧ (V0 b).v = (V b).v ∧
      (V0 b).r 2#5 = BitVec.ofNat 64 r ∧ (V0 b).ps = cmpf (BitVec.ofNat 64 r) ((0x040#12).zeroExtend 64) :=
    fun b => by rw [hV0]; exact ⟨rfl, rfl, rfl, by simp only [setPs_r, setR_r, Poly.set, if_true], rfl⟩
  have c0 : ∀ b, Code (V0 b).m := fun b => by rw [(m0 b).1]; exact hc b
  have S0 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V0 b) := fun b =>
    Sh.congr (hV b).sh (m0 b).1 (m0 b).2.1 (m0 b).2.2.1 (r0 b _ (by decide)) (r0 b _ (by decide))
      (r0 b _ (by decide)) (r0 b _ (by decide))
  have psc : ∀ b, (V0 b).ps.c = decide (64 ≤ r) := fun b => by
    rw [(m0 b).2.2.2.2, cmpf_c_q809l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  by_cases h64 : r < 64
  · refine kpure_q809l hR V0 0x10098d0#64 0x10092c4#64 0x88d0 _ (by decide +kernel) c0 (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0xfffffffffffff9f4#64 _ .CC true (by
        show (!(V0 b).ps.c) = true; rw [psc b]; simp; omega) rfl) ?_
    refine tail_q809l X key nonce P ctr i V0 (fun b => ⟨S0 b, by rw [(m0 b).2.2.2.1, hr], by omega, fun q hq => ?_⟩)
    have hk := (hV b).kq q hq
    have h1 : kra[q]'(by simp [kra]; omega) ≠ 2#5 := by
      obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | simp [kra]
    have h2 : krb[q]'(by simp [krb]; omega) ≠ 2#5 := by
      obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | simp [krb]
    rw [r0 b _ h1, r0 b _ h2]; exact hk
  refine kpure_q809l hR V0 0x10098d0#64 0x10098d4#64 0x88d0 _ (by decide +kernel) c0 (raN.at_q809l _)
    (fun b => ex_bcond_q809l _ _ _ 0xfffffffffffff9f4#64 _ .CC false (by
      show (!(V0 b).ps.c) = false; rw [psc b]; simp; omega) rfl) ?_
  obtain ⟨I, hI⟩ : ∃ I, I = inp + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = out + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Bool → Nat → BitVec 64, D = fun b => dI (key b) (nonce b) ctr i (V b).m inp := ⟨_, rfl⟩
  have RDI : ∀ b j, j < 8 → (V0 b).m.canRead (adr I j) 8 = true := fun b j hj => by
    rw [adr_eq _ _ hj, hI, Cx.fadd_q809l, (m0 b).1]
    exact rdIn X b (hV b).sh.frm.w _ _ (by omega)
  have x1 : ∀ b, (V0 b).r 1#5 = I := fun b => by rw [r0 b _ (by decide), (hV b).sh.x1, hI]
  have x0 : ∀ b, (V0 b).r 0#5 = O := fun b => by rw [r0 b _ (by decide), (hV b).sh.x0, hO]
  have KSx : ∀ b (j1 j2 : BitVec 5) q (hq : q < 8), kra[q]'(by simp [kra]; omega) = j1 →
      krb[q]'(by simp [krb]; omega) = j2 → j1 ≠ 2#5 → j2 ≠ 2#5 →
      (V0 b).r j1 + ((V0 b).r j2 <<< 32) = sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 i)) q :=
    fun b j1 j2 q hq e1 e2 n1 n2 => by rw [r0 b _ n1, r0 b _ n2]; exact e1 ▸ e2 ▸ (hV b).kq q hq
  refine kops hR [.addLsl 5#5 5#5 6#5, .addLsl 7#5 7#5 8#5] rfl 0x88d4 0x10098d4#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) c0
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x10098dc#64 0x10098e0#64 0x88dc 6#5 8#5 1#5 0#64 (adr I 0)
    (fun b => (V0 b).m.read64 (adr I 0)) (fun b => (V0 b).m.read64 (adr I 1)) (by decide +kernel)
    c0 (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, Poly.set, if_false]; rw [x1 b]; exact BitVec.add_zero _)
    (fun b => RDI b 0 (by omega)) (fun b => RDI b 1 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kops hR [.addLsl 9#5 9#5 10#5, .addLsl 11#5 11#5 12#5] rfl 0x88e0 0x10098e0#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) c0
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x10098e8#64 0x10098ec#64 0x88e8 10#5 12#5 1#5 0x10#64 (adr I 2)
    (fun b => (V0 b).m.read64 (adr I 2)) (fun b => (V0 b).m.read64 (adr I 3)) (by decide +kernel)
    c0 (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, Poly.set, if_false]; rw [x1 b]; rfl)
    (fun b => RDI b 2 (by omega)) (fun b => RDI b 3 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kops hR [.addLsl 13#5 13#5 14#5, .addLsl 15#5 15#5 16#5] rfl 0x88ec 0x10098ec#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) c0
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x10098f4#64 0x10098f8#64 0x88f4 14#5 16#5 1#5 0x20#64 (adr I 4)
    (fun b => (V0 b).m.read64 (adr I 4)) (fun b => (V0 b).m.read64 (adr I 5)) (by decide +kernel)
    c0 (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, Poly.set, if_false]; rw [x1 b]; rfl)
    (fun b => RDI b 4 (by omega)) (fun b => RDI b 5 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kops hR [.addLsl 17#5 17#5 19#5, .addLsl 20#5 20#5 21#5] rfl 0x88f8 0x10098f8#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) c0
    (raN.seg_q809l _ 2 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kldpX hR 0x1009900#64 0x1009904#64 0x8900 19#5 21#5 1#5 0x30#64 (adr I 6)
    (fun b => (V0 b).m.read64 (adr I 6)) (fun b => (V0 b).m.read64 (adr I 7)) (by decide +kernel)
    c0 (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, Poly.set, if_false]; rw [x1 b]; rfl)
    (fun b => RDI b 6 (by omega)) (fun b => RDI b 7 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kops hR [.addi 1#5 1#5 0x040#12, .eor64 5#5 5#5 6#5, .eor64 7#5 7#5 8#5, .eor64 9#5 9#5 10#5,
    .eor64 11#5 11#5 12#5, .eor64 13#5 13#5 14#5, .eor64 15#5 15#5 16#5, .eor64 17#5 17#5 19#5,
    .eor64 20#5 20#5 21#5] rfl 0x8904 0x1009904#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) c0
    (raN.seg_q809l _ 9 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  have DD : ∀ b q (hq : q < 8) (j1 j2 : BitVec 5), kra[q]'(by simp [kra]; omega) = j1 →
      krb[q]'(by simp [krb]; omega) = j2 → j1 ≠ 2#5 → j2 ≠ 2#5 →
      ((V0 b).r j1 + ((V0 b).r j2 <<< 32)) ^^^ (V0 b).m.read64 (adr I q) = D b q :=
    fun b q hq j1 j2 e1 e2 n1 n2 => by
      rw [KSx b j1 j2 q hq e1 e2 n1 n2, hD, (m0 b).1, hI]; rfl
  have RWO : ∀ b j, j < 8 → RwN (V0 b).m (adr O j) 8 := fun b j hj => by
    rw [adr_eq _ _ hj, hO, Cx.fadd_q809l, (m0 b).1]
    exact rwOut X b (hV b).sh.frm.w _ _ (by omega)
  have MC : ∀ b k, k ≤ 8 → Code (wpre (V0 b).m O (D b) k) ∧
      ∀ j, j < 8 → RwN (wpre (V0 b).m O (D b) k) (adr O j) 8 := by
    intro b k hk
    induction k with
    | zero => exact ⟨c0 b, fun j hj => RWO b j hj⟩
    | succ k ih =>
      have ih := ih (by omega)
      exact ⟨code_write64_q809l _ ih.1 (ih.2 k (by omega)), fun j hj => rwN_write64_q809l _ _ (ih.2 j hj)⟩
  refine kstpX hR 0x1009928#64 0x100992c#64 0x8928 5#5 7#5 0#5 0#64 (adr O 0)
    (fun b => D b 0) (fun b => D b 1) (fun b => wpre (V0 b).m O (D b) 2) (by decide +kernel)
    (fun b => (MC b 0 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; rw [x0 b]; exact BitVec.add_zero _)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact DD b 0 (by omega) 5#5 6#5 rfl rfl (by decide) (by decide))
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact DD b 1 (by omega) 7#5 8#5 rfl rfl (by decide) (by decide))
    (fun b => (MC b 0 (by omega)).2 0 (by omega)) (fun b => (MC b 0 (by omega)).2 1 (by omega)) (fun b => rfl) ?_
  refine kops hR [.addi 28#5 28#5 0x004#12] rfl 0x892c 0x100992c#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (fun b => (MC b 2 (by omega)).1)
    (raN.seg_q809l _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine kstpX hR 0x1009930#64 0x1009934#64 0x8930 9#5 11#5 0#5 0x10#64 (adr O 2)
    (fun b => D b 2) (fun b => D b 3) (fun b => wpre (V0 b).m O (D b) 4) (by decide +kernel)
    (fun b => (MC b 2 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; rw [x0 b]; rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact DD b 2 (by omega) 9#5 10#5 rfl rfl (by decide) (by decide))
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact DD b 3 (by omega) 11#5 12#5 rfl rfl (by decide) (by decide))
    (fun b => (MC b 2 (by omega)).2 2 (by omega)) (fun b => (MC b 2 (by omega)).2 3 (by omega)) (fun b => rfl) ?_
  refine kstpX hR 0x1009934#64 0x1009938#64 0x8934 13#5 15#5 0#5 0x20#64 (adr O 4)
    (fun b => D b 4) (fun b => D b 5) (fun b => wpre (V0 b).m O (D b) 6) (by decide +kernel)
    (fun b => (MC b 4 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; rw [x0 b]; rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact DD b 4 (by omega) 13#5 14#5 rfl rfl (by decide) (by decide))
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact DD b 5 (by omega) 15#5 16#5 rfl rfl (by decide) (by decide))
    (fun b => (MC b 4 (by omega)).2 4 (by omega)) (fun b => (MC b 4 (by omega)).2 5 (by omega)) (fun b => rfl) ?_
  refine kstpX hR 0x1009938#64 0x100993c#64 0x8938 17#5 20#5 0#5 0x30#64 (adr O 6)
    (fun b => D b 6) (fun b => D b 7) (fun b => wpre (V0 b).m O (D b) 8) (by decide +kernel)
    (fun b => (MC b 6 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; rw [x0 b]; rfl)
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact DD b 6 (by omega) 17#5 19#5 rfl rfl (by decide) (by decide))
    (fun b => by simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]; exact DD b 7 (by omega) 20#5 21#5 rfl rfl (by decide) (by decide))
    (fun b => (MC b 6 (by omega)).2 6 (by omega)) (fun b => (MC b 6 (by omega)).2 7 (by omega)) (fun b => rfl) ?_
  refine kops hR [.addi 0#5 0#5 0x040#12] rfl 0x893c 0x100993c#64
    (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (fun b => (MC b 8 (by omega)).1)
    (raN.seg_q809l _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
  simp only [List.foldl, Op.f]
  refine tail1b X raN key nonce P ctr i V hV r hr (by omega) (by omega) _ (fun b => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · show wpre (V0 b).m O (D b) 8 = _
    rw [(m0 b).1, hO, hD]; rfl
  · exact (m0 b).2.1
  · exact (m0 b).2.2.1
  · exact (m0 b).2.2.2.2
  · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
    rw [x0 b, hO, addz]; congr 2
  · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
    rw [x1 b, hI, addz]; congr 2
  · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
    exact (m0 b).2.2.2.1
  · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
    exact r0 b _ (by decide)
  · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
    exact r0 b _ (by decide)

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Loop256
/-!
# q794n: the 256-byte loop from its head `0x10093c0` to the return
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem loop256_q809l_oai (X : Cx E F lo out inp n) (raN : RaOutN E) (key nonce P : Bool → List (BitVec 8))
    (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, LH256 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) :
    Reach k E (fun b => mk (E b) (V b) 0x10093c0#64) (Fin E F lo out n key nonce P ctr) := by
  suffices H : ∀ m i (V : Bool → Vw), n - 64 * i ≤ 64 * m →
      (∀ b, LH256 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) →
      Reach k E (fun b => mk (E b) (V b) 0x10093c0#64) (Fin E F lo out n key nonce P ctr) from
    H n i V (by omega) hV
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i V hm hV
  refine head256 X raN key nonce P ctr i V hV (fun W hW => ?_)
  by_cases hge : 256 ≤ n - 64 * i
  · refine fullA X raN key nonce P ctr i W hW hge (fun W1 hW1 => ?_)
    refine fullB X raN key nonce P ctr i W W1 hW hge hW1 (fun U hU => ?_)
    refine fullC X raN key nonce P ctr i W U hW hge hU (fun Z hZ => ?_)
    have := (hW false).sh.lt
    exact ih (m - 4) (by omega) (i + 4) Z (by omega) hZ
  · exact tail256 X raN key nonce P ctr i W hW (by omega)

end

end Q794N
end

theorem solution : type_of% @Q794N.loop256_q809l_oai := @Q794N.loop256_q809l_oai
