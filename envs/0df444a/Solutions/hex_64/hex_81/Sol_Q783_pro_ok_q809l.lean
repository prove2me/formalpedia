-- Prove2me | solution 1 for Q783.pro_ok_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:17.061038+00:00
-- url     : https://prove2.me/submissions/8c1b26be-f3d8-455c-9e7e-76d91f4186ee

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_5a.hex_aa.Thm_Q772_Reach_done_q809l
import Theorems.hex_ea.hex_e7.Thm_Q772_Wrote_refl_q809l
import Theorems.hex_15.hex_73.Thm_Q772_Wrote_rwN_q809l
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l
import Theorems.hex_3c.hex_f9.Thm_Q772_Wrote_w32_q809l
import Theorems.hex_b0.hex_1a.Thm_Q772_Wrote_w64_q809l
import Theorems.hex_e0.hex_9a.Thm_Q772_add_add_q809l
import Theorems.hex_9b.hex_56.Thm_Q772_al_gpr_q809l
import Theorems.hex_3b.hex_bb.Thm_Q772_am_off_q809l
import Theorems.hex_27.hex_ba.Thm_Q772_am_un_q809l
import Theorems.hex_4e.hex_43.Thm_Q772_canReadN_q809l
import Theorems.hex_90.hex_97.Thm_Q772_canWrite_rw_q809l
import Theorems.hex_78.hex_0a.Thm_Q772_clean_nil_q809l
import Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
import Theorems.hex_69.hex_bd.Thm_Q772_clean_read_q809l
import Theorems.hex_26.hex_ec.Thm_Q772_clean_write2_q809l
import Theorems.hex_b0.hex_2d.Thm_Q772_clean_write_q809l
import Theorems.hex_78.hex_07.Thm_Q772_code_of_loaded_q809l
import Theorems.hex_8f.hex_3f.Thm_Q772_code_write32_q809l
import Theorems.hex_c7.hex_a8.Thm_Q772_code_write64_q809l
import Theorems.hex_a7.hex_74.Thm_Q772_evalAddrMode_st_q809l
import Theorems.hex_be.hex_c0.Thm_Q772_ext_read32_q809l
import Theorems.hex_a8.hex_07.Thm_Q772_ext_read64_q809l
import Theorems.hex_ce.hex_53.Thm_Q772_inbuf_off_q809l
import Theorems.hex_7f.hex_4f.Thm_Q772_read32_write32_apart_q809l
import Theorems.hex_24.hex_b4.Thm_Q772_read32_write32_same_q809l
import Theorems.hex_ea.hex_1a.Thm_Q772_read32_write64_apart_q809l
import Theorems.hex_9d.hex_8c.Thm_Q772_read64_write32_apart_q809l
import Theorems.hex_7a.hex_02.Thm_Q772_read64_write64_apart_q809l
import Theorems.hex_fc.hex_6b.Thm_Q772_read64_write64_same_q809l
import Theorems.hex_8f.hex_73.Thm_Q772_read8_write32_in_q809l
import Theorems.hex_7d.hex_77.Thm_Q772_read8_write32_off_q809l
import Theorems.hex_fd.hex_70.Thm_Q772_read8_write64_in_q809l
import Theorems.hex_13.hex_00.Thm_Q772_read8_write64_off_q809l
import Theorems.hex_b3.hex_7f.Thm_Q772_read_write_q809l
import Theorems.hex_93.hex_ac.Thm_Q772_rwN_write32_q809l
import Theorems.hex_3b.hex_fa.Thm_Q772_rwN_write64_q809l
import Theorems.hex_79.hex_26.Thm_Q772_tz32_q809l
import Theorems.hex_82.hex_11.Thm_Q772_x_bcond_q809l
import Theorems.hex_62.hex_93.Thm_Q772_x_mov_q809l
import Theorems.hex_b0.hex_6c.Thm_Q772_x_tst_q809l
import Theorems.hex_e7.hex_96.Thm_Q783_Ctx_facts_q809l
import Theorems.hex_43.hex_08.Thm_Q783_Reach2_seg_q809l
import Theorems.hex_62.hex_83.Thm_Q783_Reach2_step_q809l
import Theorems.hex_6f.hex_da.Thm_Q783_Wrote_readable_q809l
import Theorems.hex_50.hex_6e.Thm_Q783_al_sp_q809l
import Theorems.hex_0b.hex_1f.Thm_Q783_am_sp_off_q809l
import Theorems.hex_f0.hex_f1.Thm_Q783_am_sp_un_q809l
import Theorems.hex_02.hex_9f.Thm_Q783_apart_sp_q809l
import Theorems.hex_f4.hex_e9.Thm_Q783_at7c_of_q809l
import Theorems.hex_0e.hex_3d.Thm_Q783_c7_ok_q809l
import Theorems.hex_ac.hex_f2.Thm_Q783_ef_ldp32_q809l
import Theorems.hex_6d.hex_b6.Thm_Q783_ef_ldr_q809l
import Theorems.hex_dd.hex_88.Thm_Q783_ef_stp32_q809l
import Theorems.hex_f4.hex_73.Thm_Q783_ef_stp64_q809l
import Theorems.hex_69.hex_de.Thm_Q783_ef_str_q809l
import Theorems.hex_be.hex_f9.Thm_Q783_ex_ldp32_q809l
import Theorems.hex_5a.hex_6d.Thm_Q783_ex_ldr_q809l
import Theorems.hex_39.hex_70.Thm_Q783_ex_stp32_q809l
import Theorems.hex_29.hex_f9.Thm_Q783_ex_stp64_q809l
import Theorems.hex_4e.hex_a8.Thm_Q783_ex_str_q809l
import Theorems.hex_65.hex_f0.Thm_Q783_fk_ra_q809l
import Theorems.hex_51.hex_c2.Thm_Q783_frame_stack_q809l
import Theorems.hex_a3.hex_fe.Thm_Q783_off_sp_q809l
import Theorems.hex_cb.hex_af.Thm_Q783_ras_out_q809l
import Theorems.hex_17.hex_8b.Thm_Q783_rd_ne_q809l
import Theorems.hex_3f.hex_03.Thm_Q783_rd_w_ne_q809l
import Theorems.hex_73.hex_2b.Thm_Q783_readBytes_congr_q809l
import Theorems.hex_9a.hex_5c.Thm_Q783_readLe4_q809l
import Theorems.hex_66.hex_c6.Thm_Q783_toNat_sub_add_q809l
import Theorems.hex_17.hex_43.Thm_Q783_wA_q809l
import Theorems.hex_1b.hex_82.Thm_Q783_wS_q809l
import Theorems.hex_19.hex_2e.Thm_Q783_x_addFromSp_q809l
import Theorems.hex_73.hex_5e.Thm_Q783_x_subsp0_q809l

section
-- module Solutions.Q809L.Q783.ChWrapInv
/-!
# q783: the invariant of `CRYPTO_chacha_20`'s frame between instructions and calls

`sp0` is the entry stack pointer, the frame is `[sp0 - 0x70, sp0)`: the key copy at `sp0 - 0x70`
(32 bytes), the counter block at `sp0 - 0x50` (16 bytes: the counter word, then the nonce copy at
`sp0 - 0x4c`), the saved registers at `sp0 - 0x40` (x29, x30, x24, x23, x22, x21, x20, x19).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable (p : PlainArgs ChArgs) (sp0 : BitVec 64)

theorem toNat_sub' (x : BitVec 64) (c : Nat) (hc : c ≤ x.toNat) :
    (x - BitVec.ofNat 64 c).toNat = x.toNat - c := by
  have := toNat_sub_add_q809l x c 0 hc (Nat.zero_le _)
  rwa [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at this

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapExit
/-!
# q783: the epilogue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem rd_eq' (r : RegFile) (i j : BitVec 5) (v : BitVec 64) (h : j = i) :
    (r.write i v).read j = v := by
  rw [read_write_q809l, if_pos h]

theorem al16' (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 0b1111#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapPro
/-!
# q783: the prologue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem ex_stp64' (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64) (ps : PState)
    (r1 r2 : Reg) (addr : AddrMode) (ea ea2 v1 v2 : BitVec 64)
    (hal : checkAddrSPAligned (st e R V M pc ps) addr = true)
    (hea : evalAddrMode (st e R V M pc ps) addr = (ea, none)) (h2 : ea + 8#64 = ea2)
    (hw1 : M.canWrite ea 8 = true) (hw2 : M.canWrite ea2 8 = true)
    (hv1 : (st e R V M pc ps).readReg64 r1 = v1) (hv2 : (st e R V M pc ps).readReg64 r2 = v2) :
    execInstPure (.stp .W64 r1 r2 addr) (st e R V M pc ps)
      = st e R V ((M.write64 ea v1).write64 ea2 v2) (pc + 4#64) ps := by
  subst h2; exact ex_stp64_q809l e R V M pc ps r1 r2 addr ea v1 v2 hal hea hw1 hw2 hv1 hv2

theorem ef_stp64' (s s' : State) (r1 r2 : Reg) (addr : AddrMode) (ea ea2 : BitVec 64)
    (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (h2 : ea + 8#64 = ea2)
    (hw1 : s.mem.canWrite ea 8 = true) (hw2 : s.mem.canWrite ea2 8 = true) :
    instEffects s s' (.stp .W64 r1 r2 addr) = [.memWrite ea 8, .memWrite ea2 8] := by
  subst h2; exact ef_stp64_q809l s s' r1 r2 addr ea hdit hal hea hw1 hw2

theorem wrote_w64' {A : BitVec 64 → Prop} {m0 m : Memory} {a v : BitVec 64} (hw : Wrote A m0 m)
    (ha : InSet A a 8) (hr : RwN m0 a 8) : Wrote A m0 (m.write64 a v) :=
  hw.trans_q809l (Wrote.w64_q809l v ha (hw.rwN_q809l hr))

theorem wrote_w32' {A : BitVec 64 → Prop} {m0 m : Memory} {a : BitVec 64} {v : BitVec 32}
    (hw : Wrote A m0 m) (ha : InSet A a 4) (hr : RwN m0 a 4) : Wrote A m0 (m.write32 a v) :=
  hw.trans_q809l (Wrote.w32_q809l v ha (hw.rwN_q809l hr))

theorem ex_stp32' (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64) (ps : PState)
    (r1 r2 : Reg) (addr : AddrMode) (ea ea2 : BitVec 64) (v1 v2 : BitVec 32)
    (hal : checkAddrSPAligned (st e R V M pc ps) addr = true)
    (hea : evalAddrMode (st e R V M pc ps) addr = (ea, none)) (h2 : ea + 4#64 = ea2)
    (hw1 : M.canWrite ea 4 = true) (hw2 : M.canWrite ea2 4 = true)
    (hv1 : ((st e R V M pc ps).readReg64 r1).truncate 32 = v1)
    (hv2 : ((st e R V M pc ps).readReg64 r2).truncate 32 = v2) :
    execInstPure (.stp .W32 r1 r2 addr) (st e R V M pc ps)
      = st e R V ((M.write32 ea v1).write32 ea2 v2) (pc + 4#64) ps := by
  subst h2; exact ex_stp32_q809l e R V M pc ps r1 r2 addr ea v1 v2 hal hea hw1 hw2 hv1 hv2

theorem ef_stp32' (s s' : State) (r1 r2 : Reg) (addr : AddrMode) (ea ea2 : BitVec 64)
    (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (h2 : ea + 4#64 = ea2)
    (hw1 : s.mem.canWrite ea 4 = true) (hw2 : s.mem.canWrite ea2 4 = true) :
    instEffects s s' (.stp .W32 r1 r2 addr) = [.memWrite ea 4, .memWrite ea2 4] := by
  subst h2; exact ef_stp32_q809l s s' r1 r2 addr ea hdit hal hea hw1 hw2

set_option maxHeartbeats 30000000 in
theorem pro_ok_q809l_oai {ra : BitVec 64}
    (hN : CalleeOk k ctr32NohwAddr (fun n => 0 < n))
    (hV : CalleeOk k ctr32NeonAddr (fun n => 192 ≤ n)) (hE : Ctx p sp0 E ra) :
    Reach2 k E E (Qfin p E) := by
  have F := hE.facts_q809l
  have hlo := F.lo
  have hcE : ∀ b, Code (E b).mem := fun b => code_of_loaded_q809l (hE.img b)
  have hra : ∀ (pc : BitVec 64), 0x1004c0c ≤ pc.toNat → pc.toNat < 0x1004d34 →
      ∀ b, pc ≠ (E b).regs.read 30 := by
    intro pc h1 h2 b e
    have := ras_out_q809l _ (hE.hra b ▸ hE.ras)
    rw [← e] at this; omega
  let X0 : Bool → State := fun b => { E b with sp := sp0 - 0x70#64 }
  refine Reach2.step_q809l 0x1004c0c#64 0x3c0c (.addSubImm .W64 .SUB .sp .sp 0x070#12 false) []
    (fun b _ => tw X0 (fun b => (E b).regs) (fun b => (E b).mem) 0x1004c10#64 (fun b => (E b).pstate) b)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (fun b => ⟨hcE b, hE.run b, hE.dit b⟩) (fun b => (hE.pc b).trans (by decide))
    (hra _ (by decide) (by decide))
    (fun b => by rw [x_subsp0_q809l, hE.sp b, hE.pc b]; rfl)
    (fun b => by
      unfold instEffects
      rw [hE.dit b]; rfl) clean_nil_q809l
    (fun b _ => by
      show (sp0 - 0x70#64).toNat ≤ _
      rw [hE.sp b, toNat_sub' sp0 0x70 (by omega)]; omega) ?_
  have hX0 : ∀ b, (X0 b).status = .Running ∧ (X0 b).dit = true := fun b => ⟨hE.run b, hE.dit b⟩
  have hX0sp : ∀ b, (X0 b).sp = sp0 - 0x70#64 := fun b => rfl
  have hal0 : ∀ b, ((X0 b).sp &&& 0b1111#64) = 0#64 := fun b => by
    rw [hX0sp b]; apply al16'
    have := hE.al
    rw [toNat_sub' sp0 0x70 (by omega)]; omega
  have hNB : p.arg.nonce.toNat + 12 ≤ 2 ^ 64 :=
    ((hE.pre false).2.2.2.2.2.2.1 (p.arg.nonce, 12) (by simp [chShape])).2
  have e4 : ∀ b, (E b).regs.read 4#5 = p.arg.nonce := F.x4
  have rdN : ∀ b (o n : Nat), o + n ≤ 12 → (E b).mem.canRead (p.arg.nonce + BitVec.ofNat 64 o) n = true :=
    fun b o n h => canReadN_q809l n _ (fun i hi => by
      rw [add_add_q809l]; exact F.rdNonce b _ (inbuf_off_q809l hNB (by omega)))
  have rd0 : ∀ b, (E b).mem.canRead p.arg.nonce 8 = true := fun b => by
    have h := rdN b 0 8 (by omega); rwa [BitVec.add_zero] at h
  have stkRw : ∀ b (c n : Nat), n ≤ c → c ≤ 0x70 → RwN (E b).mem (sp0 - BitVec.ofNat 64 c) n := by
    intro b c n h1 h2 i hi
    have e := toNat_sub_add_q809l sp0 c i (by omega) (by omega)
    exact (F.stk b _ (frame_stack_q809l F (by rw [e]; omega) (by rw [e]; omega)).1).1
  have e3 : ∀ b, (E b).regs.read 3#5 = p.arg.key := F.x3
  have e5 : ∀ b, ((E b).regs.read 5#5).setWidth 32 = p.arg.ctr := hE.ctr
  have inStk : ∀ (c n : Nat), n ≤ c → c ≤ 0x70 →
      InSet (stackBelow p.stackLo sp0) (sp0 - BitVec.ofNat 64 c) n := by
    intro c n h1 h2 i hi
    have e := toNat_sub_add_q809l sp0 c i (by omega) (by omega)
    exact (frame_stack_q809l F (by rw [e]; omega) (by rw [e]; omega)).1
  have rdK : ∀ b (M : Memory), Wrote (stackBelow p.stackLo sp0) (E b).mem M → ∀ (o n : Nat),
      o + n ≤ 32 → M.canRead (p.arg.key + BitVec.ofNat 64 o) n = true :=
    fun b M hw o n h => canReadN_q809l n _ (fun i hi => by
      rw [add_add_q809l]; exact Wrote.readable_q809l hw (F.rdKey b _ (inbuf_off_q809l F.keyB (by omega))))
  have rdK0 : ∀ b (M : Memory), Wrote (stackBelow p.stackLo sp0) (E b).mem M →
      M.canRead p.arg.key 4 = true := fun b M hw => by
    have := rdK b M hw 0 4 (by omega); rwa [BitVec.add_zero] at this
  have ze0 : (BitVec.zeroExtend 64 (0x000#12) : BitVec 64) = 0#64 := by decide
  have hx70 : 0x70 ≤ sp0.toNat := by omega
  have ze30 : (BitVec.zeroExtend 64 (0x030#12) : BitVec 64) = 0x30#64 := by decide
  refine Reach2.seg_q809l 0x1004c7c#64 (fun b => by
    show (sp0 - 0x70#64).toNat < _
    rw [hE.sp b, toNat_sub' sp0 0x70 (by omega)]; omega) ?_
  by_cases hka : p.arg.key &&& 0x0000000000000003#64 = 0#64
  · 
    refine wS_q809l 0x3c10 (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 4#5) 0#64))
      [.memRead p.arg.nonce 8] (by decide +kernel) hX0 hcE (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_ldr_q809l _ _ _ _ _ _ _ _ _ _ p.arg.nonce rfl (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl, e4 b, BitVec.add_zero]; rfl) (rd0 b))
      (fun b => ef_ldr_q809l _ _ _ _ _ _ p.arg.nonce (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp only [tw, st]; rw [e4 b, BitVec.add_zero]; rfl)
        (rd0 b)) (clean_read_q809l _ _) ?_
    refine wS_q809l 0x3c14 (.ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 4#5) 8#64))
      [.memRead (p.arg.nonce + BitVec.ofNat 64 8) 4] (by decide +kernel) hX0 hcE
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_ldr_q809l _ _ _ _ _ _ _ _ _ _ _ rfl (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l]; rw [e4 b]; rfl)
        (rdN b 8 4 (by omega)))
      (fun b => ef_ldr_q809l _ _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l]; rw [e4 b]; rfl)
        (rdN b 8 4 (by omega))) (clean_read_q809l _ _) ?_
    refine wA_q809l 0x3c18 (.logicalImm .W64 .ANDS .xzr (.gpr 3#5) 0x0000000000000003#64)
      (by decide +kernel) hX0 hcE (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_tst_q809l rfl _) ?_
    refine wS_q809l 0x3c1c (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x30#64))
      [.memWrite (sp0 - 64#64) 8, .memWrite (sp0 - 56#64) 8] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_stp64' _ _ _ _ _ _ _ _ _ (sp0 - 64#64) (sp0 - 56#64) _ _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x30#64 = sp0 - 64#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl)
        (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_stp64' _ _ _ _ _ (sp0 - 64#64) (sp0 - 56#64) (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x30#64 = sp0 - 64#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write2_q809l _ _ _ _) ?_
    refine wA_q809l 0x3c20 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x030#12 false)
      (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))) (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_addFromSp_q809l _ rfl _) ?_
    refine wS_q809l 0x3c24 (.stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x50#64))
      [.memWrite (sp0 - 32#64) 8, .memWrite (sp0 - 24#64) 8] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_stp64' _ _ _ _ _ _ _ _ _ (sp0 - 32#64) (sp0 - 24#64) _ _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x50#64 = sp0 - 32#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl)
        (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_stp64' _ _ _ _ _ (sp0 - 32#64) (sp0 - 24#64) (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x50#64 = sp0 - 32#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write2_q809l _ _ _ _) ?_
    refine wA_q809l 0x3c28 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 2#5) .LSL 0)
      (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))) (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3c2c (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 1#5) .LSL 0)
      (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))) (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wS_q809l 0x3c30 (.stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x60#64))
      [.memWrite (sp0 - 16#64) 8, .memWrite (sp0 - 8#64) 8] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_stp64' _ _ _ _ _ _ _ _ _ (sp0 - 16#64) (sp0 - 8#64) _ _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x60#64 = sp0 - 16#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl)
        (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_stp64' _ _ _ _ _ (sp0 - 16#64) (sp0 - 8#64) (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x60#64 = sp0 - 16#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write2_q809l _ _ _ _) ?_
    refine wA_q809l 0x3c34 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0)
      (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))) (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3c38 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0)
      (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))) (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wS_q809l 0x3c3c (.stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x40#64))
      [.memWrite (sp0 - 48#64) 8, .memWrite (sp0 - 40#64) 8] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_stp64' _ _ _ _ _ _ _ _ _ (sp0 - 48#64) (sp0 - 40#64) _ _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x40#64 = sp0 - 48#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl)
        (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_stp64' _ _ _ _ _ (sp0 - 48#64) (sp0 - 40#64) (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x40#64 = sp0 - 48#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write2_q809l _ _ _ _) ?_
    refine wS_q809l 0x3c40 (.str .W32 (.gpr 5#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64))
      [.memWrite (sp0 - 80#64) 4] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ (sp0 - 80#64) _ (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffff0#64 = sp0 - 80#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) rfl)
      (fun b => ef_str_q809l _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffff0#64 = sp0 - 80#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write_q809l _ _) ?_
    refine wS_q809l 0x3c44 (.str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64))
      [.memWrite (sp0 - 76#64) 8] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ (sp0 - 76#64) _ (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffff4#64 = sp0 - 76#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) rfl)
      (fun b => ef_str_q809l _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffff4#64 = sp0 - 76#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write_q809l _ _) ?_
    refine wS_q809l 0x3c48 (.str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffffc#64))
      [.memWrite (sp0 - 68#64) 4] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ (sp0 - 68#64) _ (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffffc#64 = sp0 - 68#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) rfl)
      (fun b => ef_str_q809l _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffffc#64 = sp0 - 68#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write_q809l _ _) ?_
    refine wA_q809l 0x3c4c (.bCond .EQ 0x30#64) (pc' := 0x1004c7c#64) (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_bcond_q809l .EQ _ _ ?_) ?_
    · simp (disch := decide) only [rd_ne_q809l]; rw [e3 b, hka]; decide
    refine Reach.done_q809l (fun b => Or.inl ⟨hE.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
    refine c7_ok_q809l hN hV hE (at7c_of_q809l hE _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inl rfl) ?_)
    · intro b i h1 h2
      dsimp only
      simp only [read_write_q809l]
      repeat' split
      all_goals first | rfl | (exfalso; contradiction) | (exfalso; bv_omega)
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; exact e3 b
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; exact F.x0 b
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; exact F.x1 b
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; exact F.x2 b
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; rw [hX0sp b, ze30]; bv_omega
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; exact e5 b
    · intro b; (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))
    · intro b
      simp only [Mem.writeSized]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 8 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 16 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 24 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 32 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 56 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 8 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 16 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 24 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 32 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 8 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 16 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 24 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 8 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 16 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 8 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
    · intro b
      unfold readBytes
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      simp only [Mem.writeSized]
      by_cases hj8 : j < 8
      · rw [read8_write32_off_q809l _ _ _ _ (off_sp_q809l 76 j 68 4 hx70 (by omega) (by omega) (by omega) (by omega)
          (by omega))]
        rw [read8_write64_in_q809l _ _ _ _ hj8]
        simp (disch := decide) only [rd_ne_q809l, rd_eq']
        exact ext_read64_q809l _ _ _ hj8
      · rw [show sp0 - 76#64 + BitVec.ofNat 64 j = sp0 - 68#64 + BitVec.ofNat 64 (j - 8) by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_sub_add_q809l sp0 76 j (by omega) (by omega), toNat_sub_add_q809l sp0 68 (j - 8) (by omega) (by omega)]
          omega]
        rw [read8_write32_in_q809l _ _ _ _ (by omega)]
        simp (disch := decide) only [evalAddrMode_st_q809l, rd_ne_q809l, rd_eq']
        simp only [Mem.readSized, ldVal, Bool.false_eq_true, if_false, tz32_q809l]
        rw [ext_read32_q809l _ _ _ (by omega), add_add_q809l, show 8 + (j - 8) = j by omega]
    · intro b _
      refine readBytes_congr_q809l (fun j hj => Wrote.rd (A := stackBelow p.stackLo sp0) ?_ _
        (F.nsKey _ (inbuf_off_q809l F.keyB hj)))
      (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))
    · intro b
      rw [readLe4_q809l]
      simp only [Mem.writeSized]
      rw [read32_write32_apart_q809l _ _ _ _ (apart_sp_q809l 80 4 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read32_write64_apart_q809l _ _ _ _ (apart_sp_q809l 80 4 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read32_write32_same_q809l]
      simp (disch := decide) only [evalAddrMode_st_q809l, rd_ne_q809l]
      rw [BitVec.truncate_eq_setWidth, e5 b]
  · 
    refine wS_q809l 0x3c10 (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 4#5) 0#64))
      [.memRead p.arg.nonce 8] (by decide +kernel) hX0 hcE (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_ldr_q809l _ _ _ _ _ _ _ _ _ _ p.arg.nonce rfl (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl, e4 b, BitVec.add_zero]; rfl) (rd0 b))
      (fun b => ef_ldr_q809l _ _ _ _ _ _ p.arg.nonce (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp only [tw, st]; rw [e4 b, BitVec.add_zero]; rfl)
        (rd0 b)) (clean_read_q809l _ _) ?_
    refine wS_q809l 0x3c14 (.ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 4#5) 8#64))
      [.memRead (p.arg.nonce + BitVec.ofNat 64 8) 4] (by decide +kernel) hX0 hcE
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_ldr_q809l _ _ _ _ _ _ _ _ _ _ _ rfl (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l]; rw [e4 b]; rfl)
        (rdN b 8 4 (by omega)))
      (fun b => ef_ldr_q809l _ _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l]; rw [e4 b]; rfl)
        (rdN b 8 4 (by omega))) (clean_read_q809l _ _) ?_
    refine wA_q809l 0x3c18 (.logicalImm .W64 .ANDS .xzr (.gpr 3#5) 0x0000000000000003#64)
      (by decide +kernel) hX0 hcE (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_tst_q809l rfl _) ?_
    refine wS_q809l 0x3c1c (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x30#64))
      [.memWrite (sp0 - 64#64) 8, .memWrite (sp0 - 56#64) 8] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_stp64' _ _ _ _ _ _ _ _ _ (sp0 - 64#64) (sp0 - 56#64) _ _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x30#64 = sp0 - 64#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl)
        (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_stp64' _ _ _ _ _ (sp0 - 64#64) (sp0 - 56#64) (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x30#64 = sp0 - 64#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write2_q809l _ _ _ _) ?_
    refine wA_q809l 0x3c20 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x030#12 false)
      (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))) (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_addFromSp_q809l _ rfl _) ?_
    refine wS_q809l 0x3c24 (.stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x50#64))
      [.memWrite (sp0 - 32#64) 8, .memWrite (sp0 - 24#64) 8] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_stp64' _ _ _ _ _ _ _ _ _ (sp0 - 32#64) (sp0 - 24#64) _ _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x50#64 = sp0 - 32#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl)
        (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_stp64' _ _ _ _ _ (sp0 - 32#64) (sp0 - 24#64) (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x50#64 = sp0 - 32#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write2_q809l _ _ _ _) ?_
    refine wA_q809l 0x3c28 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 2#5) .LSL 0)
      (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))) (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3c2c (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 1#5) .LSL 0)
      (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))) (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wS_q809l 0x3c30 (.stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x60#64))
      [.memWrite (sp0 - 16#64) 8, .memWrite (sp0 - 8#64) 8] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_stp64' _ _ _ _ _ _ _ _ _ (sp0 - 16#64) (sp0 - 8#64) _ _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x60#64 = sp0 - 16#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl)
        (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_stp64' _ _ _ _ _ (sp0 - 16#64) (sp0 - 8#64) (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x60#64 = sp0 - 16#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write2_q809l _ _ _ _) ?_
    refine wA_q809l 0x3c34 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0)
      (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))) (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3c38 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0)
      (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))) (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wS_q809l 0x3c3c (.stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x40#64))
      [.memWrite (sp0 - 48#64) 8, .memWrite (sp0 - 40#64) 8] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_stp64' _ _ _ _ _ _ _ _ _ (sp0 - 48#64) (sp0 - 40#64) _ _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x40#64 = sp0 - 48#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl)
        (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_stp64' _ _ _ _ _ (sp0 - 48#64) (sp0 - 40#64) (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x40#64 = sp0 - 48#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write2_q809l _ _ _ _) ?_
    refine wS_q809l 0x3c40 (.str .W32 (.gpr 5#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64))
      [.memWrite (sp0 - 80#64) 4] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ (sp0 - 80#64) _ (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffff0#64 = sp0 - 80#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) rfl)
      (fun b => ef_str_q809l _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffff0#64 = sp0 - 80#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write_q809l _ _) ?_
    refine wS_q809l 0x3c44 (.str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64))
      [.memWrite (sp0 - 76#64) 8] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ (sp0 - 76#64) _ (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffff4#64 = sp0 - 76#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) rfl)
      (fun b => ef_str_q809l _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffff4#64 = sp0 - 76#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write_q809l _ _) ?_
    refine wS_q809l 0x3c48 (.str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffffc#64))
      [.memWrite (sp0 - 68#64) 4] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ (sp0 - 68#64) _ (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffffc#64 = sp0 - 68#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) rfl)
      (fun b => ef_str_q809l _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']
            rw [hX0sp b, ze30, show sp0 - 0x70#64 + 0x30#64 + 0xfffffffffffffffc#64 = sp0 - 68#64 by bv_omega]; rfl)
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write_q809l _ _) ?_
    refine wA_q809l 0x3c4c (.bCond .EQ 0x30#64) (pc' := 0x1004c50#64) (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_bcond_q809l .EQ _ _ ?_) ?_
    · simp (disch := decide) only [rd_ne_q809l]; rw [e3 b]
      rw [if_neg]
      · decide
      simp only [ConditionHolds, tstPS, beq_iff_eq]
      exact hka
    refine wS_q809l 0x3c50 (.ldp .W32 false (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 19#5) 0#64))
      [.memRead p.arg.key 4, .memRead (p.arg.key + 4#64) 4]
      (by decide +kernel) hX0 (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_ldp32_q809l _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl
        (by simp (disch := decide) only [rd_ne_q809l, rd_eq']; rw [e3 b, BitVec.add_zero]) (by (try dsimp only); refine rdK0 b _ ?_; (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega)))
        (by (try dsimp only); refine rdK b _ ?_ 4 4 (by omega); (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))))
      (fun b => ef_ldp32_q809l _ _ _ _ _ _ _ (hE.dit b)
        (by rw [am_off_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; rw [e3 b, BitVec.add_zero]; rfl)
        (by (try dsimp only); refine rdK0 b _ ?_; (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))) (by (try dsimp only); refine rdK b _ ?_ 4 4 (by omega); (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega)))) (clean_read2_q809l _ _ _ _) ?_
    refine wS_q809l 0x3c54 (.ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 19#5) 8#64))
      [.memRead (p.arg.key + BitVec.ofNat 64 8) 8] (by decide +kernel) hX0 (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_ldr_q809l _ _ _ _ _ _ _ _ _ _ (p.arg.key + BitVec.ofNat 64 8) rfl (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l, rd_eq']; rw [e3 b]; rfl)
        (by (try dsimp only); refine rdK b _ ?_ 8 8 (by omega); (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))))
      (fun b => ef_ldr_q809l _ _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; rw [e3 b]; rfl)
        (by (try dsimp only); refine rdK b _ ?_ 8 8 (by omega); (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega)))) (clean_read_q809l _ _) ?_
    refine wS_q809l 0x3c58 (.stp .W32 (.gpr 8#5) (.gpr 9#5) (.Offset .sp 0#64))
      [.memWrite (sp0 - 112#64) 4, .memWrite (sp0 - 108#64) 4] (by decide +kernel) hX0
      (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_stp32' _ _ _ _ _ _ _ _ _ (sp0 - 112#64) (sp0 - 108#64) _ _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0#64 = sp0 - 112#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))
        (by rw [evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl]) (by rw [evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl]))
      (fun b => ef_stp32' _ _ _ _ _ (sp0 - 112#64) (sp0 - 108#64) (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0#64 = sp0 - 112#64 by bv_omega])
        (by bv_omega) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write2_q809l _ _ _ _) ?_
    refine wS_q809l 0x3c5c (.ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64))
      [.memRead (p.arg.key + BitVec.ofNat 64 16) 4] (by decide +kernel) hX0 (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_ldr_q809l _ _ _ _ _ _ _ _ _ _ (p.arg.key + BitVec.ofNat 64 16) rfl (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l, rd_eq']; rw [e3 b]; rfl)
        (by (try dsimp only); refine rdK b _ ?_ 16 4 (by omega); (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))))
      (fun b => ef_ldr_q809l _ _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; rw [e3 b]; rfl)
        (by (try dsimp only); refine rdK b _ ?_ 16 4 (by omega); (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega)))) (clean_read_q809l _ _) ?_
    refine wS_q809l 0x3c60 (.ldr .W64 .X64 false (.gpr 9#5) (.UnscaledOffset (.gpr 19#5) 0x14#64))
      [.memRead (p.arg.key + BitVec.ofNat 64 20) 8] (by decide +kernel) hX0 (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_ldr_q809l _ _ _ _ _ _ _ _ _ _ (p.arg.key + BitVec.ofNat 64 20) rfl (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l, rd_eq']; rw [e3 b]; rfl)
        (by (try dsimp only); refine rdK b _ ?_ 20 8 (by omega); (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))))
      (fun b => ef_ldr_q809l _ _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; rw [e3 b]; rfl)
        (by (try dsimp only); refine rdK b _ ?_ 20 8 (by omega); (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega)))) (clean_read_q809l _ _) ?_
    refine wS_q809l 0x3c64 (.str .X64 (.gpr 10#5) (.Offset .sp 8#64))
      [.memWrite (sp0 - 104#64) 8] (by decide +kernel) hX0 (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ (sp0 - 104#64) _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 8#64 = sp0 - 104#64 by bv_omega])
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_str_q809l _ _ _ _ _ _ (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 8#64 = sp0 - 104#64 by bv_omega])
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write_q809l _ _) ?_
    refine wS_q809l 0x3c68 (.str .W32 (.gpr 8#5) (.Offset .sp 0x10#64))
      [.memWrite (sp0 - 96#64) 4] (by decide +kernel) hX0 (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ (sp0 - 96#64) _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x10#64 = sp0 - 96#64 by bv_omega])
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_str_q809l _ _ _ _ _ _ (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x10#64 = sp0 - 96#64 by bv_omega])
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write_q809l _ _) ?_
    refine wS_q809l 0x3c6c (.ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x1c#64))
      [.memRead (p.arg.key + BitVec.ofNat 64 28) 4] (by decide +kernel) hX0 (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_ldr_q809l _ _ _ _ _ _ _ _ _ _ (p.arg.key + BitVec.ofNat 64 28) rfl (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l, rd_eq']; rw [e3 b]; rfl)
        (by (try dsimp only); refine rdK b _ ?_ 28 4 (by omega); (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))))
      (fun b => ef_ldr_q809l _ _ _ _ _ _ _ (hE.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_off_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; rw [e3 b]; rfl)
        (by (try dsimp only); refine rdK b _ ?_ 28 4 (by omega); (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega)))) (clean_read_q809l _ _) ?_
    refine wA_q809l 0x3c70 (.addSubImm .W64 .ADD (.gpr 19#5) .sp 0x000#12 false)
      (by decide +kernel) hX0 (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))) (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_addFromSp_q809l _ rfl _) ?_
    refine wS_q809l 0x3c74 (.str .X64 (.gpr 9#5) (.UnscaledOffset .sp 0x14#64))
      [.memWrite (sp0 - 92#64) 8] (by decide +kernel) hX0 (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ (sp0 - 92#64) _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_un_q809l, hX0sp b, show sp0 - 0x70#64 + 0x14#64 = sp0 - 92#64 by bv_omega])
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_str_q809l _ _ _ _ _ _ (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_un_q809l, hX0sp b, show sp0 - 0x70#64 + 0x14#64 = sp0 - 92#64 by bv_omega])
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write_q809l _ _) ?_
    refine wS_q809l 0x3c78 (.str .W32 (.gpr 8#5) (.Offset .sp 0x1c#64))
      [.memWrite (sp0 - 84#64) 4] (by decide +kernel) hX0 (fun b => by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact hcE b | apply code_write64_q809l | apply code_write32_q809l | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ (sp0 - 84#64) _ (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x1c#64 = sp0 - 84#64 by bv_omega])
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega)))) (evalAddrMode_st_q809l _ _ _ _ _ _ _ rfl))
      (fun b => ef_str_q809l _ _ _ _ _ _ (hE.dit b) (al_sp_q809l _ rfl (hal0 b))
        (by rw [am_sp_off_q809l, hX0sp b, show sp0 - 0x70#64 + 0x1c#64 = sp0 - 84#64 by bv_omega])
        (canWrite_rw_q809l (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | apply rwN_write64_q809l | apply rwN_write32_q809l | exact stkRw b _ _ (by omega) (by omega))))) (clean_write_q809l _ _) ?_
    refine Reach.done_q809l (fun b => Or.inl ⟨hE.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
    refine c7_ok_q809l hN hV hE (at7c_of_q809l hE _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr rfl) ?_)
    · intro b i h1 h2
      dsimp only
      simp (disch := (rw [BitVec.toNat_ofNat]; omega)) only [rd_w_ne_q809l]
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; rw [hX0sp b, ze0, BitVec.add_zero]
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; exact F.x0 b
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; exact F.x1 b
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; exact F.x2 b
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; rw [hX0sp b, ze30]; bv_omega
    · intro b; simp (disch := decide) only [rd_ne_q809l, rd_eq']; exact e5 b
    · intro b; (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))
    · intro b
      simp only [Mem.writeSized]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 112 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 8 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 16 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 24 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 32 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 64 8 56 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 112 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 8 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 16 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 24 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 56 8 32 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 112 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 48 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 112 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 40 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 112 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 8 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 16 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 32 8 24 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 112 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 8 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 24 8 16 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 112 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 16 8 8 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
      · rw [read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 112 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write32_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 80 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 40 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_apart_q809l _ _ _ _ (apart_sp_q809l 8 8 48 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read64_write64_same_q809l]
        simp (disch := decide) only [rd_ne_q809l]
        rfl
    · intro b
      unfold readBytes
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      simp only [Mem.writeSized]
      by_cases hj8 : j < 8
      · rw [read8_write32_off_q809l _ _ _ _ (off_sp_q809l 76 (j) 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_off_q809l _ _ _ _ (off_sp_q809l 76 (j) 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_off_q809l _ _ _ _ (off_sp_q809l 76 (j) 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_off_q809l _ _ _ _ (off_sp_q809l 76 (j) 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_off_q809l _ _ _ _ (off_sp_q809l 76 (j) 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_off_q809l _ _ _ _ (off_sp_q809l 76 (j) 112 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_off_q809l _ _ _ _ (off_sp_q809l 76 (j) 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_in_q809l _ _ _ _ (by omega)]
        simp (disch := decide) only [rd_ne_q809l, rd_eq']
        exact ext_read64_q809l _ _ _ hj8
      · rw [show sp0 - 76#64 + BitVec.ofNat 64 j = sp0 - 68#64 + BitVec.ofNat 64 (j - 8) by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_sub_add_q809l sp0 76 j (by omega) (by omega), toNat_sub_add_q809l sp0 68 (j - 8) (by omega) (by omega)]
          omega]
        rw [read8_write32_off_q809l _ _ _ _ (off_sp_q809l 68 (j - 8) 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_off_q809l _ _ _ _ (off_sp_q809l 68 (j - 8) 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_off_q809l _ _ _ _ (off_sp_q809l 68 (j - 8) 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_off_q809l _ _ _ _ (off_sp_q809l 68 (j - 8) 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_off_q809l _ _ _ _ (off_sp_q809l 68 (j - 8) 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_off_q809l _ _ _ _ (off_sp_q809l 68 (j - 8) 112 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_in_q809l _ _ _ _ (by omega)]
        simp (disch := decide) only [evalAddrMode_st_q809l, rd_ne_q809l, rd_eq']
        simp only [Mem.readSized, ldVal, Bool.false_eq_true, if_false, tz32_q809l]
        rw [ext_read32_q809l _ _ _ (by omega), add_add_q809l, show 8 + (j - 8) = j by omega]
    · intro b _
      unfold readBytes
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      simp only [Mem.writeSized]
      by_cases hk0 : j < 4
      · rw [read8_write32_off_q809l _ _ _ _ (off_sp_q809l 112 (j) 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_off_q809l _ _ _ _ (off_sp_q809l 112 (j) 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_off_q809l _ _ _ _ (off_sp_q809l 112 (j) 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_off_q809l _ _ _ _ (off_sp_q809l 112 (j) 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_off_q809l _ _ _ _ (off_sp_q809l 112 (j) 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_in_q809l _ _ _ _ (by omega)]
        simp (disch := decide) only [evalAddrMode_st_q809l, rd_ne_q809l, rd_eq']
        simp only [Mem.readSized, ldVal, Bool.false_eq_true, if_false, tz32_q809l]
        rw [ext_read32_q809l _ _ _ (by omega)]
        exact Wrote.rd (A := stackBelow p.stackLo sp0) (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))) _ (F.nsKey _ (inbuf_off_q809l F.keyB hj))
      by_cases hk4 : j < 8
      · rw [show sp0 - 112#64 + BitVec.ofNat 64 j = sp0 - 108#64 + BitVec.ofNat 64 (j - 4) by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_sub_add_q809l sp0 112 j (by omega) (by omega), toNat_sub_add_q809l sp0 108 (j - 4) (by omega) (by omega)]
          omega]
        rw [read8_write32_off_q809l _ _ _ _ (off_sp_q809l 108 (j - 4) 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_off_q809l _ _ _ _ (off_sp_q809l 108 (j - 4) 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_off_q809l _ _ _ _ (off_sp_q809l 108 (j - 4) 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_off_q809l _ _ _ _ (off_sp_q809l 108 (j - 4) 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_in_q809l _ _ _ _ (by omega)]
        simp (disch := decide) only [evalAddrMode_st_q809l, rd_ne_q809l, rd_eq']
        simp only [Mem.readSized, ldVal, Bool.false_eq_true, if_false, tz32_q809l]
        rw [ext_read32_q809l _ _ _ (by omega)]
        rw [add_add_q809l, show 4 + (j - 4) = j by omega]
        exact Wrote.rd (A := stackBelow p.stackLo sp0) (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))) _ (F.nsKey _ (inbuf_off_q809l F.keyB hj))
      by_cases hk8 : j < 16
      · rw [show sp0 - 112#64 + BitVec.ofNat 64 j = sp0 - 104#64 + BitVec.ofNat 64 (j - 8) by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_sub_add_q809l sp0 112 j (by omega) (by omega), toNat_sub_add_q809l sp0 104 (j - 8) (by omega) (by omega)]
          omega]
        rw [read8_write32_off_q809l _ _ _ _ (off_sp_q809l 104 (j - 8) 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_off_q809l _ _ _ _ (off_sp_q809l 104 (j - 8) 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_off_q809l _ _ _ _ (off_sp_q809l 104 (j - 8) 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_in_q809l _ _ _ _ (by omega)]
        simp (disch := decide) only [evalAddrMode_st_q809l, rd_ne_q809l, rd_eq']
        simp only [Mem.readSized, ldVal, Bool.false_eq_true, if_false, tz32_q809l]
        rw [ext_read64_q809l _ _ _ (by omega)]
        rw [add_add_q809l, show 8 + (j - 8) = j by omega]
        exact Wrote.rd (A := stackBelow p.stackLo sp0) (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))) _ (F.nsKey _ (inbuf_off_q809l F.keyB hj))
      by_cases hk16 : j < 20
      · rw [show sp0 - 112#64 + BitVec.ofNat 64 j = sp0 - 96#64 + BitVec.ofNat 64 (j - 16) by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_sub_add_q809l sp0 112 j (by omega) (by omega), toNat_sub_add_q809l sp0 96 (j - 16) (by omega) (by omega)]
          omega]
        rw [read8_write32_off_q809l _ _ _ _ (off_sp_q809l 96 (j - 16) 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_off_q809l _ _ _ _ (off_sp_q809l 96 (j - 16) 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write32_in_q809l _ _ _ _ (by omega)]
        simp (disch := decide) only [evalAddrMode_st_q809l, rd_ne_q809l, rd_eq']
        simp only [Mem.readSized, ldVal, Bool.false_eq_true, if_false, tz32_q809l]
        rw [ext_read32_q809l _ _ _ (by omega)]
        rw [add_add_q809l, show 16 + (j - 16) = j by omega]
        exact Wrote.rd (A := stackBelow p.stackLo sp0) (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))) _ (F.nsKey _ (inbuf_off_q809l F.keyB hj))
      by_cases hk20 : j < 28
      · rw [show sp0 - 112#64 + BitVec.ofNat 64 j = sp0 - 92#64 + BitVec.ofNat 64 (j - 20) by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_sub_add_q809l sp0 112 j (by omega) (by omega), toNat_sub_add_q809l sp0 92 (j - 20) (by omega) (by omega)]
          omega]
        rw [read8_write32_off_q809l _ _ _ _ (off_sp_q809l 92 (j - 20) 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read8_write64_in_q809l _ _ _ _ (by omega)]
        simp (disch := decide) only [evalAddrMode_st_q809l, rd_ne_q809l, rd_eq']
        simp only [Mem.readSized, ldVal, Bool.false_eq_true, if_false, tz32_q809l]
        rw [ext_read64_q809l _ _ _ (by omega)]
        rw [add_add_q809l, show 20 + (j - 20) = j by omega]
        exact Wrote.rd (A := stackBelow p.stackLo sp0) (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))) _ (F.nsKey _ (inbuf_off_q809l F.keyB hj))
      rw [show sp0 - 112#64 + BitVec.ofNat 64 j = sp0 - 84#64 + BitVec.ofNat 64 (j - 28) by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_sub_add_q809l sp0 112 j (by omega) (by omega), toNat_sub_add_q809l sp0 84 (j - 28) (by omega) (by omega)]
        omega]
      rw [read8_write32_in_q809l _ _ _ _ (by omega)]
      simp (disch := decide) only [evalAddrMode_st_q809l, rd_ne_q809l, rd_eq']
      simp only [Mem.readSized, ldVal, Bool.false_eq_true, if_false, tz32_q809l]
      rw [ext_read32_q809l _ _ _ (by omega)]
      rw [add_add_q809l, show 28 + (j - 28) = j by omega]
      exact Wrote.rd (A := stackBelow p.stackLo sp0) (by (try dsimp only); (try simp only [Mem.writeSized, MemWidth.bytes]); repeat (first | exact Wrote.refl_q809l _ _ | apply wrote_w64' | apply wrote_w32' | exact inStk _ _ (by omega) (by omega) | exact stkRw b _ _ (by omega) (by omega))) _ (F.nsKey _ (inbuf_off_q809l F.keyB hj))
    · intro b
      rw [readLe4_q809l]
      simp only [Mem.writeSized]
      rw [read32_write32_apart_q809l _ _ _ _ (apart_sp_q809l 80 4 84 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read32_write64_apart_q809l _ _ _ _ (apart_sp_q809l 80 4 92 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read32_write32_apart_q809l _ _ _ _ (apart_sp_q809l 80 4 96 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read32_write64_apart_q809l _ _ _ _ (apart_sp_q809l 80 4 104 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read32_write32_apart_q809l _ _ _ _ (apart_sp_q809l 80 4 108 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read32_write32_apart_q809l _ _ _ _ (apart_sp_q809l 80 4 112 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read32_write32_apart_q809l _ _ _ _ (apart_sp_q809l 80 4 68 4 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read32_write64_apart_q809l _ _ _ _ (apart_sp_q809l 80 4 76 8 hx70 (by omega) (by omega) (by omega) (by omega) (by omega)), read32_write32_same_q809l]
      simp (disch := decide) only [evalAddrMode_st_q809l, rd_ne_q809l]
      rw [BitVec.truncate_eq_setWidth, e5 b]

end Q783
end

theorem solution : type_of% @Q783.pro_ok_q809l_oai := @Q783.pro_ok_q809l_oai
