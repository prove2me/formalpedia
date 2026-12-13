-- Prove2me | solution 1 for Q772.Poly.mulSeg_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:51.786936+00:00
-- url     : https://prove2.me/submissions/fe96d29b-6156-4e5d-81c9-704dd35f1e93

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_a9.hex_ae.Thm_Q772_Poly_at_add_q809l
import Theorems.hex_69.hex_74.Thm_Q772_Poly_kblk_q809l
import Theorems.hex_fd.hex_c3.Thm_Q772_Poly_kldpW_q809l
import Theorems.hex_3f.hex_ef.Thm_Q772_Poly_kldrW_q809l
import Theorems.hex_d3.hex_a6.Thm_Q772_Poly_kstpW_q809l
import Theorems.hex_06.hex_df.Thm_Q772_Poly_kstr_q809l
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
import Theorems.hex_60.hex_74.Thm_Q772_Poly_s_add32_q809l
import Theorems.hex_76.hex_51.Thm_Q772_Poly_s_addlsr_q809l
import Theorems.hex_46.hex_f3.Thm_Q772_Poly_s_andi32_q809l
import Theorems.hex_bc.hex_a5.Thm_Q772_canRead_rw_q809l
import Theorems.hex_8f.hex_3f.Thm_Q772_code_write32_q809l
import Theorems.hex_93.hex_ac.Thm_Q772_rwN_write32_q809l

section
-- module Solutions.Q809L.Q772.PolyArithM
/-! # q772 Poly1305: the multiply-and-reduce arithmetic (copied from `Poly1305BoringsslV2.Arith`) -/

namespace Q772.Poly

open Poly1305Boringssl

/-- The bounds that keep every machine operation exact and preserve `StateOk`. -/
theorem mul_bounds (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : Nat)
    (ha0 : a0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 + 2 ^ 26) (ha1 : a1 < 2 ^ 27) (ha2 : a2 < 2 ^ 27)
    (ha3 : a3 < 2 ^ 27) (ha4 : a4 < 2 ^ 26 + 2 ^ 25)
    (hr0 : r0 ≤ 0x3ffffff) (hr1 : r1 ≤ 0x3ffff03) (hr2 : r2 ≤ 0x3ffc0ff) (hr3 : r3 ≤ 0x3f03fff)
    (hr4 : r4 ≤ 0x00fffff) :
    dd0 a0 a1 a2 a3 a4 r0 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 64 ∧
    tt1 a0 a1 a2 a3 a4 r0 r1 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    tt2 a0 a1 a2 a3 a4 r0 r1 r2 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    tt3 a0 a1 a2 a3 a4 r0 r1 r2 r3 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    tt4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    oh0 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 := by
  have m := fun {x y X Y : Nat} (hx : x ≤ X) (hy : y ≤ Y) => Nat.mul_le_mul hx hy
  have A0 : a0 ≤ 2818572288 + 67108863 := by omega
  have A1 : a1 ≤ 134217727 := by omega
  have A2 : a2 ≤ 134217727 := by omega
  have A3 : a3 ≤ 134217727 := by omega
  have A4 : a4 ≤ 100663295 := by omega
  have S1 : 5 * r1 ≤ 5 * 0x3ffff03 := by omega
  have S2 : 5 * r2 ≤ 5 * 0x3ffc0ff := by omega
  have S3 : 5 * r3 ≤ 5 * 0x3f03fff := by omega
  have S4 : 5 * r4 ≤ 5 * 0x00fffff := by omega
  have := m hr0 A0; have := m hr0 A1; have := m hr0 A2; have := m hr0 A3; have := m hr0 A4
  have := m hr1 A0; have := m hr1 A1; have := m hr1 A2; have := m hr1 A3
  have := m hr2 A0; have := m hr2 A1; have := m hr2 A2
  have := m hr3 A0; have := m hr3 A1; have := m hr4 A0
  have := m S4 A1; have := m S4 A2; have := m S4 A3; have := m S4 A4
  have := m S3 A2; have := m S3 A3; have := m S3 A4
  have := m S2 A3; have := m S2 A4; have := m S1 A4
  simp only [oh0, tt4, tt3, tt2, tt1, dd0, dd1, dd2, dd3, dd4]
  omega

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyStep
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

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

theorem addc64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

section
variable (E : State) (V : Vw) (pc pc' : BitVec 64) (d n m : BitVec 5)

theorem w64 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W64 (.gpr d) x).advancePC = mk E (setR V d x) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyMemW
/-!
# q772 Poly1305: reads over writes at offsets from one base, and word values
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

/-! ## Word values -/

theorem toNat_and_m26 (x : BitVec 32) : (x &&& 0x3ffffff#32).toNat = x.toNat % 2 ^ 26 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 26

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyMul
/-!
# q772 Poly1305: the multiply-and-reduce segment `0x1006410 … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register values -/

theorem sem_of {i : Instr} {V W : Vw} {pc : BitVec 64}
    (h : execInstPure i (mk default V 0#64) = mk default W pc) : sem i V = W := by
  unfold sem
  rw [h]
  rfl

theorem z32_ofNat (n : Nat) (h : n < 2 ^ 32) : z32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [z32, toNat_zx, toNat_lo32, BitVec.toNat_ofNat]
  omega

theorem zx_ofNat (x : BitVec 32) : zx x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_zx, BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem lsr_ofNat (n k : Nat) (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

theorem lo32_ofNat (n : Nat) : lo32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_lo32, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem s_umaddl (V : Vw) (d n m a : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) (ha : (a == 31#5) = false) :
    sem (.dataProc3 .W64 .UMADDL (.gpr d) (.gpr n) (.gpr m) (.gpr a)) V
      = setR V d (V.r a + z32 (V.r n) * z32 (V.r m)) := by
  refine sem_of (pc := 4#64) ?_
  have e : ∀ j : BitVec 5, (j == 31#5) = false → (mk default V 0#64).readReg32 (.gpr j) = lo32 (V.r j) :=
    fun j hj => by
      simp only [CpuState.readReg32, CpuState.readReg64, hj, Bool.false_eq_true, if_false]; rfl
  have e64 : ∀ j : BitVec 5, (j == 31#5) = false → (mk default V 0#64).readReg64 (.gpr j) = V.r j :=
    fun j hj => r64_q809l _ _ _ j hj
  simp only [execInstPure, execDataProc3, e n hn, e m hm, e64 a ha]
  exact w64 default V 0#64 4#64 d _ hd rfl

theorem s_umull (V : Vw) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    sem (.dataProc3 .W64 .UMADDL (.gpr d) (.gpr n) (.gpr m) .xzr) V
      = setR V d (z32 (V.r n) * z32 (V.r m)) := by
  refine sem_of (pc := 4#64) ?_
  have e : ∀ j : BitVec 5, (j == 31#5) = false → (mk default V 0#64).readReg32 (.gpr j) = lo32 (V.r j) :=
    fun j hj => by
      simp only [CpuState.readReg32, CpuState.readReg64, hj, Bool.false_eq_true, if_false]; rfl
  have z : (mk default V 0#64).readReg64 .xzr = 0#64 := rfl
  have zz : ∀ y : BitVec 64, 0#64 + y = y := BitVec.zero_add
  simp only [execInstPure, execDataProc3, e n hn, e m hm, z, zz]
  exact w64 default V 0#64 4#64 d _ hd rfl

theorem s_lsr (V : Vw) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    sem (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 26 63) V = setR V d (V.r n >>> 26) := by
  refine sem_of (pc := 4#64) ?_
  have e : ∀ x : BitVec 64, evalBitfield .W64 .UBFM x (V.r n) 26 63 = V.r n >>> 26 := fun _ => rfl
  simp only [execInstPure, execBitfield, r64_q809l _ _ _ n hn, r64_q809l _ _ _ d hd, e]
  exact w64 default V 0#64 4#64 d _ hd rfl

theorem s_adduxtw (V : Vw) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    sem (.addSubExt .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .UXTW 0) V
      = setR V d (V.r n + z32 (V.r m)) := by
  refine sem_of (pc := 4#64) ?_
  have s : extendVal .W64 (V.r m) .UXTW 0 = z32 (V.r m) := by
    show ((V.r m).truncate 32).zeroExtend 64 <<< 0 = _
    exact BitVec.shiftLeft_zero _
  simp only [execInstPure, execAddSubExt, r64_q809l _ _ _ n hn, r64_q809l _ _ _ m hm, s, evalAddSub,
    Bool.false_eq_true, if_false, addc64]
  rw [show (mk default V 0#64).readReg64 (.gpr m) = V.r m from r64_q809l _ _ _ m hm, s]
  exact w64 default V 0#64 4#64 d _ hd rfl

theorem s_cmp (V : Vw) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    sem (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) V
      = { V with ps := (AddWithCarry64 (V.r n) (~~~(imm.zeroExtend 64)) true).2 } := by
  refine sem_of (pc := 4#64) ?_
  simp only [execInstPure, execAddSubImm, r64_q809l _ _ _ n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true]
  rfl

theorem ofNat_mask26 (n : Nat) :
    zx (lo32 (BitVec.ofNat 64 n) &&& lo32 0x03ffffff03ffffff#64) = BitVec.ofNat 64 (n % 2 ^ 26) := by
  rw [zx_ofNat, show lo32 0x03ffffff03ffffff#64 = 0x3ffffff#32 from by decide, toNat_and_m26,
    lo32_ofNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 2 ^ 26 ∣ 2 ^ 32 by decide)]

/-! ## Loads -/

/-! ## The segment -/

set_option maxHeartbeats 4000000 in
theorem mulSeg_q809l_oai {E : Bool → State} (hR : Run E s₀) (V : Bool → Vw) (B : BitVec 64)
    (r0 r1 r2 r3 r4 : Bool → Nat) (a0 a1 a2 a3 a4 : Bool → Nat)
    (h : ∀ b, MulIn (V b) B (r0 b) (r1 b) (r2 b) (r3 b) (r4 b) (a0 b) (a1 b) (a2 b) (a3 b) (a4 b))
    (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
    (cont : ∀ W : Bool → Vw, (∀ b, MulOut (V b) (W b) B
      (oh0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b))
      (tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (5 * r1 b) (5 * r2 b) (5 * r3 b)
        (5 * r4 b) % 2 ^ 26)
      (tt2 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (5 * r1 b) (5 * r2 b)
        (5 * r3 b) (5 * r4 b) % 2 ^ 26)
      (tt3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (5 * r1 b)
        (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26)
      (tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b) (5 * r1 b)
        (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26)) →
      Reach k s₀ (fun b => mk (E b) (W b) 0x10064d4#64) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x1006410#64) Q := by
  have c0 : ∀ b, Code (V b).m := fun b => (h b).code
  have rd : ∀ b (c n : Nat), c + n ≤ 56 → (V b).m.canRead (at_ B c) n = true := fun b c n hc => by
    refine canRead_rw_q809l (fun i hi => ?_)
    rw [at_add_q809l]
    have := (h b).rw (c + i) (by omega)
    rwa [at_add_q809l, Nat.zero_add] at this
  have e4 : ∀ c : Nat, at_ B c + 4#64 = at_ B (c + 4) := fun c => at_add_q809l B c 4
  refine kldpW_q809l hR 0x1006410#64 0x1006414#64 0x5410 15#5 14#5 20#5 0#64 (at_ B 0)
    (fun b => BitVec.ofNat 32 (r0 b)) (fun b => BitVec.ofNat 32 (r1 b)) (by decide +kernel) c0
    (hra _ (by decide)) rfl rfl rfl (fun b => by rw [(h b).x20]; rfl)
    (fun b => rd b 0 4 (by omega)) (fun b => by rw [e4]; exact rd b 4 4 (by omega))
    (fun b => (h b).m0) (fun b => by rw [e4]; exact (h b).m4) ?_
  refine kldpW_q809l hR 0x1006414#64 0x1006418#64 0x5414 0#5 16#5 20#5 28#64 (at_ B 28)
    (fun b => BitVec.ofNat 32 (5 * r3 b)) (fun b => BitVec.ofNat 32 (5 * r4 b)) (by decide +kernel) c0
    (hra _ (by decide)) rfl rfl rfl (fun b => by
      simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (h b).x20]
      rfl)
    (fun b => rd b 28 4 (by omega)) (fun b => by rw [e4]; exact rd b 32 4 (by omega))
    (fun b => (h b).m28) (fun b => by rw [e4]; exact (h b).m32) ?_
  refine kldpW_q809l hR 0x1006418#64 0x100641c#64 0x5418 3#5 1#5 20#5 20#64 (at_ B 20)
    (fun b => BitVec.ofNat 32 (5 * r1 b)) (fun b => BitVec.ofNat 32 (5 * r2 b)) (by decide +kernel) c0
    (hra _ (by decide)) rfl rfl rfl (fun b => by
      simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (h b).x20]
      rfl)
    (fun b => rd b 20 4 (by omega)) (fun b => by rw [e4]; exact rd b 24 4 (by omega))
    (fun b => (h b).m20) (fun b => by rw [e4]; exact (h b).m24) ?_
  have hraL : ∀ (o n len : Nat), 0x6000 ≤ o + 0x1000 → n < len → o + 4 * len ≤ 0x6000 → ∀ b,
      BitVec.ofNat 64 (0x1001000 + o) + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30 := by
    intro o n len h1 h2 h3 b
    refine hra _ ?_ b
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  refine kblk_q809l hR mA (by decide) 0x541c _ 0x100641c#64 0x1006440#64 (by decide +kernel) (fun b => c0 b)
    (fun n hn b => hraL 0x541c n _ (by decide) hn (by decide) b) (by decide) (by decide) (by decide)
    (by decide) ?_
  -- values after the first run
  have zr : ∀ n : Nat, n < 2 ^ 32 → zx (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := fun n hn => by
    rw [zx_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have rb : ∀ b, r0 b < 2 ^ 32 ∧ r1 b < 2 ^ 32 ∧ r2 b < 2 ^ 32 ∧ r3 b < 2 ^ 32 ∧ r4 b < 2 ^ 32 ∧
      5 * r1 b < 2 ^ 32 ∧ 5 * r2 b < 2 ^ 32 ∧ 5 * r3 b < 2 ^ 32 ∧ 5 * r4 b < 2 ^ 32 ∧
      a0 b < 2 ^ 32 ∧ a1 b < 2 ^ 32 ∧ a2 b < 2 ^ 32 ∧ a3 b < 2 ^ 32 ∧ a4 b < 2 ^ 32 := fun b => by
    have := (h b).br0; have := (h b).br1; have := (h b).br2; have := (h b).br3; have := (h b).br4
    have := (h b).ba0; have := (h b).ba1; have := (h b).ba2; have := (h b).ba3; have := (h b).ba4
    omega
  obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => blk mA (setR (setR (setR (setR (setR (setR (V b)
      15#5 (zx (BitVec.ofNat 32 (r0 b)))) 14#5 (zx (BitVec.ofNat 32 (r1 b))))
      0#5 (zx (BitVec.ofNat 32 (5 * r3 b)))) 16#5 (zx (BitVec.ofNat 32 (5 * r4 b))))
      3#5 (zx (BitVec.ofNat 32 (5 * r1 b)))) 1#5 (zx (BitVec.ofNat 32 (5 * r2 b)))) := ⟨_, rfl⟩
  have S1 : ∀ b, (V1 b).r 13#5 = BitVec.ofNat 64 (r0 b * a0 b + 5 * r4 b * a1 b + 5 * r3 b * a2 b +
        5 * r2 b * a3 b) ∧
      (V1 b).r 17#5 = BitVec.ofNat 64 (r0 b * a1 b + 5 * r4 b * a2 b + 5 * r3 b * a3 b +
        5 * r2 b * a4 b) ∧
      (V1 b).ps = (AddWithCarry64 ((V b).r 2#5) (~~~(15#64)) true).2 ∧
      (V1 b).m = (V b).m ∧ (V1 b).sp = (V b).sp ∧ (V1 b).v = (V b).v ∧
      (∀ j : BitVec 5, j ≠ 13#5 → j ≠ 17#5 → (V1 b).r j = set (set (set (set (set (set (V b).r
        15#5 (BitVec.ofNat 64 (r0 b))) 14#5 (BitVec.ofNat 64 (r1 b))) 0#5 (BitVec.ofNat 64 (5 * r3 b)))
        16#5 (BitVec.ofNat 64 (5 * r4 b))) 3#5 (BitVec.ofNat 64 (5 * r1 b))) 1#5
        (BitVec.ofNat 64 (5 * r2 b)) j) := by
    intro b
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, p0, p1, p2, p3, p4⟩ := rb b
    simp (config := { decide := true }) only [hV1, blk, mA, List.foldl_cons, List.foldl_nil,
      s_umull, s_umaddl, s_cmp]
    refine ⟨?_, ?_, ?_, rfl, rfl, rfl, fun j h1 h2 => ?_⟩
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (h b).h8, (h b).h9,
        (h b).h10, (h b).h11, (h b).h12, zr, z32_ofNat, q0, q1, q5, q6, q7, q8, p0, p1, p2, p3, p4,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (h b).h8, (h b).h9,
        (h b).h10, (h b).h11, (h b).h12, zr, z32_ofNat, q0, q1, q5, q6, q7, q8, p0, p1, p2, p3, p4,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false]
      rfl
    · simp only [setR_r, set, if_neg h1, if_neg h2, zr, q0, q1, q5, q6, q7, q8]
  have eV1 : (fun b => blk mA (setR (setR (setR (setR (setR (setR (V b)
      15#5 (zx (BitVec.ofNat 32 (r0 b)))) 14#5 (zx (BitVec.ofNat 32 (r1 b))))
      0#5 (zx (BitVec.ofNat 32 (5 * r3 b)))) 16#5 (zx (BitVec.ofNat 32 (5 * r4 b))))
      3#5 (zx (BitVec.ofNat 32 (5 * r1 b)))) 1#5 (zx (BitVec.ofNat 32 (5 * r2 b))))) = V1 := hV1.symm
  rw [show (fun b => mk (E b) (blk mA (setR (setR (setR (setR (setR (setR (V b)
      15#5 (zx (BitVec.ofNat 32 (r0 b)))) 14#5 (zx (BitVec.ofNat 32 (r1 b))))
      0#5 (zx (BitVec.ofNat 32 (5 * r3 b)))) 16#5 (zx (BitVec.ofNat 32 (5 * r4 b))))
      3#5 (zx (BitVec.ofNat 32 (5 * r1 b)))) 1#5 (zx (BitVec.ofNat 32 (5 * r2 b))))) 0x1006440#64)
      = (fun b => mk (E b) (V1 b) 0x1006440#64) from by funext b; rw [hV1]]
  -- ldr w1, [x20, #8]
  refine kldrW_q809l hR 0x1006440#64 0x1006444#64 0x5440 1#5 20#5 8#64 (at_ B 8)
    (fun b => BitVec.ofNat 32 (r2 b)) (by decide +kernel) (fun b => by rw [(S1 b).2.2.2.1]; exact c0 b)
    (hra _ (by decide)) rfl rfl (fun b => by
      rw [(S1 b).2.2.2.2.2.2 20#5 (by decide) (by decide)]
      simp (config := { decide := true }) only [set, if_true, if_false, (h b).x20]
      rfl)
    (fun b => by rw [(S1 b).2.2.2.1]; exact rd b 8 4 (by omega))
    (fun b => by rw [(S1 b).2.2.2.1]; exact (h b).m8) ?_
  refine kblk_q809l hR mB (by decide) 0x5444 _ 0x1006444#64 0x1006474#64 (by decide +kernel)
    (fun b => by rw [setR_m, (S1 b).2.2.2.1]; exact c0 b)
    (fun n hn b => hraL 0x5444 n _ (by decide) hn (by decide) b) (by decide) (by decide) (by decide)
    (by decide) ?_
  obtain ⟨V2, hV2⟩ : ∃ V2 : Bool → Vw, V2 = fun b => blk mB (setR (V1 b) 1#5
      (zx (BitVec.ofNat 32 (r2 b)))) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk mB (setR (V1 b) 1#5 (zx (BitVec.ofNat 32 (r2 b))))) 0x1006474#64)
      = (fun b => mk (E b) (V2 b) 0x1006474#64) from by funext b; rw [hV2]]
  -- the column sums
  have D0 : ∀ b, dd0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (5 * r1 b) (5 * r2 b) (5 * r3 b)
      (5 * r4 b) = r0 b * a0 b + 5 * r4 b * a1 b + 5 * r3 b * a2 b + 5 * r2 b * a3 b + 5 * r1 b * a4 b :=
    fun b => rfl
  have bnd := fun b => mul_bounds (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b)
    (r4 b) (h b).ba0 (h b).ba1 (h b).ba2 (h b).ba3 (h b).ba4 (h b).br0 (h b).br1 (h b).br2
    (h b).br3 (h b).br4
  have S2 : ∀ b, (V2 b).r 13#5 = BitVec.ofNat 64 (dd0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26) ∧
      (V2 b).r 17#5 = BitVec.ofNat 64 (tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)) ∧
      (V2 b).r 18#5 = BitVec.ofNat 64 (dd2 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b)
        (5 * r3 b) (5 * r4 b)) ∧
      (V2 b).r 5#5 = BitVec.ofNat 64 (tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26) ∧
      (V2 b).r 3#5 = BitVec.ofNat 64 (r0 b * a3 b) ∧
      (V2 b).r 15#5 = BitVec.ofNat 64 (r0 b * a4 b) ∧
      (V2 b).ps = (V1 b).ps ∧
      (V2 b).m = (V b).m ∧ (V2 b).sp = (V b).sp ∧ (V2 b).v = (V b).v ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 3#5 → j ≠ 5#5 → j ≠ 13#5 → j ≠ 15#5 → j ≠ 17#5 → j ≠ 18#5 →
        (V2 b).r j = (V1 b).r j) ∧ (V2 b).r 1#5 = BitVec.ofNat 64 (r2 b) := by
    intro b
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, p0, p1, p2, p3, p4⟩ := rb b
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := bnd b
    obtain ⟨s13, s17, sps, sm, ssp, sv, so⟩ := S1 b
    have o8 := so 8#5 (by decide) (by decide)
    have o9 := so 9#5 (by decide) (by decide)
    have o10 := so 10#5 (by decide) (by decide)
    have o11 := so 11#5 (by decide) (by decide)
    have o12 := so 12#5 (by decide) (by decide)
    have o0 := so 0#5 (by decide) (by decide)
    have o1 := so 1#5 (by decide) (by decide)
    have o3 := so 3#5 (by decide) (by decide)
    have o14 := so 14#5 (by decide) (by decide)
    have o15 := so 15#5 (by decide) (by decide)
    have o16 := so 16#5 (by decide) (by decide)
    simp (config := { decide := true }) only [set, if_true, if_false, (h b).h8, (h b).h9,
      (h b).h10, (h b).h11, (h b).h12] at o8 o9 o10 o11 o12 o0 o1 o3 o14 o15 o16
    have d1 : r0 b * a1 b + 5 * r4 b * a2 b + 5 * r3 b * a3 b + 5 * r2 b * a4 b + r1 b * a0 b
        = dd1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) := rfl
    have t1 : dd1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)
        + dd0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)
          / 2 ^ 26 = tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) := rfl
    have lt1 : tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) < 2 ^ 64 := by omega
    simp (config := { decide := true }) only [hV2, blk, mB, List.foldl_cons, List.foldl_nil,
      s_umull, s_umaddl, s_addlsr_q809l, s_lsr, s_andi32_q809l]
    have v13 : BitVec.ofNat 64 (r0 b * a0 b + 5 * r4 b * a1 b + 5 * r3 b * a2 b + 5 * r2 b * a3 b)
        + BitVec.ofNat 64 (5 * r1 b) * BitVec.ofNat 64 (a4 b)
        = BitVec.ofNat 64 (dd0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (5 * r1 b) (5 * r2 b)
          (5 * r3 b) (5 * r4 b)) := by
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, D0]
    have v17 : BitVec.ofNat 64 (r0 b * a1 b + 5 * r4 b * a2 b + 5 * r3 b * a3 b + 5 * r2 b * a4 b)
        + BitVec.ofNat 64 (r1 b) * BitVec.ofNat 64 (a0 b)
        + BitVec.ofNat 64 (dd0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (5 * r1 b) (5 * r2 b)
          (5 * r3 b) (5 * r4 b)) >>> 26
        = BitVec.ofNat 64 (tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b)
          (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)) := by
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, lsr_ofNat _ _ b0, ← BitVec.ofNat_add, d1, t1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, sm, ssp, sv, fun j h1 h3 h5 h13 h15 h17 h18 => ?_, ?_⟩
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, s13, s17, o3, o8, o9,
        o10, o11, o12, o14, o15, o16, o0, z32_ofNat, q0, q1, q2, q5, q6, q7, q8, p0, p1, p2, p3, p4,
        zr, v13, ofNat_mask26]
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, s13, s17, o3, o8, o9,
        o10, o11, o12, o14, o15, o16, o0, z32_ofNat, q0, q1, q2, q5, q6, q7, q8, p0, p1, p2, p3, p4,
        zr, v13, v17]
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, s13, s17, o3, o8, o9,
        o10, o11, o12, o14, o15, o16, o0, z32_ofNat, q0, q1, q2, q5, q6, q7, q8, p0, p1, p2, p3, p4,
        zr]
      simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      rfl
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, s13, s17, o3, o8, o9,
        o10, o11, o12, o14, o15, o16, o0, z32_ofNat, q0, q1, q2, q5, q6, q7, q8, p0, p1, p2, p3, p4,
        zr, v13, v17]
      rw [lsr_ofNat _ _ lt1]
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, o8, o9,
        o10, o11, o12, o15, z32_ofNat, q0, p3, zr, q2, ← BitVec.ofNat_mul]
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, o8, o9,
        o10, o11, o12, o15, z32_ofNat, q0, p4, zr, q2, ← BitVec.ofNat_mul]
    · simp only [setR_r, set, if_neg h1, if_neg h3, if_neg h5, if_neg h13, if_neg h15, if_neg h17,
        if_neg h18]
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, zr, q2]
  -- ldp w0, w4, [x20, #12]
  refine kldpW_q809l hR 0x1006474#64 0x1006478#64 0x5474 0#5 4#5 20#5 12#64 (at_ B 12)
    (fun b => BitVec.ofNat 32 (r3 b)) (fun b => BitVec.ofNat 32 (r4 b)) (by decide +kernel)
    (fun b => by rw [(S2 b).2.2.2.2.2.2.2.1]; exact c0 b)
    (hra _ (by decide)) rfl rfl rfl (fun b => by
      rw [(S2 b).2.2.2.2.2.2.2.2.2.2.1 20#5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), (S1 b).2.2.2.2.2.2 20#5 (by decide) (by decide)]
      simp (config := { decide := true }) only [set, if_true, if_false, (h b).x20]
      rfl)
    (fun b => by rw [(S2 b).2.2.2.2.2.2.2.1]; exact rd b 12 4 (by omega))
    (fun b => by rw [(S2 b).2.2.2.2.2.2.2.1, e4]; exact rd b 16 4 (by omega))
    (fun b => by rw [(S2 b).2.2.2.2.2.2.2.1]; exact (h b).m12)
    (fun b => by rw [(S2 b).2.2.2.2.2.2.2.1, e4]; exact (h b).m16) ?_
  refine kblk_q809l hR mC (by decide) 0x5478 _ 0x1006478#64 0x10064b0#64 (by decide +kernel)
    (fun b => by rw [setR_m, setR_m, (S2 b).2.2.2.2.2.2.2.1]; exact c0 b)
    (fun n hn b => hraL 0x5478 n _ (by decide) hn (by decide) b) (by decide) (by decide) (by decide)
    (by decide) ?_
  obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b => blk mC (setR (setR (V2 b) 0#5
      (zx (BitVec.ofNat 32 (r3 b)))) 4#5 (zx (BitVec.ofNat 32 (r4 b)))) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk mC (setR (setR (V2 b) 0#5 (zx (BitVec.ofNat 32 (r3 b)))) 4#5
      (zx (BitVec.ofNat 32 (r4 b))))) 0x10064b0#64)
      = (fun b => mk (E b) (V3 b) 0x10064b0#64) from by funext b; rw [hV3]]
  have S3 : ∀ b, (V3 b).r 10#5 = BitVec.ofNat 64 (tt2 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b)
        (r1 b) (r2 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26) ∧
      (V3 b).r 11#5 = BitVec.ofNat 64 (tt3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b)
        (r1 b) (r2 b) (r3 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26) ∧
      (V3 b).r 8#5 = BitVec.ofNat 64 (dd4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b)
        (r3 b) (r4 b)) ∧
      (V3 b).r 9#5 = BitVec.ofNat 64 (tt3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b)
        (r1 b) (r2 b) (r3 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26) ∧
      (V3 b).r 13#5 = (V2 b).r 13#5 ∧ (V3 b).r 17#5 = (V2 b).r 17#5 ∧
      (V3 b).ps = (V1 b).ps ∧ (V3 b).m = (V b).m ∧ (V3 b).sp = (V b).sp ∧ (V3 b).v = (V b).v ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat ∨ j = 2#5 → (V3 b).r j = (V b).r j) := by
    intro b
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, p0, p1, p2, p3, p4⟩ := rb b
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := bnd b
    obtain ⟨t13, t17, t18, t5, t3, t15, tps, tm, tsp, tv, tof, t1r⟩ := S2 b
    have so := (S1 b).2.2.2.2.2.2
    have o : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 3#5 → j ≠ 5#5 → j ≠ 13#5 → j ≠ 15#5 → j ≠ 17#5 →
        j ≠ 18#5 → (V2 b).r j = set (set (set (set (set (set (V b).r
        15#5 (BitVec.ofNat 64 (r0 b))) 14#5 (BitVec.ofNat 64 (r1 b))) 0#5 (BitVec.ofNat 64 (5 * r3 b)))
        16#5 (BitVec.ofNat 64 (5 * r4 b))) 3#5 (BitVec.ofNat 64 (5 * r1 b))) 1#5
        (BitVec.ofNat 64 (5 * r2 b)) j := fun j h1 h3 h5 h13 h15 h17 h18 =>
      (tof j h1 h3 h5 h13 h15 h17 h18).trans (so j h13 h17)
    have o8 := o 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have o9 := o 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have o10 := o 10#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have o11 := o 11#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have o12 := o 12#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have o14 := o 14#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have o16 := o 16#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp (config := { decide := true }) only [set, if_true, if_false, (h b).h8, (h b).h9,
      (h b).h10, (h b).h11, (h b).h12] at o8 o9 o10 o11 o12 o14 o16
    have l1 : tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26 < 2 ^ 32 := by omega
    have l2 : tt2 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26 < 2 ^ 32 := by omega
    have l2' : tt2 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) < 2 ^ 64 := by omega
    have l3' : tt3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) < 2 ^ 64 := by omega
    have e2 : BitVec.ofNat 64 (dd2 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b)
          (5 * r3 b) (5 * r4 b)) + z32 (BitVec.ofNat 64 (tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b)
          (r0 b) (r1 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26))
        = BitVec.ofNat 64 (tt2 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b)
          (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)) := by
      rw [z32_ofNat _ l1, ← BitVec.ofNat_add]; rfl
    have e3 : BitVec.ofNat 64 (r0 b * a3 b) + BitVec.ofNat 64 (5 * r4 b) * BitVec.ofNat 64 (a4 b)
          + BitVec.ofNat 64 (r1 b) * BitVec.ofNat 64 (a2 b)
          + BitVec.ofNat 64 (r2 b) * BitVec.ofNat 64 (a1 b)
          + BitVec.ofNat 64 (r3 b) * BitVec.ofNat 64 (a0 b)
        = BitVec.ofNat 64 (dd3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b)
          (5 * r4 b)) := by
      simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; rfl
    have e3' : BitVec.ofNat 64 (dd3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b)
          (5 * r4 b)) + z32 (BitVec.ofNat 64 (tt2 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b)
          (r2 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26))
        = BitVec.ofNat 64 (tt3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b)
          (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)) := by
      rw [z32_ofNat _ l2, ← BitVec.ofNat_add]; rfl
    have e4' : BitVec.ofNat 64 (r0 b * a4 b) + BitVec.ofNat 64 (r1 b) * BitVec.ofNat 64 (a3 b)
          + BitVec.ofNat 64 (r2 b) * BitVec.ofNat 64 (a2 b)
          + BitVec.ofNat 64 (r3 b) * BitVec.ofNat 64 (a1 b)
          + BitVec.ofNat 64 (r4 b) * BitVec.ofNat 64 (a0 b)
        = BitVec.ofNat 64 (dd4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b)
          (r4 b)) := by
      simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]; rfl
    simp (config := { decide := true }) only [hV3, blk, mC, List.foldl_cons, List.foldl_nil,
      s_umull, s_umaddl, s_adduxtw, s_lsr, s_andi32_q809l]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, tps, tm, tsp, tv, fun j hj => ?_⟩
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, t18, t5, e2,
        ofNat_mask26]
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, t18, t5, t3, e2,
        o8, o9, o10, o11, o12, o14, o16, t1r, z32_ofNat, q1, q2, q3, q8, p0, p1, p2, p4, zr, e3,
        lsr_ofNat _ _ l2', e3', ofNat_mask26]
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, t15,
        o8, o9, o10, o11, o12, o14, o16, t1r, z32_ofNat, q1, q2, q3, q4, p0, p1, p2, p3, zr, e4']
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false, t18, t5, t3, e2,
        o8, o9, o10, o11, o12, o14, o16, t1r, z32_ofNat, q1, q2, q3, q8, p0, p1, p2, p4, zr, e3,
        lsr_ofNat _ _ l2', e3', lsr_ofNat _ _ l3']
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false]
    · simp (config := { decide := true }) only [setR_r, set, if_true, if_false]
    · have n : ∀ c : BitVec 5, c.toNat < 19 → c ≠ 2#5 → j ≠ c := fun c hc hc2 e => by
        rcases hj with hj | hj
        · rw [e] at hj; omega
        · exact hc2 (e ▸ hj)
      simp only [setR_r, set]
      simp only [if_neg (n 0#5 (by decide) (by decide)), if_neg (n 4#5 (by decide) (by decide)),
        if_neg (n 8#5 (by decide) (by decide)), if_neg (n 9#5 (by decide) (by decide)),
        if_neg (n 10#5 (by decide) (by decide)), if_neg (n 11#5 (by decide) (by decide)),
        if_neg (n 12#5 (by decide) (by decide)), if_neg (n 16#5 (by decide) (by decide)),
        if_neg (n 18#5 (by decide) (by decide))]
      rw [o j (n 1#5 (by decide) (by decide)) (n 3#5 (by decide) (by decide))
        (n 5#5 (by decide) (by decide)) (n 13#5 (by decide) (by decide))
        (n 15#5 (by decide) (by decide)) (n 17#5 (by decide) (by decide))
        (n 18#5 (by decide) (by decide))]
      simp only [set, if_neg (n 0#5 (by decide) (by decide)), if_neg (n 1#5 (by decide) (by decide)),
        if_neg (n 3#5 (by decide) (by decide)), if_neg (n 14#5 (by decide) (by decide)),
        if_neg (n 15#5 (by decide) (by decide)), if_neg (n 16#5 (by decide) (by decide))]
  have rwm : ∀ (m : Memory) (b : Bool), RwN m (at_ B 0) 56 → ∀ c n, c + n ≤ 56 → RwN m (at_ B c) n :=
    fun m b hm c n hc i hi => by
      rw [at_add_q809l]
      have := hm (c + i) (by omega)
      rwa [at_add_q809l, Nat.zero_add] at this
  have x20_3 : ∀ b, (V3 b).r 20#5 = B := fun b => by
    rw [(S3 b).2.2.2.2.2.2.2.2.2.2 20#5 (Or.inl (by decide)), (h b).x20]
  -- stp w10, w11, [x20, #44]
  obtain ⟨M1, hM1⟩ : ∃ M : Bool → Memory, M = fun b => ((V b).m.write32 (at_ B 44)
      (BitVec.ofNat 32 (tt2 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (5 * r1 b)
        (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26))).write32 (at_ B 44 + 4#64)
      (BitVec.ofNat 32 (tt3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (5 * r1 b)
        (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26)) := ⟨_, rfl⟩
  refine kstpW_q809l hR 0x10064b0#64 0x10064b4#64 0x54b0 10#5 11#5 20#5 44#64 (at_ B 44) _ _ M1
    (by decide +kernel) (fun b => by rw [(S3 b).2.2.2.2.2.2.2.1]; exact c0 b) (hra _ (by decide))
    rfl rfl rfl (fun b => by rw [x20_3]; rfl)
    (fun b => by rw [(S3 b).1, lo32_ofNat]) (fun b => by rw [(S3 b).2.1, lo32_ofNat])
    (fun b => by rw [(S3 b).2.2.2.2.2.2.2.1]; exact rwm _ b (h b).rw 44 4 (by omega))
    (fun b => by rw [(S3 b).2.2.2.2.2.2.2.1, e4]; exact rwm _ b (h b).rw 48 4 (by omega))
    (fun b => by rw [hM1, (S3 b).2.2.2.2.2.2.2.1]) ?_
  have w1 : ∀ b, RwN (M1 b) (at_ B 0) 56 ∧ Code (M1 b) := fun b => by
    rw [hM1]
    have h44 := rwm _ b (h b).rw 44 4 (by omega)
    have h48 : RwN (V b).m (at_ B 44 + 4#64) 4 := by rw [e4]; exact rwm _ b (h b).rw 48 4 (by omega)
    exact ⟨rwN_write32_q809l _ _ (rwN_write32_q809l _ _ (h b).rw),
      code_write32_q809l _ (code_write32_q809l _ (c0 b) h44) (rwN_write32_q809l _ _ h48)⟩
  refine kblk_q809l hR mD (by decide) 0x54b4 _ 0x10064b4#64 0x10064c0#64 (by decide +kernel)
    (fun b => (w1 b).2) (fun n hn b => hraL 0x54b4 n _ (by decide) hn (by decide) b) (by decide)
    (by decide) (by decide) (by decide) ?_
  obtain ⟨V4, hV4⟩ : ∃ V4 : Bool → Vw, V4 = fun b => blk mD (setM (V3 b) (M1 b)) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk mD (setM (V3 b) (M1 b))) 0x10064c0#64)
      = (fun b => mk (E b) (V4 b) 0x10064c0#64) from by funext b; rw [hV4]]
  have S4 : ∀ b, (V4 b).r 12#5 = BitVec.ofNat 64 (tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b)
        (r1 b) (r2 b) (r3 b) (r4 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26) ∧
      (V4 b).r 9#5 = BitVec.ofNat 64 (tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b)
        (r1 b) (r2 b) (r3 b) (r4 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26) ∧
      (V4 b).m = M1 b ∧ (V4 b).ps = (V3 b).ps ∧ (V4 b).sp = (V3 b).sp ∧ (V4 b).v = (V3 b).v ∧
      (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 12#5 → (V4 b).r j = (V3 b).r j) := by
    intro b
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := bnd b
    have l3 : tt3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26 < 2 ^ 32 := by omega
    have l4 : tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) < 2 ^ 64 := by omega
    have e : BitVec.ofNat 64 (dd4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b)
          (r4 b)) + z32 (BitVec.ofNat 64 (tt3 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b)
          (r2 b) (r3 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26))
        = BitVec.ofNat 64 (tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b)
          (r4 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)) := by
      rw [z32_ofNat _ l3, ← BitVec.ofNat_add]; rfl
    simp (config := { decide := true }) only [hV4, blk, mD, List.foldl_cons, List.foldl_nil,
      s_adduxtw, s_lsr, s_andi32_q809l]
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, fun j h8 h9 h12 => ?_⟩
    · simp (config := { decide := true }) only [setR_r, setM_r, set, if_true, if_false, (S3 b).2.2.1,
        (S3 b).2.2.2.1, e, ofNat_mask26]
    · simp (config := { decide := true }) only [setR_r, setM_r, set, if_true, if_false, (S3 b).2.2.1,
        (S3 b).2.2.2.1, e, lsr_ofNat _ _ l4]
    · simp only [setR_r, setM_r, set, if_neg h8, if_neg h9, if_neg h12]
  -- str w12, [x20, #52]
  obtain ⟨M2, hM2⟩ : ∃ M : Bool → Memory, M = fun b => (M1 b).write32 (at_ B 52)
      (BitVec.ofNat 32 (tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26)) := ⟨_, rfl⟩
  refine kstr_q809l hR 0x10064c0#64 0x10064c4#64 0x54c0 .W32 (.gpr 12#5) 20#5 52#64 (at_ B 52) _ (Or.inl rfl)
    (fun b => (V4 b).r 12#5) M2 (by decide +kernel) (fun b => by rw [(S4 b).2.2.1]; exact (w1 b).2)
    (hra _ (by decide)) rfl
    (fun b => by
      rw [(S4 b).2.2.2.2.2.2 20#5 (by decide) (by decide) (by decide), x20_3]; rfl)
    (fun b => rfl)
    (fun b => by rw [(S4 b).2.2.1]; exact rwm _ b (w1 b).1 52 4 (by omega))
    (fun b => by
      rw [hM2, (S4 b).2.2.1, (S4 b).1]
      show _ = Mem.write32 _ _ (lo32 (BitVec.ofNat 64 _))
      rw [lo32_ofNat]) ?_
  have w2 : ∀ b, RwN (M2 b) (at_ B 0) 56 ∧ Code (M2 b) := fun b => by
    rw [hM2]
    exact ⟨rwN_write32_q809l _ _ (w1 b).1, code_write32_q809l _ (w1 b).2 (rwm _ b (w1 b).1 52 4 (by omega))⟩
  refine kblk_q809l hR mF (by decide) 0x54c4 _ 0x10064c4#64 0x10064d0#64 (by decide +kernel)
    (fun b => (w2 b).2) (fun n hn b => hraL 0x54c4 n _ (by decide) hn (by decide) b) (by decide)
    (by decide) (by decide) (by decide) ?_
  obtain ⟨V5, hV5⟩ : ∃ V5 : Bool → Vw, V5 = fun b => blk mF (setM (V4 b) (M2 b)) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk mF (setM (V4 b) (M2 b))) 0x10064d0#64)
      = (fun b => mk (E b) (V5 b) 0x10064d0#64) from by funext b; rw [hV5]]
  have S5 : ∀ b, (V5 b).r 8#5 = BitVec.ofNat 64 (oh0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b)
        (r1 b) (r2 b) (r3 b) (r4 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)) ∧
      (V5 b).r 9#5 = BitVec.ofNat 64 (tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26) ∧
      (V5 b).m = M2 b ∧ (V5 b).ps = (V4 b).ps ∧ (V5 b).sp = (V4 b).sp ∧ (V5 b).v = (V4 b).v ∧
      (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → (V5 b).r j = (V4 b).r j) := by
    intro b
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := bnd b
    have t17 : (V4 b).r 17#5 = BitVec.ofNat 64 (tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)) := by
      rw [(S4 b).2.2.2.2.2.2 17#5 (by decide) (by decide) (by decide), (S3 b).2.2.2.2.2.1,
        (S2 b).2.1]
    have t13 : (V4 b).r 13#5 = BitVec.ofNat 64 (dd0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26) := by
      rw [(S4 b).2.2.2.2.2.2 13#5 (by decide) (by decide) (by decide), (S3 b).2.2.2.2.1, (S2 b).1]
    have e : zx (lo32 (zx (lo32 (BitVec.ofNat 64 (tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b)
            (r1 b) (r2 b) (r3 b) (r4 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26))
          + lo32 (BitVec.ofNat 64 (tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b)
            (r3 b) (r4 b) (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26)) <<< (2 % 32)))
          + lo32 (BitVec.ofNat 64 (dd0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (5 * r1 b)
            (5 * r2 b) (5 * r3 b) (5 * r4 b) % 2 ^ 26)) <<< (0 % 32))
        = BitVec.ofNat 64 (oh0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
          (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)) := by
      have h5 : tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
          (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26 < 2 ^ 32 := by omega
      have h6 : oh0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
          (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) < 2 ^ 32 := by omega
      have oh : oh0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
          (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)
          = 5 * (tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
            (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26)
            + dd0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (5 * r1 b) (5 * r2 b) (5 * r3 b)
              (5 * r4 b) % 2 ^ 26 := rfl
      apply BitVec.eq_of_toNat_eq
      simp only [toNat_zx, toNat_lo32, lo32_zx_q809l, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, Nat.mul_one]
      rw [oh] at h6 ⊢
      generalize tt4 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
          (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b) / 2 ^ 26 = x at h5 h6 ⊢
      generalize dd0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (5 * r1 b) (5 * r2 b) (5 * r3 b)
          (5 * r4 b) = y at h6 ⊢
      omega
    simp (config := { decide := true }) only [hV5, blk, mF, List.foldl_cons, List.foldl_nil,
      s_add32_q809l, s_andi32_q809l]
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, fun j h8 h9 => ?_⟩
    · simp (config := { decide := true }) only [setR_r, setM_r, set, if_true, if_false, (S4 b).2.1,
        t13, e]
    · simp (config := { decide := true }) only [setR_r, setM_r, set, if_true, if_false, t17,
        ofNat_mask26]
    · simp only [setR_r, setM_r, set, if_neg h8, if_neg h9]
  -- stp w8, w9, [x20, #36]
  obtain ⟨M3, hM3⟩ : ∃ M : Bool → Memory, M = fun b => ((M2 b).write32 (at_ B 36)
      (BitVec.ofNat 32 (oh0 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (r2 b) (r3 b) (r4 b)
        (5 * r1 b) (5 * r2 b) (5 * r3 b) (5 * r4 b)))).write32 (at_ B 36 + 4#64)
      (BitVec.ofNat 32 (tt1 (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) (r0 b) (r1 b) (5 * r1 b) (5 * r2 b)
        (5 * r3 b) (5 * r4 b) % 2 ^ 26)) := ⟨_, rfl⟩
  have o5 : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 9#5 → j ≠ 12#5 → (V5 b).r j = (V3 b).r j :=
    fun b j h8 h9 h12 => ((S5 b).2.2.2.2.2.2 j h8 h9).trans ((S4 b).2.2.2.2.2.2 j h8 h9 h12)
  refine kstpW_q809l hR 0x10064d0#64 0x10064d4#64 0x54d0 8#5 9#5 20#5 36#64 (at_ B 36) _ _ M3
    (by decide +kernel) (fun b => by rw [(S5 b).2.2.1]; exact (w2 b).2) (hra _ (by decide))
    rfl rfl rfl
    (fun b => by rw [o5 b 20#5 (by decide) (by decide) (by decide), x20_3]; rfl)
    (fun b => by rw [(S5 b).1, lo32_ofNat]) (fun b => by rw [(S5 b).2.1, lo32_ofNat])
    (fun b => by rw [(S5 b).2.2.1]; exact rwm _ b (w2 b).1 36 4 (by omega))
    (fun b => by rw [(S5 b).2.2.1, e4]; exact rwm _ b (w2 b).1 40 4 (by omega))
    (fun b => by rw [hM3, (S5 b).2.2.1]) ?_
  refine cont (fun b => setM (V5 b) (M3 b)) (fun b => ?_)
  refine ⟨(S5 b).1, (S5 b).2.1, ?_, ?_, ?_, fun j hj => ?_, ?_, ?_, ?_, ?_⟩
  · rw [setM_r, o5 b 10#5 (by decide) (by decide) (by decide), (S3 b).1]
  · rw [setM_r, o5 b 11#5 (by decide) (by decide) (by decide), (S3 b).2.1]
  · rw [setM_r, (S5 b).2.2.2.2.2.2 12#5 (by decide) (by decide), (S4 b).1]
  · have n : ∀ c : BitVec 5, c.toNat < 19 → c ≠ 2#5 → j ≠ c := fun c hc hc2 e => by
      rcases hj with hj | hj
      · rw [e] at hj; omega
      · exact hc2 (e ▸ hj)
    rw [setM_r, o5 b j (n _ (by decide) (by decide)) (n _ (by decide) (by decide))
      (n _ (by decide) (by decide))]
    exact (S3 b).2.2.2.2.2.2.2.2.2.2 j hj
  · rw [setM_sp, (S5 b).2.2.2.2.1, (S4 b).2.2.2.2.1, (S3 b).2.2.2.2.2.2.2.2.1]
  · rw [setM_v, (S5 b).2.2.2.2.2.1, (S4 b).2.2.2.2.2.1, (S3 b).2.2.2.2.2.2.2.2.2.1]
  · show (V5 b).ps = _
    rw [(S5 b).2.2.2.1, (S4 b).2.2.2.1, (S3 b).2.2.2.2.2.2.1, (S1 b).2.2.1]
  · rw [setM_m, hM3, hM2, hM1]
    unfold putH
    simp only [e4]

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.mulSeg_q809l_oai := @Q772.Poly.mulSeg_q809l_oai
