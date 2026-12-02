-- Prove2me | solution 1 for AesGcmAllKenc256.head_aes_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:56:01.685413+00:00
-- url     : https://prove2.me/submissions/d1675470-5b93-43c4-aa4a-7554da7bfd5c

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

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllFw_Int
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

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

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmAllKenc256.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmAllKenc256

namespace T

open Arm64 AesGcmAllFw

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl, rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f,
    hs.trans h.sp⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmAllFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmAllFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl rfl

/-- An integer instruction that writes one register and moves `pc`. -/
theorem agree_int {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0)
    (e : s' = (s.writeReg64 (.gpr n) x).advancePC) : Agree s0 s' (σ.setX n a) := by
  subst e
  exact agree_same (agree_writeX h n hn a x hx) rfl rfl rfl rfl rfl

theorem eff_int (i : Instr) (s : State) (hi : isMem i = false) : eff i s = execInstWithSvc id i s := by
  cases i <;> first | rfl | (simp [isMem] at hi)

theorem eff_mk (i : Instr) (s : State) (hi : isMem i = false) :
    eff i s = execInstWithSvc id i (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
  rw [AesGcmAllFw.mkS_self, eff_int i s hi]

theorem mk_int (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    mkS s (s.pc + 4#64) (upd s.regs.regs n x) s.sp s.pstate s.mem s.vregs.regs =
      (s.writeReg64 (.gpr n) x).advancePC := by
  rw [writeGpr s n hn]; rfl

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstep at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  -- BULLETS
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 24#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 8#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d
    have e : eff (.simdInsDup true true 8#5 8#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (getSimdLane (s.vregs.regs n) 64 1))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i n d
    have e : eff (.simdInsDup true true 24#5 0#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (getSimdLane (s.vregs.regs n) 64 0))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]
  · rename_i t n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl rfl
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
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine agree_same (agree_write h t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i _ n t hn
    have h0 : Agree s0 (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs t)))
        { σ with m := .w128 σ.m (σ.x n) (σ.v t) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + (s.regs.regs k >>> 3)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (0#64 - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
      AesGcmAllFw.awc_sub, hd, hk]
  · rename_i n imm hn
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_imm n hn]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~(imm.zeroExtend 64)) true).2
    rw [← h.x]; rfl
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d imm hd
    refine agree_int h d hd _ (s.sp + imm.zeroExtend 64) (by simp only [A.den, h.sp]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_gpr_sp d hd]; exact mk_int s d hd _
  · rename_i d n mask hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& mask) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_and_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs k) (by simp only [← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_mov d k hd hk]; exact mk_int s d hd _
  · rename_i d hd
    refine agree_int h d hd _ (~~~(0#64)) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
      shift64, hd]
  · rename_i d imm k hd
    refine agree_int h d hd _ ((imm.zeroExtend 64) <<< k) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execMoveWide, State.writeReg, hd]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> ((s.regs.regs k).toNat % 64))
      (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64, hd, hn, hk]
  · rename_i d n k c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else s.regs.regs k)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    exact AesGcmAllFw.ex_csel c d n k hd hn hk
  · rename_i d n c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else 0#64)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    by_cases hc : ConditionHolds c s.pstate = true <;>
      simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hc]

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end T
end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_HeadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Head`
(function offsets 0x2c to 0x424) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.HeadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

theorem sym_ok : (T.run iHead T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iHead s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iHead T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000c0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.q .init (.reg 16#5))))))))))))))))))))))))))))) := by decide +kernel
theorem out_v0 (s : State) : (runI iHead s).vregs.regs 0#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000c0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (Memory.read128 s.mem (s.regs.regs 16#5)))))))))))))))) := by
  rw [(agree s).v, sym_v0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v1 : sym.v 1#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000c0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))))))))))) := by decide +kernel
theorem out_v1 (s : State) : (runI iHead s).vregs.regs 1#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000c0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))))))) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v2 : sym.v 2#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000c0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))))))))))) := by decide +kernel
theorem out_v2 (s : State) : (runI iHead s).vregs.regs 2#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000c0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))))))) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000c0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))))))))))) := by decide +kernel
theorem out_v3 (s : State) : (runI iHead s).vregs.regs 3#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000c0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))))))) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000c0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))))))))))) := by decide +kernel
theorem out_v4 (s : State) : (runI iHead s).vregs.regs 4#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000c0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))))))) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000c0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.add4s (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))))))))))) := by decide +kernel
theorem out_v5 (s : State) : (runI iHead s).vregs.regs 5#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000c0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (add4s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))))))) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000c0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))))))))))) := by decide +kernel
theorem out_v6 (s : State) : (runI iHead s).vregs.regs 6#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000c0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (add4s (add4s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))))))) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000c0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000c0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x00000000000000a0#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))))))))))) := by decide +kernel
theorem out_v7 (s : State) : (runI iHead s).vregs.regs 7#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000c0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000c0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x00000000000000a0#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (add4s (add4s (add4s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))))))) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmAllKenc256.HeadSeg
end

section
-- module Solutions.AesGcmKencD256.AllKenc_KdecCtr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmAllKencMath

open AesGcmDebian Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

theorem rev32q_rev32q (v : BitVec 128) : rev32q (rev32q v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rev32q, bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmAllKencMath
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

theorem lane_rev (w : BitVec 32) :
    ((w &&& 255#32) <<< 24 ||| (w >>> 8 &&& 255#32) <<< 16 ||| (w >>> 16 &&& 255#32) <<< 8 |||
      w >>> 24 &&& 255#32) = AesGcmAllKencMath.bswap32 w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [AesGcmAllKencMath.bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

theorem rev32s_eq (v : BitVec 128) : rev32s v = AesGcmAllKencMath.rev32q v := by
  simp [rev32s, List.range']
  simp only [lane_rev]
  rfl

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

/-! ## The cipher -/

/-! ## The table -/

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

theorem fr_addTop_zero (w : BitVec 128) : AesGcmAllKencMath.addTop 0#32 w = w := by
  unfold AesGcmAllKencMath.addTop
  rw [BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 96
  · simp [h, hi']
  · simp [h, hi']
    rw [show 96 + (i - 96) = i by omega]
    simp [show i - 96 < 32 by omega]
    exact BitVec.getLsbD_eq_getElem (by omega)

theorem fr_rawCtr_zero (c0 : BitVec 128) : rawCtr c0 0 = rev32s c0 := by
  rw [rawCtr, rev32s_eq]; exact fr_addTop_zero _

theorem fr_ctrBlk_zero (c0 : BitVec 128) : ctrBlk c0 0 = c0 := by
  rw [ctrBlk, fr_rawCtr_zero, rev32s_eq, rev32s_eq, AesGcmAllKencMath.rev32q_rev32q]

/-! ## `Head` -/

open HeadSeg in
theorem head_ks (s : State) :
    let s' := runI iHead s
    s'.vregs.regs 0#5 = aese (rk s 13) (wst (rk s) (s.mem.read128 (s.regs.regs 16#5)) 13) ∧
    s'.vregs.regs 1#5 = aese (rk s 13) (wst (rk s) (hcb s 1) 13) ∧
    s'.vregs.regs 2#5 = aese (rk s 13) (wst (rk s) (hcb s 2) 13) ∧
    s'.vregs.regs 3#5 = aese (rk s 13) (wst (rk s) (hcb s 3) 13) ∧
    s'.vregs.regs 4#5 = aese (rk s 13) (wst (rk s) (hcb s 4) 13) ∧
    s'.vregs.regs 5#5 = aese (rk s 13) (wst (rk s) (hcb s 5) 13) ∧
    s'.vregs.regs 6#5 = aese (rk s 13) (wst (rk s) (hcb s 6) 13) ∧
    s'.vregs.regs 7#5 = aese (rk s 13) (wst (rk s) (hcb s 7) 13) := by
  intro s'
  simp only [s', out_v0, out_v1, out_v2, out_v3, out_v4, out_v5, out_v6, out_v7]
  simp (config := { decide := true }) only [hcb, hcN, fr_hone, rk, wst,
    BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul, BitVec.add_zero,
    and_self]

/-! ## `Load` -/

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

/-- The keystream of `Head`: `v_j ^^^ K14` is AES of counter block `j`. -/
theorem head_aes_e256_oai (s : State) (hc0 : g.c0 = s.mem.read128 (s.regs.regs 16#5)) :
    (∀ n, hcN s n = rawCtr g.c0 n) ∧
    ∀ j, j < 8 → (runI iHead s).vregs.regs (BitVec.ofNat 5 j) ^^^ rk s 14 =
      aes14 (rk s) (ctrBlk g.c0 j) := by
  have hN : ∀ n, hcN s n = rawCtr g.c0 n := by
    intro n
    induction n with
    | zero => rw [fr_rawCtr_zero, hc0]; rfl
    | succ n ih =>
      show add4s (hcN s n) fr_hone = _
      rw [ih, fr_hone_eq, add4s_rawCtr]
  refine ⟨hN, fun j hj => ?_⟩
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := head_ks s
  have hb : ∀ n, hcb s n = ctrBlk g.c0 n := fun n => by rw [hcb, hN]; rfl
  show _ = aese _ _ ^^^ _
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  · rw [show BitVec.ofNat 5 0 = 0#5 from rfl, k0, fr_ctrBlk_zero, hc0]
  · rw [show BitVec.ofNat 5 1 = 1#5 from rfl, k1, hb]
  · rw [show BitVec.ofNat 5 2 = 2#5 from rfl, k2, hb]
  · rw [show BitVec.ofNat 5 3 = 3#5 from rfl, k3, hb]
  · rw [show BitVec.ofNat 5 4 = 4#5 from rfl, k4, hb]
  · rw [show BitVec.ofNat 5 5 = 5#5 from rfl, k5, hb]
  · rw [show BitVec.ofNat 5 6 = 6#5 from rfl, k6, hb]
  · rw [show BitVec.ofNat 5 7 = 7#5 from rfl, k7, hb]


end

end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.head_aes_e256_oai := @AesGcmAllKenc256.head_aes_e256_oai
