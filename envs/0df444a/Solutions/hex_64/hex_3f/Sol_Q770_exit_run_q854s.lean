-- Prove2me | solution 1 for Q770.exit_run_q854s
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T19:02:58.439145+00:00
-- url     : https://prove2.me/submissions/44f4216f-78dd-4ef2-a4cf-e2b3b51c99c4

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_b5.hex_43.Def_Q854S001
import Definitions.hex_cb.hex_8d.Def_Q854S002
import Definitions.hex_0c.hex_fb.Def_Q854S003
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_64.hex_49.Thm_Arm64Ct_perm_write8
import Theorems.hex_e7.hex_5c.Thm_Arm64Ct_read64_congr
import Theorems.hex_98.hex_8d.Thm_Arm64Ct_read64_write64_same
import Theorems.hex_cc.hex_ae.Thm_Arm64Ct_read8_write8
import Theorems.hex_6b.hex_db.Thm_Q770_i_addi_q854s
import Theorems.hex_d4.hex_5f.Thm_Q770_i_adr_q854s
import Theorems.hex_76.hex_19.Thm_Q770_i_b_q854s
import Theorems.hex_38.hex_7a.Thm_Q770_i_bcond_q854s
import Theorems.hex_28.hex_b9.Thm_Q770_i_bl_q854s
import Theorems.hex_80.hex_a5.Thm_Q770_i_cbz_f_q854s
import Theorems.hex_43.hex_71.Thm_Q770_i_cbz_q854s
import Theorems.hex_fa.hex_22.Thm_Q770_i_cmp_q854s
import Theorems.hex_07.hex_ca.Thm_Q770_i_ldp_post_q854s
import Theorems.hex_4a.hex_11.Thm_Q770_i_ldp_q854s
import Theorems.hex_3b.hex_ca.Thm_Q770_i_ldr32_q854s
import Theorems.hex_e8.hex_5c.Thm_Q770_i_ldr_q854s
import Theorems.hex_d5.hex_c1.Thm_Q770_i_ldrb_q854s
import Theorems.hex_9e.hex_7a.Thm_Q770_i_logimm_q854s
import Theorems.hex_20.hex_b4.Thm_Q770_i_mov32_q854s
import Theorems.hex_0c.hex_35.Thm_Q770_i_mov_q854s
import Theorems.hex_82.hex_78.Thm_Q770_i_movsp_q854s
import Theorems.hex_e9.hex_96.Thm_Q770_i_movz_q854s
import Theorems.hex_31.hex_c2.Thm_Q770_i_nop_q854s
import Theorems.hex_3a.hex_f1.Thm_Q770_i_ret_q854s
import Theorems.hex_a6.hex_6c.Thm_Q770_i_sbfm_q854s
import Theorems.hex_83.hex_10.Thm_Q770_i_stp_pre_q854s
import Theorems.hex_9e.hex_5f.Thm_Q770_i_stp_q854s
import Theorems.hex_4e.hex_41.Thm_Q770_i_str_q854s
import Theorems.hex_76.hex_e0.Thm_Q770_i_tbz_f_q854s

section
-- module Solutions.Q854S.Q770.Common
/-!
# Shared lemmas for M3 and M5 (q770): determinism, runs, instruction fetch
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Instruction fetch from `ImageLoaded` -/

theorem toNat_add_ofNat (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-- Fetch from a memory holding the code: `a = 0x1001000 + o`. -/
theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) :=
  Arm64Ct.fetch_of_codeAt prog hc a o (by rw [ha, BitVec.ofNat_add]) ho h4 (by decide) (by decide)

end Q770
end

section
-- module Solutions.Q854S.Q770.SysStep
/-!
# Symbolic execution lemmas for the system-call and exit paths (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory -/

theorem read8_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b :=
  Arm64Ct.read8_write8 m a b v

theorem perm_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm b = m.perm b :=
  Arm64Ct.perm_write8 m a b v

theorem vmMeta_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) (h : m.metaReadable a = true) :
    (m.write8 a v).vmMeta b = m.vmMeta b := by
  unfold Mem.write8 Mem.vmMeta
  by_cases hb : b = a
  · subst hb
    simp only [if_true]
    unfold Mem.metaReadable at h
    cases hc : m.cells b with
    | none => rfl
    | some x =>
      obtain ⟨y, z⟩ := x
      cases y with
      | none => rfl
      | some pv =>
        obtain ⟨p, ⟨lf, an⟩⟩ := pv
        rw [hc] at h
        have : lf = false := by
          cases lf
          · rfl
          · exact absurd h (by simp [VmMeta.readable])
        subst this
        rfl
  · simp [hb]

theorem metaReadable_eq (m m' : Memory) (a : BitVec 64) (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h
  unfold Mem.metaReadable
  revert h
  rcases m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
  rcases m.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;> intro h <;>
  first
    | rfl
    | (cases h; rfl)
    | exact absurd h (by simp)

theorem Inv.refl (F : BitVec 64 → Prop) (m : Memory) : Inv F m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Inv.write8 {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (v : BitVec 8) (ha : F a) :
    Inv F m₀ (m.write8 a v) := by
  have hr : m.metaReadable a = true := by
    rw [metaReadable_eq m₀ m a (h.2.1 a)]; exact (hF a ha).2
  refine ⟨fun b => ?_, fun b => ?_, fun b hb => ?_⟩
  · rw [perm_write8]; exact h.1 b
  · rw [vmMeta_write8 _ _ _ _ hr]; exact h.2.1 b
  · rw [read8_write8, if_neg (fun e => hb (by rw [e]; exact ha))]; exact h.2.2 b hb

theorem Inv.write64 {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (v : BitVec 64)
    (ha : ∀ i, i < 8 → F (a + BitVec.ofNat 64 i)) :
    Inv F m₀ (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((h.write8 hF _ _ (ha 0 (by omega))).write8 hF _ _ (ha 1 (by omega))).write8 hF _ _
    (ha 2 (by omega))).write8 hF _ _ (ha 3 (by omega))).write8 hF _ _ (ha 4 (by omega))).write8 hF _ _
    (ha 5 (by omega))).write8 hF _ _ (ha 6 (by omega))).write8 hF _ _ (ha 7 (by omega)))

theorem add_one_ofNat (a : BitVec 64) (j : Nat) :
    a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (1#64)]

theorem allPerm_of (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → p (m.perm (a + BitVec.ofNat 64 i)) = true) : m.allPerm p a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allPerm
    have h0 := h 0 (by omega)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by omega))]
    rfl

theorem allMeta_of (m : Memory) (a : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → m.metaReadable (a + BitVec.ofNat 64 i) = true) :
    m.allMetaReadable a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allMetaReadable
    have h0 := h 0 (by omega)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by omega))]
    rfl

theorem Inv.canWrite {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m) (a : BitVec 64)
    (n : Nat) (ha : ∀ i, i < n → IsRw m₀ (a + BitVec.ofNat 64 i)) : m.canWrite a n = true := by
  refine allPerm_of _ _ _ _ (fun i hi => ?_)
  rw [h.1, (ha i hi).1]; rfl

theorem Inv.canRead {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m) (a : BitVec 64)
    (n : Nat) (ha : ∀ i, i < n → IsReadable m₀ (a + BitVec.ofNat 64 i)) : m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_of _ _ _ _ (fun i hi => ?_), allMeta_of _ _ _ (fun i hi => ?_)]
  · rfl
  · rw [metaReadable_eq m₀ m _ (h.2.1 _)]; exact (ha i hi).2
  · obtain ⟨⟨p, hp, hr⟩, _⟩ := ha i hi
    rw [h.1, hp]; exact hr

theorem IsRw.readable {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨Perm.rw, h.1, rfl⟩, h.2⟩

theorem Inv.code {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (hc : Code m₀) : Code m := by
  intro i hi
  have c := hc i hi
  refine ⟨by rw [h.1]; exact c.1, ?_⟩
  rw [h.2.2 _ (fun f => ?_)]
  · exact c.2
  · have := (hF _ f).1
    rw [c.1] at this
    exact absurd this (by decide)

/-! ## 64-bit loads after stores -/

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v :=
  Arm64Ct.read64_write64_same m a v

theorem read8_write64_other (m : Memory) (b w x : BitVec 64)
    (h : ∀ j, j < 8 → x ≠ b + BitVec.ofNat 64 j) : (m.write64 b w).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (h 7 (by omega)), if_neg (h 6 (by omega)), if_neg (h 5 (by omega)),
    if_neg (h 4 (by omega)), if_neg (h 3 (by omega)), if_neg (h 2 (by omega)),
    if_neg (h 1 (by omega)), if_neg (h 0 (by omega))]

theorem read64_congr (m m' : Memory) (a : BitVec 64)
    (h : ∀ i, i < 8 → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    m'.read64 a = m.read64 a :=
  Arm64Ct.read64_congr (P := fun y => ∃ i, i < 8 ∧ y = a + BitVec.ofNat 64 i)
    (fun _ ⟨i, hi, e⟩ => e ▸ h i hi) a (fun i hi => ⟨i, hi, rfl⟩)

theorem read64_write64_disj (m : Memory) (a b w : BitVec 64)
    (h : ∀ i, i < 8 → ∀ j, j < 8 → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.write64 b w).read64 a = m.read64 a :=
  read64_congr _ _ _ (fun i hi => read8_write64_other _ _ _ _ (h i hi))

/-- Distinct 8-byte slots at offsets `p`, `q` from `sp` (offsets as 64-bit words). -/
theorem slot_ne (sp p q : BitVec 64)
    (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) :
    ∀ i, i < 8 → ∀ j, j < 8 → sp + p + BitVec.ofNat 64 i ≠ sp + q + BitVec.ofNat 64 j := by
  intro i hi j hj e
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_inj] at e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

/-! ## States -/

variable (k : State → State) (e : State)

/-- Stack pointers below the entry one. -/
theorem nb_sub (sp0 c : BitVec 64) (n : Nat) (hlo : n ≤ sp0.toNat) (hc : 2 ^ 64 - n ≤ c.toNat) :
    (sp0 + c).toNat ≤ sp0.toNat := by
  rw [BitVec.toNat_add]
  have := c.isLt
  omega

variable {k e}

/-- The supervisor call. -/
theorem go_svc {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64} {ps : PState}
    {m : Memory} {s' t : State} {tr eff : List Effect} (he : Entry e) (hk : KernelOk k) (o : Nat)
    (hc : Code m) (hpc : pc = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.system false 0#16))
    (hsys : ∀ x, Syscall.standard (mk e r sp pc ps m) x → x = t)
    (heff : linuxSvcEffects (mk e r sp pc ps m) (wrapSvcState (mk e r sp pc ps m) t) = eff)
    (hrest : Run k e (wrapSvcState (mk e r sp pc ps m) t) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: eff ++ tr) := by
  have hf : (kernelProgram k).fetchMem m pc = some (.system false 0#16) := by
    rw [fetch _ hc pc o hpc ho.1 ho.2.1, hdec]
  have hstop : ¬ NStop e (mk e r sp pc ps m) := by
    rintro ((⟨_, h, _⟩ | ⟨c, h⟩ | ⟨c, h⟩) | h | h)
    · have h' : pc = e.regs.read 30 := h
      have := he.ret
      rw [← h', hpc, BitVec.toNat_ofNat] at this
      omega
    · have h' : e.status = .Exited c := h
      rw [he.run] at h'; cases h'
    · have h' : e.status = .Signaled c := h
      rw [he.run] at h'; cases h'
    · exact absurd h (Nat.not_lt.2 hspn.le)
    · have h' : InMain pc := h
      unfold InMain at h'
      rw [hpc, BitVec.toNat_ofNat] at h'
      omega
  have hstep : Step (kernelProgram k) (mk e r sp pc ps m) (wrapSvcState (mk e r sp pc ps m) t) := by
    refine Step.exec_svc (prog := kernelProgram k) (s := mk e r sp pc ps m) he.run hf
      ⟨k (mk e r sp pc ps m), rfl, ?_⟩
    rw [hsys _ (hk.1 _)]
  have := RunTo.step (stop := NStop e) hstop hstep hrest
  have eq : stepEffects (kernelProgram k) (mk e r sp pc ps m) (wrapSvcState (mk e r sp pc ps m) t)
      = .pc pc :: eff := by
    unfold stepEffects
    have hf' : (kernelProgram k).fetchMem (mk e r sp pc ps m).mem (mk e r sp pc ps m).pc
        = some (.system false 0#16) := hf
    have hd : (mk e r sp pc ps m).dit = true := he.dit
    rw [hf', ← heff]
    simp only [instEffects, hd, isDitCovered, instEffectsBase, Bool.and_self, if_true]
    rfl
  rw [eq] at this
  exact this

/-! ## Instruction forms -/

section Forms

variable {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64} {ps : PState} {m : Memory}

theorem spal (h : sp.toNat % 16 = 0) : (mk e r sp pc ps m).spAligned = true := by
  have : sp &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    show sp.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  unfold CpuState.spAligned
  simpa [mk] using this

theorem rd_sp : (mk e r sp pc ps m).readReg64 .sp = sp := rfl

variable {s' : State} {tr : List Effect}

theorem add_eval (x y : BitVec 64) : evalAddSub .W64 .ADD x y none = (x + y, none) := by
  unfold evalAddSub AddWithCarry64
  refine Prod.ext ?_ rfl
  show BitVec.truncate 64 (0#65 + (y.zeroExtend 65 + x.zeroExtend 65)) = x + y
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

/-! Loads and stores -/

theorem al_sp (h : sp.toNat % 16 = 0) (a : AddrMode) (ha : a.baseReg = .sp) :
    checkAddrSPAligned (mk e r sp pc ps m) a = true := by
  unfold checkAddrSPAligned
  rw [ha]
  exact spal h

theorem al_gpr (a : AddrMode) (n : BitVec 5) (ha : a.baseReg = .gpr n) :
    checkAddrSPAligned (mk e r sp pc ps m) a = true := by
  unfold checkAddrSPAligned
  rw [ha]
  rfl

end Forms

end Q770
end

section
-- module Solutions.Q854S.Q770.IoOk
/-!
# M3: musl's `read` and `write` on the driver binary (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

/-! ## Helpers -/

theorem sysStk (sp0 lo c : BitVec 64) (hlo : lo.toNat + 256 ≤ sp0.toNat)
    (h1 : 2 ^ 64 - 256 ≤ c.toNat) (h2 : c.toNat + 8 ≤ 2 ^ 64) :
    ∀ i, i < 8 → stackBelow lo sp0 (sp0 + c + BitVec.ofNat 64 i) := by
  intro i hi
  have := sp0.isLt
  unfold stackBelow
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem al16 (sp0 c : BitVec 64) (h : sp0.toNat % 16 = 0) (hc : c.toNat % 16 = 0) :
    (sp0 + c).toNat % 16 = 0 := by
  rw [BitVec.toNat_add]; omega

/-! ## The kernel's `read` and `write` -/

theorem wrap_eq (S t : State) (htp : t.tpidrEl0 = S.tpidrEl0)
    (h : ∀ a, (S.mem.perm a).frozen = true → t.mem.cells a = S.mem.cells a) :
    wrapSvcState S t = t := by
  unfold wrapSvcState
  have e : (⟨fun a => if (S.mem.perm a).frozen = true then S.mem.cells a else t.mem.cells a⟩ : Memory)
      = t.mem := by
    refine Mem.ext (funext fun a => ?_)
    show (if (S.mem.perm a).frozen = true then S.mem.cells a else t.mem.cells a) = t.mem.cells a
    by_cases hf : (S.mem.perm a).frozen = true
    · rw [if_pos hf, h a hf]
    · rw [if_neg hf]
  rw [e, ← htp]

/-! ## The supervisor-call steps -/

variable {k : State → State} {e : State} {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64}
  {ps : PState} {m : Memory} {s' : State} {tr : List Effect}

/-! ## The two paths

For both, the run is computed for any entry state with the given public values; the effect trace
is an explicit function of those values and the system call's effects. -/

theorem upd_ne' (r : BitVec 5 → BitVec 64) (i j : BitVec 5) (v : BitVec 64) (h : i ≠ j) :
    upd r j v i = r i := if_neg h

/-! ## The contracts -/

end Q770
end

section
-- module Solutions.Q854S.Q770.ExitOk
/-!
# M5: `exit` on the driver binary (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

/-! ## More instruction forms -/

/-! ## Flags, extensions and little-endian reads -/

theorem sub_self_z (x : BitVec 64) : (AddWithCarry64 x (~~~ x) true).2.z = true := by
  show ((1#65 + ((~~~x).zeroExtend 65 + x.zeroExtend 65)).truncate 64 == 0#64) = true
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not]
  omega

theorem ls_eq (x : BitVec 64) : ConditionHolds .LS (AddWithCarry64 x (~~~ x) true).2 = true := by
  unfold ConditionHolds
  simp only [sub_self_z, Bool.not_true, Bool.and_false, Bool.not_false]

theorem eq_eq (x : BitVec 64) : ConditionHolds .EQ (AddWithCarry64 x (~~~ x) true).2 = true :=
  sub_self_z x

theorem sxt_word (d x : BitVec 64) :
    evalBitfield .W64 .SBFM d x 0 31 = (x.setWidth 32).signExtend 64 := by
  have e : evalBitfield .W64 .SBFM d x 0 31 =
      ((x >>> (0 : Nat)) &&& 0xffffffff#64) |||
        ((if x.getLsbD 31 then 0xffffffffffffffff#64 else 0#64) &&& ~~~ 0xffffffff#64) := rfl
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have m : (0xffffffff#64).getLsbD i = decide (i < 32) := by
    rw [show (0xffffffff#64) = (BitVec.allOnes 32).setWidth 64 by decide,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    simp [hi]
  have a : (0xffffffffffffffff#64).getLsbD i = true := by
    rw [show (0xffffffffffffffff#64) = BitVec.allOnes 64 by decide, BitVec.getLsbD_allOnes]
    simp [hi]
  rw [BitVec.getLsbD_signExtend]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.ushiftRight_zero, m,
    BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, hi]
  · cases hx : x.getLsbD 31 <;> simp [h, hi, a]

theorem toNat_append_mul {a b : Nat} (x : BitVec a) (y : BitVec b) :
    (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem readLe_8 (m : Memory) (a : BitVec 64) : readLe m a 8 = (m.read64 a).toNat := by
  unfold readLe readLe readLe readLe readLe readLe readLe readLe readLe Mem.read64
  simp only [toNat_append_mul, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

theorem readLe_4 (m : Memory) (a : BitVec 64) : readLe m a 4 = (m.read32 a).toNat := by
  unfold readLe readLe readLe readLe readLe Mem.read32
  simp only [toNat_append_mul, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

/-- A load of a slot that a later store at another offset from `sp` does not touch. -/
theorem rd_off (m : Memory) (sp p q w : BitVec 64)
    (h : (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) ∧ p.toNat + 8 ≤ 2 ^ 64 ∧
      q.toNat + 8 ≤ 2 ^ 64) : (m.write64 (sp + q) w).read64 (sp + p) = m.read64 (sp + p) :=
  read64_write64_disj _ _ _ _ (slot_ne _ _ _ h.1 h.2.1 h.2.2)

theorem wrap_status (S : State) (c : ExecStatus) :
    wrapSvcState S (S.setStatus c) = S.setStatus c :=
  wrap_eq _ _ rfl (fun _ _ => rfl)

/-! ## The path -/

theorem others20_refl (r0 : BitVec 5 → BitVec 64) : Others20 r0 r0 := fun _ _ _ _ _ _ => rfl

theorem others20_upd (rf r0 : BitVec 5 → BitVec 64) (j : BitVec 5) (v : BitVec 64)
    (hj : j.toNat < 19 ∨ j = 19 ∨ j = 29 ∨ j = 30 ∨ j = 20) (h : Others20 rf r0) :
    Others20 (upd rf j v) r0 := by
  intro i hi a b c d
  rw [upd_ne' _ _ _ _ (fun e => ?_)]
  · exact h i hi a b c d
  · subst e
    rcases hj with hj | hj | hj | hj | hj
    · omega
    · exact a hj
    · exact b hj
    · exact c hj
    · exact d hj

theorem exit_run_q854s_oai (k : State → State) (hk : KernelOk k) (e : State) (lo : BitVec 64)
    (he : Entry e) (hpc : e.pc = exitAddr) (hcode : Code e.mem) (hsp0 : e.sp.toNat % 16 = 0)
    (hroom : lo.toNat + 1024 ≤ e.sp.toNat) (hview : ExitView e)
    (hstack : ∀ a, stackBelow lo e.sp a → IsRw e.mem a ∧ ¬ ExitBytes a)
    (code : BitVec 64) (hcodev : code = ((e.regs.read 0).setWidth 32).signExtend 64) :
    ∃ s' rf ps' m', Run k e e s' (exitTrace e.sp code) ∧
      s' = (mk e rf (e.sp + 0xffffffffffffffe0#64) 0x100b1e8#64
        ps' m').setStatus (.Exited code) ∧
      (∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 19 → i ≠ 29 → i ≠ 30 → rf i = e.regs.read i) ∧
      rf 19 = ((e.regs.read 0).setWidth 32).setWidth 64 ∧
      rf 29 = e.sp + 0xffffffffffffffe0#64 ∧ rf 30 = 0x100b1dc#64 ∧
      Inv (stackBelow lo e.sp) e.mem m' := by
  obtain ⟨vrd, _, vfini, vofl, _, vneed, vin, vout, verr, vlock, vpos, vw⟩ := hview
  generalize hS : e.sp = sp0 at *
  have nb0 : SpLe e sp0 := ⟨by rw [hS]; exact Nat.le_refl _⟩
  have nb8 : SpLe e (sp0 + 0xfffffffffffffff8#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 1024 (by omega) (by decide)⟩
  have nb16 : SpLe e (sp0 + 0xfffffffffffffff0#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 1024 (by omega) (by decide)⟩
  have nb24 : SpLe e (sp0 + 0xffffffffffffffe8#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 1024 (by omega) (by decide)⟩
  have nb32 : SpLe e (sp0 + 0xffffffffffffffe0#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 1024 (by omega) (by decide)⟩
  have nb40 : SpLe e (sp0 + 0xffffffffffffffd8#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 1024 (by omega) (by decide)⟩
  have nb48 : SpLe e (sp0 + 0xffffffffffffffd0#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 1024 (by omega) (by decide)⟩
  have nb56 : SpLe e (sp0 + 0xffffffffffffffc8#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 1024 (by omega) (by decide)⟩
  have nb64 : SpLe e (sp0 + 0xffffffffffffffc0#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 1024 (by omega) (by decide)⟩
  have nb72 : SpLe e (sp0 + 0xffffffffffffffb8#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 1024 (by omega) (by decide)⟩
  have nb80 : SpLe e (sp0 + 0xffffffffffffffb0#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 1024 (by omega) (by decide)⟩
  generalize hR : e.regs.regs = r0
  have hr0 : e.regs.read 0 = r0 0 := by rw [← hR]; rfl
  have hrr : ∀ i, e.regs.read i = r0 i := fun i => by rw [← hR]; rfl
  let z : BitVec 64 := ((r0 0).setWidth 32).setWidth 64
  have hw0 : z.setWidth 32 = (r0 0).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [z, BitVec.getLsbD_setWidth, hi, show i < 64 by omega]
  rw [hr0] at hcodev
  let F : BitVec 64 → Prop := stackBelow lo sp0
  have hF : ∀ a, F a → IsRw e.mem a := fun a h => (hstack a h).1
  have hlo : lo.toNat + 256 ≤ sp0.toNat := by omega
  have al : ∀ c : BitVec 64, c.toNat % 16 = 0 → (sp0 + c).toNat % 16 = 0 :=
    fun c h => al16 _ _ hsp0 h
  have a32 := al 0xffffffffffffffe0#64 (by decide)
  have a48 := al 0xffffffffffffffd0#64 (by decide)
  have a64 := al 0xffffffffffffffc0#64 (by decide)
  have a80 := al 0xffffffffffffffb0#64 (by decide)
  have sk : ∀ c : BitVec 64, 2 ^ 64 - 256 ≤ c.toNat → c.toNat + 8 ≤ 2 ^ 64 →
      ∀ i, i < 8 → stackBelow lo sp0 (sp0 + c + BitVec.ofNat 64 i) :=
    fun c h1 h2 => sysStk sp0 lo c hlo h1 h2
  have wr : ∀ (m : Memory) (c v : BitVec 64), Inv F e.mem m → 2 ^ 64 - 256 ≤ c.toNat →
      c.toNat + 8 ≤ 2 ^ 64 → Inv F e.mem (m.write64 (sp0 + c) v) :=
    fun m c v I h1 h2 => I.write64 hF _ _ (sk c h1 h2)
  have cw : ∀ (m : Memory) (c : BitVec 64), Inv F e.mem m → 2 ^ 64 - 256 ≤ c.toNat →
      c.toNat + 8 ≤ 2 ^ 64 → m.canWrite (sp0 + c) 8 = true :=
    fun m c I h1 h2 => I.canWrite _ _ (fun i hi => hF _ (sk c h1 h2 i hi))
  have cr : ∀ (m : Memory) (c : BitVec 64), Inv F e.mem m → 2 ^ 64 - 256 ≤ c.toNat →
      c.toNat + 8 ≤ 2 ^ 64 → m.canRead (sp0 + c) 8 = true :=
    fun m c I h1 h2 => I.canRead _ _ (fun i hi => IsRw.readable (hF _ (sk c h1 h2 i hi)))
  let m1 : Memory := (e.mem.write64 (sp0 + 0xffffffffffffffe0#64) (r0 29)).write64
    (sp0 + 0xffffffffffffffe8#64) (r0 30)
  let m2 : Memory := m1.write64 (sp0 + 0xfffffffffffffff0#64) (r0 19)
  let m3 : Memory := (m2.write64 (sp0 + 0xffffffffffffffc0#64) (sp0 + 0xffffffffffffffe0#64)).write64
    (sp0 + 0xffffffffffffffc8#64) 0x100b1d0#64
  let m4 : Memory := (m3.write64 (sp0 + 0xffffffffffffffd0#64) z).write64
    (sp0 + 0xffffffffffffffd8#64) (r0 20)
  let m5 : Memory := (m4.write64 (sp0 + 0xffffffffffffffd0#64) (sp0 + 0xffffffffffffffe0#64)).write64
    (sp0 + 0xffffffffffffffd8#64) 0x100b1d0#64
  let m6 : Memory := (m5.write64 (sp0 + 0xffffffffffffffc0#64) (sp0 + 0xffffffffffffffe0#64)).write64
    (sp0 + 0xffffffffffffffc8#64) 0x100b1d4#64
  let m7 : Memory := m6.write64 (sp0 + 0xffffffffffffffd0#64) z
  let m8 : Memory := (m7.write64 (sp0 + 0xffffffffffffffb0#64) (sp0 + 0xffffffffffffffc0#64)).write64
    (sp0 + 0xffffffffffffffb8#64) 0x100d4d4#64
  let m9 : Memory := (m8.write64 (sp0 + 0xffffffffffffffc0#64) (sp0 + 0xffffffffffffffe0#64)).write64
    (sp0 + 0xffffffffffffffc8#64) 0x100b1d4#64
  let m10 : Memory := m9.write64 (sp0 + 0xffffffffffffffd0#64) z
  have I0 : Inv F e.mem e.mem := Inv.refl _ _
  have I1 : Inv F e.mem m1 := wr _ _ _ (wr _ _ _ I0 (by decide) (by decide)) (by decide) (by decide)
  have I2 : Inv F e.mem m2 := wr _ _ _ I1 (by decide) (by decide)
  have I3 : Inv F e.mem m3 := wr _ _ _ (wr _ _ _ I2 (by decide) (by decide)) (by decide) (by decide)
  have I4 : Inv F e.mem m4 := wr _ _ _ (wr _ _ _ I3 (by decide) (by decide)) (by decide) (by decide)
  have I5 : Inv F e.mem m5 := wr _ _ _ (wr _ _ _ I4 (by decide) (by decide)) (by decide) (by decide)
  have I6 : Inv F e.mem m6 := wr _ _ _ (wr _ _ _ I5 (by decide) (by decide)) (by decide) (by decide)
  have I7 : Inv F e.mem m7 := wr _ _ _ I6 (by decide) (by decide)
  have I8 : Inv F e.mem m8 := wr _ _ _ (wr _ _ _ I7 (by decide) (by decide)) (by decide) (by decide)
  have I9 : Inv F e.mem m9 := wr _ _ _ (wr _ _ _ I8 (by decide) (by decide)) (by decide) (by decide)
  have I10 : Inv F e.mem m10 := wr _ _ _ I9 (by decide) (by decide)
  have hc0 : Code e.mem := hcode
  have hc1 : Code m1 := I1.code hF hcode
  have hc2 : Code m2 := I2.code hF hcode
  have hc3 : Code m3 := I3.code hF hcode
  have hc4 : Code m4 := I4.code hF hcode
  have hc5 : Code m5 := I5.code hF hcode
  have hc6 : Code m6 := I6.code hF hcode
  have hc7 : Code m7 := I7.code hF hcode
  have hc8 : Code m8 := I8.code hF hcode
  have hc9 : Code m9 := I9.code hF hcode
  have hc10 : Code m10 := I10.code hF hcode
  have w1 : e.mem.canWrite (sp0 + 0xffffffffffffffe0#64) 8 = true := cw _ _ I0 (by decide) (by decide)
  have w2 : e.mem.canWrite (sp0 + 0xffffffffffffffe8#64) 8 = true := cw _ _ I0 (by decide) (by decide)
  have w3 : m1.canWrite (sp0 + 0xfffffffffffffff0#64) 8 = true := cw _ _ I1 (by decide) (by decide)
  have w4 : m2.canWrite (sp0 + 0xffffffffffffffc0#64) 8 = true := cw _ _ I2 (by decide) (by decide)
  have w5 : m2.canWrite (sp0 + 0xffffffffffffffc8#64) 8 = true := cw _ _ I2 (by decide) (by decide)
  have w6 : ∀ m, Inv F e.mem m → m.canWrite (sp0 + 0xffffffffffffffd0#64) 8 = true :=
    fun m I => cw _ _ I (by decide) (by decide)
  have w7 : ∀ m, Inv F e.mem m → m.canWrite (sp0 + 0xffffffffffffffd8#64) 8 = true :=
    fun m I => cw _ _ I (by decide) (by decide)
  have w4' : ∀ m, Inv F e.mem m → m.canWrite (sp0 + 0xffffffffffffffc0#64) 8 = true :=
    fun m I => cw _ _ I (by decide) (by decide)
  have w5' : ∀ m, Inv F e.mem m → m.canWrite (sp0 + 0xffffffffffffffc8#64) 8 = true :=
    fun m I => cw _ _ I (by decide) (by decide)
  have w8 : ∀ m, Inv F e.mem m → m.canWrite (sp0 + 0xffffffffffffffd0#64) 8 = true := w6
  have w9 : m7.canWrite (sp0 + 0xffffffffffffffb0#64) 8 = true := cw _ _ I7 (by decide) (by decide)
  have w10 : m7.canWrite (sp0 + 0xffffffffffffffb8#64) 8 = true := cw _ _ I7 (by decide) (by decide)
  have r4 : ∀ m, Inv F e.mem m → m.canRead (sp0 + 0xffffffffffffffc0#64) 8 = true :=
    fun m I => cr _ _ I (by decide) (by decide)
  have r5 : ∀ m, Inv F e.mem m → m.canRead (sp0 + 0xffffffffffffffc8#64) 8 = true :=
    fun m I => cr _ _ I (by decide) (by decide)
  have r6 : m4.canRead (sp0 + 0xffffffffffffffd0#64) 8 = true := cr _ _ I4 (by decide) (by decide)
  have r7 : m4.canRead (sp0 + 0xffffffffffffffd8#64) 8 = true := cr _ _ I4 (by decide) (by decide)
  have r6' : m5.canRead (sp0 + 0xffffffffffffffd0#64) 8 = true := cr _ _ I5 (by decide) (by decide)
  have r7' : m5.canRead (sp0 + 0xffffffffffffffd8#64) 8 = true := cr _ _ I5 (by decide) (by decide)
  have r8 : ∀ m, Inv F e.mem m → m.canRead (sp0 + 0xffffffffffffffd0#64) 8 = true :=
    fun m I => cr _ _ I (by decide) (by decide)
  have r9 : m8.canRead (sp0 + 0xffffffffffffffb0#64) 8 = true := cr _ _ I8 (by decide) (by decide)
  have r10 : m8.canRead (sp0 + 0xffffffffffffffb8#64) 8 = true := cr _ _ I8 (by decide) (by decide)
  -- the stack slots read back
  have v4 : m4.read64 (sp0 + 0xffffffffffffffc0#64) = sp0 + 0xffffffffffffffe0#64 := by
    simp (disch := decide) only [m4, m3, rd_off, read64_write64_same]
  have v5 : m4.read64 (sp0 + 0xffffffffffffffc8#64) = 0x100b1d0#64 := by
    simp (disch := decide) only [m4, m3, rd_off, read64_write64_same]
  have v6 : m4.read64 (sp0 + 0xffffffffffffffd0#64) = z := by
    simp (disch := decide) only [m4, rd_off, read64_write64_same]
  have v7 : m4.read64 (sp0 + 0xffffffffffffffd8#64) = r0 20 := by
    simp (disch := decide) only [m4, rd_off, read64_write64_same]
  have v8 : m5.read64 (sp0 + 0xffffffffffffffd0#64) = sp0 + 0xffffffffffffffe0#64 := by
    simp (disch := decide) only [m5, rd_off, read64_write64_same]
  have v9 : m5.read64 (sp0 + 0xffffffffffffffd8#64) = 0x100b1d0#64 := by
    simp (disch := decide) only [m5, rd_off, read64_write64_same]
  have v10 : m8.read64 (sp0 + 0xffffffffffffffb0#64) = sp0 + 0xffffffffffffffc0#64 := by
    simp (disch := decide) only [m8, rd_off, read64_write64_same]
  have v11 : m8.read64 (sp0 + 0xffffffffffffffb8#64) = 0x100d4d4#64 := by
    simp (disch := decide) only [m8, rd_off, read64_write64_same]
  have v12 : m8.read64 (sp0 + 0xffffffffffffffd0#64) = z := by
    simp (disch := decide) only [m8, m7, rd_off, read64_write64_same]
  have v13 : m8.read64 (sp0 + 0xffffffffffffffc0#64) = sp0 + 0xffffffffffffffe0#64 := by
    simp (disch := decide) only [m8, m7, m6, rd_off, read64_write64_same]
  have v14 : m8.read64 (sp0 + 0xffffffffffffffc8#64) = 0x100b1d4#64 := by
    simp (disch := decide) only [m8, m7, m6, rd_off, read64_write64_same]
  have v15 : m10.read64 (sp0 + 0xffffffffffffffd0#64) = z := by
    simp (disch := decide) only [m10, rd_off, read64_write64_same]
  have v16 : m10.read64 (sp0 + 0xffffffffffffffc0#64) = sp0 + 0xffffffffffffffe0#64 := by
    simp (disch := decide) only [m10, m9, rd_off, read64_write64_same]
  have v17 : m10.read64 (sp0 + 0xffffffffffffffc8#64) = 0x100b1d4#64 := by
    simp (disch := decide) only [m10, m9, rd_off, read64_write64_same]
  -- the static data
  have sbytes : ∀ (a : BitVec 64) (n : Nat), (∀ i, i < n → ExitBytes (a + BitVec.ofNat 64 i)) →
      ∀ m, Inv F e.mem m → m.canRead a n = true ∧
        ∀ i, i < n → m.read8 (a + BitVec.ofNat 64 i) = e.mem.read8 (a + BitVec.ofNat 64 i) := by
    intro a n h m I
    refine ⟨I.canRead _ _ (fun i hi => vrd _ (h i hi)), fun i hi => I.2.2 _ (fun hs => ?_)⟩
    exact (hstack _ hs).2 (h i hi)
  have s64 : ∀ (a : BitVec 64), (∀ i, i < 8 → ExitBytes (a + BitVec.ofNat 64 i)) →
      ∀ m, Inv F e.mem m → m.canRead a 8 = true ∧ (m.read64 a).toNat = readLe e.mem a 8 := by
    intro a h m I
    have := sbytes a 8 h m I
    exact ⟨this.1, by rw [read64_congr e.mem m a this.2, readLe_8]⟩
  have inr : ∀ (base a : BitVec 64) (len n : Nat), base.toNat ≤ a.toNat → a.toNat + n ≤ base.toNat + len →
      a.toNat + n ≤ 2 ^ 64 → ∀ i, i < n → InRange base len (a + BitVec.ofNat 64 i) := by
    intro base a len n h1 h2 h3 i hi
    unfold InRange
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have k1 : ∀ i, i < 8 → ExitBytes (0x100fe68#64 + BitVec.ofNat 64 i) := fun i hi =>
    Or.inl (Or.inl (inr finiBoundsAddr _ 16 8 (by decide) (by decide) (by decide) i hi))
  have k2 : ∀ i, i < 8 → ExitBytes (0x100fe70#64 + BitVec.ofNat 64 i) := fun i hi =>
    Or.inl (Or.inl (inr finiBoundsAddr _ 16 8 (by decide) (by decide) (by decide) i hi))
  have k3 : ∀ i, i < 1 → ExitBytes (0x1010f7b#64 + BitVec.ofNat 64 i) := fun i hi =>
    Or.inr (inr (libcAddr + 3#64) _ 1 1 (by decide) (by decide) (by decide) i hi)
  have k4 : ∀ i, i < 8 → ExitBytes (0x10115c8#64 + BitVec.ofNat 64 i) := fun i hi =>
    Or.inl (Or.inr (Or.inl (inr oflHeadAddr _ 8 8 (by decide) (by decide) (by decide) i hi)))
  have k5 : ∀ i, i < 8 → ExitBytes (0x10115c0#64 + BitVec.ofNat 64 i) := fun i hi =>
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
      (inr stdinUsedAddr _ 8 8 (by decide) (by decide) (by decide) i hi)))))
  have k6 : ∀ i, i < 8 → ExitBytes (0x10115b8#64 + BitVec.ofNat 64 i) := fun i hi =>
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (inr stdoutUsedAddr _ 8 8 (by decide) (by decide) (by decide) i hi))))))
  have k7 : ∀ i, i < 8 → ExitBytes (0x1010f60#64 + BitVec.ofNat 64 i) := fun i hi =>
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (inr stderrUsedAddr _ 8 8 (by decide) (by decide) (by decide) i hi)))))))
  have kf : ∀ (a : BitVec 64) (n : Nat), stderrFileAddr.toNat ≤ a.toNat →
      a.toNat + n ≤ stderrFileAddr.toNat + 0xe8 → a.toNat + n ≤ 2 ^ 64 →
      ∀ i, i < n → ExitBytes (a + BitVec.ofNat 64 i) := fun a n h1 h2 h3 i hi =>
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (inr stderrFileAddr a 0xe8 n h1 h2 h3 i hi)))))))
  let V : BitVec 64 := e.mem.read64 0x100fe68#64
  let P : BitVec 64 := e.mem.read64 0x1010ea0#64
  let Q : BitVec 64 := e.mem.read64 0x1010e80#64
  let L : BitVec 64 := (e.mem.read32 0x1010f04#64).zeroExtend 64
  have c1 := (s64 _ k1 _ I4).1
  have x1 : m4.read64 0x100fe68#64 = V := read64_congr _ _ _ (sbytes _ 8 k1 _ I4).2
  have c2 := (s64 _ k2 _ I4).1
  have x2 : m4.read64 0x100fe70#64 = V := by
    apply BitVec.eq_of_toNat_eq
    rw [(s64 _ k2 _ I4).2]
    show _ = (e.mem.read64 0x100fe68#64).toNat
    rw [← readLe_8]; exact vfini.symm
  have c3 := (sbytes _ 1 k3 _ I8).1
  have x3 : (m8.read8 0x1010f7b#64).zeroExtend 64 = 0#64 := by
    have := (sbytes _ 1 k3 _ I8).2 0 (by omega)
    rw [show (0x1010f7b#64 + BitVec.ofNat 64 0) = 0x1010f7b#64 from rfl] at this
    rw [this, show e.mem.read8 0x1010f7b#64 = 0#8 from vneed]
    rfl
  have z64 : ∀ (a : BitVec 64), (∀ i, i < 8 → ExitBytes (a + BitVec.ofNat 64 i)) →
      readLe e.mem a 8 = 0 → ∀ m, Inv F e.mem m → m.read64 a = 0#64 := by
    intro a h h0 m I
    apply BitVec.eq_of_toNat_eq
    rw [(s64 _ h _ I).2, h0]; rfl
  have c4 := (s64 _ k4 _ I8).1
  have x4 : m8.read64 0x10115c8#64 = 0#64 := z64 _ k4 vofl _ I8
  have c5 := (s64 _ k5 _ I8).1
  have x5 : m8.read64 0x10115c0#64 = 0#64 := z64 _ k5 vin _ I8
  have c6 := (s64 _ k6 _ I8).1
  have x6 : m8.read64 0x10115b8#64 = 0#64 := z64 _ k6 vout _ I8
  have c7 := (s64 _ k7 _ I8).1
  have x7 : m8.read64 0x1010f60#64 = 0x1010e78#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [(s64 _ k7 _ I8).2]
    exact verr
  have k8 := kf 0x1010f04#64 4 (by decide) (by decide) (by decide)
  have c8 := (sbytes _ 4 k8 _ I10).1
  have e32 : m10.read32 0x1010f04#64 = e.mem.read32 0x1010f04#64 := by
    have h := (sbytes _ 4 k8 _ I10).2
    unfold Mem.read32
    simp only []
    rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
      show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
      h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  have x8 : (m10.read32 0x1010f04#64).zeroExtend 64 = L := by rw [e32]
  have hbit : (((L.truncate 32).zeroExtend 64)).getLsbD 31 = true := by
    have h31 : (e.mem.read32 0x1010f04#64).getLsbD 31 = true := by
      have : 2 ^ 31 ≤ (e.mem.read32 0x1010f04#64).toNat := by
        rw [← readLe_4]; exact vlock
      rw [← BitVec.msb_eq_getLsbD_last (x := e.mem.read32 0x1010f04#64)]
      exact BitVec.msb_eq_true_iff_two_mul_ge.2 (by omega)
    show ((((e.mem.read32 0x1010f04#64).setWidth 64).setWidth 32).setWidth 64).getLsbD 31 = true
    simp only [BitVec.getLsbD_setWidth, h31]
    decide
  have k9 := kf 0x1010ea0#64 8 (by decide) (by decide) (by decide)
  have k10 := kf 0x1010eb0#64 8 (by decide) (by decide) (by decide)
  have c9 := (s64 _ k9 _ I10).1
  have x9 : m10.read64 0x1010ea0#64 = P := read64_congr _ _ _ (sbytes _ 8 k9 _ I10).2
  have c10 := (s64 _ k10 _ I10).1
  have x10 : m10.read64 0x1010eb0#64 = P := by
    apply BitVec.eq_of_toNat_eq
    rw [(s64 _ k10 _ I10).2]
    show _ = (e.mem.read64 0x1010ea0#64).toNat
    rw [← readLe_8]; exact vw.symm
  have k11 := kf 0x1010e80#64 8 (by decide) (by decide) (by decide)
  have k12 := kf 0x1010e88#64 8 (by decide) (by decide) (by decide)
  have c11 := (s64 _ k11 _ I10).1
  have x11 : m10.read64 0x1010e80#64 = Q := read64_congr _ _ _ (sbytes _ 8 k11 _ I10).2
  have c12 := (s64 _ k12 _ I10).1
  have x12 : m10.read64 0x1010e88#64 = Q := by
    apply BitVec.eq_of_toNat_eq
    rw [(s64 _ k12 _ I10).2]
    show _ = (e.mem.read64 0x1010e80#64).toNat
    rw [← readLe_8]; exact vpos.symm
  have sxw : ∀ (r : BitVec 5 → BitVec 64) (sp pc : BitVec 64) (ps : PState) (m : Memory)
      (u : BitVec 64), u.setWidth 32 = (r0 0).setWidth 32 → ∀ (h : r 0 = u),
      (mk e r sp pc ps m).writeReg .W64 (.gpr 1) (evalBitfield .W64 .SBFM
        ((mk e r sp pc ps m).readReg .W64 (.gpr 1)) ((mk e r sp pc ps m).readReg .W64 (.gpr 0)) 0 31)
      = mk e (upd r 1 code) sp pc ps m := by
    intro r sp pc ps m u hu h
    have a : (mk e r sp pc ps m).readReg .W64 (.gpr 0) = u := h
    rw [a, sxt_word, hu, ← hcodev]
    rfl
  have sxb : ∀ (r : BitVec 5 → BitVec 64) (sp pc : BitVec 64) (ps : PState) (m : Memory),
      r 2 = 0#64 → (mk e r sp pc ps m).writeReg .W32 (.gpr 2) (evalBitfield .W32 .SBFM
        ((mk e r sp pc ps m).readReg .W32 (.gpr 2)) ((mk e r sp pc ps m).readReg .W32 (.gpr 2)) 0 7)
      = mk e (upd r 2 0#64) sp pc ps m := by
    intro r sp pc ps m h
    have a : (mk e r sp pc ps m).readReg .W32 (.gpr 2) = 0#64 := by
      show (((r 2).setWidth 32).setWidth 64) = 0#64
      rw [h]; rfl
    rw [a]
    have b : evalBitfield .W32 .SBFM 0#64 0#64 0 7 = 0#64 := by decide
    rw [b]
    rfl
  have hz : z.setWidth 32 = (r0 0).setWidth 32 := hw0
  have hz2 : ((z.setWidth 32).setWidth 64) = z := by rw [hw0]
  refine ⟨?s, ?rf, ?ps, m10, ?run, ?eq, ?o, ?h19, ?h29, ?h30, I10⟩
  case run =>
    have start : e = mk e r0 sp0 0x100b1b8#64 e.pstate e.mem := by
      rw [← hR, ← hS, show (0x100b1b8#64 : BitVec 64) = e.pc from hpc.symm]; rfl
    unfold exitTrace
    refine Eq.mpr (congrArg (fun s => Run k e s _ _) start) ?_
    refine i_stp_pre_q854s he 0xa1b8 29 30 0xffffffffffffffe0#64 (sp0 + 0xffffffffffffffe0#64) (sp0 + 0xffffffffffffffe8#64) (r0 29) (r0 30) hc0 rfl (by omega) (by decide +kernel) rfl rfl rfl rfl hsp0 (by rfl) (by rw [BitVec.add_assoc]; rfl) w1 w2 (hspn := ⟨nb0.le⟩) ?_
    refine i_movsp_q854s he 0xa1bc 29 hc1 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_str_q854s he 0xa1c0 19 0x10#64 (sp0 + 0xfffffffffffffff0#64) (r0 19) hc1 rfl (by omega) (by decide +kernel) rfl rfl a32 (by rw [BitVec.add_assoc]; rfl) w3 (hspn := ⟨nb32.le⟩) ?_
    refine i_mov32_q854s he 0xa1c4 19 0 hc2 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_bl_q854s he 0xa1c8 0xffffffffffffffb0#64 0x100b178#64 0x100b1cc#64 hc2 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_ret_q854s he 0xa178 30 0x100b1cc#64 hc2 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_bl_q854s he 0xa1cc 0xffffffffffffffb0#64 0x100b17c#64 0x100b1d0#64 hc2 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_stp_pre_q854s he 0xa17c 29 30 0xffffffffffffffe0#64 (sp0 + 0xffffffffffffffc0#64) (sp0 + 0xffffffffffffffc8#64) (sp0 + 0xffffffffffffffe0#64) 0x100b1d0#64 hc2 rfl (by omega) (by decide +kernel) rfl rfl rfl rfl a32 (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) w4 w5 (hspn := ⟨nb32.le⟩) ?_
    refine i_movsp_q854s he 0xa180 29 hc3 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_stp_q854s he 0xa184 19 20 0x10#64 (sp0 + 0xffffffffffffffd0#64) (sp0 + 0xffffffffffffffd8#64) z (r0 20) hc3 rfl (by omega) (by decide +kernel) rfl rfl rfl rfl a64 (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (w6 _ I3) (w7 _ I3) (hspn := ⟨nb64.le⟩) ?_
    refine i_adr_q854s he 0xa188 true 19 0x4000#64 0x100f000#64 hc4 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_adr_q854s he 0xa18c true 20 0x4000#64 0x100f000#64 hc4 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_ldr_q854s he 0xa190 19 (.gpr 19) 0xe68#64 0x100fe68#64 V hc4 rfl (by omega) (by decide +kernel) rfl (al_gpr _ 19 rfl) rfl c1 x1 (hspn := ⟨nb64.le⟩) ?_
    refine i_ldr_q854s he 0xa194 20 (.gpr 20) 0xe70#64 0x100fe70#64 V hc4 rfl (by omega) (by decide +kernel) rfl (al_gpr _ 20 rfl) rfl c2 x2 (hspn := ⟨nb64.le⟩) ?_
    refine i_cmp_q854s he 0xa198 19 20 hc4 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_bcond_q854s he 0xa19c .LS 0x10#64 0x100b1ac#64 hc4 rfl (by omega) (by decide +kernel) (if_pos (ls_eq V)) (hspn := ⟨nb64.le⟩) ?_
    refine i_ldp_q854s he 0xa1ac 19 20 .sp 0x10#64 (sp0 + 0xffffffffffffffd0#64) (sp0 + 0xffffffffffffffd8#64) z (r0 20) hc4 rfl (by omega) (by decide +kernel) rfl rfl (al_sp a64 _ rfl) (by rw [rd_sp, BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) r6 r7 v6 v7 (hspn := ⟨nb64.le⟩) ?_
    refine i_ldp_post_q854s he 0xa1b0 29 30 0x20#64 (sp0 + 0xffffffffffffffc8#64) (sp0 + 0xffffffffffffffe0#64) (sp0 + 0xffffffffffffffe0#64) 0x100b1d0#64 hc4 rfl (by omega) (by decide +kernel) rfl rfl a64 (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (r4 _ I4) (r5 _ I4) v4 v5 (hspn := ⟨nb64.le⟩) ?_
    refine i_b_q854s he 0xa1b4 0x3c4c#64 0x100ee00#64 hc4 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_stp_pre_q854s he 0xde00 29 30 0xfffffffffffffff0#64 (sp0 + 0xffffffffffffffd0#64) (sp0 + 0xffffffffffffffd8#64) (sp0 + 0xffffffffffffffe0#64) 0x100b1d0#64 hc4 rfl (by omega) (by decide +kernel) rfl rfl rfl rfl a32 (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (w6 _ I4) (w7 _ I4) (hspn := ⟨nb32.le⟩) ?_
    refine i_movsp_q854s he 0xde04 29 hc5 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb48.le⟩) ?_
    refine i_ldp_post_q854s he 0xde08 29 30 0x10#64 (sp0 + 0xffffffffffffffd8#64) (sp0 + 0xffffffffffffffe0#64) (sp0 + 0xffffffffffffffe0#64) 0x100b1d0#64 hc5 rfl (by omega) (by decide +kernel) rfl rfl a48 (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) r6' r7' v8 v9 (hspn := ⟨nb48.le⟩) ?_
    refine i_ret_q854s he 0xde0c 30 0x100b1d0#64 hc5 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_bl_q854s he 0xa1d0 0x22f4#64 0x100d4c4#64 0x100b1d4#64 hc5 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_stp_pre_q854s he 0xc4c4 29 30 0xffffffffffffffe0#64 (sp0 + 0xffffffffffffffc0#64) (sp0 + 0xffffffffffffffc8#64) (sp0 + 0xffffffffffffffe0#64) 0x100b1d4#64 hc5 rfl (by omega) (by decide +kernel) rfl rfl rfl rfl a32 (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (w4' _ I5) (w5' _ I5) (hspn := ⟨nb32.le⟩) ?_
    refine i_movsp_q854s he 0xc4c8 29 hc6 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_str_q854s he 0xc4cc 19 0x10#64 (sp0 + 0xffffffffffffffd0#64) z hc6 rfl (by omega) (by decide +kernel) rfl rfl a64 (by rw [BitVec.add_assoc]; rfl) (w8 _ I6) (hspn := ⟨nb64.le⟩) ?_
    refine i_bl_q854s he 0xc4d0 0x178#64 0x100d648#64 0x100d4d4#64 hc7 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_stp_pre_q854s he 0xc648 29 30 0xfffffffffffffff0#64 (sp0 + 0xffffffffffffffb0#64) (sp0 + 0xffffffffffffffb8#64) (sp0 + 0xffffffffffffffc0#64) 0x100d4d4#64 hc7 rfl (by omega) (by decide +kernel) rfl rfl rfl rfl a64 (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) w9 w10 (hspn := ⟨nb64.le⟩) ?_
    refine i_nop_q854s he 0xc64c hc8 rfl (by omega) (by decide +kernel) (hspn := ⟨nb80.le⟩) ?_
    refine i_adr_q854s he 0xc650 false 0 0x3f80#64 0x10115d0#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb80.le⟩) ?_
    refine i_movsp_q854s he 0xc654 29 hc8 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb80.le⟩) ?_
    refine i_bl_q854s he 0xc658 0x448#64 0x100daa0#64 0x100d65c#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb80.le⟩) ?_
    refine i_adr_q854s he 0xcaa0 true 3 0x3000#64 0x1010000#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb80.le⟩) ?_
    refine i_addi_q854s he 0xcaa4 2 3 0xf78#12 0x1010f78#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (add_eval _ _) (hspn := ⟨nb80.le⟩) ?_
    refine i_mov_q854s he 0xcaa8 4 0 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb80.le⟩) ?_
    refine i_logimm_q854s he 0xcaac 1 0x8000000180000001#64 _ hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb80.le⟩) ?_
    refine i_ldrb_q854s he 0xcab0 2 2 0x3#64 0x1010f7b#64 0#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl rfl c3 x3 (hspn := ⟨nb80.le⟩) ?_
    refine i_sbfm_q854s he 0xcab4 .W32 2 2 0 7 0#64 hc8 rfl (by omega) (by decide +kernel) rfl (sxb _ _ _ _ _ rfl) (hspn := ⟨nb80.le⟩) ?_
    refine i_cbz_q854s he 0xcab8 .W32 2 0x80#64 0x100db38#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb80.le⟩) ?_
    refine i_ret_q854s he 0xcb38 30 0x100d65c#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb80.le⟩) ?_
    refine i_ldp_post_q854s he 0xc65c 29 30 0x10#64 (sp0 + 0xffffffffffffffb8#64) (sp0 + 0xffffffffffffffc0#64) (sp0 + 0xffffffffffffffc0#64) 0x100d4d4#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl a80 (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) r9 r10 v10 v11 (hspn := ⟨nb80.le⟩) ?_
    refine i_nop_q854s he 0xc660 hc8 rfl (by omega) (by decide +kernel) (hspn := ⟨nb64.le⟩) ?_
    refine i_adr_q854s he 0xc664 false 0 0x3f64#64 0x10115c8#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_ret_q854s he 0xc668 30 0x100d4d4#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_ldr_q854s he 0xc4d4 19 (.gpr 0) 0x0#64 0x10115c8#64 0#64 hc8 rfl (by omega) (by decide +kernel) rfl (al_gpr _ 0 rfl) rfl c4 x4 (hspn := ⟨nb64.le⟩) ?_
    refine i_mov_q854s he 0xc4d8 0 19 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_cbz_q854s he 0xc4dc .W64 19 0x10#64 0x100d4ec#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_adr_q854s he 0xc4ec true 0 0x4000#64 0x1011000#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_ldr_q854s he 0xc4f0 0 (.gpr 0) 0x5c0#64 0x10115c0#64 0#64 hc8 rfl (by omega) (by decide +kernel) rfl (al_gpr _ 0 rfl) rfl c5 x5 (hspn := ⟨nb64.le⟩) ?_
    refine i_bl_q854s he 0xc4f4 0xffffffffffffff4c#64 0x100d440#64 0x100d4f8#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_cbz_q854s he 0xc440 .W64 0 0x80#64 0x100d4c0#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_ret_q854s he 0xc4c0 30 0x100d4f8#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_adr_q854s he 0xc4f8 true 0 0x4000#64 0x1011000#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_ldr_q854s he 0xc4fc 0 (.gpr 0) 0x5b8#64 0x10115b8#64 0#64 hc8 rfl (by omega) (by decide +kernel) rfl (al_gpr _ 0 rfl) rfl c6 x6 (hspn := ⟨nb64.le⟩) ?_
    refine i_bl_q854s he 0xc500 0xffffffffffffff40#64 0x100d440#64 0x100d504#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_cbz_q854s he 0xc440 .W64 0 0x80#64 0x100d4c0#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_ret_q854s he 0xc4c0 30 0x100d504#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_adr_q854s he 0xc504 true 0 0x3000#64 0x1010000#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_ldr_q854s he 0xc508 19 .sp 0x10#64 (sp0 + 0xffffffffffffffd0#64) z hc8 rfl (by omega) (by decide +kernel) rfl (al_sp a64 _ rfl) (by rw [rd_sp, BitVec.add_assoc]; rfl) (r8 _ I8) v12 (hspn := ⟨nb64.le⟩) ?_
    refine i_ldp_post_q854s he 0xc50c 29 30 0x20#64 (sp0 + 0xffffffffffffffc8#64) (sp0 + 0xffffffffffffffe0#64) (sp0 + 0xffffffffffffffe0#64) 0x100b1d4#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl a64 (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (r4 _ I8) (r5 _ I8) v13 v14 (hspn := ⟨nb64.le⟩) ?_
    refine i_ldr_q854s he 0xc510 0 (.gpr 0) 0xf60#64 0x1010f60#64 0x1010e78#64 hc8 rfl (by omega) (by decide +kernel) rfl (al_gpr _ 0 rfl) rfl c7 x7 (hspn := ⟨nb32.le⟩) ?_
    refine i_b_q854s he 0xc514 0xffffffffffffff2c#64 0x100d440#64 hc8 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_cbz_f_q854s he 0xc440 .W64 0 0x80#64 hc8 rfl (by omega) (by decide +kernel) (show (0x1010e78#64 : BitVec 64) ≠ 0#64 by decide) (hspn := ⟨nb32.le⟩) ?_
    refine i_stp_pre_q854s he 0xc444 29 30 0xffffffffffffffe0#64 (sp0 + 0xffffffffffffffc0#64) (sp0 + 0xffffffffffffffc8#64) (sp0 + 0xffffffffffffffe0#64) 0x100b1d4#64 hc8 rfl (by omega) (by decide +kernel) rfl rfl rfl rfl a32 (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (w4' _ I8) (w5' _ I8) (hspn := ⟨nb32.le⟩) ?_
    refine i_movsp_q854s he 0xc448 29 hc9 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_str_q854s he 0xc44c 19 0x10#64 (sp0 + 0xffffffffffffffd0#64) z hc9 rfl (by omega) (by decide +kernel) rfl rfl a64 (by rw [BitVec.add_assoc]; rfl) (w8 _ I9) (hspn := ⟨nb64.le⟩) ?_
    refine i_mov_q854s he 0xc450 19 0 hc10 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_ldr32_q854s he 0xc454 1 0 0x8c#64 0x1010f04#64 L hc10 rfl (by omega) (by decide +kernel) rfl rfl rfl c8 x8 (hspn := ⟨nb64.le⟩) ?_
    refine i_tbz_f_q854s he 0xc458 .W32 1 31 0x54#64 hc10 rfl (by omega) (by decide +kernel) rfl hbit (hspn := ⟨nb64.le⟩) ?_
    refine i_ldr_q854s he 0xc45c 1 (.gpr 19) 0x28#64 0x1010ea0#64 P hc10 rfl (by omega) (by decide +kernel) rfl (al_gpr _ 19 rfl) rfl c9 x9 (hspn := ⟨nb64.le⟩) ?_
    refine i_ldr_q854s he 0xc460 0 (.gpr 19) 0x38#64 0x1010eb0#64 P hc10 rfl (by omega) (by decide +kernel) rfl (al_gpr _ 19 rfl) rfl c10 x10 (hspn := ⟨nb64.le⟩) ?_
    refine i_cmp_q854s he 0xc464 1 0 hc10 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_bcond_q854s he 0xc468 .EQ 0x18#64 0x100d480#64 hc10 rfl (by omega) (by decide +kernel) (if_pos (eq_eq P)) (hspn := ⟨nb64.le⟩) ?_
    refine i_ldp_q854s he 0xc480 1 0 (.gpr 19) 0x8#64 0x1010e80#64 0x1010e88#64 Q Q hc10 rfl (by omega) (by decide +kernel) rfl rfl (al_gpr _ 19 rfl) rfl rfl c11 c12 x11 x12 (hspn := ⟨nb64.le⟩) ?_
    refine i_cmp_q854s he 0xc484 1 0 hc10 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb64.le⟩) ?_
    refine i_bcond_q854s he 0xc488 .EQ 0x2c#64 0x100d4b4#64 hc10 rfl (by omega) (by decide +kernel) (if_pos (eq_eq Q)) (hspn := ⟨nb64.le⟩) ?_
    refine i_ldr_q854s he 0xc4b4 19 .sp 0x10#64 (sp0 + 0xffffffffffffffd0#64) z hc10 rfl (by omega) (by decide +kernel) rfl (al_sp a64 _ rfl) (by rw [rd_sp, BitVec.add_assoc]; rfl) (r8 _ I10) v15 (hspn := ⟨nb64.le⟩) ?_
    refine i_ldp_post_q854s he 0xc4b8 29 30 0x20#64 (sp0 + 0xffffffffffffffc8#64) (sp0 + 0xffffffffffffffe0#64) (sp0 + 0xffffffffffffffe0#64) 0x100b1d4#64 hc10 rfl (by omega) (by decide +kernel) rfl rfl a64 (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (r4 _ I10) (r5 _ I10) v16 v17 (hspn := ⟨nb64.le⟩) ?_
    refine i_ret_q854s he 0xc4bc 30 0x100b1d4#64 hc10 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_mov32_q854s he 0xa1d4 0 19 hc10 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_bl_q854s he 0xa1d8 0x4#64 0x100b1dc#64 0x100b1dc#64 hc10 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_sbfm_q854s he 0xa1dc .W64 1 0 0 31 code hc10 rfl (by omega) (by decide +kernel) rfl (sxw _ _ _ _ _ ((z.setWidth 32).setWidth 64) (by rw [hz2, hz]) rfl) (hspn := ⟨nb32.le⟩) ?_
    refine i_movz_q854s he 0xa1e0 8 0x5e#16 94#64 hc10 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_mov_q854s he 0xa1e4 0 1 hc10 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_

    have h8 : ∀ (r : BitVec 5 → BitVec 64) (sp pc : BitVec 64) (ps : PState) (m : Memory),
        r 8 = 94#64 → r 0 = code → ∀ x, Syscall.standard (mk e r sp pc ps m) x →
          x = (mk e r sp pc ps m).setStatus (.Exited code) := by
      intro r sp pc ps m h h0 x hx
      rw [← h0]
      unfold Syscall.standard Syscall.dispatch at hx
      rw [show (mk e r sp pc ps m).readReg64 Reg.x8 = 94#64 from h] at hx
      exact hx
    refine go_svc (eff := [.svcObs 94#64 [code], .syscall (.exit code)])
      (t := (mk e ?R ?SP 0x100b1e8#64 ?PS ?M).setStatus (.Exited code)) he hk 0xa1e8 hc10 rfl
      (by omega) (by decide +kernel) ?hs ?heff ?last (hspn := ⟨nb32.le⟩)
    case hs =>
      intro x hx
      have := h8 _ _ _ _ _ (by rfl) (by rfl) x hx
      exact this
    case last =>
      erw [wrap_status]
      refine RunTo.here (stop := NStop e) ?_
      exact Or.inl (Or.inr (Or.inl ⟨code, rfl⟩))
    case heff =>
      erw [wrap_status]
      rfl
  case eq => rfl
  case o =>
    intro i hi h19 h29 h30
    rw [hrr]
    by_cases h20 : i = 20
    · subst h20; rfl
    revert i
    show Others20 _ r0
    repeat' (first | exact others20_refl _ | refine others20_upd _ _ _ _ (by decide) ?_)
  case h19 => rw [hrr]; rfl
  case h29 => rfl
  case h30 => rfl

/-! ## The contract -/

end Q770
end

theorem solution : type_of% @Q770.exit_run_q854s_oai := @Q770.exit_run_q854s_oai
