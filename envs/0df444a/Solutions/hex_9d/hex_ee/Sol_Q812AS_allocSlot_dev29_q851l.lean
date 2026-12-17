-- Prove2me | solution 1 for Q812AS.allocSlot_dev29_q851l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:15:50.495203+00:00
-- url     : https://prove2.me/submissions/63a861b4-b3b3-4766-84ba-ee70740c6d2c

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
import Theorems.hex_20.hex_48.Thm_Arm64Ct_ctCallOut_of_treach
import Theorems.hex_fb.hex_88.Thm_Arm64Ct_treach_call
import Theorems.hex_8b.hex_63.Thm_Arm64Ct_treach_done
import Theorems.hex_8c.hex_17.Thm_Arm64Ct_treach_mono
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_d8.hex_a1.Thm_ChachaPolyCt_ml2_allocMetaOk_v4
import Theorems.hex_ee.hex_fc.Thm_ChachaPolyCt_ml2_vaRoomStep
import Theorems.hex_ae.hex_29.Thm_Q812AS_VM_VX_W_grpMSW_of_q851l
import Theorems.hex_e3.hex_d4.Thm_Q812AS_VM_VX_grpMapX_of_q851l
import Theorems.hex_66.hex_91.Thm_Q812AS_avKX_q851l
import Theorems.hex_0c.hex_f2.Thm_Q812AS_nestBridge_of_q851l
import Theorems.hex_91.hex_f6.Thm_Q812AS_nestFin17_of_q851l
import Theorems.hex_7c.hex_e1.Thm_Q812AS_nestFin18_of_q851l
import Theorems.hex_00.hex_81.Thm_Q812AS_nestPostX_of_q851l

section
-- module Solutions.Q851L.Q772.Common
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

end Q772
end

section
-- module Solutions.Q851L.Q772.Mem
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

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]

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



theorem rwN_write64 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 64)
    (h : RwN m x n) : RwN (m.write64 a v) x n := by
  unfold Mem.write64
  exact rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _
    (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ h)))))))

theorem code_write64 {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : Code m) (ha : RwN m a 8) :
    Code (m.write64 a v) := by
  unfold Mem.write64
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _
    (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (k 4 (by omega)))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (k 5 (by omega))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 6 (by omega)))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 7 (by omega))))))))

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
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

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
-- module Solutions.Q851L.Q772.Wrote
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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


theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw (hx i hi)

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
  w.trans (Wrote.w8 v (ha i hi) (w.isRw (h i hi)))

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _

theorem Wrote.w64 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 64)
    (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _).next ha h (i := 4) (by omega) _).next
    ha h (i := 5) (by omega) _).next ha h (i := 6) (by omega) _).next ha h (i := 7) (by omega) _


end Q772
end

section
-- module Solutions.Q851L.Q812.Frame2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, hn, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd (by rw [hab]; exact List.mem_map_of_mem hb') hn.1
    · subst hb'; exact absurd (by rw [← hab]; exact List.mem_map_of_mem ha') hn.1
    · exact nodup_map_inj hn.2 ha' hb' hab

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

theorem toNat_add_ofNat (G : BitVec 64) (x : Nat) (h : G.toNat + x < 2 ^ 64) :
    (G + BitVec.ofNat 64 x).toNat = G.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  rw [this]; exact Nat.mod_eq_of_lt h

theorem add_ofNat_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  bv_omega

/-! ## Geometry of groups -/

theorem si_wf {st : MallocngState} (hsi : StateInv st) : ∀ g ∈ st.groups, GroupWf st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_ids {st : MallocngState} (hsi : StateInv st) : (st.groups.map GroupDesc.groupId).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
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
  rw [add_ofNat_add, toNat_add_ofNat]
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
    toNat_add_ofNat _ _ (by have := F.bound; omega)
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
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨x + i, h i hi, add_ofNat_add _ _ _⟩) hb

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

theorem len_leBytes64 (v : BitVec 64) : (leBytes64 v).length = 8 := rfl
theorem len_leBytes32 (v : BitVec 32) : (leBytes32 v).length = 4 := rfl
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
  unfold GroupDesc.slotAddr; rw [add_ofNat_add]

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
        exact bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32] at hi; omega) h
      · rename_i h2; rw [if_neg h2] at h
        exact ⟨bytesAt_off hp _ hb' _ (fun i hi => by simp at hi; omega) h.1,
          bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32] at hi; omega) h.2⟩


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
  refine ⟨bytesAt_off0 hp _ hm (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_off hp _ hm 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_off hp _ hm 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    bytesAt_off hp _ hm 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4,
    bytesAt_off hp _ hm 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_off hp _ hm 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by
      rw [len_leBytes64] at hi; exact ⟨by omega, nix_lt12 (by omega)⟩) h7,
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
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    bv_omega

theorem inMeta_of {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem metaAreaRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInv st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of hsi hma hy)
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨rwAt_tr hp h1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (h3 hn),
    bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32] at hi; omega) h4⟩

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
  rw [add_ofNat_add] at h2
  refine ⟨bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64] at hi; omega) h1, ?_⟩
  rw [add_ofNat_add]
  exact bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64] at hi; omega) h2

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
-- module Solutions.Q851L.Q812.ReallocQa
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

/-! ## `StateInv` -/

theorem sc_of {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) (idx : Nat)
    (hidx : idx < g.slots.length) :
    SC st g idx (((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx))
      (g.slots[idx]'hidx) := by
  have := wf_slot hwf idx hidx
  unfold SC
  split <;> rename_i h <;> rw [h] at this <;> exact this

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
-- module Solutions.Q851L.Q812.Wrap2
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

/-! ## What the stack writes keep -/

theorem img_got {a : BitVec 64} (h : InGot a) : InImage a := by
  unfold InGot at h; unfold InImage InRange
  have e1 : gotAddr.toNat = 0x100fe10 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; unfold gotLen at h; omega

theorem img_vmlock {a : BitVec 64} (h : InVmlock a) : InImage a := by
  unfold InVmlock InRange at h; unfold InImage InRange
  have e1 : vmlockAddr.toNat = 0x1011e20 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

theorem img_frozen {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  rcases h with h | h | h | ⟨h, -⟩
  · exact img_got h
  · unfold InRange at h; unfold InImage InRange
    have e1 : libcAddr.toNat = 0x1010f78 := rfl
    have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
    rw [e1] at h; rw [e2]; omega
  · exact img_vmlock h
  · unfold InThreadDesc InRange at h; unfold InImage InRange
    have e1 : threadDescAddr.toNat = 0x1011088 := rfl
    have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
    rw [e1] at h; rw [e2]; omega

theorem mr_of {m m' : Memory} {x : BitVec 64} (hp : m'.perm x = m.perm x)
    (hv : m'.vmMeta x = m.vmMeta x) (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-- The image stays loaded when only read-write bytes off the image change. -/
theorem imageLoaded_of {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Q772.Wrote A s.mem s'.mem) (hA : ∀ x, A x → IsRw s.mem x ∧ ¬ InImage x) :
    ImageLoaded s' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    refine ⟨(w.perm _).trans a, mr_of (w.perm _) (w.vm _) b, (w.rd _ ?_).trans c⟩
    intro ha
    have hp := (hA _ ha).1.1
    rw [a] at hp
    have e : r.perm = Perm.rw := (Option.some.inj hp)
    rw [e] at hfr
    exact absurd hfr (by decide)
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, mr_of (w.perm _) (w.vm _) b, (w.rd _ fun ha => ?_).trans c⟩
    refine (hA _ ha).2 (img_got ?_)
    have hi' : i < 0x68 := hi
    unfold InGot
    rw [Q772.toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩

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

theorem fsub64_z (x y : BitVec 64) : (fsub64 x y).z = decide (x = y) := by
  unfold fsub64 AddWithCarry64
  simp only
  by_cases h : x = y
  · subst h; simp
    bv_omega
  · simp [h]
    bv_omega

theorem fsub64_c (x y : BitVec 64) : (fsub64 x y).c = decide (y.toNat ≤ x.toNat) := by
  unfold fsub64 AddWithCarry64
  simp only [BitVec.msb_eq_decide]
  simp
  bv_omega

theorem fsub32_z (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    (fsub32 x y).z = decide (x.toNat = y.toNat) := by
  unfold fsub32 AddWithCarry32
  simp
  by_cases h : x.toNat = y.toNat
  · simp [h]; bv_omega
  · simp [h]; bv_omega

theorem c_cs64 (x y : BitVec 64) :
    ConditionHolds .CS (fsub64 x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, fsub64_c]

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

theorem roData_of_loaded {s : State} (h : ImageLoaded s) : RoData s.mem := by
  intro i hi
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, Q772.len_fileBytes]; exact hi)
  rw [hb, Q772.getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact ⟨⟨_, this.1, rfl⟩, this.2.1, this.2.2⟩

theorem sc_table : ∀ sc, sc < 48 →
    scriptElfAt (0x4d9 + 2 * sc) ++ scriptElfAt (0x4d8 + 2 * sc) =
      BitVec.ofNat 16 (sizeClassUnits sc) := by
  decide +kernel

theorem table_read {m : Memory} (h : RoData m) {sc : Nat} (hsc : sc < 48) :
    m.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * sc)) = BitVec.ofNat 16 (sizeClassUnits sc) ∧
    m.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * sc)) 2 = true := by
  have e0 : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + 0#64 =
      0x1000000#64 + BitVec.ofNat 64 (0x4d8 + 2 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have e1 : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + 1#64 =
      0x1000000#64 + BitVec.ofNat 64 (0x4d9 + 2 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  refine ⟨?_, canRead_of 2 _ (fun i hi => ?_)⟩
  · unfold Mem.read16
    rw [e0, e1, (h _ (by omega)).2.2, (h _ (by omega)).2.2]
    exact sc_table sc hsc
  · have e : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + BitVec.ofNat 64 i =
        0x1000000#64 + BitVec.ofNat 64 (0x4d8 + 2 * sc + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [e]
    exact ⟨(h _ (by omega)).1, (h _ (by omega)).2.1⟩

theorem units_le : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc ∧ sizeClassUnits sc ≤ 8191 := by
  decide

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

theorem t_ubfmLsr32 (u : State) (d n : BitVec 5) (sh : Nat) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hsh : sh < 32) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W32 .UBFM (.gpr d) (.gpr n) sh 31) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x >>> sh)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [execInstPure, evalBitfield, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx, Nat.mod_eq_of_lt hsh]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight]
  rw [Nat.mod_eq_of_lt (a := (x.toNat % 18446744073709551616) >>> sh)
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by have := x.isLt; omega))]
  try rw [Nat.mod_eq_of_lt (a := (x.toNat % 18446744073709551616) >>> sh)
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by have := x.isLt; omega))]

theorem t_orrLsr (u : State) (d n m : BitVec 5) (sh : Nat) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hsh : sh < 32) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr m) .LSR sh) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x ||| y >>> sh)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy, Nat.mod_eq_of_lt hsh]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (show x.toNat < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show y.toNat < 18446744073709551616 by omega)]
  rw [Nat.mod_eq_of_lt (a := y.toNat >>> sh) (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega))]
  try rw [Nat.mod_eq_of_lt (a := y.toNat >>> sh) (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega))]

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

theorem t_bic32 (u : State) (d n m : BitVec 5) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .BIC (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x &&& ~~~y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]
  done

theorem t_madd32 (u : State) (d n m : BitVec 5) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc3 .W32 .MADD (.gpr d) (.gpr n) (.gpr m) .xzr) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x * y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]
  done

theorem t_lsl2 (u : State) (d n : BitVec 5) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 30 29) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x <<< 2)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [execInstPure, evalBitfield, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx]
  done

theorem t_csinc32 (u : State) (d n : BitVec 5) (c : CondCode) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.condSelect .W32 .CSINC (.gpr d) (.gpr n) (.gpr n) c) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (if ConditionHolds c u.pstate then x else x + 1)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx]
  congr 1
  split
  · apply BitVec.eq_of_toNat_eq; simp
  · apply BitVec.eq_of_toNat_eq; simp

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

theorem t_lsl2n (u : State) (d n : BitVec 5) (a : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (ha : a * 4 < 2 ^ 32) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 30 29) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a * 4)), pc := u.pc + 4#64 } := by
  have e : BitVec.ofNat 64 a = BitVec.setWidth 64 (BitVec.ofNat 32 a) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [t_lsl2 u d n (BitVec.ofNat 32 a) (by rw [hx, e]) hd hn]
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 a <<< 2) = BitVec.ofNat 64 (a * 4) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [e2]
/-! ## The size class of the request (brute force over the requests that fit in place) -/

theorem deb_lt : ∀ i, i < 32 → (debruijn32Bytes.getD i 0#8).toNat < 32 := by decide

theorem dbIdx_lt (w : BitVec 32) : sizeClassDebruijnIdx w < 32 := by
  unfold sizeClassDebruijnIdx
  generalize (sizeClassBitSmearP2 w * 0x076be629#32) = z
  have := z.isLt
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem dbIdx_eq (w : BitVec 32) : BitVec.setWidth 64 ((sizeClassBitSmearP2 w * 0x076be629#32) >>> 27) =
      BitVec.ofNat 64 (sizeClassDebruijnIdx w) := by
  unfold sizeClassDebruijnIdx; apply BitVec.eq_of_toNat_eq
  generalize (sizeClassBitSmearP2 w * 0x076be629#32) = z
  have := z.isLt
  simp [Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem sw64 (u : Nat) (h : u < 2 ^ 32) : BitVec.ofNat 64 u = BitVec.setWidth 64 (BitVec.ofNat 32 u) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sx_small (c : Nat) (h : c < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 c) = BitVec.ofNat 64 c := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · simp [BitVec.msb_eq_decide]; omega

theorem units_le : ∀ i, i < 48 → sizeClassUnits i ≤ 8191 := by decide


/-! ## `set_size` instruction semantics -/

/-! ## The representation facts across `set_size`'s stores -/



/-! ## The in-place path -/

end Q812Re
end

section
-- module Solutions.Q851L.Q812.ReallocQb
/-!
# q812 `realloc` in place: the slot's region and `set_size`'s bytes (`Q812Rq`)

The bytes of slot `idx` of a group `g` (`InReg`, offsets `[12 + idx S, 12 + (idx + 1) S)`) lie in a
top group's mapping, off every other group's bookkeeping bytes and off every live block but the
slot's own one. `set_size` writes only such bytes (`ssW_y`); the reads of its memory (`ssMem`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

theorem rw_top {s : State} (hrep : MRep s st) {a : BitVec 64} (h : InTopGroup st a) :
    IsRw s.mem a := by
  obtain ⟨g0, hg0, hp, hr⟩ := h
  have hrw := ((hrep.2.2.2.1 g0 hg0).2.2.2.2.2.2.2.2.2.2.2.1 hp).2
  have e : g0.groupAddr + BitVec.ofNat 64 (a.toNat - g0.groupAddr.toNat) = a := by
    unfold InRange at hr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [← e]
  unfold InRange at hr
  exact hrw _ (by omega)

end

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
  rw [hmeq, add_ofNat_add]
  exact inMeta_of hsi hma (by omega)

end

end Q812Rq
end

section
-- module Solutions.Q851L.Q812.Extra3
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
-- module Solutions.Q851L.Q812.CoreFree6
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

theorem image_l3 : InImage (libcAddr + 3#64) := by
  have := libc_image (libc_in 0 3 (by omega))
  simpa using this

end Q812CF
end

section
-- module Solutions.Q851L.Q812.CoreFree7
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
  rw [add_ofNat_add, add_ofNat_add] at h
  have e := pg_eq hB hB' hT hT' (by omega) (by omega) h
  have hk : k = k' := by omega
  subst hk
  have hy : y = y' := by omega
  subst hy
  refine ⟨rfl, ?_⟩
  have := congrArg (fun a => a - BitVec.ofNat 64 y) h0
  simpa only [BitVec.add_sub_cancel] using this

/-! ## The store -/

end Q812CF
end

section
-- module Solutions.Q851L.Q812.Extra4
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

/-! ## `AvailNotLazy` under pure-state changes -/

end Q812X4
end

section
-- module Solutions.Q851L.Q812.L2Bridge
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
      rw [hmeq, add_ofNat_add]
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
        unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
      exact hbytes _ (fun ⟨e, he, _⟩ => by cases he)
        ((henv.1.2 auxv pairs.length 0 x1 hne).1 _ hin)
        (Or.inl ((henv.2 auxv pairs.length 0 x1 hne).1 _ hin))
    have hr : ∀ y, y + 8 ≤ 16 * (pairs.length + 1) →
        readLe s'.mem (auxv + BitVec.ofNat 64 y) 8 = readLe s.mem (auxv + BitVec.ofNat 64 y) 8 := by
      intro y hy
      apply readLe_congr
      intro j hj
      rw [add_ofNat_add]; exact hsame _ (by omega)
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
-- module Solutions.Q851L.Q812.Realloc3W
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

theorem SV.regs_eq {E u : State} {X SP : BitVec 64} {m : Memory} {v v' : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) (hv : ∀ j, v j = v' j) :
    SV E u X SP m v' ps O :=
  ⟨h.pc, h.sp, h.mem, fun j => (h.regs j).trans (hv j), h.fl, h.vregs, h.status, h.dit, h.tp,
    h.fpsr, h.excl, h.os, h.code⟩

/-- The view of an entry state. -/
theorem sv_entry (u : State) (hc : Q772.Code u.mem) (hr : u.status = .Running)
    (hd : u.dit = true) : SV u u u.pc u.sp u.mem (fun j => u.regs.read j) none u.os :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ hp => (by cases hp), rfl, hr, hd, rfl, rfl, rfl, rfl, hc⟩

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

theorem x_addi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n + BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Q812W2.addWC_add]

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
  · exact Q772.code_write64 _ (Q772.code_write64 _ (hS b).code (hw1 b))
      (Q772.rwN_write64 _ _ (hw2 b))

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

end mem

/-! ## Casting a view -/

theorem SV.cast {E u : State} {X SP X' SP' : BitVec 64} {m m' : Memory}
    {v v' : BitVec 5 → BitVec 64} {ps : Option PState} {O : LinuxOsState}
    (h : SV E u X SP m v ps O) (hX : X = X') (hSP : SP = SP') (hm : m = m')
    (hv : ∀ j, v j = v' j) : SV E u X' SP' m' v' ps O := by
  subst hX; subst hSP; subst hm; exact h.regs_eq hv

/-! ## Stack windows -/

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
-- module Solutions.Q851L.Q812.CoreFreeV4_1
/-!
# q812 `__libc_free` (Brief M): stepping tools

`gst0`: one instruction at the entry stack pointer (before the prologue, and the final `ret`), not
a stop since its pc is not the return address. `stSvc2`, `svK2`, `vmwaitRun2`, `munmapRun2`: the
`L2Kern`/`L2Sub`/`L2Wrap` runs with the stack pointer strictly below the entry's in place of a
bound on the return address (free's caller `realloc` returns to `0x100cfb0`), and the `vmlock`
word off the stack window in place of a bound on the stack pointer.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd)
open Q812L2

theorem nns0 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : pcv ≠ t.regs.read 30) (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ InMain pcv) :
    ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [hpc] at h1; exact hra h1
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction at a stack pointer at most the entry's, its pc not the return address. -/
theorem gst0 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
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
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) X o i eff (fun b _ => T b) hdec ha ho h4 hi (fun b => (hS b).good)
    (fun b => (hS b).pc)
    (fun b => nns0 (hS b).good.2.1 (hS b).pc (hra b) (by rw [(hS b).sp]; exact hle b) hpv) hx he hc h


end Q812CF4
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

theorem c_ls64 (x y : BitVec 64) :
    ConditionHolds .LS (fsub64 x y) = decide (x.toNat ≤ y.toNat) := by
  have e : x = y ↔ x.toNat = y.toNat := ⟨fun h => h ▸ rfl, BitVec.eq_of_toNat_eq⟩
  have h1 := Q812C.fsub64_c x y
  have h2 := Q812C.fsub64_z x y
  simp only [ConditionHolds] at *
  rw [h1, h2]
  by_cases h : x.toNat ≤ y.toNat
  · by_cases h' : x.toNat = y.toNat
    · simp [e.2 h']
    · have : ¬ y.toNat ≤ x.toNat := by omega
      simp [this, h]
  · have : y.toNat ≤ x.toNat := by omega
    have : x ≠ y := fun h'' => h (by subst h''; exact Nat.le_refl _)
    simp_all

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
-- module Solutions.Q851L.Q812.CoreFreeV4_10
/-!
# q812 `__libc_free` (Brief M): the entry checks and the prologue, `0x100b7d0`–`0x100b7f4`

`cbz x0` (not taken: `p ≠ 0`), `ands x5, x0, #0xf; b.eq` (taken: `p` is 16-aligned), then
`stp x29, x30, [sp, #-0x30]!; mov x29, sp; stp x19, x20, [sp, #0x10]; str x21, [sp, #0x20]`.
The first four instructions run at the entry stack pointer (`gst0`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A store at a stack pointer at most the entry's. -/
theorem gM0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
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
  refine gst0 hS hle hra o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- `stp x29, x30, [sp, #off]!` at the entry stack pointer. -/
theorem stpPre0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (hal : SP.toNat % 16 = 0)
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
  refine gM0 hS hle hra o _ X' (SP + off) _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stpPre _ _ (hal' b) (r1 b) (r2 b), (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stpPre _ _ _ (hS b).dit (hal' b) (r1 b) (r2 b), (hS b).sp]
  · exact Q772.code_write64 _ (Q772.code_write64 _ (hS b).code (hw1 b))
      (Q772.rwN_write64 _ _ (hw2 b))

end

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
-- module Solutions.Q851L.Q812.L2Mmap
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

attribute [local irreducible] sxtwV zx

end Q812L2
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_A
/-!
# q812 `__malloc_alloc_meta` (Brief R): the call's context and its stop

* `APre`, `APost`: the contract's pre- and postcondition (`ml2_allocMetaOk_v3`);
* `AC`: what both runs have at the entry;
* `QA`: the stop condition `ctCallOut_of_treach` asks;
* `finalA`: `QA` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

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

/-- The image stays loaded when every changed byte off the image was unmapped or not frozen,
and inside the image only the allocator's read-write static data changes. -/
theorem imageLoaded_img {s s' : State} (h : ImageLoaded s)
    (himg : ∀ a, InImage a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a ∧
      (¬ HeapStatic a → s'.mem.read8 a = s.mem.read8 a))
    (hfz : ∀ a, ¬ InImage a → ¬ Ag s.mem s'.mem a → ∀ q, s.mem.perm a = some q → q.frozen = false)
    (hrw : ∀ a, HeapStatic a → IsRw s.mem a) :
    ImageLoaded s' := by
  have key : ∀ a q, s.mem.perm a = some q → q.frozen = true → ¬ InGot a → Ag s.mem s'.mem a := by
    intro a q hq hf hg
    by_cases hi : InImage a
    · obtain ⟨h1, h2, h3⟩ := himg a hi
      refine ⟨h1, h2, h3 fun hs => ?_⟩
      have := (hrw a hs).1
      rw [this] at hq
      cases hq; exact absurd hf (by decide)
    · exact Classical.byContradiction fun hn => by
        have := hfz a hi hn q hq
        rw [hf] at this; cases this
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    by_cases hg : InGot (r.start + BitVec.ofNat 64 i)
    · obtain ⟨h1, h2, h3⟩ := himg _ (Q812W2.img_got hg)
      exact ⟨h1.trans a, Q812W2.mr_of h1 h2 b, (h3 (fun hs => heapStatic_not_got hs hg)).trans c⟩
    · have hg' := key _ _ a hfr hg
      exact ⟨hg'.1.trans a, Q812W2.mr_of hg'.1 hg'.2.1 b, hg'.2.2.trans c⟩
  · obtain ⟨a, b, c⟩ := h.2 i hi
    have hg : InGot (gotAddr + BitVec.ofNat 64 i) := by
      have hi' : i < 0x68 := hi
      unfold InGot
      rw [Q772.toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
      exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩
    obtain ⟨h1, h2, h3⟩ := himg _ (Q812W2.img_got hg)
    exact ⟨h1.trans a, Q812W2.mr_of h1 h2 b, (h3 (fun hs => heapStatic_not_got hs hg)).trans c⟩

theorem ctx_rw {m : Memory} {st : MallocngState} (h : CtxRep m st) {a : BitVec 64}
    (ha : HeapStatic a) : IsRw m a := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at ha
  rcases ha with ha | ha | ha
  · have hx : ∃ o, o < 0x3a0 ∧ a = 0x1011218#64 + BitVec.ofNat 64 o :=
      ⟨a.toNat - 0x1011218, by
        have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl; omega, by
        apply BitVec.eq_of_toNat_eq
        have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
        rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    obtain ⟨o, ho, rfl⟩ := hx
    have g8 : ∀ (c : Nat) (v : BitVec 64), U64At m (mallocCtxAddr + BitVec.ofNat 64 c) v →
        c ≤ o → o < c + 8 → IsRw m (0x1011218#64 + BitVec.ofNat 64 o) := by
      intro c v hu h1 h2
      have := (hu (o - c) (by simp [leBytes64]; omega)).1
      rwa [add_ofNat_add, show c + (o - c) = o by omega] at this
    have g4 : ∀ (c : Nat) (v : BitVec 32), U32At m (mallocCtxAddr + BitVec.ofNat 64 c) v →
        c ≤ o → o < c + 4 → IsRw m (0x1011218#64 + BitVec.ofNat 64 o) := by
      intro c v hu h1 h2
      have := (hu (o - c) (by simp [leBytes32]; omega)).1
      rwa [add_ofNat_add, show c + (o - c) = o by omega] at this
    have g1 : ∀ (c : Nat) (bs : List (BitVec 8)), BytesAt m (mallocCtxAddr + BitVec.ofNat 64 c) bs →
        c ≤ o → o < c + bs.length → IsRw m (0x1011218#64 + BitVec.ofNat 64 o) := by
      intro c bs hu h1 h2
      have := (hu (o - c) (by omega)).1
      rwa [add_ofNat_add, show c + (o - c) = o by omega] at this
    have z : mallocCtxAddr = mallocCtxAddr + BitVec.ofNat 64 0 := by simp
    by_cases o0 : o < 8
    · exact g8 0 _ (by rw [← z]; exact c1) (by omega) (by omega)
    by_cases o1 : o < 0xc
    · exact g4 8 _ c2 (by omega) (by omega)
    by_cases o2 : o < 0x10
    · exact g4 0xc _ c3 (by omega) (by omega)
    by_cases o3 : o < 0x18
    · exact g8 0x10 _ c4 (by omega) (by omega)
    by_cases o4 : o < 0x20
    · exact g8 0x18 _ c5 (by omega) (by omega)
    by_cases o5 : o < 0x28
    · exact g8 0x20 _ c6 (by omega) (by omega)
    by_cases o6 : o < 0x30
    · exact g8 0x28 _ c7 (by omega) (by omega)
    by_cases o7 : o < 0x38
    · exact g8 0x30 _ c8 (by omega) (by omega)
    by_cases o8 : o < 0x40
    · exact g8 0x38 _ c9 (by omega) (by omega)
    by_cases o9 : o < 0x48
    · exact g8 0x40 _ c10 (by omega) (by omega)
    by_cases o10 : o < 0x50
    · exact g8 0x48 _ c11 (by omega) (by omega)
    by_cases o11 : o < 0x1d0
    · exact g8 (0x50 + 8 * ((o - 0x50) / 8)) _ (c12 ((o - 0x50) / 8) (by omega)) (by omega)
        (by omega)
    by_cases o12 : o < 0x350
    · exact g8 (0x1d0 + 8 * ((o - 0x1d0) / 8)) _ (c13 ((o - 0x1d0) / 8) (by omega)) (by omega)
        (by omega)
    by_cases o13 : o < 0x370
    · exact g1 (0x350 + (o - 0x350)) _ (c14 (o - 0x350) (by omega)) (by omega) (by simp; omega)
    by_cases o14 : o < 0x390
    · exact g1 (0x370 + (o - 0x370)) _ (c15 (o - 0x370) (by omega)) (by omega) (by simp; omega)
    by_cases o15 : o < 0x391
    · exact g1 0x390 _ c16 (by omega) (by simp; omega)
    by_cases o16 : o < 0x398
    · exact g1 0x391 _ c17 (by omega) (by simp; omega)
    · exact g8 0x398 _ c18 (by omega) (by omega)
  · have hx : ∃ o, o < 4 ∧ a = mallocLockAddr + BitVec.ofNat 64 o :=
      ⟨a.toNat - 0x1011000, by
        have : (0x1011000#64 : BitVec 64).toNat = 0x1011000 := rfl; omega, by
        apply BitVec.eq_of_toNat_eq
        have : (0x1011000#64 : BitVec 64).toNat = 0x1011000 := rfl
        simp only [mallocLockAddr]; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    obtain ⟨o, ho, rfl⟩ := hx
    exact (c19 o (by simp [leBytes32]; omega)).1
  · have hx : ∃ o, o < 4 ∧ a = mallocReplacedAddr + BitVec.ofNat 64 o :=
      ⟨a.toNat - 0x1011004, by
        have : (0x1011004#64 : BitVec 64).toNat = 0x1011004 := rfl; omega, by
        apply BitVec.eq_of_toNat_eq
        have : (0x1011004#64 : BitVec 64).toNat = 0x1011004 := rfl
        simp only [mallocReplacedAddr]; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    obtain ⟨o, ho, rfl⟩ := hx
    exact (c20 o (by simp [leBytes32]; omega)).1

end

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_B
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
  ⟨W.isRw (hb i hi).1, by rw [W.rd _ (h i hi)]; exact (hb i hi).2⟩

/-! ## Ranges -/

/-! ## Carved `meta` slots -/

/-! ## The free ring without its head -/

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_C
/-!
# q812 `__malloc_alloc_meta` (Brief R): what the call keeps

The bytes `__malloc_alloc_meta` changes (`W`) lie off the groups' mappings and live blocks, in the
image only in `__malloc_context`'s first `0x50` bytes and its `brk` word, and off every group's
`meta`. Then the groups, the live blocks, `MAnon`, the `libc` words and the rest of the context
carry over (`keepParts`), and `CtxRep` follows from its mutable words (`ctxRep_mod`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag )

/-- The context's words at offset `o` lie in the context. -/
theorem ctx_word (o i : Nat) (h : o + i < 0x3a0) :
    InRange mallocCtxAddr 0x3a0 (mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  simp only [InRange, mallocCtxAddr]
  rw [add_ofNat_add, toNat_add_ofNat _ _ (by
    have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl; omega)]
  have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
  omega

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_H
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
open Q812CF4 (Ag gM0 stpPre0 sLd )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## Memory helpers -/

/-! ## The return -/

/-! ## The stop of a path without system calls -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem rw_frozen {m : Memory} {a : BitVec 64} (h : IsRw m a) {q : Perm} (hq : m.perm a = some q) :
    q.frozen = false := by
  rw [h.1] at hq; cases hq; rfl

end

end Q812AM3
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

/-- A store of `sz` bytes of `x b` at `ea` (no writeback). -/
theorem sSt (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.str sz rt addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, Q772.RwN (m b) ea sz.bytes)
    (hx : ∀ b, (S b).readReg64 rt = x b)
    (hcode : ∀ b, Q772.Code ((m b).writeSized sz ea (x b)))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP ((m b).writeSized sz ea (x b)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have cw : ∀ b, (S b).mem.canWrite ea sz.bytes = true := fun b => by
    rw [(hS b).mem]; exact Q772.canWrite_rw (hw b)
  refine stM hS hlt o _ (X + 4#64) SP (fun b => (m b).writeSized sz ea (x b)) [.memWrite ea sz.bytes]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write _ _) hcode h ha ho h4 hpv (by simp)
  · have e1 := (hS b).sp
    have e2 := (hS b).mem
    have cw' : (m b).canWrite ea sz.bytes = true := Q772.canWrite_rw (hw b)
    simp only [execInstPure, execStr, hal, hea b, e2, cw', Bool.not_true, Bool.false_eq_true, if_false,
      hx b, CpuState.setMem, CpuState.advancePC, (hS b).pc]
    rw [← e1]
  · have d : (S b).dit = true := (hS b).dit
    simp only [instEffects, d, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal, hea b, cw b, Bool.not_true, Bool.false_eq_true, if_false]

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
-- module Solutions.Q851L.Q812.AllocMetaV3_ZC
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

theorem mz_cells_in {m : Memory} {x a : BitVec 64} {n : Nat} (hu : m.perm a = none)
    (h : (a - x).toNat < n) :
    (m.mapZero x n).cells a = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := by
  unfold Mem.mapZero; dsimp only
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, hu]; exact ⟨h, rfl⟩)]

theorem mz_cells_out {m : Memory} {x a : BitVec 64} {n : Nat} (h : ¬ (a - x).toNat < n) :
    (m.mapZero x n).cells a = m.cells a := by
  unfold Mem.mapZero; dsimp only
  rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h' => h h'.1)]

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_ZL
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `brk` success tail

`b2Ok`: at `0x100bd28` after a successful `brk(C + 4096)` (`C = ctx.brk = brkCur`): `x1 = ctx`,
`x0 = 4096 >> 12 = 1`, `ctx.avail_meta_area_count := 1`, `ctx.brk := C + 4096`, `b 0x100bdcc`,
then `slowTail` with the new page `C` (`bArgs`), the reservations unchanged and `NR = [C, C + 4096)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag sLd )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem allPerm_get {m : Memory} {p : Option Perm → Bool} :
    ∀ (n : Nat) (a : BitVec 64), m.allPerm p a n = true →
      ∀ i, i < n → p (m.perm (a + BitVec.ofNat 64 i)) = true
  | 0, _, _, i, hi => absurd hi (by omega)
  | n + 1, a, h, i, hi => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := allPerm_get n _ h.2 i (by omega)
      rwa [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem canMap_none {m : Memory} {a : BitVec 64} {n : Nat} (h : m.canMap a n = true) {i : Nat}
    (hi : i < n) : m.perm (a + BitVec.ofNat 64 i) = none := by
  have := allPerm_get n a h i hi
  cases hp : m.perm (a + BitVec.ofNat 64 i) with
  | none => rfl
  | some q => rw [hp] at this; simp at this

theorem mapZ_out {m : Memory} {x a : BitVec 64} {n : Nat} (h : ¬ (a - x).toNat < n) :
    (m.mapZero x n).perm a = m.perm a ∧ (m.mapZero x n).vmMeta a = m.vmMeta a ∧
      (m.mapZero x n).read8 a = m.read8 a := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Mem.perm; rw [mz_cells_out h]
  · unfold Mem.vmMeta; rw [mz_cells_out h]
  · unfold Mem.read8; rw [mz_cells_out h]

theorem mapZ_in {m : Memory} {x a : BitVec 64} {n : Nat} (hu : m.perm a = none)
    (h : (a - x).toNat < n) :
    (m.mapZero x n).perm a = some Perm.rw ∧ (m.mapZero x n).vmMeta a = some VmMeta.defaultMeta ∧
      (m.mapZero x n).read8 a = 0#8 ∧ (m.mapZero x n).isLazyFree a = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Mem.perm; rw [mz_cells_in hu h]
  · unfold Mem.vmMeta; rw [mz_cells_in hu h]
  · unfold Mem.read8; rw [mz_cells_in hu h]
  · unfold Mem.isLazyFree; rw [mz_cells_in hu h]; rfl

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.CoreImplE
/-!
# q812 `__libc_malloc_impl` (Brief N): the inlined `enframe`

From `0x100caa0` (stride in `x4`) to the epilogue at `0x100cb90`: the offset `off` from the slot's
old header or the counter, reduced below the slack, the header bytes, the suffix bytes. Addresses
are `tA G S idx c`, byte `c` of the slot's region (from 4 bytes before the slot).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem tA_add (G : BitVec 64) (S idx c d : Nat) :
    tA G S idx c + BitVec.ofNat 64 d = tA G S idx (c + d) := by
  unfold tA; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

/-! ## Writes -/

theorem rw_wS {m : Memory} {a : BitVec 64} (sz : MemWidth) (ea x : BitVec 64) (h : IsRw m a) :
    IsRw (m.writeSized sz ea x) a := by
  cases sz <;> simp only [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64] <;>
    repeat (first | exact h | apply Q772.isRw_write8)

theorem rwN_tA {m : Memory} {G : BitVec 64} {S idx c n : Nat}
    (h : ∀ c, c < S → IsRw m (tA G S idx c)) (hc : c + n ≤ S) : Q772.RwN m (tA G S idx c) n :=
  fun i hi => by rw [tA_add]; exact h _ (by omega)

theorem tSm_le : ∀ x, x < 256 → x ≤ tSm x ∧ tSm x ≤ 2 * x := by decide

theorem tOff_le (o sl : Nat) (ho : o < 256) : tOff o sl ≤ sl ∧ tOff o sl ≤ o := by
  unfold tOff
  split
  · omega
  · have h1 := tSm_le sl (by omega)
    have h2 : o &&& tSm sl ≤ tSm sl := Nat.and_le_right
    have h3 : o &&& tSm sl ≤ o := Nat.and_le_left
    split <;> omega

theorem rr_wS {m : Memory} {G : BitVec 64} {S idx : Nat} (sz : MemWidth) (ea x : BitVec 64)
    (h : ∀ c, c < S → IsRw m (tA G S idx c)) : ∀ c, c < S → IsRw (m.writeSized sz ea x) (tA G S idx c) :=
  fun c hc => rw_wS sz ea x (h c hc)

theorem exW {P : Bool → (BitVec 5 → BitVec 64) → Prop} (h : ∀ b, ∃ w, P b w) :
    ∃ w : Bool → BitVec 5 → BitVec 64, ∀ b, P b (w b) :=
  ⟨fun b => Classical.choose (h b), fun b => Classical.choose_spec (h b)⟩

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A register write `d := x b` with flags `p b`, next pc `Y`, no effects. -/
theorem stRF {X : BitVec 64}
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
    · exact H.regs j, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp, H.fpsr,
    H.excl, H.os, H.code⟩

end

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplP
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 level 2, Brief N: the pure commit of a claimed slot (`Q812CI`)

`__libc_malloc_impl` hands out slot `idx` of group `gid`: its bit leaves `avail_mask` and the slot
becomes a user block with a fresh allocation id (`cmS`). Every invariant of the pure state that
`MInv_v3` asks for carries over (`StateInv`, from `MExtraExcept` also `MExtraInv` and
`NoEmptyTrimmed`, `MSep`), and the user blocks gain the new block (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-! ## Bits -/

theorem getLsbD_clr (x : BitVec 32) (idx j : Nat) (hidx : idx < 32) :
    (x &&& ~~~(1#32 <<< idx)).getLsbD j = (x.getLsbD j && !(decide (j = idx))) := by
  rw [BitVec.getLsbD_and]
  by_cases hj : j < 32
  · rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
    simp only [hj, decide_true, Bool.true_and]
    by_cases h : j = idx
    · subst h; simp
    · by_cases h2 : j < idx
      · simp [h, h2]
      · have : j - idx ≠ 0 := by omega
        simp [h, h2, BitVec.getLsbD_one, this]
  · have : x.getLsbD j = false := BitVec.getLsbD_of_ge x j (by omega)
    simp [this]

theorem clr_toNat_le (x : BitVec 32) (y : BitVec 32) : (x &&& y).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_left

theorem le_of_getLsbD {x : BitVec 32} {i : Nat} (h : x.getLsbD i = true) : 2 ^ i ≤ x.toNat := by
  rw [BitVec.getLsbD] at h
  exact Nat.ge_two_pow_of_testBit h

/-! ## The commit -/

theorem cmG_ne {gid idx : Nat} {sl : SlotStatus} {x : GroupDesc} (h : x.groupId ≠ gid) :
    cmG gid idx sl x = x := by
  unfold cmG; rw [if_neg h]

theorem clG_ne {gid idx : Nat} {x : GroupDesc} (h : x.groupId ≠ gid) : clG gid idx x = x := by
  unfold clG; rw [if_neg h]

theorem cmG_self (idx : Nat) (sl : SlotStatus) (x : GroupDesc) :
    cmG x.groupId idx sl x =
      { x with availMask := x.availMask &&& ~~~(1#32 <<< idx), slots := x.slots.set idx sl } := by
  unfold cmG; exact if_pos rfl

section fields
variable (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc)
theorem cmG_id : (cmG gid idx sl x).groupId = x.groupId := by unfold cmG; split <;> rfl
theorem cmG_sc : (cmG gid idx sl x).sc = x.sc := by unfold cmG; split <;> rfl
theorem cmG_mp : (cmG gid idx sl x).mapPages = x.mapPages := by unfold cmG; split <;> rfl
theorem cmG_nd : (cmG gid idx sl x).nestingDepth = x.nestingDepth := by unfold cmG; split <;> rfl
theorem cmG_addr : (cmG gid idx sl x).groupAddr = x.groupAddr := by unfold cmG; split <;> rfl
theorem cmG_li : (cmG gid idx sl x).lastIdx = x.lastIdx := by unfold cmG; split <;> rfl
theorem cmG_ai : (cmG gid idx sl x).activeIdx = x.activeIdx := by unfold cmG; split <;> rfl
theorem cmG_ps : (cmG gid idx sl x).parentSlot = x.parentSlot := by unfold cmG; split <;> rfl
theorem cmG_nb : (cmG gid idx sl x).nestedBytes = x.nestedBytes := by unfold cmG; split <;> rfl
theorem cmG_meta : (cmG gid idx sl x).metaAddr = x.metaAddr := by unfold cmG; split <;> rfl
theorem cmG_fm : (cmG gid idx sl x).freedMask = x.freedMask := by unfold cmG; split <;> rfl
theorem cmG_pm : (cmG gid idx sl x).prevMeta = x.prevMeta := by unfold cmG; split <;> rfl
theorem cmG_nm : (cmG gid idx sl x).nextMeta = x.nextMeta := by unfold cmG; split <;> rfl
theorem cmG_stride : (cmG gid idx sl x).stride = x.stride := by unfold cmG; split <;> rfl
theorem cmG_slotAddr (i : Nat) : (cmG gid idx sl x).slotAddr i = x.slotAddr i := by
  unfold GroupDesc.slotAddr; rw [cmG_stride, cmG_addr]
end fields

theorem map_cm {β : Type} {gid idx : Nat} {sl : SlotStatus} (φ : GroupDesc → β)
    (hφ : ∀ x, φ (cmG gid idx sl x) = φ x) (l : List GroupDesc) :
    (l.map (cmG gid idx sl)).map φ = l.map φ := by
  rw [List.map_map]; exact List.map_congr_left (fun x _ => hφ x)

theorem nodup_idx {α : Type} : ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length)
    (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: l, h, i, j, hi, hj, e => by
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
        exact absurd (e ▸ List.getElem_mem (by simp at hj; omega)) h.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
        exact absurd (e ▸ List.getElem_mem (by simp at hi; omega)) h.1
      | succ j =>
        simp only [List.getElem_cons_succ] at e
        have := nodup_idx h.2 (by simp at hi; omega) (by simp at hj; omega) e
        omega

/-- `claimSlot` in the `map` form. -/
theorem claim_eq {st : MallocngState} {gPos idx : Nat} {g : GroupDesc}
    (hg : st.groups[gPos]? = some g) (hn : (st.groups.map GroupDesc.groupId).Nodup) :
    claimSlot st gPos idx = { st with groups := st.groups.map (clG g.groupId idx) } := by
  unfold claimSlot
  congr 1
  obtain ⟨hp, hgp⟩ := List.getElem?_eq_some_iff.1 hg
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_modify, List.getElem_map]
  by_cases hj : gPos = j
  · subst hj; rw [if_pos rfl, hgp]; unfold clG; rw [if_pos rfl]
  · rw [if_neg hj, clG_ne]
    intro he
    have hj' : j < st.groups.length := by simpa using h2
    have e1 : (st.groups.map GroupDesc.groupId)[j]'(by simpa using hj') =
        (st.groups.map GroupDesc.groupId)[gPos]'(by simpa using hp) := by
      simp only [List.getElem_map]; rw [he, hgp]
    exact hj (nodup_idx hn _ _ e1).symm

/-! ## The claim's facts -/

/-! ## `StateInv` -/

theorem flatMap_map_congr' {α β : Type} (f : α → α) (φ : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, φ (f x) = φ x) → (l.map f).flatMap φ = l.flatMap φ
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.flatMap_cons]
    rw [h x (by simp), flatMap_map_congr' f φ l (fun y hy => h y (by simp [hy]))]

theorem filterMap_set_none {α β : Type} (φ : α → Option β) (y : α) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), φ (l[i]) = none →
      ∃ A B, l.filterMap φ = A ++ B ∧ (l.set i y).filterMap φ = A ++ (φ y).toList ++ B
  | [], _, hi, _ => by simp at hi
  | x :: l, 0, hi, h => by
    simp only [List.getElem_cons_zero] at h
    refine ⟨[], l.filterMap φ, by simp [h], ?_⟩
    cases hy : φ y <;> simp [hy]
  | x :: l, i + 1, hi, h => by
    simp only [List.getElem_cons_succ] at h
    obtain ⟨A, B, h1, h2⟩ := filterMap_set_none φ y l i (by simp at hi; omega) h
    cases hx : φ x with
    | none => exact ⟨A, B, by simp [hx, h1], by simp [hx, h2]⟩
    | some w => exact ⟨w :: A, B, by simp [hx, h1], by simp [hx, h2]⟩

/-! ## `MExtraInv`, `NoEmptyTrimmed`, regions, accounting, user blocks -/

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplG
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed slot's region

`GF`: a free slot `idx` of a group `g` of a well-formed, separated state. Its region
`[12 + idx S, 12 + (idx + 1) S)` lies in a top group's mapping, off every other group's bookkeeping
bytes, every `meta_area` page and every live block (copies of `Q812Rq.GX`'s lemmas for a free slot).
`grp_slot`, `mrep_cm`: the representation after a write confined to the region that makes the slot
the committed user slot.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

open Q812Rq (InReg rw_top metaIn)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem GF.F (X : GF env st rs L g idx) : GFacts g := gfacts (si_wf X.hsi g X.hg)

theorem GF.reg_lt (X : GF env st rs L g idx) :
    12 + idx * g.stride + g.stride ≤ fpLen g := by
  have F := X.F
  have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp
  omega

theorem GF.toNat (X : GF env st rs L g idx) {y : Nat} (hy : y < fpLen g) :
    (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
  toNat_add_ofNat _ _ (by have := X.F.bound; omega)

theorem GF.inj (X : GF env st rs L g idx) {y y' : Nat} (hy : y < fpLen g)
    (hy' : y' < fpLen g) (h : g.groupAddr + BitVec.ofNat 64 y = g.groupAddr + BitVec.ofNat 64 y') :
    y = y' := by
  have := congrArg BitVec.toNat h
  rw [X.toNat hy, X.toNat hy'] at this
  omega

theorem GF.fp (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) : InFp g a := by
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have := X.reg_lt
  unfold InFp InRange; rw [X.toNat (by omega)]; omega

theorem GF.top (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) :
    InTopGroup st a :=
  fp_top X.hsi _ g X.hg (Nat.lt_succ_self _) (X.fp ha)

theorem GF.sep (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) :
    ¬ env.others a ∧ ¬ InImage a := by
  have := X.hsep.1 a (Or.inl (X.top ha))
  exact ⟨this.2.2.1, this.2.2.2⟩

theorem GF.noMeta (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) :
    ¬ InMetaArea st a := by
  intro hm
  have h3 := X.hsep.2.2.1 a (X.top ha)
  rcases X.hsep.2.2.2.2.2.1 a hm with h | h
  · exact h3.1 h
  · exact h3.2 h

/-- No byte of a free slot's region is live. -/
theorem GF.live (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) : ¬ InLive L a := by
  obtain ⟨y, h1, h2, rfl⟩ := ha
  obtain ⟨h, hs⟩ := X.hfree
  have hsr : SR g idx (g.slots[idx]'X.hidx) y := ⟨h1, h2, fun o r hsl => by
    rw [hs] at hsl; simp [slotInt] at hsl⟩
  obtain ⟨hy, hn⟩ := SR_nix X.F X.hidx hsr
  exact (frame_noLive X.hsi X.hsep X.habs X.hg hy hn).1

/-- A byte of the slot's region is no bookkeeping byte (`NIX`) of another group. -/
theorem GF.other (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a)
    {g2 : GroupDesc} (hg2 : g2 ∈ st.groups) (hne : g2 ≠ g) {y2 : Nat} (hy2 : y2 < fpLen g2)
    (hn : NIX g2 y2) : a ≠ g2.groupAddr + BitVec.ofNat 64 y2 := by
  intro he
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have F2 := gfacts (si_wf X.hsi g2 hg2)
  have hl := X.reg_lt
  have t1 := X.toNat (y := y) (by omega)
  have t2 : (g2.groupAddr + BitVec.ofNat 64 y2).toNat = g2.groupAddr.toNat + y2 :=
    toNat_add_ofNat _ _ (by have := F2.bound; omega)
  rw [← he] at t2
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [t1]; omega
  have hfp2 : InFp g2 (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [t2]; omega
  rcases tri X.hsi X.hsep _ g g2 X.hg hg2 (Nat.lt_succ_self _) hfp hfp2 with e | e | e
  · exact hne e.symm
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp2
      · exact anc_fp X.hsi hcg hfp2
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom X.hsi hc
    have hin := (hiff _).1 hca
    unfold InSlotInt at hin; rw [t1] at hin
    by_cases hki : k = idx
    · subst hki; obtain ⟨h, hs⟩ := X.hfree; rw [hs] at hsk; cases hsk
    · exact slot_region_nat hbk h1 h2 hki ⟨by omega, by omega⟩
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp
      · exact anc_fp X.hsi hcg hfp
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom X.hsi hc
    have hin := (hiff _).1 hca
    unfold InSlotInt at hin; rw [t2] at hin
    exact hn k hk o c.nestedBytes (by rw [hsk]; rfl) ⟨by omega, by omega⟩

/-- A byte of `g` outside the slot's region is not in it. -/
theorem GF.self (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a)
    {y2 : Nat} (hy2 : y2 < fpLen g)
    (hout : y2 < 12 + idx * g.stride ∨ 12 + idx * g.stride + g.stride ≤ y2) :
    a ≠ g.groupAddr + BitVec.ofNat 64 y2 := by
  intro he
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have := X.reg_lt
  have := X.inj (by omega) hy2 he
  omega

theorem GF.idx32 (X : GF env st rs L g idx) : idx < 32 := by
  have := X.F.len
  have := X.hidx
  obtain ⟨_, _, _, _, _, h, _⟩ := si_wf X.hsi g X.hg
  omega

end

/-! ## The group after a write confined to one slot's region -/

theorem grp_slot {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g) {idx : Nat}
    (hidx : idx < g.slots.length) (sl : SlotStatus)
    (hb' : ∀ y, (y < fpLen g ∧ (y < 12 + idx * g.stride ∨ 12 + idx * g.stride + g.stride ≤ y)) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y))
    (hnew : SlotRep m' g sl idx)
    (hold : GroupRep m g) : GroupRep m' { g with slots := g.slots.set idx sl } := by
  have hS := F.stride
  have hfp := F.fp
  have hlen := F.len
  have hend : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride :=
    mul_succ_le (show idx < g.lastIdx + 1 by omega)
  have hst : ({ g with slots := g.slots.set idx sl } : GroupDesc).stride = g.stride := rfl
  dsimp only [GroupRep] at hold ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hold
  refine ⟨bytesAt_off0 hp _ hm (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_off hp _ hm 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_off hp _ hm 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    bytesAt_off hp _ hm 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4,
    bytesAt_off hp _ hm 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_off hp _ hm 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by rw [len_leBytes64] at hi; exact ⟨by omega, Or.inl (by omega)⟩) h7,
    isRw_tr hp h8, ?_, rwAt_tr hp h10, ?_, ?_, ?_⟩
  · rw [hb' 8 ⟨by omega, Or.inl (by omega)⟩]; exact h9
  · intro j hj
    have hj' : j < g.slots.length := by simpa using hj
    rw [List.getElem_set]
    split
    · rename_i hij
      subst hij
      exact hnew
    · rename_i hij
      refine slotRep_tr hp F hj' (fun y hy => hb' y ⟨(SR_nix F hj' hy).1, ?_⟩) (h11 j hj')
      obtain ⟨y1, y2, -⟩ := hy
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have := mul_succ_le (S := g.stride) h; omega
      · have := mul_succ_le (S := g.stride) h; omega
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    refine ⟨bytesAt_off hp _ hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
    simp at hi; subst hi; simp only [Nat.add_zero, hst]
    exact ⟨by have := F.top hpos; omega, Or.inr (by omega)⟩
  · intro h0 hlt
    have hlt' := hlt
    rw [hst] at hlt'
    refine bytesAt_off hp _ hb' _ (fun i hi => ?_) (h13 h0 hlt)
    simp at hi; subst hi; simp only [Nat.add_zero, hst]
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact ⟨by omega, Or.inr (by omega)⟩

theorem fmeta_cl (st : MallocngState) (gid idx : Nat) (i : Nat) :
    Q812Rq.fmeta { st with groups := st.groups.map (clG gid idx) } i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups.map (clG gid idx)).find? _ with
    | some x => x.metaAddr | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x => x.groupId == i) ∘ clG gid idx) = (fun x => x.groupId == i) := by
    funext x; unfold clG; simp only [Function.comp]; split <;> rfl
  rw [this]
  cases st.groups.find? (fun x => x.groupId == i) with
  | none => rfl
  | some x => unfold clG; simp only [Option.map_some]; split <;> rfl

theorem activeHead_cl (st : MallocngState) (gid idx : Nat) (sc : Nat) :
    activeHeadMeta { st with groups := st.groups.map (clG gid idx) } sc = activeHeadMeta st sc := by
  have := fmeta_cl st gid idx
  unfold Q812Rq.fmeta at this
  unfold activeHeadMeta
  show (match (st.activeRings.getD sc []).head? with
    | none => 0#64
    | some gid' => match (st.groups.map (clG gid idx)).find? (fun g : GroupDesc => g.groupId == gid') with
      | some g => g.metaAddr | none => 0#64) = _
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i => exact this i

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplF
/-!
# q812 `__libc_malloc_impl` (Brief N): the slot `enframe` writes

`enM` writes only bytes of the slot's region, keeps permissions and VM metadata (`Wrote`), and
leaves the slot laid out as the user slot of `req` bytes at offset `off` (`SlotRep`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

theorem tA_subN (G : BitVec 64) (S idx c d : Nat) (h : d ≤ c) :
    tA G S idx c - BitVec.ofNat 64 d = tA G S idx (c - d) := by
  have : tA G S idx c = tA G S idx (c - d) + BitVec.ofNat 64 d := by
    rw [tA_add]; congr 1; omega
  rw [this]; bv_omega

theorem slot_tA {g : GroupDesc} {G : BitVec 64} {Z : Nat} (hG : g.groupAddr = G) (hZ : g.stride = Z)
    (idx : Nat) : g.slotAddr idx = tA G Z idx 4 := by
  unfold GroupDesc.slotAddr tA; rw [hG, hZ]; congr 2; omega

theorem wrote_wS {m : Memory} {G : BitVec 64} {Z idx : Nat} (sz : MemWidth) (hsz : sz ≠ .X64)
    (x : BitVec 64) {c0 : Nat} (hc0 : c0 + sz.bytes ≤ Z) (hrw : ∀ c, c < Z → IsRw m (tA G Z idx c)) :
    Q772.Wrote (RegA G Z idx) m (m.writeSized sz (tA G Z idx c0) x) := by
  have hin : Q772.InSet (RegA G Z idx) (tA G Z idx c0) sz.bytes :=
    fun i hi => ⟨c0 + i, by omega, (tA_add _ _ _ _ _)⟩
  have hn : Q772.RwN m (tA G Z idx c0) sz.bytes := rwN_tA hrw hc0
  cases sz
  · exact Q772.Wrote.w8 _ ⟨c0, by simp [MemWidth.bytes] at hc0; omega, rfl⟩ (hrw c0 (by simp [MemWidth.bytes] at hc0; omega))
  · simp only [Mem.writeSized, Mem.write16]
    exact ((Q772.Wrote.refl _ m).next hin hn (i := 0) (by decide) _).next hin hn (i := 1) (by decide) _
  · exact Q772.Wrote.w32 _ hin hn
  · exact absurd rfl hsz

theorem wrote_enM {m : Memory} {G : BitVec 64} {Z idx req off : Nat}
    (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (hrw : ∀ c, c < Z → IsRw m (tA G Z idx c)) :
    Q772.Wrote (RegA G Z idx) m (enM G Z idx req off m) := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  have b8 : MemWidth.B8.bytes = 1 := rfl
  have h16 : MemWidth.H16.bytes = 2 := rfl
  have h32 : MemWidth.W32.bytes = 4 := rfl
  have w1 : Q772.Wrote (RegA G Z idx) m (tM1 G Z idx off m) ∧
      ∀ c, c < Z → IsRw (tM1 G Z idx off m) (tA G Z idx c) := by
    unfold tM1; split
    · exact ⟨Q772.Wrote.refl _ _, hrw⟩
    · refine ⟨((wrote_wS .B8 (by decide) _ (by omega) hrw).trans
        (wrote_wS .H16 (by decide) _ (by omega) (rr_wS _ _ _ hrw))).trans
        (wrote_wS .B8 (by decide) _ (by omega) (rr_wS _ _ _ (rr_wS _ _ _ hrw))), ?_⟩
      exact rr_wS _ _ _ (rr_wS _ _ _ (rr_wS _ _ _ hrw))
  obtain ⟨w1, r1⟩ := w1
  have w2 : Q772.Wrote (RegA G Z idx) m (tM2 G Z idx off (tM1 G Z idx off m)) :=
    (w1.trans (wrote_wS .B8 (by decide) _ (by omega) r1)).trans
      (wrote_wS .H16 (by decide) _ (by omega) (rr_wS _ _ _ r1))
  have r2 : ∀ c, c < Z → IsRw (tM2 G Z idx off (tM1 G Z idx off m)) (tA G Z idx c) :=
    rr_wS _ _ _ (rr_wS _ _ _ r1)
  have w3 : Q772.Wrote (RegA G Z idx) m (tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off m))) ∧
      ∀ c, c < Z → IsRw (tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off m))) (tA G Z idx c) := by
    unfold tM3; split
    · exact ⟨w2, r2⟩
    · split
      · exact ⟨w2.trans (wrote_wS .B8 (by decide) _ (by omega) r2), rr_wS _ _ _ r2⟩
      · refine ⟨((w2.trans (wrote_wS .B8 (by decide) _ (by omega) r2)).trans
          (wrote_wS .B8 (by decide) _ (by omega) (rr_wS _ _ _ r2))).trans
          (wrote_wS .W32 (by decide) _ (by omega) (rr_wS _ _ _ (rr_wS _ _ _ r2))), ?_⟩
        exact rr_wS _ _ _ (rr_wS _ _ _ (rr_wS _ _ _ r2))
  obtain ⟨w3, r3⟩ := w3
  unfold enM tM4
  exact w3.trans (wrote_wS .B8 (by decide) _ (by omega) r3)

theorem regA_in {g : GroupDesc} {idx : Nat} {a : BitVec 64} (h : RegA g.groupAddr g.stride idx a) :
    Q812Rq.InReg g idx a := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨12 + idx * g.stride + c, by omega, by omega, rfl⟩

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplA
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim's `avail_mask` write

The inline claim stores the head group's new `avail_mask` (the old one minus its lowest bit) at
`meta + 24`. Those four bytes are no other representation byte: the `meta` records are 40-byte
slots `base + 24 + 40 k` of page-aligned `meta_area` pages, so they miss every other `meta`
record, every free `meta`'s 16 bytes, every page's 20-byte header, the context (in the image) and
every group's footprint (in a top group's mapping, apart from the `meta_area` pages).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-- Two addresses in page-aligned pages, at in-page offsets, are equal only in the same page at
the same offset. -/
theorem page_eq {b1 b2 : BitVec 64} {o1 o2 : Nat} (h1 : b1.toNat % 4096 = 0)
    (h2 : b2.toNat % 4096 = 0) (hb1 : b1.toNat + 4096 ≤ 2 ^ 48) (hb2 : b2.toNat + 4096 ≤ 2 ^ 48)
    (ho1 : o1 < 4096) (ho2 : o2 < 4096)
    (e : b1 + BitVec.ofNat 64 o1 = b2 + BitVec.ofNat 64 o2) : b1 = b2 ∧ o1 = o2 := by
  have := congrArg BitVec.toNat e
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  have hb : b1.toNat = b2.toNat := by omega
  exact ⟨BitVec.eq_of_toNat_eq hb, by omega⟩

/-- A carved `meta` record: `base + 24 + 40 k` of a `meta_area` page. -/
theorem meta_geom {st : MallocngState} (hsi : StateInv st) {M : BitVec 64}
    (h : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, M = ma.base + BitVec.ofNat 64 (24 + 40 * k)) :
    ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  have := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at this
  exact ⟨ma, hma, k, by omega, rfl, this.2.1, this.2.2.2.1⟩

theorem grp_meta {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ x.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 := by
  obtain ⟨_, _, h, _⟩ := si_wf hsi x hx
  exact meta_geom hsi h

/-- An `avail_mask` byte of `M` is byte `y < 40` of the `meta` record `M'` only if `M' = M`. -/
theorem avB_meta {st : MallocngState} (hsi : StateInv st) {M M' a : BitVec 64}
    (hM : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (hM' : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M' = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (ha : AvB M a) {y : Nat} (hy : y < 40) (e : a = M' + BitVec.ofNat 64 y) : M' = M := by
  obtain ⟨ma, -, k, hk, rfl, p1, q1⟩ := hM
  obtain ⟨ma', -, k', hk', rfl, p2, q2⟩ := hM'
  obtain ⟨j, hj, rfl⟩ := ha
  rw [add_ofNat_add, add_ofNat_add] at e
  obtain ⟨eb, eo⟩ := page_eq p1 p2 q1 q2 (by omega) (by omega) e
  rw [eb]; congr 2; omega

/-- An `avail_mask` byte is no `meta_area` header byte. -/
theorem avB_hdr {st : MallocngState} (hsi : StateInv st) {M a : BitVec 64}
    (hM : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (ha : AvB M a) {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 24)
    (e : a = ma.base + BitVec.ofNat 64 y) : False := by
  obtain ⟨ma1, -, k, hk, rfl, p1, q1⟩ := hM
  obtain ⟨j, hj, rfl⟩ := ha
  have := si_metaAreas hsi ma hma
  unfold PURE_USER_VA_LIMIT at this
  rw [add_ofNat_add] at e
  obtain ⟨-, eo⟩ := page_eq p1 this.2.1 q1 this.2.2.2.1 (by omega) (by omega) e
  omega

/-- An `avail_mask` byte is no byte of a free `meta`'s two links. -/
theorem avB_free {st : MallocngState} (hsi : StateInv st) {M a : BitVec 64}
    (hM : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (ha : AvB M a) {f : BitVec 64} (hf : f ∈ st.freeMetaRing) {y : Nat} (hy : y < 16)
    (e : a = f + BitVec.ofNat 64 y) : False := by
  obtain ⟨ma1, -, k, hk, rfl, p1, q1⟩ := hM
  obtain ⟨ma', -, k', hk', rfl, p2, q2⟩ := meta_geom hsi (si_freeMeta hsi f hf).2
  obtain ⟨j, hj, rfl⟩ := ha
  rw [add_ofNat_add, add_ofNat_add] at e
  obtain ⟨-, eo⟩ := page_eq p1 p2 q1 q2 (by omega) (by omega) e
  omega

/-- An `avail_mask` byte lies in a `meta_area` page. -/
theorem avB_in {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {a : BitVec 64} (ha : AvB g.metaAddr a) : InMetaArea st a := by
  obtain ⟨j, hj, rfl⟩ := ha
  exact Q812Rq.metaIn hsi hg (by omega)

/-- `GroupRep` after a write of the `avail_mask` only. -/
theorem groupRep_av {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → NIX g y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 → (y < 24 ∨ 28 ≤ y) →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y))
    {av : BitVec 32} (hav : U32At m' (g.metaAddr + 24#64) av)
    (h : GroupRep m g) : GroupRep m' { g with availMask := av } := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hb' : ∀ y, (y < fpLen g ∧ NIX g y) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  have hm' : ∀ y, (y < 40 ∧ (y < 24 ∨ 28 ≤ y)) →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y) :=
    fun y hy => hm y hy.1 hy.2
  have hfp := F.fp
  have hS := F.stride
  refine ⟨bytesAt_off0 hp _ hm' (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_off hp _ hm' 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_off hp _ hm' 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    hav,
    bytesAt_off hp _ hm' 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_off hp _ hm' 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by
      rw [len_leBytes64] at hi; exact ⟨by omega, nix_lt12 (by omega)⟩) h7,
    isRw_tr hp h8, ?_, rwAt_tr hp h10, ?_, ?_, ?_⟩
  · rw [hb 8 (by omega) (nix_lt12 (by omega))]; exact h9
  · intro idx hidx
    exact slotRep_tr hp F hidx (fun y hy => hb y (SR_nix F hidx hy).1 (SR_nix F hidx hy).2)
      (h11 idx hidx)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    refine ⟨bytesAt_off hp _ hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
    simp at hi; subst hi; simp only [Nat.add_zero]
    have := F.top hpos
    exact ⟨by unfold GroupDesc.stride at *; dsimp only at *; omega, nix_end F⟩
  · intro h0 hlt
    refine bytesAt_off hp _ hb' _ (fun i hi => ?_) (h13 h0 hlt)
    simp at hi; subst hi; simp only [Nat.add_zero]
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact ⟨by omega, nix_end F⟩

/-- A footprint byte of a group is no `meta_area` byte. -/
theorem fp_noMeta {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    (hsi : StateInv st) (hsep : MSep env st rs) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat}
    (hy : y < fpLen x) : ¬ InMetaArea st (x.groupAddr + BitVec.ofNat 64 y) := by
  intro hm
  have F := gfacts (si_wf hsi x hx)
  have hfp : InFp x (x.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [toNat_add_ofNat _ _ (by have := F.bound; omega)]; omega
  have ht := fp_top hsi _ x hx (Nat.lt_succ_self _) hfp
  have h3 := hsep.2.2.1 _ ht
  rcases hsep.2.2.2.2.2.1 _ hm with h | h
  · exact h3.1 h
  · exact h3.2 h

theorem si_metas {st : MallocngState} (hsi : StateInv st) :
    (st.groups.map GroupDesc.metaAddr).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

/-- `MRep` after the inline claim's `avail_mask` store. -/
theorem mrep_av {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {s : State}
    {m' : Memory} {gPos idx : Nat} {g : GroupDesc} (hsi : StateInv st) (hsep : MSep env st rs)
    (hgp : st.groups[gPos]? = some g) (hrep : MRep s st) (hp : PV s.mem m')
    (hun : ∀ a, ¬ AvB g.metaAddr a → m'.read8 a = s.mem.read8 a)
    (hnew : U32At m' (g.metaAddr + 24#64) (g.availMask &&& ~~~(1#32 <<< idx))) :
    MRep { s with mem := m' } (claimSlot st gPos idx) := by
  have hg : g ∈ st.groups := List.mem_of_getElem? hgp
  have gM := grp_meta hsi hg
  rw [claim_eq hgp (si_ids hsi)]
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
  have hnotS : ∀ a, AvB g.metaAddr a → ¬ HeapStatic a := fun a ha hs => by
    have hm := avB_in hsi hg ha
    have := (hsep.1 a (Or.inr (Or.inl hm))).2.2.2
    exact this (heapStatic_image hs)
  have hstat : ∀ a, HeapStatic a → m'.read8 a = s.mem.read8 a :=
    fun a ha => hun a (fun h => hnotS a h ha)
  have hctx' : CtxRep m' st := by
    have := ctxRep_tr hp hstat hctx
    exact this
  refine ⟨?_, fun ma hma => ?_, fun i hi => ?_, fun y hy => ?_,
    fun i hi => by rw [(hp _).1]; exact hav i hi, hb1, hb2⟩
  · have c := hctx'
    dsimp only [CtxRep] at c ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20⟩ := c
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
      fun sc hsc => by rw [activeHead_cl]; exact c12 sc hsc,
      c13, c14, c15, c16, c17, c18, c19, c20⟩
  · have hQ : ∀ y, y < 24 →
        m'.read8 (ma.base + BitVec.ofNat 64 y) = s.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => hun _ (fun ha => avB_hdr hsi gM ha hma hy rfl)
    obtain ⟨h1, h2, h3, h4⟩ := hmas ma hma
    exact ⟨rwAt_tr hp h1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (h3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32] at hi; omega) h4⟩
  · have hx : st.freeMetaRing[i] ∈ st.freeMetaRing := List.getElem_mem hi
    have hQ : ∀ y, y < 16 → m'.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) =
        s.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) :=
      fun y hy => hun _ (fun ha => avB_free hsi gM ha hx hy rfl)
    obtain ⟨h1, h2⟩ := hfree i hi
    exact ⟨bytesAt_off0 hp _ hQ (fun j hj => by rw [len_leBytes64] at hj; omega) h1,
      bytesAt_off hp _ hQ 8 (fun j hj => by rw [len_leBytes64] at hj; omega) h2⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have F := gfacts (si_wf hsi x hx)
    have hb : ∀ y, y < fpLen x → NIX x y →
        m'.read8 (x.groupAddr + BitVec.ofNat 64 y) = s.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) :=
      fun y hy _ => hun _ (fun ha => fp_noMeta hsi hsep hx hy (by
        have := avB_in hsi hg ha; exact this))
    by_cases hxg : x.groupId = g.groupId
    · have := nodup_map_inj (si_ids hsi) hx hg hxg
      subst this
      unfold clG; rw [if_pos rfl]
      refine groupRep_av hp F hb (fun y hy hy' => hun _ (fun ha => ?_)) hnew (hgroups x hx)
      obtain ⟨j, hj, e⟩ := ha
      obtain ⟨ma, -, k, hk, e1, p1, q1⟩ := gM
      rw [e1, add_ofNat_add, add_ofNat_add] at e
      have := congrArg BitVec.toNat e
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
    · rw [clG_ne hxg]
      refine groupRep_tr hp F hb (fun y hy => hun _ (fun ha => hxg ?_)) (hgroups x hx)
      have := avB_meta hsi gM (grp_meta hsi hx) ha hy rfl
      have := nodup_map_inj (si_metas hsi) hx hg this
      rw [this]

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplD
/-!
# q812 `__libc_malloc_impl` (Brief N): `MBody` across a new mapping

`Mo m m'`: every byte mapped in `m` keeps its cell in `m'` (what a non-fixed `mmap` does:
`mapZero` changes only unmapped cells). `mbody_mo`: the allocator's representation survives it.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

section
variable {m m' : Memory}

theorem Mo.perm (h : Mo m m') {a : BitVec 64} (ha : (m.perm a).isSome) : m'.perm a = m.perm a := by
  unfold Mem.perm; rw [h a ha]

theorem Mo.rd (h : Mo m m') {a : BitVec 64} (ha : (m.perm a).isSome) : m'.read8 a = m.read8 a := by
  unfold Mem.read8; rw [h a ha]

theorem Mo.mr (h : Mo m m') {a : BitVec 64} (ha : (m.perm a).isSome) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable; rw [h a ha]

theorem isSome_of_rw {a : BitVec 64} (ha : IsRw m a) : (m.perm a).isSome := by
  rw [ha.1]; rfl

theorem Mo.isRw (h : Mo m m') {a : BitVec 64} (ha : IsRw m a) : IsRw m' a := by
  have hs := isSome_of_rw ha
  unfold IsRw at *; rw [h.perm hs, h.mr hs]; exact ha

end

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplQ
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed state `claimSlot`

`claimSlot st gPos idx` (in the `map clG` form `clS`) differs from `st` only in one group's
`avail_mask`: every region, the user blocks, the physical bytes and the counts are the same, so
`MSep`, `MAbs`, `MAnon`, `AvailInReserve`, `RegionsMapped`, `MetaAccounted`, `FlightOk` and
`MStart` carry over both ways.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

section
variable {gid idx : Nat} {x : GroupDesc}

theorem clG_id : (clG gid idx x).groupId = x.groupId := by unfold clG; split <;> rfl
theorem clG_addr : (clG gid idx x).groupAddr = x.groupAddr := by unfold clG; split <;> rfl
theorem clG_mp : (clG gid idx x).mapPages = x.mapPages := by unfold clG; split <;> rfl
theorem clG_meta : (clG gid idx x).metaAddr = x.metaAddr := by unfold clG; split <;> rfl
theorem clG_slots : (clG gid idx x).slots = x.slots := by unfold clG; split <;> rfl
theorem clG_stride : (clG gid idx x).stride = x.stride := by unfold clG; split <;> rfl
theorem clG_slotAddr (i : Nat) : (clG gid idx x).slotAddr i = x.slotAddr i := by
  unfold GroupDesc.slotAddr; rw [clG_addr, clG_stride]
end

theorem mem_cl {st : MallocngState} {gid idx : Nat} {y : GroupDesc} (hy : y ∈ (clS st gid idx).groups) :
    ∃ x ∈ st.groups, clG gid idx x = y := List.mem_map.1 hy

theorem cl_mem {st : MallocngState} {gid idx : Nat} {x : GroupDesc} (hx : x ∈ st.groups) :
    clG gid idx x ∈ (clS st gid idx).groups := List.mem_map_of_mem hx

theorem top_cl {st : MallocngState} {gid idx : Nat} {a : BitVec 64} :
    InTopGroup (clS st gid idx) a ↔ InTopGroup st a := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := mem_cl hy
    rw [clG_mp, clG_addr] at *
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨_, cl_mem hx, by rw [clG_mp]; exact h1, by rw [clG_mp, clG_addr]; exact h2⟩

theorem reg_cl {st : MallocngState} {gid idx : Nat} {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion (clS st gid idx) rs a ↔ InMRegion st rs a := by
  unfold InMRegion; rw [top_cl]; exact Iff.rfl

theorem msep_cl {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {gid idx : Nat} :
    MSep env (clS st gid idx) rs ↔ MSep env st rs := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_cl.2 ha), fun x1 hx1 x2 hx2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_cl.2 ha), h4, h5, h6, h7, h8⟩
    have := h2 _ (cl_mem hx1) _ (cl_mem hx2) (by rw [clG_mp]; exact p1) (by rw [clG_mp]; exact p2)
      (by rw [clG_id, clG_id]; exact hid) a (by rw [clG_mp, clG_addr]; exact r1)
    rw [clG_mp, clG_addr] at this; exact this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_cl.1 ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_cl.1 ha), h4, h5, h6, h7, h8⟩
    obtain ⟨x1, hx1, rfl⟩ := mem_cl hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_cl hy2
    rw [clG_mp] at p1 p2; rw [clG_id, clG_id] at hid; rw [clG_mp, clG_addr] at r1 ⊢
    exact h2 x1 hx1 x2 hx2 p1 p2 hid a r1

theorem ub_cl (st : MallocngState) (gid idx : Nat) : userBlocks (clS st gid idx) = userBlocks st := by
  rw [Q812Rq.ub_eq, Q812Rq.ub_eq]
  show List.flatMap Q812Rq.UB (st.groups.map _) = _
  rw [List.flatMap_map]
  congr 1; funext x
  unfold Q812Rq.UB; rw [clG_slots]
  congr 1; funext y
  rcases y with ⟨sl, i⟩
  cases sl <;> simp only [clG_slotAddr]

theorem mabs_cl {st : MallocngState} {gid idx : Nat} {L : Live} :
    MAbs (clS st gid idx) L ↔ MAbs st L := by
  unfold MAbs; rw [ub_cl]

theorem manon_cl {s : State} {st : MallocngState} {gid idx : Nat} :
    MAnon s (clS st gid idx) ↔ MAnon s st := by
  constructor
  · intro h x hx hm i hi
    have := h _ (cl_mem hx) (by rw [clG_mp]; exact hm) i (by rw [clG_mp]; exact hi)
    rwa [clG_addr] at this
  · intro h y hy hm i hi
    obtain ⟨x, hx, rfl⟩ := mem_cl hy
    rw [clG_mp] at hm hi; rw [clG_addr]
    exact h x hx hm i hi

theorem len_cl (st : MallocngState) (gid idx : Nat) :
    (clS st gid idx).groups.length = st.groups.length := by
  unfold clS; simp

theorem metas_cl (st : MallocngState) (gid idx : Nat) :
    (clS st gid idx).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
  unfold clS; rw [List.map_map]; exact List.map_congr_left (fun x _ => clG_meta)

theorem flight_cl {st : MallocngState} {gid idx : Nat} {fl : List (BitVec 64)} :
    FlightOk (clS st gid idx) fl ↔ FlightOk st fl := by
  unfold FlightOk; rw [metas_cl]; exact Iff.rfl

theorem mstart_cl {env : HeapEnv} {L : Live} {s : State} {st : MallocngState} {gid idx : Nat} :
    MStart env L (clS st gid idx) s ↔ MStart env L st s := Iff.rfl

/-- `MBody` of `st` and of its claimed state with the same memory facts, apart from `MRep`. -/
theorem mbody_cl {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s : State} {gid idx : Nat} :
    MBody env L (clS st gid idx) rs fl s ↔
      MRep s (clS st gid idx) ∧ MSep env st rs ∧ MAbs st L ∧ HeapLive env L s ∧ MStart env L st s ∧
      MAnon s st ∧ OthersMapped env s ∧ AvailInReserve st rs ∧ RegionsMapped s st rs ∧
      101 * st.metaAreas.length = st.groups.length + st.freeMetaRing.length + st.availMetaCount + fl.length ∧
      FlightOk st fl ∧
      s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 := by
  unfold MBody
  rw [msep_cl, mabs_cl, mstart_cl, manon_cl, flight_cl, len_cl]
  exact Iff.rfl

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplR
/-!
# q812 `__libc_malloc_impl` (Brief N): the slotted path's post

From the claimed state (`MBody` of `claimSlot st gPos idx`, after the inline claim or
`alloc_slot`), the commit `cmS` of the slot as `req` bytes at offset `off`, with `enframe`'s
writes: `MInvZ_v3` for `L ++ [(p, req)]` with the request's costs taken from the credits, and
`FreshBlock` for `p`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

theorem isLazy_eq (m : Memory) (a : BitVec 64) :
    m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := by
  unfold Mem.isLazyFree Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isLazy_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  rw [isLazy_eq, isLazy_eq, h]

/-- `AvailNotLazy` depends on memory only through the VM metadata, and on the pure state only
through the uncarved `meta_area` pages. -/
theorem anl_vm {s s' : State} {st st' : MallocngState} (hv : ∀ a, s'.mem.vmMeta a = s.mem.vmMeta a)
    (h1 : st'.availMetaAreas = st.availMetaAreas) (h2 : st'.availMetaAreaBrk = st.availMetaAreaBrk)
    (h : AvailNotLazy s st) : AvailNotLazy s' st' := by
  intro i hi
  rw [h1] at hi; rw [h2, isLazy_congr (hv _)]; exact h i hi

theorem stride16 (g : GroupDesc) : g.stride % 16 = 0 := by
  unfold GroupDesc.stride groupStride sizeClassStride UNIT
  split
  · split
    · omega
    · omega
  · omega

theorem mrep_congr {s s' : State} {st : MallocngState} (h : MRep s st) (hm : s'.mem = s.mem)
    (ho : s'.os = s.os) : MRep s' st := by
  unfold MRep at *; rw [hm, ho]; exact h

/-- The first header byte of a free slot is zero. -/
theorem free_z {m : Memory} {g : GroupDesc} (hg : GroupRep m g) {idx : Nat}
    (hidx : idx < g.slots.length) {h : Option (BitVec 8 × BitVec 16)} (hs : g.slots[idx] = .free h) :
    m.read8 (tA g.groupAddr g.stride idx 0) = 0#8 := by
  have hr := hg.2.2.2.2.2.2.2.2.2.2.1 idx hidx
  rw [hs] at hr
  have e : g.slotAddr idx - 4#64 = tA g.groupAddr g.stride idx 0 := by
    rw [slot_tA rfl rfl, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      tA_subN _ _ _ _ _ (by omega)]
  cases h with
  | none =>
    have := (hr 0 (by simp)).2
    simp only [BitVec.add_zero] at this
    rw [← e]; simpa using this
  | some p =>
    obtain ⟨b3, o16⟩ := p
    have := (hr 0 (by simp)).2
    simp only [BitVec.add_zero] at this
    rw [← e]; simpa using this

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplV
/-!
# q812 `__libc_malloc_impl` (Brief N): the prologue, `0x100c75c`–`0x100c794`

`stp x29, x30, [sp, #-80]!` (at the entry stack pointer, `stpPre0`), the `size_overflows` test
(not taken: `req < 2^48`), the callee-saved stores `x19`–`x25` into the frame, `mov x20, x0`, and
the `MMAP_THRESHOLD` test: on to `0x100c798` (`req ≤ 131051`) or `0x100c93c`.

`pM`: the frame's nine words; `pM_rd`: read back; `pM_wrote`: only the frame is written;
`ML`: two runs' memories agree outside a set (kept by equal writes and by writes inside it).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

/-! ## The frame -/

theorem fa_add (B : BitVec 64) (i d : Nat) : fa B i + BitVec.ofNat 64 d = B + BitVec.ofNat 64 (8 * i + d) := by
  unfold fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem fa_shift (B : BitVec 64) (j d : Nat) (hd : j ≤ d) : fa B d = fa B j + BitVec.ofNat 64 (8 * (d - j)) := by
  rw [fa_add]; unfold fa; congr 2; omega

/-! ## Two runs' memories -/

section
variable {A : BitVec 64 → Prop} {m₁ m₂ : Memory}

theorem ML.w8 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 8) : ML A (m₁.write8 x v) (m₂.write8 x v) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rfl
  · exact h a ha

theorem ML.w8in (h : ML A m₁ m₂) {x : BitVec 64} (hx : A x) (v₁ v₂ : BitVec 8) :
    ML A (m₁.write8 x v₁) (m₂.write8 x v₂) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rename_i e; exact absurd (e ▸ hx) ha
  · exact h a ha

theorem ML.w16 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 16) :
    ML A (m₁.write16 x v) (m₂.write16 x v) := by
  unfold Mem.write16; exact (h.w8 _ _).w8 _ _

theorem ML.w32 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 32) :
    ML A (m₁.write32 x v) (m₂.write32 x v) := by
  unfold Mem.write32; exact (((h.w8 _ _).w8 _ _).w8 _ _).w8 _ _

theorem ML.w64 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 64) :
    ML A (m₁.write64 x v) (m₂.write64 x v) := by
  unfold Mem.write64
  exact (((((((h.w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _

theorem ML.w64in (h : ML A m₁ m₂) {x : BitVec 64} (hx : Q772.InSet A x 8) (v₁ v₂ : BitVec 64) :
    ML A (m₁.write64 x v₁) (m₂.write64 x v₂) := by
  unfold Mem.write64
  exact (((((((h.w8in (hx 0 (by omega)) _ _).w8in (hx 1 (by omega)) _ _).w8in (hx 2 (by omega)) _ _).w8in
    (hx 3 (by omega)) _ _).w8in (hx 4 (by omega)) _ _).w8in (hx 5 (by omega)) _ _).w8in
    (hx 6 (by omega)) _ _).w8in (hx 7 (by omega)) _ _

theorem ML.sized (h : ML A m₁ m₂) (sz : MemWidth) (x v : BitVec 64) :
    ML A (m₁.writeSized sz x v) (m₂.writeSized sz x v) := by
  cases sz
  · exact h.w8 _ _
  · exact h.w16 _ _
  · exact h.w32 _ _
  · exact h.w64 _ _

end

/-! ## The prologue run -/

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

theorem bf_all' : (List.range 8192).all (fun u => decide (u < 11) || bfOk' u) = true := by
  decide +kernel

theorem bf_ok' (u : Nat) (h1 : 11 ≤ u) (h2 : u ≤ 8191) :
    1 ≤ Q812Re.bfK u ∧ Q812Re.bfB u + 3 < 48 ∧ Q812Re.bfCls u ≤ 47 ∧
      u ≤ sizeClassUnits (Q812Re.bfCls u) := by
  have := List.all_eq_true.1 bf_all' u (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · omega
  · simpa [bfOk'] using h

theorem deb_tab' : ∀ i, i < 32 → scriptElfAt (0x538 + i) = debruijn32Bytes.getD i 0#8 := by
  decide +kernel

theorem deb_read' {m : Memory} (h : Q812C.RoData m) {i : Nat} (hi : i < 32) :
    m.read8 (0x1000538#64 + BitVec.ofNat 64 i) = debruijn32Bytes.getD i 0#8 ∧
    m.canRead (0x1000538#64 + BitVec.ofNat 64 i) 1 = true := by
  have e : 0x1000538#64 + BitVec.ofNat 64 i = 0x1000000#64 + BitVec.ofNat 64 (0x538 + i) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [e]
  refine ⟨by rw [(h _ (by omega)).2.2, deb_tab' i hi], Q812C.canRead_of 1 _ (fun j hj => ?_)⟩
  have : j = 0 := by omega
  subst this
  simp only [BitVec.add_zero]
  exact ⟨(h _ (by omega)).1, (h _ (by omega)).2.1⟩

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
-- module Solutions.Q851L.Q812.CoreImplX
/-!
# q812 `__libc_malloc_impl` (Brief N): the lock test and the class choice, `0x100c820`–`0x100c8ac`

`need_locks` (`libc + 3`) is zero; `x24 = __malloc_lock`, `x25 = 0x1011000`; `x22` the active head
`meta` of the class. When no group is active, a small even class may move to the next coarse class
(`sc | 1`, by the usage counts). Then on to the inline claim at `0x100c8b0` (a head `meta`), or to
`alloc_slot` at `0x100ca50`. The values read (`AH`, `UB`, `AV`, `FM`) are the same in both runs.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {req : Nat}
    {AH UB : Nat → BitVec 64} {AV FM : Nat → BitVec 32}

theorem sw_ne {x : BitVec 32} (hx : x ≠ 0#32) : BitVec.setWidth 64 x ≠ 0#64 := by
  intro h; apply hx; apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp at this; simp; omega

theorem bit0_odd : ∀ c, c < 48 → c % 2 = 1 → (BitVec.ofNat 64 c)[0] = true := by decide
theorem bit0_even : ∀ c, c < 48 → c % 2 = 0 → (BitVec.ofNat 64 c)[0] = false := by decide

end

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplY
/-!
# q812 `__libc_malloc_impl` (Brief N): the lowest set bit of `avail_mask`

`-mask & mask` is `1 << ctz32Pure mask` with that bit set (`lsb_ctz`, ported from the upstream
`Pure/SizeClass.lean`), and clearing it is subtracting it (`sub_lsb`).
-/

open Arm64 ChachaPolyCt Mng

set_option linter.unusedVariables false

namespace Q812CI

theorem odd_shift_aux {mask : BitVec 32} (hne : mask ≠ 0#32) :
    ∀ (fuel : Nat) (n : Nat), n + fuel = 32 →
      (∀ j, j < n → mask.getLsbD j = false) →
      ∃ k : Nat, k < 32 ∧ mask.getLsbD k = true ∧
        ∃ m : BitVec 32, m.getLsbD 0 = true ∧ mask = m <<< k
  | 0, n, hsum, hzero => by
    exfalso; apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hzero i (by omega)]
    simp
  | fuel + 1, n, hsum, hzero => by
    have hlt : n < 32 := by omega
    by_cases hb : mask.getLsbD n = true
    · refine ⟨n, hlt, hb, mask >>> n, ?_, ?_⟩
      · simp [hb]
      · apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_shiftLeft]
        by_cases hin : i < n
        · simp [hin, hzero i hin]
        · have hi32 : decide (i < 32) = true := decide_eq_true hi
          simp only [hin, decide_false, Bool.not_false, hi32, Bool.true_and,
            BitVec.getLsbD_ushiftRight]
          congr 1
          omega
    · have hbf : mask.getLsbD n = false := Bool.eq_false_iff.mpr hb
      exact odd_shift_aux hne fuel (n + 1) (by omega) fun j hjn1 => by
        by_cases hjn : j < n
        · exact hzero j hjn
        · have : j = n := by omega
          subst this; exact hbf

theorem one32_succ (j : Nat) : (1#32 : BitVec 32).getLsbD (j + 1) = false := by
  by_cases hj : j + 1 < 32
  · simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ≤ 2 ^ (j + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem shl1_and_one (x : BitVec 32) : (x <<< 1) &&& 1#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  cases i with
  | zero => simp
  | succ j => simp [one32_succ j]

theorem lsb_odd {m : BitVec 32} (hm : m.getLsbD 0 = true) :
    (0#32 - m) &&& m = 1#32 := by
  have hm_or : m = ((m >>> 1) <<< 1) ||| 1#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simp [hm]
    | succ j =>
      have hj1 : decide (j + 1 < 32) = true := decide_eq_true hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        one32_succ j, hj1, Bool.or_false]
      have hlt : ¬ (j + 1 < 1) := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
      congr 1
      omega
  have hnot : ~~~m = (~~~(m >>> 1)) <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simp [hm]
    | succ j =>
      have hj1 : decide (j + 1 < 32) = true := decide_eq_true hi
      simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hj1]
      have hlt : ¬ (j + 1 < 1) := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and,
        decide_eq_true (show j + 1 - 1 < 32 by omega)]
      congr 1; congr 1; omega
  have hneg : 0#32 - m = ~~~m + 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_not]
    have hlt : m.toNat < 2 ^ 32 := m.isLt
    omega
  rw [hneg, hnot, BitVec.add_eq_or_of_and_eq_zero _ _ (shl1_and_one _)]
  conv => lhs; rhs; rw [hm_or]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero => simp
  | succ j =>
    have hj1 : decide (j + 1 < 32) = true := decide_eq_true hi
    simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, one32_succ j, hj1]

theorem shl_mul_one (x : BitVec 32) (k : Nat) : x <<< k = x * (1#32 <<< k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_mod]
  simp

theorem neg_shl (m : BitVec 32) (k : Nat) : 0#32 - (m <<< k) = (0#32 - m) <<< k := by
  let p := 1#32 <<< k
  rw [shl_mul_one m k, shl_mul_one (0#32 - m) k]
  have hsum : (0#32 - m) * p + m * p = 0#32 := by
    rw [← BitVec.add_mul]
    have hz : (0#32 - m) + m = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hlt : m.toNat < 2 ^ 32 := m.isLt
      omega
    rw [hz, BitVec.zero_mul]
  calc
    0#32 - m * p = ((0#32 - m) * p + m * p) - m * p := by rw [hsum]
    _ = (0#32 - m) * p := BitVec.add_sub_cancel _ _

theorem ctz_pow2 {k : Nat} (hk : k < 32) : ctz32Pure (1#32 <<< k) = k := by
  have hfin : ∀ j : Fin 32, ctz32Pure (1#32 <<< j.val) = j.val := by decide
  exact hfin ⟨k, hk⟩

/-- The lowest set bit. -/
theorem lsb_ctz {mask : BitVec 32} (hne : mask ≠ 0#32) :
    (0#32 - mask) &&& mask = 1#32 <<< ctz32Pure mask ∧ mask.getLsbD (ctz32Pure mask) = true ∧
      ctz32Pure mask < 32 := by
  obtain ⟨k, hk, hbit, m, hm0, hmask⟩ :=
    odd_shift_aux hne 32 0 rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))
  have hlsb : (0#32 - mask) &&& mask = 1#32 <<< k := by
    rw [hmask, neg_shl, ← BitVec.shiftLeft_and_distrib, lsb_odd hm0]
  have hctz : ctz32Pure mask = k := by
    unfold ctz32Pure ctz32DebruijnIdx
    rw [hlsb]
    have hp := ctz_pow2 hk
    unfold ctz32Pure ctz32DebruijnIdx at hp
    have h1 : (0#32 - (1#32 <<< k)) &&& (1#32 <<< k) = 1#32 <<< k := by
      have hod : (1#32 : BitVec 32).getLsbD 0 = true := rfl
      rw [neg_shl, ← BitVec.shiftLeft_and_distrib, lsb_odd hod]
    rw [h1] at hp
    exact hp
  rw [hctz]
  exact ⟨hlsb, hbit, hk⟩

/-- The de Bruijn index of a single bit, and the table's entry there. -/
theorem deb_pow2 : ∀ k, k < 32 → (((1#32 <<< k) * 0x076be629#32) >>> 27).toNat < 32 ∧
    (debruijn32Bytes.getD (((1#32 <<< k) * 0x076be629#32) >>> 27).toNat 0#8).toNat = k := by
  decide

theorem bit1 {i j : Nat} (hi : i < 32) (hj : j < 32) : (1#32 <<< i).getLsbD j = decide (j = i) := by
  have : ∀ a b : Fin 32, (1#32 <<< a.val).getLsbD b.val = decide (b.val = a.val) := by decide
  exact this ⟨i, hi⟩ ⟨j, hj⟩

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplI
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim, `0x100c8b0`–`0x100c8f4`

`avail_mask` of the active head `meta` is read; if zero, on to `alloc_slot` at `0x100ca50`; else
its lowest set bit `i = ctz32Pure avail` is cleared in memory, `x25` becomes the context, `w19` the
context's counter, `x21 = x23 = i` (the de Bruijn table), and on to `0x100c8f8`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem t_negW (u : State) (d m : BitVec 5) (y : BitVec 32)
    (hy : u.regs.read m = BitVec.setWidth 64 y) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (0#32 - y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    hd, hm, hy, Q812Re.awc32_res]

theorem t_andW (u : State) (d n m : BitVec 5) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .AND (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x &&& y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]

theorem t_andsW (u : State) (d n m : BitVec 5) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ANDS (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x &&& y)), pstate := (fand (x &&& y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64, CpuState.setPState, fand,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]

theorem wS32 (m : Memory) (a : BitVec 64) (x : BitVec 32) :
    m.writeSized .W32 a (BitVec.setWidth 64 x) = m.write32 a x := by
  simp [Mem.writeSized]

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplN
/-!
# q812 `__libc_malloc_impl` (Brief N): from `0x100c8f8` to the return

`tailRet`: `tailA` (`__unlock`, the stride), `tailB` (`enframe`) and `epiM` (the epilogue and
`ret`) in one. `ML.enM`: the two runs' memories agree outside `A` after the same `enframe`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem ML.enf {A : BitVec 64 → Prop} {m₁ m₂ : Memory} (h : ML A m₁ m₂) (G : BitVec 64)
    (S idx req off : Nat) : ML A (enM G S idx req off m₁) (enM G S idx req off m₂) := by
  unfold enM tM4 tM3 tM2 tM1
  have h1 : ML A (if off = 0 then m₁ else
      ((m₁.writeSized .B8 (tA G S idx 1) 0xffffffe0#64).writeSized .H16 (tA G S idx 2)
        (BitVec.ofNat 64 off)).writeSized .B8 (tA G S idx (16 * off)) 0#64)
      (if off = 0 then m₂ else
      ((m₂.writeSized .B8 (tA G S idx 1) 0xffffffe0#64).writeSized .H16 (tA G S idx 2)
        (BitVec.ofNat 64 off)).writeSized .B8 (tA G S idx (16 * off)) 0#64) := by
    split
    · exact h
    · exact ((h.sized _ _ _).sized _ _ _).sized _ _ _
  have h2 := (h1.sized MemWidth.B8 (tA G S idx (16 * off + 1)) (BitVec.ofNat 64 idx)).sized MemWidth.H16
    (tA G S idx (16 * off + 2)) (BitVec.ofNat 64 (idx * (S / 16) + off))
  refine ML.sized ?_ _ _ _
  split
  · exact h2
  · split
    · exact h2.sized _ _ _
    · exact ((h2.sized _ _ _).sized _ _ _).sized _ _ _

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplO
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed slot to the stop

`finishM`: at `0x100c8f8`, with a slot `idx` of group `g` claimed in the pure state `st'` (the
`ClaimOk` facts, `MBody` of `claimSlot st' gPos idx`, `MGrow` from the entry), the frame intact,
the two runs agreeing outside the output secrets, and the footprint facts from the entry: the tail
runs to the return and `QM` holds there.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {gid idx : Nat} {x : GroupDesc}
theorem clG_li : (clG gid idx x).lastIdx = x.lastIdx := by unfold clG; split <;> rfl
theorem clG_fr : (clG gid idx x).freeable = x.freeable := by unfold clG; split <;> rfl
theorem clG_sc : (clG gid idx x).sc = x.sc := by unfold clG; split <;> rfl
end

theorem rd16_congr {m m' : Memory} {a : BitVec 64} (h0 : m'.read8 a = m.read8 a)
    (h1 : m'.read8 (a + 1#64) = m.read8 (a + 1#64)) : m'.read16 a = m.read16 a := by
  unfold Mem.read16; simp only [BitVec.add_zero, h0, h1]

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplK
/-!
# q812 `__libc_malloc_impl` (Brief N): the call to `alloc_slot`

`slotPath`: at `0x100ca50` (`w19 = sc`, the frame written), `x1 = req`, `w0 = sc`, `bl alloc_slot`
under `ml2_allocSlotOk` (its budgets from `ml2_physRoom`/`ml2_vaRoom` at the entry), then
`postSlot` and `finishM` to the stop.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

/-! ## State congruences -/

theorem mbody_congr {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} (h1 : s'.mem = s.mem) (h2 : s'.os = s.os)
    (h : MBody env L st rs fl s) : MBody env L st rs fl s' := by
  cases s; cases s'
  simp only at h1 h2
  subst h1 h2
  exact h

theorem ahm_eq {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {sc : Nat} (hh : (st.activeRings.getD sc []).head? = some g.groupId) :
    activeHeadMeta st sc = g.metaAddr := by
  unfold activeHeadMeta; rw [hh]; dsimp only
  cases hf : st.groups.find? (fun x => x.groupId == g.groupId) with
  | none =>
    have := List.find?_eq_none.1 hf g hg; simp at this
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    have : x = g := nodup_map_inj (si_ids hsi) hx hg (by simpa using he)
    rw [this]

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplL
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim

The pure facts of the head group of a class with a nonzero `meta` (`headFacts`), the `MBody` of
the claimed state after the `avail_mask` store (`mbody_av`), and `inlinePath`: from `0x100c8b0`,
`inlineRun`, then `slotPath` (empty mask) or `finishM` (claimed slot).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem si_rings {st : MallocngState} (hsi : StateInv st) (sc : Nat) (hsc : sc < st.activeRings.length) :
    ∀ gid ∈ st.activeRings[sc]'hsc, ∃ g ∈ st.groups, g.groupId = gid ∧ g.sc = sc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact (h sc hsc).2.1

theorem si_init {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups) :
    st.initDone = 1 := by
  obtain ⟨h0, _, _, _, _, _, h6, _⟩ := hsi
  rcases Nat.lt_or_ge st.initDone 1 with h | h
  · have := (h6 (by omega)).2.2.2.2.2.1
    rw [this] at hg; cases hg
  · omega

theorem si_len {st : MallocngState} (hsi : StateInv st) : st.activeRings.length = 48 := by
  obtain ⟨_, _, _, _, _, h, _⟩ := hsi
  exact h

/-- The head group of class `sc` when its `meta` is nonzero. -/
theorem head_grp {st : MallocngState} (hsi : StateInv st) {sc : Nat} (hsc : sc < 48)
    (hne : activeHeadMeta st sc ≠ 0#64) :
    ∃ g ∈ st.groups, (st.activeRings.getD sc []).head? = some g.groupId ∧ g.sc = sc := by
  have hl : sc < st.activeRings.length := by rw [si_len hsi]; exact hsc
  have hgd : st.activeRings.getD sc [] = st.activeRings[sc]'hl := by
    simp [List.getD_eq_getElem?_getD, hl]
  cases hh : (st.activeRings.getD sc []).head? with
  | none =>
    unfold activeHeadMeta at hne; rw [hh] at hne; exact absurd rfl hne
  | some gid =>
    have hm : gid ∈ st.activeRings[sc]'hl := by
      rw [← hgd]; exact List.mem_of_mem_head? hh
    obtain ⟨g, hg, h1, h2⟩ := si_rings hsi sc hl gid hm
    exact ⟨g, hg, by rw [h1], h2⟩

/-- A group of class `sc < 48` with a nonzero `avail_mask`: each set bit is a free slot, the
stride holds the class's stride, and the group is not trimmed. -/
theorem avail_facts {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (hsc : g.sc < 48) (hav : g.availMask ≠ 0#32) :
    sizeClassStride g.sc ≤ g.stride ∧ ¬ TrimmedGroup g ∧
      ∀ idx, g.availMask.getLsbD idx = true → ∃ h, g.slots[idx]? = some (.free h) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h12, _, h14, _, _, h17, _, _, h20, _, _, _, h24⟩ :=
    si_wf hsi g hg
  have hs := h14 hsc (Or.inl hav)
  refine ⟨hs, fun ⟨_, hli, hmp, hlt⟩ => ?_, fun idx hb => ?_⟩
  · have := (h12 hmp).2.2.2.1
    rw [hli] at this; omega
  · have h2 := le_of_getLsbD hb
    have hidx : idx < g.slots.length := by
      rw [h17]
      rcases Nat.lt_or_ge idx (g.lastIdx + 1) with h | h
      · exact h
      · have : 2 ^ (g.lastIdx + 1) ≤ 2 ^ idx := Nat.pow_le_pow_right (by omega) h
        omega
    have hc := h24 idx hidx
    have hbs : ((g.availMask ||| g.freedMask).getLsbD idx || decide (g.activeIdx < idx)) = true := by
      simp [hb]
    rw [List.getElem?_eq_getElem hidx]
    revert hc
    cases g.slots[idx] with
    | free h => intro _; exact ⟨h, rfl⟩
    | userAlloc aid req off =>
      intro hc; simp only at hc; rw [hbs] at hc; cases hc.1
    | nestedGroup cgid preq off =>
      intro hc; simp only at hc; rw [hbs] at hc; cases hc.1

theorem mextra_ex {st : MallocngState} (mx : MExtraInv st) (net : NoEmptyTrimmed st) (gid : Nat) :
    MExtraExcept st gid :=
  ⟨fun g hg _ he => mx.1 g hg he, fun g1 h1 g2 h2 _ _ e1 e2 hs => mx.2.1 g1 h1 g2 h2 e1 e2 hs,
    mx.2.2, fun g hg _ ht => net g hg ht⟩

theorem u32At_w32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Q772.RwN m a 4) :
    U32At (m.write32 a v) a v := by
  intro i hi
  have hi4 : i < 4 := by simpa [leBytes32] using hi
  refine ⟨(Q772.Wrote.w32 (A := fun _ => True) v (fun _ _ => trivial) h).isRw (h i hi4), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.write32
  rcases this with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

theorem bytesAt_wrote {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (W : Q772.Wrote A m m') (h : ∀ i, i < bs.length → ¬ A (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨W.isRw (hb i hi).1, by rw [W.rd _ (h i hi)]; exact (hb i hi).2⟩

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplU
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim to the stop

`inlinePath`: at `0x100c8b0` with the class's head `meta` nonzero: `inlineRun` on its group's
`avail_mask`; an empty mask goes to `alloc_slot` (`slotPath`), a nonempty one claims its lowest set
bit and runs `finishM` with the entry state's pure state.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem avb_of {M : BitVec 64} {i : Nat} (hi : i < 4) : AvB M (M + 0x18#64 + BitVec.ofNat 64 i) :=
  ⟨i, hi, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩

theorem libc3_img : InImage (libcAddr + 3#64) := by
  simp only [InImage, InRange, libcAddr]; bv_omega

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplH
/-!
# q812 `__libc_malloc_impl` (Brief N): from the entry

`mcOf`: the entry context `MC` from `CtCall`'s precondition (run 1's level-2 witnesses serve both
runs). `mxOf`: the context words `lockRun`/`choiceRun` read. `mallocMain`: the prologue, the size
check, `size_to_class`, `__lock`, the class choice, then `inlinePath` or `slotPath`; requests
above `131051` go to the size-class-63 path, taken here as the hypothesis `BigK`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem hgOf_some {st : MallocngState} {c : Nat} (hne : activeHeadMeta st c ≠ 0#64) :
    ∃ g ∈ st.groups, hgOf st c = some g ∧ activeHeadMeta st c = g.metaAddr := by
  unfold activeHeadMeta at hne ⊢; unfold hgOf
  cases hh : (st.activeRings.getD c []).head? with
  | none => rw [hh] at hne; exact absurd rfl hne
  | some gid =>
    rw [hh] at hne; dsimp only at hne ⊢
    cases hf : st.groups.find? (fun g => g.groupId == gid) with
    | none => rw [hf] at hne; exact absurd rfl hne
    | some g => exact ⟨g, List.mem_of_find?_eq_some hf, rfl, rfl⟩

theorem ctx_img2 {x : Nat} (hx : x < 0x400) : InImage (mallocCtxAddr + BitVec.ofNat 64 x) := by
  unfold InImage InRange
  rw [toNat_add_ofNat mallocCtxAddr x (by show 0x1011218 + x < 2 ^ 64; omega)]
  show 0x1000000 ≤ 0x1011218 + x ∧ 0x1011218 + x < 0x1000000 + 0x12000
  omega

theorem libc3_wi (i : Nat) (hi : i < 1) : InWritableImage (libcAddr + 3#64 + BitVec.ofNat 64 i) := by
  have : i = 0 := by omega
  subst this
  unfold InWritableImage InRange libcAddr; decide

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplD2
/-!
# q812 `__libc_malloc_impl` (Brief N): the size-class-63 pure state

`seqStep` (upstream's `step_seq`), `g63`/`ins63` (the new single-slot group of class 63 over a
fresh mapping, its `meta` the slot `alloc_meta` returned, appended to the groups) and their
invariants: `StateInv`, `MExtraExcept`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

section
variable {st : MallocngState} {mA base : BitVec 64} {mp : Nat} {av : BitVec 32}

theorem modify_last {α : Type} (f : α → α) (x : α) :
    ∀ l : List α, (l ++ [x]).modify l.length f = l ++ [f x]
  | [] => by simp [List.modify_zero_cons]
  | a :: l => by
    rw [List.cons_append, List.length_cons, List.modify_succ_cons, modify_last f x l]; rfl

end

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplD5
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
    exact W.trans (Q772.Wrote.w8 _ ⟨n, by omega, rfl⟩ (W.isRw (hrw n (by omega))))

end

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplD6
/-!
# q812 `__libc_malloc_impl` (Brief N): size class 63, from `0x100c93c` to `0x100c980`

`preRun`: the `mmap` arguments (`len = req + 20`, read-write, private anonymous), the call of the
`mmap` wrapper (`mmapRunI`), the failure check (not taken), the `need_locks` byte (zero: no lock).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem mo_mapZero (m : Memory) (x : BitVec 64) (size : Nat) : Mo m (m.mapZero x size) := by
  intro a ha
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ha
  show (if (a - x).toNat < size && !(m.perm a).mapped then _ else m.cells a) = _
  rw [if_neg (by rw [hq]; simp [Option.mapped])]

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplDA
/-!
# q812 `__libc_malloc_impl` (Brief N): size class 63, memory facts

`mapZero` cell by cell, the `svc` wrapper over a `mapZero`, and the low equality through it.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem mz_cells (m : Memory) (x a : BitVec 64) (n : Nat) :
    (m.mapZero x n).cells a = if (a - x).toNat < n ∧ m.perm a = none then
      some (some (Perm.rw, (VmMeta.defaultMeta : LinuxVmMeta)), 0#8) else m.cells a := by
  unfold Mem.mapZero
  dsimp only
  cases h : m.perm a <;> simp

theorem mz_new {m : Memory} {x a : BitVec 64} {n : Nat} (h1 : (a - x).toNat < n) (h2 : m.perm a = none) :
    (m.mapZero x n).read8 a = 0#8 ∧ IsRw (m.mapZero x n) a ∧ (m.mapZero x n).isAnon a = true ∧
      (m.mapZero x n).isLazyFree a = false := by
  have e := mz_cells m x a n
  rw [if_pos ⟨h1, h2⟩] at e
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold Mem.read8; rw [e]
  · unfold Mem.perm; rw [e]
  · unfold Mem.metaReadable; rw [e]; rfl
  · unfold Mem.isAnon; rw [e]; rfl
  · unfold Mem.isLazyFree; rw [e]; rfl

end Q812CI
end

section
-- module Solutions.Q851L.Q812.NtFree_T1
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
    exact ⟨Q772.isRw_congr (hpv a) y1, y2, y3⟩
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
-- module Solutions.Q851L.Q812.NtFree_W1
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
    toNat_add_ofNat _ _ (by omega)
  have hxN : (x.metaAddr + BitVec.ofNat 64 y).toNat = B'.toNat + (24 + 40 * k') + y := by
    rw [hM', add_ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  rw [hmN, hxN] at h1 h2
  have e : x.metaAddr + BitVec.ofNat 64 y =
      ma.base + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 (B'.toNat + (24 + 40 * k') + y -
        (ma.base.toNat + (24 + 40 * k))) := by
    apply BitVec.eq_of_toNat_eq
    rw [hxN, toNat_add_ofNat (ma.base + BitVec.ofNat 64 (24 + 40 * k)) _ (by rw [hmN]; omega), hmN]
    omega
  rw [hM'] at e
  have := (slot_eq hB' hc.2.1 hT' hc.2.2.2.1 hk' (by omega) hy (by omega) e).2
  rw [← hM'] at this
  exact hn (this ▸ List.mem_map_of_mem hx)

end

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_F1a
/-!
# q812 `nontrivial_free` (Brief S): the postcondition when no group is freed

`stM st f ar`: every group mapped by `f`, which keeps each group's id, mapping, address, `meta` and
user blocks (masks and ring links may change), and active rings `ar`. `postM`: from the new state's
invariants and representation, the contract's pure and representation clauses with nothing to unmap
(`FreedMap` with length `0`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

section
variable {st : MallocngState} {f : GroupDesc → GroupDesc} {ar : List (List Nat)}

theorem GM.rt (hf : GM f) : RT st (stM st f ar) :=
  ⟨fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, (hf.key x).symm⟩, rfl, rfl, rfl, rfl⟩

theorem GM.rt' (hf : GM f) : RT (stM st f ar) st :=
  ⟨fun x hx => ⟨f x, List.mem_map_of_mem hx, hf.key x⟩, rfl, rfl, rfl, rfl⟩

theorem GM.userBlocks (hf : GM f) : userBlocks (stM st f ar) = userBlocks st := by
  rw [ub_eq, ub_eq]
  show (st.groups.map f).flatMap UB = st.groups.flatMap UB
  rw [List.flatMap_map]
  simp only [Function.comp_def, hf.ub]

theorem GM.metas (hf : GM f) :
    (stM st f ar).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
  show (st.groups.map f).map GroupDesc.metaAddr = _
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => hf.ma x)

theorem GM.phys (hf : GM f) : mPhys (stM st f ar) = mPhys st := by
  unfold mPhys
  show 4096 * st.metaAreas.length + ((st.groups.map f).map GroupDesc.physBytes).sum = _
  rw [List.map_map]
  congr 2
  refine List.map_congr_left (fun x _ => ?_)
  have := gKey_eq (hf.key x)
  show (f x).mapPages * 4096 = x.mapPages * 4096
  rw [this.2.1]

theorem GM.flight (hf : GM f) {fl : List (BitVec 64)} (h : FlightOk st fl) :
    FlightOk (stM st f ar) fl := by
  refine ⟨h.1, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 m hm
  exact ⟨h1, h2, by rw [hf.metas]; exact h3⟩

end

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_F1b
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

/-! ## The frame -/

/-! ## The image -/

/-! ## The flags -/

/-! ## The entry's stack window and `meta` reads -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem bytesAt_wr {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') {a : BitVec 64}
    {bs : List (BitVec 8)} (h : ∀ i < bs.length, ¬ A (a + BitVec.ofNat 64 i)) (hb : BytesAt m a bs) :
    BytesAt m' a bs := fun i hi =>
  ⟨w.isRw (hb i hi).1, by rw [w.rd _ (h i hi)]; exact (hb i hi).2⟩

end

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_Q1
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

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem ctx_hs (j : Nat) (hj : j < 0x3a0) : HeapStatic (mallocCtxAddr + BitVec.ofNat 64 j) := by
  left
  simp only [InRange, mallocCtxAddr]
  have e : (0x1011218#64 + BitVec.ofNat 64 j).toNat = 0x1011218 + j :=
    toNat_add_ofNat _ _ (by simp; omega)
  rw [e]
  exact ⟨by simp, by simp; omega⟩

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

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
-- module Solutions.Q851L.Q812.NtFree_E2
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
-- module Solutions.Q851L.Q812.NtFree_E3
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

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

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
-- module Solutions.Q851L.Q812.NtFree_E4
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
  rw [toNat_add_ofNat _ _ (by simp [mallocCtxAddr]; omega),
    toNat_add_ofNat _ _ (by simp [mallocCtxAddr]; omega)] at this
  omega

theorem lock_notAct (i : Nat) (hi : i < 4) : ¬ ActW (mallocLockAddr + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat _ _ (by simp [mallocLockAddr]; omega),
    toNat_add_ofNat _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocLockAddr, mallocCtxAddr] at this
  omega

theorem repl_notAct (i : Nat) (hi : i < 4) : ¬ ActW (mallocReplacedAddr + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat _ _ (by simp [mallocReplacedAddr]; omega),
    toNat_add_ofNat _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocReplacedAddr, mallocCtxAddr] at this
  omega

theorem lock_hs (i : Nat) (hi : i < 4) : HeapStatic (mallocLockAddr + BitVec.ofNat 64 i) := by
  right; left
  simp only [InRange, mallocLockAddr]
  rw [toNat_add_ofNat _ _ (by simp; omega)]
  simp; omega

theorem repl_hs (i : Nat) (hi : i < 4) : HeapStatic (mallocReplacedAddr + BitVec.ofNat 64 i) := by
  right; right
  simp only [InRange, mallocReplacedAddr]
  rw [toNat_add_ofNat _ _ (by simp; omega)]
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
-- module Solutions.Q851L.Q812.NtFree_E6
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
  have W := Q772.Wrote.w64 (A := fun _ => True) v (fun _ _ => trivial) h
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨W.isRw (h i hi8), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

/-! ## The empty ring -/

end Q812NF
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

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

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
-- module Solutions.Q851L.Q812.NtFree_R6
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

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R9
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

theorem ctx_inj {j j' : Nat} (hj : j < 0x3a0) (hj' : j' < 0x3a0)
    (h : mallocCtxAddr + BitVec.ofNat 64 j = mallocCtxAddr + BitVec.ofNat 64 j') : j = j' := by
  have := congrArg BitVec.toNat h
  rw [toNat_add_ofNat _ _ (by simp [mallocCtxAddr]; omega),
    toNat_add_ofNat _ _ (by simp [mallocCtxAddr]; omega)] at this
  omega

theorem wstep {A : BitVec 64 → Prop} {m0 m : Memory} (W : Q772.Wrote A m0 m) {a : BitVec 64}
    (hin : Q772.InSet A a 8) (hr : Q772.RwN m0 a 8) (v : BitVec 64) :
    Q772.Wrote A m0 (m.write64 a v) :=
  W.trans (Q772.Wrote.w64 v hin (W.rwN hr))

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R11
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
    mallocCtxAddr + BitVec.ofNat 64 (o + i) := add_ofNat_add _ _ _

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R13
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

theorem off8 (x : BitVec 64) : ∀ i, x + 8#64 + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (8 + i) :=
  fun i => add_ofNat_add _ _ _

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R30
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

/-! ## `mJD` -/

theorem ms_off {M : BitVec 64} (hM : MS M) {y y' : Nat} (hy : y < 40) (hy' : y' < 40)
    (h : M + BitVec.ofNat 64 y = M + BitVec.ofNat 64 y') : y = y' := by
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := hM
  have := congrArg BitVec.toNat h
  rw [add_ofNat_add, add_ofNat_add, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R32
/-!
# q812 `nontrivial_free` (Brief S): `NC.postOD`, TailH.hPost for `next = m`
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem act_img' {sc : Nat} (hsc : sc < 48) : ∀ i, i < 8 → InImage (activeA sc + BitVec.ofNat 64 i) :=
  fun i hi => by rw [activeA, ctx_off]; exact heapStatic_image (ctx_hs _ (by omega))

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R36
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

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R44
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
  rw [hM, add_ofNat_add] at he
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
  unfold InFp InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega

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
      rw [len_leBytes64] at hi; exact hi
    refine ⟨bytesAt_off0 hp _ hC (fun i hi => by rw [len_leBytes64] at hi; omega) c1,
      bytesAt_off hp _ hC 0x08 (fun i hi => by rw [len_leBytes32] at hi; omega) c2,
      bytesAt_off hp _ hC 0x0c (fun i hi => by rw [len_leBytes32] at hi; omega) c3,
      bytesAt_off hp _ hC 0x10 (fun i hi => by rw [len_leBytes64] at hi; omega) c4,
      bytesAt_off hp _ hC 0x18 (fun i hi => by rw [len_leBytes64] at hi; omega) c5,
      bytesAt_off hp _ hC 0x20 (fun i hi => by rw [len_leBytes64] at hi; omega) c6,
      bytesAt_off hp _ hC 0x28 (fun i hi => by rw [len_leBytes64] at hi; omega) c7,
      bytesAt_off hp _ hC 0x30 (fun i hi => by rw [len_leBytes64] at hi; omega) c8,
      bytesAt_off hp _ hC 0x38 (fun i hi => by rw [len_leBytes64] at hi; omega) c9,
      bytesAt_off hp _ hC 0x40 (fun i hi => by rw [len_leBytes64] at hi; omega) c10,
      bytesAt_off hp _ hC 0x48 (fun i hi => by rw [len_leBytes64] at hi; omega) c11,
      hact,
      fun sc hsc => bytesAt_off hp _ hC _ (fun i hi => by rw [len_leBytes64] at hi; omega) (c13 sc hsc),
      fun i hi => bytesAt_off hp _ hC _ (fun j hj => by simp at hj; omega) (c14 i hi),
      fun i hi => bytesAt_off hp _ hC _ (fun j hj => by simp at hj; omega) (c15 i hi),
      bytesAt_off hp _ hC 0x390 (fun j hj => by simp at hj; omega) c16,
      bytesAt_off hp _ hC 0x391 (fun j hj => by simp at hj; omega) c17,
      bytesAt_off hp _ hC 0x398 (fun i hi => by rw [len_leBytes64] at hi; omega) c18,
      bytesAt_off0 hp mallocLockAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (notA2_img hsi hsep (heapStatic_image (lock_hs i hi)) (lock_notAct i hi)))
        (fun i hi => by rw [len_leBytes32] at hi; exact hi) c19,
      bytesAt_off0 hp mallocReplacedAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (notA2_img hsi hsep (heapStatic_image (repl_hs i hi)) (repl_notAct i hi)))
        (fun i hi => by rw [len_leBytes32] at hi; exact hi) c20⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hmas ma hma'
    have hma2 : ma ∈ X.metaAreas := by rw [hma]; exact hma'
    have hQ : ∀ y, y < 24 →
        s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (notA2_reg hsi hsep (Or.inr (Or.inl (inMeta_of hsi hma2 (by omega))))
        (lw2_hdr hsi hma2 hy))
    exact ⟨rwAt_tr hp m1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) m2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (m3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32] at hi; omega) m4⟩
  · have hx : st.freeMetaRing[i] ∈ X.freeMetaRing := by rw [hfr]; exact List.getElem_mem hi
    obtain ⟨f1, f2⟩ := hfree i hi
    have hreg : ∀ y, y < 16 → InMRegion X rs (st.freeMetaRing[i] + BitVec.ofNat 64 y) := by
      intro y hy
      obtain ⟨_, ma, hma, k, hk, he⟩ := si_freeMeta hsi _ hx
      have hk' := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hk'
      rw [he, add_ofNat_add]
      exact Or.inr (Or.inl (inMeta_of hsi hma (by omega)))
    have hQ : ∀ y, y < 16 → s2.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) =
        s1.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (notA2_reg hsi hsep (hreg y hy) (lw2_free hsi hx hy))
    refine ⟨bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) f1, ?_⟩
    have f2' : BytesAt s1.mem (st.freeMetaRing[i] + BitVec.ofNat 64 8)
        (leBytes64 (ringNext st.freeMetaRing i)) := f2
    exact bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) f2'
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
      bytesAt_off hp _ hmF 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
      v4, v3,
      bytesAt_off hp _ hmF 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
      bytesAt_off0 hp _ (Q := fun y => y < fpLen x) hbF (fun i hi => by
        rw [len_leBytes64] at hi; omega) h7,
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
-- module Solutions.Q851L.Q812.NtFree_R46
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

theorem md {a b : BitVec 64} (ha : MS a) (hb : MS b) {o1 o2 : Nat} (h1 : o1 < 40) (h2 : o2 < 40)
    (h : a + BitVec.ofNat 64 o1 = b + BitVec.ofNat 64 o2) : a = b ∧ o1 = o2 := by
  have e := ms_eq ha hb h1 h2 h
  subst e
  exact ⟨rfl, ms_off ha h1 h2 h⟩

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R47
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
  bytesAt_wr (Q772.Wrote.w64 (A := fun z => ∃ j < 8, z = c + BitVec.ofNat 64 j) v
    (fun j hj => ⟨j, hj, rfl⟩) hrw) (fun i hi ⟨j, hj, he⟩ => hd i hi j hj he) h

theorem mne {S T : BitVec 64} (hS : MS S) (hT : MS T) {o1 o2 : Nat} (h1 : o1 < 40) (h2 : o2 < 40)
    (h : S ≠ T ∨ o1 ≠ o2) : S + BitVec.ofNat 64 o1 ≠ T + BitVec.ofNat 64 o2 := fun e => by
  obtain ⟨a, b⟩ := md hS hT h1 h2 e
  rcases h with h | h
  · exact h a
  · exact h b

section
variable {m : Memory} {M Pv N AH : BitVec 64} {sc : Nat}

theorem len8 {i : Nat} {v : BitVec 64} (hi : i < (leBytes64 v).length) : i < 8 := by
  simp [leBytes64] at hi; omega

end

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R48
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

theorem a0 (S : BitVec 64) : S = S + BitVec.ofNat 64 0 := by simp

end

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R49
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

end

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_N11
/-!
# q812 `nontrivial_free` (Brief S): pushing an in-flight `meta` on the free ring

After the nested call, `free_meta(g)` queues `g`'s `meta` `M` (in flight during the call) on the free
ring. `flight_form`: a carved slot is `MS` and lies in a `meta_area` page. `si_push`: `StateInv`
survives appending such an `M` (on neither the ring nor a group). `mrep_push`: `MRep` of the state
with `M` appended, from `MRep` before, the stores `HQ` (`M`'s 40 bytes, the ring's links, the ring
head), the new head word and the ring's links.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

section
variable {X : MallocngState} {M : BitVec 64} {env : HeapEnv} {rs : List (BitVec 64 × Nat)}

/-- A carved `meta` slot: `MS`, its 40 bytes in a `meta_area` page. -/
theorem flight_form (hsi : StateInv X)
    (h : ∃ ma ∈ X.metaAreas, ∃ k < ma.carvedSlots, M = ma.base + BitVec.ofNat 64 (24 + 40 * k)) :
    MS M ∧ (∀ y, y < 40 → InMetaArea X (M + BitVec.ofNat 64 y)) ∧ M ≠ 0#64 := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT PURE_MMAP_MIN_ADDR at hc
  refine ⟨⟨ma.base, k, hc.2.1, hc.2.2.2.1, by omega, rfl⟩, fun y hy => ?_, fun h0 => ?_⟩
  · rw [add_ofNat_add]; exact inMeta_of hsi hma (by omega)
  · have := congrArg BitVec.toNat h0
    rw [toNat_add_ofNat _ _ (by omega)] at this
    simp at this

end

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

/-- Every `StateInv` state meets `StateInvTrim` (copy of `Q812AS.MPT.stateInvTrim_of`, IC56). -/
theorem sit_trim {st : MallocngState} (h : StateInv st) : StateInvTrim st := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := h
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, fun g hg => ?_, c25, c26, c27, c28⟩
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24⟩ := c24 g hg
  exact ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, fun a b => Or.inl (d14 a b), d15,
    d16, d17, d18, d19, d20, d21, d22, d23, d24⟩

theorem trim_of_sit {p : MArgs} {st : MallocngState} (h : SIT p st) : StateInvTrim st :=
  h.elim sit_trim (·.2)

theorem spostT_of {env : HeapEnv} {p : MArgs} {w : MOut} {s₀ s : State} (h : SPost env p w s₀ s) :
    SPostT env p w s₀ s :=
  ⟨h.1, h.2.1, Or.inl h.2.2.1, h.2.2.2⟩

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.si (c : SC env p s) : StateInv p.st := (c.pre false).1
theorem SC.anl (c : SC env p s) (b : Bool) : AvailNotLazy (s b) p.st := (c.pre b).2.1
theorem SC.mx (c : SC env p s) : MExtraInv p.st := (c.pre false).2.2.1
theorem SC.net (c : SC env p s) : NoEmptyTrimmed p.st := (c.pre false).2.2.2.1
theorem SC.mb (c : SC env p s) (b : Bool) : MBody env p.L p.st p.rs p.fl (s b) :=
  (c.pre b).2.2.2.2.1
theorem SC.sec (c : SC env p s) (b : Bool) : MSecPre env p (s b) := (c.pre b).2.2.2.2.2.1
theorem SC.s0 (c : SC env p s) : ¬ p.sec.regs 0 := (c.pre false).2.2.2.2.2.2.1
theorem SC.stk (c : SC env p s) (b : Bool) : StackOk p.stackLo (allocSlotStack p.sc) (s b) :=
  (c.pre b).2.2.2.2.2.2.2.2.1
theorem SC.x0 (c : SC env p s) (b : Bool) : (s b).regs.read 0 = BitVec.ofNat 64 p.sc :=
  (c.pre b).2.2.2.2.2.2.2.2.2.1
theorem SC.x1 (c : SC env p s) (b : Bool) : (s b).regs.read 1 = BitVec.ofNat 64 p.req :=
  (c.pre b).2.2.2.2.2.2.2.2.2.2.1
theorem SC.sc48 (c : SC env p s) : p.sc < 48 := (c.pre false).2.2.2.2.2.2.2.2.2.2.2.1
theorem SC.fit (c : SC env p s) : p.req + 4 ≤ Mng.sizeClassStride p.sc :=
  (c.pre false).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem SC.phys (c : SC env p s) (b : Bool) :
    (if metaShort p.st (slotDepth p.sc) then 8192 else 0) + 1081344 ≤ (s b).physMemAvail :=
  (c.pre b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem SC.bB (c : SC env p s) : 1081344 ≤ p.B := (c.pre false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem SC.short (c : SC env p s) : metaShort p.st (slotDepth p.sc) = true → nextReserveBytes p.st ≤ p.B :=
  (c.pre false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem SC.va (c : SC env p s) (b : Bool) :
    VaRoom (s b).mem ((if metaShort p.st (slotDepth p.sc) then 1 else 0) + 1) p.B :=
  (c.pre b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem SC.sp (c : SC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

theorem SC.os (c : SC env p s) : Arm64Ct.OsLowEq (s false).os (s true).os :=
  c.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem SC.code (c : SC env p s) (b : Bool) : Q772.Code (s b).mem :=
  Q772.code_of_loaded (c.ld b)

/-- The entry pc is not a return address. -/
theorem SC.ra_ne (c : SC env p s) (b : Bool) : (0x100be24#64 : BitVec 64) ≠ (s b).regs.read 30 := by
  intro e
  have := c.ra b
  rw [← e] at this
  simp at this

/-- `QS` at a return. -/
theorem finalS (c : SC env p s) {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState} (w : MOut)
    (hT : ∀ b, Q812L2.SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (O b))
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → r b j = (s b).regs.read j)
    (hr0 : r false 0#5 = r true 0#5)
    (himg : ∀ b a, InImage a → (M b).perm a = (s b).mem.perm a ∧
      (M b).vmMeta a = (s b).mem.vmMeta a ∧ (¬ HeapStatic a → (M b).read8 a = (s b).mem.read8 a))
    (hfz : ∀ b a, ¬ InImage a → ¬ Ag (s b).mem (M b) a → ∀ q, (s b).mem.perm a = some q →
      q.frozen = false)
    (hpe : ∀ a, (M false).perm a = (M true).perm a)
    (hve : ∀ a, (M false).vmMeta a = (M true).vmMeta a)
    (hML : ∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a →
      (M false).read8 a = (M true).read8 a)
    (hos : Arm64Ct.OsLowEq (O false) (O true))
    (hpost : ∀ b, SPost env p w (s b) (T b)) :
    QS env p s T := by
  have hld : ∀ b, ImageLoaded (T b) := fun b => by
    refine Q812AM3.imageLoaded_img (c.ld b) (fun a ha => ?_) (fun a ha hn => ?_)
      (fun a ha => Q812AM3.ctx_rw (c.mb b).1.1 ha)
    · rw [(hT b).mem]; exact himg b a ha
    · rw [(hT b).mem] at hn; exact hfz b a ha hn
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
  refine ⟨fun b => Or.inl ⟨(hT b).status, (hT b).pc, (hT b).sp⟩, hld false, hld true, w, ?_,
    fun b => ?_⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hT false).regs, (hT true).regs]
      simp only [mSecOut, Arm64Ct.Secrets.afterCall, not_or, not_and, Decidable.not_not] at hi
      by_cases h19 : 19 ≤ i.toNat
      · rw [hr false i h19, hr true i h19]; exact lr i hi.1
      · have : i = 0#5 := hi.2 (by omega)
        subst this; exact hr0
    · rw [(hT false).vregs, (hT true).vregs]
      simp only [mSecOut, Arm64Ct.Secrets.afterCall, not_or, Decidable.not_not] at hi
      exact lvl i hi.1
    · rw [(hT false).mem, (hT true).mem]; exact hpe a
    · rw [(hT false).mem, (hT true).mem]; exact hve a
    · rw [(hT false).mem, (hT true).mem]; exact hML a ha
    · rw [(hT false).sp, (hT true).sp]; exact lsp
    · rw [(hT false).pc, (hT true).pc]; exact lr 30 (c.sec false).2.1
    · rw [(hT false).tp, (hT true).tp]; exact ltp
    · rw [(hT false).fpsr, (hT true).fpsr]; exact lfp
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact lex
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os]; exact hos
  · have h := hT b
    refine ⟨⟨h.tp, fun a ha => ?_, fun a ha => ?_⟩, by rw [h.dit, c.dit b], hpost b⟩
    · rw [h.mem]; exact ⟨(himg b a ha).1, (himg b a ha).2.1⟩
    · rw [h.mem]
      exact (himg b a (Q812W2.img_frozen ha)).2.2
        (fun hs => Q812AM3.heapStatic_not_frozen hs ha)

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
open Q812CF4 (Ag stpPre0 sLd)
open Q812CI (fa fa_add fa_shift MX hgOf avOf fmOf hgOf_some ctx_img2 libc3_wi)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## The frame -/

theorem fa_inSetA (B : BitVec 64) (i : Nat) (hi : i < 12) : Q772.InSet (FA B) (fa B i) 8 := by
  intro c hc
  exact ⟨8 * i + c, by omega, fa_add B i c⟩

theorem fa_rwNA {m : Memory} {B : BitVec 64} (hW : ∀ c, c < 0x60 → IsRw m (B + BitVec.ofNat 64 c))
    (i : Nat) (hi : i < 12) : Q772.RwN m (fa B i) 8 := by
  intro c hc
  rw [fa_add]; exact hW _ (by omega)

theorem fa_apartA (B : BitVec 64) {i j : Nat} (hi : i < 12) (hj : j < 12) (hij : i ≠ j) :
    Q772.Apart (fa B i) 8 (fa B j) 8 := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · refine Q812R3S.apartE _ _ (0#64 - BitVec.ofNat 64 (8 * (j - i))) ?_ ?_ ?_
    · rw [fa_shift B i j (by omega)]; bv_omega
    · rw [BitVec.toNat_sub]; simp; omega
    · rw [BitVec.toNat_sub]; simp; omega
  · refine Q812R3S.apartE _ _ (BitVec.ofNat 64 (8 * (i - j))) ?_ ?_ ?_
    · rw [fa_shift B j i (by omega)]; bv_omega
    · simp; omega
    · simp; omega

theorem rd_faA (m : Memory) (B : BitVec 64) {i j : Nat} (hi : i < 12) (hj : j < 12) (x : BitVec 64) :
    (m.write64 (fa B j) x).read64 (fa B i) = if i = j then x else m.read64 (fa B i) := by
  split
  · subst i; exact Q772.read64_write64_same _ _ _
  · rename_i h; exact Q772.read64_write64_apart _ _ _ _ (fa_apartA B hi hj h)

theorem fa_eqsA (B : BitVec 64) :
    B = fa B 0 ∧ B + 8#64 = fa B 1 ∧ B + 0x10#64 = fa B 2 ∧ B + 0x10#64 + 8#64 = fa B 3 ∧
    B + 0x20#64 = fa B 4 ∧ B + 0x20#64 + 8#64 = fa B 5 ∧ B + 0x30#64 = fa B 6 ∧
    B + 0x30#64 + 8#64 = fa B 7 ∧ B + 0x40#64 = fa B 8 ∧ B + 0x40#64 + 8#64 = fa B 9 ∧
    B + 0x50#64 = fa B 10 ∧ B + 0x50#64 + 8#64 = fa B 11 := by
  unfold fa
  refine ⟨?_, rfl, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_⟩ <;> bv_omega

theorem aM_wrote {u : State} {B : BitVec 64} (hW : ∀ c, c < 0x60 → IsRw u.mem (B + BitVec.ofNat 64 c)) :
    Q772.Wrote (FA B) u.mem (aM u B) := by
  unfold aM
  have w0 := Q772.Wrote.w64 (u.regs.read 29) (fa_inSetA B 0 (by decide)) (fa_rwNA hW 0 (by decide))
  have w1 := w0.trans (Q772.Wrote.w64 (u.regs.read 30) (fa_inSetA B 1 (by decide))
    (w0.rwN (fa_rwNA hW 1 (by decide))))
  have w2 := w1.trans (Q772.Wrote.w64 (u.regs.read 23) (fa_inSetA B 6 (by decide))
    (w1.rwN (fa_rwNA hW 6 (by decide))))
  have w3 := w2.trans (Q772.Wrote.w64 (u.regs.read 24) (fa_inSetA B 7 (by decide))
    (w2.rwN (fa_rwNA hW 7 (by decide))))
  have w4 := w3.trans (Q772.Wrote.w64 (u.regs.read 21) (fa_inSetA B 4 (by decide))
    (w3.rwN (fa_rwNA hW 4 (by decide))))
  have w5 := w4.trans (Q772.Wrote.w64 (u.regs.read 22) (fa_inSetA B 5 (by decide))
    (w4.rwN (fa_rwNA hW 5 (by decide))))
  have w6 := w5.trans (Q772.Wrote.w64 (u.regs.read 25) (fa_inSetA B 8 (by decide))
    (w5.rwN (fa_rwNA hW 8 (by decide))))
  exact w6.trans (Q772.Wrote.w64 (u.regs.read 26) (fa_inSetA B 9 (by decide))
    (w6.rwN (fa_rwNA hW 9 (by decide))))

theorem aM2_wrote {u : State} {B : BitVec 64} (hW : ∀ c, c < 0x60 → IsRw u.mem (B + BitVec.ofNat 64 c)) :
    Q772.Wrote (FA B) u.mem (aM2 u B) := by
  unfold aM2
  have w0 := aM_wrote hW
  have w1 := w0.trans (Q772.Wrote.w64 (u.regs.read 19) (fa_inSetA B 2 (by decide))
    (w0.rwN (fa_rwNA hW 2 (by decide))))
  have w2 := w1.trans (Q772.Wrote.w64 (u.regs.read 20) (fa_inSetA B 3 (by decide))
    (w1.rwN (fa_rwNA hW 3 (by decide))))
  have w3 := w2.trans (Q772.Wrote.w64 (u.regs.read 27) (fa_inSetA B 10 (by decide))
    (w2.rwN (fa_rwNA hW 10 (by decide))))
  exact w3.trans (Q772.Wrote.w64 (u.regs.read 28) (fa_inSetA B 11 (by decide))
    (w3.rwN (fa_rwNA hW 11 (by decide))))

theorem sxtw_sc : ∀ c, c < 48 → sxtwV (BitVec.ofNat 64 c) = BitVec.ofNat 64 c := by decide

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.sp96 (c : SC env p s) : 0x60 ≤ (s false).sp.toNat := by
  have := (c.stk false).1; unfold allocSlotStack at this; omega

theorem SC.aBn (c : SC env p s) : (aB (s false).sp).toNat = (s false).sp.toNat - 0x60 :=
  toNat_subc _ 0x60 c.sp96 (by decide) (by decide)

/-- The frame lies in the stack below the entry `sp`. -/
theorem SC.faStk (c : SC env p s) (b : Bool) {a : BitVec 64} (h : FA (aB (s false).sp) a) :
    stackBelow p.stackLo (s b).sp a := by
  obtain ⟨c', hc', rfl⟩ := h
  have h1 := (c.stk false).1; unfold allocSlotStack at h1
  have h2 := c.aBn
  unfold stackBelow; rw [c.sp b, toNat_add_ofNat _ _ (by omega)]; omega

theorem SC.faRw (c : SC env p s) (b : Bool) {a : BitVec 64} (h : FA (aB (s false).sp) a) :
    IsRw (s b).mem a := ((c.stk b).2.2 a (c.faStk b h)).1

theorem SC.faOth (c : SC env p s) (b : Bool) {a : BitVec 64} (h : FA (aB (s false).sp) a) :
    env.others a ∧ ¬ InImage a :=
  ⟨(c.sec b).2.2 a (c.faStk b h), ((c.stk b).2.2 a (c.faStk b h)).2⟩

/-- The context words and the head group's masks, at a memory that only wrote the frame. -/
theorem mxA (c : SC env p s) {m : Bool → Memory}
    (hW : ∀ b, Q772.Wrote (FA (aB (s false).sp)) (s b).mem (m b)) :
    MX m (activeHeadMeta p.st) (fun c => p.st.usageByClass.getD c 0#64) (avOf p.st) (fmOf p.st) := by
  have hctx : ∀ b, CtxRep (s b).mem p.st := fun b => (c.mb b).1.1
  have hFWo : ∀ b a, FA (aB (s false).sp) a → env.others a ∧ ¬ InImage a := fun b a h => c.faOth b h
  have himg : ∀ (b : Bool) a, InImage a → (m b).read8 a = (s b).mem.read8 a := fun b a ha =>
    (hW b).rd a (fun hf => (hFWo b a hf).2 ha)
  have hmeta : ∀ (b : Bool) (g : GroupDesc), g ∈ p.st.groups → ∀ y, y < 40 →
      (m b).read8 (g.metaAddr + BitVec.ofNat 64 y) = (s b).mem.read8 (g.metaAddr + BitVec.ofNat 64 y) :=
    fun b g hg y hy => (hW b).rd _ (fun hf => by
      have hm := Q812Rq.metaIn c.si hg hy
      exact ((c.mb false).2.1.1 _ (Or.inr (Or.inl hm))).2.2.1 (hFWo b _ hf).1)
  refine ⟨fun b => ?_, fun b => ?_, fun b c' hc => ?_, fun b c' hc => ?_, fun b c' hc hne => ?_,
    fun b c' hc hne => ?_⟩
  · rw [himg b _ Q812CI.libc3_img]; exact (c.mb b).2.2.2.2.2.2.2.2.2.2.2.1
  · exact Q772.canRead_rw (fun i hi => (hW b).isRw ((c.eok b).2.1 _ (libc3_wi i hi)))
  · refine Q812AM3.bytesAt_wrote (hW b) (fun i hi hf => (hFWo b _ hf).2 ?_)
      ((hctx b).2.2.2.2.2.2.2.2.2.2.2.1 c' hc)
    have : i < 8 := by simpa [leBytes64] using hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ctx_img2 (by omega)
  · refine Q812AM3.bytesAt_wrote (hW b) (fun i hi hf => (hFWo b _ hf).2 ?_)
      ((hctx b).2.2.2.2.2.2.2.2.2.2.2.2.1 c' hc)
    have : i < 8 := by simpa [leBytes64] using hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ctx_img2 (by omega)
  · obtain ⟨g, hg, hh, he⟩ := hgOf_some hne
    have h4 := ((c.mb b).1.2.2.2.1 g hg).2.2.2.1
    unfold avOf; rw [hh, he]
    intro i hi
    have hi4 : i < 4 := by simpa [leBytes32] using hi
    have e : g.metaAddr + 0x18#64 + BitVec.ofNat 64 i = g.metaAddr + BitVec.ofNat 64 (24 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨(hW b).isRw (h4 i hi).1, ?_⟩
    rw [e, hmeta b g hg _ (by omega), ← e]; exact (h4 i hi).2
  · obtain ⟨g, hg, hh, he⟩ := hgOf_some hne
    have h5 := ((c.mb b).1.2.2.2.1 g hg).2.2.2.2.1
    unfold fmOf; rw [hh, he]
    intro i hi
    have hi4 : i < 4 := by simpa [leBytes32] using hi
    have e : g.metaAddr + 0x1c#64 + BitVec.ofNat 64 i = g.metaAddr + BitVec.ofNat 64 (28 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨(hW b).isRw (h5 i hi).1, ?_⟩
    rw [e, hmeta b g hg _ (by omega), ← e]; exact (h5 i hi).2

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_C
/-!
# q812 `alloc_slot` (Brief T): the prologue run

`proRun`: from the entry, through the prologue and the reads of `ctx.active[sc]` and its
`avail_mask`, to the three continuations:
* `0x100c02c` (the head group has an available slot: the fast claim);
* `0x100be60` (the head group's `avail_mask` is zero: the rest of `try_avail`);
* `0x100c0a4` (the ring is empty: `alloc_group`, after the lazy saves of `x19`, `x20`, `x27`, `x28`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag stpPre0 sLd)
open Q812CI (fa fa_add fa_shift MX hgOf avOf fmOf hgOf_some ctx_img2 libc3_wi)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The prologue and the first dispatch. -/
theorem proRun {k : State → State} {Q : (Bool → State) → Prop} (c : SC env p s)
    (HF : activeHeadMeta p.st p.sc ≠ 0#64 → avOf p.st p.sc ≠ 0#32 →
      ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100c02c#64 (aB (s false).sp) (aM (s b) (aB (s false).sp))
        (upd (aR (s b) (aB (s false).sp) p.sc p.req (activeHeadMeta p.st p.sc)) 0#5
          (BitVec.setWidth 64 (avOf p.st p.sc))) none (s b).os) → TR k s T Q)
    (HA : activeHeadMeta p.st p.sc ≠ 0#64 → avOf p.st p.sc = 0#32 →
      ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100be60#64 (aB (s false).sp) (aM (s b) (aB (s false).sp))
        (upd (aR (s b) (aB (s false).sp) p.sc p.req (activeHeadMeta p.st p.sc)) 0#5 0#64) none
        (s b).os) → TR k s T Q)
    (HE : activeHeadMeta p.st p.sc = 0#64 →
      ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100c0a4#64 (aB (s false).sp) (aM2 (s b) (aB (s false).sp))
        (aR (s b) (aB (s false).sp) p.sc p.req 0#64) none (s b).os) → TR k s T Q) :
    TR k s s Q := by
  have hsc := c.sc48
  have hal := c.al false
  have h96 := c.sp96
  have hBn := c.aBn
  have hFW : ∀ b c', c' < 0x60 → IsRw (s b).mem (aB (s false).sp + BitVec.ofNat 64 c') :=
    fun b c' hc' => c.faRw b ⟨c', hc', rfl⟩
  have M := mxA c (fun b => aM_wrote (hFW b))
  have M2 := mxA c (fun b => aM2_wrote (hFW b))
  generalize hSP : (s false).sp = SP at HF HA HE hal h96 hBn hFW M M2
  generalize hB : aB SP = B at HF HA HE hBn hFW M M2
  have hsp : ∀ b, (s b).sp = SP := fun b => (c.sp b).trans hSP
  have hS : ∀ b, SV (s b) (s b) 0x100be24#64 SP (s b).mem (fun j => (s b).regs.read j) none
      (s b).os := fun b => by
    have := sv_entry (s b) (c.code b) (c.run b) (c.dit b)
    rw [c.pc b, hsp b] at this; exact this
  have hle : ∀ b, SP.toNat ≤ (s b).sp.toNat := fun b => by rw [hsp b]; exact Nat.le_refl _
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [hsp b]; omega
  have hal' : B.toNat % 16 = 0 := by omega
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := fa_eqsA B
  have hw : ∀ b i, i < 12 → Q772.RwN (s b).mem (fa B i) 8 := fun b i hi => fa_rwNA (hFW b) i hi
  have hBd : SP + 0xffffffffffffffa0#64 = B := by rw [← hB]; rfl
  -- stp x29, x30, [sp, #-0x60]!
  refine stpPre0 hS hle (fun b => c.ra_ne b) hal 0xae24 0xffffffffffffffa0#64 0x100be28#64 rfl
    (fun b => by rw [hBd, e0]; exact hw b 0 (by decide))
    (fun b => by rw [hBd, e1]; exact hw b 1 (by decide)) (fun T hT => ?_)
  rw [hBd] at hT
  -- mov x29, sp
  refine stR hT hlt 0xae28 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100be2c#64 29
    (fun _ => B) rfl
    (fun b => by rw [Q812W2.x_movsp]; simp [(hT b).sp, (hT b).pc]) (fun T hT' => ?_)
  clear hT
  -- stp x23, x24, [sp, #0x30]
  refine stStp hT' hlt hal' 0xae2c 23 24 0x30#64 0x100be30#64 rfl
    (fun b => by
      rw [e6]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (hw b 6 (by decide))))
    (fun b => by
      rw [e7]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (hw b 7 (by decide))))
    (fun T hT => ?_)
  clear hT'
  -- sxtw x23, w0
  refine stR hT hlt 0xae30 (.bitfield .W64 .SBFM (.gpr 23#5) (.gpr 0#5) 0 31) 0x100be34#64 23
    (fun _ => BitVec.ofNat 64 p.sc) rfl
    (fun b => by
      have e : sxtwV ((T b).regs.read 0#5) = BitVec.ofNat 64 p.sc := by
        rw [(hT b).regs]; simp only [upd]
        have hx0 : (s b).regs.read 0#5 = BitVec.ofNat 64 p.sc := c.x0 b
        rw [if_neg (by decide), hx0, sxtw_sc _ hsc]
      rw [x_sxtw _ _ _ rfl rfl, e, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- stp x21, x22, [sp, #0x20]
  refine stStp hT' hlt hal' 0xae34 21 22 0x20#64 0x100be38#64 rfl
    (fun b => by
      rw [e4]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
        (Q772.rwN_write64 _ _ (hw b 4 (by decide))))))
    (fun b => by
      rw [e5]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
        (Q772.rwN_write64 _ _ (hw b 5 (by decide))))))
    (fun T hT => ?_)
  clear hT'
  -- adrp x22, ctx
  refine stR hT hlt 0xae38 (.adr true (.gpr 22#5) 0x6000#64) 0x100be3c#64 22
    (fun _ => 0x1011000#64) rfl
    (fun b => by
      rw [x_adrp _ _ _ rfl, (hT b).pc,
        show (0x100be38#64 &&& 0xfffffffffffff000#64) + 0x6000#64 = 0x1011000#64 by decide]
      rfl) (fun T hT' => ?_)
  clear hT
  -- add x3, x22, #0x218
  refine stR hT' hlt 0xae3c (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 22#5) 0x218#12 false)
    0x100be40#64 3 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT' b).regs, (hT' b).pc]; simp) (fun T hT => ?_)
  clear hT'
  -- stp x25, x26, [sp, #0x40]
  refine stStp hT hlt hal' 0xae40 25 26 0x40#64 0x100be44#64 rfl
    (fun b => by
      rw [e8]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
        (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (hw b 8 (by decide))))))))
    (fun b => by
      rw [e9]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
        (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (hw b 9 (by decide))))))))
    (fun T hT' => ?_)
  clear hT
  -- mov x25, x1
  refine stR hT' hlt 0xae44 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 1#5) .LSL 0) 0x100be48#64 25
    (fun _ => BitVec.ofNat 64 p.req) rfl
    (fun b => by
      have hx1 : (s b).regs.read 1#5 = BitVec.ofNat 64 p.req := c.x1 b
      rw [Q812W2.x_movx _ _ _ rfl rfl, (hT' b).regs, (hT' b).pc]; simp [hx1])
    (fun T hT => ?_)
  clear hT'
  -- add x1, x23, #0xa
  refine stR hT hlt 0xae48 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 23#5) 0x00a#12 false) 0x100be4c#64 1
    (fun _ => BitVec.ofNat 64 (p.sc + 10)) rfl (fun b => by
      have e : BitVec.ofNat 64 p.sc + 10#64 = BitVec.ofNat 64 (p.sc + 10) := by
        apply BitVec.eq_of_toNat_eq; simp; try omega
      simp [(hT b).regs, (hT b).pc, Q812W2.addWC_add]
      rw [e]) (fun T hT' => ?_)
  clear hT
  -- mov x21, x23
  refine stR hT' hlt 0xae4c (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 23#5) .LSL 0) 0x100be50#64 21
    (fun _ => BitVec.ofNat 64 p.sc) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hT' b).regs, (hT' b).pc]; simp)
    (fun T hT => ?_)
  clear hT'
  -- the frame written so far is `aM`
  have hmA : ∀ b, (((((((((s b).mem.write64 B ((s b).regs.read 29)).write64
      (B + 8#64) ((s b).regs.read 30)).write64 (B + 0x30#64)
      ((s b).regs.read 23)).write64 (B + 0x30#64 + 8#64) ((s b).regs.read 24)).write64 (B + 0x20#64)
      ((s b).regs.read 21)).write64 (B + 0x20#64 + 8#64) ((s b).regs.read 22)).write64 (B + 0x40#64)
      ((s b).regs.read 25)).write64 (B + 0x40#64 + 8#64) ((s b).regs.read 26)) = aM (s b) B := by
    intro b; unfold aM; rw [← e0, ← e1, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9]
  have hT0 : ∀ b, SV (s b) (T b) 0x100be50#64 B (aM (s b) B)
      (upd (upd (upd (upd (upd (upd (upd (fun j => (s b).regs.read j) 29#5 B) 23#5
        (BitVec.ofNat 64 p.sc)) 22#5 0x1011000#64) 3#5 0x1011218#64) 25#5 (BitVec.ofNat 64 p.req)) 1#5
        (BitVec.ofNat 64 (p.sc + 10))) 21#5 (BitVec.ofNat 64 p.sc)) none (s b).os := fun b =>
    (hT b).cast rfl rfl (by rw [← hmA b]; simp [upd]) (fun _ => rfl)
  clear hT
  -- ldr x2, [x3, x1, lsl #3]
  have hu := fun b => Q812C.u64_read (M.ah b p.sc hsc)
  refine sLd hT0 hlt 0xae50 .W64 .X64 2#5 (.RegOffset (.gpr 3#5) (.gpr 1#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) (fun _ => activeHeadMeta p.st p.sc) rfl
    (fun b => by
      simp [(hT0 b).regs, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hu b).2) (fun b => by simp [(hu b).1]) (fun T hT => ?_)
  clear hT0
  by_cases h0 : activeHeadMeta p.st p.sc = 0#64
  · -- cbz x2 taken: the ring is empty
    refine stJ hT hlt 0xae54 (.cbz .W64 false (.gpr 2#5) 0x248#64) 0x100c09c#64 rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, h0]) (fun T hT' => ?_)
    clear hT
    -- stp x19, x20, [sp, #0x10]
    have r2 : ∀ b, Q772.RwN (aM (s b) B) (fa B 2) 8 := fun b => by
      unfold aM; iterate 8 apply Q772.rwN_write64
      exact hw b 2 (by decide)
    have r3 : ∀ b, Q772.RwN (aM (s b) B) (fa B 3) 8 := fun b => by
      unfold aM; iterate 8 apply Q772.rwN_write64
      exact hw b 3 (by decide)
    have r10 : ∀ b, Q772.RwN (aM (s b) B) (fa B 10) 8 := fun b => by
      unfold aM; iterate 8 apply Q772.rwN_write64
      exact hw b 10 (by decide)
    have r11 : ∀ b, Q772.RwN (aM (s b) B) (fa B 11) 8 := fun b => by
      unfold aM; iterate 8 apply Q772.rwN_write64
      exact hw b 11 (by decide)
    refine stStp hT' hlt hal' 0xb09c 19 20 0x10#64 0x100c0a0#64 rfl
      (fun b => by rw [e2]; exact r2 b) (fun b => by rw [e3]; exact r3 b) (fun T hT => ?_)
    clear hT'
    refine stStp hT hlt hal' 0xb0a0 27 28 0x50#64 0x100c0a4#64 rfl
      (fun b => by rw [e10]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (r10 b)))
      (fun b => by rw [e11]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (r11 b)))
      (fun T hT' => ?_)
    clear hT
    refine HE h0 T (fun b => ((hT' b).weak).cast rfl rfl ?_ (fun j => ?_))
    · unfold aM2; rw [← e2, ← e3, ← e10, ← e11]; simp [upd]
    · unfold aR; simp only [h0]
  · -- cbz x2 not taken
    refine stJ hT hlt 0xae54 (.cbz .W64 false (.gpr 2#5) 0x248#64) 0x100be58#64 rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, h0]) (fun T hT' => ?_)
    clear hT
    -- ldr w0, [x2, #0x18]
    have hv := fun b => Q812C.u32_read (M.av b p.sc hsc h0)
    refine sLd hT' hlt 0xae58 .W32 .W32 0#5 (.Offset (.gpr 2#5) 0x18#64)
      (activeHeadMeta p.st p.sc + 0x18#64) (fun _ => BitVec.setWidth 64 (avOf p.st p.sc)) rfl
      (fun b => by simp [(hT' b).regs]) (fun b => (hv b).2) (fun b => by simp [(hv b).1])
      (fun T hT => ?_)
    clear hT'
    by_cases ha : avOf p.st p.sc = 0#32
    · refine stJ hT hlt 0xae5c (.cbz .W32 true (.gpr 0#5) 0x1d0#64) 0x100be60#64 rfl
        (fun b => by simp [(hT b).regs, (hT b).pc, ha]) (fun T hT' => ?_)
      refine HA h0 ha T (fun b => ((hT' b).weak).cast rfl rfl rfl (fun j => ?_))
      unfold aR; simp only [ha]; rfl
    · refine stJ hT hlt 0xae5c (.cbz .W32 true (.gpr 0#5) 0x1d0#64) 0x100c02c#64 rfl
        (fun b => by simp [(hT b).regs, (hT b).pc, Q812CI.sw_ne ha]) (fun T hT' => ?_)
      exact HF h0 ha T (fun b => ((hT' b).weak).cast rfl rfl rfl (fun j => rfl))

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_D
/-!
# q812 `alloc_slot` (Brief T): the path obligations, the recursion and the contract

The run of `alloc_slot(sc, req)` splits at the prologue's dispatch (`proRun`) and at the recursive
call `0x100c50c → 0x100be24` (nested group). The remaining path segments are named obligations,
each from a precise state shape to the stop `QS`:

* `FastK` — `0x100c02c`: the ring head has an available slot (`try_avail`'s claim and return);
* `AvK` — `0x100be60`: the ring head's `avail_mask` is zero (the rest of `try_avail`: dequeue,
  rotation, activation, `activate_group`, `decay_bounces`, the claim); it may continue into
  `alloc_group` through `GrpCont` (dequeued single full group);
* `GrpPre NI` — `0x100c0a4` (`alloc_group` from an empty ring, shape `GE`): `__malloc_alloc_meta`,
  the counts, the mapped group to the return, and the nested group up to the recursive call,
  which it hands to `NestCont` with the outer data `NI`;
* `NestPost NI` — after the recursive call returns (`0x100c510`, the inner contract's post): the
  parent slot's `enframe`, the canaries, the group set-up, `queue` and the return.

`nestCall` wires the recursive call (`treach_call` on the contract for smaller `slotDepth`),
`cs_all` is the strong induction on `slotDepth`, and `allocSlot_of` gives the published statement
from the four obligations (for any choice of the shared outer data `NI`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CI (fa hgOf avOf fmOf)

/-! ## `alloc_group`'s entry `0x100c0a4` -/

theorem gr_aR (u : State) (B : BitVec 64) (sc req : Nat) (x2 : BitVec 64) :
    GR u B sc req (aR u B sc req x2) := by
  unfold GR aR
  refine ⟨by simp [upd], by simp [upd], by simp [upd], by simp [upd], by simp [upd], fun j hj => ?_⟩
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [upd]

/-! ## The recursive call -/

/-! ## The path obligations -/

section
variable {k : State → State} {env : HeapEnv} {NI : NIT}

theorem sc_of {p : MArgs} {s : Bool → State} (hpc : ∀ b, (s b).pc = 0x100be24#64)
    (hrun : ∀ b, (s b).status = .Running) (hld : ∀ b, ImageLoaded (s b))
    (hpre : ∀ b, EnvOk (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
      (s b).regs.read 30 ∈ [0x100ca5c#64, 0x100c510#64] ∧ SPre env p (s b))
    (hlow : Arm64Ct.LowEq p.sec (s false) (s true)) : SC env p s :=
  ⟨hpc, hrun, hld, fun b => (hpre b).1, fun b => (hpre b).2.1, fun b => (hpre b).2.2.1,
    fun b => (hpre b).2.2.2.1, fun b => (hpre b).2.2.2.2, hlow⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_E
/-!
# q812 `alloc_slot` (Brief T): the claim and the return, `0x100c02c`–`0x100c074`

`neg w3, w0; bic w1, w0, w3; str w1, [x2, #0x18]; ands w0, w3, w0; b.eq; neg w3, w0;
mov w2, #0xe629; and w0, w3, w0; movk w2, #0x76b, lsl #16; nop; adr x1, debruijn32; mul w0, w0, w2;
lsr w0, w0, #27; ldrb w0, [x1, w0, uxtw]; ldp x21, x22, [sp, #0x20]; ldp x23, x24, [sp, #0x30];
ldp x25, x26, [sp, #0x40]; ldp x29, x30, [sp], #0x60; ret`.

`claimRun`: generic in the memory and the registers (also the tail of `try_avail`'s slow paths):
with `x0 = avail ≠ 0` and `x2` the group's `meta`, the lowest set bit `i = ctz32Pure avail` is
cleared in memory (`Q812CI.clM`), `x0 = i`, the callee-saved registers reloaded from the frame and
the return taken.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa clM t_negW t_andW t_andsW fand wS32 lsb_ctz bit1 neg_shl lsb_odd deb_pow2 deb_read'
  stRF sSt sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem t_bicW (u : State) (d n m : BitVec 5) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .BIC (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x &&& ~~~y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg,
    CpuState.readReg32, CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]

theorem and_not_and (x y : BitVec 32) : x &&& ~~~y = x &&& ~~~(y &&& x) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
  cases x.getLsbD j <;> cases y.getLsbD j <;> rfl

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

/-- The claim and the return. -/
theorem claimRun {MT : BitVec 64} {AV : BitVec 32}
    (hS : ∀ b, SV (E b) (S b) 0x100c02c#64 B (m b) (v b) none (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0)
    (hle : ∀ b, (B + 0x60#64).toNat ≤ (s b).sp.toNat)
    (hra : ∀ b, (0x100c074#64 : BitVec 64) ≠ (s b).regs.read 30)
    (h0 : ∀ b, v b 0#5 = BitVec.setWidth 64 AV) (h2 : ∀ b, v b 2#5 = MT) (hne : AV ≠ 0#32)
    (hav : ∀ b, U32At (m b) (MT + 0x18#64) AV)
    (hro : ∀ b, Q812C.RoData (clM (m b) MT AV))
    (hcode : ∀ b, Q772.Code (clM (m b) MT AV))
    (hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (clM (m b) MT AV) (B + BitVec.ofNat 64 o) 8)
    (H : ∀ T : Bool → State, (∀ b, ∃ r : BitVec 5 → BitVec 64,
      SV (E b) (T b) ((clM (m b) MT AV).read64 (B + 8#64)) (B + 0x60#64) (clM (m b) MT AV) r none
        (O b) ∧
      r 0#5 = BitVec.ofNat 64 (ctz32Pure AV) ∧
      r 21#5 = (clM (m b) MT AV).read64 (B + 0x20#64) ∧
      r 22#5 = (clM (m b) MT AV).read64 (B + 0x20#64 + 8#64) ∧
      r 23#5 = (clM (m b) MT AV).read64 (B + 0x30#64) ∧
      r 24#5 = (clM (m b) MT AV).read64 (B + 0x30#64 + 8#64) ∧
      r 25#5 = (clM (m b) MT AV).read64 (B + 0x40#64) ∧
      r 26#5 = (clM (m b) MT AV).read64 (B + 0x40#64 + 8#64) ∧
      r 29#5 = (clM (m b) MT AV).read64 B ∧
      r 30#5 = (clM (m b) MT AV).read64 (B + 8#64) ∧
      ∀ j : BitVec 5, (j = 19#5 ∨ j = 20#5 ∨ j = 27#5 ∨ j = 28#5 ∨ j = 31#5) → r j = v b j) →
      TR k s T Q) :
    TR k s S Q := by
  obtain ⟨hlsb, hbit, hi32⟩ := lsb_ctz hne
  generalize hi : ctz32Pure AV = i at hlsb hbit hi32 H
  have hLB : (1#32 <<< i : BitVec 32) ≠ 0#32 := by
    intro hz
    have := congrArg (fun x : BitVec 32 => x.getLsbD i) hz
    simp [bit1 hi32 hi32] at this
  have hneg : (0#32 - (1#32 <<< i)) &&& (1#32 <<< i) = 1#32 <<< i := by
    have hod : (1#32 : BitVec 32).getLsbD 0 = true := rfl
    rw [neg_shl, ← BitVec.shiftLeft_and_distrib, lsb_odd hod]
  obtain ⟨hI32, hK⟩ := deb_pow2 i hi32
  have em : ∀ b, clM (m b) MT AV = (m b).write32 (MT + 0x18#64) (AV &&& ~~~(1#32 <<< i)) := fun b => by
    rw [clM, hi]
  simp only [em] at hro hcode hfr H
  have hbic : AV &&& ~~~(0#32 - AV) = AV &&& ~~~(1#32 <<< i) := by rw [and_not_and, hlsb]
  generalize hLBd : 1#32 <<< i = LB at hlsb hLB hneg hI32 hK hro hcode hfr H hbic
  -- neg w3, w0
  refine stR hS hlt 0xb02c (.addSubShift .W32 .SUB (.gpr 3#5) .xzr (.gpr 0#5) .LSL 0) 0x100c030#64 3#5
    (fun _ => BitVec.setWidth 64 (0#32 - AV)) rfl (fun b => by
      rw [t_negW _ 3#5 0#5 AV (by rw [(hS b).regs]; exact h0 b) rfl rfl, (hS b).pc]; rfl)
    (fun T hT => ?_)
  -- bic w1, w0, w3
  refine stR hT hlt 0xb030 (.logicalShift .W32 .BIC (.gpr 1#5) (.gpr 0#5) (.gpr 3#5) .LSL 0)
    0x100c034#64 1#5 (fun _ => BitVec.setWidth 64 (AV &&& ~~~LB)) rfl (fun b => by
      rw [t_bicW _ 1#5 0#5 3#5 AV (0#32 - AV) (by rw [(hT b).regs]; simp [upd, h0 b])
        (by rw [(hT b).regs]; simp [upd]) rfl rfl rfl, (hT b).pc, hbic]; rfl)
    (fun T hT' => ?_)
  clear hT
  -- str w1, [x2, #0x18]
  have hrw : ∀ b, Q772.RwN (m b) (MT + 0x18#64) 4 := fun b => Q812C.rwN_of (hav b) 4 (by simp [leBytes32])
  refine sSt hT' hlt 0xb034 .W32 (.gpr 1#5) (.Offset (.gpr 2#5) 0x18#64) (MT + 0x18#64)
    (fun _ => BitVec.setWidth 64 (AV &&& ~~~LB)) rfl
    (fun b => by simp [(hT' b).regs, h2 b]) hrw (fun b => by simp [(hT' b).regs])
    (fun b => by rw [wS32]; exact hcode b) (fun T hT => ?_)
  clear hT'
  have em2 : ∀ b, (m b).writeSized .W32 (MT + 0x18#64) (BitVec.setWidth 64 (AV &&& ~~~LB)) =
      (m b).write32 (MT + 0x18#64) (AV &&& ~~~LB) := fun b => by rw [wS32]
  simp only [em2] at hT
  -- ands w0, w3, w0
  refine stRF hT hlt 0xb038 (.logicalShift .W32 .ANDS (.gpr 0#5) (.gpr 3#5) (.gpr 0#5) .LSL 0)
    0x100c03c#64 0#5 (fun _ => BitVec.setWidth 64 ((0#32 - AV) &&& AV))
    (fun _ => fand ((0#32 - AV) &&& AV)) rfl (fun b => by
      rw [t_andsW _ 0#5 3#5 0#5 (0#32 - AV) AV (by rw [(hT b).regs]; simp [upd])
        (by rw [(hT b).regs]; simp [upd, h0 b]) rfl rfl rfl, (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  rw [hlsb] at hT'
  -- b.eq (not taken)
  refine sBc hT' hlt 0xb03c .EQ 0x60#64 0x100c040#64 rfl (by simp [fand, hLB]) (fun T hT => ?_)
  clear hT'
  -- neg w3, w0
  refine stR hT hlt 0xb040 (.addSubShift .W32 .SUB (.gpr 3#5) .xzr (.gpr 0#5) .LSL 0) 0x100c044#64 3#5
    (fun _ => BitVec.setWidth 64 (0#32 - LB)) rfl (fun b => by
      rw [t_negW _ 3#5 0#5 LB (by rw [(hT b).regs]; simp [upd]) rfl rfl, (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  -- mov w2, #0xe629
  refine stR hT' hlt 0xb044 (.moveWide .W32 .MOVZ (.gpr 2#5) 0xe629#16 0) 0x100c048#64 2#5
    (fun _ => 0xe629#64) rfl (fun b => by simp [(hT' b).pc]) (fun T hT => ?_)
  clear hT'
  -- and w0, w3, w0
  refine stR hT hlt 0xb048 (.logicalShift .W32 .AND (.gpr 0#5) (.gpr 3#5) (.gpr 0#5) .LSL 0) 0x100c04c#64 0#5
    (fun _ => BitVec.setWidth 64 ((0#32 - LB) &&& LB)) rfl (fun b => by
      rw [t_andW _ 0#5 3#5 0#5 (0#32 - LB) LB (by rw [(hT b).regs]; rfl)
        (by rw [(hT b).regs]; rfl) rfl rfl rfl, (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  rw [hneg] at hT'
  -- movk w2, #0x76b, lsl #16
  refine stR hT' hlt 0xb04c (.moveWide .W32 .MOVK (.gpr 2#5) 0x076b#16 16) 0x100c050#64 2#5
    (fun _ => 0x076be629#64) rfl (fun b => by simp [(hT' b).pc, (hT' b).regs]) (fun T hT => ?_)
  clear hT'
  -- nop
  refine stJ hT hlt 0xb050 .nop 0x100c054#64 rfl (fun b => by rw [x_nop, (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  -- adr x1, debruijn32
  refine stR hT' hlt 0xb054 (.adr false (.gpr 1#5) 0xffffffffffff44e4#64) 0x100c058#64 1#5
    (fun _ => 0x1000538#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- mul w0, w0, w2
  refine stR hT hlt 0xb058 (.dataProc3 .W32 .MADD (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .xzr) 0x100c05c#64 0#5
    (fun _ => BitVec.setWidth 64 (LB * 0x076be629#32)) rfl (fun b => by
      rw [Q812Re.t_madd32 _ 0#5 0#5 2#5 LB 0x076be629#32
        (by rw [(hT b).regs]; simp [upd]) (by rw [(hT b).regs]; simp only [upd]; simp) rfl rfl rfl,
        (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  -- lsr w0, w0, #27
  refine stR hT' hlt 0xb05c (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 0#5) 27 31) 0x100c060#64 0#5
    (fun _ => BitVec.setWidth 64 ((LB * 0x076be629#32) >>> 27)) rfl (fun b => by
      rw [Q812Re.t_ubfmLsr32 _ 0#5 0#5 27 (LB * 0x076be629#32)
        (by rw [(hT' b).regs]; simp [upd]) (by omega) rfl rfl, (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  generalize hI : ((LB * 0x076be629#32) >>> 27).toNat = I at hI32 hK
  have hIv : BitVec.setWidth 64 ((LB * 0x076be629#32) >>> 27) = BitVec.ofNat 64 I := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← hI]
  rw [hIv] at hT
  -- ldrb w0, [x1, w0, uxtw]
  refine sLd hT hlt 0xb060 .W32 .B8 0#5 (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTW 0)
    (0x1000538#64 + BitVec.ofNat 64 I) (fun _ => BitVec.ofNat 64 i) rfl
    (fun b => by
      simp [(hT b).regs, upd]; apply BitVec.eq_of_toNat_eq; simp <;> omega)
    (fun b => (deb_read' (hro b) hI32).2)
    (fun b => by
      have hK' : i = (debruijn32Bytes.getD I 0#8).toNat := hK.symm
      simp [(deb_read' (hro b) hI32).1]; apply BitVec.eq_of_toNat_eq; simp [hK'])
    (fun T hT' => ?_)
  clear hT
  -- the restores
  have e28 : ∀ o : Nat, B + BitVec.ofNat 64 o + 8#64 = B + BitVec.ofNat 64 (o + 8) := fun o => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine stLdp hT' hlt hal 0xb064 21 22 0x20#64 0x100c068#64 rfl (fun b => hfr b 0x20 (by omega))
    (fun b => by rw [show (0x20#64 : BitVec 64) = BitVec.ofNat 64 0x20 from rfl, e28]; exact hfr b 0x28 (by omega))
    (fun T hT => ?_)
  clear hT'
  refine stLdp hT hlt hal 0xb068 23 24 0x30#64 0x100c06c#64 rfl (fun b => hfr b 0x30 (by omega))
    (fun b => by rw [show (0x30#64 : BitVec 64) = BitVec.ofNat 64 0x30 from rfl, e28]; exact hfr b 0x38 (by omega))
    (fun T hT' => ?_)
  clear hT
  refine stLdp hT' hlt hal 0xb06c 25 26 0x40#64 0x100c070#64 rfl (fun b => hfr b 0x40 (by omega))
    (fun b => by rw [show (0x40#64 : BitVec 64) = BitVec.ofNat 64 0x40 from rfl, e28]; exact hfr b 0x48 (by omega))
    (fun T hT => ?_)
  clear hT'
  refine stLdpPost hT hlt hal 0xb070 0x60#64 0x100c074#64 rfl
    (fun b => by simpa using hfr b 0 (by omega)) (fun b => hfr b 8 (by omega)) (fun T hT' => ?_)
  clear hT
  -- ret
  refine Q812CF4.gst0 hT' hle hra 0xb074 (.ret (.gpr 30#5)) []
    (fun b => { T b with pc := (T b).regs.read 30 }) rfl
    (fun b => by rw [x_ret])
    (fun b => Q812W2.e_nil _ _ _ (hT' b).dit rfl rfl) Q772.clean_nil (H _ (fun b => ?_))
  have h := hT' b
  refine ⟨_, ⟨by show (T b).regs.read 30 = _; rw [h.regs]; simp [upd], h.sp, h.mem, h.regs,
    fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp, h.fpsr, h.excl, h.os, h.code⟩,
    by simp [upd], by simp [upd], by simp [upd], by simp [upd], by simp [upd], by simp [upd],
    by simp [upd], by simp [upd], by simp [upd], fun j hj => ?_⟩
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [upd]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_F
/-!
# q812 `alloc_slot` (Brief T): the fast claim `FastK`

* `finS`: `QS` at the return of a syscall-free path that wrote the frame and the bytes `HW`
  (copy of `Q812AM3.finNS` for `SPost`);
* `mbody_avF`: `Q812CI.mbody_av` for any `meta` slots in flight;
* `fastK`: the head group's `avail_mask` is nonzero: `claimRun`, then `finS` with the entry's
  pure state and the slot `ctz32Pure avail`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa clM MX hgOf avOf fmOf hgOf_some head_grp ahm_eq avail_facts mextra_ex mrep_av
  claim_eq mbody_cl clS lsb_ctz anl_vm AvB avB_in avb_of u32At_w32 si_init mrep_congr libc3_img ML)

theorem mbody_avF {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} {gid idx : Nat} (hB : MBody env L st rs fl s)
    (h1 : st.initDone = 1)
    (hp : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (hl : ∀ a, InImage a → s'.mem.read8 a = s.mem.read8 a)
    (hrep : MRep s' (clS st gid idx)) : MBody env L (clS st gid idx) rs fl s' := by
  obtain ⟨-, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := hB
  have hlive' : HeapLive env L s' := ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => by
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨Q772.isRw_congr (hp a) x, y, z⟩⟩⟩
  have hstart' : MStart env L st s' := fun h0 => by rw [h1] at h0; cases h0
  have hanon' : MAnon s' st := fun g hg hm i hi => by
    rw [Q812X3.isAnon_congr (hp _).2]; exact hanon g hg hm i hi
  have hom' : OthersMapped env s' := fun a h => by rw [(hp a).1]; exact hom a h
  have hrm' : RegionsMapped s' st rs := fun a h => by rw [(hp a).1]; exact hrm a h
  have hl3' : s'.mem.read8 (libcAddr + 3#64) = 0#8 := by rw [hl _ libc3_img]; exact hl3
  have hl48' : readLe s'.mem (libcAddr + 48#64) 8 = 4096 := by
    rw [readLe_congr 8 _ (fun j hj => hl _ (libc_image (libc_in j 48 (by omega))))]; exact hl48
  exact mbody_cl.2 ⟨hrep, hsep, habs, hlive', hstart', hanon', hom', hair, hrm', hcnt, hfl, hl3', hl48'⟩

theorem hgOf_head {st : MallocngState} {c : Nat} {g : GroupDesc} (h : hgOf st c = some g) :
    (st.activeRings.getD c []).head? = some g.groupId := by
  unfold hgOf at h
  cases hh : (st.activeRings.getD c []).head? with
  | none => rw [hh] at h; cases h
  | some gid =>
    rw [hh] at h; dsimp only at h
    have := List.find?_some h
    simp only [beq_iff_eq] at this
    rw [this]

theorem aB_add (SP : BitVec 64) : aB SP + 0x60#64 = SP := by
  unfold aB
  rw [BitVec.add_assoc, show (0xffffffffffffffa0#64 + 0x60#64 : BitVec 64) = 0#64 from by decide,
    BitVec.add_zero]

theorem j_cases : ∀ j : BitVec 5, 19 ≤ j.toNat → j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 ∨
    j = 23#5 ∨ j = 24#5 ∨ j = 25#5 ∨ j = 26#5 ∨ j = 27#5 ∨ j = 28#5 ∨ j = 29#5 ∨ j = 30#5 ∨
    j = 31#5 := by decide

theorem rdA (m : Memory) (B : BitVec 64) (i j : Nat) (x : BitVec 64) (hi : i < 12) (hj : j < 12) :
    (m.write64 (fa B j) x).read64 (fa B i) = if i = j then x else m.read64 (fa B i) :=
  rd_faA m B hi hj x

theorem aM_rd (u : State) (B : BitVec 64) :
    (aM u B).read64 (fa B 0) = u.regs.read 29 ∧ (aM u B).read64 (fa B 1) = u.regs.read 30 ∧
    (aM u B).read64 (fa B 4) = u.regs.read 21 ∧ (aM u B).read64 (fa B 5) = u.regs.read 22 ∧
    (aM u B).read64 (fa B 6) = u.regs.read 23 ∧ (aM u B).read64 (fa B 7) = u.regs.read 24 ∧
    (aM u B).read64 (fa B 8) = u.regs.read 25 ∧ (aM u B).read64 (fa B 9) = u.regs.read 26 := by
  unfold aM
  simp only [rdA _ B _ _ _ (show (0:Nat) < 12 by decide) (show (9:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (1:Nat) < 12 by decide) (show (9:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (4:Nat) < 12 by decide) (show (9:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (5:Nat) < 12 by decide) (show (9:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (6:Nat) < 12 by decide) (show (9:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (7:Nat) < 12 by decide) (show (9:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (8:Nat) < 12 by decide) (show (9:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (9:Nat) < 12 by decide) (show (9:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (0:Nat) < 12 by decide) (show (8:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (1:Nat) < 12 by decide) (show (8:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (4:Nat) < 12 by decide) (show (8:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (5:Nat) < 12 by decide) (show (8:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (6:Nat) < 12 by decide) (show (8:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (7:Nat) < 12 by decide) (show (8:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (8:Nat) < 12 by decide) (show (8:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (0:Nat) < 12 by decide) (show (5:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (1:Nat) < 12 by decide) (show (5:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (4:Nat) < 12 by decide) (show (5:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (5:Nat) < 12 by decide) (show (5:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (6:Nat) < 12 by decide) (show (5:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (7:Nat) < 12 by decide) (show (5:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (0:Nat) < 12 by decide) (show (4:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (1:Nat) < 12 by decide) (show (4:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (4:Nat) < 12 by decide) (show (4:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (6:Nat) < 12 by decide) (show (4:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (7:Nat) < 12 by decide) (show (4:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (0:Nat) < 12 by decide) (show (7:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (1:Nat) < 12 by decide) (show (7:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (6:Nat) < 12 by decide) (show (7:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (7:Nat) < 12 by decide) (show (7:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (0:Nat) < 12 by decide) (show (6:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (1:Nat) < 12 by decide) (show (6:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (6:Nat) < 12 by decide) (show (6:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (0:Nat) < 12 by decide) (show (1:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (1:Nat) < 12 by decide) (show (1:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (0:Nat) < 12 by decide) (show (0:Nat) < 12 by decide)]
  simp

/-- The prologues of two runs agree outside their frame. -/
theorem aM_ML {u₁ u₂ : State} {B : BitVec 64} {A : BitVec 64 → Prop}
    (h : ML A u₁.mem u₂.mem) (hA : ∀ a, FA B a → A a) :
    ML A (aM u₁ B) (aM u₂ B) := by
  unfold aM
  have hs : ∀ i, i < 12 → Q772.InSet A (fa B i) 8 := fun i hi c hc => hA _ (fa_inSetA B i hi c hc)
  exact (((((((h.w64in (hs 0 (by decide)) _ _).w64in (hs 1 (by decide)) _ _).w64in (hs 6 (by decide)) _ _).w64in
    (hs 7 (by decide)) _ _).w64in (hs 4 (by decide)) _ _).w64in (hs 5 (by decide)) _ _).w64in
    (hs 8 (by decide)) _ _).w64in (hs 9 (by decide)) _ _

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.ra_ne' (c : SC env p s) (b : Bool) {x : BitVec 64} (h1 : x ≠ 0x100ca5c#64)
    (h2 : x ≠ 0x100c510#64) : x ≠ (s b).regs.read 30 := by
  intro e
  have := c.ra b
  rw [← e] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h
  · exact h1 h
  · exact h2 h

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_H
/-!
# q812 `alloc_slot` (Brief T): the generic claim tail of `try_avail`

`AvS env p s X HW M`: the run is in `try_avail` with the pure state `X` represented at the memories
`M b`, which differ from the entry's only in the frame and the bytes `HW` (heap metadata off the
live blocks and the `meta` slots in flight, or the allocator's static data), keep the entry's
`x19`…`x30` in the frame, agree between the runs off the secrets, and grow the entry state as
`MGrow` allows.

`claimTail`: at `0x100c02c` with `x0 = avail ≠ 0` and `x2` the `meta` of the head group `h` of
`X`'s ring `sc`, and `x19`, `x20`, `x27`, `x28` restored: `claimRun`, then `finS` with `w.st = X`.
Every slow path of `AvK` ends here.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa clM MX hgOf avOf fmOf hgOf_some head_grp ahm_eq avail_facts mextra_ex mrep_av
  claim_eq mbody_cl clS lsb_ctz anl_vm AvB avB_in avb_of u32At_w32 si_init mrep_congr libc3_img ML)

theorem aM2_fr (u : State) (B : BitVec 64) : FR (aM2 u B) u B := by
  have h := aM_rd u B
  have k : ∀ i, i < 12 → i ≠ 2 → i ≠ 3 → i ≠ 10 → i ≠ 11 →
      (aM2 u B).read64 (fa B i) = (aM u B).read64 (fa B i) := fun i hi h2 h3 h10 h11 => by
    unfold aM2
    rw [rdA _ B _ _ _ hi (by decide), if_neg h11, rdA _ B _ _ _ hi (by decide), if_neg h10,
      rdA _ B _ _ _ hi (by decide), if_neg h3, rdA _ B _ _ _ hi (by decide), if_neg h2]
  unfold FR
  rw [k 0 (by decide) (by decide) (by decide) (by decide) (by decide),
    k 1 (by decide) (by decide) (by decide) (by decide) (by decide),
    k 4 (by decide) (by decide) (by decide) (by decide) (by decide),
    k 5 (by decide) (by decide) (by decide) (by decide) (by decide),
    k 6 (by decide) (by decide) (by decide) (by decide) (by decide),
    k 7 (by decide) (by decide) (by decide) (by decide) (by decide),
    k 8 (by decide) (by decide) (by decide) (by decide) (by decide),
    k 9 (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact h

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_J
/-!
# q812 `alloc_slot` (Brief T): the rotation `0x100bec4` to `0x100becc`

`mov x2, x0; str x0, [x3, x1, lsl #3]`: `*pm = m->next`, the ring rotated (`rotSt`).

* `AvAt k env`: the obligation at `0x100becc` (`try_avail` after the move of the head: the skip
  of a fully-free group, the activation test, `activate_group`, `decay_bounces`, the claim): an
  `AvS` state whose ring `sc` has every member exhausted with freed slots, `x2` its head's `meta`,
  the registers `alloc_group` would see (`GR`) and the lazy saves in the frame (`FR2`);
* `avRot_of hA : AvRot k env`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa hgOf avOf fmOf hgOf_some sSt si_len anl_vm ML)
open Q812Rq (fmeta)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem aM2_fr2 (u : State) (B : BitVec 64) : FR2 (aM2 u B) u B := by
  unfold FR2 aM2
  simp only [rdA _ B _ _ _ (show (2:Nat) < 12 by decide) (show (11:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (3:Nat) < 12 by decide) (show (11:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (10:Nat) < 12 by decide) (show (11:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (11:Nat) < 12 by decide) (show (11:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (2:Nat) < 12 by decide) (show (10:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (3:Nat) < 12 by decide) (show (10:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (10:Nat) < 12 by decide) (show (10:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (2:Nat) < 12 by decide) (show (3:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (3:Nat) < 12 by decide) (show (3:Nat) < 12 by decide),
    rdA _ B _ _ _ (show (2:Nat) < 12 by decide) (show (2:Nat) < 12 by decide)]
  simp

/-- The lazy saves of two runs agree outside their frame. -/
theorem aM2_ML {u₁ u₂ : State} {B : BitVec 64} {A : BitVec 64 → Prop}
    (h : ML A u₁.mem u₂.mem) (hA : ∀ a, FA B a → A a) :
    ML A (aM2 u₁ B) (aM2 u₂ B) := by
  unfold aM2
  have hs : ∀ i, i < 12 → Q772.InSet A (fa B i) 8 := fun i hi c hc => hA _ (fa_inSetA B i hi c hc)
  exact ((((aM_ML h hA).w64in (hs 2 (by decide)) _ _).w64in (hs 3 (by decide)) _ _).w64in
    (hs 10 (by decide)) _ _).w64in (hs 11 (by decide)) _ _

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_L
/-!
# q812 `alloc_slot` (Brief T): `try_avail`'s skip of a fully-free group, `0x100becc` to `0x100beec`

`ldrb w1, [x2, #0x20]` (the flags byte: `last_idx`, `freeable`), `ldr w4, [x2, #0x1c]` (`freed`),
`cmp w4, (2 << last_idx) - 1`: a fully-free head with `freeable` set (always: `GroupWf`) is
skipped (`0x100bf58`: `*pm = m->next`, the ring rotated as in `avS_rot`, `w4` reloaded).

* `AvChk k env`: the obligation at `0x100beec` (an `AvS` state, ring exhausted, `x2` the head's
  `meta`, `x4 = freed`, `GR`, `FR2`);
* `avAt_of hC : AvAt k env`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub32 fsub64)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa hgOf avOf fmOf hgOf_some sSt sBc si_len anl_vm ML)
open Q812NF (actM k_x_b)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The head of ring `sc` has size class `sc`. -/
theorem hd_sc {X : MallocngState} (hsi : StateInv X) {sc : Nat} (hsc : sc < 48) {m : GroupDesc}
    (hm : m ∈ X.groups) (hhm : hgOf X sc = some m) : m.sc = sc := by
  have hhead := hgOf_head hhm
  have hl : sc < X.activeRings.length := by rw [si_len hsi]; exact hsc
  obtain ⟨d1, d2, d3, d4⟩ := Q812NF.si_ring hsi sc hl
  have hin : m.groupId ∈ X.activeRings[sc]'hl := by
    have : m.groupId ∈ X.activeRings.getD sc [] := List.mem_of_mem_head? hhead
    simpa [List.getD_eq_getElem?_getD, hl] using this
  obtain ⟨g, hg, hgid, hgsc⟩ := d2 _ hin
  rw [← _root_.Q812Fr2.nodup_map_inj (si_ids hsi) hg hm hgid]; exact hgsc

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_DQ1
/-!
# q812 `alloc_slot` (Brief T): the pure `dequeue` of a full ring head (no activation)

`try_avail` with the head `y` of ring `sc` full (`avail = freed = 0`) and not alone:
`dequeue(pm, m)` unlinks `y` (its links zero), the neighbours relinked, `*pm = m->next`; `y` stays
a group (off every ring). Unlike `free_group`'s dequeue nothing is activated.

`DI X y ri` (as `Q812NF.CI` without the slot hypothesis), `fD`, `stD`; the ring facts.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF
open Q812NF (cR cA cPv cN RingOk fmeta_mem si_ring si_metas' stM)

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812AS

section
variable {X : MallocngState} {y : GroupDesc} {ri : Nat}

theorem mem_stD {g : GroupDesc} : g ∈ (stD X y ri).groups ↔ ∃ z ∈ X.groups, fD X y ri z = g :=
  List.mem_map

theorem fD_mem {z : GroupDesc} (hz : z ∈ X.groups) : fD X y ri z ∈ (stD X y ri).groups :=
  List.mem_map_of_mem hz

theorem fmeta_stD (gid : Nat) : fmeta (stD X y ri) gid = fmeta X gid :=
  Q812NF.fmeta_stM (f := fD X y ri) (fun _ => rfl) (fun _ => rfl) gid

theorem fD_lk (x : GroupDesc) : fD X y ri x = Q812NF.LkOnly2 (fD X y ri) x := rfl

theorem fD_gm : Q812NF.GM (fD X y ri) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem fD_self {x : GroupDesc} (h : x.groupId = y.groupId) :
    fD X y ri x = { x with prevMeta := 0#64, nextMeta := 0#64 } := by
  unfold fD; rw [if_pos h, if_pos h]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_DQ2
/-!
# q812 `alloc_slot` (Brief T): the invariants of the dequeued state

`DI.si`: `StateInv (stD X y ri)` when `y` is full (`avail = freed = 0`), so it may leave its ring.
`DI.mx`, `DI.net`: `MExtraInv`, `NoEmptyTrimmed` (only links change).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF
open Q812NF (cR cA cPv cN RingOk wf_upd stM)

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812AS

section
variable {X : MallocngState} {y : GroupDesc} {ri : Nat}

theorem stD_map {β : Type} (f : GroupDesc → β) (hf : ∀ x, f (fD X y ri x) = f x) :
    (stD X y ri).groups.map f = X.groups.map f := by
  show (X.groups.map _).map f = _
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => hf x)

theorem mx_stD (h : MExtraInv X) : MExtraInv (stD X y ri) := by
  obtain ⟨m1, m2, m3⟩ := h
  refine ⟨fun g hg => ?_, fun g1 hg1 g2 hg2 => ?_, fun g hg => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg; exact m1 z hz
  · obtain ⟨z1, hz1, rfl⟩ := mem_stD.1 hg1
    obtain ⟨z2, hz2, rfl⟩ := mem_stD.1 hg2
    exact m2 z1 hz1 z2 hz2
  · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg; exact m3 z hz

theorem net_stD (h : NoEmptyTrimmed X) : NoEmptyTrimmed (stD X y ri) := by
  intro g hg
  obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
  exact h z hz

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_DQ5
/-!
# q812 `alloc_slot` (Brief T): the dequeue of a full ring head, `0x100be74` to `0x100becc`

`cmp x2, x0; b.eq` (not taken: `next ≠ m`); `ldr x4, [x2]; str x0, [x4, #8]; ldp x4, x0, [x2];
str x4, [x0]` (the unlink); `ldr x0, [x3, x1, lsl #3]; cmp x2, x0; b.eq` (taken: `m` heads the
ring); `ldr x0, [x2, #8]; str x0, [x3, x1, lsl #3]; b` (`*pm = m->next`); `add x0, x22, #0x218;
add x1, x23, #0xa; stp xzr, xzr, [x2]` (`m->prev = m->next = 0`); `ldr x2, [x0, x1, lsl #3];
cbnz x2` (taken: the new head) to `0x100becc`, the obligation `AvAt` on `stD`.

`avDeqN_of hA : AvDeqN k env`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub64)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa hgOf avOf fmOf hgOf_some sSt sBc si_len)
open Q812NF (cR cA cPv cN QD JCR mDq mD1 MS kw64 mne len8 off8 act_img' )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem ms_ne0 {N : BitVec 64} (h : MS N) : N ≠ 0#64 := by
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := h
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_add_ofNat _ _ (by omega)] at this
  simp at this

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA1
/-!
# q812 `alloc_slot` (Brief T): the dequeue of a lone full group (pure state and `MRep`)

`try_avail` with the ring `sc` equal to `[y]` and `y` full: `ctx.active[sc] = 0`,
`y->prev = y->next = 0` (`0x100bebc`, `0x100bea0`), then `alloc_group`. The pure state is
`stD X y 0` again (the ring emptied, `y`'s links zero; every other group unchanged).

`DS X y`; `DS.si` (`StateInv`), `DS.mrep` (`MRep` at the memory `gM … (some y)`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF
open Q812NF (cR cA cPv cN RingOk wf_upd stM si_ring si_metas' fmeta_mem LW2 ActW mrepL2 kw64 mne
  len8 off8 a0 u64w act_img' ctx_act bytesAt_wr hdv)

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812AS

section
variable {X : MallocngState} {y : GroupDesc}

theorem DS.cA1 (C : DS X y) : cA X y = [y.metaAddr] := by
  show (_root_.Q812NF.cR X y).map (fmeta X) = _
  rw [C.hR]; simp [fmeta_mem (si_ids C.hsi) C.yl]

theorem DS.pv (C : DS X y) : cPv X y 0 = y.metaAddr := by
  show ringPrev (cA X y) 0 = _
  rw [C.cA1]; simp [ringPrev]

theorem DS.nx (C : DS X y) : cN X y 0 = y.metaAddr := by
  show ringNext (cA X y) 0 = _
  rw [C.cA1]; simp [ringNext]

theorem DS.fD_ne (C : DS X y) {z : GroupDesc} (hz : z ∈ X.groups) (h : z.groupId ≠ y.groupId) :
    fD X y 0 z = z := by
  have hm : z.metaAddr ≠ y.metaAddr := fun e => h (by rw [_root_.Q812Fr2.nodup_map_inj (si_metas' C.hsi) hz C.yl e])
  unfold fD
  rw [if_neg h, if_neg h, C.nx, C.pv, if_neg hm, if_neg hm]

theorem DS.ring_eq (C : DS X y) :
    (stD X y 0).activeRings[y.sc]'(by rw [C.stD_len]; exact C.hsc) = [] := by
  have e : (stD X y 0).activeRings[y.sc]'(by rw [C.stD_len]; exact C.hsc) = (_root_.Q812NF.cR X y).eraseIdx 0 :=
    List.getElem_set_self _
  rw [e, C.hR]; rfl

theorem DS.ring_ne (C : DS X y) {sc : Nat} (hsc : sc < X.activeRings.length) (hne : sc ≠ y.sc) :
    (stD X y 0).activeRings[sc]'(by rw [C.stD_len]; exact hsc) = X.activeRings[sc]'hsc :=
  List.getElem_set_ne (Ne.symm hne) _

theorem DS.getD_eq (C : DS X y) : (stD X y 0).activeRings.getD y.sc [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [C.stD_len]; exact C.hsc), C.ring_eq]
  rfl

theorem DS.ringOther (C : DS X y) {sc : Nat} (hsc : sc < X.activeRings.length) (hne : sc ≠ y.sc) :
    RingOk (stD X y 0) sc (X.activeRings[sc]'hsc) := by
  obtain ⟨r1, r2, r3, r4⟩ := si_ring C.hsi sc hsc
  have hids := si_ids C.hsi
  have hzy : ∀ {z : GroupDesc}, z ∈ X.groups → z.groupId ∈ X.activeRings[sc]'hsc →
      z.groupId ≠ y.groupId := by
    intro z hz hgid e
    obtain ⟨g, hg, e1, e2⟩ := r2 _ hgid
    have h1 := _root_.Q812Fr2.nodup_map_inj hids hz hg e1.symm
    have h2 := _root_.Q812Fr2.nodup_map_inj hids hz C.yl e
    subst h1; subst h2
    exact hne e2.symm
  refine ⟨r1, fun gid hgid => ?_, fun gid hgid g hg hgg => ?_, fun j hj g hg hgj => ?_⟩
  · obtain ⟨g, hg, e1, e2⟩ := r2 gid hgid
    exact ⟨fD X y 0 g, fD_mem hg, e1, e2⟩
  · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
    exact r3 gid hgid z hz hgg
  · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
    have hin : z.groupId ∈ X.activeRings[sc]'hsc := by
      rw [show z.groupId = _ from hgj]; exact List.getElem_mem hj
    rw [C.fD_ne hz (hzy hz hin)]
    have hmap : (X.activeRings[sc]'hsc).map (fmeta (stD X y 0)) =
        (X.activeRings[sc]'hsc).map (fmeta X) :=
      List.map_congr_left (fun gid _ => fmeta_stD gid)
    rw [hmap]
    exact r4 j hj z hz hgj

theorem DS.si (C : DS X y) (hya : y.availMask = 0#32) (hyf : y.freedMask = 0#32) :
    StateInv (stD X y 0) := by
  have hids := si_ids C.hsi
  have hyl := C.yl
  have hsi' := C.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi'
  have hmeta : (stD X y 0).groups.map GroupDesc.metaAddr = X.groups.map GroupDesc.metaAddr :=
    stD_map _ (fun _ => rfl)
  have hgid : (stD X y 0).groups.map GroupDesc.groupId = X.groups.map GroupDesc.groupId :=
    stD_map _ (fun _ => rfl)
  refine ⟨c1, c2, c3, c4, c5, by rw [C.stD_len]; exact c6, fun h0 => ?_, c8, c9, c10, c11, c12, c13,
    c14, c15, c16, c17, c18, c19, c20, by rw [hgid]; exact c21, by rw [hmeta]; exact c22,
    fun m hm => by rw [hmeta]; exact c23 m hm, ?_, ?_, ?_, ?_, ?_⟩
  · have := (c7 h0).2.2.2.2.2.1
    rw [this] at hyl; cases hyl
  · intro g hg
    obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
    have hw := c24 z hz
    have hand0 := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ha0 := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hf0 := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hfb0 := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact wf_upd (Y := stD X y 0) hw (p := (fD X y 0 z).prevMeta) (n := (fD X y 0 z).nextMeta)
      rfl rfl rfl rfl hand0 ha0 hf0 hfb0 id
      (fun g2 hg2 => by
        obtain ⟨z2, hz2, rfl⟩ := mem_stD.1 hg2
        exact ⟨z2, hz2, rfl, rfl, rfl, rfl⟩)
      (fun cg hcg _ => ⟨fD X y 0 cg, fD_mem hcg, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · intro g hg pid pidx hp
    obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
    obtain ⟨pg, hpg, h1, h2, preq, off, h3⟩ := c25 z hz pid pidx hp
    exact ⟨fD X y 0 pg, fD_mem hpg, h1, h2, preq, off, h3⟩
  · intro sc hsc
    have hsc' : sc < X.activeRings.length := by rw [← C.stD_len]; exact hsc
    show RingOk (stD X y 0) sc ((stD X y 0).activeRings[sc]'hsc)
    by_cases e : sc = y.sc
    · subst e
      rw [C.ring_eq]
      exact ⟨List.nodup_nil, by simp, by simp, fun j hj => by simp at hj⟩
    · rw [C.ring_ne hsc' e]
      exact C.ringOther hsc' e
  · refine ⟨?_, fun g hg h => ?_⟩
    · have e : (stD X y 0).groups.flatMap userAllocIds = X.groups.flatMap userAllocIds := by
        show (X.groups.map _).flatMap userAllocIds = _
        rw [List.flatMap_map]
        rfl
      rw [e]
      exact c27.1
    · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
      change (z.sc ≥ 48 ∨ ∀ (hsc : z.sc < (stD X y 0).activeRings.length),
        z.groupId ∉ (stD X y 0).activeRings[z.sc]'hsc) at h
      by_cases hzy : z.groupId = y.groupId
      · have := _root_.Q812Fr2.nodup_map_inj hids hz hyl hzy
        subst this
        rw [fD_self hzy]
        exact ⟨rfl, rfl, fun _ => ⟨hya, hyf⟩⟩
      rw [C.fD_ne hz hzy]
      refine c27.2 z hz ?_
      rcases h with h | h
      · exact Or.inl h
      · refine Or.inr (fun hsc hin => ?_)
        have hsc2 : z.sc < (stD X y 0).activeRings.length := by rw [C.stD_len]; exact hsc
        by_cases e : z.sc = y.sc
        · have : z.groupId ∈ _root_.Q812NF.cR X y := by
            show z.groupId ∈ X.activeRings.getD y.sc []
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem C.hsc]
            have : X.activeRings[z.sc]'hsc = X.activeRings[y.sc]'C.hsc := by simp only [e]
            rw [← this]; exact hin
          rw [C.hR, List.mem_singleton] at this
          exact hzy this
        · exact h hsc2 (by rw [C.ring_ne hsc e]; exact hin)
  · obtain ⟨e1, e2, e3, e4⟩ := c28
    refine ⟨e1, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_⟩ <;>
    · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
      first
        | exact e2 z hz
        | exact e3 z hz
        | exact e4 z hz

/-! ## The memory -/

theorem mS_wrote {m : Memory} {M : BitVec 64} {sc : Nat} (hA : Q772.RwN m (Q812NF.activeA sc) 8)
    (h0 : Q772.RwN m M 8) (h8 : Q772.RwN m (M + 8#64) 8) : Q772.Wrote (SW sc M) m (mS m M sc) := by
  have W1 := Q812NF.wstep (Q772.Wrote.refl (SW sc M) m) (fun j hj => Or.inl ⟨j, hj, rfl⟩) hA 0#64
  have W2 := Q812NF.wstep W1 (fun j hj => Or.inr ⟨j, by omega, rfl⟩) h0 0#64
  exact Q812NF.wstep W2 (fun j hj => Or.inr ⟨8 + j, by omega, off8 M j⟩) h8 0#64

/-- `MRep` after the lone dequeue. -/
theorem DS.mrep (C : DS X y) {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (hsep : MSep env X rs) {s1 : State} (h1 : MRep s1 X)
    (hA : Q772.RwN s1.mem (Q812NF.activeA y.sc) 8) (h0 : Q772.RwN s1.mem y.metaAddr 8)
    (h8 : Q772.RwN s1.mem (y.metaAddr + 8#64) 8) :
    MRep { s1 with mem := mS s1.mem y.metaAddr y.sc } (stD X y 0) := by
  have hsi := C.hsi
  have hmet := si_metas' hsi
  have W := mS_wrote hA h0 h8
  have hMs : Q812NF.MS y.metaAddr := metaForm hsi C.yl
  have mni : ∀ x ∈ X.groups, ∀ k, k < 40 → ¬ InImage (x.metaAddr + BitVec.ofNat 64 k) :=
    fun x hx k hk => (hsep.1 _ (Q812NF.meta_reg hsi hx hk)).2.2.2
  have Wc : Q772.Wrote (fun a => LW2 X a ∨ ActW a) s1.mem (mS s1.mem y.metaAddr y.sc) :=
    W.mono (fun a h => by
      rcases h with ⟨j, hj, he⟩ | ⟨k, hk, he⟩
      · exact Or.inr ⟨8 * y.sc + j, by have := C.h48; omega,
          by rw [he, Q812NF.activeA, Q812NF.ctx_off, Nat.add_assoc]⟩
      · exact Or.inl ⟨y, C.yl, k, Or.inl hk, he⟩)
  -- a meta byte off `y`'s links is kept
  have keep : ∀ x ∈ X.groups, ∀ o, ∀ bs : List (BitVec 8), o + bs.length ≤ 40 →
      (x.groupId ≠ y.groupId ∨ 16 ≤ o) → BytesAt s1.mem (x.metaAddr + BitVec.ofNat 64 o) bs →
      BytesAt (mS s1.mem y.metaAddr y.sc) (x.metaAddr + BitVec.ofNat 64 o) bs := by
    intro x hx o bs hl hc h
    have hxS : Q812NF.MS x.metaAddr := metaForm hsi hx
    refine bytesAt_wr W (fun i hi => ?_) h
    rw [add_ofNat_add]
    rintro (⟨j, hj, he⟩ | ⟨k, hk, he⟩)
    · exact mni x hx (o + i) (by omega) (by rw [he]; exact act_img' C.h48 j hj)
    · obtain ⟨e1, e2⟩ := Q812NF.md hxS hMs (by omega) (by omega) he
      rcases hc with hc | hc
      · exact hc (by rw [_root_.Q812Fr2.nodup_map_inj hmet hx C.yl e1])
      · omega
  refine mrepL2 hsi hsep rfl rfl (fun x hx => ⟨x, hx, rfl, rfl, rfl⟩)
    (fun x hx => gfacts (si_wf hsi x hx)) (fun x _ => fD_lk x) h1 Wc (fun x hx => ?_)
    (fun sc hsc => ?_) rfl rfl
  · have hg := h1.2.2.2.1 x hx
    dsimp only [GroupRep] at hg
    obtain ⟨g1, g2, -, g4, g5, -⟩ := hg
    have g1' : U64At s1.mem (x.metaAddr + BitVec.ofNat 64 0) x.prevMeta := by rw [← a0]; exact g1
    by_cases hxg : x.groupId = y.groupId
    · have exg : x = y := _root_.Q812Fr2.nodup_map_inj (si_ids hsi) hx C.yl hxg
      subst exg
      rw [fD_self hxg]
      have W1 : Q772.Wrote (fun _ => True) s1.mem ((s1.mem.write64 (Q812NF.activeA x.sc) 0#64).write64 x.metaAddr 0#64) :=
        (Q772.Wrote.w64 (A := fun _ => True) 0#64 (fun _ _ => trivial) hA).trans
          (Q772.Wrote.w64 (A := fun _ => True) 0#64 (fun _ _ => trivial) (Q772.rwN_write64 _ _ h0))
      refine ⟨?_, u64w (W1.rwN h8), keep x hx 24 _ (by simp [leBytes32]) (Or.inr (by omega)) g4,
        keep x hx 28 _ (by simp [leBytes32]) (Or.inr (by omega)) g5⟩
      have hh : U64At ((s1.mem.write64 (Q812NF.activeA x.sc) 0#64).write64 x.metaAddr 0#64) x.metaAddr 0#64 :=
        u64w (Q772.rwN_write64 _ _ h0)
      exact kw64 (W1.rwN h8) 0#64 (fun i hi j hj => by
        rw [off8]
        have := mne hMs hMs (o1 := 0 + i) (o2 := 8 + j) (by have := len8 hi; omega) (by omega)
          (Or.inr (by have := len8 hi; omega))
        simpa using this) hh
    · rw [C.fD_ne hx hxg]
      refine ⟨?_, keep x hx 8 _ (by simp [leBytes64]) (Or.inl hxg) g2,
        keep x hx 24 _ (by simp [leBytes32]) (Or.inl hxg) g4,
        keep x hx 28 _ (by simp [leBytes32]) (Or.inl hxg) g5⟩
      have := keep x hx 0 _ (by simp [leBytes64]) (Or.inl hxg) g1'
      rwa [← a0] at this
  · -- the active heads
    show U64At (mS s1.mem y.metaAddr y.sc) _ (activeHeadMeta (stD X y 0) sc)
    have hact0 := ctx_act h1.1 sc hsc
    by_cases e : sc = y.sc
    · subst e
      have e0 : activeHeadMeta (stD X y 0) y.sc = 0#64 := by
        rw [Q812NF.ahm_eq, C.getD_eq]; rfl
      rw [e0]
      have hh : U64At (s1.mem.write64 (Q812NF.activeA y.sc) 0#64) (Q812NF.activeA y.sc) 0#64 := u64w hA
      have hni : ∀ k, k < 40 → ∀ j, j < 8 →
          Q812NF.activeA y.sc + BitVec.ofNat 64 j ≠ y.metaAddr + BitVec.ofNat 64 k :=
        fun k hk j hj e => mni y C.yl k hk (e ▸ act_img' C.h48 j hj)
      have h2 := kw64 (Q772.rwN_write64 _ _ h0) 0#64 (fun i hi j hj => by
        have := hni (0 + j) (by omega) i (len8 hi)
        simpa using this) hh
      exact kw64 (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ h8)) 0#64 (fun i hi j hj => by
        rw [off8]; exact hni _ (by omega) i (len8 hi)) h2
    · have ea : activeHeadMeta (stD X y 0) sc = activeHeadMeta X sc := by
        rw [Q812NF.ahm_eq, Q812NF.ahm_eq]
        have eg : (stD X y 0).activeRings.getD sc [] = X.activeRings.getD sc [] := by
          show (X.activeRings.set y.sc ((_root_.Q812NF.cR X y).eraseIdx 0)).getD sc [] = _
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
        rw [eg]
        cases (X.activeRings.getD sc []).head? with
        | none => rfl
        | some gid => exact congrArg (fun z => Option.getD (some z) 0#64) (fmeta_stD gid)
      rw [ea]
      refine bytesAt_wr W (fun i hi => ?_) hact0
      have hi8 := len8 hi
      rw [Q812NF.ctx_off]
      rintro (⟨j, hj, he⟩ | ⟨k, hk, he⟩)
      · rw [Q812NF.activeA, Q812NF.ctx_off] at he
        have := Q812NF.ctx_inj (by omega) (by have := C.h48; omega) he
        omega
      · exact mni y C.yl k (by omega) (by rw [← he]; exact heapStatic_image (Q812NF.ctx_hs _ (by omega)))

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA2
/-!
# q812 `alloc_slot` (Brief T): `alloc_group`'s entry `0x100c0a4` with a pure state

`GS env p s X HW M`: at `alloc_group`'s entry the ring `sc` of the pure state `X` is empty, `X`
differs from `p.st` only in group links and rings (`gm`), and `X` represents the memory `M`
(`MBody`, the invariants, the written bytes `HW`, the frame words, the two runs' agreement).
`gs_none` (entry from an empty ring: `X = p.st`), `gs_some` (after the lone dequeue:
`X = stD p.st g 0`).

`GrpA k env NI`: the obligation at `0x100c0a4` from a `GS` state. `grpPre_of hA : GrpPre k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (fa hgOf si_len anl_vm ML)
open Q812NF (cR cA cPv cN mbody_tr)
open Q812L2
open Q812C (TR upd)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The frame facts every case shares. -/
theorem hB2_of (c : SC env p s) (b : Bool) :
    MBody env p.L p.st p.rs p.fl { s b with mem := aM2 (s b) (aB (s false).sp) } :=
  mbody_frame c.si (c.mb b)
    ⟨fun a => ⟨(aM2_wrote (fun c' hc' => c.faRw b ⟨c', hc', rfl⟩)).perm a,
      (aM2_wrote (fun c' hc' => c.faRw b ⟨c', hc', rfl⟩)).vm a⟩,
      fun a hl ho _ => (aM2_wrote (fun c' hc' => c.faRw b ⟨c', hc', rfl⟩)).rd a
        (fun hf => ho (c.faOth b hf).1), rfl, rfl, rfl, rfl⟩

/-- An empty ring has no head. -/
theorem emp_of (c : SC env p s) (h : activeHeadMeta p.st p.sc = 0#64) :
    p.st.activeRings.getD p.sc [] = [] := by
  have hl : p.sc < p.st.activeRings.length := by rw [si_len c.si]; exact c.sc48
  cases e : p.st.activeRings.getD p.sc [] with
  | nil => rfl
  | cons a l =>
    exfalso
    have hgd : p.st.activeRings[p.sc]'hl = a :: l := by
      rw [← e]; simp [List.getD_eq_getElem?_getD, hl]
    obtain ⟨-, d2, -, -⟩ := Q812NF.si_ring c.si p.sc hl
    obtain ⟨g, hg, e1, -⟩ := d2 a (by rw [hgd]; simp)
    rw [Q812NF.ahm_eq, e] at h
    simp only [List.head?_cons, Option.map_some, Option.getD_some] at h
    rw [← e1, Q812NF.fmeta_mem (si_ids c.si) hg] at h
    exact ms_ne0 (Q812CF.metaForm c.si hg) h

theorem gs_none (c : SC env p s) (h : activeHeadMeta p.st p.sc = 0#64) :
    GS env p s p.st (fun _ => False) (fun b => aM2 (s b) (aB (s false).sp)) := by
  have W2 : ∀ b, Q772.Wrote (FA (aB (s false).sp)) (s b).mem (aM2 (s b) (aB (s false).sp)) :=
    fun b => aM2_wrote (fun c' hc' => c.faRw b ⟨c', hc', rfl⟩)
  have hlo := c.low.2.2.2.2.2.2.1
  refine ⟨c.si, c.mx, c.net, hB2_of c, fun b => anl_vm (s := s b) (fun a => (W2 b).vm a) rfl rfl (c.anl b),
    fun b => (W2 b).mono (fun a h => Or.inl h), fun b => aM2_fr (s b) _, fun b => aM2_fr2 (s b) _,
    fun b a h => h.elim, fun a h => h.elim, fun a h => h.elim,
    aM2_ML (A := (mSecOut p (fun i => i = 0#5) (s false)).mem)
      (fun a ha => hlo a (fun h => ha (Or.inl h))) (fun a hf => Or.inr (c.faStk false hf)),
    ⟨id, p.st.activeRings, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩, emp_of c h⟩
  show p.st = { p.st with groups := p.st.groups.map id, activeRings := p.st.activeRings }
  rw [List.map_id]

theorem gs_some (c : SC env p s) {g : GroupDesc} (hg : g ∈ p.st.groups) (C : DS p.st g)
    (hgsc : g.sc = p.sc) (hAV : g.availMask = 0#32) (hFM : g.freedMask = 0#32) :
    GS env p s (stD p.st g 0) (SW g.sc g.metaAddr)
      (fun b => mS (aM2 (s b) (aB (s false).sp)) g.metaAddr g.sc) := by
  have W2 : ∀ b, Q772.Wrote (FA (aB (s false).sp)) (s b).mem (aM2 (s b) (aB (s false).sp)) :=
    fun b => aM2_wrote (fun c' hc' => c.faRw b ⟨c', hc', rfl⟩)
  have hFAo : ∀ b a, FA (aB (s false).sp) a → env.others a ∧ ¬ InImage a := fun b a h => c.faOth b h
  have hlo := c.low.2.2.2.2.2.2.1
  have hB2 := hB2_of c
  have hsep : MSep env p.st p.rs := (hB2 false).2.1
  have habs : MAbs p.st p.L := (hB2 false).2.2.1
  have hfl : FlightOk p.st p.fl := (hB2 false).2.2.2.2.2.2.2.2.2.2.1
  have hgr : ∀ b, GroupRep (aM2 (s b) (aB (s false).sp)) g := fun b => (hB2 b).1.2.2.2.1 g hg
  have M2 := mxA c W2
  have rA : ∀ b, Q772.RwN (aM2 (s b) (aB (s false).sp)) (Q812NF.activeA g.sc) 8 := fun b => by
    show Q772.RwN _ (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)) 8
    rw [hgsc]; exact Q812C.rwN_of (M2.ah b p.sc c.sc48) 8 (by simp [leBytes64])
  have r0 : ∀ b, Q772.RwN (aM2 (s b) (aB (s false).sp)) g.metaAddr 8 := fun b =>
    Q812C.rwN_of (hgr b).1 8 (by simp [leBytes64])
  have r8 : ∀ b, Q772.RwN (aM2 (s b) (aB (s false).sp)) (g.metaAddr + 8#64) 8 := fun b =>
    Q812C.rwN_of (hgr b).2.1 8 (by simp [leBytes64])
  have WQ := fun b => mS_wrote (rA b) (r0 b) (r8 b)
  have hQ : ∀ a, SW g.sc g.metaAddr a →
      HeapStatic a ∨ ((¬ env.others a ∧ ¬ InImage a) ∧
        (InMRegion p.st p.rs a ∧ ¬ InLive p.L a ∧ ¬ InFlight p.fl a)) := fun a ha => by
    rcases ha with ⟨j, hj, he⟩ | ⟨k, hk, rfl⟩
    · left
      rw [he, Q812NF.activeA, Q812NF.ctx_off]
      exact Q812NF.ctx_hs _ (by have := C.h48; omega)
    · have hs := hsep.1 _ (Or.inr (Or.inl (Q812Rq.metaIn c.si hg (show k < 40 by omega))))
      exact Or.inr ⟨⟨hs.2.2.1, hs.2.2.2⟩, Q812NF.meta_reg c.si hg (by omega),
        meta_noLive c.si hsep habs (Q812Rq.metaIn c.si hg (by omega)),
        Q812NF.meta_noFlight c.si hg (fun m hm => ⟨(hfl.2 m hm).1, (hfl.2 m hm).2.2⟩) (by omega)⟩
  have hQimg : ∀ a, SW g.sc g.metaAddr a → InImage a → HeapStatic a := fun a ha hi => by
    rcases hQ a ha with h | h
    · exact h
    · exact absurd hi h.1.2
  have hQfa : ∀ a, FA (aB (s false).sp) a → ¬ SW g.sc g.metaAddr a := fun a hf hq => by
    rcases hQ a hq with h | h
    · exact (hFAo false a hf).2 (heapStatic_image h)
    · exact h.1.1 (hFAo false a hf).1
  have WT : ∀ b, Q772.Wrote (fun a => FA (aB (s false).sp) a ∨ SW g.sc g.metaAddr a)
      (s b).mem (mS (aM2 (s b) (aB (s false).sp)) g.metaAddr g.sc) :=
    fun b => ((W2 b).mono (fun a h => Or.inl h)).trans ((WQ b).mono (fun a h => Or.inr h))
  have hfrd : ∀ b i, i < 12 →
      (mS (aM2 (s b) (aB (s false).sp)) g.metaAddr g.sc).read64 (fa (aB (s false).sp) i) =
        (aM2 (s b) (aB (s false).sp)).read64 (fa (aB (s false).sp) i) :=
    fun b i hi => Q772.read64_congr (P := FA (aB (s false).sp))
      (fun a ha => (WQ b).rd a (hQfa a ha)) _ (fun j hj => fa_inSetA _ i hi j hj)
  have hcnt := (hB2 false).2.2.2.2.2.2.2.2.2.1
  have hinit : p.st.initDone = 1 := Q812CI.si_init c.si hg
  refine ⟨C.si hAV hFM, mx_stD c.mx, net_stD c.net, fun b => ?_, fun b => ?_, WT, fun b => ?_,
    fun b => ?_, fun b a ha => ?_, hQimg, fun a ha => ?_, ?_,
    ⟨fD p.st g 0, _, fD_gm, rfl⟩, by rw [← hgsc]; exact C.getD_eq⟩
  · have hR : MRep { s b with mem := mS (aM2 (s b) (aB (s false).sp)) g.metaAddr g.sc } (stD p.st g 0) :=
      C.mrep (s1 := { s b with mem := aM2 (s b) (aB (s false).sp) }) hsep (hB2 b).1 (rA b) (r0 b) (r8 b)
    have hc' : 101 * (stD p.st g 0).metaAreas.length = (stD p.st g 0).groups.length +
        (stD p.st g 0).freeMetaRing.length + (stD p.st g 0).availMetaCount + p.fl.length := by
      show 101 * p.st.metaAreas.length = (p.st.groups.map _).length + _ + _ + _
      rw [List.length_map]; exact hcnt
    have hi' : (stD p.st g 0).initDone ≠ 0 := by show p.st.initDone ≠ 0; rw [hinit]; decide
    exact mbody_tr (st' := stD p.st g 0) (hB2 b) fD_gm.rt hR fD_gm.userBlocks rfl rfl hi' hc'
      (fD_gm.flight (hB2 b).2.2.2.2.2.2.2.2.2.2.1)
      (fun a => ⟨(WQ b).perm a, (WQ b).vm a⟩) (fun a hi hn => (WQ b).rd a (fun hq => hn (hQimg a hq hi)))
  · exact anl_vm (s := s b) (fun a => (WT b).vm a) rfl rfl (c.anl b)
  · unfold FR
    rw [hfrd b 0 (by decide), hfrd b 1 (by decide), hfrd b 4 (by decide), hfrd b 5 (by decide),
      hfrd b 6 (by decide), hfrd b 7 (by decide), hfrd b 8 (by decide), hfrd b 9 (by decide)]
    exact aM2_fr (s b) _
  · unfold FR2
    rw [hfrd b 2 (by decide), hfrd b 3 (by decide), hfrd b 10 (by decide), hfrd b 11 (by decide)]
    exact aM2_fr2 (s b) _
  · have hr : IsRw (aM2 (s b) (aB (s false).sp)) a := by
      rcases ha with ⟨j, hj, he⟩ | ⟨k, hk, he⟩
      · rw [he]; exact rA b j hj
      · rcases Nat.lt_or_ge k 8 with h8 | h8
        · rw [he]; exact r0 b k h8
        · have := r8 b (k - 8) (by omega)
          rwa [Q812NF.off8, show 8 + (k - 8) = k by omega, ← he] at this
    exact Q772.isRw_congr ⟨((W2 b).perm a).symm, ((W2 b).vm a).symm⟩ hr
  · rcases hQ a ha with h | h
    · exact Or.inr h
    · exact Or.inl h.2
  · show ML _ (mS _ _ _) (mS _ _ _)
    unfold mS
    exact (((aM2_ML (A := (mSecOut p (fun i => i = 0#5) (s false)).mem)
        (fun a ha => hlo a (fun h => ha (Or.inl h)))
        (fun a hf => Or.inr (c.faStk false hf))).w64 _ _).w64 _ _).w64 _ _

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA3
/-!
# q812 `alloc_slot` (Brief T): the call of `__malloc_alloc_meta` at `0x100c0b8`

`GRM`: the registers at `__malloc_alloc_meta`'s entry `0x100bb2c` (after `alloc_group`'s
`adrp`/`add`/`ldrh`/`lsl`/`ubfiz`/`bl`). `pA p s₀ X`: the call's parameter (the outer secrets after
a call, the pure state `X`, the rest of `p`).

`GrpM k env NI`: the obligation after `__malloc_alloc_meta` returns (its published post).
`metaCall`: the call itself, by `ml2_allocMetaOk_v3` and `treach_call`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (fa hgOf si_len anl_vm ML)
open Q812L2
open Q812C (TR upd)

theorem vr_tr {m m' : Memory} {k k' B : Nat} (hp : ∀ a, m'.perm a = m.perm a) (hk : k' ≤ k)
    (h : VaRoom m k B) : VaRoom m' k' B := by
  obtain ⟨I, T, ⟨ivs, h1, h2, h3⟩, h4⟩ := h
  refine ⟨I, T, ⟨ivs, h1, h2, fun a ha hm => h3 a ha (by rw [← hp]; exact hm)⟩, ?_⟩
  have : k' * B ≤ k * B := Nat.mul_le_mul_right _ hk
  have : (I + k' + 1) * (B + 8192) ≤ (I + k + 1) * (B + 8192) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem hi19 : ∀ i : BitVec 5, 19 ≤ i.toNat → i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨
    i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 ∨
    i = 31#5 := by decide

/-- Two runs' `GRM` registers agree from `x19` up. -/
theorem grm_eq {u u' : State} {B : BitVec 64} {sc req : Nat} {w w' : BitVec 5 → BitVec 64}
    (h : GRM u B sc req w) (h' : GRM u' B sc req w')
    (i : BitVec 5) (hu : (i = 19#5 ∨ i = 20#5 ∨ i = 28#5 ∨ i = 31#5) → u.regs.read i = u'.regs.read i)
    (hi : 19 ≤ i.toNat) : w i = w' i := by
  obtain ⟨-, a21, a22, a23, a24, a25, a26, a27, a29, a30, ar⟩ := h
  obtain ⟨-, b21, b22, b23, b24, b25, b26, b27, b29, b30, br⟩ := h'
  rcases hi19 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ar _ (by decide), br _ (by decide)]; exact hu (by decide)
  · rw [ar _ (by decide), br _ (by decide)]; exact hu (by decide)
  · rw [a21, b21]
  · rw [a22, b22]
  · rw [a23, b23]
  · rw [a24, b24]
  · rw [a25, b25]
  · rw [a26, b26]
  · rw [a27, b27]
  · rw [ar _ (by decide), br _ (by decide)]; exact hu (by decide)
  · rw [a29, b29]
  · rw [a30, b30]
  · rw [ar _ (by decide), br _ (by decide)]; exact hu (by decide)

theorem wimg' {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  unfold InWritableImage InRange at h; unfold InImage InRange
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  have e3 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e4 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  rw [e3, e4] at h; rw [e2]; omega

theorem envOk_kept' {a b : State} (h : EnvOk a) (k : EnvKept a b) : EnvOk b :=
  ⟨k.1.trans h.1, fun x hx => Q772.isRw_congr ⟨(k.2.1 x (wimg' hx)).1, (k.2.1 x (wimg' hx)).2⟩
    (h.2.1 x hx), fun x hx => (k.2.2 x (Or.inr (Or.inr (Or.inl hx)))).trans (h.2.2 x hx)⟩

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {p : MArgs} {s : Bool → State}

/-- The image stays loaded in a `GS` state. -/
theorem GS.ld (c : SC env p s) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : GS env p s X HW M) (b : Bool) : ImageLoaded { s b with mem := M b } :=
  Q812AM3.imageLoaded_img (c.ld b) (fun a ha => ⟨(A.wr b).perm a, (A.wr b).vm a, fun hs =>
      (A.wr b).rd a (by
        rintro (h' | h')
        · exact (c.faOth b h').2 ha
        · exact hs (A.hwimg a h' ha))⟩)
    (fun a ha hn q hq => by
      by_cases hw : FA (aB (s false).sp) a ∨ HW a
      · rcases hw with h' | h'
        · exact Q812AM3.rw_frozen (c.faRw b h') hq
        · exact Q812AM3.rw_frozen (A.hwrw b a h') hq
      · exact absurd ⟨(A.wr b).perm a, (A.wr b).vm a, (A.wr b).rd a hw⟩ hn)
    (fun a ha => Q812AM3.ctx_rw (c.mb b).1.1 ha)

/-- The environment is kept from the entry to a `GS` state. -/
theorem GS.kept (c : SC env p s) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : GS env p s X HW M) (b : Bool) {u : State} (hm : u.mem = M b)
    (ht : u.tpidrEl0 = (s b).tpidrEl0) : EnvKept (s b) u := by
  refine ⟨ht, fun a ha => by rw [hm]; exact ⟨(A.wr b).perm a, (A.wr b).vm a⟩, fun a ha => ?_⟩
  rw [hm]
  refine (A.wr b).rd a ?_
  rintro (h' | h')
  · exact (c.faOth b h').2 (Q812W2.img_frozen ha)
  · exact Q812AM3.heapStatic_not_frozen (A.hwimg a h' (Q812W2.img_frozen ha)) ha

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA5
/-!
# q812 `alloc_slot` (Brief T): after `__malloc_alloc_meta`, `0x100c0bc` to the count tables

`mov x19, x0; cbz x0` (not taken: the new `meta` is a carved slot, nonzero); `add x0, x22, #0x218;
add x1, x23, #0x3a; adrp x2; cmp w21, #8; ldr x4, [x2, #0xfa8]` (page size `4096`);
`ldr x2, [x0, x1, lsl #3]` (`usage_by_class[sc]`); `b.gt` to the medium classes `0x100c118`, else
the small classes `0x100c0e0`.

`PM`: the call's result. `KR`: the registers there. Obligations `GrpS` (small, `sc ≤ 8`) and
`GrpD` (medium, `8 < sc`); `grpM_of hS hD : GrpM k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32)
open Q812CF4 (sLd)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem c_gt8 : ∀ sc, sc < 48 →
    ConditionHolds .GT (fsub32 (BitVec.ofNat 64 sc) (BitVec.setWidth 64 0x008#12)) = decide (8 < sc) := by
  decide

theorem pg_bytes' {m : Memory} (h : readLe m (libcAddr + 48#64) 8 = 4096)
    (hr : ∀ i, i < 8 → IsRw m (0x1010fa8#64 + BitVec.ofNat 64 i)) :
    U64At m 0x1010fa8#64 4096#64 := by
  simp only [readLe, libcAddr, BitVec.reduceAdd, Nat.mul_zero, Nat.add_zero] at h
  have b0 := (m.read8 0x1010fa8#64).isLt
  have b1 := (m.read8 0x1010fa9#64).isLt
  have b2 := (m.read8 0x1010faa#64).isLt
  have b3 := (m.read8 0x1010fab#64).isLt
  have b4 := (m.read8 0x1010fac#64).isLt
  have b5 := (m.read8 0x1010fad#64).isLt
  have b6 := (m.read8 0x1010fae#64).isLt
  have b7 := (m.read8 0x1010faf#64).isLt
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨hr i hi8, ?_⟩
  have e : ∀ j, j < 8 → (0x1010fa8#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (0x1010fa8 + j) :=
    fun j hj => by apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [e i hi8]
  apply BitVec.eq_of_toNat_eq
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp [leBytes64]
  all_goals omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA6
/-!
# q812 `alloc_slot` (Brief T): the group's slot count, small classes `0x100c0e0`–`0x100c114`

`cnt = small_cnt_tab[sc][i]` for the first `i < 2` with `4 * small_cnt_tab[sc][i] ≤ usage`, else
`i = 2` (`add x0, x23, x23, lsl #1; adr x1, small_cnt_tab; add x3, x1, x0; ldrb w20, [x1, x0];
ubfiz x0, x20, #2, #8; cmp x0, x2; b.ls; ldrb w20, [x3, #1]; …; ldrb w20, [x3, #2]; b`).

`cntOf sc u`: the count (small classes `cS`, medium classes `cM`: `med_cnt_tab[sc & 3]` halved
while even and `usage < 4 * cnt`, then while `size * cnt > 0xfffff`). `KR2`, obligation `GrpK`
(at `0x100c158` with `x20 = cntOf sc usage`). `grpS_of hK : GrpS k env NI`.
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
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem ro_byte {m : Memory} (h : Q812C.RoData m) {i : Nat} (hi : i < 0x1000) :
    m.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i ∧
    m.canRead (0x1000000#64 + BitVec.ofNat 64 i) 1 = true := by
  refine ⟨(h i hi).2.2, Q812C.canRead_of 1 _ (fun j hj => ?_)⟩
  have : j = 0 := by omega
  subst this
  rw [show (0x1000000#64 : BitVec 64) + BitVec.ofNat 64 i + BitVec.ofNat 64 0 =
    0x1000000#64 + BitVec.ofNat 64 i by simp]
  exact ⟨(h i hi).1, (h i hi).2.1⟩

theorem sw8 (x : BitVec 8) : BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

theorem and255 {x : Nat} (h : x < 256) : x &&& 255 = x := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt h

theorem x_ubfiz2 (u : State) (x : BitVec 8) (hx : u.regs.read 20#5 = BitVec.setWidth 64 x) :
    execInstPure (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 20#5) 62 7) u =
      { u with regs := u.regs.write 0#5 (BitVec.ofNat 64 (4 * x.toNat)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [hx]
  congr 1; apply BitVec.eq_of_toNat_eq
  have h1 := x.isLt
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega),
    and255 h1]
  omega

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

theorem x_asr1 (u : State) (c : Nat) (hc : c < 2 ^ 31) (h : u.regs.read 20#5 = BitVec.ofNat 64 c) :
    execInstPure (.bitfield .W32 .SBFM (.gpr 20#5) (.gpr 20#5) 1 31) u =
      { u with regs := u.regs.write 20#5 (BitVec.ofNat 64 (c / 2)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [h]
  rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_decide]; simp; omega)]
  congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

theorem x_lsl2 (u : State) (c : Nat) (hc : c < 2 ^ 29) (h : u.regs.read 20#5 = BitVec.ofNat 64 c) :
    execInstPure (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 20#5) 30 29) u =
      { u with regs := u.regs.write 0#5 (BitVec.ofNat 64 (4 * c)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [h]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem x_smull (u : State) (a c : Nat) (ha : a < 2 ^ 31) (hc : c < 2 ^ 31) 
    (h1 : u.regs.read 27#5 = BitVec.ofNat 64 a) (h2 : u.regs.read 20#5 = BitVec.ofNat 64 c) :
    execInstPure (.dataProc3 .W64 .SMADDL (.gpr 0#5) (.gpr 27#5) (.gpr 20#5) .xzr) u =
      { u with regs := u.regs.write 0#5 (BitVec.ofNat 64 (a * c)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [h1, h2]
  rw [se32 a ha, se32 c hc]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]

theorem x_and3 (u : State) (c : Nat) (hc : c < 48) (h : u.regs.read 21#5 = BitVec.ofNat 64 c) :
    execInstPure (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 21#5) 0x0000000300000003#64) u =
      { u with regs := u.regs.write 1#5 (BitVec.ofNat 64 (c % 4)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [h]
  congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [Nat.mod_eq_of_lt (show c < 4294967296 by omega), show (3 : Nat) = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem x_cmpx (u : State) (x : BitVec 64) (c : Nat) (hc : c < 2 ^ 31) (h2 : u.regs.read 2#5 = x)
    (h0 : u.regs.read 0#5 = BitVec.ofNat 64 c) :
    execInstPure (.addSubExt .W64 .SUBS .xzr (.gpr 2#5) (.gpr 0#5) .SXTW 0) u =
      { u with pstate := Q812C.fsub64 x (BitVec.ofNat 64 c), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [h2, h0, Q812C.fsub64]
  rw [se32 c hc]
theorem c_cc64 (x y : BitVec 64) :
    ConditionHolds .CC (Q812C.fsub64 x y) = decide (x.toNat < y.toNat) := by
  have h := Q812C.c_cs64 x y
  simp only [ConditionHolds] at h ⊢
  rw [h]; by_cases hh : y.toNat ≤ x.toNat <;> simp [hh] <;> omega
theorem c_hi64' (x y : BitVec 64) :
    ConditionHolds .HI (Q812C.fsub64 x y) = decide (y.toNat < x.toNat) := by
  have h := Q812CF4.c_ls64 x y
  simp only [ConditionHolds] at h ⊢
  revert h
  generalize ((Q812C.fsub64 x y).c && !(Q812C.fsub64 x y).z) = A
  intro h
  cases A <;> by_cases hh : x.toNat ≤ y.toNat <;> simp_all <;> omega
theorem mT_b : ∀ i, i < 4 → 0 < (scriptElfAt (0x558 + i)).toNat ∧ (scriptElfAt (0x558 + i)).toNat ≤ 32 := by
  decide

theorem hvU_le (u : Nat) : ∀ n c, hvU u n c ≤ c := by
  intro n
  induction n with
  | zero => intro c; exact Nat.le_refl _
  | succ n ih =>
    intro c
    show (if c % 2 = 0 ∧ u < 4 * c then hvU u n (c / 2) else c) ≤ c
    split
    · exact Nat.le_trans (ih _) (Nat.div_le_self _ _)
    · exact Nat.le_refl _

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {O : Bool → LinuxOsState}
  {v0 : Bool → BitVec 5 → BitVec 64}

/-- `0x100c130`: halve while even and `usage < 4 * cnt`, exit `0x100c140`. -/
theorem loopU (hlt : ∀ b, SP.toNat < (s b).sp.toNat) {x : BitVec 64} {cF : Nat}
    (hx : ∀ b, v0 b 2#5 = x)
    (H : ∀ T : Bool → State, (∀ b, ∃ r : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c140#64 SP (m b) r none (O b) ∧ r 20#5 = BitVec.ofNat 64 cF ∧
      ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 20#5 → r j = v0 b j) → TR k s T Q) :
    ∀ n c (S : Bool → State) (r : Bool → BitVec 5 → BitVec 64), 0 < c → c < 2 ^ n → c ≤ 32 →
      hvU x.toNat n c = cF →
      (∀ b, SV (E b) (S b) 0x100c130#64 SP (m b) (r b) none (O b)) →
      (∀ b, r b 20#5 = BitVec.ofNat 64 c) →
      (∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 20#5 → r b j = v0 b j) → TR k s S Q := by
  intro n
  induction n with
  | zero => intro c S r h0 h1; simp at h1; omega
  | succ n ih =>
    intro c S r h0 h1 h32 hg hS h20 hr
    by_cases hodd : c % 2 = 1
    · refine stJ hS hlt 0xb130 (.tbz .W32 true (.gpr 20#5) 0 0x10#64) 0x100c140#64 rfl
        (fun b => by
          have : (BitVec.ofNat 64 c)[0] = true := Q812CI.bit0_odd c (by omega) hodd
          simp [(hS b).regs, (hS b).pc, h20 b, this])
        (fun T hT => H T (fun b => ⟨r b, hT b, ?_, hr b⟩))
      rw [h20 b, ← hg]; simp [hvU, hodd]
    refine stJ hS hlt 0xb130 (.tbz .W32 true (.gpr 20#5) 0 0x10#64) 0x100c134#64 rfl
      (fun b => by
        have : (BitVec.ofNat 64 c)[0] = false := Q812CI.bit0_even c (by omega) (by omega)
        simp [(hS b).regs, (hS b).pc, h20 b, this]) (fun T1 hT1 => ?_)
    -- lsl w0, w20, #2
    refine stR hT1 hlt 0xb134 (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 20#5) 30 29) 0x100c138#64 0#5
      (fun _ => BitVec.ofNat 64 (4 * c)) rfl
      (fun b => by rw [x_lsl2 _ c (by omega) (by rw [(hT1 b).regs]; exact h20 b), (hT1 b).pc]; rfl)
      (fun T2 hT2 => ?_)
    -- cmp x2, w0, sxtw
    refine stF hT2 hlt 0xb138 (.addSubExt .W64 .SUBS .xzr (.gpr 2#5) (.gpr 0#5) .SXTW 0) 0x100c13c#64
      (fun _ => fsub64 x (BitVec.ofNat 64 (4 * c))) rfl
      (fun b => by
        rw [x_cmpx _ x (4 * c) (by omega)
          (by rw [(hT2 b).regs]; simp [upd, hr b 2#5 (by decide) (by decide), hx b])
          (by rw [(hT2 b).regs]; simp [upd]), (hT2 b).pc]; rfl) (fun T3 hT3 => ?_)
    have e4 : (BitVec.ofNat 64 (4 * c)).toNat = 4 * c := by simp; omega
    by_cases hlo : x.toNat < 4 * c
    · refine sBc hT3 hlt 0xb13c .CC 0xfffffffffffffff0#64 0x100c12c#64 rfl
        (by rw [c_cc64, e4, decide_eq_true hlo]; rfl) (fun T4 hT4 => ?_)
      -- asr w20, w20, #1
      refine stR (fun b => (hT4 b).weak) hlt 0xb12c (.bitfield .W32 .SBFM (.gpr 20#5) (.gpr 20#5) 1 31)
        0x100c130#64 20#5 (fun _ => BitVec.ofNat 64 (c / 2)) rfl
        (fun b => by
          rw [x_asr1 _ c (by omega) (by rw [(hT4 b).regs]; simp [upd, h20 b]), (hT4 b).pc]; rfl)
        (fun T5 hT5 => ?_)
      have hg' : hvU x.toNat n (c / 2) = cF := by
        rw [← hg]; simp [hvU, show c % 2 = 0 by omega, hlo]
      exact ih (c / 2) T5 _ (by omega) (by rw [Nat.pow_succ] at h1; omega) (by omega) hg' hT5
        (fun b => by simp [upd]) (fun b j a0 a20 => by simp [upd, a0, a20, hr b j a0 a20])
    · refine sBc hT3 hlt 0xb13c .CC 0xfffffffffffffff0#64 0x100c140#64 rfl
        (by rw [c_cc64, e4, decide_eq_false hlo]; rfl)
        (fun T4 hT4 => H T4 (fun b => ⟨_, (hT4 b).weak, ?_, fun j a0 a20 => ?_⟩))
      · simp [upd, h20 b]; rw [← hg]; simp [hvU, hlo]
      · simp [upd, a0, a20, hr b j a0 a20]

/-- One test of the `size * cnt` loop at `0x100c14c`. -/
theorem stepS (hlt : ∀ b, SP.toNat < (s b).sp.toNat) {size : Nat} (hsz : size < 2 ^ 18)
    (h27 : ∀ b, v0 b 27#5 = BitVec.ofNat 64 size) (h1 : ∀ b, v0 b 1#5 = 0xfffff#64)
    (c : Nat) (S : Bool → State) (r : Bool → BitVec 5 → BitVec 64) (hc : c ≤ 32)
    (hS : ∀ b, SV (E b) (S b) 0x100c14c#64 SP (m b) (r b) none (O b))
    (h20 : ∀ b, r b 20#5 = BitVec.ofNat 64 c)
    (hr : ∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 20#5 → r b j = v0 b j)
    (Hhi : 0xfffff < size * c → ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100c148#64 SP (m b)
      (upd (r b) 0#5 (BitVec.ofNat 64 (size * c))) none (O b)) → TR k s T Q)
    (Hle : ¬ 0xfffff < size * c → ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100c158#64 SP (m b)
      (upd (r b) 0#5 (BitVec.ofNat 64 (size * c))) none (O b)) → TR k s T Q) : TR k s S Q := by
  have hsc : size * c ≤ 2 ^ 18 * 32 := Nat.mul_le_mul (by omega) hc
  -- smull x0, w27, w20
  refine stR hS hlt 0xb14c (.dataProc3 .W64 .SMADDL (.gpr 0#5) (.gpr 27#5) (.gpr 20#5) .xzr)
    0x100c150#64 0#5 (fun _ => BitVec.ofNat 64 (size * c)) rfl
    (fun b => by
      rw [x_smull _ size c (by omega) (by omega)
        (by rw [(hS b).regs, hr b 27#5 (by decide) (by decide), h27 b]) (by rw [(hS b).regs, h20 b]),
        (hS b).pc]; rfl) (fun T1 hT1 => ?_)
  -- cmp x0, x1
  refine stF hT1 hlt 0xb150 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 1#5) .LSL 0) 0x100c154#64
    (fun _ => fsub64 (BitVec.ofNat 64 (size * c)) 0xfffff#64) rfl
    (fun b => by simp [(hT1 b).regs, (hT1 b).pc, fsub64, upd, hr b 1#5 (by decide) (by decide), h1 b])
    (fun T2 hT2 => ?_)
  have e : (BitVec.ofNat 64 (size * c)).toNat = size * c := by simp; omega
  by_cases hh : 0xfffff < size * c
  · refine sBc hT2 hlt 0xb154 .HI 0xfffffffffffffff4#64 0x100c148#64 rfl
      (by rw [c_hi64', e, decide_eq_true (show (0xfffff#64 : BitVec 64).toNat < size * c by simpa using hh)]; rfl)
      (fun T3 hT3 => Hhi hh T3 (fun b => (hT3 b).weak))
  · refine sBc hT2 hlt 0xb154 .HI 0xfffffffffffffff4#64 0x100c158#64 rfl
      (by rw [c_hi64', e, decide_eq_false (show ¬ (0xfffff#64 : BitVec 64).toNat < size * c by simpa using hh)]; rfl)
      (fun T3 hT3 => Hle hh T3 (fun b => (hT3 b).weak))

/-- `0x100c14c`: halve while `size * cnt > 0xfffff`, exit `0x100c158`. -/
theorem loopS (hlt : ∀ b, SP.toNat < (s b).sp.toNat) {size cF : Nat} (hsz : size < 2 ^ 18)
    (h27 : ∀ b, v0 b 27#5 = BitVec.ofNat 64 size) (h1 : ∀ b, v0 b 1#5 = 0xfffff#64)
    (H : ∀ T : Bool → State, (∀ b, ∃ r : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c158#64 SP (m b) r none (O b) ∧ r 20#5 = BitVec.ofNat 64 cF ∧
      ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 20#5 → r j = v0 b j) → TR k s T Q) :
    ∀ n c (S : Bool → State) (r : Bool → BitVec 5 → BitVec 64), c < 2 ^ n → c ≤ 32 →
      hvS size n c = cF →
      (∀ b, SV (E b) (S b) 0x100c14c#64 SP (m b) (r b) none (O b)) →
      (∀ b, r b 20#5 = BitVec.ofNat 64 c) →
      (∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 20#5 → r b j = v0 b j) → TR k s S Q := by
  intro n
  induction n with
  | zero =>
    intro c S r hc1 hc32 hg hS h20 hr
    have hc0 : c = 0 := by simp at hc1; omega
    subst hc0
    refine stepS hlt hsz h27 h1 0 S r hc32 hS h20 hr (fun hh => absurd hh (by simp))
      (fun _ T hT => H T (fun b => ⟨_, hT b, ?_, fun j a0 a20 => ?_⟩))
    · simp [upd, h20 b]; rw [← hg]; rfl
    · simp [upd, a0, a20, hr b j a0 a20]
  | succ n ih =>
    intro c S r hc1 hc32 hg hS h20 hr
    refine stepS hlt hsz h27 h1 c S r hc32 hS h20 hr (fun hh T1 hT1 => ?_)
      (fun hh T hT => H T (fun b => ⟨_, hT b, ?_, fun j a0 a20 => ?_⟩))
    · -- asr w20, w20, #1
      refine stR hT1 hlt 0xb148 (.bitfield .W32 .SBFM (.gpr 20#5) (.gpr 20#5) 1 31)
        0x100c14c#64 20#5 (fun _ => BitVec.ofNat 64 (c / 2)) rfl
        (fun b => by
          rw [x_asr1 _ c (by omega) (by rw [(hT1 b).regs]; simp [upd, h20 b]), (hT1 b).pc]; rfl)
        (fun T2 hT2 => ?_)
      have hg' : hvS size n (c / 2) = cF := by rw [← hg]; simp [hvS, hh]
      exact ih (c / 2) T2 _ (by rw [Nat.pow_succ] at hc1; omega) (by omega) hg' hT2
        (fun b => by simp [upd]) (fun b j a0 a20 => by simp [upd, a0, a20, hr b j a0 a20])
    · simp [upd, h20 b]; rw [← hg]; simp [hvS, hh]
    · simp [upd, a0, a20, hr b j a0 a20]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA8
/-!
# q812 `alloc_slot` (Brief T): the size test, `0x100c158`–`0x100c17c` and `0x100c1d4`–`0x100c1f4`

`sxtw x28, w20; cmp w20, #1; lsr x1, x4, #1` (`pagesize / 2 = 2048`); `b.eq` to the `cnt == 1`
adjustment (`size + 16 ≤ 2048`: `cnt = 2`, back to the test; else straight to the mapped group);
`mul x0, x24, x28; add x3, x0, #16; cmp x3, x1; b.ls` to the nested group `0x100c488`, else
`lsl w6, w20, #2; sxtw x6, w6` and the mapped group `0x100c180`.

`c2 sc u`: the count after the adjustment. `KR3`; obligations `GrpMap` (`0x100c180`,
`2048 < size * c2 + 16`) and `GrpNst` (`0x100c488`, `size * c2 + 16 ≤ 2048`);
`grpK_of hP hN' : GrpK k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem hvS_le (size : Nat) : ∀ n c, hvS size n c ≤ c := by
  intro n
  induction n with
  | zero => intro c; exact Nat.le_refl _
  | succ n ih =>
    intro c
    show (if 0xfffff < size * c then hvS size n (c / 2) else c) ≤ c
    split
    · exact Nat.le_trans (ih _) (Nat.div_le_self _ _)
    · exact Nat.le_refl _

theorem sT_le : ∀ sc, sc ≤ 8 → ∀ i, i < 3 → sT sc i ≤ 32 := by decide

theorem cntOf_le (sc u : Nat) (hsc : sc < 48) : cntOf sc u ≤ 32 := by
  unfold cntOf
  split
  · unfold cS
    have := sT_le sc (by omega)
    split
    · exact this 0 (by decide)
    split
    · exact this 1 (by decide)
    · exact this 2 (by decide)
  · unfold cM
    have h1 := hvS_le (sizeClassUnits sc * 16) 6 (hvU u 6 (mT sc))
    have h2 := hvU_le u 6 (mT sc)
    have h3 : mT sc ≤ 32 := (mT_b (sc % 4) (by omega)).2
    omega

theorem x_sxtwN (u : State) (d n : BitVec 5) (c : Nat) (hc : c < 2 ^ 31)
    (h : u.regs.read n = BitVec.ofNat 64 c) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .SBFM (.gpr d) (.gpr n) 0 31) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 c), pc := u.pc + 4#64 } := by
  have h31 : (BitVec.ofNat 64 c)[31] = false := by
    first
      | simp [Nat.testBit_lt_two_pow hc]
      | (simp; exact Nat.testBit_lt_two_pow hc)
      | (rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hc])
  simp (config := {decide := true}) [h, hd, hn, h31]
  congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem x_lslN (u : State) (d n : BitVec 5) (c : Nat) (hc : c < 2 ^ 29)
    (h : u.regs.read n = BitVec.ofNat 64 c) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 30 29) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (4 * c)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [h, hd, hn]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem x_mulN (u : State) (a c : Nat) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) (hac : a * c < 2 ^ 64)
    (h1 : u.regs.read 24#5 = BitVec.ofNat 64 a) (h2 : u.regs.read 28#5 = BitVec.ofNat 64 c) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 24#5) (.gpr 28#5) .xzr) u =
      { u with regs := u.regs.write 0#5 (BitVec.ofNat 64 (a * c)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [h1, h2]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]

theorem x_lsr4 (u : State) (h : u.regs.read 4#5 = 4096#64) :
    execInstPure (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 4#5) 1 63) u =
      { u with regs := u.regs.write 1#5 2048#64, pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [h]

theorem x_add16 (u : State) (d n : BitVec 5) (a : Nat) (ha : a + 16 < 2 ^ 64)
    (h : u.regs.read n = BitVec.ofNat 64 a) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) 0x010#12 false) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a + 16)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [h, hd, hn, Q812W2.addWC_add]
  congr 1; apply BitVec.eq_of_toNat_eq; simp

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA9
/-!
# q812 `alloc_slot` (Brief T): the nested group's `size_to_class`, `0x100c488`–`0x100c508`

`cmp x0, #0x90; add x1, x0, #0xc; lsr x25, x0, #4; b.ls` (`q = size * cnt / 16 ≤ 9`: class `q`),
else the inlined de Bruijn `size_to_class` of `u = q + 1` (as `CoreImplW.clsBig`, with one more
`orr lsr #16` smear step, a no-op for `u ≤ 128`), ending in `cinc w25, w25, hi`; then `mov w0, w25`.

`KR4`; obligation `GrpNC` at the `bl` `0x100c50c` (`x0 = x25 = sizeToClassFromQ q`,
`x1 = size * cnt + 12`); `grpNst_of hC : GrpNst k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub64)
open Q812CI (sBc t_csel32 deb_read' bf_ok')
open Q812CF4 (sLd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem smear16 : ∀ u, u < 129 → (sizeClassBitSmear (BitVec.ofNat 32 u) |||
    sizeClassBitSmear (BitVec.ofNat 32 u) >>> 16) = sizeClassBitSmear (BitVec.ofNat 32 u) := by
  decide +kernel

theorem stc_big : ∀ q, q < 128 → 10 ≤ q → sizeToClassFromQ q = Q812Re.bfCls (q + 1) := by
  decide +kernel

theorem stc_le : ∀ q, q < 128 → sizeToClassFromQ q ≤ 47 := by
  decide +kernel

theorem x_addc (u : State) (d n : BitVec 5) (imm : BitVec 12) (a c : Nat) (hc : imm.toNat = c)
    (ha : a + c < 2 ^ 64) (h : u.regs.read n = BitVec.ofNat 64 a) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a + c)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [h, hd, hn, Q812W2.addWC_add]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [hc]

theorem x_lsrN4 (u : State) (d n : BitVec 5) (a : Nat) (ha : a < 2 ^ 64)
    (h : u.regs.read n = BitVec.ofNat 64 a) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 4 63) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a / 16)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [h, hd, hn]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- The nested `size_to_class` from `0x100c498` (`x25 = u - 1`) to the de Bruijn index
(`0x100c4d8`: `x0 = u`, `x2 = idx`, `x3 = 0x10004d8`, `x4 = 0x1000538`). -/
theorem nstA {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v' : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {u : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100c498#64 SP (m b) (v' b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hq : 11 ≤ u) (hq2 : u ≤ 128) (h25 : ∀ b, v' b 25#5 = BitVec.ofNat 64 (u - 1))
    (h26 : ∀ b, v' b 26#5 = 0x1000000#64)
    (J : ∀ (T : Bool → State) (r : Bool → BitVec 5 → BitVec 64) (ps' : Bool → Option PState),
      (∀ b, SV (E b) (T b) 0x100c4d8#64 SP (m b) (r b) (ps' b) (O b)) →
      (∀ b, r b 0#5 = BitVec.ofNat 64 u) →
      (∀ b, r b 2#5 = BitVec.ofNat 64 (sizeClassDebruijnIdx (BitVec.ofNat 32 u))) →
      (∀ b, r b 3#5 = 0x10004d8#64) → (∀ b, r b 4#5 = 0x1000538#64) →
      (∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 →
        r b j = v' b j) → TR k s T Q) : TR k s S Q := by
  have x1 : BitVec.ofNat 64 u = BitVec.setWidth 64 (BitVec.ofNat 32 u) := Q812Re.sw64 u (by omega)
  -- add x0, x25, #1
  refine stR hS hlt 0xb498 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 25#5) 0x001#12 false) 0x100c49c#64 0#5
    (fun _ => BitVec.ofNat 64 u) rfl
    (fun b => by
      rw [x_addc _ 0#5 25#5 0x001#12 (u - 1) 1 rfl (by omega) (by rw [(hS b).regs, h25 b]) rfl rfl,
        (hS b).pc, show u - 1 + 1 = u by omega]; rfl) (fun T hT => ?_)
  refine stR hT hlt 0xb49c (.moveWide .W32 .MOVZ (.gpr 5#5) 0xe629#16 0) 0x100c4a0#64 5#5
    (fun _ => 0xe629#64) rfl (fun b => by simp [(hT b).pc]) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb4a0 (.moveWide .W32 .MOVK (.gpr 5#5) 0x076b#16 16) 0x100c4a4#64 5#5
    (fun _ => 0x076be629#64) rfl (fun b => by simp [(hT' b).pc, (hT' b).regs]) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb4a4 (.adr true (.gpr 4#5) 0xffffffffffff4000#64) 0x100c4a8#64 4#5
    (fun _ => 0x1000000#64) rfl (fun b => by
      rw [x_adrp _ _ _ rfl, (hT b).pc,
        show (0x100c4a4#64 &&& 0xfffffffffffff000#64) + 0xffffffffffff4000#64 = 0x1000000#64 by decide]
      rfl) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb4a8 (.bitfield .W32 .UBFM (.gpr 2#5) (.gpr 0#5) 2 31) 0x100c4ac#64 2#5
    (fun _ => BitVec.setWidth 64 (BitVec.ofNat 32 u >>> 2)) rfl (fun b => by
      rw [Q812Re.t_ubfmLsr32 _ 2#5 0#5 2 (BitVec.ofNat 32 u) (by rw [(hT' b).regs]; simp [upd, x1])
        (by omega) rfl rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb4ac (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 0x538#12 false) 0x100c4b0#64 4#5
    (fun _ => 0x1000538#64) rfl (fun b => by
      simp [(hT b).regs, (hT b).pc, Q812W2.addWC_add]) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb4b0 (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0#5) .LSR 1) 0x100c4b4#64 2#5
    (fun _ => BitVec.setWidth 64 ((BitVec.ofNat 32 u >>> 2) ||| (BitVec.ofNat 32 u >>> 1))) rfl (fun b => by
      rw [Q812Re.t_orrLsr _ 2#5 2#5 0#5 1 (BitVec.ofNat 32 u >>> 2) (BitVec.ofNat 32 u)
        (by rw [(hT' b).regs]; simp [upd]) (by rw [(hT' b).regs]; simp [upd, x1]) (by omega) rfl rfl rfl,
        (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb4b4 (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 26#5) 0x4d8#12 false) 0x100c4b8#64 3#5
    (fun _ => 0x10004d8#64) rfl (fun b => by
      simp [(hT b).regs, (hT b).pc, Q812W2.addWC_add, h26 b]) (fun T hT' => ?_)
  clear hT
  generalize ha0 : (BitVec.ofNat 32 u >>> 2) ||| (BitVec.ofNat 32 u >>> 1) = a0 at hT'
  refine stR hT' hlt 0xb4b8 (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 2#5) .LSR 2) 0x100c4bc#64 2#5
    (fun _ => BitVec.setWidth 64 (a0 ||| a0 >>> 2)) rfl (fun b => by
      rw [Q812Re.t_orrLsr _ 2#5 2#5 2#5 2 a0 a0 (by rw [(hT' b).regs]; simp [upd])
        (by rw [(hT' b).regs]; simp [upd]) (by omega) rfl rfl rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  generalize ha1 : a0 ||| a0 >>> 2 = a1 at hT
  refine stR hT hlt 0xb4bc (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 2#5) .LSR 4) 0x100c4c0#64 2#5
    (fun _ => BitVec.setWidth 64 (a1 ||| a1 >>> 4)) rfl (fun b => by
      rw [Q812Re.t_orrLsr _ 2#5 2#5 2#5 4 a1 a1 (by rw [(hT b).regs]; simp [upd])
        (by rw [(hT b).regs]; simp [upd]) (by omega) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  generalize ha2 : a1 ||| a1 >>> 4 = a2 at hT'
  refine stR hT' hlt 0xb4c0 (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 2#5) .LSR 8) 0x100c4c4#64 2#5
    (fun _ => BitVec.setWidth 64 (a2 ||| a2 >>> 8)) rfl (fun b => by
      rw [Q812Re.t_orrLsr _ 2#5 2#5 2#5 8 a2 a2 (by rw [(hT' b).regs]; simp [upd])
        (by rw [(hT' b).regs]; simp [upd]) (by omega) rfl rfl rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  have hsm3 : a2 ||| a2 >>> 8 = sizeClassBitSmear (BitVec.ofNat 32 u) := by
    rw [← ha2, ← ha1, ← ha0]; rfl
  rw [hsm3] at hT
  generalize ha3 : sizeClassBitSmear (BitVec.ofNat 32 u) = a3 at hT
  have h16 : a3 ||| a3 >>> 16 = a3 := by rw [← ha3]; exact smear16 u (by omega)
  refine stR hT hlt 0xb4c4 (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 2#5) .LSR 16) 0x100c4c8#64 2#5
    (fun _ => BitVec.setWidth 64 a3) rfl (fun b => by
      rw [Q812Re.t_orrLsr _ 2#5 2#5 2#5 16 a3 a3 (by rw [(hT b).regs]; simp [upd])
        (by rw [(hT b).regs]; simp [upd]) (by omega) rfl rfl rfl, (hT b).pc, h16]; rfl) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb4c8 (.addSubImm .W32 .ADD (.gpr 6#5) (.gpr 2#5) 0x001#12 false) 0x100c4cc#64 6#5
    (fun _ => BitVec.setWidth 64 (a3 + 1#32)) rfl (fun b => by
      rw [Q812Re.t_add32 _ 6#5 2#5 _ a3 (by rw [(hT' b).regs]; simp [upd]) rfl rfl, (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb4cc (.logicalShift .W32 .BIC (.gpr 2#5) (.gpr 6#5) (.gpr 2#5) .LSL 0) 0x100c4d0#64 2#5
    (fun _ => BitVec.setWidth 64 ((a3 + 1#32) &&& ~~~a3)) rfl (fun b => by
      rw [Q812Re.t_bic32 _ 2#5 6#5 2#5 (a3 + 1#32) a3 (by rw [(hT b).regs]; simp [upd])
        (by rw [(hT b).regs]; simp [upd]) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  have hp2 : (a3 + 1#32) &&& ~~~a3 = sizeClassBitSmearP2 (BitVec.ofNat 32 u) := by
    rw [← ha3]; rfl
  rw [hp2] at hT'
  refine stR hT' hlt 0xb4d0 (.dataProc3 .W32 .MADD (.gpr 2#5) (.gpr 2#5) (.gpr 5#5) .xzr) 0x100c4d4#64 2#5
    (fun _ => BitVec.setWidth 64 (sizeClassBitSmearP2 (BitVec.ofNat 32 u) * 0x076be629#32)) rfl (fun b => by
      rw [Q812Re.t_madd32 _ 2#5 2#5 5#5 (sizeClassBitSmearP2 (BitVec.ofNat 32 u)) 0x076be629#32
        (by rw [(hT' b).regs]; simp [upd]) (by rw [(hT' b).regs]; simp [upd]) rfl rfl rfl, (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb4d4 (.bitfield .W32 .UBFM (.gpr 2#5) (.gpr 2#5) 27 31) 0x100c4d8#64 2#5
    (fun _ => BitVec.ofNat 64 (sizeClassDebruijnIdx (BitVec.ofNat 32 u))) rfl (fun b => by
      rw [Q812Re.t_ubfmLsr32 _ 2#5 2#5 27 (sizeClassBitSmearP2 (BitVec.ofNat 32 u) * 0x076be629#32)
        (by rw [(hT b).regs]; simp [upd]) (by omega) rfl rfl, (hT b).pc, Q812Re.dbIdx_eq]; rfl)
    (fun T hT' => ?_)
  clear hT
  refine J T _ _ hT' (fun b => by simp [upd]) (fun b => by simp [upd]) (fun b => by simp [upd])
    (fun b => by simp [upd]) (fun b j n0 n2 n3 n4 n5 n6 => ?_)
  simp [upd, n0, n2, n3, n4, n5, n6]

/-- `0x100c4d8` (de Bruijn index) to `0x100c4fc` (`x25 = bfC u`, `x2 = 0x10004d8`). -/
theorem nstB1 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v' : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {u : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100c4d8#64 SP (m b) (v' b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hro : ∀ b, Q812C.RoData (m b))
    (hq : 11 ≤ u) (hq2 : u ≤ 128) (h0 : ∀ b, v' b 0#5 = BitVec.ofNat 64 u)
    (h2 : ∀ b, v' b 2#5 = BitVec.ofNat 64 (sizeClassDebruijnIdx (BitVec.ofNat 32 u)))
    (h3 : ∀ b, v' b 3#5 = 0x10004d8#64) (h4 : ∀ b, v' b 4#5 = 0x1000538#64)
    (J : ∀ (T : Bool → State) (r : Bool → BitVec 5 → BitVec 64) (ps' : Bool → Option PState),
      (∀ b, SV (E b) (T b) 0x100c4fc#64 SP (m b) (r b) (ps' b) (O b)) → Q812Re.bfC u < 48 →
      (∀ b, r b 25#5 = BitVec.ofNat 64 (Q812Re.bfC u)) → (∀ b, r b 0#5 = BitVec.ofNat 64 u) →
      (∀ b, r b 2#5 = 0x10004d8#64) →
      (∀ b (j : BitVec 5), j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 25#5 →
        r b j = v' b j) → TR k s T Q) : TR k s S Q := by
  obtain ⟨bk, bb, bc, bu⟩ := bf_ok' u (by omega) (by omega)
  have hT' := hS
  have hi32 := Q812Re.dbIdx_lt (BitVec.ofNat 32 u)
  generalize hI : sizeClassDebruijnIdx (BitVec.ofNat 32 u) = I at hi32 h2
  have hK : Q812Re.bfK u = (debruijn32Bytes.getD I 0#8).toNat := by rw [Q812Re.bfK, hI]
  generalize hKK : Q812Re.bfK u = K at hK bk bb bc bu
  have hK31 : K < 32 := by rw [hK]; exact Q812Re.deb_lt I hi32
  refine sLd hT' hlt 0xb4d8 .W32 .B8 25#5 (.RegOffset (.gpr 4#5) (.gpr 2#5) .UXTW 0)
    (0x1000538#64 + BitVec.ofNat 64 I) (fun _ => BitVec.ofNat 64 K) rfl
    (fun b => by
      simp [(hT' b).regs, upd, h2 b, h4 b]; apply BitVec.eq_of_toNat_eq; simp; omega)
    (fun b => (deb_read' (hro b) hi32).2)
    (fun b => by simp [(deb_read' (hro b) hi32).1]; apply BitVec.eq_of_toNat_eq; simp [hK]) (fun T hT => ?_)
  clear hT'
  have hB : Q812Re.bfB u = (K - 1) * 4 := by rw [Q812Re.bfB, hKK]
  rw [hB] at bb
  -- mov x2, x3
  refine stR hT hlt 0xb4dc (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 3#5) .LSL 0) 0x100c4e0#64 2#5
    (fun _ => 0x10004d8#64) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp [upd, h3 b]) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb4e0 (.addSubImm .W32 .SUB (.gpr 25#5) (.gpr 25#5) 0x001#12 false) 0x100c4e4#64 25#5
    (fun _ => BitVec.ofNat 64 (K - 1)) rfl (fun b => by
      rw [Q812Re.t_sub32n _ 25#5 25#5 _ K 1 (by rw [(hT' b).regs]; simp [upd]) (by omega) (by omega) rfl rfl rfl,
        (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb4e4 (.bitfield .W32 .UBFM (.gpr 25#5) (.gpr 25#5) 30 29) 0x100c4e8#64 25#5
    (fun _ => BitVec.ofNat 64 ((K - 1) * 4)) rfl (fun b => by
      rw [Q812Re.t_lsl2n _ 25#5 25#5 (K - 1) (by rw [(hT b).regs]; simp [upd]) (by omega) rfl rfl,
        (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb4e8 (.addSubImm .W32 .ADD (.gpr 5#5) (.gpr 25#5) 0x001#12 false) 0x100c4ec#64 5#5
    (fun _ => BitVec.ofNat 64 ((K - 1) * 4 + 1)) rfl (fun b => by
      rw [Q812Re.t_add32n _ 5#5 25#5 _ ((K - 1) * 4) 1 (by rw [(hT' b).regs]; simp [upd]) (by omega) rfl rfl rfl,
        (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb4ec (.addSubImm .W32 .ADD (.gpr 4#5) (.gpr 25#5) 0x002#12 false) 0x100c4f0#64 4#5
    (fun _ => BitVec.ofNat 64 ((K - 1) * 4 + 2)) rfl (fun b => by
      rw [Q812Re.t_add32n _ 4#5 25#5 _ ((K - 1) * 4) 2 (by rw [(hT b).regs]; simp [upd]) (by omega) rfl rfl rfl,
        (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  have hU1 := Q812Re.units_le ((K - 1) * 4 + 1) (by omega)
  refine sLd hT' hlt 0xb4f0 .W32 .H16 3#5 (.RegOffset (.gpr 3#5) (.gpr 5#5) .SXTW 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * ((K - 1) * 4 + 1)))
    (fun _ => BitVec.ofNat 64 (sizeClassUnits ((K - 1) * 4 + 1))) rfl
    (fun b => by
      simp [(hT' b).regs, upd, h3 b, Q812Re.sx_small _ (show (K - 1) * 4 + 1 < 2 ^ 31 by omega)]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (Q812C.table_read (hro b) (show (K - 1) * 4 + 1 < 48 by omega)).2)
    (fun b => by
      simp [(Q812C.table_read (hro b) (show (K - 1) * 4 + 1 < 48 by omega)).1]
      apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT => ?_)
  clear hT'
  refine stF hT hlt 0xb4f4 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 3#5) .LSL 0) 0x100c4f8#64
    (fun _ => fsub64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 (sizeClassUnits ((K - 1) * 4 + 1)))) rfl
    (fun b => by simp [(hT b).regs, upd, (hT b).pc, fsub64, h0 b]) (fun T hT' => ?_)
  clear hT
  have e1 : (BitVec.ofNat 64 u).toNat = u := by simp; omega
  have e2 : (BitVec.ofNat 64 (sizeClassUnits ((K - 1) * 4 + 1))).toNat = sizeClassUnits ((K - 1) * 4 + 1) := by
    simp; omega
  have hC' : Q812Re.bfC u = if sizeClassUnits ((K - 1) * 4 + 1) < u then (K - 1) * 4 + 2 else (K - 1) * 4 := by
    rw [Q812Re.bfC, hB]
  have hCl : Q812Re.bfC u < 48 := by rw [hC']; split <;> omega
  refine stR hT' hlt 0xb4f8 (.condSelect .W32 .CSEL (.gpr 25#5) (.gpr 4#5) (.gpr 25#5) .HI) 0x100c4fc#64 25#5
    (fun _ => BitVec.ofNat 64 (Q812Re.bfC u)) rfl (fun b => by
      rw [t_csel32 _ 25#5 4#5 25#5 .HI (BitVec.ofNat 32 ((K - 1) * 4 + 2)) (BitVec.ofNat 32 ((K - 1) * 4))
        (by rw [(hT' b).regs]; simp [upd]; exact Q812Re.sw64 _ (by omega))
        (by rw [(hT' b).regs]; simp [upd]; exact Q812Re.sw64 _ (by omega)) rfl rfl rfl, (hT' b).pc]
      have hc : ConditionHolds .HI (T b).pstate = decide (sizeClassUnits ((K - 1) * 4 + 1) < u) := by
        rw [(hT' b).fl _ rfl, c_hi64', e1, e2]
      rw [hc, hC']
      by_cases hh : sizeClassUnits ((K - 1) * 4 + 1) < u
      · simp only [hh, decide_true, if_true]; congr 2; exact (Q812Re.sw64 _ (by omega)).symm
      · simp only [hh, decide_false, if_false]; congr 2
        exact (Q812Re.sw64 _ (by omega)).symm) (fun T hT => ?_)
  clear hT'
  refine J T _ _ hT hCl (fun b => by simp [upd]) (fun b => by simp [upd, h0 b]) (fun b => by simp [upd])
    (fun b j n2 n3 n4 n5 n25 => ?_)
  simp [upd, n2, n3, n4, n5, n25]

theorem bfCls_eq (u : Nat) :
    Q812Re.bfCls u = Q812Re.bfC u + (if u ≤ sizeClassUnits (Q812Re.bfC u) then 0 else 1) := by
  have h : Q812Re.bfCls u = if u ≤ sizeClassUnits (Q812Re.bfC u) then Q812Re.bfC u else Q812Re.bfC u + 1 := by
    rw [Q812Re.bfCls]
  by_cases hh : u ≤ sizeClassUnits (Q812Re.bfC u)
  · rw [h, if_pos hh, if_pos hh, Nat.add_zero]
  · rw [h, if_neg hh, if_neg hh]

theorem csinc_val (c : Nat) (hc : c < 48) (P : Prop) [Decidable P] :
    BitVec.setWidth 64 (if decide P = true then BitVec.ofNat 32 c else BitVec.ofNat 32 c + 1) =
      BitVec.ofNat 64 (c + if P then 0 else 1) := by
  by_cases h : P
  · simp only [h, decide_true, if_true]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp only [h, decide_false, if_false]; apply BitVec.eq_of_toNat_eq; simp; omega

/-- `0x100c4fc` to the join `0x100c508`: `ldrh w2, [x2, w25, sxtw #1]; cmp x0, x2; cinc w25, w25, hi`. -/
theorem nstB2 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v' : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {u : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100c4fc#64 SP (m b) (v' b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hro : ∀ b, Q812C.RoData (m b))
    (hq : 11 ≤ u) (hq2 : u ≤ 128) (hCl : Q812Re.bfC u < 48)
    (h25 : ∀ b, v' b 25#5 = BitVec.ofNat 64 (Q812Re.bfC u)) (h0 : ∀ b, v' b 0#5 = BitVec.ofNat 64 u)
    (h2 : ∀ b, v' b 2#5 = 0x10004d8#64)
    (J : ∀ (T : Bool → State) (r : Bool → BitVec 5 → BitVec 64) (ps' : Bool → Option PState),
      (∀ b, SV (E b) (T b) 0x100c508#64 SP (m b) (r b) (ps' b) (O b)) →
      (∀ b, r b 25#5 = BitVec.ofNat 64 (Q812Re.bfCls u)) →
      (∀ b (j : BitVec 5), j ≠ 2#5 → j ≠ 25#5 → r b j = v' b j) → TR k s T Q) : TR k s S Q := by
  have hT := hS
  have e1 : (BitVec.ofNat 64 u).toNat = u := by simp; omega
  have hU2 := Q812Re.units_le (Q812Re.bfC u) hCl
  refine sLd hT hlt 0xb4fc .W32 .H16 2#5 (.RegOffset (.gpr 2#5) (.gpr 25#5) .SXTW 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * Q812Re.bfC u))
    (fun _ => BitVec.ofNat 64 (sizeClassUnits (Q812Re.bfC u))) rfl
    (fun b => by
      simp [(hT b).regs, upd, h2 b, h25 b, Q812Re.sx_small _ (show Q812Re.bfC u < 2 ^ 31 by omega)]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (Q812C.table_read (hro b) hCl).2)
    (fun b => by
      simp [(Q812C.table_read (hro b) hCl).1]
      apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT' => ?_)
  clear hT
  refine stF hT' hlt 0xb500 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 2#5) .LSL 0) 0x100c504#64
    (fun _ => fsub64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 (sizeClassUnits (Q812Re.bfC u)))) rfl
    (fun b => by simp [(hT' b).regs, upd, (hT' b).pc, fsub64, h0 b]) (fun T hT => ?_)
  clear hT'
  have e3 : (BitVec.ofNat 64 (sizeClassUnits (Q812Re.bfC u))).toNat = sizeClassUnits (Q812Re.bfC u) := by
    simp; omega
  have hCls := bfCls_eq u
  -- cinc w25, w25, hi
  refine stR hT hlt 0xb504 (.condSelect .W32 .CSINC (.gpr 25#5) (.gpr 25#5) (.gpr 25#5) .LS) 0x100c508#64 25#5
    (fun _ => BitVec.ofNat 64 (Q812Re.bfCls u)) rfl (fun b => by
      rw [Q812Re.t_csinc32 _ 25#5 25#5 .LS (BitVec.ofNat 32 (Q812Re.bfC u))
        (by rw [(hT b).regs]; simp [upd, h25 b]; exact Q812Re.sw64 _ (by omega)) rfl rfl, (hT b).pc]
      have hc : ConditionHolds .LS (T b).pstate = decide (u ≤ sizeClassUnits (Q812Re.bfC u)) := by
        rw [(hT b).fl _ rfl, Q812CF4.c_ls64, e1, e3]
      rw [hc, hCls, csinc_val _ (by omega)]; rfl)
    (fun T' hT' => ?_)
  refine J T' _ _ hT' (fun b => by simp [upd]) (fun b j n2 n25 => ?_)
  simp [upd, n2, n25]



/-- The nested `size_to_class` from the de Bruijn index (`0x100c4d8`) to the join `0x100c508`. -/
theorem nstB {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v' : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {u : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100c4d8#64 SP (m b) (v' b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hro : ∀ b, Q812C.RoData (m b))
    (hq : 11 ≤ u) (hq2 : u ≤ 128) (h0 : ∀ b, v' b 0#5 = BitVec.ofNat 64 u)
    (h2 : ∀ b, v' b 2#5 = BitVec.ofNat 64 (sizeClassDebruijnIdx (BitVec.ofNat 32 u)))
    (h3 : ∀ b, v' b 3#5 = 0x10004d8#64) (h4 : ∀ b, v' b 4#5 = 0x1000538#64)
    (J : ∀ (T : Bool → State) (r : Bool → BitVec 5 → BitVec 64) (ps' : Bool → Option PState),
      (∀ b, SV (E b) (T b) 0x100c508#64 SP (m b) (r b) (ps' b) (O b)) →
      (∀ b, r b 25#5 = BitVec.ofNat 64 (Q812Re.bfCls u)) →
      (∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 25#5 →
        r b j = v' b j) → TR k s T Q) : TR k s S Q :=
  nstB1 hS hlt hro hq hq2 h0 h2 h3 h4 (fun T r _ hT hCl r25 r0 r2 rk =>
    nstB2 hT hlt hro hq hq2 hCl r25 r0 r2 (fun T' r' ps' hT' r25' rk' =>
      J T' r' ps' hT' r25' (fun b j n0 n2 n3 n4 n5 n6 n25 => by
        rw [rk' b j n2 n25, rk b j n2 n3 n4 n5 n25])))

/-- The de Bruijn path of the nested `size_to_class`, `0x100c498` to the join `0x100c508`. -/
theorem nstBig {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v' : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {u : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100c498#64 SP (m b) (v' b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hro : ∀ b, Q812C.RoData (m b))
    (hq : 11 ≤ u) (hq2 : u ≤ 128) (h25 : ∀ b, v' b 25#5 = BitVec.ofNat 64 (u - 1))
    (h26 : ∀ b, v' b 26#5 = 0x1000000#64)
    (J : ∀ (T : Bool → State) (r : Bool → BitVec 5 → BitVec 64) (ps' : Bool → Option PState),
      (∀ b, SV (E b) (T b) 0x100c508#64 SP (m b) (r b) (ps' b) (O b)) →
      (∀ b, r b 25#5 = BitVec.ofNat 64 (Q812Re.bfCls u)) →
      (∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 25#5 →
        r b j = v' b j) → TR k s T Q) : TR k s S Q :=
  nstA hS hlt hq hq2 h25 h26 (fun T r _ hT r0 r2 r3 r4 rk =>
    nstB hT hlt hro hq hq2 r0 r2 r3 r4 (fun T' r' ps' hT' r25 rk' =>
      J T' r' ps' hT' r25 (fun b j n0 n2 n3 n4 n5 n6 n25 => by
        rw [rk' b j n0 n2 n3 n4 n5 n6 n25, rk b j n0 n2 n3 n4 n5 n6])))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA10
/-!
# q812 `alloc_slot` (Brief T): the arithmetic of the nested call

When the nested group is taken (`size * c2 + 16 ≤ 2048`, `GrpNst`/`GrpNC`), the count is at least 2,
and the inner call's class `j = sizeToClassFromQ (units * c2)` and request `size * c2 + 12` satisfy
the inner precondition's arithmetic: `sc < j < 48`, `sc < 24`, `req' + 4 ≤ sizeClassStride j`,
`slotDepth j < slotDepth sc` and `allocSlotStack j + 96 ≤ allocSlotStack sc`
(`nest_arith`, brute force over `sc < 48`, `c ≤ 32`).

The `bl alloc_slot` at `0x100c50c`: `GrpIn` (at the inner entry `0x100be24`, `x30 = 0x100c510`),
`grpNC_of hI : GrpNC`, `grpPre_of_MI hk hP hI : GrpPre k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem hvU_pos (u : Nat) : ∀ n c, 1 ≤ c → 1 ≤ hvU u n c := by
  intro n
  induction n with
  | zero => intro c hc; exact hc
  | succ n ih =>
    intro c hc
    show 1 ≤ (if c % 2 = 0 ∧ u < 4 * c then hvU u n (c / 2) else c)
    split
    · next h => exact ih _ (by omega)
    · exact hc

theorem hvS_pos (size : Nat) (hs : size ≤ 0xfffff) : ∀ n c, 1 ≤ c → 1 ≤ hvS size n c := by
  intro n
  induction n with
  | zero => intro c hc; exact hc
  | succ n ih =>
    intro c hc
    show 1 ≤ (if 0xfffff < size * c then hvS size n (c / 2) else c)
    split
    · next h =>
      apply ih
      rcases Nat.lt_or_ge c 2 with h2 | h2
      · have e : c = 1 := by omega
        subst e; omega
      · omega
    · exact hc

theorem sT_pos : ∀ sc, sc ≤ 8 → ∀ i, i < 3 → 1 ≤ sT sc i := by decide

theorem cntOf_pos (sc u : Nat) (hsc : sc < 48) : 1 ≤ cntOf sc u := by
  unfold cntOf
  split
  · unfold cS
    have := sT_pos sc (by omega)
    split
    · exact this 0 (by decide)
    split
    · exact this 1 (by decide)
    · exact this 2 (by decide)
  · unfold cM
    have hu := Q812C.units_le sc hsc
    apply hvS_pos _ (by omega)
    apply hvU_pos
    exact (mT_b (sc % 4) (by omega)).1

/-- On the nested path the count is between 2 and 32. -/
theorem c2_nest (sc u : Nat) (hsc : sc < 48) (h : sizeClassUnits sc * 16 * c2 sc u + 16 ≤ 2048) :
    2 ≤ c2 sc u ∧ c2 sc u ≤ 32 := by
  have h1 := cntOf_pos sc u hsc
  have h2 := cntOf_le sc u hsc
  have hu := Q812C.units_le sc hsc
  unfold c2 at h ⊢
  by_cases hc : cntOf sc u = 1 ∧ sizeClassUnits sc * 16 + 16 ≤ 2048
  · rw [if_pos hc]; omega
  · rw [if_neg hc] at h ⊢
    refine ⟨?_, h2⟩
    rcases Nat.lt_or_ge (cntOf sc u) 2 with h3 | h3
    · have e : cntOf sc u = 1 := by omega
      rw [e] at h
      exact absurd ⟨e, by omega⟩ hc
    · exact h3

theorem nest_all : (List.range 48).all (fun sc => (List.range 33).all (fun c => nestOk sc c)) = true := by
  decide +kernel

theorem nest_tab (sc c : Nat) (hsc : sc < 48) (hc : c ≤ 32) (h2 : 2 ≤ c)
    (h : sizeClassUnits sc * 16 * c + 16 ≤ 2048) :
    sc < sizeToClassFromQ (sizeClassUnits sc * c) ∧ sizeToClassFromQ (sizeClassUnits sc * c) < 48 ∧
      sc < 24 ∧
      16 * (sizeClassUnits sc * c) + 12 + 4 ≤ sizeClassStride (sizeToClassFromQ (sizeClassUnits sc * c)) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 nest_all sc (List.mem_range.2 hsc)) c
    (List.mem_range.2 (by omega))
  simp only [nestOk, decide_eq_true_eq] at this
  exact this h2 h

/-- The inner call's arithmetic on the nested path (`j` the inner class, `size * c2 + 12` the
inner request). -/
theorem nest_arith (sc u : Nat) (hsc : sc < 48) (h : sizeClassUnits sc * 16 * c2 sc u + 16 ≤ 2048) :
    sc < sizeToClassFromQ (sizeClassUnits sc * c2 sc u) ∧
      sizeToClassFromQ (sizeClassUnits sc * c2 sc u) < 48 ∧ sc < 24 ∧
      16 * (sizeClassUnits sc * c2 sc u) + 12 + 4 ≤
        sizeClassStride (sizeToClassFromQ (sizeClassUnits sc * c2 sc u)) ∧
      slotDepth (sizeToClassFromQ (sizeClassUnits sc * c2 sc u)) < slotDepth sc ∧
      allocSlotStack (sizeToClassFromQ (sizeClassUnits sc * c2 sc u)) + 96 ≤ allocSlotStack sc := by
  obtain ⟨a, b⟩ := c2_nest sc u hsc h
  obtain ⟨t1, t2, t3, t4⟩ := nest_tab sc (c2 sc u) hsc b a h
  refine ⟨t1, t2, t3, t4, ?_, ?_⟩
  · unfold slotDepth; omega
  · unfold allocSlotStack slotDepth; omega

section
variable {k : State → State} {env : HeapEnv} {NI : NIT}

/-- The inner entry is a `NestCall` once `p'` has the inner precondition and low equivalence. -/
theorem nestCall_mk {p : MArgs} {s : Bool → State} (c : SC env p s) {X : MallocngState}
    {HW : BitVec 64 → Prop} {M : Bool → Memory} {T : Bool → State} (G : GS env p s X HW M)
    (hT : ∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w)
    {w : MOut} {U : Bool → State} (P : PM env p s X T w U)
    (hside : 16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 16 ≤ 2048)
    {V : Bool → State}
    (hV : ∀ b, ∃ v, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem v none (U b).os ∧
      KR4 (U b) p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v ∧ v 30#5 = 0x100c510#64)
    (p' : MArgs)
    (hsc : p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat))
    (hpre : ∀ b, SPre env p' (V b)) (hlow : Arm64Ct.LowEq p'.sec (V false) (V true)) :
    NestCall env p s p' V := by
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have hsp96 := c.sp96
  have haB := c.aBn
  have hekT : ∀ b, EnvOk (T b) := fun b => by
    obtain ⟨wT, hwT⟩ := hT b
    exact envOk_kept' (c.eok b) (G.kept c b hwT.1.mem hwT.1.tp)
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  have hA := nest_arith p.sc _ c.sc48 h'
  refine ⟨fun b => (hv b).1.pc, fun b => (hv b).1.status, fun b => ?_, fun b => ?_, fun b => (hv b).1.dit,
    fun b => ?_, fun b => ?_, fun b => ?_, hpre, hlow, by rw [hsc]; exact hA.2.2.2.2.1⟩
  · have := P.ld b
    unfold ImageLoaded at this ⊢; rw [(hv b).1.mem]; exact this
  · have hU : EnvOk (U b) := envOk_kept' (hekT b) (P.post b).1
    refine envOk_kept' hU ⟨(hv b).1.tp, fun a _ => by rw [(hv b).1.mem]; exact ⟨rfl, rfl⟩,
      fun a _ => by rw [(hv b).1.mem]⟩
  · rw [(hv b).1.sp, haB]; have := c.al false; omega
  · rw [(hv b).1.regs]; exact (hv b).2.2
  · rw [(hv b).1.sp, c.sp b, haB]; omega

end


section
variable {env : HeapEnv} {NI : NIT}

/-- The stack below the inner entry's `sp` is still read-write and off the image: it was at the
outer entry, `alloc_group`'s writes keep permissions, and alloc_meta keeps those of `others`. -/
theorem stk_V {p : MArgs} {s : Bool → State} (c : SC env p s) {X : MallocngState}
    {HW : BitVec 64 → Prop} {M : Bool → Memory} {T : Bool → State} (G : GS env p s X HW M)
    (hT : ∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w)
    {w : MOut} {U : Bool → State} (P : PM env p s X T w U) {V : Bool → State} {v : Bool → BitVec 5 → BitVec 64}
    (hV : ∀ b, SV (U b) (V b) 0x100be24#64 (aB (s false).sp) (U b).mem (v b) none (U b).os)
    (b : Bool) (a : BitVec 64) (h : stackBelow p.stackLo (V b).sp a) :
    IsRw (V b).mem a ∧ ¬ InImage a := by
  have hsp96 := c.sp96
  have haB := c.aBn
  have hs : stackBelow p.stackLo (s b).sp a := by
    have e : (V b).sp.toNat < (s b).sp.toNat := by rw [(hV b).sp, c.sp b, haB]; omega
    unfold stackBelow at *; omega
  obtain ⟨hrw, himg⟩ := (c.stk b).2.2 a hs
  have hoth : env.others a := (c.sec b).2.2 a hs
  obtain ⟨wT, hwT⟩ := hT b
  have hM : IsRw (T b).mem a := by
    rw [hwT.1.mem]; exact Q772.isRw_congr ⟨(G.wr b).perm a, (G.wr b).vm a⟩ hrw
  have hU : IsRw (U b).mem a := Q772.isRw_congr ((P.post b).2.2.1.2.2.1 a hoth) hM
  exact ⟨by rw [(hV b).mem]; exact hU, himg⟩

end


section
variable {env : HeapEnv} {NI : NIT}

/-- alloc_meta's result `m` is public (the same in both runs). -/
theorem m_pub {p : MArgs} {s : Bool → State} (c : SC env p s) {X : MallocngState} {T : Bool → State}
    {w : MOut} {U : Bool → State} (P : PM env p s X T w U) :
    (U false).regs.read 0 = (U true).regs.read 0 :=
  P.low.1 0 (by simp [mSecOut, Secrets.afterCall, pA]; exact c.s0)

end


section
variable {env : HeapEnv} {NI : NIT}

/-- The inner call's physical budget: alloc_meta took one ready `meta` slot, or carved a page
(4096 bytes, only when none was ready: then the outer budget had the extra 8192). -/
theorem inner_phys {p : MArgs} {s : Bool → State} (c : SC env p s) {X : MallocngState}
    {HW : BitVec 64 → Prop} {M : Bool → Memory} {T : Bool → State} (G : GS env p s X HW M)
    (hT : ∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w)
    {w : MOut} {U : Bool → State} (P : PM env p s X T w U) {d : Nat} (hd : d < slotDepth p.sc)
    (hd25 : d ≤ 25) (b : Bool) :
    (if metaShort w.st d then 8192 else 0) + 1081344 ≤ (U b).physMemAvail := by
  have A := (P.post b).2.2
  have hX : X.freeMetaRing = p.st.freeMetaRing ∧ X.availMetaCount = p.st.availMetaCount := by
    obtain ⟨f, ar, -, rfl⟩ := G.gm
    exact ⟨rfl, rfl⟩
  have hg := A.2.2.2.2.2.2.1.1
  have mg := A.2.2.2.2.1
  have e1 : 101 * X.metaAreas.length = X.groups.length + p.st.freeMetaRing.length +
      p.st.availMetaCount + p.fl.length := by
    have := (G.body b).2.2.2.2.2.2.2.2.2.1; rw [hX.1, hX.2] at this; exact this
  have e2 : 101 * w.st.metaAreas.length = X.groups.length + w.st.freeMetaRing.length +
      w.st.availMetaCount + (p.fl.length + 1) := by
    have := A.2.2.2.1.2.2.2.2.2.2.2.2.2.1
    rw [hg, List.length_append, List.length_singleton] at this; exact this
  have hp : (U b).physMemAvail + (4096 * w.st.metaAreas.length + (X.groups.map GroupDesc.physBytes).sum) =
      (T b).physMemAvail + (4096 * X.metaAreas.length + (X.groups.map GroupDesc.physBytes).sum) := by
    have := mg.1; unfold mPhys at this; rw [hg] at this; exact this
  have n1 : X.metaAreas.length ≤ w.st.metaAreas.length := mg.2.2.2.1
  have n2 : w.st.metaAreas.length ≤ X.metaAreas.length + 1 := mg.2.2.2.2.1
  have n3 : X.metaAreas.length < w.st.metaAreas.length →
      101 * X.metaAreas.length < X.groups.length + (p.fl.length + 1) := by
    intro h; have := mg.2.2.2.2.2.1 h
    rw [hg, List.length_append, List.length_singleton] at this; exact this
  have hTs : (T b).physMemAvail = (s b).physMemAvail := by
    obtain ⟨wT, hwT⟩ := hT b
    show (T b).os.physMemAvail = (s b).os.physMemAvail; rw [hwT.1.os]
  have hout := c.phys b
  have hs1 : metaShort p.st (slotDepth p.sc) =
      decide (p.st.freeMetaRing.length + p.st.availMetaCount < slotDepth p.sc) := rfl
  have hs2 : metaShort w.st d = decide (w.st.freeMetaRing.length + w.st.availMetaCount < d) := rfl
  rw [hs1, ← hTs] at hout
  rw [hs2]
  rcases Nat.lt_or_ge X.metaAreas.length w.st.metaAreas.length with hn | hn
  · have h3 := n3 hn
    by_cases h1 : p.st.freeMetaRing.length + p.st.availMetaCount < slotDepth p.sc <;>
      by_cases h2 : w.st.freeMetaRing.length + w.st.availMetaCount < d <;>
      simp only [h1, h2, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] at hout ⊢ <;>
      omega
  · by_cases h1 : p.st.freeMetaRing.length + p.st.availMetaCount < slotDepth p.sc <;>
      by_cases h2 : w.st.freeMetaRing.length + w.st.availMetaCount < d <;>
      simp only [h1, h2, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] at hout ⊢ <;>
      omega

/-- The inner call's virtual-address room: alloc_meta mapped a range only when no `meta` slot
was ready, and then the outer room had one more range and alloc_meta carved 101 slots. -/
theorem inner_va {p : MArgs} {s : Bool → State} (c : SC env p s) {X : MallocngState}
    {HW : BitVec 64 → Prop} {M : Bool → Memory} {T : Bool → State} (G : GS env p s X HW M)
    (hT : ∀ b, ∃ w, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) w none (s b).os ∧
      GRM (s b) (aB (s false).sp) p.sc p.req w)
    {w : MOut} {U : Bool → State} (P : PM env p s X T w U) {d : Nat} (hd : d < slotDepth p.sc)
    (hd25 : d ≤ 25) (b : Bool) :
    VaRoom (U b).mem ((if metaShort w.st d then 1 else 0) + 1) p.B := by
  have A := (P.post b).2.2
  have hX : X.freeMetaRing = p.st.freeMetaRing ∧ X.availMetaCount = p.st.availMetaCount := by
    obtain ⟨f, ar, -, rfl⟩ := G.gm
    exact ⟨rfl, rfl⟩
  have hg := A.2.2.2.2.2.2.1.1
  have mg := A.2.2.2.2.1
  have e1 : 101 * X.metaAreas.length = X.groups.length + p.st.freeMetaRing.length +
      p.st.availMetaCount + p.fl.length := by
    have := (G.body b).2.2.2.2.2.2.2.2.2.1; rw [hX.1, hX.2] at this; exact this
  have e2 : 101 * w.st.metaAreas.length = X.groups.length + w.st.freeMetaRing.length +
      w.st.availMetaCount + (p.fl.length + 1) := by
    have := A.2.2.2.1.2.2.2.2.2.2.2.2.2.1
    rw [hg, List.length_append, List.length_singleton] at this; exact this
  have n1 : X.metaAreas.length ≤ w.st.metaAreas.length := mg.2.2.2.1
  have n2 : w.st.metaAreas.length ≤ X.metaAreas.length + 1 := mg.2.2.2.2.1
  have n3 : X.metaAreas.length < w.st.metaAreas.length →
      101 * X.metaAreas.length < X.groups.length + (p.fl.length + 1) := by
    intro h; have := mg.2.2.2.2.2.1 h
    rw [hg, List.length_append, List.length_singleton] at this; exact this
  have hcnt : w.st.freeMetaRing.length + w.st.availMetaCount + 1 =
        p.st.freeMetaRing.length + p.st.availMetaCount ∨
      (p.st.freeMetaRing.length + p.st.availMetaCount = 0 ∧
        w.st.freeMetaRing.length + w.st.availMetaCount = 100) := by
    rcases Nat.lt_or_ge X.metaAreas.length w.st.metaAreas.length with hn | hn
    · have := n3 hn; right; omega
    · left; omega
  have MG : MapGrowth (T b).mem (U b).mem (if metaShort X 1 then 1 else 0) p.B := A.2.2.2.2.2.1
  have hTm : (T b).mem = M b := by obtain ⟨wT, hwT⟩ := hT b; exact hwT.1.mem
  have hva := c.va b
  have hs0 : metaShort X 1 = decide (p.st.freeMetaRing.length + p.st.availMetaCount < 1) := by
    show decide (X.freeMetaRing.length + X.availMetaCount < 1) = _; rw [hX.1, hX.2]
  have hs1 : metaShort p.st (slotDepth p.sc) =
      decide (p.st.freeMetaRing.length + p.st.availMetaCount < slotDepth p.sc) := rfl
  have hs2 : metaShort w.st d = decide (w.st.freeMetaRing.length + w.st.availMetaCount < d) := rfl
  have hle : (if metaShort w.st d then 1 else 0) + 1 + (if metaShort X 1 then 1 else 0) ≤
      (if metaShort p.st (slotDepth p.sc) then 1 else 0) + 1 := by
    rw [hs0, hs1, hs2]
    by_cases h1 : p.st.freeMetaRing.length + p.st.availMetaCount < slotDepth p.sc <;>
      by_cases h2 : w.st.freeMetaRing.length + w.st.availMetaCount < d <;>
      by_cases h0 : p.st.freeMetaRing.length + p.st.availMetaCount < 1 <;>
      simp only [h0, h1, h2, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;>
      omega
  exact ChachaPolyCt.ml2_vaRoomStep _ _ _ _ p.B
    (vr_tr (fun a => by rw [hTm]; exact (G.wr b).perm a) hle hva) MG

end


section
variable {env : HeapEnv} {NI : NIT}

/-- The reserve bound for the inner call, given that alloc_meta keeps `metaAllocShift` when it
carves no `meta_area` page (a fact the published alloc_meta contract does not state). -/
theorem inner_short {p : MArgs} {s : Bool → State} (c : SC env p s) {X : MallocngState}
    {HW : BitVec 64 → Prop} {M : Bool → Memory} {T : Bool → State} (G : GS env p s X HW M)
    {w : MOut} {U : Bool → State} (P : PM env p s X T w U) {d : Nat} (hd : d < slotDepth p.sc)
    (hd25 : d ≤ 25)
    (hsh : X.metaAreas.length = w.st.metaAreas.length → w.st.metaAllocShift ≤ p.st.metaAllocShift)
    (hs : metaShort w.st d = true) : nextReserveBytes w.st ≤ p.B := by
  have A := (P.post false).2.2
  have hX : X.freeMetaRing = p.st.freeMetaRing ∧ X.availMetaCount = p.st.availMetaCount := by
    obtain ⟨f, ar, -, rfl⟩ := G.gm
    exact ⟨rfl, rfl⟩
  have hg := A.2.2.2.2.2.2.1.1
  have mg := A.2.2.2.2.1
  have e1 : 101 * X.metaAreas.length = X.groups.length + p.st.freeMetaRing.length +
      p.st.availMetaCount + p.fl.length := by
    have := (G.body false).2.2.2.2.2.2.2.2.2.1; rw [hX.1, hX.2] at this; exact this
  have e2 : 101 * w.st.metaAreas.length = X.groups.length + w.st.freeMetaRing.length +
      w.st.availMetaCount + (p.fl.length + 1) := by
    have := A.2.2.2.1.2.2.2.2.2.2.2.2.2.1
    rw [hg, List.length_append, List.length_singleton] at this; exact this
  have n1 : X.metaAreas.length ≤ w.st.metaAreas.length := mg.2.2.2.1
  have n2 : w.st.metaAreas.length ≤ X.metaAreas.length + 1 := mg.2.2.2.2.1
  have n3 : X.metaAreas.length < w.st.metaAreas.length →
      101 * X.metaAreas.length < X.groups.length + (p.fl.length + 1) := by
    intro h; have := mg.2.2.2.2.2.1 h
    rw [hg, List.length_append, List.length_singleton] at this; exact this
  have hs' : w.st.freeMetaRing.length + w.st.availMetaCount < d := by
    have : metaShort w.st d = decide (w.st.freeMetaRing.length + w.st.availMetaCount < d) := rfl
    rw [this] at hs; exact of_decide_eq_true hs
  rcases Nat.lt_or_ge X.metaAreas.length w.st.metaAreas.length with hn | hn
  · have := n3 hn; omega
  · have heq : X.metaAreas.length = w.st.metaAreas.length := by omega
    have hR : p.st.freeMetaRing.length + p.st.availMetaCount < slotDepth p.sc := by omega
    have hshort : metaShort p.st (slotDepth p.sc) = true := decide_eq_true hR
    have h1 := c.short hshort
    have h2 := hsh heq
    unfold nextReserveBytes at h1 ⊢
    have : 2 ^ (w.st.metaAllocShift + 1) ≤ 2 ^ (p.st.metaAllocShift + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA12
/-!
# q812 `alloc_slot` (Brief T): the mapped group's `step_seq`, `0x100c200`–`0x100c210`

`add x3, x22, #0x218` (`ctx`); `cmp w1, #0xff; b.eq 0x100c358` (wrap: obligation `GrpMW`);
`add w1, w1, #1; strb w1, [x3, #0x390]` (`seq + 1`), then `0x100c214`: obligation `GrpMS`.
`grpMB_of hS hW : GrpMB`; `grpPre_of_MSW hk hS hW hC : GrpPre`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem bMem_rw (m : Memory) (X : MallocngState) (sc : Nat) (a : BitVec 64) (n : Nat)
    (h : Q772.RwN m a n) : Q772.RwN (bMem m X sc) a n := by
  unfold bMem; split
  · exact Q772.rwN_write8 _ _ h
  · exact h

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA14
/-!
# q812 `alloc_slot` (Brief T): the even small class's paired usage, `0x100c37c`–`0x100c390`

`add w1, w21, #1; add x3, x22, #0x218; add x1, x3, w1, sxtw #3; ldr x1, [x1, #0x1d0]`
(`usage_by_class[sc+1]`), `add x2, x2, x1`, `b 0x100c224` (back to the bouncing / usage test with
`x2 = usage[sc] + usage[sc+1]`): obligation `GrpMAJ`. `grpMA_of hJ : GrpMA`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CF4 (sLd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem bytesAt_w8 {m : Memory} {a x : BitVec 64} {bs : List (BitVec 8)} (v : BitVec 8)
    (h : BytesAt m a bs) (hx : ∀ i, i < bs.length → a + BitVec.ofNat 64 i ≠ x) :
    BytesAt (m.write8 x v) a bs := fun i hi =>
  ⟨Q772.isRw_write8 _ _ _ _ (h i hi).1, by rw [Q772.read8_write8, if_neg (hx i hi)]; exact (h i hi).2⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM2
/-!
# q812 `alloc_slot` (Brief T): the mapped group's set-up, part 2 (`0x100c2c8`–`0x100c348`)

`usage_by_class[sc] += cnt`, `m->avail_mask = (2 << active_idx) - 1`, `m->mem = base`,
`m->freed_mask = (2 << (cnt - 1)) - 1 - avail`, `base->meta = m`, `base->active_idx`,
`m->avail_mask -= 1` (the claim of slot 0), the low half of the flags word (`last_idx`, `freeable`,
`sizeclass`), then `cbz m->next` (taken) to `queue` at `0x100c6f0`.

`segB`: generic in the memory and the registers; `mB` is the memory it leaves.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)
open Q812CF4 (sLd)
open Q812CI (sSt)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-! ## Values -/

/-! ## Facts -/

theorem u64At_w64 {m : Memory} {a v : BitVec 64} (h : Q772.RwN m a 8) : U64At (m.write64 a v) a v := by
  have W := Q772.Wrote.w64 (A := fun _ => True) v (fun _ _ => trivial) h
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨W.isRw (h i hi8), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

/-! ## Instructions -/

/-! ## The run -/

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM4
/-!
# q812 `alloc_slot` (Brief T): the mapped group from `mmap`'s return to `alloc_slot`'s return

`segAC` chains `segA` (`0x100c27c`), `segB` (`0x100c2c8`) and `segC` (`0x100c6f0` to the `ret`), with
every memory hypothesis stated on the memory at `0x100c27c` (the memory `mmap` leaves) and kept through
the stores. `mGF` is the memory at the return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-! ## Keeping bytes through stores -/

theorem tCtx : mallocCtxAddr.toNat = 16847384 := rfl

theorem tUAd (sc : Nat) (hsc : sc < 48) : (uAd sc).toNat = 16847384 + 0x1d0 + 8 * sc := by
  unfold uAd; rw [toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega

theorem tAAd (sc : Nat) (hsc : sc < 48) : (aAd sc).toNat = 16847384 + 0x50 + 8 * sc := by
  unfold aAd; rw [toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega

theorem tC0c : (mallocCtxAddr + 0x0c#64).toNat = 16847384 + 12 := rfl

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM5
/-!
# q812 `alloc_slot` (Brief T): the mapped group from `mmap`'s entry to `alloc_slot`'s return

`mmAC`: the `mmap` wrapper (`Q812CI.mmapRunI`, read-write, private anonymous, placement and budget as
hypotheses), the failure branch dead (`x < 2^48`), then `segAC`. Every memory fact `segAC` needs is
taken on the memory at `mmap`'s entry and carried through the wrapper's stack window (`Win B 0x40`)
and the `mapZero`; the new group's bytes are the fresh zero page; the disjointness of the group from
`meta` and `ctx` comes from the placement (`canMap`: unmapped) against mapped bytes.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem addsub (x y : BitVec 64) : x + y - x = y := by
  rw [BitVec.add_comm]; exact BitVec.add_sub_cancel y x

theorem trR {m U M : Memory} {B x a : BitVec 64} {n : Nat}
    (W1 : Q772.Wrote (Win B 0x40) m U) (W2 : Q772.Wrote (Win B 0x40) (U.mapZero x n) M)
    (hb : IsRw m a) : IsRw M a :=
  W2.isRw ((Q812CI.mo_mapZero U x n).isRw (W1.isRw hb))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM8
/-!
# q812 `alloc_slot` (Brief T): the `seq` wrap, `0x100c358`–`0x100c378`

`ctx.seq = 255`: `add x1, x3, #0x350; add x3, x3, #0x370`, the loop `strb wzr, [x1], #1; cmp x3, x1; b.ne`
zeroing `ctx.unmap_seq[0..32)` (`wLoop`, the size-class-63 `seqLoop` at these addresses with `x3` the
bound), `add x1, x22, #0x218; mov w3, #1; strb w3, [x1, #0x390]` (`ctx.seq = 1`), `b 0x100c214`.

`grpMW_of`: `GrpMW` from `GrpMSW`, the obligation at `0x100c214` with the wrapped memory `mW` and the
registers `KRW` (`KRB`'s, `x1 = ctx`, `x3 = 1`). `GrpMS` cannot serve: its memory is
`bMem … ⟨seq + 1⟩` and its registers `x1 = seq + 1`, `x3 = ctx`; `GrpMSW` is the variant for the wrap.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)
open Q812CI (zz zz_wrote )

section
variable {k : State → State} {env : HeapEnv} {NI : NIT}

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem ctxB_rw {m : Memory} {st : MallocngState} (h : CtxRep m st) {o : Nat} (ho : o < 0x3a0) :
    IsRw m (mallocCtxAddr + BitVec.ofNat 64 o) := by
  have := Q812AM3.ctx_rw h (a := mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 0)
    (Or.inl (Q812AM3.ctx_word o 0 (by omega)))
  simpa using this

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM9
/-!
# q812 `alloc_slot` (Brief T): the frame facts of `MF`

Ten fields of `MF` (`AllocSlot_GM6`) follow from `GrpMH` alone (`SC`: alignment, `StackOk`'s bounds, the
return address; the size table; `m_pub`: the new `meta` is public; the
low equality after alloc_meta: permissions, VM metadata, budget; `bMem` and the `seq` store write
`ctx` bytes only): `MF2` is `MF` without them, `GrpMMem2` the smaller residual,
`mmem_of2 : GrpMMem2 → GrpMMem`, and `grpPre_of_GM2` the packaged `GrpPre`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem mSq_perm (U : Bool → State) (X : MallocngState) (sc : Nat) (b : Bool) (a : BitVec 64) :
    (mSq U X sc b).perm a = (U b).mem.perm a := by
  unfold mSq bMem
  split <;> simp only [Mem.writeSized, Q772.perm_write8]

theorem mSq_vm (U : Bool → State) (X : MallocngState) (sc : Nat) (b : Bool) (a : BitVec 64)
    (hsc : sc < 48) (hb : 7 ≤ sc → IsRw (U b).mem (bAddr sc)) (hs : IsRw (bMem (U b).mem X sc) seqAddr) :
    (mSq U X sc b).vmMeta a = (U b).mem.vmMeta a := by
  unfold mSq
  simp only [Mem.writeSized]
  rw [Q772.vmMeta_write8 _ _ _ _ hs]
  unfold bMem
  split
  · next h =>
    have h7 : 7 ≤ sc := by unfold acct at h; simp at h; omega
    rw [Q772.vmMeta_write8 _ _ _ _ (hb h7)]
  · rfl

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM10
/-!
# q812 `alloc_slot` (Brief T): the `ctx` and `meta` words of `MF2`

Six more fields of `MF2` (`AllocSlot_GM9`) from `GrpMH`: `ctx` mapped (`hCm`), `ctx.mmap_counter`
(`hcn`), `ctx.usage_by_class[sc]` (`hu`), `ctx.active[sc] = 0` (`hac`: the ring is empty, `GS.emp`, and
alloc_meta keeps the rings), all from alloc_meta's `CtxRep` and kept through `bMem` and the `seq` store
(bytes `0x370…`, `0x390`); `meta->prev = meta->next = 0` (`hpv`, `hnx`) from `APost`, kept the same way
(`dMC`). `MF3` is what is left; `GrpMMem3`, `mf_of3`, `grpPre_of_GM3`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem mSq_keep {U : Bool → State} {X : MallocngState} {sc : Nat} {b : Bool} {a : BitVec 64}
    {bs : List (BitVec 8)} (h : BytesAt (U b).mem a bs)
    (hx : sc ≤ 38 → ∀ i, i < bs.length → a + BitVec.ofNat 64 i ≠ bAddr sc)
    (hy : ∀ i, i < bs.length → a + BitVec.ofNat 64 i ≠ seqAddr) : BytesAt (mSq U X sc b) a bs := by
  unfold mSq bMem
  simp only [Mem.writeSized]
  refine bytesAt_w8 _ ?_ hy
  split
  · next hc =>
    have h38 : sc ≤ 38 := by unfold acct at hc; simp at hc; omega
    exact bytesAt_w8 _ h (hx h38)
  · exact h

theorem ne_tn {x y : BitVec 64} (h : x.toNat ≠ y.toNat) : x ≠ y := fun e => h (congrArg BitVec.toNat e)

theorem tBA (sc : Nat) (hsc : sc < 48) : (bAddr sc).toNat = 16847384 + 0x370 + (sc - 7) := by
  unfold bAddr; rw [toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega

theorem tSq : seqAddr.toNat = 16847384 + 0x390 := rfl

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP8
/-!
# q812 `alloc_slot` (Brief T, nested path): the inner parameter and the outer data `NIv`

* `shift_kept`: on the v4 chain, alloc_meta keeps `metaAllocShift` when it carves no page
  (item (i) of `GrpChoose8`): equal `metaAreas` lengths force a ready `meta` slot before the call
  (`MBody`'s count equation), so the v4 conjunct `Ex` applies.
* `NIv`: the outer data across the recursive call — every hypothesis `GrpChoose7` has (the
  `GS` state before alloc_meta, its entry `T`, its result `w`/`U` as a `V4.PM`, the nested-size
  test, the inner entry `V`) and the inner parameter's fields.
* `grpChoose7_v4 : V4.GrpChoose7 env NIv` (no open obligation), `grpMap_v4` (the mapped
  obligation on the old chain gives the v4 one), **`grpPre_nest hk hP : GrpPre k env NIv`** from
  the old `Q812AS.GrpMap k env NIv` alone.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.V4

open Q812L2
open Q812C (TR upd)

section
variable {env : HeapEnv}

/-- alloc_meta keeps `metaAllocShift` when it carves no `meta_area` page. -/
theorem shift_kept {p : MArgs} {s : Bool → State} (c : SC env p s) {X : MallocngState}
    {HW : BitVec 64 → Prop} {M : Bool → Memory} {T : Bool → State} (G : GS env p s X HW M)
    {w : MOut} {U : Bool → State} (P : PM env p s X T w U) :
    X.metaAreas.length = w.st.metaAreas.length → w.st.metaAllocShift ≤ p.st.metaAllocShift := by
  intro heq
  have A := (P.post false).2.2
  have hX : X.freeMetaRing = p.st.freeMetaRing ∧ X.availMetaCount = p.st.availMetaCount ∧
      X.metaAllocShift = p.st.metaAllocShift := by
    obtain ⟨f, ar, -, rfl⟩ := G.gm
    exact ⟨rfl, rfl, rfl⟩
  have hg := A.2.2.2.2.2.2.1.1
  have e1 : 101 * X.metaAreas.length = X.groups.length + p.st.freeMetaRing.length +
      p.st.availMetaCount + p.fl.length := by
    have := (G.body false).2.2.2.2.2.2.2.2.2.1; rw [hX.1, hX.2.1] at this; exact this
  have e2 : 101 * w.st.metaAreas.length = X.groups.length + w.st.freeMetaRing.length +
      w.st.availMetaCount + (p.fl.length + 1) := by
    have := A.2.2.2.1.2.2.2.2.2.2.2.2.2.1
    rw [hg, List.length_append, List.length_singleton] at this; exact this
  have hms : metaShort X 1 = false := by
    have : metaShort X 1 = decide (X.freeMetaRing.length + X.availMetaCount < 1) := rfl
    rw [this, hX.1, hX.2.1]
    apply decide_eq_false
    omega
  rw [(P.ex hms).2, hX.2.2]
  exact Nat.le_refl _

end

end Q812AS.V4
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP9
/-!
# q812 `alloc_slot` (Brief T): the strengthened induction (variant of `AllocSlot_D`)

The published contract is too weak as its own induction hypothesis for the nested group: after
`alloc_slot(j)` returns, the outer call needs ring `sc` still empty (its `queue` must make the new
group the head for `ClaimOk`), no second `meta_area` page carved in the chain, and no group
removed. `SPost` states none of these (`ctx` lies in the footprint `MFp`).

`Ext p w`: rings of classes below `p.sc` unchanged; no `meta_area` page carved when `slotDepth p.sc`
metas were ready; the group list does not shrink. `RegNew p w s₀`: the output's regions were regions
or unmapped at entry. `SPostX = SPost ∧ Ext ∧ RegNew`, `QSX`, `CSX`; the path
obligations `FastKX`, `AvKX`, `GrpPreX`, `NestPostX` (as in `AllocSlot_D` with `QSX`, the inner
call's `Ext` available to `NestPostX`); `nestCallX`, `asBodyX`, `cs_allX` (strong induction on
`slotDepth`) and **`allocSlot_ofX NI hF hA hG hN`**, of the published type (`SPostX` weakened
to `SPost` by `treach_mono`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CI (fa hgOf avOf fmOf)

/-- `QSX` from `finalS`'s data and `Ext`. -/
theorem qsx_of {env : HeapEnv} {p : MArgs} {s S' : Bool → State} (w : MOut)
    (h1 : ∀ b, Arm64Ct.CallStop (s b) (S' b)) (h2 : ImageLoaded (S' false)) (h3 : ImageLoaded (S' true))
    (h4 : Arm64Ct.LowEq (mSecOut p (fun i => i = 0#5) (s false)) (S' false) (S' true))
    (h5 : ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ SPost env p w (s b) (S' b))
    (hx : Ext p w) (hr : ∀ b, RegNew p w (s b)) : QSX env p s S' :=
  ⟨h1, h2, h3, w, h4, fun b => ⟨(h5 b).1, (h5 b).2.1, spostT_of (h5 b).2.2, hx, hr b⟩⟩

section
variable {k : State → State} {env : HeapEnv} {NI : NIT}

theorem nestCallX {p : MArgs} {s : Bool → State} (c : SC env p s)
    (IH : ∀ d, d < slotDepth p.sc → CSX k env d) (hN : NestPostX k env NI) :
    NestContX k env p s NI := by
  intro p' T N hni
  refine Arm64Ct.treach_call (IH (slotDepth p'.sc) N.dep) p' N.pc N.run N.ld (fun b => ?_)
    (fun b => ⟨N.eok b, N.dit b, N.al b, by rw [N.ra b]; simp, N.pre b, Nat.le_refl _⟩) N.low
    (fun b => ?_) (fun w U h1 h2 h3 h4 => hN p s c p' T N hni w U h1 h2 h3
      (fun b => ⟨(h4 b).1, (h4 b).2.1, (h4 b).2.2.1⟩) (h4 false).2.2.2.1 (fun b => (h4 b).2.2.2.2))
  · rintro (⟨-, h, -⟩ | ⟨c', h⟩ | ⟨c', h⟩)
    · rw [N.pc b, N.ra b] at h; exact absurd h (by decide)
    · rw [N.run b] at h; cases h
    · rw [N.run b] at h; cases h
  · intro v hv' hr
    rcases hv' with ((⟨-, -, h1⟩ | ⟨c', h1⟩ | ⟨c', h1⟩) | h | h)
    · right; rw [h1]; exact N.spl b
    · rw [hr] at h1; cases h1
    · rw [hr] at h1; cases h1
    · right; have := N.spl b; omega
    · left; exact h

theorem asBodyX (hF : FastKX k env) (hA : AvKX k env) (hG : GrpPreX k env NI) (hN : NestPostX k env NI)
    {p : MArgs} {s : Bool → State} (c : SC env p s) (IH : ∀ d, d < slotDepth p.sc → CSX k env d) :
    TR k s s (QSX env p s) := by
  have hNC := nestCallX c IH hN
  have hGC : GrpContX k env p s := fun o T hO hT => hG p s c o T hO hT hNC
  exact proRun c (fun h0 ha T hT => hF p s c h0 ha T hT) (fun h0 ha T hT => hA p s c h0 ha hGC T hT)
    (fun h0 T hT => hGC none T h0 (fun b => ⟨_, hT b, gr_aR _ _ _ _ _⟩))

theorem cs_allX (hF : FastKX k env) (hA : AvKX k env) (hG : GrpPreX k env NI) (hN : NestPostX k env NI) :
    ∀ n, CSX k env n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold CSX
    refine Arm64Ct.ctCallOut_of_treach k (fun p s hpc hrun hld hns hpre hlow => ?_)
    have c : SC env p s := sc_of hpc hrun hld
      (fun b => ⟨(hpre b).1, (hpre b).2.1, (hpre b).2.2.1, (hpre b).2.2.2.1, (hpre b).2.2.2.2.1⟩) hlow
    exact asBodyX hF hA hG hN c (fun d hd => ih d (by have := (hpre false).2.2.2.2.2; omega))

end

/-- The (v3-weakened) contract from the four strengthened path obligations. -/
theorem allocSlot_ofX (NI : NIT)
    (hF : ∀ k, Arm64Ct.KernelOk k → ∀ env, FastKX k env)
    (hA : ∀ k, Arm64Ct.KernelOk k → ∀ env, AvKX k env)
    (hG : ∀ k, Arm64Ct.KernelOk k → ∀ env, GrpPreX k env NI)
    (hN : ∀ k, Arm64Ct.KernelOk k → ∀ env, NestPostX k env NI) : ASGoal := by
  intro k hk env
  refine Arm64Ct.ctCallOut_of_treach k (fun p s hpc hrun hld hns hpre hlow => ?_)
  have c : SC env p s := sc_of hpc hrun hld hpre hlow
  exact Arm64Ct.treach_mono (asBodyX (hF k hk env) (hA k hk env) (hG k hk env) (hN k hk env) c
    (fun d _ => cs_allX (hF k hk env) (hA k hk env) (hG k hk env) (hN k hk env) d))
    (fun S' h => by
      obtain ⟨h1, h2, h3, w, h4, h5⟩ := h
      refine ⟨h1, h2, h3, w, h4, fun b => ⟨(h5 b).1, (h5 b).2.1, ?_⟩⟩
      obtain ⟨a1, a2, a3, a4⟩ := (h5 b).2.2.1
      exact ⟨a1, a2, trim_of_sit a3, a4⟩)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC1
/-!
# q812 `alloc_slot` (Brief T, integration): the `try_avail` claim tails for `QSX`

`finalSX`/`finalSEX` (`QSX` from `finalS`/`finalSE`'s data, `Ext` and `RegNew`), copies `finSX`, `finSEX`
of `finS` (F) / `finSE` (N) ending in `QSX`, **`fastKX : FastKX k env`** (copy of `fastK`, `w.st = p.st`),
`claimTailX`, `claimTailEX` (copies of `claimTail` (H), `claimTailE` (N) given `ExtS p X`; `RegNew` from
`AvS.reg`). Proofs are the originals' but for the final step.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa clM MX hgOf avOf fmOf hgOf_some head_grp ahm_eq avail_facts mextra_ex mrep_av
  claim_eq mbody_cl clS lsb_ctz anl_vm AvB avB_in avb_of u32At_w32 si_init mrep_congr libc3_img ML)

section
variable {k : State → State} {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem finalSX (c : SC env p s) {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState} (w : MOut)
    (hx : Ext p w) (hrn : ∀ b, RegNew p w (s b))
    (hT : ∀ b, Q812L2.SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (O b))
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → r b j = (s b).regs.read j)
    (hr0 : r false 0#5 = r true 0#5)
    (himg : ∀ b a, InImage a → (M b).perm a = (s b).mem.perm a ∧
      (M b).vmMeta a = (s b).mem.vmMeta a ∧ (¬ HeapStatic a → (M b).read8 a = (s b).mem.read8 a))
    (hfz : ∀ b a, ¬ InImage a → ¬ Ag (s b).mem (M b) a → ∀ q, (s b).mem.perm a = some q →
      q.frozen = false)
    (hpe : ∀ a, (M false).perm a = (M true).perm a)
    (hve : ∀ a, (M false).vmMeta a = (M true).vmMeta a)
    (hML : ∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a →
      (M false).read8 a = (M true).read8 a)
    (hos : Arm64Ct.OsLowEq (O false) (O true))
    (hpost : ∀ b, SPost env p w (s b) (T b)) :
    QSX env p s T := by
  obtain ⟨q1, q2, q3, _w, q4, q5⟩ := finalS c w hT hr hr0 himg hfz hpe hve hML hos hpost
  exact qsx_of w q1 q2 q3 q4 (fun b => ⟨(q5 b).1, (q5 b).2.1, hpost b⟩) hx hrn

/-- `QSX` at the return of a path that wrote the frame and the bytes `HW`, with no system call. -/
theorem finSX (c : SC env p s) {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} (w : MOut) (hx : Ext p w) (hrn : ∀ b, RegNew p w (s b)) (HW : BitVec 64 → Prop)
    (hT : ∀ b, SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (s b).os)
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → r b j = (s b).regs.read j)
    (hr0 : ∀ b, r b 0#5 = BitVec.ofNat 64 w.idx)
    (hwr : ∀ b, Q772.Wrote (fun a => FA (aB (s false).sp) a ∨ HW a) (s b).mem (M b))
    (hHWrw : ∀ b a, HW a → IsRw (s b).mem a)
    (hHWimg : ∀ a, HW a → InImage a → HeapStatic a)
    (hHWfp : ∀ a, HW a → (InMRegion p.st p.rs a ∧ ¬ InLive p.L a ∧ ¬ InFlight p.fl a) ∨
      HeapStatic a)
    (hML : ∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a →
      (M false).read8 a = (M true).read8 a)
    (hrest : ∀ b, Mng.StateInv w.st ∧ AvailNotLazy (T b) w.st ∧
      MBody env p.L (claimSlot w.st w.gPos w.idx) w.rs p.fl (T b) ∧
      MGrow p.st w.st p.rs w.rs p.fl (s b) (T b) ∧ ClaimOk p.sc p.req w.st w.gPos w.idx (T b)) :
    QSX env p s T := by
  have hWimg : ∀ a, FA (aB (s false).sp) a → ¬ InImage a := fun a h => (c.faOth false h).2
  have hpv : ∀ b a, (T b).mem.perm a = (s b).mem.perm a ∧ (T b).mem.vmMeta a = (s b).mem.vmMeta a :=
    fun b a => by rw [(hT b).mem]; exact ⟨(hwr b).perm a, (hwr b).vm a⟩
  refine finalSX c w hx hrn hT hr ((hr0 false).trans (hr0 true).symm)
    (fun b a ha => ⟨(hwr b).perm a, (hwr b).vm a, fun hs => (hwr b).rd a (by
      rintro (h | h)
      · exact hWimg a h ha
      · exact hs (hHWimg a h ha))⟩)
    (fun b a ha hn q hq => ?_) (fun a => ?_) (fun a => ?_) hML c.os (fun b => ?_)
  · by_cases hw : FA (aB (s false).sp) a ∨ HW a
    · rcases hw with h | h
      · exact Q812AM3.rw_frozen (c.faRw b h) hq
      · exact Q812AM3.rw_frozen (hHWrw b a h) hq
    · exact absurd ⟨(hwr b).perm a, (hwr b).vm a, (hwr b).rd a hw⟩ hn
  · rw [(hwr false).perm, (hwr true).perm]; exact c.low.2.2.2.2.1 a
  · rw [(hwr false).vm, (hwr true).vm]; exact c.low.2.2.2.2.2.1 a
  have h := hT b
  have hx0 : (T b).regs.read 0 = BitVec.ofNat 64 w.idx := (h.regs 0).trans (hr0 b)
  obtain ⟨hsi', hanl', hb', hg', hcl'⟩ := hrest b
  refine ⟨⟨⟨h.status, h.pc, h.sp, fun i h1 h2 => (h.regs i).trans (hr b i h1), fun i _ _ => by
      rw [h.vregs]⟩, fun a ha => ?_, fun a _ => hpv b a, by rw [h.os], by rw [h.os], by rw [h.os],
      by rw [h.os], by rw [h.os], by rw [h.os], by rw [h.os]⟩, hx0, hsi', hanl', hb', hg', hcl'⟩
  refine ⟨(hpv b a).1, (hpv b a).2, ?_⟩
  rw [h.mem]
  refine (hwr b).rd a ?_
  rintro (hw | hw)
  · exact ha (Or.inr (Or.inr (Or.inr (Or.inl (c.faStk b hw)))))
  · rcases hHWfp a hw with h1 | h1
    · exact ha (Or.inl h1)
    · exact ha (Or.inr (Or.inl h1))


end

section
variable {k : State → State} {env : HeapEnv}


theorem fastKX : FastKX k env := by
  intro p s c hAH hAV T hT
  generalize hBd : aB (s false).sp = B at hT
  have hBn : B.toNat = (s false).sp.toNat - 0x60 := by rw [← hBd]; exact c.aBn
  have h96 := c.sp96
  have hFA : ∀ b a, FA B a → env.others a ∧ ¬ InImage a := fun b a h => c.faOth b (hBd ▸ h)
  have hW : ∀ b, Q772.Wrote (FA B) (s b).mem (aM (s b) B) := fun b =>
    aM_wrote (fun c' hc => c.faRw b (hBd ▸ ⟨c', hc, rfl⟩))
  -- the head group
  obtain ⟨g, hg, hhg, hMT⟩ := hgOf_some hAH
  have hhead := hgOf_head hhg
  obtain ⟨gPos, hgp⟩ := List.mem_iff_getElem?.1 hg
  have hAVg : avOf p.st p.sc = g.availMask := by unfold avOf; rw [hhg]
  have hgsc : g.sc = p.sc := by
    obtain ⟨g', hg', hh', hsc'⟩ := head_grp c.si c.sc48 hAH
    rw [hhead] at hh'
    have : g = g' := _root_.Q812Fr2.nodup_map_inj (si_ids c.si) hg hg' (Option.some.inj hh')
    rw [this]; exact hsc'
  have hne : g.availMask ≠ 0#32 := hAVg ▸ hAV
  obtain ⟨hrep0, hsep0, habs0, -⟩ := c.mb false
  have hmeta : ∀ a, AvB g.metaAddr a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := by
    intro a ha
    have hm := avB_in c.si hg ha
    have := hsep0.1 a (Or.inr (Or.inl hm))
    exact ⟨this.2.2.1, this.2.2.2, meta_noLive c.si hsep0 habs0 hm⟩
  have hgr0 : ∀ b, GroupRep (s b).mem g := fun b => (c.mb b).1.2.2.2.1 g hg
  have havs : ∀ b, U32At (s b).mem (g.metaAddr + 0x18#64) g.availMask := fun b => (hgr0 b).2.2.2.1
  have hav : ∀ b, U32At (aM (s b) B) (g.metaAddr + 0x18#64) g.availMask := fun b =>
    Q812AM3.bytesAt_wrote (hW b) (fun i hi hf => (hmeta _ (avb_of (by simpa [leBytes32] using hi))).1
      (hFA b _ hf).1) (havs b)
  have hrw4 : ∀ b, Q772.RwN (aM (s b) B) (g.metaAddr + 0x18#64) 4 := fun b i hi =>
    (hav b i (by simp [leBytes32]; exact hi)).1
  have WA : ∀ b, Q772.Wrote (AvB g.metaAddr) (aM (s b) B) (clM (aM (s b) B) g.metaAddr g.availMask) :=
    fun b => Q772.Wrote.w32 _ (fun i hi => avb_of hi) (hrw4 b)
  have WT : ∀ b, Q772.Wrote (fun a => FA B a ∨ AvB g.metaAddr a) (s b).mem
      (clM (aM (s b) B) g.metaAddr g.availMask) := fun b =>
    ((hW b).mono (fun a h => Or.inl h)).trans ((WA b).mono (fun a h => Or.inr h))
  have hnotA : ∀ a, (FA B a ∨ AvB g.metaAddr a) → ¬ InImage a := by
    rintro a (h | h)
    · exact (hFA false a h).2
    · exact (hmeta a h).2.1
  have hsl : ∀ b, ImageLoaded { s b with mem := clM (aM (s b) B) g.metaAddr g.availMask } := fun b =>
    Q812W2.imageLoaded_of (c.ld b) (WT b) (fun x hx => ⟨by
      rcases hx with h | ⟨j, hj, rfl⟩
      · exact c.faRw b (hBd ▸ h)
      · have := (havs b j (by simp [leBytes32]; exact hj)).1
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this, hnotA x hx⟩)
  have hfrd : ∀ b i, i < 12 → (clM (aM (s b) B) g.metaAddr g.availMask).read64 (fa B i) =
      (aM (s b) B).read64 (fa B i) := fun b i hi =>
    Q772.read64_congr (P := FA B)
      (fun a ha => (WA b).rd a (fun hA => (hmeta a hA).1 (hFA b a ha).1)) (fa B i)
      (fun j hj => fa_inSetA B i hi j hj)
  obtain ⟨e0, e1, -, -, e4, e5, e6, e7, e8, e9, -, -⟩ := fa_eqsA B
  have hFAr : ∀ b a, FA B a → IsRw (s b).mem a := fun b a h => c.faRw b (by rw [hBd]; exact h)
  have hBsp : ∀ b, B + 0x60#64 = (s b).sp := fun b => by
    rw [c.sp b, ← hBd]; exact aB_add _
  refine claimRun (k := k) (s := s) (Q := QSX env p s) (E := s) (S := T) (B := B)
    (m := fun b => aM (s b) B) (O := fun b => (s b).os)
    (v := fun b => upd (aR (s b) B p.sc p.req g.metaAddr) 0#5 (BitVec.setWidth 64 g.availMask))
    (MT := g.metaAddr) (AV := g.availMask)
    (fun b => by have := hT b; rw [hMT, hAVg] at this; exact this) (fun b => by rw [c.sp b]; omega)
    (by have := c.al false; omega) (fun b => by rw [hBsp b]; exact Nat.le_refl _)
    (fun b => c.ra_ne' b (by decide) (by decide))
    (fun b => by simp [upd]) (fun b => by simp [upd, aR]) hne hav
    (fun b => Q812C.roData_of_loaded (hsl b)) (fun b => Q772.code_of_loaded (hsl b))
    (fun b o ho i hi => (WT b).isRw (hFAr b _ ⟨o + i, by omega, by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩)) (fun T' hT' => ?_)
  obtain ⟨r, hr⟩ := Q812CI.exW hT'
  have hpc : ∀ b, (clM (aM (s b) B) g.metaAddr g.availMask).read64 (B + 8#64) = (s b).regs.read 30 :=
    fun b => by rw [e1, hfrd b 1 (by decide)]; exact (aM_rd (s b) B).2.1
  have hTs : ∀ b, SV (s b) (T' b) ((s b).regs.read 30) (s b).sp
      (clM (aM (s b) B) g.metaAddr g.availMask) (r b) none (s b).os :=
    fun b => (hr b).1.cast (hpc b) (hBsp b) rfl (fun _ => rfl)
  refine Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨(hTs b).status, (hTs b).pc, (hTs b).sp⟩)) ?_
  obtain ⟨hlsbE, hbit, hc32⟩ := lsb_ctz hne
  obtain ⟨hstrS, hntrim, hfreeF⟩ := avail_facts c.si hg (by rw [hgsc]; exact c.sc48) hne
  have hinit := si_init c.si hg
  have hcl := claim_eq (idx := ctz32Pure g.availMask) hgp (si_ids c.si)
  have hTm : ∀ b, (T' b).mem = clM (aM (s b) B) g.metaAddr g.availMask := fun b => (hTs b).mem
  have hTo : ∀ b, (T' b).os = (s b).os := fun b => (hTs b).os
  have hfl : FlightOk p.st p.fl := (c.mb false).2.2.2.2.2.2.2.2.2.2.1
  have lm := c.low.2.2.2.2.2.2.1
  refine finSX c ⟨p.st, p.rs, gPos, ctz32Pure g.availMask⟩ ⟨fun _ _ => rfl, fun _ => rfl, Nat.le_refl _⟩
    (fun b a h => Or.inl h) (AvB g.metaAddr) hTs
    (fun b j hj => ?_) (fun b => (hr b).2.1) (fun b => by rw [hBd]; exact WT b)
    (fun b a ha => ?_) (fun a ha hi => absurd hi (hmeta a ha).2.1) (fun a ha => ?_) ?_ (fun b => ?_)
  · obtain ⟨-, -, h21, h22, h23, h24, h25, h26, h29, h30, hlo⟩ := hr b
    rcases j_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hlo _ (Or.inl rfl)]; simp [upd, aR]
    · rw [hlo _ (Or.inr (Or.inl rfl))]; simp [upd, aR]
    · rw [h21, e4, hfrd b 4 (by decide)]; exact (aM_rd (s b) B).2.2.1
    · rw [h22, e5, hfrd b 5 (by decide)]; exact (aM_rd (s b) B).2.2.2.1
    · rw [h23, e6, hfrd b 6 (by decide)]; exact (aM_rd (s b) B).2.2.2.2.1
    · rw [h24, e7, hfrd b 7 (by decide)]; exact (aM_rd (s b) B).2.2.2.2.2.1
    · rw [h25, e8, hfrd b 8 (by decide)]; exact (aM_rd (s b) B).2.2.2.2.2.2.1
    · rw [h26, e9, hfrd b 9 (by decide)]; exact (aM_rd (s b) B).2.2.2.2.2.2.2
    · rw [hlo _ (Or.inr (Or.inr (Or.inl rfl)))]; simp [upd, aR]
    · rw [hlo _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; simp [upd, aR]
    · rw [h29]
      exact ((congrArg (Mem.read64 (clM (aM (s b) B) g.metaAddr g.availMask)) e0).trans
        (hfrd b 0 (by decide))).trans (aM_rd (s b) B).1
    · rw [h30]; exact hpc b
    · rw [hlo _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]; simp [upd, aR]
  · obtain ⟨j, hj, rfl⟩ := ha
    have := (havs b j (by simp [leBytes32]; exact hj)).1
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  · have hnf : ¬ InFlight p.fl a := by
      obtain ⟨j, hj, rfl⟩ := ha
      exact Q812NF.meta_noFlight c.si hg (fun m hm => ⟨(hfl.2 m hm).1, (hfl.2 m hm).2.2⟩) (by omega)
    exact Or.inl ⟨Or.inr (Or.inl (avB_in c.si hg ha)), (hmeta a ha).2.2, hnf⟩
  · intro a ha
    exact ((aM_ML (A := (mSecOut p (fun i => i = 0#5) (s false)).mem)
      (fun a ha => lm a (fun h => ha (Or.inl h)))
      (fun a hf => Or.inr (c.faStk false (by rw [hBd]; exact hf)))).w32 _ _) a ha
  refine ⟨c.si, anl_vm (fun a => by rw [hTm b]; exact (WT b).vm a) rfl rfl (c.anl b), ?_, ?_, ?_⟩
  · have hHF : HeapFrame env p.L (s b) { s b with mem := aM (s b) B } :=
      ⟨fun a => ⟨(hW b).perm a, (hW b).vm a⟩,
        fun a hl ho _ => (hW b).rd a (fun hf => ho (hFA b a hf).1), rfl, rfl, rfl, rfl⟩
    have hrep1 : MRep { s b with mem := aM (s b) B } p.st := (mbody_frame c.si (c.mb b) hHF).1
    have hr2 := mrep_av (s := { s b with mem := aM (s b) B })
      (m' := clM (aM (s b) B) g.metaAddr g.availMask)
      (idx := ctz32Pure g.availMask) c.si hsep0 hgp hrep1
      (fun a => ⟨(WA b).perm a, (WA b).vm a⟩) (fun a ha => (WA b).rd a ha)
      (u32At_w32 _ (hrw4 b))
    rw [hcl] at hr2 ⊢
    exact mbody_avF (c.mb b) hinit (fun a => by rw [hTm b]; exact ⟨(WT b).perm a, (WT b).vm a⟩)
      (fun a ha => by rw [hTm b]; exact (WT b).rd a (fun h => hnotA a h ha))
      (mrep_congr hr2 (hTm b) (hTo b))
  · exact ⟨by
        show (T' b).os.physMemAvail + mPhys p.st = (s b).os.physMemAvail + mPhys p.st
        rw [hTo b],
      fun a ha => Or.inl (by rw [hTm b, (WT b).perm] at ha; exact ha), fun a h => h, Nat.le_refl _,
      Nat.le_succ _, fun h => absurd h (Nat.lt_irrefl _), hinit, rfl⟩
  · refine ⟨g, hgp, hgsc, hhead, hfreeF _ hbit, hbit, ?_, mextra_ex c.mx c.net _,
      fun ht => absurd ht hntrim⟩
    have := c.fit
    rw [← hgsc] at this
    omega


end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP22
/-!
# q812 `alloc_slot` (Brief T): the nested group's pure insertion, part 1 (`GroupWf`)

The outer call commits slot `idx` of the parent group `g` (returned by the recursive call: free,
`avail_mask` bit set) to `.nestedGroup` of the new child group (`Q812CI.cmG`: bit cleared, slot
set) and appends the child group `niC` (its `meta` `cm`, the slot's block at offset `off` as its
memory, `lastIdx + 1` free slots, all available) onto the empty ring `sc`: `niS`.
Upstream: `Pure.insertNestedGroup_inv` (`AllocSlotNewPure.lean`), there for `idx = ctz avail`.

`NL`: the hypotheses (as `Q812CI.CL` for the user commit). Here: `GroupWf` of every group of `niS`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS

open Q812CI (cmG cmG_self cmG_ne cmG_id cmG_sc cmG_mp cmG_nd cmG_addr cmG_li cmG_ai cmG_ps cmG_nb cmG_meta
  cmG_fm cmG_pm cmG_nm cmG_stride cmG_slotAddr cmG_len getLsbD_clr clr_toNat_le le_of_getLsbD map_cm)

theorem scs_lt : ∀ sc, sc < 48 → sizeClassStride sc < 2 ^ 31 := by decide

theorem full_getLsbD (l i : Nat) (hl : l < 32) :
    (BitVec.ofNat 32 (2 ^ (l + 1) - 1)).getLsbD i = decide (i ≤ l ∧ i < 32) := by
  rw [BitVec.getLsbD_ofNat]
  have : 2 ^ (l + 1) - 1 = 2 ^ (l + 1) - 1 := rfl
  rw [Nat.testBit_two_pow_sub_one]
  by_cases h : i < 32 <;> by_cases h2 : i ≤ l <;> simp [h, h2] <;> omega

theorem full_toNat (l : Nat) (hl : l < 32) : (BitVec.ofNat 32 (2 ^ (l + 1) - 1)).toNat = 2 ^ (l + 1) - 1 := by
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : 2 ^ (l + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
  have : 0 < 2 ^ (l + 1) := Nat.two_pow_pos _
  omega

section
variable {st : MallocngState} {g : GroupDesc} {idx off preq sc lastIdx : Nat} {cm : BitVec 64}

theorem NL.eq (N : NL st g idx off preq sc lastIdx cm) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId = g.groupId) : x = g :=
  _root_.Q812Fr2.nodup_map_inj (si_ids N.hsi) hx N.hg h

theorem NL.wf (N : NL st g idx off preq sc lastIdx cm) : GroupWf st g := si_wf N.hsi g N.hg

theorem NL.idx32 (N : NL st g idx off preq sc lastIdx cm) : idx < 32 := by
  have F := gfacts N.wf
  have := F.len; have := N.hidx
  obtain ⟨_, _, _, _, _, h, _⟩ := N.wf
  omega

theorem NL.freed (N : NL st g idx off preq sc lastIdx cm) : g.freedMask.getLsbD idx = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h18, _⟩ := N.wf
  have := congrArg (fun x : BitVec 32 => x.getLsbD idx) h18
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, N.hbit, Bool.true_and] at this
  exact this

theorem NL.act (N : NL st g idx off preq sc lastIdx cm) : idx ≤ g.activeIdx := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, _⟩ := N.wf
  have h1 := le_of_getLsbD N.hbit
  have h2 : 2 ^ idx < 2 ^ (g.activeIdx + 1) := Nat.lt_of_le_of_lt h1 h19
  have := (Nat.pow_lt_pow_iff_right (by omega)).1 h2
  omega

theorem NL.ne_zero (N : NL st g idx off preq sc lastIdx cm) : g.availMask ≠ 0#32 := by
  intro h; have := N.hbit; rw [h] at this; simp at this

theorem NL.lt_next (N : NL st g idx off preq sc lastIdx cm) {x : GroupDesc} (hx : x ∈ st.groups) :
    x.groupId < st.nextGroupId := (si_wf N.hsi x hx).1

theorem NL.ne_next (N : NL st g idx off preq sc lastIdx cm) {x : GroupDesc} (hx : x ∈ st.groups) :
    x.groupId ≠ st.nextGroupId := Nat.ne_of_lt (N.lt_next hx)

theorem mem_ni {y : GroupDesc}
    (hy : y ∈ (niS st g idx off preq sc lastIdx cm).groups) :
    (∃ x ∈ st.groups, cmG g.groupId idx (niSl st preq off) x = y) ∨
      y = niC st g idx off preq sc lastIdx cm := by
  unfold niS at hy
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hy
  exact hy

theorem ni_mem {x : GroupDesc} (hx : x ∈ st.groups) :
    cmG g.groupId idx (niSl st preq off) x ∈ (niS st g idx off preq sc lastIdx cm).groups := by
  unfold niS; exact List.mem_append_left _ (List.mem_map_of_mem hx)

theorem niC_mem : niC st g idx off preq sc lastIdx cm ∈ (niS st g idx off preq sc lastIdx cm).groups := by
  unfold niS; exact List.mem_append_right _ (List.mem_singleton_self _)

theorem niC_stride (hsc : sc < 48) : (niC st g idx off preq sc lastIdx cm).stride = sizeClassStride sc := by
  unfold GroupDesc.stride groupStride niC
  simp [hsc]

/-- The slot facts transfer to the new state. -/
theorem sc_ni (N : NL st g idx off preq sc lastIdx cm) {x : GroupDesc} {j : Nat}
    {b : Bool} {sl : SlotStatus} (h : Q812Rq.SC st x j b sl) :
    Q812Rq.SC (niS st g idx off preq sc lastIdx cm) (cmG g.groupId idx (niSl st preq off) x) j b sl := by
  unfold Q812Rq.SC at h ⊢
  split at h
  · exact h
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
    exact ⟨a1, a2, a3, by rw [cmG_stride]; exact a4, by rw [cmG_sc]; exact a5, by rw [cmG_sc, _root_.Q812CI.cmG_mp]; exact a6⟩
  · obtain ⟨a1, a2, a3, a4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := h
    exact ⟨a1, by rw [cmG_sc]; exact a2, a3, by rw [cmG_stride]; exact a4, _, ni_mem hcg,
      by rw [_root_.Q812CI.cmG_id]; exact c1, by rw [cmG_sc, cmG_sc]; exact c2, by rw [_root_.Q812CI.cmG_mp]; exact c3,
      by rw [cmG_ps, _root_.Q812CI.cmG_id]; exact c4, by rw [cmG_nd, cmG_nd]; exact c5,
      by rw [_root_.Q812CI.cmG_addr, cmG_slotAddr]; exact c6, by rw [cmG_nb]; exact c7⟩

/-- The unique-bump conjunct over the new groups. -/
theorem bump_ni (N : NL st g idx off preq sc lastIdx cm) {x : GroupDesc} (hx : x ∈ st.groups)
    (h1 : x.sc < 48) (h2 : x.activeIdx < x.lastIdx) :
    ∀ g2 ∈ (niS st g idx off preq sc lastIdx cm).groups, g2.sc = x.sc → g2.activeIdx < g2.lastIdx →
      g2.groupId = x.groupId := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c23, _⟩ := si_wf N.hsi x hx
  intro g2 hg2 h3 h4
  rcases mem_ni hg2 with ⟨y, hy, rfl⟩ | rfl
  · rw [cmG_sc] at h3; rw [cmG_ai, cmG_li] at h4; rw [_root_.Q812CI.cmG_id]
    exact c23 h1 h2 y hy h3 h4
  · simp [niC] at h4

theorem gwf_ni (N : NL st g idx off preq sc lastIdx cm) {x : GroupDesc} (hx : x ∈ st.groups) :
    GroupWf (niS st g idx off preq sc lastIdx cm) (cmG g.groupId idx (niSl st preq off) x) := by
  have hwf := si_wf N.hsi x hx
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24⟩ := hwf
  have c1' : x.groupId < (niS st g idx off preq sc lastIdx cm).nextGroupId := by
    show x.groupId < st.nextGroupId + 1; omega
  by_cases hxg : x.groupId = g.groupId
  · have e := N.eq hx hxg
    subst e
    have hi32 := N.idx32
    have hgt : ∀ j, (x.availMask &&& ~~~(1#32 <<< idx)).getLsbD j =
        (x.availMask.getLsbD j && !(decide (j = idx))) := fun j => getLsbD_clr _ _ _ hi32
    have hle := clr_toNat_le x.availMask (~~~(1#32 <<< idx))
    rw [cmG_self]
    refine ⟨c1', c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, ?_, c15, c16,
      by simp only [List.length_set]; exact c17, ?_, by simp only; omega, by simp only; omega, c21, c22,
      ?_, ?_⟩
    · intro hs _; exact c14 hs (Or.inl N.ne_zero)
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      have := congrArg (fun y : BitVec 32 => y.getLsbD j) c18
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this ⊢
      revert this
      cases x.availMask.getLsbD j <;> cases x.freedMask.getLsbD j <;> simp
    · intro h1 h2
      have := bump_ni N hx h1 h2
      intro g2 hg2 h3 h4; exact this g2 hg2 h3 h4
    · intro j hj
      have hj' : j < x.slots.length := by simpa using hj
      show Q812Rq.SC _ _ j _ _
      by_cases hji : j = idx
      · subst hji
        simp only [List.getElem_set_self]
        have hb : ((x.availMask &&& ~~~(1#32 <<< j)) ||| x.freedMask).getLsbD j = false := by
          rw [BitVec.getLsbD_or, hgt, N.freed]; simp
        have ha : decide (x.activeIdx < j) = false := by have := N.act; simp; omega
        unfold Q812Rq.SC niSl
        refine ⟨by rw [hb, ha]; rfl, N.hpsc, N.hoff, N.hfit, niC st x j off preq sc lastIdx cm,
          niC_mem, rfl, N.hsc, rfl, rfl, rfl, rfl, rfl⟩
      · rw [List.getElem_set_ne (by omega)]
        have h0 := Q812Rq.sc_of (si_wf N.hsi x hx) j hj'
        have hb : ((x.availMask &&& ~~~(1#32 <<< idx)) ||| x.freedMask).getLsbD j =
            (x.availMask ||| x.freedMask).getLsbD j := by
          rw [BitVec.getLsbD_or, BitVec.getLsbD_or, hgt]; simp [hji]
        rw [hb]
        have := sc_ni N h0
        unfold Q812Rq.SC at this ⊢
        rw [cmG_self] at this
        exact this
  · rw [cmG_ne hxg]
    refine ⟨c1', c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, fun h1 h2 => bump_ni N hx h1 h2, ?_⟩
    intro j hj
    show Q812Rq.SC _ _ j _ _
    have h0 := Q812Rq.sc_of (si_wf N.hsi x hx) j hj
    have := sc_ni N h0
    rw [cmG_ne hxg] at this
    exact this

theorem gwf_niC (N : NL st g idx off preq sc lastIdx cm) :
    GroupWf (niS st g idx off preq sc lastIdx cm) (niC st g idx off preq sc lastIdx cm) := by
  have hsc48 : sc < 48 := by have := N.hsc; have := N.hpsc; omega
  have hst := niC_stride (st := st) (g := g) (idx := idx) (off := off) (preq := preq) (lastIdx := lastIdx)
    (cm := cm) hsc48
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c16, _⟩ := N.wf
  have hl := N.hlast
  refine ⟨?_, N.hcm0, ?_, N.hnz, N.hal, hl, Nat.le_refl _, rfl, Or.inl hsc48, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show st.nextGroupId < st.nextGroupId + 1; omega
  · exact N.hcmc
  · intro h; simp [niC, MMAP_SC] at h; omega
  · constructor
    · intro h; simp [niC] at h
    · intro h; simp [niC] at h
  · intro h; simp [niC] at h
  · intro _; rw [hst]; exact ⟨N.hsmall, N.hcfit, N.hva⟩
  · intro _ _; rw [hst]; exact Nat.le_refl _
  · left; rw [hst]; exact N.hsmall
  · have := c16.1 N.hpsc; have := N.hsc
    exact ⟨fun _ => by simp only [niC]; omega, by simp only [niC]; omega⟩
  · simp [niC]
  · simp [niC]
  · show (BitVec.ofNat 32 (2 ^ (lastIdx + 1) - 1)).toNat < 2 ^ (lastIdx + 1)
    rw [full_toNat _ hl]; have := Nat.two_pow_pos (lastIdx + 1); omega
  · show (BitVec.ofNat 32 (2 ^ (lastIdx + 1) - 1)).toNat < 2 ^ (lastIdx + 1)
    rw [full_toNat _ hl]; have := Nat.two_pow_pos (lastIdx + 1); omega
  · show (0#32).toNat < 2 ^ (lastIdx + 1); simp; exact Nat.two_pow_pos _
  · intro i h1 h2; simp only [niC] at h1 h2; omega
  · intro _ h; simp only [niC] at h; omega
  · intro j hj
    have hj' : j ≤ lastIdx := by simp [niC] at hj; omega
    show Q812Rq.SC _ _ j _ _
    have e : (niC st g idx off preq sc lastIdx cm).slots[j] = SlotStatus.free none := by simp [niC]
    rw [e]
    unfold Q812Rq.SC
    simp only [niC, BitVec.or_zero, full_getLsbD _ _ hl]
    simp [hj']; omega

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP23
/-!
# q812 `alloc_slot` (Brief T): the nested group's pure insertion, part 2 (`StateInv`)

`stateInv_ni : NL st g idx off preq sc lastIdx cm → StateInv (niS st g idx off preq sc lastIdx cm)`,
and the rings below `sc` are unchanged (`ring_ni_lt`): the `Ext` conjunct the nested path owes.
Template: `Q812CI.stateInv_cm` (the user commit) plus upstream's `insertNestedGroup_inv`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS

open Q812CI (cmG cmG_self cmG_ne cmG_id cmG_sc cmG_mp cmG_nd cmG_addr cmG_li cmG_ai cmG_ps cmG_nb cmG_meta
  cmG_fm cmG_pm cmG_nm cmG_stride cmG_slotAddr cmG_len map_cm flatMap_map_congr' filterMap_set_none)

section
variable {st : MallocngState} {g : GroupDesc} {idx off preq sc lastIdx : Nat} {cm : BitVec 64}

/-- The slots of a committed group. -/
theorem NL.get (N : NL st g idx off preq sc lastIdx cm) {sl : SlotStatus} {x : GroupDesc}
    (hx : x ∈ st.groups) (j : Nat) (hj : j < (cmG g.groupId idx sl x).slots.length) :
    ((cmG g.groupId idx sl x).slots[j] = x.slots[j]'(by rw [cmG_len] at hj; exact hj) ∧
        ¬ (x = g ∧ j = idx)) ∨
      (x = g ∧ j = idx ∧ (cmG g.groupId idx sl x).slots[j] = sl) := by
  by_cases h : x.groupId = g.groupId
  · have e := N.eq hx h
    subst e
    have hj' : j < x.slots.length := by rw [cmG_len] at hj; exact hj
    by_cases hji : j = idx
    · subst hji
      right
      refine ⟨rfl, rfl, ?_⟩
      simp only [cmG_self, List.getElem_set_self]
    · left
      refine ⟨?_, fun ⟨_, h2⟩ => hji h2⟩
      simp only [cmG_self]
      rw [List.getElem_set_ne (by omega)]
  · left
    refine ⟨by simp only [cmG_ne h], fun ⟨h1, _⟩ => h (by rw [h1])⟩

theorem ids_ni :
    (niS st g idx off preq sc lastIdx cm).groups.map GroupDesc.groupId =
      st.groups.map GroupDesc.groupId ++ [st.nextGroupId] := by
  show (st.groups.map (cmG g.groupId idx (niSl st preq off)) ++ [niC st g idx off preq sc lastIdx cm]).map
    GroupDesc.groupId = _
  rw [List.map_append, map_cm _ (fun x => _root_.Q812CI.cmG_id _ _ _ x)]; rfl

theorem metas_ni :
    (niS st g idx off preq sc lastIdx cm).groups.map GroupDesc.metaAddr =
      st.groups.map GroupDesc.metaAddr ++ [cm] := by
  show (st.groups.map (cmG g.groupId idx (niSl st preq off)) ++ [niC st g idx off preq sc lastIdx cm]).map
    GroupDesc.metaAddr = _
  rw [List.map_append, map_cm _ (fun x => _root_.Q812CI.cmG_meta _ _ _ x)]; rfl

/-- `find?` by an old id. -/
theorem find_ni (N : NL st g idx off preq sc lastIdx cm) (i : Nat) (hi : i ≠ st.nextGroupId) :
    Q812Rq.fmeta (niS st g idx off preq sc lastIdx cm) i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups.map (cmG g.groupId idx (niSl st preq off)) ++
      [niC st g idx off preq sc lastIdx cm]).find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_append, List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == i) ∘ cmG g.groupId idx (niSl st preq off)) =
      (fun x => x.groupId == i) := by
    funext x; simp only [Function.comp, _root_.Q812CI.cmG_id]
  rw [this]
  cases h : st.groups.find? (fun x => x.groupId == i) with
  | none =>
    have hc : [niC st g idx off preq sc lastIdx cm].find? (fun x => x.groupId == i) = none := by
      rw [List.find?_eq_none]; intro y hy; rw [List.mem_singleton] at hy; subst hy
      simp only [niC, beq_iff_eq]; exact Ne.symm hi
    simp [hc]
  | some x => simp only [Option.map_some, Option.some_or, _root_.Q812CI.cmG_meta]

/-- `find?` by the new id. -/
theorem find_ni_new (N : NL st g idx off preq sc lastIdx cm) :
    Q812Rq.fmeta (niS st g idx off preq sc lastIdx cm) st.nextGroupId = cm := by
  unfold Q812Rq.fmeta
  show (match (st.groups.map (cmG g.groupId idx (niSl st preq off)) ++
      [niC st g idx off preq sc lastIdx cm]).find? (fun x => x.groupId == st.nextGroupId) with
      | some x => x.metaAddr
      | none => 0#64) = _
  have h0 : (st.groups.map (cmG g.groupId idx (niSl st preq off))).find?
      (fun x => x.groupId == st.nextGroupId) = none := by
    rw [List.find?_eq_none]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [_root_.Q812CI.cmG_id]; simp [N.ne_next hx]
  rw [List.find?_append, h0]
  simp [niC]

theorem filterMap_set_same {α β : Type} (f : α → Option β) (l : List α) (i : Nat) (hi : i < l.length)
    (y : α) (h1 : f (l[i]) = none) (h2 : f y = none) : (l.set i y).filterMap f = l.filterMap f := by
  obtain ⟨A, B, e1, e2⟩ := _root_.Q812CI.filterMap_set_none f y l i hi h1
  rw [e1, e2, h2]; simp

/-- The user ids of a committed group. -/
theorem uids_ni (N : NL st g idx off preq sc lastIdx cm) {x : GroupDesc} (hx : x ∈ st.groups) :
    userAllocIds (cmG g.groupId idx (niSl st preq off) x) = userAllocIds x := by
  by_cases hxg : x.groupId = g.groupId
  · have e := N.eq hx hxg
    subst e
    rw [cmG_self]
    obtain ⟨hh, hf⟩ := N.hfree
    unfold userAllocIds
    exact filterMap_set_same _ _ _ N.hidx _ (by rw [hf]) rfl
  · rw [cmG_ne hxg]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP24
/-!
# q812 `alloc_slot` (Brief T): the nested group's pure insertion, part 3 (`StateInv`)

`stateInv_ni : NL … → StateInv (niS …)`; `ring_ni_ne`: every ring but `sc` unchanged (in particular
the rings below `sc`, `Ext`); `groups_ni_len`, `metaAreas` unchanged.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS

open Q812CI (cmG cmG_self cmG_ne cmG_id cmG_sc cmG_mp cmG_nd cmG_addr cmG_li cmG_ai cmG_ps cmG_nb cmG_meta
  cmG_fm cmG_pm cmG_nm cmG_stride cmG_slotAddr cmG_len map_cm flatMap_map_congr')

section
variable {st : MallocngState} {g : GroupDesc} {idx off preq sc lastIdx : Nat} {cm : BitVec 64}

theorem ring_ni_ne (k : Nat) (hk : k ≠ sc) :
    (niS st g idx off preq sc lastIdx cm).activeRings.getD k [] = st.activeRings.getD k [] := by
  show (st.activeRings.set sc [st.nextGroupId]).getD k [] = _
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hk]

theorem ring_ni_sc (hsc : sc < st.activeRings.length) :
    (niS st g idx off preq sc lastIdx cm).activeRings.getD sc [] = [st.nextGroupId] := by
  show (st.activeRings.set sc [st.nextGroupId]).getD sc [] = _
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, hsc]

theorem groups_ni_len :
    (niS st g idx off preq sc lastIdx cm).groups.length = st.groups.length + 1 := by
  simp [niS]

theorem getElem_set_if {α : Type} (l : List α) (i : Nat) (a : α) (k : Nat) (hk : k < (l.set i a).length) :
    (l.set i a)[k] = if k = i then a else l[k]'(by simpa using hk) := by
  by_cases h : k = i
  · subst h; simp
  · simp [List.getElem_set, h, Ne.symm h]

set_option maxHeartbeats 1600000 in
theorem stateInv_ni (N : NL st g idx off preq sc lastIdx cm) :
    StateInv (niS st g idx off preq sc lastIdx cm) := by
  have hsi := N.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  have hsc48 : sc < 48 := by have := N.hsc; have := N.hpsc; omega
  have hidn := ids_ni (st := st) (g := g) (idx := idx) (off := off) (preq := preq) (sc := sc)
    (lastIdx := lastIdx) (cm := cm)
  have hman := metas_ni (st := st) (g := g) (idx := idx) (off := off) (preq := preq) (sc := sc)
    (lastIdx := lastIdx) (cm := cm)
  have hlen : (niS st g idx off preq sc lastIdx cm).activeRings.length = 48 := by
    show (st.activeRings.set sc [st.nextGroupId]).length = 48
    rw [List.length_set]; exact c6
  have hR : ∀ k (hk : k < (niS st g idx off preq sc lastIdx cm).activeRings.length),
      (niS st g idx off preq sc lastIdx cm).activeRings[k]'hk =
        if k = sc then [st.nextGroupId] else st.activeRings[k]'(by rw [hlen] at hk; omega) := by
    intro k hk
    exact getElem_set_if st.activeRings sc _ k hk
  -- an id in an old ring is an old id
  have hold : ∀ k (hk : k < st.activeRings.length), ∀ i ∈ st.activeRings[k]'hk, i ≠ st.nextGroupId := by
    intro k hk i hi
    obtain ⟨_, d2, _, _⟩ := c26 k hk
    obtain ⟨x, hx, h1, _⟩ := d2 i hi
    rw [← h1]; exact N.ne_next hx
  refine ⟨c1, c2, c3, c4, c5, hlen, ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := c7 h0
    have := N.hg; rw [d6] at this; cases this
  · rw [hidn, List.nodup_append]
    refine ⟨c21, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact N.ne_next hx
  · rw [hman, List.nodup_append]
    refine ⟨c22, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    intro e; subst e; exact N.hcmg ha
  · intro m hm hmem
    rw [hman, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | h
    · exact c23 m hm h
    · exact N.hcmf (h ▸ hm)
  · intro y hy
    rcases mem_ni hy with ⟨x, hx, rfl⟩ | rfl
    · exact gwf_ni N hx
    · exact gwf_niC N
  · intro y hy pid pidx hps
    rcases mem_ni hy with ⟨x, hx, rfl⟩ | rfl
    · rw [cmG_ps] at hps
      obtain ⟨pg, hpg, hpid, hpi, preq', poff, hpsl⟩ := c25 x hx pid pidx hps
      refine ⟨_, ni_mem hpg, by rw [_root_.Q812CI.cmG_id]; exact hpid, by rw [cmG_len]; exact hpi, preq', poff, ?_⟩
      rw [_root_.Q812CI.cmG_id]
      rcases N.get hpg pidx (sl := niSl st preq off) (by rw [cmG_len]; exact hpi) with
        ⟨e, -⟩ | ⟨rfl, rfl, -⟩
      · rw [e]; exact hpsl
      · obtain ⟨hh, hf⟩ := N.hfree; rw [hf] at hpsl; cases hpsl
    · simp only [niC, Option.some.injEq, Prod.mk.injEq] at hps
      obtain ⟨rfl, rfl⟩ := hps
      have hl : idx < (cmG g.groupId idx (niSl st preq off) g).slots.length := by
        rw [cmG_len]; exact N.hidx
      refine ⟨_, ni_mem N.hg, by rw [_root_.Q812CI.cmG_id], hl, preq, off, ?_⟩
      simp only [cmG_self, List.getElem_set_self, niSl, niC]
  · intro k hk
    have hk48 : k < 48 := by rw [hlen] at hk; exact hk
    have hk' : k < st.activeRings.length := by omega
    have e := hR k hk
    dsimp only
    by_cases hks : k = sc
    · subst hks
      rw [if_pos rfl] at e
      generalize hr : (niS st g idx off preq k lastIdx cm).activeRings[k]'hk = ring at e ⊢
      subst e
      refine ⟨List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun i hi => ?_, fun i hi => ?_, fun i hi y hy hyi => ?_⟩
      · rw [List.mem_singleton] at hi; subst hi
        exact ⟨_, niC_mem, rfl, rfl⟩
      · simp at hi
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simp only [List.getElem_cons_zero] at hyi
        rcases mem_ni hy with ⟨x, hx, rfl⟩ | rfl
        · rw [_root_.Q812CI.cmG_id] at hyi; exact absurd hyi (N.ne_next hx)
        · show cm = ringPrev ([st.nextGroupId].map (Q812Rq.fmeta (niS st g idx off preq k lastIdx cm))) 0 ∧
            cm = ringNext ([st.nextGroupId].map (Q812Rq.fmeta (niS st g idx off preq k lastIdx cm))) 0
          simp only [List.map_cons, List.map_nil, find_ni_new N]
          simp [ringPrev, ringNext]
    · rw [if_neg hks] at e
      generalize hr : (niS st g idx off preq sc lastIdx cm).activeRings[k]'hk = ring at e ⊢
      subst e
      obtain ⟨d1, d2, d3, d4⟩ := c26 k hk'
      have ho := hold k hk'
      refine ⟨d1, fun i hi => ?_, fun i hi y hy hyi => ?_, fun i hi y hy hyi => ?_⟩
      · obtain ⟨x, hx, h1, h2⟩ := d2 i hi
        exact ⟨_, ni_mem hx, by rw [_root_.Q812CI.cmG_id]; exact h1, by rw [cmG_sc]; exact h2⟩
      · rcases mem_ni hy with ⟨x, hx, rfl⟩ | rfl
        · rw [_root_.Q812CI.cmG_id] at hyi
          obtain ⟨e1, e2⟩ := d3 i hi x hx hyi
          refine ⟨?_, by rw [cmG_fm]; exact e2⟩
          unfold cmG; split
          · simp only; rw [e1]; simp
          · exact e1
        · exact absurd hyi.symm (ho i (List.mem_of_mem_drop hi))
      · rcases mem_ni hy with ⟨x, hx, rfl⟩ | rfl
        · rw [_root_.Q812CI.cmG_id] at hyi
          have := d4 i hi x hx hyi
          have hl : ((st.activeRings[k]'hk').map (Q812Rq.fmeta (niS st g idx off preq sc lastIdx cm))) =
              ((st.activeRings[k]'hk').map (Q812Rq.fmeta st)) :=
            List.map_congr_left (fun i hi => find_ni N i (ho i hi))
          show (cmG _ _ _ x).prevMeta =
              ringPrev ((st.activeRings[k]'hk').map (Q812Rq.fmeta (niS st g idx off preq sc lastIdx cm))) i ∧
            (cmG _ _ _ x).nextMeta =
              ringNext ((st.activeRings[k]'hk').map (Q812Rq.fmeta (niS st g idx off preq sc lastIdx cm))) i
          rw [hl, cmG_pm, cmG_nm]
          exact this
        · exact (ho _ (List.getElem_mem hi) hyi.symm).elim
  · obtain ⟨d1, d2⟩ := c27
    refine ⟨?_, fun y hy h => ?_⟩
    · show ((st.groups.map (cmG g.groupId idx (niSl st preq off)) ++
          [niC st g idx off preq sc lastIdx cm]).flatMap userAllocIds).Nodup
      rw [List.flatMap_append, flatMap_map_congr' _ _ _ (fun x hx => uids_ni N hx)]
      have : [niC st g idx off preq sc lastIdx cm].flatMap userAllocIds = [] := by
        simp [niC, userAllocIds]
      rw [this, List.append_nil]; exact d1
    · rcases mem_ni hy with ⟨x, hx, rfl⟩ | rfl
      · rw [cmG_sc, _root_.Q812CI.cmG_id] at h
        have h' : x.sc ≥ 48 ∨ ∀ (hsc : x.sc < st.activeRings.length), x.groupId ∉ st.activeRings[x.sc]'hsc := by
          rcases h with h | h
          · exact Or.inl h
          · right; intro hs hm
            have hs' : x.sc < (niS st g idx off preq sc lastIdx cm).activeRings.length := by rw [hlen]; omega
            have := h hs'
            rw [hR x.sc hs'] at this
            split at this
            · rename_i he
              have hr := N.hring (by omega)
              have : x.groupId ∈ st.activeRings[sc]'(by omega) := by
                have e2 : st.activeRings[x.sc]'hs = st.activeRings[sc]'(by omega) := by simp [he]
                rw [← e2]; exact hm
              rw [hr] at this; cases this
            · exact this hm
        obtain ⟨e1, e2, e3⟩ := d2 x hx h'
        refine ⟨by rw [cmG_pm]; exact e1, by rw [cmG_nm]; exact e2, fun hs => ?_⟩
        obtain ⟨f1, f2⟩ := e3 (by rw [cmG_sc] at hs; exact hs)
        refine ⟨?_, by rw [cmG_fm]; exact f2⟩
        unfold cmG; split
        · simp only; rw [f1]; simp
        · exact f1
      · exfalso
        rcases h with h | h
        · simp [niC] at h; omega
        · have hs' : sc < (niS st g idx off preq sc lastIdx cm).activeRings.length := by rw [hlen]; omega
          have := h hs'
          have e : (niS st g idx off preq sc lastIdx cm).activeRings[sc]'hs' = [st.nextGroupId] := by
            rw [hR sc hs', if_pos rfl]
          change ¬ st.nextGroupId ∈ (niS st g idx off preq sc lastIdx cm).activeRings[sc]'hs' at this
          rw [e] at this
          exact this (List.mem_singleton_self _)
  · obtain ⟨d1, d2, d3, d4⟩ := c28
    refine ⟨d1, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> rcases mem_ni hy with ⟨x, hx, rfl⟩ | rfl
    · rw [cmG_sc, cmG_ai, cmG_li]; exact d2 x hx
    · intro _; rfl
    · rw [cmG_sc, cmG_li, _root_.Q812CI.cmG_mp]; exact d3 x hx
    · intro _ _ h; simp [niC] at h
    · rw [cmG_sc, cmG_stride]; exact d4 x hx
    · intro _; rw [niC_stride hsc48]; exact scs_lt sc hsc48

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP25
/-!
# q812 `alloc_slot` (Brief T): the nested group's pure insertion, part 4 (`ClaimOk`, `MGrow`, `Ext`)

The pure conjuncts of the nested path's `QSX` for `niS` (the child at `gPos = st.groups.length`,
slot `0`):
- `claimOk_ni`: `ClaimOk sc req (niS …) st.groups.length 0 s` from the inner call's
  `MExtraExcept st g.groupId` (the parent's slot is now `.nestedGroup`, so the parent is not empty);
- `mextra_ni`, `notEmpty_cm`;
- the bookkeeping fields `niS` keeps (`metaAreas`, `initDone`, `nextAllocId`, the `meta` fields) and
  `mPhys_ni : mPhys (niS …) = mPhys st` (the child has no mapping of its own);
- `ext_ni`: the outer call's `Ext` from the inner call's (rings below the outer class untouched).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS

open Q812CI (cmG cmG_self cmG_ne cmG_id cmG_sc cmG_mp cmG_len map_cm)

section
variable {st : MallocngState} {g : GroupDesc} {idx off preq sc lastIdx : Nat} {cm : BitVec 64}

theorem ni_metaAreas : (niS st g idx off preq sc lastIdx cm).metaAreas = st.metaAreas := rfl

theorem mPhys_ni : mPhys (niS st g idx off preq sc lastIdx cm) = mPhys st := by
  unfold mPhys
  show 4096 * st.metaAreas.length + ((st.groups.map (cmG g.groupId idx (niSl st preq off)) ++
    [niC st g idx off preq sc lastIdx cm]).map GroupDesc.physBytes).sum = _
  rw [List.map_append, map_cm _ (fun x => by unfold GroupDesc.physBytes; rw [_root_.Q812CI.cmG_mp])]
  simp [niC, GroupDesc.physBytes]

theorem NL.rlen (N : NL st g idx off preq sc lastIdx cm) : st.activeRings.length = 48 := by
  obtain ⟨_, _, _, _, _, c6, _⟩ := N.hsi
  exact c6

theorem NL.sc48 (N : NL st g idx off preq sc lastIdx cm) : sc < 48 := by
  have := N.hsc; have := N.hpsc; omega

/-- The committed parent is not empty. -/
theorem notEmpty_cm (N : NL st g idx off preq sc lastIdx cm) :
    ¬ GroupEmpty (cmG g.groupId idx (niSl st preq off) g) := by
  intro h
  rw [cmG_self] at h
  have hl : idx < (g.slots.set idx (niSl st preq off)).length := by simp [N.hidx]
  have hm := List.getElem_mem hl
  rw [List.getElem_set_self] at hm
  obtain ⟨_, e⟩ := h _ hm
  simp [niSl] at e

/-- A group of `niS` other than the child: the committed parent (not empty), or an old group
other than the parent, unchanged. -/
theorem old_ni (N : NL st g idx off preq sc lastIdx cm) {y : GroupDesc}
    (hy : y ∈ (niS st g idx off preq sc lastIdx cm).groups) (hne : y.groupId ≠ st.nextGroupId) :
    (y.groupId = g.groupId ∧ ¬ GroupEmpty y) ∨ (y ∈ st.groups ∧ y.groupId ≠ g.groupId) := by
  rcases mem_ni hy with ⟨x, hx, rfl⟩ | rfl
  · by_cases h : x.groupId = g.groupId
    · have e := N.eq hx h
      subst e
      exact Or.inl ⟨by rw [_root_.Q812CI.cmG_id], notEmpty_cm N⟩
    · rw [cmG_ne h]; exact Or.inr ⟨hx, h⟩
  · exact absurd rfl hne

theorem mextra_ni (N : NL st g idx off preq sc lastIdx cm) (hX : MExtraExcept st g.groupId) :
    MExtraExcept (niS st g idx off preq sc lastIdx cm) st.nextGroupId := by
  obtain ⟨e1, e2, e3, e4⟩ := hX
  refine ⟨fun y hy hne hE => ?_, fun y1 h1 y2 h2 n1 n2 E1 E2 hs => ?_, fun y hy hs => ?_,
    fun y hy hne hT hE => ?_⟩
  · rcases old_ni N hy hne with ⟨-, h⟩ | ⟨hx, h⟩
    · exact absurd hE h
    · exact e1 y hx h hE
  · rcases old_ni N h1 n1 with ⟨-, h⟩ | ⟨hx1, k1⟩
    · exact absurd E1 h
    rcases old_ni N h2 n2 with ⟨-, h⟩ | ⟨hx2, k2⟩
    · exact absurd E2 h
    exact e2 y1 hx1 y2 hx2 k1 k2 E1 E2 hs
  · rcases mem_ni hy with ⟨x, hx, rfl⟩ | rfl
    · rw [cmG_sc] at hs; rw [_root_.Q812CI.cmG_mp]; exact e3 x hx hs
    · simp [niC]
  · rcases old_ni N hy hne with ⟨-, h⟩ | ⟨hx, h⟩
    · exact h hE
    · exact e4 y hx h hT hE

/-- The nested path's claim: slot `0` of the child, the head of ring `sc`. -/
theorem claimOk_ni (N : NL st g idx off preq sc lastIdx cm) (hX : MExtraExcept st g.groupId) {req : Nat}
    (hreq : req + 4 ≤ sizeClassStride sc) (s : State) :
    ClaimOk sc req (niS st g idx off preq sc lastIdx cm) st.groups.length 0 s := by
  have h48 := N.sc48
  refine ⟨niC st g idx off preq sc lastIdx cm, ?_, rfl, ?_, ⟨none, ?_⟩, ?_, ?_, mextra_ni N hX,
    fun hT => ?_⟩
  · show (st.groups.map (cmG g.groupId idx (niSl st preq off)) ++
      [niC st g idx off preq sc lastIdx cm])[st.groups.length]? = _
    simp
  · rw [ring_ni_sc (by rw [N.rlen]; exact h48)]; rfl
  · simp [niC]
  · show (BitVec.ofNat 32 (2 ^ (lastIdx + 1) - 1)).getLsbD 0 = true
    rw [full_getLsbD _ _ N.hlast]; simp
  · rw [niC_stride h48]; exact hreq
  · exact absurd hT.2.2.1 (by simp [niC])

/-- The outer call's `Ext` from the inner call's: the inner call (class `sc' > sc`) keeps the rings
below `sc'`, the insertion touches ring `sc` only and adds a group. The `meta_area` clause is the
accounting of the chain (alloc_meta, then the inner call), taken as `hma`. -/
theorem ext_ni (N : NL st g idx off preq sc lastIdx cm) {p p' : MArgs} {w w' : MOut}
    (hx : Ext p' w) (hlt : p.sc ≤ p'.sc) (hsc : sc = p.sc)
    (hr0 : ∀ c, c < p.sc → p'.st.activeRings.getD c [] = p.st.activeRings.getD c [])
    (hg0 : p.st.groups.length ≤ p'.st.groups.length)
    (hst : w.st = st) (hw' : w'.st = niS st g idx off preq sc lastIdx cm)
    (hma : metaShort p.st (slotDepth p.sc) = false → st.metaAreas.length = p.st.metaAreas.length) :
    Ext p w' := by
  obtain ⟨x1, x2, x3⟩ := hx
  subst hst
  refine ⟨fun c hc => ?_, fun h => ?_, ?_⟩
  · rw [hw', ring_ni_ne c (by omega), x1 c (by omega), hr0 c hc]
  · rw [hw', ni_metaAreas]; exact hma h
  · rw [hw', groups_ni_len]; omega

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP26
/-!
# q812 `alloc_slot` (Brief T): from the recursive call's return to the nested path's data

`NestPostX`'s hypotheses unpacked:
- `nestEntry`: the state at `0x100c510` as an `SV` (pc = the outer `bl`'s return, sp = the outer
  frame base `aB (s false).sp`), `x0 = idx` (the inner result), and the callee-saved registers
  carried from the outer state before the call (`KR4`: `x19` = alloc_meta's `meta`, `x20 = x28 =`
  the slot count, `x25` = the inner class, `x21..x29` otherwise those of alloc_meta's return).
- `claim_facts`: the inner call's `ClaimOk` as the parent-group data of `NL`.
- `inner_flight`: the inner call's `MBody` (on the claimed state) gives `FlightOk w.st fl`;
  `cm_facts`: the in-flight `meta` (alloc_meta's result, last of `p'.fl`) meets `NL`'s `cm` fields.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-- The inner call's claim, unpacked. -/
theorem claim_facts {sc req : Nat} {st : MallocngState} {gPos idx : Nat} {s : State}
    (h : ClaimOk sc req st gPos idx s) :
    ∃ g, st.groups[gPos]? = some g ∧ g ∈ st.groups ∧ g.sc = sc ∧ idx < g.slots.length ∧
      (∃ h, g.slots[idx]? = some (.free h)) ∧ g.availMask.getLsbD idx = true ∧
      req + 4 ≤ g.stride ∧ MExtraExcept st g.groupId ∧
      (st.activeRings.getD sc []).head? = some g.groupId := by
  obtain ⟨g, hg, hsc, hhd, ⟨hh, hs⟩, hb, hr, hx, -⟩ := h
  have hl : idx < g.slots.length := by
    rcases Nat.lt_or_ge idx g.slots.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hs; cases hs
  exact ⟨g, hg, List.mem_of_getElem? hg, hsc, hl, ⟨hh, hs⟩, hb, hr, hx, hhd⟩

/-- An in-flight `meta` meets `NL`'s `cm` fields. -/
theorem cm_facts {st : MallocngState} {fl : List (BitVec 64)} (hfl : FlightOk st fl) {cm : BitVec 64}
    (hm : cm ∈ fl) :
    (∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, cm = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
      cm ∉ st.freeMetaRing ∧ cm ∉ st.groups.map GroupDesc.metaAddr :=
  hfl.2 cm hm

/-- The last `meta` in flight (alloc_meta's result, appended by `NIv`). -/
theorem cm_last {st : MallocngState} {fl : List (BitVec 64)} {cm : BitVec 64} (hfl : FlightOk st (fl ++ [cm])) :
    (∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, cm = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
      cm ∉ st.freeMetaRing ∧ cm ∉ st.groups.map GroupDesc.metaAddr :=
  cm_facts hfl (List.mem_append_right _ (List.mem_singleton_self _))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP27
/-!
# q812 `alloc_slot` (Brief T): `GSK`, the state at `alloc_group`'s entry with the other rings kept

Gap G5 (found 15:20 CET): `GS` (AllocSlot_GA2) allows any rings `ar` in `X = stM p.st f ar`
(`gm`). Its two constructions keep every ring other than `p.sc` (`gs_none`: `X = p.st`;
`gs_some`: `X = stD p.st g 0`, ring `g.sc = p.sc` changed), but no consumer can tell. The
strengthened contract's `Ext` (rings below `p.sc` unchanged) needs it on both group paths (mapped
and nested), so the chain from `GrpA` to the nested call is re-run with

`GSK env p s X HW M := GS env p s X HW M ∧ ∀ c ≠ p.sc, X.activeRings.getD c [] = p.st.activeRings.getD c []`

(VARIANT of `GS`; `GS` itself is unchanged): `gsk_none`, `gsk_some`. The variant chain is
`AllocSlot_NP28` (namespace `Q812AS.V4.K`) and `AllocSlot_NP29`..`AllocSlot_NP36` (namespace
`Q812AS.VK`), generated by tools/np/genk.py from NP7 and NP10..NP17.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem gsk_none (c : SC env p s) (h : activeHeadMeta p.st p.sc = 0#64) :
    GSK env p s p.st (fun _ => False) (fun b => aM2 (s b) (aB (s false).sp)) :=
  ⟨gs_none c h, fun _ _ => rfl⟩

theorem gsk_some (c : SC env p s) {g : GroupDesc} (hg : g ∈ p.st.groups) (C : DS p.st g)
    (hgsc : g.sc = p.sc) (hAV : g.availMask = 0#32) (hFM : g.freedMask = 0#32) :
    GSK env p s (stD p.st g 0) (SW g.sc g.metaAddr)
      (fun b => mS (aM2 (s b) (aB (s false).sp)) g.metaAddr g.sc) := by
  refine ⟨gs_some c hg C hgsc hAV hFM, fun c' hc' => ?_⟩
  show (p.st.activeRings.set g.sc _).getD c' [] = _
  rw [hgsc]
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hc']

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP28
/-!
# q812 `alloc_slot` (Brief T, nested path): copy of `AllocSlot_GA10`'s reductions on the v4 chain

Variant with `GSK` (AllocSlot_NP27) for `GS`, in namespace `Q812AS.V4.K`, of `AllocSlot_NP7`'s copy, of `GrpIn`, `grpNC_of`, `GrpChoose`–`GrpChoose7` and their
reductions from `AllocSlot_GA10` (alloc_meta's result a `V4.PM`; the helper lemmas `nestCall_mk`,
`stk_V`, `m_pub`, `inner_phys`, `inner_va` are the originals, applied to `P.toPM`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.V4.K

open Q812L2
open Q812C (TR upd)

section
variable {env : HeapEnv} {NI : NIT}
theorem grpChoose_of (hC : GrpChoose2 env NI) : GrpChoose env NI := by
  intro p s c X HW M T G hT w U P hside V hV
  obtain ⟨p', hsc, hreq, hlo, hR, hlow, hni⟩ := hC p s c X HW M T G hT w U P hside V hV
  refine ⟨p', hsc, fun b => ?_, hlow, hni⟩
  obtain ⟨v, hv1, hv2, hv30⟩ := hV b
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ := hR b
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := nest_arith p.sc _ c.sc48 h'
  have hsp96 := c.sp96
  have haB := c.aBn
  have hstk := c.stk false
  have hspV : (V b).sp.toNat = (s false).sp.toNat - 0x60 := by rw [hv1.sp, haB]
  refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, ⟨?_, ?_, r9⟩, ?_, ?_, by rw [hsc]; exact t2,
    by rw [hreq]; omega, by rw [hsc, hreq]; exact t4, r10, r11, r12, r13⟩
  · rw [hlo, hsc, hspV]; have := hstk.1; omega
  · rw [hspV]; have := hstk.2.1; omega
  · rw [hv1.regs]; refine (hv2.2.2.2.2.1).trans ?_; rw [hsc]
  · rw [hv1.regs]; refine (hv2.2.2.2.1).trans ?_; rw [hreq]

end

section
variable {env : HeapEnv} {NI : NIT}
theorem grpChoose2_of (hC : GrpChoose3 env NI) : GrpChoose2 env NI := by
  intro p s c X HW M T G hT w U P hside V hV
  obtain ⟨p', hsc, hreq, hlo, hR, hlow, hni⟩ := hC p s c X HW M T G hT w U P hside V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  refine ⟨p', hsc, hreq, hlo, fun b => ?_, hlow, hni⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r10, r11, r12, r13⟩ := hR b
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, fun a h => stk_V c G.toGS hT P.toPM (fun b => (hv b).1) b a (hlo ▸ h),
    r10, r11, r12, r13⟩

end

section
variable {env : HeapEnv} {NI : NIT}
theorem grpChoose3_of (hC : GrpChoose4 env NI) : GrpChoose3 env NI := by
  intro p s c X HW M T G hT w U P hside V hV
  obtain ⟨p', hsc, hreq, hlo, hst, hrs, hL, hfl, hR, hlow, hni⟩ := hC p s c X HW M T G hT w U P hside V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  refine ⟨p', hsc, hreq, hlo, fun b => ?_, hlow, hni⟩
  obtain ⟨r6, r7, r8, r10, r11, r12, r13⟩ := hR b
  have A := (P.post b).2.2
  have hg : w.st.groups = X.groups := A.2.2.2.2.2.2.1.1
  have hfl' : p'.fl = p.fl ++ [(U b).regs.read 0] := by
    cases b
    · exact hfl
    · rw [hfl, m_pub c P.toPM]
  have anl : AvailNotLazy (V b) w.st := Q812X4.availNotLazy_mem A.2.2.1 (fun a => by rw [(hv b).1.mem])
  refine ⟨by rw [hst]; exact A.2.1, by rw [hst]; exact anl, ?_, ?_, ?_, r6, r7, r8, r10, r11, r12, r13⟩
  · have := G.mx
    unfold MExtraInv at this ⊢; rw [hst, hg]; exact this
  · have := G.net
    unfold NoEmptyTrimmed at this ⊢; rw [hst, hg]; exact this
  · rw [hst, hrs, hL, hfl']
    exact Q812CI.mbody_congr (hv b).1.mem (hv b).1.os A.2.2.2.1

end

section
variable {env : HeapEnv} {NI : NIT}
theorem grpChoose4_of (hC : GrpChoose5 env NI) : GrpChoose4 env NI := by
  intro p s c X HW M T G hT w U P hside V hV
  obtain ⟨p', hsc, hreq, hlo, hst, hrs, hL, hfl, hsec, hR, hni⟩ := hC p s c X HW M T G hT w U P hside V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have hsp96 := c.sp96
  have haB := c.aBn
  have hbelow : ∀ (u : State) (a : BitVec 64), u.sp = aB (s false).sp → stackBelow p.stackLo u.sp a →
      stackBelow p.stackLo (s false).sp a := fun u a hu h => by
    have e : u.sp.toNat < (s false).sp.toNat := by rw [hu, haB]; omega
    unfold stackBelow at *; omega
  have hTsp : (T false).sp = aB (s false).sp := by
    obtain ⟨wT, hwT⟩ := hT false; exact hwT.1.sp
  refine ⟨p', hsc, hreq, hlo, hst, hrs, hL, hfl, fun b => ?_, ?_, hni⟩
  · obtain ⟨r10, r11, r12, r13⟩ := hR b
    refine ⟨⟨fun a ha => ?_, by rw [hsec]; simp [secN2], fun a h => ?_⟩, by rw [hsec]; simp [secN2],
      by rw [hsec]; simp [secN2], r10, r11, r12, r13⟩
    · have ha' : (p.sec.mem a ∨ stackBelow p.stackLo (s false).sp a) ∨
          stackBelow p.stackLo (T false).sp a := by rw [hsec] at ha; exact ha
      rw [hL]
      rcases ha' with (h | h) | h
      · exact (c.sec false).1 a h
      · exact Or.inr ((c.sec false).2.2 a h)
      · exact Or.inr ((c.sec false).2.2 a (hbelow _ a hTsp h))
    · rw [hlo] at h
      exact (c.sec false).2.2 a (hbelow _ a (hv b).1.sp h)
  · rw [hsec]
    obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := P.low
    refine ⟨fun i hi => ?_, fun i hi => absurd trivial hi, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hv false).1.regs, (hv true).1.regs]
      by_cases h0 : i = 0#5
      · subst h0; rw [(hv false).2.1.2.2.2.2.1, (hv true).2.1.2.2.2.2.1]
      by_cases h1 : i = 1#5
      · subst h1; rw [(hv false).2.1.2.2.2.1, (hv true).2.1.2.2.2.1]
      by_cases h30 : i = 30#5
      · subst h30; rw [(hv false).2.2.1, (hv true).2.2.1]
      by_cases h31 : i = 31#5
      · subst h31
        have hns : ¬ p.sec.regs 31#5 := fun h => hi ⟨by decide, by decide, by decide, fun _ => h⟩
        rw [(hv false).2.2.2, (hv true).2.2.2]
        exact lr 31#5 (by simp [mSecOut, Arm64Ct.Secrets.afterCall, pA]; exact hns)
      exact absurd ⟨h0, h1, h30, fun h => absurd h h31⟩ hi
    · rw [(hv false).1.mem, (hv true).1.mem]; exact lp a
    · rw [(hv false).1.mem, (hv true).1.mem]; exact lv a
    · rw [(hv false).1.mem, (hv true).1.mem]; exact lm a ha
    · rw [(hv false).1.sp, (hv true).1.sp]
    · rw [(hv false).1.pc, (hv true).1.pc]
    · rw [(hv false).1.tp, (hv true).1.tp]; exact ltp
    · rw [(hv false).1.fpsr, (hv true).1.fpsr]; exact lfp
    · rw [(hv false).1.dit, (hv true).1.dit]
    · rw [(hv false).1.excl, (hv true).1.excl]; exact lex
    · rw [(hv false).1.status, (hv true).1.status]
    · rw [(hv false).1.os, (hv true).1.os]; exact los

end

section
variable {env : HeapEnv} {NI : NIT}
theorem grpChoose5_of (hC : GrpChoose6 env NI) : GrpChoose5 env NI := by
  intro p s c X HW M T G hT w U P hside V hV
  obtain ⟨p', hsc, hreq, hlo, hst, hrs, hL, hfl, hsec, hB, hR, hni⟩ := hC p s c X HW M T G hT w U P hside V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := nest_arith p.sc _ c.sc48 h'
  refine ⟨p', hsc, hreq, hlo, hst, hrs, hL, hfl, hsec, fun b => ?_, hni⟩
  obtain ⟨r12, r13⟩ := hR b
  have hVU : (V b).physMemAvail = (U b).physMemAvail := by
    show (V b).os.physMemAvail = (U b).os.physMemAvail; rw [(hv b).1.os]
  refine ⟨?_, by rw [hB]; exact c.bB, r12, r13⟩
  rw [hVU, hst, hsc]
  exact inner_phys c G.toGS hT P.toPM t5 (by unfold slotDepth; omega) b

end

section
variable {env : HeapEnv} {NI : NIT}
theorem grpChoose6_of (hC : GrpChoose7 env NI) : GrpChoose6 env NI := by
  intro p s c X HW M T G hT w U P hside V hV
  obtain ⟨p', hsc, hreq, hlo, hst, hrs, hL, hfl, hsec, hB, hsh, hni⟩ := hC p s c X HW M T G hT w U P hside V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := nest_arith p.sc _ c.sc48 h'
  refine ⟨p', hsc, hreq, hlo, hst, hrs, hL, hfl, hsec, hB, fun b => ⟨?_, ?_⟩, hni⟩
  · rw [hst, hB]; exact hsh
  · rw [(hv b).1.mem, hst, hB, hsc]
    exact inner_va c G.toGS hT P.toPM t5 (by unfold slotDepth; omega) b

end

section
variable {env : HeapEnv}

/-- The nested path's inner parameter: nothing left open. -/
theorem grpChoose7_vK : GrpChoose7 env NIvK := by
  intro p s c X HW M T G hT w U P hside V hV
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := nest_arith p.sc _ c.sc48 h'
  refine ⟨⟨secN2 p s T X, p.L, w.st, w.rs, p.fl ++ [(U false).regs.read 0], p.stackLo,
    sizeToClassFromQ (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat),
    16 * (sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) + 12, p.gPos, p.idx, p.B⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hs => ?_,
    ⟨X, HW, M, T, w, U, G, hT, P, hside, hV, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  exact inner_short c G.toGS P.toPM t5 (by unfold slotDepth; omega) (V4.shift_kept c G.toGS P) hs

end

end Q812AS.V4.K
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP29
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP10): the v4 chain with a generic stop predicate

Namespace `Q812AS.VQ`: the obligations of `alloc_group` up to the nested call (`NestCont`,
`GrpPre`, `GrpA`, `GrpM`, …) take the stop predicate `Q : QT` as a parameter, so that the chain
serves the published contract's stop `QS env` and the strengthened `QSX env` (`AllocSlot_NP9`)
alike. This file: `QT`, `NestCont`, `GrpPre`, `GrpA`, `grpPre_of` (copy of GA2's), `GrpM` (v4),
`metaCall` (on `ml2_allocMetaOk_v4`), `grpA_of`, `grpPre_of_M`. The proofs are the originals'.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812CI (fa hgOf si_len anl_vm ML)
open Q812L2
open Q812C (TR upd)
open Q812CF4 (sLd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : QT}

/-- Copy of `Q812AS.grpPre_of` (generic stop). -/
theorem grpPre_of (hA : GrpA k env NI Q) : GrpPre k env NI Q := by
  intro p s c o T hO hE hNC
  cases o with
  | none =>
    exact hA p s c p.st _ _ T (gsk_none c hO) (fun b => hE b) hNC
  | some g =>
    obtain ⟨hhg, hR, hAV, hFM⟩ := hO
    have hsc := c.sc48
    have hg : g ∈ p.st.groups := by
      unfold hgOf at hhg
      split at hhg
      · cases hhg
      · exact List.mem_of_find?_eq_some hhg
    have hgsc : g.sc = p.sc := hd_sc c.si hsc hg hhg
    have C : DS p.st g := ⟨c.si, hg, by rw [hgsc]; exact hsc, by
      show p.st.activeRings.getD g.sc [] = _; rw [hgsc, hR]⟩
    refine hA p s c _ _ _ T (gsk_some c hg C hgsc hAV hFM) (fun b => ?_) hNC
    obtain ⟨w, hw, hgr⟩ := hE b
    refine ⟨w, hw.cast rfl rfl ?_ (fun _ => rfl), hgr⟩
    show gM (s b) (aB (s false).sp) p.sc (some g) = mS _ _ _
    unfold gM mS
    rw [← hgsc]

end

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : QT} {p : MArgs} {s : Bool → State}

/-- The call of `__malloc_alloc_meta`. -/
theorem metaCall (hk : Arm64Ct.KernelOk k) (hM : GrpM k env NI Q) (c : SC env p s)
    {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory} (G : GSK env p s X HW M)
    {T : Bool → State} {w : Bool → BitVec 5 → BitVec 64}
    (hT : ∀ b, SV (s b) (T b) 0x100bb2c#64 (aB (s false).sp) (M b) (w b) none (s b).os)
    (hw : ∀ b, GRM (s b) (aB (s false).sp) p.sc p.req (w b)) (hN : NestCont k env p s NI Q) :
    TR k s T (Q p s) := by
  have hc := ChachaPolyCt.ml2_allocMetaOk_v4 k hk env
  have hsp96 := c.sp96
  have haB := c.aBn
  have hTsp : ∀ b, (T b).sp.toNat < (s b).sp.toNat := fun b => by
    rw [(hT b).sp, c.sp b, haB]; omega
  have hra : ∀ b, (T b).regs.read 30 = 0x100c0bc#64 := fun b => by
    rw [(hT b).regs]; exact (hw b).2.2.2.2.2.2.2.2.2.1
  have hld : ∀ b, ImageLoaded (T b) := fun b => by
    have := GS.ld c G.toGS b
    unfold ImageLoaded at this ⊢; rw [(hT b).mem]; exact this
  have hek : ∀ b, EnvKept (s b) (T b) := fun b => G.kept c b (hT b).mem (hT b).tp
  have hsub : ∀ b a, stackBelow p.stackLo (T b).sp a → stackBelow p.stackLo (s b).sp a :=
    fun b a h => by
      have := hTsp b; unfold stackBelow at *; omega
  have hlo := c.low
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := hlo
  refine Arm64Ct.treach_call hc (pA p (s false) X) (fun b => (hT b).pc) (fun b => (hT b).status)
    hld (fun b => ?_) (fun b => ⟨envOk_kept' (c.eok b) (hek b), (hT b).dit, ?_,
      by rw [hra b]; simp, ?_⟩) ?_ (fun b => ?_)
    (fun w' U h1 h2 h3 h4 => hM p s c X HW M T G (fun b => ⟨w b, hT b, hw b⟩) hN w' U h1 h2 h3
      (fun b => by
        obtain ⟨e1, e2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ := h4 b
        exact ⟨e1, e2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, a11⟩ := h4 false; exact a11))
  · -- the entry is not a stop of the call
    rintro (⟨-, h, -⟩ | ⟨c', h⟩ | ⟨c', h⟩)
    · rw [(hT b).pc, hra b] at h; exact absurd h (by decide)
    · rw [(hT b).status] at h; cases h
    · rw [(hT b).status] at h; cases h
  · -- alignment
    rw [(hT b).sp, haB]; have := c.al false; omega
  · -- the precondition
    have hmb : MBody env p.L X p.rs p.fl (T b) := mbody_frame G.si (G.body b)
      ⟨fun a => by rw [(hT b).mem]; exact ⟨rfl, rfl⟩, fun a _ _ _ => by rw [(hT b).mem],
        by rw [(hT b).os], by rw [(hT b).os], by show (T b).os.physMemAvail = (s b).os.physMemAvail; rw [(hT b).os],
        (hT b).tp⟩
    have hanl : AvailNotLazy (T b) X := by
      have := G.anl b
      unfold AvailNotLazy at this ⊢; rw [(hT b).mem]; exact this
    have hstk := c.stk b
    unfold allocSlotStack at hstk
    have hX : X.freeMetaRing = p.st.freeMetaRing ∧ X.availMetaCount = p.st.availMetaCount ∧
        X.metaAllocShift = p.st.metaAllocShift := by
      obtain ⟨f, ar, -, rfl⟩ := G.gm
      exact ⟨rfl, rfl, rfl⟩
    refine ⟨G.si, hanl, hmb, ⟨fun a ha => ?_, ?_, fun a ha => (c.sec b).2.2 a (hsub b a ha)⟩,
      ⟨?_, ?_, fun a ha => ?_⟩, fun hs => ?_⟩
    · rcases ha with ha | ha
      · exact (c.sec false).1 a ha
      · exact Or.inr ((c.sec false).2.2 a ha)
    · rintro (h | ⟨h, -⟩)
      · exact (c.sec false).2.1 h
      · exact absurd h (by decide)
    · show p.stackLo.toNat + 336 ≤ (T b).sp.toNat
      rw [(hT b).sp, haB]; have h1 := hstk.1; rw [c.sp b] at h1
      have : 1 ≤ slotDepth p.sc := by unfold slotDepth; omega
      omega
    · rw [(hT b).sp, haB]; have := hstk.2.1; rw [c.sp b] at this; omega
    · have h' := hstk.2.2 a (hsub b a ha)
      rw [(hT b).mem]
      exact ⟨Q772.isRw_congr ⟨(G.wr b).perm a, (G.wr b).vm a⟩ h'.1, h'.2⟩
    · have hs' : metaShort p.st (slotDepth p.sc) = true := by
        simp only [metaShort, pA, hX.1, hX.2.1, decide_eq_true_eq] at hs ⊢
        unfold slotDepth; omega
      have hph := c.phys b
      rw [hs'] at hph
      simp only [if_true] at hph
      have hva := c.va b
      rw [hs'] at hva
      simp only [if_true] at hva
      refine ⟨?_, by have := c.bB; show 8192 ≤ p.B; omega, ?_, ?_⟩
      · show 8192 ≤ (T b).os.physMemAvail
        rw [(hT b).os]; exact Nat.le_trans (by omega) hph
      · show 4096 * 2 ^ (X.metaAllocShift + 1) ≤ p.B
        rw [hX.2.2]; exact c.short hs'
      · rw [(hT b).mem]
        exact vr_tr (fun a => (G.wr b).perm a) (by omega) hva
  · -- low equivalence at the entry
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun hf => ?_, fun a => ?_, fun a => ?_,
      fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hT false).regs, (hT true).regs]
      simp only [pA, mSecOut, Arm64Ct.Secrets.afterCall, not_or, not_and, Decidable.not_not] at hi
      by_cases h19 : 19 ≤ i.toNat
      · exact grm_eq (hw false) (hw true) i (fun _ => lr i hi.1) h19
      · have : i = 0#5 := hi.2 (by omega)
        subst this; rw [(hw false).1, (hw true).1]
    · rw [(hT false).vregs, (hT true).vregs]
      simp only [pA, mSecOut, Arm64Ct.Secrets.afterCall, not_or, Decidable.not_not] at hi
      exact lvl i hi.1
    · simp only [pA, mSecOut, Arm64Ct.Secrets.afterCall] at hi; exact absurd trivial hi
    · simp only [pA, mSecOut, Arm64Ct.Secrets.afterCall] at hf; exact absurd trivial hf
    · rw [(hT false).mem, (hT true).mem, (G.wr false).perm, (G.wr true).perm]; exact lp a
    · rw [(hT false).mem, (hT true).mem, (G.wr false).vm, (G.wr true).vm]; exact lv a
    · rw [(hT false).mem, (hT true).mem]; exact G.low a ha
    · rw [(hT false).sp, (hT true).sp]
    · rw [(hT false).pc, (hT true).pc]
    · rw [(hT false).tp, (hT true).tp]; exact ltp
    · rw [(hT false).fpsr, (hT true).fpsr]; exact lfp
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact lex
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os]; exact los
  · -- the inner run's states are no stops of the outer one
    intro v hv' hr
    rcases hv' with ((⟨-, -, h1⟩ | ⟨c', h1⟩ | ⟨c', h1⟩) | h | h)
    · right; rw [h1]; exact hTsp b
    · rw [hr] at h1; cases h1
    · rw [hr] at h1; cases h1
    · right; have := hTsp b; omega
    · left; exact h

end

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : QT}

/-- `alloc_group` from `0x100c0a4` to the call (copy of `Q812AS.grpA_of`). -/
theorem grpA_of (hk : Arm64Ct.KernelOk k) (hM : GrpM k env NI Q) : GrpA k env NI Q := by
  intro p s c X HW M T G hT hN
  have hsc := c.sc48
  obtain ⟨w, hw⟩ := Q812CF4.bchoose hT
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hu := Q812C.units_le p.sc hsc
  -- adrp x26, 0x1000000
  refine stR (fun b => (hw b).1) hlt 0xb0a4 (.adr true (.gpr 26#5) 0xffffffffffff4000#64) 0x100c0a8#64
    26#5 (fun _ => 0x1000000#64) rfl
    (fun b => by
      rw [x_adrp _ _ _ rfl, ((hw b).1).pc,
        show (0x100c0a4#64 &&& 0xfffffffffffff000#64) + 0xffffffffffff4000#64 = 0x1000000#64 by decide]
      rfl) (fun T1 hT1 => ?_)
  -- add x0, x26, #0x4d8
  refine stR hT1 hlt 0xb0a8 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 26#5) 0x4d8#12 false) 0x100c0ac#64
    0#5 (fun _ => 0x10004d8#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT1 b).regs, (hT1 b).pc]; simp [upd]) (fun T2 hT2 => ?_)
  -- ldrh w1, [x0, x23, lsl #1]
  have htr : ∀ b, (M b).read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * p.sc)) =
      BitVec.ofNat 16 (sizeClassUnits p.sc) ∧
      (M b).canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * p.sc)) 2 = true :=
    fun b => Q812C.table_read (Q812C.roData_of_loaded (GS.ld c G.toGS b)) hsc
  refine sLd hT2 hlt 0xb0ac .W32 .H16 1#5 (.RegOffset (.gpr 0#5) (.gpr 23#5) .UXTX 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * p.sc))
    (fun _ => BitVec.setWidth 64 (BitVec.ofNat 16 (sizeClassUnits p.sc))) rfl
    (fun b => by
      simp [(hT2 b).regs, upd, ((hw b).2).2.2.1]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (htr b).2)
    (fun b => by simp [(htr b).1]) (fun T3 hT3 => ?_)
  -- lsl w27, w1, #4
  refine stR hT3 hlt 0xb0b0 (.bitfield .W32 .UBFM (.gpr 27#5) (.gpr 1#5) 28 27) 0x100c0b4#64 27#5
    (fun _ => BitVec.ofNat 64 (sizeClassUnits p.sc * 16)) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT3 b).regs, (hT3 b).pc]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun T4 hT4 => ?_)
  -- ubfiz x24, x1, #4, #16
  refine stR hT4 hlt 0xb0b4 (.bitfield .W64 .UBFM (.gpr 24#5) (.gpr 1#5) 60 15) 0x100c0b8#64 24#5
    (fun _ => BitVec.ofNat 64 (sizeClassUnits p.sc * 16)) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT4 b).regs, (hT4 b).pc]
      congr 1; apply BitVec.eq_of_toNat_eq
      have hu1 : sizeClassUnits p.sc % 65536 % 18446744073709551616 &&& 65535 = sizeClassUnits p.sc := by
        rw [Nat.mod_eq_of_lt (show sizeClassUnits p.sc < 65536 by omega),
          Nat.mod_eq_of_lt (show sizeClassUnits p.sc < 18446744073709551616 by omega),
          show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt (by omega)
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rw [hu1])
    (fun T5 hT5 => ?_)
  -- bl __malloc_alloc_meta
  refine stR hT5 hlt 0xb0b8 (.bl 0xfffffffffffffa74#64) 0x100bb2c#64 30#5 (fun _ => 0x100c0bc#64) rfl
    (fun b => by rw [x_bl, (hT5 b).pc]; rfl) (fun T6 hT6 => ?_)
  refine metaCall hk hM c G hT6 (fun b => ?_) hN
  obtain ⟨g21, g22, g23, g25, g29, gr⟩ := (hw b).2
  refine ⟨by simp [upd], by simp [upd, g21], by simp [upd, g22], by simp [upd, g23], by simp [upd],
    by simp [upd, g25], by simp [upd], by simp [upd], by simp [upd, g29], by simp [upd],
    fun j hj => ?_⟩
  rcases hj with rfl | rfl | rfl | rfl <;> simp [upd] <;> exact gr _ (by decide)

theorem grpPre_of_M (hk : Arm64Ct.KernelOk k) (hM : GrpM k env NI Q) : GrpPre k env NI Q :=
  grpPre_of (grpA_of hk hM)

end

end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP30
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP11): copy of `AllocSlot_GA5` on the v4 chain

Generic-stop copy (stop predicate `Q`), in namespace `Q812AS.VQ`, of the `Q812AS.V4` copy, of `GrpAt`, `GrpS`, `GrpD`, `grpM_of` from `AllocSlot_GA5`: alloc_meta's result is now a `V4.PM`
(the old `PM` plus the v4 conjunct `Ex`). Proofs are the originals'.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812L2
open Q812C (TR upd fsub32)
open Q812CF4 (sLd)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : QT}
theorem grpM_of (hS : GrpS k env NI Q) (hD : GrpD k env NI Q) : GrpM k env NI Q := by
  intro p s c X HW M T G hT hN w U h1 h2 h3 h4 hE
  have P : V4.PM env p s X T w U := ⟨⟨h1, h2, h3, h4⟩, hE⟩
  have hsc := c.sc48
  obtain ⟨wT, hwT⟩ := Q812CF4.bchoose hT
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hra : ∀ b, (T b).regs.read 30 = 0x100c0bc#64 := fun b => by
    rw [((hwT b).1).regs]; exact (hwT b).2.2.2.2.2.2.2.2.2.2.1
  have habi : ∀ b, Arm64Ct.AbiReturn (T b) (U b) := fun b => (h4 b).2.2.1.1
  have hU : ∀ b, SV (U b) (U b) 0x100c0bc#64 (aB (s false).sp) (U b).mem
      (fun j => (U b).regs.read j) none (U b).os := fun b =>
    ⟨(by rw [(habi b).2.1, hra b]), (by rw [(habi b).2.2.1, ((hwT b).1).sp]), rfl, (fun _ => rfl),
      (fun _ h => by cases h), rfl, (habi b).1, (by rw [(h4 b).2.1, ((hwT b).1).dit]), rfl, rfl, rfl,
      rfl, Q772.code_of_loaded (h2 b)⟩
  have hcs : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 29 → (U b).regs.read j = wT b j :=
    fun b j a1 a2 => by rw [(habi b).2.2.2.1 j a1 a2, ((hwT b).1).regs]
  have hgm := fun b => (hwT b).2
  have hAP := fun b => (h4 b).2.2
  have hsi' : StateInv w.st := (hAP false).2.1
  have hmb : ∀ b, MBody env p.L w.st w.rs (p.fl ++ [(U b).regs.read 0]) (U b) := fun b => (hAP b).2.2.2.1
  have hsame : AllocMetaSame X w.st := (hAP false).2.2.2.2.2.2.1
  have hm0 : ∀ b, (U b).regs.read 0 ≠ 0#64 := fun b => by
    have hfl := (hmb b).2.2.2.2.2.2.2.2.2.2.1
    exact (Q812NF.flight_form (hAP b).2.1 (hfl.2 _ (by simp)).1).2.2
  -- mov x19, x0
  refine stR hU hlt 0xb0bc (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) 0x100c0c0#64
    19#5 (fun b => (U b).regs.read 0) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hU b).pc]; rfl) (fun T1 hT1 => ?_)
  -- cbz x0 (not taken)
  refine stJ hT1 hlt 0xb0c0 (.cbz .W64 false (.gpr 0#5) 0x68c#64) 0x100c0c4#64 rfl
    (fun b => by simp [(hT1 b).regs, (hT1 b).pc]; exact hm0 b) (fun T2 hT2 => ?_)
  -- add x0, x22, #0x218
  refine stR hT2 hlt 0xb0c4 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5) 0x218#12 false)
    0x100c0c8#64 0#5 (fun _ => 0x1011218#64) rfl
    (fun b => by
      rw [x_addi _ _ _ _ rfl rfl, (hT2 b).regs, (hT2 b).pc]
      simp [hcs b 22#5 (by decide) (by decide), (hgm b).2.2.1]) (fun T3 hT3 => ?_)
  -- add x1, x23, #0x3a
  refine stR hT3 hlt 0xb0c8 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 23#5) 0x03a#12 false) 0x100c0cc#64 1#5
    (fun _ => BitVec.ofNat 64 (p.sc + 58)) rfl (fun b => by
      have e : BitVec.ofNat 64 p.sc + 58#64 = BitVec.ofNat 64 (p.sc + 58) := by
        apply BitVec.eq_of_toNat_eq; simp; try omega
      simp [(hT3 b).regs, (hT3 b).pc, Q812W2.addWC_add, hcs b 23#5 (by decide) (by decide),
        (hgm b).2.2.2.1]
      rw [e]) (fun T4 hT4 => ?_)
  -- adrp x2, 0x1010000
  refine stR hT4 hlt 0xb0cc (.adr true (.gpr 2#5) 0x4000#64) 0x100c0d0#64 2#5 (fun _ => 0x1010000#64) rfl
    (fun b => by
      rw [x_adrp _ _ _ rfl, (hT4 b).pc,
        show (0x100c0cc#64 &&& 0xfffffffffffff000#64) + 0x4000#64 = 0x1010000#64 by decide]
      rfl) (fun T5 hT5 => ?_)
  -- cmp w21, #8
  refine stF hT5 hlt 0xb0d0 (.addSubImm .W32 .SUBS .xzr (.gpr 21#5) 0x008#12 false) 0x100c0d4#64
    (fun _ => fsub32 (BitVec.ofNat 64 p.sc) (BitVec.setWidth 64 0x008#12)) rfl
    (fun b => by
      simp [(hT5 b).regs, (hT5 b).pc, fsub32, hcs b 21#5 (by decide) (by decide), (hgm b).2.1])
    (fun T6 hT6 => ?_)
  -- ldr x4, [x2, #0xfa8]
  have pgW : ∀ i, i < 8 → InWritableImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InWritableImage InRange
    rw [toNat_add_ofNat _ _ (by simp; omega)]; right; simp; omega
  have hTe : ∀ b, EnvOk (T b) := fun b => envOk_kept' (c.eok b) (G.kept c b ((hwT b).1).mem ((hwT b).1).tp)
  have hUe : ∀ b, EnvOk (U b) := fun b => envOk_kept' (hTe b) (h4 b).1
  have hpg := fun b => Q812C.u64_read (pg_bytes' (hmb b).2.2.2.2.2.2.2.2.2.2.2.2
    (fun i hi => (hUe b).2.1 _ (pgW i hi)))
  refine sLd hT6 hlt 0xb0d4 .W64 .X64 4#5 (.Offset (.gpr 2#5) 0xfa8#64) 0x1010fa8#64
    (fun _ => 4096#64) rfl (fun b => by simp [(hT6 b).regs]) (fun b => (hpg b).2)
    (fun b => by simp [(hpg b).1]) (fun T7 hT7 => ?_)
  -- ldr x2, [x0, x1, lsl #3]
  have hus : ∀ b, U64At (U b).mem (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * p.sc))
      (X.usageByClass.getD p.sc 0#64) := fun b => by
    have := (hmb b).1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc
    rwa [hsame.2.2.1] at this
  have hu := fun b => Q812C.u64_read (hus b)
  refine sLd hT7 hlt 0xb0d8 .W64 .X64 2#5 (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * p.sc)) (fun _ => X.usageByClass.getD p.sc 0#64) rfl
    (fun b => by
      simp [(hT7 b).regs, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hu b).2) (fun b => by simp [(hu b).1]) (fun T8 hT8 => ?_)
  have hKR : ∀ b, KR (U b) X p.sc (upd (upd (upd (upd (upd (upd (fun j => (U b).regs.read j) 19#5
      ((U b).regs.read 0)) 0#5 0x1011218#64) 1#5 (BitVec.ofNat 64 (p.sc + 58))) 2#5 0x1010000#64)
      4#5 4096#64) 2#5 (X.usageByClass.getD p.sc 0#64)) := fun b => by
    refine ⟨by simp [upd], by simp [upd], by simp [upd], fun j a1 a2 => ?_⟩
    have n19 : j ≠ 19#5 := fun e => by subst e; simp at a1
    have n0 : j ≠ 0#5 := fun e => by subst e; simp at a1
    have n1 : j ≠ 1#5 := fun e => by subst e; simp at a1
    have n2 : j ≠ 2#5 := fun e => by subst e; simp at a1
    have n4 : j ≠ 4#5 := fun e => by subst e; simp at a1
    simp [upd, n19, n0, n1, n2, n4]
  -- b.gt
  by_cases h8 : 8 < p.sc
  · refine sBc hT8 hlt 0xb0dc .GT 0x3c#64 0x100c118#64 rfl
      (by rw [c_gt8 p.sc hsc, decide_eq_true h8]; rfl) (fun T9 hT9 => ?_)
    exact hD p s c X HW M T G hT hN w U P h8 T9 (fun b => ⟨_, (hT9 b).weak, hKR b, by simp [upd]⟩)
  · refine sBc hT8 hlt 0xb0dc .GT 0x3c#64 0x100c0e0#64 rfl
      (by rw [c_gt8 p.sc hsc, decide_eq_false h8]; rfl) (fun T9 hT9 => ?_)
    exact hS p s c X HW M T G hT hN w U P (by omega) T9 (fun b => ⟨_, (hT9 b).weak, hKR b, by simp [upd]⟩)

end

end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP31
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP12): copy of `AllocSlot_GA6` on the v4 chain

Generic-stop copy (stop predicate `Q`), in namespace `Q812AS.VQ`, of the `Q812AS.V4` copy, of `GrpK`, `grpS_of` from `AllocSlot_GA6`: alloc_meta's result is now a `V4.PM`
(the old `PM` plus the v4 conjunct `Ex`). Proofs are the originals'.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812L2
open Q812C (TR upd fsub64)
open Q812CF4 (sLd)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : QT}
theorem grpS_of (hK : GrpK k env NI Q) : GrpS k env NI Q := by
  intro p s c X HW M T G hT hN w U P hs8 V hV
  have hsc := c.sc48
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hro := fun b => Q812C.roData_of_loaded (P.ld b)
  have hk := fun b => (hv b).2.1
  have h31 := fun b => (hv b).2.2
  have v23 : ∀ b, v b 23#5 = BitVec.ofNat 64 p.sc := fun b => by
    rw [(hk b).2.2.2 23#5 (by decide) (by decide)]
    obtain ⟨wT, hwT⟩ := hT b
    have habi := (P.post b).2.2.1.1
    rw [habi.2.2.2.1 23#5 (by decide) (by decide), hwT.1.regs]; exact hwT.2.2.2.2.1
  -- add x0, x23, x23, lsl #1
  refine stR (fun b => (hv b).1) hlt 0xb0e0 (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 23#5) (.gpr 23#5) .LSL 1)
    0x100c0e4#64 0#5 (fun _ => BitVec.ofNat 64 (3 * p.sc)) rfl
    (fun b => by
      simp [((hv b).1).regs, ((hv b).1).pc, v23 b, Q812W2.addWC_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun T1 hT1 => ?_)
  -- nop
  refine stJ hT1 hlt 0xb0e4 .nop 0x100c0e8#64 rfl (fun b => by rw [x_nop, (hT1 b).pc]; rfl)
    (fun T2 hT2 => ?_)
  -- adr x1, small_cnt_tab
  refine stR hT2 hlt 0xb0e8 (.adr false (.gpr 1#5) 0xffffffffffff4478#64) 0x100c0ec#64 1#5
    (fun _ => 0x1000560#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT2 b).pc]; rfl)
    (fun T3 hT3 => ?_)
  -- add x3, x1, x0
  refine stR hT3 hlt 0xb0ec (.addSubShift .W64 .ADD (.gpr 3#5) (.gpr 1#5) (.gpr 0#5) .LSL 0)
    0x100c0f0#64 3#5 (fun _ => 0x1000560#64 + BitVec.ofNat 64 (3 * p.sc)) rfl
    (fun b => by simp [(hT3 b).regs, (hT3 b).pc, Q812W2.addWC_add]) (fun T4 hT4 => ?_)
  have ea : ∀ i, i < 3 → 0x1000560#64 + BitVec.ofNat 64 (3 * p.sc) + BitVec.ofNat 64 i =
      0x1000000#64 + BitVec.ofNat 64 (0x560 + 3 * p.sc + i) := fun i hi => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hb : ∀ b i, i < 3 → (U b).mem.read8 (0x1000560#64 + BitVec.ofNat 64 (3 * p.sc) + BitVec.ofNat 64 i) =
      scriptElfAt (0x560 + 3 * p.sc + i) ∧
      (U b).mem.canRead (0x1000560#64 + BitVec.ofNat 64 (3 * p.sc) + BitVec.ofNat 64 i) 1 = true :=
    fun b i hi => by rw [ea i hi]; exact ro_byte (hro b) (by omega)
  -- ldrb w20, [x1, x0]
  refine sLd hT4 hlt 0xb0f0 .W32 .B8 20#5 (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTX 0)
    (0x1000560#64 + BitVec.ofNat 64 (3 * p.sc) + BitVec.ofNat 64 0)
    (fun _ => BitVec.setWidth 64 (scriptElfAt (0x560 + 3 * p.sc + 0))) rfl
    (fun b => by simp [(hT4 b).regs]) (fun b => (hb b 0 (by decide)).2)
    (fun b => by have h0 := (hb b 0 (by decide)).1; simp at h0; simp [h0]) (fun T5 hT5 => ?_)
  -- the exits
  have fin : ∀ (V' : Bool → State) (r : Bool → BitVec 5 → BitVec 64) (i : Nat),
      (∀ b, SV (U b) (V' b) 0x100c158#64 (aB (s false).sp) (U b).mem (r b) none (U b).os) →
      (∀ b, r b 20#5 = BitVec.setWidth 64 (scriptElfAt (0x560 + 3 * p.sc + i))) →
      (∀ b (j : BitVec 5), (j = 19#5 ∨ j = 2#5 ∨ j = 4#5 ∨ 21 ≤ j.toNat) → r b j = v b j) →
      cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat = sT p.sc i → TR k s V' (Q p s) := by
    intro V' r i hS h20 hr hc
    refine hK p s c X HW M T G hT hN w U P V' (fun b => ⟨r b, hS b, ⟨?_, ?_, ?_, ?_, fun j a1 a2 => ?_⟩, ?_⟩)
    · rw [hr b _ (Or.inl rfl)]; exact (hk b).1
    · rw [hr b _ (Or.inr (Or.inl rfl))]; exact (hk b).2.1
    · rw [hr b _ (Or.inr (Or.inr (Or.inl rfl)))]; exact (hk b).2.2.1
    · rw [h20 b, hc, sw8]; rfl
    · rw [hr b _ (Or.inr (Or.inr (Or.inr a1)))]; exact (hk b).2.2.2 j (by omega) a2
    · rw [hr b _ (Or.inr (Or.inr (Or.inr (by decide))))]; exact h31 b
  have hcS : cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat =
      cS p.sc (X.usageByClass.getD p.sc 0#64).toNat := by unfold cntOf; rw [if_pos hs8]
  have hT0 : ∀ i, sT p.sc i < 256 := fun i => (scriptElfAt _).isLt
  -- ubfiz x0, x20, #2, #8
  refine stR hT5 hlt 0xb0f4 (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 20#5) 62 7) 0x100c0f8#64 0#5
    (fun _ => BitVec.ofNat 64 (4 * sT p.sc 0)) rfl
    (fun b => by
      rw [x_ubfiz2 _ (scriptElfAt (0x560 + 3 * p.sc + 0)) (by rw [(hT5 b).regs]; simp), (hT5 b).pc]; rfl)
    (fun T6 hT6 => ?_)
  -- cmp x0, x2
  refine stF hT6 hlt 0xb0f8 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 2#5) .LSL 0) 0x100c0fc#64
    (fun _ => fsub64 (BitVec.ofNat 64 (4 * sT p.sc 0)) (X.usageByClass.getD p.sc 0#64)) rfl
    (fun b => by simp [(hT6 b).regs, (hT6 b).pc, fsub64, (hk b).2.1]) (fun T7 hT7 => ?_)
  have e0 : (BitVec.ofNat 64 (4 * sT p.sc 0)).toNat = 4 * sT p.sc 0 := by
    rw [BitVec.toNat_ofNat]; have := hT0 0; omega
  by_cases h0 : 4 * sT p.sc 0 ≤ (X.usageByClass.getD p.sc 0#64).toNat
  · refine sBc hT7 hlt 0xb0fc .LS 0x5c#64 0x100c158#64 rfl
      (by rw [Q812CF4.c_ls64, e0, decide_eq_true h0]; rfl) (fun T8 hT8 => ?_)
    refine fin T8 _ 0 (fun b => (hT8 b).weak) (fun b => by simp) (fun b j hj => ?_)
      (by rw [hcS]; unfold cS; rw [if_pos h0])
    rcases hj with rfl | rfl | rfl | h
    · simp
    · simp
    · simp
    · have n0 : j ≠ 0#5 := fun e => by subst e; simp at h
      have n1 : j ≠ 1#5 := fun e => by subst e; simp at h
      have n3 : j ≠ 3#5 := fun e => by subst e; simp at h
      have n20 : j ≠ 20#5 := fun e => by subst e; simp at h
      simp [n0, n1, n3, n20]
  refine sBc hT7 hlt 0xb0fc .LS 0x5c#64 0x100c100#64 rfl
    (by rw [Q812CF4.c_ls64, e0, decide_eq_false h0]; rfl) (fun T8 hT8 => ?_)
  -- ldrb w20, [x3, #1]
  refine sLd (fun b => (hT8 b).weak) hlt 0xb100 .W32 .B8 20#5 (.Offset (.gpr 3#5) 1#64)
    (0x1000560#64 + BitVec.ofNat 64 (3 * p.sc) + BitVec.ofNat 64 1)
    (fun _ => BitVec.setWidth 64 (scriptElfAt (0x560 + 3 * p.sc + 1))) rfl
    (fun b => by simp [(hT8 b).regs]) (fun b => (hb b 1 (by decide)).2)
    (fun b => by have h1 := (hb b 1 (by decide)).1; simp [h1]) (fun T9 hT9 => ?_)
  -- ubfiz x0, x20, #2, #8
  refine stR hT9 hlt 0xb104 (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 20#5) 62 7) 0x100c108#64 0#5
    (fun _ => BitVec.ofNat 64 (4 * sT p.sc 1)) rfl
    (fun b => by
      rw [x_ubfiz2 _ (scriptElfAt (0x560 + 3 * p.sc + 1)) (by rw [(hT9 b).regs]; simp), (hT9 b).pc]; rfl)
    (fun T10 hT10 => ?_)
  -- cmp x2, x0
  refine stF hT10 hlt 0xb108 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 0#5) .LSL 0) 0x100c10c#64
    (fun _ => fsub64 (X.usageByClass.getD p.sc 0#64) (BitVec.ofNat 64 (4 * sT p.sc 1))) rfl
    (fun b => by simp [(hT10 b).regs, (hT10 b).pc, fsub64, (hk b).2.1]) (fun T11 hT11 => ?_)
  have e1 : (BitVec.ofNat 64 (4 * sT p.sc 1)).toNat = 4 * sT p.sc 1 := by
    rw [BitVec.toNat_ofNat]; have := hT0 1; omega
  by_cases h1 : 4 * sT p.sc 1 ≤ (X.usageByClass.getD p.sc 0#64).toNat
  · refine sBc hT11 hlt 0xb10c .CS 0x4c#64 0x100c158#64 rfl
      (by rw [Q812C.c_cs64, e1, decide_eq_true h1]; rfl) (fun T12 hT12 => ?_)
    refine fin T12 _ 1 (fun b => (hT12 b).weak) (fun b => by simp) (fun b j hj => ?_)
      (by rw [hcS]; unfold cS; rw [if_neg h0, if_pos h1])
    rcases hj with rfl | rfl | rfl | h
    · simp
    · simp
    · simp
    · have n0 : j ≠ 0#5 := fun e => by subst e; simp at h
      have n1 : j ≠ 1#5 := fun e => by subst e; simp at h
      have n3 : j ≠ 3#5 := fun e => by subst e; simp at h
      have n20 : j ≠ 20#5 := fun e => by subst e; simp at h
      simp [n0, n1, n3, n20]
  refine sBc hT11 hlt 0xb10c .CS 0x4c#64 0x100c110#64 rfl
    (by rw [Q812C.c_cs64, e1, decide_eq_false h1]; rfl) (fun T12 hT12 => ?_)
  -- ldrb w20, [x3, #2]
  refine sLd (fun b => (hT12 b).weak) hlt 0xb110 .W32 .B8 20#5 (.Offset (.gpr 3#5) 2#64)
    (0x1000560#64 + BitVec.ofNat 64 (3 * p.sc) + BitVec.ofNat 64 2)
    (fun _ => BitVec.setWidth 64 (scriptElfAt (0x560 + 3 * p.sc + 2))) rfl
    (fun b => by simp [(hT12 b).regs]) (fun b => (hb b 2 (by decide)).2)
    (fun b => by have h2 := (hb b 2 (by decide)).1; simp [h2]) (fun T13 hT13 => ?_)
  -- b 0x100c158
  refine stJ hT13 hlt 0xb114 (.b 0x44#64) 0x100c158#64 rfl
    (fun b => by rw [Q812NF.k_x_b, (hT13 b).pc]; rfl) (fun T14 hT14 => ?_)
  refine fin T14 _ 2 hT14 (fun b => by simp) (fun b j hj => ?_)
    (by rw [hcS]; unfold cS; rw [if_neg h0, if_neg h1])
  rcases hj with rfl | rfl | rfl | h
  · simp
  · simp
  · simp
  · have n0 : j ≠ 0#5 := fun e => by subst e; simp at h
    have n1 : j ≠ 1#5 := fun e => by subst e; simp at h
    have n3 : j ≠ 3#5 := fun e => by subst e; simp at h
    have n20 : j ≠ 20#5 := fun e => by subst e; simp at h
    simp [n0, n1, n3, n20]

end

end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP32
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP13): copy of `AllocSlot_GA7` on the v4 chain

Generic-stop copy (stop predicate `Q`), in namespace `Q812AS.VQ`, of the `Q812AS.V4` copy, of `grpD_of`, `grpM_of_K`, `grpPre_of_K` from `AllocSlot_GA7`: alloc_meta's result is now a `V4.PM`
(the old `PM` plus the v4 conjunct `Ex`). Proofs are the originals'.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812L2
open Q812C (TR upd fsub64)
open Q812CF4 (sLd)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : QT}
theorem grpD_of (hK : GrpK k env NI Q) : GrpD k env NI Q := by
  intro p s c X HW M T G hT hN w U P hs8 V hV
  have hsc := c.sc48
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hro := fun b => Q812C.roData_of_loaded (P.ld b)
  have hk := fun b => (hv b).2.1
  have h31 := fun b => (hv b).2.2
  have hu := Q812C.units_le p.sc hsc
  have vT : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j.toNat ≤ 29 → ∃ wT : BitVec 5 → BitVec 64,
      GRM (s b) (aB (s false).sp) p.sc p.req wT ∧ v b j = wT j := fun b j a1 a2 => by
    obtain ⟨wT, hwT⟩ := hT b
    refine ⟨wT, hwT.2, ?_⟩
    rw [(hk b).2.2.2 j a1 a2, (P.post b).2.2.1.1.2.2.2.1 j (by omega) a2, hwT.1.regs]
  have v21 : ∀ b, v b 21#5 = BitVec.ofNat 64 p.sc := fun b => by
    obtain ⟨wT, h1, h2⟩ := vT b 21#5 (by decide) (by decide); rw [h2]; exact h1.2.1
  have v27 : ∀ b, v b 27#5 = BitVec.ofNat 64 (sizeClassUnits p.sc * 16) := fun b => by
    obtain ⟨wT, h1, h2⟩ := vT b 27#5 (by decide) (by decide); rw [h2]; exact h1.2.2.2.2.2.2.2.1
  -- and w1, w21, #3
  refine stR (fun b => (hv b).1) hlt 0xb118 (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 21#5) 0x0000000300000003#64)
    0x100c11c#64 1#5 (fun _ => BitVec.ofNat 64 (p.sc % 4)) rfl
    (fun b => by rw [x_and3 _ p.sc hsc (by rw [((hv b).1).regs]; exact v21 b), ((hv b).1).pc]; rfl)
    (fun T1 hT1 => ?_)
  -- nop
  refine stJ hT1 hlt 0xb11c .nop 0x100c120#64 rfl (fun b => by rw [x_nop, (hT1 b).pc]; rfl)
    (fun T2 hT2 => ?_)
  -- adr x0, med_cnt_tab
  refine stR hT2 hlt 0xb120 (.adr false (.gpr 0#5) 0xffffffffffff4438#64) 0x100c124#64 0#5
    (fun _ => 0x1000558#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT2 b).pc]; rfl)
    (fun T3 hT3 => ?_)
  -- ldrb w20, [x0, w1, sxtw]
  have hb : ∀ b, (U b).mem.read8 (0x1000000#64 + BitVec.ofNat 64 (0x558 + p.sc % 4)) =
      scriptElfAt (0x558 + p.sc % 4) ∧
      (U b).mem.canRead (0x1000000#64 + BitVec.ofNat 64 (0x558 + p.sc % 4)) 1 = true :=
    fun b => ro_byte (hro b) (by omega)
  refine sLd hT3 hlt 0xb124 .W32 .B8 20#5 (.RegOffset (.gpr 0#5) (.gpr 1#5) .SXTW 0)
    (0x1000000#64 + BitVec.ofNat 64 (0x558 + p.sc % 4))
    (fun _ => BitVec.setWidth 64 (scriptElfAt (0x558 + p.sc % 4))) rfl
    (fun b => by
      simp [(hT3 b).regs, upd]
      rw [se32 (p.sc % 4) (by omega)]
      apply BitVec.eq_of_toNat_eq; simp; omega) (fun b => (hb b).2)
    (fun b => by simp [(hb b).1]) (fun T4 hT4 => ?_)
  -- b 0x100c130
  refine stJ hT4 hlt 0xb128 (.b 0x8#64) 0x100c130#64 rfl
    (fun b => by rw [Q812NF.k_x_b, (hT4 b).pc]; rfl) (fun T5 hT5 => ?_)
  have hmT := mT_b (p.sc % 4) (by omega)
  have hmT1 : 0 < mT p.sc := hmT.1
  have hmT2 : mT p.sc ≤ 32 := hmT.2
  have hcnt : cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat =
      hvS (sizeClassUnits p.sc * 16) 6 (hvU (X.usageByClass.getD p.sc 0#64).toNat 6 (mT p.sc)) := by
    unfold cntOf; rw [if_neg (by omega)]; rfl
  refine loopU hlt (v0 := fun b => upd (upd (upd (v b) 1#5 (BitVec.ofNat 64 (p.sc % 4))) 0#5 0x1000558#64)
      20#5 (BitVec.setWidth 64 (scriptElfAt (0x558 + p.sc % 4))))
    (x := X.usageByClass.getD p.sc 0#64) (fun b => by simp [upd, (hk b).2.1]) (fun T6 hT6 => ?_)
    6 (mT p.sc) T5 _ hmT1 (by omega) hmT2 rfl hT5
    (fun b => by unfold upd; rw [if_pos rfl, sw8]; rfl) (fun b j _ _ => rfl)
  obtain ⟨r6, hr6⟩ := Q812CF4.bchoose hT6
  have hU6 := hvU_le (X.usageByClass.getD p.sc 0#64).toNat 6 (mT p.sc)
  -- mov x1, #0xfffff
  refine stR (fun b => (hr6 b).1) hlt 0xb140 (.logicalImm .W64 .ORR (.gpr 1#5) .xzr 0x00000000000fffff#64)
    0x100c144#64 1#5 (fun _ => 0xfffff#64) rfl
    (fun b => by simp [((hr6 b).1).pc]) (fun T7 hT7 => ?_)
  -- b 0x100c14c
  refine stJ hT7 hlt 0xb144 (.b 0x8#64) 0x100c14c#64 rfl
    (fun b => by rw [Q812NF.k_x_b, (hT7 b).pc]; rfl) (fun T8 hT8 => ?_)
  refine loopS hlt (v0 := fun b => upd (r6 b) 1#5 0xfffff#64) (size := sizeClassUnits p.sc * 16)
    (by omega) (fun b => by
      simp [upd, (hr6 b).2.2 27#5 (by decide) (by decide), v27 b])
    (fun b => by simp [upd]) (fun T9 hT9 => ?_)
    6 (hvU (X.usageByClass.getD p.sc 0#64).toNat 6 (mT p.sc)) T8 _ (by omega) (by omega) rfl hT8
    (fun b => by simp [upd, (hr6 b).2.1])
    (fun b j _ _ => rfl)
  obtain ⟨r9, hr9⟩ := Q812CF4.bchoose hT9
  refine hK p s c X HW M T G hT hN w U P T9 (fun b => ⟨r9 b, (hr9 b).1, ⟨?_, ?_, ?_, ?_, fun j a1 a2 => ?_⟩, ?_⟩)
  · rw [(hr9 b).2.2 19#5 (by decide) (by decide)]
    simp [upd, (hr6 b).2.2 19#5 (by decide) (by decide), (hk b).1]
  · rw [(hr9 b).2.2 2#5 (by decide) (by decide)]
    simp [upd, (hr6 b).2.2 2#5 (by decide) (by decide), (hk b).2.1]
  · rw [(hr9 b).2.2 4#5 (by decide) (by decide)]
    simp [upd, (hr6 b).2.2 4#5 (by decide) (by decide), (hk b).2.2.1]
  · rw [(hr9 b).2.1, hcnt]
  · have n0 : j ≠ 0#5 := fun e => by subst e; simp at a1
    have n1 : j ≠ 1#5 := fun e => by subst e; simp at a1
    have n20 : j ≠ 20#5 := fun e => by subst e; simp at a1
    rw [(hr9 b).2.2 j n0 n20]
    simp [upd, n1, (hr6 b).2.2 j n0 n20, n0, n20, (hk b).2.2.2 j (by omega) a2]
  · rw [(hr9 b).2.2 31#5 (by decide) (by decide)]
    simp [upd, (hr6 b).2.2 31#5 (by decide) (by decide), h31 b]

/-- `GrpM` from the obligation at `0x100c158`. -/
theorem grpM_of_K (hK : GrpK k env NI Q) : GrpM k env NI Q :=
  grpM_of (grpS_of hK) (grpD_of hK)

/-- `GrpPre` from the obligation at `0x100c158`. -/
theorem grpPre_of_K (hk : Arm64Ct.KernelOk k) (hK : GrpK k env NI Q) : GrpPre k env NI Q :=
  grpPre_of_M hk (grpM_of_K hK)

end

end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP34
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP15): copy of `AllocSlot_GA9` on the v4 chain

Generic-stop copy (stop predicate `Q`), in namespace `Q812AS.VQ`, of the `Q812AS.V4` copy, of `GrpNC`, `grpNst_of`, `grpPre_of_MC` from `AllocSlot_GA9`: alloc_meta's result is now a `V4.PM`
(the old `PM` plus the v4 conjunct `Ex`). Proofs are the originals'.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812L2
open Q812C (TR upd fsub64)
open Q812CI (sBc t_csel32 deb_read' bf_ok')
open Q812CF4 (sLd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : QT}
theorem grpNst_of (hC : GrpNC k env NI Q) : GrpNst k env NI Q := by
  intro p s c X HW M T G hT hN w U P hside V hV
  have hsc := c.sc48
  have hu := Q812C.units_le p.sc hsc
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hro := fun b => Q812C.roData_of_loaded (P.ld b)
  have u26 : ∀ b, (U b).regs.read 26#5 = 0x1000000#64 := fun b => by
    obtain ⟨wT, hwT⟩ := hT b
    rw [(P.post b).2.2.1.1.2.2.2.1 26#5 (by decide) (by decide), hwT.1.regs]
    exact hwT.2.2.2.2.2.2.2.1
  generalize hcc : c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat = cc at hside hv
  have kj : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 28#5 → v b j = (U b).regs.read j :=
    fun b => (hv b).2.1.2.2.2.2.2.2.2
  have h31 : ∀ b, v b 31#5 = (U b).regs.read 31#5 := fun b => (hv b).2.2.2
  have r26 : ∀ b, v b 26#5 = 0x1000000#64 := fun b => by
    rw [kj b 26#5 (by decide) (by decide) (by decide), u26 b]
  have hn : sizeClassUnits p.sc * 16 * cc = 16 * (sizeClassUnits p.sc * cc) := by
    rw [Nat.mul_right_comm, Nat.mul_comm]
  generalize hq : sizeClassUnits p.sc * cc = q at hn
  rw [hn] at hside
  have k0 : ∀ b, v b 0#5 = BitVec.ofNat 64 (16 * q) := fun b => by
    rw [(hv b).2.1.2.2.2.2.2.2.1, hn]
  have hcl := stc_le q (by omega)
  -- the join at `0x100c508`: `mov w0, w25`
  have join : ∀ (S : Bool → State) (r : Bool → BitVec 5 → BitVec 64) (ps : Bool → Option PState),
      (∀ b, SV (U b) (S b) 0x100c508#64 (aB (s false).sp) (U b).mem (r b) (ps b) (U b).os) →
      (∀ b, r b 25#5 = BitVec.ofNat 64 (sizeToClassFromQ q)) →
      (∀ b, r b 1#5 = BitVec.ofNat 64 (16 * q + 12)) →
      (∀ b (j : BitVec 5), (j = 19#5 ∨ j = 20#5 ∨ j = 28#5 ∨
        (21 ≤ j.toNat ∧ j.toNat ≤ 29 ∧ j ≠ 25#5)) → r b j = v b j) →
      (∀ b, r b 31#5 = (U b).regs.read 31#5) →
      TR k s S (Q p s) := by
    intro S r ps hS r25 r1 rk r31
    have e : ((BitVec.ofNat 64 (sizeToClassFromQ q)).setWidth 32).setWidth 64 =
        BitVec.ofNat 64 (sizeToClassFromQ q) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    refine stR hS hlt 0xb508 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 25#5) .LSL 0) 0x100c50c#64 0#5
      (fun _ => BitVec.ofNat 64 (sizeToClassFromQ q)) rfl
      (fun b => by rw [x_movw _ _ _ rfl rfl, (hS b).regs, r25 b, e, (hS b).pc]; rfl) (fun W hW => ?_)
    refine hC p s c X HW M T G hT hN w U P (by rw [hcc, hq]; omega) W
      (fun b => ⟨_, (hW b).weak, ?_, by simp [upd, r31 b]⟩)
    rw [hcc]; unfold KR4; rw [hq]
    have k19 := (hv b).2.1.1
    have k20 := (hv b).2.1.2.2.2.1
    have k28 := (hv b).2.1.2.2.2.2.1
    refine ⟨by simp [upd, rk b 19#5 (Or.inl rfl), k19], by simp [upd, rk b 20#5 (Or.inr (Or.inl rfl)), k20],
      by simp [upd, rk b 28#5 (Or.inr (Or.inr (Or.inl rfl))), k28], by simp [upd, r1 b], by simp [upd],
      by simp [upd, r25 b], fun j a1 a2 a3 a4 => ?_⟩
    have n0 : j ≠ 0#5 := fun e => by subst e; simp at a1
    simp [upd, n0, rk b j (Or.inr (Or.inr (Or.inr ⟨a1, a2, a3⟩))), kj b j a1 a2 a4]
  -- cmp x0, #0x90
  refine stF (fun b => (hv b).1) hlt 0xb488 (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0x090#12 false)
    0x100c48c#64 (fun _ => fsub64 (BitVec.ofNat 64 (16 * q)) (BitVec.setWidth 64 0x090#12)) rfl
    (fun b => by simp [((hv b).1).regs, ((hv b).1).pc, fsub64, k0 b]) (fun T1 hT1 => ?_)
  -- add x1, x0, #0xc
  refine stR hT1 hlt 0xb48c (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 0#5) 0x00c#12 false) 0x100c490#64 1#5
    (fun _ => BitVec.ofNat 64 (16 * q + 12)) rfl
    (fun b => by
      rw [x_addc _ 1#5 0#5 0x00c#12 (16 * q) 12 rfl (by omega) (by rw [(hT1 b).regs, k0 b]) rfl rfl,
        (hT1 b).pc]; rfl) (fun T2 hT2 => ?_)
  -- lsr x25, x0, #4
  refine stR hT2 hlt 0xb490 (.bitfield .W64 .UBFM (.gpr 25#5) (.gpr 0#5) 4 63) 0x100c494#64 25#5
    (fun _ => BitVec.ofNat 64 q) rfl
    (fun b => by
      rw [x_lsrN4 _ 25#5 0#5 (16 * q) (by omega) (by rw [(hT2 b).regs]; simp [upd, k0 b]) rfl rfl,
        (hT2 b).pc, show 16 * q / 16 = q by omega]; rfl) (fun T3 hT3 => ?_)
  have e90 : (BitVec.ofNat 64 (16 * q)).toNat = 16 * q := by simp; omega
  by_cases hsm : q ≤ 9
  · refine sBc hT3 hlt 0xb494 .LS 0x74#64 0x100c508#64 rfl
      (by rw [Q812CF4.c_ls64, e90, decide_eq_true (by simp; omega)]; rfl) (fun T4 hT4 => ?_)
    refine join T4 _ _ hT4 (fun b => ?_) (fun b => by simp [upd]) (fun b j hj => ?_)
      (fun b => by simp [upd, h31 b])
    · have : sizeToClassFromQ q = q := by unfold sizeToClassFromQ; rw [if_pos hsm]
      simp [upd, this]
    · rcases hj with rfl | rfl | rfl | ⟨a1, a2, a3⟩
      · simp [upd]
      · simp [upd]
      · simp [upd]
      · have n1 : j ≠ 1#5 := fun e => by subst e; simp at a1
        simp [upd, n1, a3]
  refine sBc hT3 hlt 0xb494 .LS 0x74#64 0x100c498#64 rfl
    (by rw [Q812CF4.c_ls64, e90, decide_eq_false (by simp; omega)]; rfl) (fun T4 hT4' => ?_)
  have hT4 := fun b => (hT4' b).weak
  clear hT4'
  refine nstBig (u := q + 1) hT4 hlt hro (by omega) (by omega) (fun b => by simp [upd])
    (fun b => by simp [upd, r26 b]) (fun T' r ps' hT' r25 rk => ?_)
  refine join T' r ps' hT' (fun b => by rw [r25 b, stc_big q (by omega) (by omega)])
    (fun b => by rw [rk b 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [upd])
    (fun b j hj => ?_)
    (fun b => by
      rw [rk b 31#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [upd, h31 b])
  have hj' : j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 25#5 := by
    rcases hj with rfl | rfl | rfl | ⟨a1, a2, a3⟩
    · decide
    · decide
    · decide
    · refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, a3⟩ <;>
        (subst e; simp at a1)
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n25⟩ := hj'
  rw [rk b j n0 n2 n3 n4 n5 n6 n25]
  simp [upd, n1, n25]

end


end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP35
/-!
# q812 `alloc_slot` (Brief T, nested path, `GSK` variant of AllocSlot_NP16): copy of `AllocSlot_GA10`'s reductions on the v4 chain

Generic-stop copy (stop predicate `Q`), in namespace `Q812AS.VQ`, of the `Q812AS.V4` copy, of `GrpIn`, `grpNC_of`, `V4.K.GrpChoose`–`V4.K.GrpChoose7` and their
reductions from `AllocSlot_GA10` (alloc_meta's result a `V4.PM`; the helper lemmas `nestCall_mk`,
`stk_V`, `m_pub`, `inner_phys`, `inner_va` are the originals, applied to `P.toPM`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK

open Q812L2
open Q812C (TR upd)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : QT}
theorem grpNC_of (hI : GrpIn k env NI Q) : GrpNC k env NI Q := by
  intro p s c X HW M T G hT hN w U P hside V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  refine stR (fun b => (hv b).1) hlt 0xb50c (.bl 0xfffffffffffff918#64) 0x100be24#64 30#5
    (fun _ => 0x100c510#64) rfl (fun b => by rw [x_bl, ((hv b).1).pc]; rfl) (fun W hW => ?_)
  refine hI p s c X HW M T G hT hN w U P hside W (fun b => ⟨_, hW b, ?_, by simp [upd], by simp [upd, (hv b).2.2]⟩)
  obtain ⟨k19, k20, k28, k1, k0, k25, kj⟩ := (hv b).2.1
  refine ⟨by simp [upd, k19], by simp [upd, k20], by simp [upd, k28], by simp [upd, k1], by simp [upd, k0],
    by simp [upd, k25], fun j a1 a2 a3 a4 => ?_⟩
  have n30 : j ≠ 30#5 := fun e => by subst e; simp at a2
  simp [upd, n30, kj j a1 a2 a3 a4]


/-- The nested path from the choice of the inner parameter. -/
theorem grpIn_of (hC : V4.K.GrpChoose env NI) : GrpIn k env NI Q := by
  intro p s c X HW M T G hT hN w U P hside V hV
  obtain ⟨p', hsc, hpre, hlow, hni⟩ := hC p s c X HW M T G hT w U P hside V hV
  exact hN p' V (nestCall_mk c G.toGS hT P.toPM hside
    (fun b => (hV b).elim fun v h => ⟨v, h.1, h.2.1, h.2.2.1⟩) p' hsc hpre hlow) hni

end

end Q812AS.VK
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP37
/-!
# q812 `alloc_slot` (Brief T): the nested path's ring and `meta_area` facts across the inner call

From the outer data `V4.K.NIvK` (with `GSK`), the inner call `NestCall` and its `Ext`:
- `ring_sc_empty`: ring `p.sc` of the inner output is empty (`GS.emp`, alloc_meta keeps the rings,
  the inner call keeps the rings below its class `p'.sc > p.sc`): `NL.hring`;
- `rings_below`: the rings below `p.sc` at the inner entry are `p.st`'s (`GSK.keep`, alloc_meta);
- `groups_grow`: `p.st.groups.length ≤ p'.st.groups.length`;
- `meta_kept`: no `meta_area` page carved in the chain when `slotDepth p.sc` metas were ready
  (alloc_meta takes a ready one, so `slotDepth p'.sc` remain for the inner call): the `hma` of
  `ext_ni`.
Together with `ext_ni` (NP25) these give the outer call's `Ext`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

section
variable {env : HeapEnv} {p p' : MArgs} {s T : Bool → State} {w : MOut}

/-- The facts of `NIvK` used here. -/
theorem nivk_facts (hni : V4.K.NIvK env p s p' T) :
    ∃ (X : MallocngState) (w0 : MOut),
      X.metaAreas = p.st.metaAreas ∧ X.freeMetaRing = p.st.freeMetaRing ∧
      X.availMetaCount = p.st.availMetaCount ∧ X.groups.length = p.st.groups.length ∧
      X.activeRings.getD p.sc [] = [] ∧
      (∀ c, c ≠ p.sc → X.activeRings.getD c [] = p.st.activeRings.getD c []) ∧
      101 * X.metaAreas.length = X.groups.length + X.freeMetaRing.length + X.availMetaCount + p.fl.length ∧
      w0.st.groups = X.groups ∧ w0.st.activeRings = X.activeRings ∧
      101 * w0.st.metaAreas.length =
        X.groups.length + w0.st.freeMetaRing.length + w0.st.availMetaCount + (p.fl.length + 1) ∧
      X.metaAreas.length ≤ w0.st.metaAreas.length ∧
      (X.metaAreas.length < w0.st.metaAreas.length →
        101 * X.metaAreas.length < X.groups.length + (p.fl.length + 1)) ∧
      p'.st = w0.st := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  have A := (P.post false).2.2
  obtain ⟨f, ar, hf, hX⟩ := G.gm
  have hgm : X.metaAreas = p.st.metaAreas ∧ X.freeMetaRing = p.st.freeMetaRing ∧
      X.availMetaCount = p.st.availMetaCount ∧ X.groups.length = p.st.groups.length := by
    subst hX; exact ⟨rfl, rfl, rfl, by simp [Q812NF.stM]⟩
  have hg := A.2.2.2.2.2.2.1
  have mg := A.2.2.2.2.1
  refine ⟨X, w0, hgm.1, hgm.2.1, hgm.2.2.1, hgm.2.2.2, G.emp, G.keep, ?_, hg.1, hg.2.1, ?_, mg.2.2.2.1, ?_, e4⟩
  · exact (G.body false).2.2.2.2.2.2.2.2.2.1
  · have := A.2.2.2.1.2.2.2.2.2.2.2.2.2.1
    rw [hg.1, List.length_append, List.length_singleton] at this; exact this
  · intro h; have := mg.2.2.2.2.2.1 h
    rw [hg.1, List.length_append, List.length_singleton] at this; exact this

theorem rings_below (hni : V4.K.NIvK env p s p' T) :
    ∀ c, c < p.sc → p'.st.activeRings.getD c [] = p.st.activeRings.getD c [] := by
  obtain ⟨X, w0, -, -, -, -, -, hk, -, -, hr, -, -, -, he⟩ := nivk_facts hni
  intro c hc
  rw [he, hr]; exact hk c (by omega)

theorem groups_grow (hni : V4.K.NIvK env p s p' T) : p.st.groups.length ≤ p'.st.groups.length := by
  obtain ⟨X, w0, -, -, -, hl, -, -, -, hg, -, -, -, -, he⟩ := nivk_facts hni
  rw [he, hg, hl]; exact Nat.le_refl _

theorem ring_sc_empty (hni : V4.K.NIvK env p s p' T) (hlt : p.sc < p'.sc) (hx : Ext p' w) :
    w.st.activeRings.getD p.sc [] = [] := by
  obtain ⟨X, w0, -, -, -, -, he0, -, -, -, hr, -, -, -, he⟩ := nivk_facts hni
  rw [hx.1 p.sc hlt, he, hr, he0]

theorem meta_kept (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T) (hx : Ext p' w) :
    metaShort p.st (slotDepth p.sc) = false → w.st.metaAreas.length = p.st.metaAreas.length := by
  intro hms
  obtain ⟨X, w0, hm, hf, ha, -, -, -, e1, -, -, e2, n1, n3, he⟩ := nivk_facts hni
  have hR : slotDepth p.sc ≤ p.st.freeMetaRing.length + p.st.availMetaCount := by
    have : metaShort p.st (slotDepth p.sc) =
        decide (p.st.freeMetaRing.length + p.st.availMetaCount < slotDepth p.sc) := rfl
    rw [this] at hms
    have := of_decide_eq_false hms
    omega
  have hd1 : 1 ≤ slotDepth p.sc := by unfold slotDepth; omega
  rw [hf, ha] at e1
  have heq : X.metaAreas.length = w0.st.metaAreas.length := by
    rcases Nat.lt_or_ge X.metaAreas.length w0.st.metaAreas.length with h | h
    · have := n3 h; omega
    · omega
  have hdep := N.dep
  have hms' : metaShort p'.st (slotDepth p'.sc) = false := by
    have : metaShort p'.st (slotDepth p'.sc) =
        decide (p'.st.freeMetaRing.length + p'.st.availMetaCount < slotDepth p'.sc) := rfl
    rw [this, he]
    apply decide_eq_false
    omega
  rw [hx.2.1 hms', he, ← heq, hm]

theorem sc_lt_inner (c : SC env p s) (hni : V4.K.NIvK env p s p' T) : p.sc < p'.sc := by
  obtain ⟨X, HW, M, T0, w0, U, G, hT0, P, hside, hV, e1, -⟩ := hni
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  rw [e1]; exact (nest_arith p.sc _ c.sc48 h').1

/-- The outer call's `Ext` on the nested path. -/
theorem ext_nest (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T) (hx : Ext p' w)
    {g : GroupDesc} {idx off preq lastIdx : Nat} {cm : BitVec 64}
    (L : NL w.st g idx off preq p.sc lastIdx cm) {w' : MOut}
    (hw' : w'.st = niS w.st g idx off preq p.sc lastIdx cm) : Ext p w' :=
  ext_ni L hx (Nat.le_of_lt (sc_lt_inner c hni)) rfl (rings_below hni) (groups_grow hni) rfl hw'
    (meta_kept N hni hx)

/-- `NL.hring` on the nested path. -/
theorem hring_nest (c : SC env p s) (hni : V4.K.NIvK env p s p' T) (hx : Ext p' w) :
    ∀ h : p.sc < w.st.activeRings.length, w.st.activeRings[p.sc]'h = [] := by
  intro h
  have := ring_sc_empty hni (sc_lt_inner c hni) hx
  simpa [List.getD_eq_getElem?_getD, h] using this

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP39
/-!
# q812 `alloc_slot` (Brief T): the parent group's `meta` and `ctx` reads for `NestMem`

`parentFacts`: for a group `g` of a represented pure state (`CtxRep`, `meta->mem` and the flags
word of `GroupRep`, `RoData`),
at the head of ring `j = g.sc < 48`: `ctx.active[j] = g.metaAddr` (`NestMem.hA`),
`ctx.mmap_counter` (`hC`), the flags word, byte and half-word at `meta + 0x20` (`hF`, `hr8`, `hr16`,
values `Q812C.zF`, `zF8`, `zF16`), the `size_classes` read (`ht`, value `zU`), `meta->mem`
(`hG`), and the inlined `get_stride` value: `strN (zF g) (zF8 g) (zU g) = g.stride` (`eZ`).
These are the `nestPre` fields of `NestMem` on the recursive call's return memory, with
`g` the group of the inner call's claim (`ClaimOk`: head of ring `p'.sc`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

theorem parentFacts {m : Memory} {st : MallocngState} {g : GroupDesc} (hsi : StateInv st)
    (hctx : CtxRep m st) (gMem : U64At m (g.metaAddr + 16#64) g.groupAddr)
    (gFl : U64At m (g.metaAddr + 32#64) (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))
    (hro : Q812C.RoData m) (hg : g ∈ st.groups) {j : Nat}
    (hj : j < 48) (hgsc : g.sc = j) (hhd : (st.activeRings.getD j []).head? = some g.groupId)
    (hmp : g.mapPages ≤ 264) :
    U64At m (aAd j) g.metaAddr ∧
    U32At m (mallocCtxAddr + 0xc#64) (BitVec.ofNat 32 st.mmapCounter) ∧
    U64At m (g.metaAddr + 0x20#64) (Q812C.zF g) ∧
    (m.read8 (g.metaAddr + 0x20#64) = Q812C.zF8 g ∧ m.canRead (g.metaAddr + 0x20#64) 1 = true) ∧
    (m.read16 (g.metaAddr + 0x20#64) = Q812C.zF16 g ∧ m.canRead (g.metaAddr + 0x20#64) 2 = true) ∧
    (m.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) = Q812C.zU g ∧
      m.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) 2 = true) ∧
    U64At m (g.metaAddr + 0x10#64) g.groupAddr ∧
    Q812Re.strN (Q812C.zF g) (Q812C.zF8 g) (Q812C.zU g) = g.stride := by
  have hwf := si_wf hsi g hg
  obtain ⟨_, _, _, _, _, hli32, _, hfre, _⟩ := hwf
  have hFl : U64At m (g.metaAddr + 0x20#64) (Q812C.zF g) := gFl
  obtain ⟨rF16, cF16, rF8, cF8⟩ := Q812C.u64_low hFl
  have hfl : (Q812C.zF g).toNat = g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096 := by
    unfold Q812C.zF; rw [hfre]; exact Q812C.toNat_pack _ _ _ (by omega)
  have hsc48 : g.sc < 48 := by omega
  have hF16 : (Q812C.zF16 g).toNat = (Q812C.zF g).toNat % 65536 := Q812C.f16_toNat _
  have hsc : (Q812C.zF16 g).toNat / 64 % 64 = g.sc := by rw [hF16, hfl]; omega
  have hF8 : (Q812C.zF8 g).toNat = (Q812C.zF g).toNat % 256 := by
    unfold Q812C.zF8; simp [BitVec.extractLsb'_toNat]
  have hmp' : (Q812C.zF g).toNat / 4096 = g.mapPages := by rw [hfl]; omega
  have hli8 : (Q812C.zF8 g).toNat % 32 = g.lastIdx := by rw [hF8, hfl]; omega
  have hU : (Q812C.zU g).toNat = sizeClassUnits g.sc := by
    unfold Q812C.zU; simp; have := (Q812C.units_le _ hsc48).2; omega
  refine ⟨?_, hctx.2.2.1, hFl, ⟨rF8, cF8⟩, ⟨rF16, cF16⟩, ?_, gMem, ?_⟩
  · have := hctx.2.2.2.2.2.2.2.2.2.2.2.1 j hj
    rw [Q812CI.ahm_eq hsi hg hhd] at this
    exact this
  · rw [hsc]; exact Q812C.table_read hro hsc48
  · unfold Q812Re.strN; rw [hmp', hli8, hU]
    unfold GroupDesc.stride groupStride
    rw [if_pos hsc48]
    by_cases hc : g.mapPages ≠ 0 ∧ g.lastIdx = 0
    · rw [if_pos hc, if_pos (by simp; omega)]
    · rw [if_neg hc, if_neg (by simp; omega)]; unfold sizeClassStride UNIT; omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP40
/-!
# q812 `alloc_slot` (Brief T): the parent slot's facts for `nestEnframe`

`slotFacts`: for the slot `idx` the inner call claimed in group `g` (`Q812CI.GF`, the claimed
state `clS st g.groupId idx` represented): its first header byte is zero (`NestMem.hz`), its bytes
are read-write (`hrw`), the stride is a multiple of 16 and at most 264 pages (`hZ16`, `hZ`, `hrem`),
the slot lies inside the address space (`hGb`) and away from `meta->mem` (`hMT`). As in
`Q812CI.finishM` (malloc's claim) for the same `enframe`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA regA_in free_z top_cl cl_mem clG clG_slots clG_addr clG_stride clS stride16)

theorem slotFacts {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {s : State}
    (hrep : MRep s (clS st g.groupId idx)) (hsc : g.sc < 48) (hmp : g.mapPages ≤ 264) :
    s.mem.read8 (tA g.groupAddr g.stride idx 0) = 0#8 ∧
    (∀ c, c < g.stride → IsRw s.mem (tA g.groupAddr g.stride idx c)) ∧
    g.stride % 16 = 0 ∧ g.stride ≤ 264 * 4096 ∧
    g.groupAddr.toNat + 12 + idx * g.stride + g.stride < 2 ^ 64 ∧
    (∀ c, c < g.stride → ∀ y, y < 8 → g.metaAddr + 0x10#64 + BitVec.ofNat 64 y ≠
      tA g.groupAddr g.stride idx c) := by
  have F := X.F
  have hrl := X.reg_lt
  have hbd := F.bound
  have hreg : ∀ c', c' < g.stride → Q812Rq.InReg g idx (tA g.groupAddr g.stride idx c') :=
    fun c' hc => regA_in ⟨c', hc, rfl⟩
  obtain ⟨h, hs'⟩ := X.hfree
  refine ⟨?_, fun c' hc => Q812Rq.rw_top hrep (top_cl.2 (X.top (hreg c' hc))), stride16 g, ?_, by omega,
    fun c' hc y hy e => X.noMeta (hreg c' hc) ?_⟩
  · have hgr : GroupRep s.mem (clG g.groupId idx g) := hrep.2.2.2.1 _ (cl_mem X.hg)
    have hidx' : idx < (clG g.groupId idx g).slots.length := by rw [clG_slots]; exact X.hidx
    have := free_z hgr hidx' (h := h) (by simp only [clG_slots]; exact hs')
    rwa [clG_addr, clG_stride] at this
  · have := F.top
    unfold GroupDesc.stride groupStride at *
    rw [if_pos hsc] at *
    split
    · omega
    · have : ∀ c', c' < 48 → sizeClassStride c' ≤ 264 * 4096 := by decide
      exact this _ hsc
  · rw [← e, BitVec.add_assoc, show (0x10#64 : BitVec 64) + BitVec.ofNat 64 y = BitVec.ofNat 64 (16 + y) by
      apply BitVec.eq_of_toNat_eq; simp]
    exact Q812Rq.metaIn X.hsi X.hg (by omega)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP41
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s `nestPre`/`nestEnframe` fields from the inner `SPost`

- `ctx_uncl`: `CtxRep` of the claimed state gives `CtxRep` of the state (`activeHead_cl`).
- `innerRep`: the inner call's `SPost` unpacked: its group `g` (`ClaimOk`), `Q812CI.GF` for the
  claimed slot, `MRep` of the claimed state, `CtxRep`, `meta->mem` and the flags word, `FlightOk`.
- **`nestPreMem`**: on the return memory of the recursive call, every `NestMem` field read by
  `nestPre` and `nestEnframe` that depends on the pure state only (`hidx`, `hro`, `hC`, `hA`,
  `hr8`, `hr16`, `hF`, `ht`, `hG`, `hz`, `hrw`, `hZ16`, `hZ`, `hrem`, `hGb`, `hMT`, `eZ`), with
  `MT = g.metaAddr`, `F = zF g`, `F8 = zF8 g`, `F16 = zF16 g`, `U' = zU g`, `G = g.groupAddr`,
  `Z = g.stride`, `Cw = w.st.mmapCounter`. Left for `NestBridge`: `hb3`/`hh` (the slot's header
  bytes, equal in both runs), `hreq` (`16 * size_classes[j] ≤ g.stride`: `g` not trimmed, as `j < 27`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA clG clS cl_mem clG_meta clG_addr clG_li clG_fr clG_sc clG_mp)

theorem ctx_uncl {m : Memory} {st : MallocngState} {gid idx : Nat} (h : CtxRep m (clS st gid idx)) :
    CtxRep m st := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, fun sc hsc => ?_, c13, c14, c15, c16, c17, c18,
    c19, c20⟩
  have := c12 sc hsc
  rwa [show clS st gid idx = { st with groups := st.groups.map (clG gid idx) } from rfl,
    Q812CI.activeHead_cl] at this

/-- The inner call's postcondition, unpacked. -/
theorem innerRep {env : HeapEnv} {p' : MArgs} {w : MOut} {s₀ s : State} (h : SPost env p' w s₀ s) :
    ∃ g, w.st.groups[w.gPos]? = some g ∧ g.sc = p'.sc ∧
      (w.st.activeRings.getD p'.sc []).head? = some g.groupId ∧
      p'.req + 4 ≤ g.stride ∧ MExtraExcept w.st g.groupId ∧ g.availMask.getLsbD w.idx = true ∧
      GF env w.st w.rs p'.L g w.idx ∧ MRep s (clS w.st g.groupId w.idx) ∧ CtxRep s.mem w.st ∧
      U64At s.mem (g.metaAddr + 16#64) g.groupAddr ∧
      U64At s.mem (g.metaAddr + 32#64) (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∧
      FlightOk w.st p'.fl := by
  obtain ⟨-, -, hsi, -, hB, -, hc⟩ := h
  obtain ⟨g, hgp, hg, hsc, hidx, ⟨hh, hs⟩, hbit, hreq, hx, hhd⟩ := claim_facts hc
  rw [Q812CI.claim_eq hgp (si_ids hsi)] at hB
  obtain ⟨hrep, hsep, habs, -, -, -, -, -, -, -, hfl, -⟩ := Q812CI.mbody_cl.1 hB
  have hs' : g.slots[w.idx] = .free hh := by
    rw [List.getElem?_eq_getElem hidx] at hs; exact Option.some.inj hs
  have X : GF env w.st w.rs p'.L g w.idx := ⟨hsi, hsep, habs, hg, hidx, ⟨hh, hs'⟩⟩
  have hgr : GroupRep s.mem (clG g.groupId w.idx g) := hrep.2.2.2.1 _ (cl_mem hg)
  refine ⟨g, hgp, hsc, hhd, hreq, hx, hbit, X, hrep, ctx_uncl hrep.1, ?_, ?_, hfl⟩
  · have := hgr.2.2.1; rwa [clG_meta, clG_addr] at this
  · have := hgr.2.2.2.2.2.1; rwa [clG_meta, clG_li, clG_fr, clG_sc, clG_mp] at this

/-- The pure-state fields of `NestMem` read by `nestPre` and `nestEnframe`, on the return memory. -/
theorem nestPreMem {env : HeapEnv} {p' : MArgs} {w : MOut} {T U : Bool → State}
    (h4 : ∀ b, SPost env p' w (T b) (U b)) (hld : ∀ b, ImageLoaded (U b)) (hj : p'.sc < 48) :
    ∃ g : GroupDesc, w.st.groups[w.gPos]? = some g ∧ g.sc = p'.sc ∧ MExtraExcept w.st g.groupId ∧
      GF env w.st w.rs p'.L g w.idx ∧ FlightOk w.st p'.fl ∧ p'.req + 4 ≤ g.stride ∧
      w.idx < 32 ∧
      (∀ b, Q812C.RoData (U b).mem) ∧
      (∀ b, U32At (U b).mem (mallocCtxAddr + 0xc#64) (BitVec.ofNat 32 w.st.mmapCounter)) ∧
      (∀ b, U64At (U b).mem (aAd p'.sc) g.metaAddr) ∧
      (∀ b, (U b).mem.read8 (g.metaAddr + 0x20#64) = Q812C.zF8 g ∧
        (U b).mem.canRead (g.metaAddr + 0x20#64) 1 = true) ∧
      (∀ b, (U b).mem.read16 (g.metaAddr + 0x20#64) = Q812C.zF16 g ∧
        (U b).mem.canRead (g.metaAddr + 0x20#64) 2 = true) ∧
      (∀ b, U64At (U b).mem (g.metaAddr + 0x20#64) (Q812C.zF g)) ∧
      (∀ b, (U b).mem.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) =
          Q812C.zU g ∧
        (U b).mem.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * ((Q812C.zF16 g).toNat / 64 % 64))) 2 = true) ∧
      (∀ b, U64At (U b).mem (g.metaAddr + 0x10#64) g.groupAddr) ∧
      (∀ b, (U b).mem.read8 (tA g.groupAddr g.stride w.idx 0) = 0#8) ∧
      (∀ b c, c < g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c)) ∧
      g.stride % 16 = 0 ∧ g.stride < 2 ^ 60 ∧ (∀ n, g.stride - 4 - n < 2 ^ 31) ∧
      g.groupAddr.toNat + 12 + w.idx * g.stride + g.stride < 2 ^ 64 ∧
      (∀ c, c < g.stride → ∀ y, y < 8 → g.metaAddr + 0x10#64 + BitVec.ofNat 64 y ≠
        tA g.groupAddr g.stride w.idx c) ∧
      g.stride = Q812Re.strN (Q812C.zF g) (Q812C.zF8 g) (Q812C.zU g) := by
  obtain ⟨g, hgp, hsc, hhd, hreq, hx, hbit, X, hrep0, hctx0, gM0, gF0, hfl⟩ := innerRep (h4 false)
  have hg := X.hg
  have hsc48 : g.sc < 48 := by omega
  have hmp : g.mapPages ≤ 264 := hx.2.2.1 g hg hsc48
  -- the same group in both runs (the pure state is shared)
  have R : ∀ b, MRep (U b) (clS w.st g.groupId w.idx) ∧ CtxRep (U b).mem w.st ∧
      U64At (U b).mem (g.metaAddr + 16#64) g.groupAddr ∧
      U64At (U b).mem (g.metaAddr + 32#64) (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) := by
    intro b
    obtain ⟨g', hgp', -, -, -, -, -, -, hrep, hctx, gM, gF, -⟩ := innerRep (h4 b)
    rw [hgp] at hgp'
    cases hgp'
    exact ⟨hrep, hctx, gM, gF⟩
  have P := fun b => parentFacts X.hsi (R b).2.1 (R b).2.2.1 (R b).2.2.2
    (Q812C.roData_of_loaded (hld b)) hg hj hsc hhd hmp
  have S := fun b => slotFacts X (R b).1 hsc48 hmp
  refine ⟨g, hgp, hsc, hx, X, hfl, hreq, X.idx32, fun b => Q812C.roData_of_loaded (hld b),
    fun b => (P b).2.1, fun b => (P b).1, fun b => (P b).2.2.2.1, fun b => (P b).2.2.2.2.1,
    fun b => (P b).2.2.1, fun b => (P b).2.2.2.2.2.1, fun b => (P b).2.2.2.2.2.2.1, fun b => (S b).1,
    fun b => (S b).2.1, (S false).2.2.1, by have := (S false).2.2.2.1; omega,
    fun n => by have := (S false).2.2.2.1; omega, (S false).2.2.2.2.1, (S false).2.2.2.2.2,
    ((P false).2.2.2.2.2.2.2).symm⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP42
/-!
# q812 `alloc_slot` (Brief T): the parent slot is a whole class-size slot (`NestMem.hreq`)

`stc_small`: a nested group's class (`size * cnt + 16 ≤ 2048`, so `q < 128`) is below 27;
`stride_class`: a group of a class below 27 is not trimmed (`StateInv`'s last conjunct), so its
stride is the class size `16 * size_classes[sc]`; `inner_lt27`: the inner class of the nested path
is below 27. Hence `enframe`'s `n = 16 * size_classes[j] - 4` fits the parent slot: `hreq_nest`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

theorem stc_small : ∀ q, q < 128 → sizeToClassFromQ q < 27 := by
  decide +kernel

theorem stride_class {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (hsc : g.sc < 27) : g.stride = 16 * sizeClassUnits g.sc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c28⟩ := hsi
  have h3 := c28.2.2.1 g hg (by omega)
  unfold GroupDesc.stride groupStride
  rw [if_pos (show g.sc < 48 by omega)]
  split
  · rename_i hc
    exfalso
    simp at hc
    have := h3 hc.1 hc.2
    omega
  · unfold sizeClassStride UNIT; omega

theorem inner_lt27 {env : HeapEnv} {p p' : MArgs} {s T : Bool → State} (c : SC env p s)
    (hni : V4.K.NIvK env p s p' T) : p'.sc < 27 := by
  obtain ⟨X, HW, M, T0, w0, U, G, hT0, P, hside, hV, e1, -⟩ := hni
  rw [e1]
  apply stc_small
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  have : sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat * 16 + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm]; exact h'
  omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP44
/-!
# q812 `alloc_slot` (Brief T): alloc_meta's `meta` across the recursive call

The nested group's `meta` `mA` (alloc_meta's result, the last `meta` in flight `p'.fl`) is in no
call's footprint while in flight:
- `flight_frame`: a byte of a `meta` slot in flight keeps its permission, VM metadata and value
  across a call with `MCallPost` (it is in a `meta_area` page: not static, image, stack or `errno`);
- `bytes_keep`: `BytesAt` across such a frame;
- **`nestMeta`**: at the recursive call's return, in both runs, `x19 = mA`, `p'.fl = p.fl ++ [mA]`,
  `mA->prev = mA->next = 0` (alloc_meta's post), its 40 bytes read-write.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

/-- A byte of a `meta` slot in flight lies in a `meta_area` page (copy of `Q812AS.flight_meta`). -/
theorem fl_meta {st : MallocngState} (hsi : StateInv st) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {a : BitVec 64} (h : InFlight fl a) : InMetaArea st a := by
  obtain ⟨f, hf, hr⟩ := h
  obtain ⟨⟨ma, hma, k, hk, rfl⟩, -, -⟩ := hfl.2 f hf
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  refine ⟨ma, hma, ?_⟩
  unfold InRange at hr ⊢
  rw [toNat_add_ofNat _ _ (by omega)] at hr
  omega

/-- A `meta_area` byte is read-write (copy of `Q812NF.meta_rw'`). -/
theorem ma_rw {m : Memory} {X : MallocngState} (h : ∀ ma ∈ X.metaAreas, MetaAreaRep m X.secret ma)
    {a : BitVec 64} (ha : InMetaArea X a) : IsRw m a := by
  obtain ⟨ma, hma, hr⟩ := ha
  have := (h ma hma).1 (a.toNat - ma.base.toNat) (by unfold InRange at hr; omega)
  have e : ma.base + BitVec.ofNat 64 (a.toNat - ma.base.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    unfold InRange at hr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (show a.toNat - ma.base.toNat < 2 ^ 64 by omega)]
    rw [show ma.base.toNat + (a.toNat - ma.base.toNat) = a.toNat by omega]
    exact Nat.mod_eq_of_lt a.isLt
  rwa [e] at this

/-- `errno` lies in the image (copy of `Q812C.errno_image`). -/
theorem errno_img {a : BitVec 64} (h : InErrno a) : InImage a := by
  unfold InErrno InRange at h; unfold InImage InRange
  have e1 : errnoAddr.toNat = 0x10110ac := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

theorem flight_frame {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {lo : BitVec 64} {s₀ s : State}
    (hc : MCallPost env L st rs fl lo s₀ s) (hsi : StateInv st) (hsep : MSep env st rs)
    (hfl : FlightOk st fl) (hrep : ∀ ma ∈ st.metaAreas, MetaAreaRep s₀.mem st.secret ma)
    (hstk : ∀ a, stackBelow lo s₀.sp a → env.others a) {a : BitVec 64}
    (ha : InFlight fl a) :
    s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a ∧ s.mem.read8 a = s₀.mem.read8 a := by
  have hm := fl_meta hsi hfl ha
  have hs := hsep.1 a (Or.inr (Or.inl hm))
  apply hc.2.1 a
  rintro (⟨-, -, hf⟩ | h | ⟨hn, -⟩ | h | h)
  · exact hf ha
  · exact hs.2.2.2 (heapStatic_image h)
  · have := (ma_rw hrep hm).1; rw [this] at hn; cases hn
  · exact hs.2.2.1 (hstk a h)
  · exact hs.2.2.2 (errno_img h)

theorem bytes_keep {m₀ m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m₀ a bs)
    (hk : ∀ i, i < bs.length → m.perm (a + BitVec.ofNat 64 i) = m₀.perm (a + BitVec.ofNat 64 i) ∧
      m.vmMeta (a + BitVec.ofNat 64 i) = m₀.vmMeta (a + BitVec.ofNat 64 i) ∧
      m.read8 (a + BitVec.ofNat 64 i) = m₀.read8 (a + BitVec.ofNat 64 i)) : BytesAt m a bs := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := hk i hi
  exact ⟨Q772.isRw_congr ⟨h1, h2⟩ (h i hi).1, h3.trans (h i hi).2⟩

/-- The bytes of a `meta` slot in flight are in flight. -/
theorem inFlight_of {st : MallocngState} (hsi : StateInv st) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {m : BitVec 64} (hm : m ∈ fl) {i : Nat} (hi : i < 40) : InFlight fl (m + BitVec.ofNat 64 i) := by
  refine ⟨m, hm, ?_⟩
  obtain ⟨⟨ma, hma, k, hk, rfl⟩, -, -⟩ := hfl.2 m hm
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  have h1 : (ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat = ma.base.toNat + (24 + 40 * k) :=
    toNat_add_ofNat _ _ (by omega)
  have h2 : (ma.base + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 i).toNat =
      ma.base.toNat + (24 + 40 * k) + i := by
    rw [toNat_add_ofNat _ _ (by rw [h1]; omega), h1]
  unfold InRange
  rw [h2, h1]
  omega

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

/-- alloc_meta's `meta` at the recursive call's return. -/
theorem nestMeta (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) :
    ∃ mA : BitVec 64, p'.fl = p.fl ++ [mA] ∧ (∀ b, (U b).regs.read 19#5 = mA) ∧
      (∀ b, U64At (U b).mem mA 0#64 ∧ U64At (U b).mem (mA + 8#64) 0#64) ∧
      (∀ b i, i < 40 → IsRw (U b).mem (mA + BitVec.ofNat 64 i)) := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  have hns : ¬ (mSecOut (pA p (s false) X) (fun i => i = 0#5) (T0 false)).regs 0#5 := by
    intro h
    simp [mSecOut, Arm64Ct.Secrets.afterCall, pA] at h
    exact c.s0 h
  have hUa : ∀ b, (Ua b).regs.read 0#5 = (Ua false).regs.read 0#5 := fun b => by
    cases b
    · rfl
    · exact (P.low.1 0#5 hns).symm
  have hmem : (Ua false).regs.read 0#5 ∈ p'.fl := by
    rw [e7]; exact List.mem_append_right _ (List.mem_singleton_self _)
  -- the frame of the inner call, at `T b` (memory of alloc_meta's return)
  have K : ∀ b i, i < 40 →
      (U b).mem.perm ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) =
          (Ua b).mem.perm ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) ∧
        (U b).mem.vmMeta ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) =
          (Ua b).mem.vmMeta ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) ∧
        (U b).mem.read8 ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) =
          (Ua b).mem.read8 ((Ua false).regs.read 0#5 + BitVec.ofNat 64 i) := by
    intro b i hi
    obtain ⟨v, hv, -⟩ := hV b
    have hB := (N.pre b).2.2.2.2.1
    have hTm : (T b).mem = (Ua b).mem := hv.mem
    rw [← hTm]
    exact flight_frame (h4 b).2.2.1 (N.pre b).1 hB.2.1 hB.2.2.2.2.2.2.2.2.2.2.1 hB.1.2.1
      (N.pre b).2.2.2.2.2.1.2.2 (inFlight_of (N.pre b).1 hB.2.2.2.2.2.2.2.2.2.2.1 hmem hi)
  refine ⟨(Ua false).regs.read 0#5, e7, fun b => ?_, fun b => ?_, fun b i hi => ?_⟩
  · obtain ⟨v, hv, hk, h30, -⟩ := hV b
    obtain ⟨a1, a2, a3, a4, a5⟩ := (h4 b).2.2.1.1
    rw [a4 19#5 (by decide) (by decide), hv.regs 19#5, hk.1, ← hUa b]; rfl
  · have A := (P.post b).2.2
    have z0 : U64At (Ua b).mem ((Ua b).regs.read 0#5) 0#64 := A.2.2.2.2.2.2.2.1
    have z8 : U64At (Ua b).mem ((Ua b).regs.read 0#5 + 8#64) 0#64 := A.2.2.2.2.2.2.2.2.1
    rw [hUa b] at z0 z8
    refine ⟨bytes_keep z0 (fun i hi => K b i (by simp [leBytes64] at hi; omega)),
      bytes_keep z8 (fun i hi => ?_)⟩
    have e : (Ua false).regs.read 0#5 + 8#64 + BitVec.ofNat 64 i =
        (Ua false).regs.read 0#5 + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e]
    exact K b (8 + i) (by simp [leBytes64] at hi; omega)
  · obtain ⟨v, hv, -⟩ := hV b
    have hB := (N.pre b).2.2.2.2.1
    have hrw := ma_rw hB.1.2.1 (fl_meta (N.pre b).1 hB.2.2.2.2.2.2.2.2.2.2.1
      (inFlight_of (N.pre b).1 hB.2.2.2.2.2.2.2.2.2.2.1 hmem hi))
    obtain ⟨k1, k2, -⟩ := K b i hi
    rw [← hv.mem] at k1 k2
    exact Q772.isRw_congr ⟨k1, k2⟩ hrw

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP45
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s separation fields (`hAm`, `hBs`, `dMB`, `dMC`, `dBC`, `hdj`)

The child group's `meta` `mA` is a `meta` slot in flight (its 40 bytes lie in a `meta_area` page),
the child group's header `P` is 16 bytes inside the parent's claimed slot (a group mapping), and
`ctx` (`[mallocCtxAddr, +0x398)`) is in the image. `MSep` keeps `meta_area` pages, group mappings
and the image apart, and every allocator byte below `2^48`:
- `meta_byte`, `slot_byte`: the facts for one byte;
- **`nestDisj`**: the six fields.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA regA_in tA_add)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live} {g : GroupDesc}
  {idx : Nat}

theorem meta_byte (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {i : Nat} (hi : i < 40) :
    InMetaArea st (mA + BitVec.ofNat 64 i) ∧ (mA + BitVec.ofNat 64 i).toNat < 2 ^ 48 ∧
      ¬ InImage (mA + BitVec.ofNat 64 i) := by
  have hma := fl_meta X.hsi hfl (inFlight_of X.hsi hfl hm hi)
  have := X.hsep.1 _ (Or.inr (Or.inl hma))
  exact ⟨hma, this.2.1, this.2.2.2⟩

theorem ctx_toNat : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl

theorem tA_m3 (G : BitVec 64) (S idx o : Nat) (ho : 3 ≤ o) :
    tA G S idx o + 0xfffffffffffffffd#64 = tA G S idx (o - 3) := by
  have e := tA_add G S idx (o - 3) 3
  rw [Nat.sub_add_cancel ho] at e
  rw [← e, BitVec.add_assoc]
  have : BitVec.ofNat 64 3 + 0xfffffffffffffffd#64 = 0#64 := by decide
  rw [this, BitVec.add_zero]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP47
/-!
# q812 `alloc_slot` (Brief T): the nested count (`NestMem.hc1`, `hcnt`)

`nestCnt`: a count `cnt ≤ 127` that `x20` holds at the recursive call's return (both runs) is the
nested path's count `c2 sc usage` (`x20 = c2` there, by `KR4`; `BitVec.ofNat 64` is injective
below `2^64`), so `2 ≤ cnt ≤ 32` (`c2_nest`), and the inner request and class are
`16 * (size * cnt) + 12` and `sizeToClassFromQ (size * cnt)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem nestCnt (c : SC env p s) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt) :
    1 ≤ cnt ∧ cnt + 1 < 2 ^ 31 ∧ 2 ≤ cnt ∧ cnt ≤ 32 ∧
      p'.req = 16 * (sizeClassUnits p.sc * cnt) + 12 ∧
      p'.sc = sizeToClassFromQ (sizeClassUnits p.sc * cnt) := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, -⟩ := hni
  obtain ⟨v, hv, hk, h30, -⟩ := hV false
  obtain ⟨a1, a2, a3, a4, a5⟩ := (h4 false).2.2.1.1
  obtain ⟨k19, k20, -⟩ := hk
  have hx : (U false).regs.read 20#5 = BitVec.ofNat 64 (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) := by
    rw [(a4 20#5 (by decide) (by decide)).trans (hv.regs 20#5), k20]
  have h' : sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat + 16 ≤ 2048 := by
    rw [Nat.mul_right_comm, Nat.mul_comm]; exact hside
  obtain ⟨b1, b2⟩ := c2_nest p.sc _ c.sc48 h'
  have he : cnt = c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat := by
    have := congrArg BitVec.toNat ((h20 false).symm.trans hx)
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  subst he
  exact ⟨by omega, by omega, b1, b2, e2, e1⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP48
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s `hhb` and `hFM` through `enframe`

- `off_fit`: `enframe`'s offset fits: `16 * off + 4 + n ≤ Z` and `off < 256`.
- `hhb_nest`: the byte `enframe` writes last (`P - 3`, header byte 1 at `16 * off + 1`) reads
  `(32 * ibHdrTag5 rem + idx)`'s low byte, the same value in both runs (`NestMem.hhb`).
- `bytes_wrote`: bytes outside a written region keep their `BytesAt`.
- `fm_nest`: a word at `mA + 0x20` (a `meta` in flight) is not touched by `enframe` (`NestMem.hFM`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tO tOff tOff0 tOff_le tRem tA_add enM RegA wrote_enM)

theorem off_fit (B3 : BitVec 8) (H16 : BitVec 16) (C : BitVec 64) {Z n : Nat} (hreq : n + 4 ≤ Z) :
    16 * tO B3 H16 C Z n + 4 + n ≤ Z ∧ tO B3 H16 C Z n < 256 := by
  have h0 : tOff0 B3 H16 C < 256 := by unfold tOff0; split <;> omega
  have := tOff_le _ ((Z - n - 4) / 16) h0
  unfold tO; omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP50
/-!
# q812 `alloc_slot` (Brief T): the child's last slot header (`NestMem.hr`)

musl's `alloc_group` writes `p[UNIT + i*size - 4] = 0` for `i ≤ cnt`; for `i = cnt` this is the
child group's last 4 bytes, and when `size_classes[j] = size * cnt + 1` (and `off = 0`) it is the
byte just past the parent slot: `tA G Z idx Z`, the next slot's header (or the group's trailing
4 bytes). It is still in a group mapping:
- `ext_top`: every byte of a group's slots *with* the trailing 4 bytes,
  `[groupAddr, groupAddr + 16 + (lastIdx + 1) * stride)`, lies in a group mapping (`InTopGroup`):
  for a nested group this range lies in its parent's slot (`16 * off + nestedBytes + 4 ≤ stride`),
  for a mapped group `16 + (lastIdx + 1) * stride ≤ mapPages * 4096` (`GFacts.top`);
- `slotZ_rw`: the bytes `tA G Z idx c`, `c ≤ Z`, are read-write;
- **`hr_nest`**: `NestMem.hr`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tA_add top_cl clS enM )

theorem ext_top {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n →
      InRange g.groupAddr (16 + (g.lastIdx + 1) * g.stride) a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    have F := gfacts (si_wf hsi g hg)
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of hsi hg h0
      have hc := hp
      obtain ⟨hpm, -, hmp0, hdep, idx, hidx, off, hs, hb, haddr⟩ := hc
      have h1 := slotAddr_toNat hsi hpm hidx off (by omega)
      rw [← haddr] at h1
      have Fp := gfacts (si_wf hsi p hpm)
      have hm := mul_succ_le (S := p.stride) (show idx < p.lastIdx + 1 by have := Fp.len; omega)
      have hfp : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
      have := F.fp
      apply ih p hpm (by omega)
      unfold InRange at ha ⊢
      omega
    · have := F.top (by omega)
      have hfp : fpLen g = g.mapPages * 4096 := by unfold fpLen; simp [show 0 < g.mapPages by omega]
      exact ⟨g, hg, by omega, by unfold InRange at ha ⊢; omega⟩

theorem slotZ_rw {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {s : State}
    (hrep : MRep s (clS st g.groupId idx)) {c : Nat} (hc : c ≤ g.stride) :
    IsRw s.mem (tA g.groupAddr g.stride idx c) := by
  have F := X.F
  have hm := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp; have := F.bound
  have ht : (tA g.groupAddr g.stride idx c).toNat = g.groupAddr.toNat + (12 + idx * g.stride + c) :=
    toNat_add_ofNat _ _ (by omega)
  apply Q812Rq.rw_top hrep
  apply top_cl.2
  exact ext_top X.hsi _ g X.hg (Nat.lt_succ_self _) (by unfold InRange; rw [ht]; omega)

theorem st_addr (G : BitVec 64) (Z idx o i S : Nat) :
    tA G Z idx o + 0xc#64 + BitVec.ofNat 64 i * BitVec.ofNat 64 S = tA G Z idx (o + 12 + i * S) := by
  rw [BitVec.ofNat_mul_ofNat, show (0xc#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, tA_add, tA_add]

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP51
/-!
# q812 `alloc_slot` (Brief T): the write footprint of `nestRun`'s stores

`nestRun` stores into (`Wrote`):
- `enM`, the tag byte `P - 3`, the child slot headers `mLp`, `segB`'s `P` and `P + 8`: bytes of the
  parent's slot or just past it, in a group mapping (`slot_top`);
- the child `meta` `mA`'s fields at `mA + 16 .. mA + 40` (`mN1`, `segB`);
- `ctx.usage[sc]` (`segB`, the set `WB`).
`WL` (through `mLp`) and `WB` (through `mB`) are these sets; `wrote_nestL`, **`wrote_nestB`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tA_add top_cl clS enM RegA wrote_enM rw_wS)

theorem addk (a : BitVec 64) (k i : Nat) :
    a + BitVec.ofNat 64 k + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (k + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem wrote_gen {A : BitVec 64 → Prop} {m : Memory} (sz : MemWidth) {ea : BitVec 64} (x : BitVec 64)
    (hin : Q772.InSet A ea sz.bytes) (hn : Q772.RwN m ea sz.bytes) :
    Q772.Wrote A m (m.writeSized sz ea x) := by
  cases sz
  · have h0 := hin 0 (by decide)
    have r0 := hn 0 (by decide)
    rw [BitVec.add_zero] at h0 r0
    exact Q772.Wrote.w8 _ h0 r0
  · simp only [Mem.writeSized, Mem.write16]
    exact ((Q772.Wrote.refl _ m).next hin hn (i := 0) (by decide) _).next hin hn (i := 1) (by decide) _
  · exact Q772.Wrote.w32 _ hin hn
  · exact Q772.Wrote.w64 _ hin hn

/-- One more store, footprint and read-write state judged on the original memory. -/
theorem wrote_step {A : BitVec 64 → Prop} {m₀ m : Memory} (w : Q772.Wrote A m₀ m) (sz : MemWidth)
    {ea : BitVec 64} (x : BitVec 64) (hin : Q772.InSet A ea sz.bytes) (hn : Q772.RwN m₀ ea sz.bytes) :
    Q772.Wrote A m₀ (m.writeSized sz ea x) :=
  w.trans (wrote_gen sz x hin (w.rwN hn))

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem slot_top (X : GF env st rs L g idx) {c : Nat} (hc : c ≤ g.stride) :
    InTopGroup st (tA g.groupAddr g.stride idx c) := by
  have F := X.F
  have hm := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp; have := F.bound
  have ht : (tA g.groupAddr g.stride idx c).toNat = g.groupAddr.toNat + (12 + idx * g.stride + c) :=
    toNat_add_ofNat _ _ (by omega)
  exact ext_top X.hsi _ g X.hg (Nat.lt_succ_self _) (by unfold InRange; rw [ht]; omega)

theorem inset_slot (X : GF env st rs L g idx) (mA : BitVec 64) {c n : Nat} (hc : c + n ≤ g.stride + 1) :
    Q772.InSet (WL st mA) (tA g.groupAddr g.stride idx c) n := fun i hi => by
  rw [tA_add]; exact Or.inl (slot_top X (by omega))

theorem rwn_slot {m : Memory} {G : BitVec 64} {Z idx : Nat} (h : ∀ c, c ≤ Z → IsRw m (tA G Z idx c))
    {c n : Nat} (hc : c + n ≤ Z + 1) : Q772.RwN m (tA G Z idx c) n := fun i hi => by
  rw [tA_add]; exact h _ (by omega)

theorem inset_meta (mA : BitVec 64) {k n : Nat} (hk : 16 ≤ k) (hkn : k + n ≤ 40) :
    Q772.InSet (WL st mA) (mA + BitVec.ofNat 64 k) n := fun i hi =>
  Or.inr ⟨k + i, by omega, by omega, addk mA k i⟩

theorem rwn_meta {m : Memory} {mA : BitVec 64} (h : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i))
    {k n : Nat} (hkn : k + n ≤ 40) : Q772.RwN m (mA + BitVec.ofNat 64 k) n := fun i hi => by
  rw [addk]; exact h _ (by omega)

theorem wrote_nestL (X : GF env st rs L g idx) {m : Memory}
    (hrw : ∀ c, c ≤ g.stride → IsRw m (tA g.groupAddr g.stride idx c)) {mA : BitVec 64}
    (hM : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i)) {n off o cnt S : Nat}
    (hfit : 16 * off + 4 + n ≤ g.stride) (hn : 1 ≤ n) (ho3 : 3 ≤ o) (ho : o + 12 + cnt * S ≤ g.stride)
    (FM : BitVec 64) (hb : BitVec 8) :
    ∀ k, k ≤ cnt + 1 → Q772.Wrote (WL st mA) m
      (mLp (mN1 (enM g.groupAddr g.stride idx n off m) mA FM (tA g.groupAddr g.stride idx o) hb)
        (tA g.groupAddr g.stride idx o + 0xc#64) (BitVec.ofNat 64 S) k) := by
  have W1 : Q772.Wrote (WL st mA) m (enM g.groupAddr g.stride idx n off m) :=
    (wrote_enM hfit hn fun c hc => hrw c (by omega)).mono fun a ⟨c, hc, he⟩ =>
      Or.inl (he ▸ slot_top X (by omega))
  have W2 : Q772.Wrote (WL st mA) m (mN1 (enM g.groupAddr g.stride idx n off m) mA FM
      (tA g.groupAddr g.stride idx o) hb) := by
    unfold mN1
    have w := wrote_step W1 .X64 (FM &&& 4095#64) (inset_meta mA (k := 32) (by omega) (by decide))
      (rwn_meta hM (k := 32) (by decide))
    rw [tA_m3 _ _ _ _ ho3]
    exact wrote_step w .B8 _ (inset_slot X mA (by simp [MemWidth.bytes]; omega))
      (rwn_slot hrw (by simp [MemWidth.bytes]; omega))
  intro k
  induction k with
  | zero => intro _; exact W2
  | succ k ih =>
    intro hk
    have hk' := Nat.mul_le_mul_right S (show k ≤ cnt by omega)
    rw [mLp, st_addr]
    exact wrote_step (ih (by omega)) .B8 _ (inset_slot X mA (by simp [MemWidth.bytes]; omega))
      (rwn_slot hrw (by simp [MemWidth.bytes]; omega))

theorem wrote_nestB (X : GF env st rs L g idx) {m : Memory}
    (hrw : ∀ c, c ≤ g.stride → IsRw m (tA g.groupAddr g.stride idx c)) {mA : BitVec 64}
    (hM : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i)) {sc : Nat}
    (hU : Q772.RwN m (uAd sc) 8) {n off o cnt S : Nat}
    (hfit : 16 * off + 4 + n ≤ g.stride) (hn : 1 ≤ n) (ho3 : 3 ≤ o) (ho : o + 12 + cnt * S ≤ g.stride)
    (ho16 : o + 16 ≤ g.stride) (FM : BitVec 64) (hb : BitVec 8) (u x28 a1 c2 : BitVec 64) (hb2 : BitVec 8)
    (H : BitVec 16) :
    Q772.Wrote (WB st mA sc) m
      (mB (mLp (mN1 (enM g.groupAddr g.stride idx n off m) mA FM (tA g.groupAddr g.stride idx o) hb)
        (tA g.groupAddr g.stride idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)) mA
        (tA g.groupAddr g.stride idx o) sc u x28 a1 c2 hb2 H) := by
  have WLm := (wrote_nestL X hrw hM hfit hn ho3 ho FM hb (cnt + 1) (Nat.le_refl _)).mono
    (B := WB st mA sc) fun a h => Or.inl h
  have iM : ∀ k n, 16 ≤ k → k + n ≤ 40 → Q772.InSet (WB st mA sc) (mA + BitVec.ofNat 64 k) n :=
    fun k n h1 h2 i hi => Or.inl (inset_meta mA h1 h2 i hi)
  have iS : ∀ c n, c + n ≤ g.stride + 1 → Q772.InSet (WB st mA sc) (tA g.groupAddr g.stride idx c) n :=
    fun c n h i hi => Or.inl (inset_slot X mA h i hi)
  have iU : Q772.InSet (WB st mA sc) (uAd sc) 8 := fun i hi => Or.inr ⟨i, hi, rfl⟩
  unfold mB mB6
  have e8 : tA g.groupAddr g.stride idx o + 8#64 = tA g.groupAddr g.stride idx (o + 8) := tA_add _ _ _ _ _
  rw [e8]
  refine wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step
    (wrote_step WLm .X64 _ iU hU) .W32 _ (iM 24 4 (by omega) (by omega)) (rwn_meta hM (n := 4) (by omega)))
    .X64 _ (iM 16 8 (by omega) (by omega)) (rwn_meta hM (n := 8) (by omega)))
    .W32 _ (iM 28 4 (by omega) (by omega)) (rwn_meta hM (n := 4) (by omega)))
    .X64 _ (iS o 8 (by omega)) (rwn_slot hrw (n := 8) (by omega)))
    .B8 _ (iS (o + 8) 1 (by omega)) (rwn_slot hrw (n := 1) (by omega)))
    .W32 _ (iM 24 4 (by omega) (by omega)) (rwn_meta hM (n := 4) (by omega)))
    .H16 _ (iM 32 2 (by omega) (by omega)) (rwn_meta hM (n := 2) (by omega))

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP52
/-!
# q812 `alloc_slot` (Brief T): `NestMem`'s values kept through `nestRun`'s stores

Outside the footprints `WL`/`WB` (`AllocSlot_NP51`) the bytes keep their values:
- `nWL_img`: an image byte (`ctx`) is in no group mapping and no `meta` slot;
- `nWL_lo`: `mA`'s `prev`/`next` (`mA + 0 .. mA + 16`) are not written;
- `nWB_aAd`, `nWB_lo`: `ctx.active[sc]` and `mA + 0 .. 16` are not `ctx.usage[sc]` either.
**`nestVals`**: `NestMem.hnx` (`mA->next = 0` after `mLp`), `hu` (`ctx.usage[sc]` after `mLp`),
`hpv` (`mA->prev = 0` after `segB`), `hac` (`ctx.active[sc]` after `segB`) from the same words on the
return memory.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tA_add top_cl clS enM)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem img_of {a : BitVec 64} (h1 : 0x1000000 ≤ a.toNat) (h2 : a.toNat < 0x1012000) : InImage a := by
  unfold InImage InRange
  have e : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e]; omega

theorem uAd_toNat (sc j : Nat) (hsc : sc < 48) (hj : j < 8) :
    (uAd sc + BitVec.ofNat 64 j).toNat = 0x1011218 + (0x1d0 + 8 * sc) + j := by
  unfold uAd
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]; omega),
    toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]

theorem aAd_toNat (sc j : Nat) (hsc : sc < 48) (hj : j < 8) :
    (aAd sc + BitVec.ofNat 64 j).toNat = 0x1011218 + (0x50 + 8 * sc) + j := by
  unfold aAd
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]; omega),
    toNat_add_ofNat _ _ (by rw [ctx_toNat]; omega), ctx_toNat]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP56
/-!
# q812 `alloc_slot` (Brief T): the outer frame at the recursive call's return

The frame `[B, B + 0x60)` (`B = aB sp`) holds the entry's `x29`, `x30`, `x19`–`x28` after the
prologue stores (`GS.fr`, `GS.fr2`). Neither call touches it: a frame byte is `others` (so in no
allocator region), not in the image, read-write, and at or above both callees' entry `sp`, so it is
outside `MFp`. **`frame_regs`**: `FR` and `FR2` hold on the recursive call's return memory (for
`NestK`'s restores).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (fa)

/-- Copy of `Q812C.rd64_congr`. -/
theorem rd64c {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 8 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- A byte outside `MFp`: not an allocator region (`others`), not static/errno (not image),
mapped, not below the callee's entry `sp`. -/
theorem not_mfp {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {lo : BitVec 64} {s₀ : State} (hsep : MSep env st rs) {a : BitVec 64}
    (ho : env.others a) (hi : ¬ InImage a) (hrw : IsRw s₀.mem a) (hsp : s₀.sp.toNat ≤ a.toNat) :
    ¬ MFp L st rs fl lo s₀ a := by
  rintro (⟨h, -, -⟩ | h | ⟨hn, -⟩ | h | h)
  · exact (hsep.1 a h).2.2.1 ho
  · exact hi (heapStatic_image h)
  · have := hrw.1; rw [this] at hn; cases hn
  · have := h.2; omega
  · exact hi (errno_img h)

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem frame_bytes (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) :
    ∃ M : Bool → Memory, (∀ b, FR (M b) (s b) (aB (s false).sp) ∧ FR2 (M b) (s b) (aB (s false).sp)) ∧
      ∀ b a, FA (aB (s false).sp) a → (U b).mem.read8 a = (M b).read8 a := by
  obtain ⟨X0, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  refine ⟨M, fun b => ⟨G.toGS.fr b, G.toGS.fr2 b⟩, fun b a hFA => ?_⟩
  have hoth := c.faOth b hFA
  have hB : (aB (s false).sp).toNat ≤ a.toNat := by
    obtain ⟨c', hc', rfl⟩ := hFA
    rw [toNat_add_ofNat _ _ (by rw [c.aBn]; have := c.sp96; have := (s false).sp.isLt; omega)]
    omega
  have r0 : IsRw (M b) a := (G.toGS.wr b).isRw (c.faRw b hFA)
  obtain ⟨v0, hv0, -⟩ := hT0 b
  have hT0m : (T0 b).mem = M b := hv0.mem
  have r1 : IsRw (T0 b).mem a := by rw [hT0m]; exact r0
  have hsepX : MSep env X0 p.rs := (G.toGS.body b).2.1
  have k1 := ((P.post b).2.2.1.2.1 a (not_mfp hsepX hoth.1 hoth.2 r1 (by rw [hv0.sp]; exact hB))).2.2
  obtain ⟨v, hv, -⟩ := hV b
  have hTm : (T b).mem = (Ua b).mem := hv.mem
  have r2 : IsRw (T b).mem a := by
    rw [hTm]; exact Q772.isRw_congr ((P.post b).2.2.1.2.2.1 _ hoth.1) r1
  have hsepI : MSep env p'.st p'.rs := (N.pre b).2.2.2.2.1.2.1
  have k2 := ((h4 b).2.2.1.2.1 a (not_mfp hsepI hoth.1 hoth.2 r2 (by rw [hv.sp]; exact hB))).2.2
  rw [k2, hTm, k1, hT0m]

theorem frame_regs (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) (b : Bool) :
    FR (U b).mem (s b) (aB (s false).sp) ∧ FR2 (U b).mem (s b) (aB (s false).sp) := by
  obtain ⟨M, hF, hK⟩ := frame_bytes c N hni h4
  have e : ∀ i, i < 12 → (U b).mem.read64 (fa (aB (s false).sp) i) = (M b).read64 (fa (aB (s false).sp) i) :=
    fun i hi => rd64c fun j hj => hK b _ (fa_inSetA _ i hi j hj)
  obtain ⟨f0, f1, f4, f5, f6, f7, f8, f9⟩ := (hF b).1
  obtain ⟨g2, g3, g10, g11⟩ := (hF b).2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [e 0 (by decide)]; exact f0
  · rw [e 1 (by decide)]; exact f1
  · rw [e 4 (by decide)]; exact f4
  · rw [e 5 (by decide)]; exact f5
  · rw [e 6 (by decide)]; exact f6
  · rw [e 7 (by decide)]; exact f7
  · rw [e 8 (by decide)]; exact f8
  · rw [e 9 (by decide)]; exact f9
  · rw [e 2 (by decide)]; exact g2
  · rw [e 3 (by decide)]; exact g3
  · rw [e 10 (by decide)]; exact g10
  · rw [e 11 (by decide)]; exact g11

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP57
/-!
# q812 `alloc_slot` (Brief T): the outer frame at the end of the nested path

After `nestRun`'s stores (`mB`, then `queue`'s `mC`: `mA->prev = mA->next = mA`,
`ctx.active[sc] = mA`) the frame still holds the entry's callee-saved registers and `x30`:
frame bytes are `others` and outside the image, so in no group mapping, no `meta` slot, and not
`ctx` (`nWB_frame`). **`frame_final`**: `FR` and `FR2` on the final memory of the nested path.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (GF tA tO tRem enM clS tA_add fa)

theorem wrote_mC {A : BitVec 64 → Prop} {m₀ M : Memory} {mA : BitVec 64} {sc : Nat}
    (w : Q772.Wrote A m₀ M) (hM : ∀ i, i < 40 → IsRw m₀ (mA + BitVec.ofNat 64 i))
    (hA : Q772.RwN m₀ (aAd sc) 8) :
    Q772.Wrote (fun a => A a ∨ WC mA sc a) m₀ (mC M mA sc) := by
  have w' := w.mono (B := fun a => A a ∨ WC mA sc a) fun a h => Or.inl h
  unfold mC
  have w1 := w'.trans (Q772.Wrote.w64 mA (fun i hi => Or.inr (Or.inl ⟨i, by omega, rfl⟩))
    (w'.rwN (fun i hi => hM i (by omega))))
  have w2 := w1.trans (Q772.Wrote.w64 mA (fun i hi => Or.inr (Or.inl ⟨8 + i, by omega, addk mA 8 i⟩))
    (w1.rwN (rwn_meta hM (k := 8) (n := 8) (by omega))))
  exact wrote_step w2 .X64 mA (fun i hi => Or.inr (Or.inr ⟨i, hi, rfl⟩)) hA

theorem fr_keep {A : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote A m m') {u : State} {B : BitVec 64}
    (hA : ∀ a, FA B a → ¬ A a) (h1 : FR m u B) (h2 : FR2 m u B) : FR m' u B ∧ FR2 m' u B := by
  have e : ∀ i, i < 12 → m'.read64 (fa B i) = m.read64 (fa B i) :=
    fun i hi => rd64c fun j hj => W.rd _ (hA _ (fa_inSetA _ i hi j hj))
  obtain ⟨f0, f1, f4, f5, f6, f7, f8, f9⟩ := h1
  obtain ⟨g2, g3, g10, g11⟩ := h2
  exact ⟨⟨(e 0 (by decide)).trans f0, (e 1 (by decide)).trans f1, (e 4 (by decide)).trans f4,
    (e 5 (by decide)).trans f5, (e 6 (by decide)).trans f6, (e 7 (by decide)).trans f7,
    (e 8 (by decide)).trans f8, (e 9 (by decide)).trans f9⟩,
    ⟨(e 2 (by decide)).trans g2, (e 3 (by decide)).trans g3, (e 10 (by decide)).trans g10,
      (e 11 (by decide)).trans g11⟩⟩

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem nWB_frame (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {sc : Nat} (hsc : sc < 48) {a : BitVec 64} (ho : env.others a)
    (hi : ¬ InImage a) : ¬ (WB st mA sc a ∨ WC mA sc a) := by
  have hmeta : ∀ j, j < 40 → a ≠ mA + BitVec.ofNat 64 j := fun j hj he =>
    (X.hsep.1 _ (Or.inr (Or.inl (he ▸ (meta_byte X hfl hm hj).1)))).2.2.1 ho
  rintro ((((ht | ⟨j, -, hj, rfl⟩)) | ⟨j, hj, rfl⟩) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩))
  · exact (X.hsep.1 a (Or.inl ht)).2.2.1 ho
  · exact hmeta j hj rfl
  · exact hi (img_of (by rw [uAd_toNat sc j hsc hj]; omega) (by rw [uAd_toNat sc j hsc hj]; omega))
  · exact hmeta j (by omega) rfl
  · exact hi (img_of (by rw [aAd_toNat sc j hsc hj]; omega) (by rw [aAd_toNat sc j hsc hj]; omega))

end

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

set_option maxHeartbeats 1000000 in
/-- The frame on the nested path's final memory. -/
theorem frame_final (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (hld : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (hx : Ext p' w) (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) (u x28 a1 c2 : Bool → BitVec 64) (hb2 : Bool → BitVec 8) (H : Bool → BitVec 16)
    (b : Bool) :
    FR (mC (mB (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt b) mA (nP U g w p'.sc) p.sc (u b) (x28 b)
        (a1 b) (c2 b) (hb2 b) (H b)) mA p.sc) (s b) (aB (s false).sp) ∧
      FR2 (mC (mB (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt b) mA (nP U g w p'.sc) p.sc (u b) (x28 b)
        (a1 b) (c2 b) (hb2 b) (H b)) mA p.sc) (s b) (aB (s false).sp) := by
  have hsc48 := c.sc48
  have hj27 := inner_lt27 c hni
  obtain ⟨k1, k2, k3, k4, kreq, kjs⟩ := nestCnt c hni h4 cnt hc h20
  obtain ⟨g', hgp', hgsc, hxg, X, hfl, hreq, -⟩ := nestPreMem (fun b => (h4 b).2.2) hld (by omega)
  rw [hgp] at hgp'
  cases hgp'
  obtain ⟨mA', e7, h19, hz08, hMrw⟩ := nestMeta c N hni h4
  have emA : mA' = mA := by
    have := List.append_cancel_left (e7.symm.trans hmA)
    simpa using this
  subst emA
  have hm : mA' ∈ p'.fl := by rw [hmA]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have R : MRep (U b) (clS w.st g.groupId w.idx) ∧ CtxRep (U b).mem w.st := by
    obtain ⟨g2, hgp2, -, -, -, -, -, -, hrep, hctx, -⟩ := innerRep (h4 b).2.2
    rw [hgp] at hgp2
    cases hgp2
    exact ⟨hrep, hctx⟩
  have hgs : g.stride = 16 * sizeClassUnits p'.sc := by
    rw [stride_class X.hsi X.hg (by omega), hgsc]
  have hu1 := (Q812C.units_le p'.sc (by omega)).1
  have hn12 : 12 ≤ nN p'.sc := by unfold nN; omega
  have hreqn : nN p'.sc + 4 ≤ g.stride := by unfold nN; omega
  obtain ⟨hfit, hoff⟩ := off_fit (nB3 U g w.idx) (nH16 U g w.idx) (BitVec.setWidth 64 (nCw w)) hreqn
  have hfit' : 16 * nOff U g w p'.sc + 4 + nN p'.sc ≤ g.stride := hfit
  have hQ : cnt * (sizeClassUnits p.sc * 16) = 16 * (sizeClassUnits p.sc * cnt) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hUc : 1 ≤ sizeClassUnits p.sc := (Q812C.units_le p.sc hsc48).1
  have hQ2 : 2 ≤ sizeClassUnits p.sc * cnt := by
    have := Nat.mul_le_mul hUc k3; omega
  have hcf : 4 + 16 * nOff U g w p'.sc + 12 + cnt * (sizeClassUnits p.sc * 16) ≤ g.stride := by
    rw [hQ]; unfold nN at hfit'; rw [kreq] at hreq; omega
  have ho16 : 4 + 16 * nOff U g w p'.sc + 16 ≤ g.stride := by rw [hQ] at hcf; omega
  have hrw' : ∀ c', c' ≤ g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c') :=
    fun c' hc' => slotZ_rw X R.1 hc'
  have hus : U64At (U b).mem (uAd p.sc) (w.st.usageByClass.getD p.sc 0#64) :=
    R.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hact : U64At (U b).mem (aAd p.sc) (activeHeadMeta w.st p.sc) := R.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hUrw : Q772.RwN (U b).mem (uAd p.sc) 8 := fun i hi => (hus i (by simp [leBytes64]; omega)).1
  have hArw : Q772.RwN (U b).mem (aAd p.sc) 8 := fun i hi => (hact i (by simp [leBytes64]; omega)).1
  have WBb := wrote_nestB X hrw' (hMrw b) hUrw hfit' (by omega) (by omega) hcf ho16 FM
    (nHb U g w p'.sc) (u b) (x28 b) (a1 b) (c2 b) (hb2 b) (H b)
  have WCb := wrote_mC WBb (hMrw b) hArw
  have FF := frame_regs c N hni h4 b
  exact fr_keep WCb (fun a hFA => nWB_frame X hfl hm hsc48 (c.faOth b hFA).1 (c.faOth b hFA).2) FF.1 FF.2

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP58
/-!
# q812 `alloc_slot` (Brief T): `QS` at the nested path's return, from a base state after calls

`finalSU`: a variant of `finalSE` (AllocSlot_N) for a final `SV` relative to a state `E b` that
is the return of calls (on the nested path, `U b`, the recursive call's return):
- `vregs`: only the low halves of `v8`–`v15` are asked, equal to the entry's (`AbiReturn` of the
  calls); the other halves are secret after the outer call (`afterCall`);
- the image stays loaded and keeps its permissions and frozen bytes (asked of `M` directly: the
  calls may write `errno`, so `finalSE`'s `himg` is too strong here);
- `tpidr_el0` equal to the entry's (`EnvKept` of the calls); `fpsr` and `exclFails` equal in the two
  runs (`LowEq` at `E`);
- the restored registers `x19`–`x30` are the entry's; `x31` (the raw register file's index 31) is
  only asked to agree in the two runs when the outer caller keeps it public (G6, `secN2`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem finalSU (c : SC env p s) {P : MOut → State → State → Prop} {E : Bool → State}
    (htp : ∀ b, (E b).tpidrEl0 = (s b).tpidrEl0)
    (hvl : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((E b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64)
    (hfp : (E false).fpsr = (E true).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails) {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState} (w : MOut)
    (hT : ∀ b, Q812L2.SV (E b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (O b))
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 30 → r b j = (s b).regs.read j)
    (hr31 : ¬ p.sec.regs 31#5 → r false 31#5 = r true 31#5)
    (hr0 : r false 0#5 = r true 0#5)
    (hldM : ∀ b (u : State), u.mem = M b → ImageLoaded u)
    (hek : ∀ b a, InImage a → (M b).perm a = (s b).mem.perm a ∧ (M b).vmMeta a = (s b).mem.vmMeta a)
    (hfr : ∀ b a, FrozenStatic a → (M b).read8 a = (s b).mem.read8 a)
    (hpe : ∀ a, (M false).perm a = (M true).perm a)
    (hve : ∀ a, (M false).vmMeta a = (M true).vmMeta a)
    (hML : ∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a →
      (M false).read8 a = (M true).read8 a)
    (hos : Arm64Ct.OsLowEq (O false) (O true))
    (hpost : ∀ b, P w (s b) (T b)) :
    QSP P p s T := by
  have hld : ∀ b, ImageLoaded (T b) := fun b => hldM b (T b) (hT b).mem
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
  refine ⟨fun b => Or.inl ⟨(hT b).status, (hT b).pc, (hT b).sp⟩, hld false, hld true, w, ?_,
    fun b => ?_⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hT false).regs, (hT true).regs]
      simp only [mSecOut, Arm64Ct.Secrets.afterCall, not_or, not_and, Decidable.not_not] at hi
      by_cases h19 : 19 ≤ i.toNat
      · by_cases h31 : i.toNat ≤ 30
        · rw [hr false i h19 h31, hr true i h19 h31]; exact lr i hi.1
        · have : i = 31#5 := by
            apply BitVec.eq_of_toNat_eq; have := i.isLt; simp; omega
          subst this; exact hr31 hi.1
      · have : i = 0#5 := hi.2 (by omega)
        subst this; exact hr0
    · rw [(hT false).vregs, (hT true).vregs]
      simp only [mSecOut, Arm64Ct.Secrets.afterCall, not_or, Decidable.not_not] at hi
      rw [hvl false i hi.2.1 hi.2.2, hvl true i hi.2.1 hi.2.2]
      exact lvl i hi.1
    · rw [(hT false).mem, (hT true).mem]; exact hpe a
    · rw [(hT false).mem, (hT true).mem]; exact hve a
    · rw [(hT false).mem, (hT true).mem]; exact hML a ha
    · rw [(hT false).sp, (hT true).sp]; exact lsp
    · rw [(hT false).pc, (hT true).pc]; exact lr 30 (c.sec false).2.1
    · rw [(hT false).tp, (hT true).tp, htp false, htp true]; exact ltp
    · rw [(hT false).fpsr, (hT true).fpsr]; exact hfp
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact hEx
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os]; exact hos
  · have h := hT b
    refine ⟨⟨h.tp.trans (htp b), fun a ha => ?_, fun a ha => ?_⟩, by rw [h.dit, c.dit b], hpost b⟩
    · rw [h.mem]; exact hek b a ha
    · rw [h.mem]; exact hfr b a ha

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP59
/-!
# q812 `alloc_slot` (Brief T): the recursive call's return as `finalSU`'s base state

`nestE`: at the recursive call's return `U b` (`E = U` in `finalSU`):
- `tpidr_el0` is the entry's (`EnvKept` of both calls, the `SV`s in between);
- the low halves of `v8`–`v15` are the entry's (`AbiReturn` of both calls);
- `fpsr` and `exclFails` agree in the two runs (the inner `LowEq`);
- `x31` agrees in the two runs when the outer caller keeps it public (the inner `LowEq` with
  `secN2`, G6).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem nestE (c : SC env p s) (hni : V4.K.NIvK env p s p' T)
    (h3 : Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) :
    (∀ b, (U b).tpidrEl0 = (s b).tpidrEl0) ∧
    (∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((U b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64) ∧
    (U false).fpsr = (U true).fpsr ∧ (U false).exclFails = (U true).exclFails ∧
    (¬ p.sec.regs 31#5 → (U false).regs.read 31#5 = (U true).regs.read 31#5) := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  refine ⟨fun b => ?_, fun b i h1 h2 => ?_, h3.2.2.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun h => h3.1 31#5 ?_⟩
  · obtain ⟨v, hv, -⟩ := hV b
    obtain ⟨v0, hv0, -⟩ := hT0 b
    rw [(h4 b).1.1, hv.tp, (P.post b).1.1, hv0.tp]
  · obtain ⟨v, hv, -⟩ := hV b
    obtain ⟨v0, hv0, -⟩ := hT0 b
    rw [(h4 b).2.2.1.1.2.2.2.2 i h1 h2, hv.vregs, (P.post b).2.2.1.1.2.2.2.2 i h1 h2, hv0.vregs]
  · simp only [mSecOut, Arm64Ct.Secrets.afterCall, e8, V4.K.secN2]
    simp [h]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP60
/-!
# q812 `alloc_slot` (Brief T): the restored registers at the nested path's return

`restore`: if the frame at `B` holds the entry's `x19`–`x30` (`FR`, `FR2`), the registers the
epilogue loads from it (`NestK`'s `r 19`…`r 30`) are the entry's, and so is the return address
`m.read64 (B + 8)`. 
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (fa)

theorem fa_off8 (B : BitVec 64) (i : Nat) : fa B i + 8#64 = fa B (i + 1) := by
  unfold fa
  rw [BitVec.add_assoc, show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add]

theorem fa_zero (B : BitVec 64) : fa B 0 = B := by
  unfold fa; simp

theorem restore {m : Memory} {u : State} {B : BitVec 64} (h1 : FR m u B) (h2 : FR2 m u B)
    {r : BitVec 5 → BitVec 64}
    (hr : r 19#5 = m.read64 (B + 0x10#64) ∧ r 20#5 = m.read64 (B + 0x10#64 + 8#64) ∧
     r 21#5 = m.read64 (B + 0x20#64) ∧ r 22#5 = m.read64 (B + 0x20#64 + 8#64) ∧
     r 23#5 = m.read64 (B + 0x30#64) ∧ r 24#5 = m.read64 (B + 0x30#64 + 8#64) ∧
     r 25#5 = m.read64 (B + 0x40#64) ∧ r 26#5 = m.read64 (B + 0x40#64 + 8#64) ∧
     r 27#5 = m.read64 (B + 0x50#64) ∧ r 28#5 = m.read64 (B + 0x50#64 + 8#64) ∧
     r 29#5 = m.read64 B ∧ r 30#5 = m.read64 (B + 8#64)) :
    m.read64 (B + 8#64) = u.regs.read 30 ∧
      ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → r j = u.regs.read j := by
  obtain ⟨f0, f1, f4, f5, f6, f7, f8, f9⟩ := h1
  obtain ⟨f2, f3, f10, f11⟩ := h2
  have a1 : B + 8#64 = fa B 1 := rfl
  have a2 : B + 0x10#64 = fa B 2 := rfl
  have a4 : B + 0x20#64 = fa B 4 := rfl
  have a6 : B + 0x30#64 = fa B 6 := rfl
  have a8 : B + 0x40#64 = fa B 8 := rfl
  have a10 : B + 0x50#64 = fa B 10 := rfl
  obtain ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30⟩ := hr
  rw [a2] at r19 r20; rw [fa_off8] at r20
  rw [a4] at r21 r22; rw [fa_off8] at r22
  rw [a6] at r23 r24; rw [fa_off8] at r24
  rw [a8] at r25 r26; rw [fa_off8] at r26
  rw [a10] at r27 r28; rw [fa_off8] at r28
  rw [a1] at r30
  rw [← fa_zero B] at r29
  refine ⟨by rw [a1]; exact f1, fun j h1 h2 => ?_⟩
  rcases (show j.toNat = 19 ∨ j.toNat = 20 ∨ j.toNat = 21 ∨ j.toNat = 22 ∨ j.toNat = 23 ∨
      j.toNat = 24 ∨ j.toNat = 25 ∨ j.toNat = 26 ∨ j.toNat = 27 ∨ j.toNat = 28 ∨ j.toNat = 29 ∨
      j.toNat = 30 by omega) with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [show j = 19#5 from BitVec.eq_of_toNat_eq h, r19, f2]; rfl
  · rw [show j = 20#5 from BitVec.eq_of_toNat_eq h, r20, f3]; rfl
  · rw [show j = 21#5 from BitVec.eq_of_toNat_eq h, r21, f4]; rfl
  · rw [show j = 22#5 from BitVec.eq_of_toNat_eq h, r22, f5]; rfl
  · rw [show j = 23#5 from BitVec.eq_of_toNat_eq h, r23, f6]; rfl
  · rw [show j = 24#5 from BitVec.eq_of_toNat_eq h, r24, f7]; rfl
  · rw [show j = 25#5 from BitVec.eq_of_toNat_eq h, r25, f8]; rfl
  · rw [show j = 26#5 from BitVec.eq_of_toNat_eq h, r26, f9]; rfl
  · rw [show j = 27#5 from BitVec.eq_of_toNat_eq h, r27, f10]; rfl
  · rw [show j = 28#5 from BitVec.eq_of_toNat_eq h, r28, f11]; rfl
  · rw [show j = 29#5 from BitVec.eq_of_toNat_eq h, r29, f0]; rfl
  · rw [show j = 30#5 from BitVec.eq_of_toNat_eq h, r30, f1]; rfl

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP61
/-!
# q812 `alloc_slot` (Brief T): `NestBridgeK` reduced to the final memory's obligations (`NestFin`)

At the nested path's return (`NestK`'s final `SV`, based at the recursive call's return `U b`):
the stop, the restored registers (`frame_final` + `restore`), the return address and `sp`,
`tpidr_el0`, `v8`–`v15`, `fpsr`, `exclFails`, `x31` (`nestE`), the `os` fields
(`nestOs`) and `AbiReturn` are discharged here. What is left, **`NestFin`**, is about the
final memory `nMF` only: the claim `w'` of the child group (`idx = 0`), `Ext`, `RegNew`, the
image (loaded, permissions, frozen bytes) and low-equivalence facts of `finalSU`, and `SPost`'s memory clauses (`MemFrame`,
`PermKept`, `StateInv`, `AvailNotLazy`, `MBody`, `MGrow`, `ClaimOk`) for any final state with that
memory. **`nestBridgeK_of : NestFin env → NestBridgeK k env`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa)

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

/-- The `os` fields `MCallPost` keeps, from the entry to the recursive call's return. -/
theorem nestOs (c : SC env p s) (hni : V4.K.NIvK env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b)) (b : Bool) :
    (U b).os.brkStart = (s b).os.brkStart ∧ (U b).os.fs = (s b).os.fs ∧
    (U b).os.trace = (s b).os.trace ∧ (U b).os.sigActions = (s b).os.sigActions ∧
    (U b).os.sigAltStack = (s b).os.sigAltStack ∧ (U b).os.sigMask = (s b).os.sigMask ∧
    (U b).os.sigPending = (s b).os.sigPending := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  obtain ⟨v, hv, -⟩ := hV b
  obtain ⟨v0, hv0, -⟩ := hT0 b
  obtain ⟨-, -, -, o1, o2, o3, o4, o5, o6, o7⟩ := (h4 b).2.2.1
  obtain ⟨-, -, -, q1, q2, q3, q4, q5, q6, q7⟩ := (P.post b).2.2.1
  rw [hv.os] at o1 o2 o3 o4 o5 o6 o7
  rw [hv0.os] at q1 q2 q3 q4 q5 q6 q7
  exact ⟨o1.trans q1, o2.trans q2, o3.trans q3, o4.trans q4, o5.trans q5, o6.trans q6, o7.trans q7⟩

end

theorem nestBridgeK_of {k : State → State} {env : HeapEnv} (hF : NestFin env) : NestBridgeK k env := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM
  obtain ⟨w', hw0, hxw, hrn, hldM, hek, hfr, hpe, hve, hML, hrest⟩ :=
    hF p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM
  obtain ⟨htp, hvl, hfp, hEx, h31⟩ := nestE c hni h3 h4
  intro T' hT'
  obtain ⟨r, hr'⟩ := Q812CI.exW hT'
  have FF := fun b => frame_final c N hni h2 h4 hx cnt hc h20 hgp e7 FM
    (fun _ => w.st.usageByClass.getD p.sc 0#64) (fun _ => BitVec.ofNat 64 cnt)
    (fun _ => BitVec.ofNat 64 (cnt - 1)) (fun _ => BitVec.ofNat 64 (cnt - 1))
    (fun b => (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
    (fun b => (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt b).read16 (mA + 0x20#64)) b
  have R : ∀ b, (nMF U g w p'.sc p.sc mA FM cnt b).read64 (aB (s false).sp + 8#64) = (s b).regs.read 30 ∧
      ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → r b j = (s b).regs.read j := by
    intro b
    have hrr := (hr' b).2.2.1
    dsimp only at hrr
    exact restore (m := nMF U g w p'.sc p.sc mA FM cnt b) (FF b).1 (FF b).2 hrr
  have hsp : ∀ b, aB (s false).sp + 0x60#64 = (s b).sp := fun b => by
    rw [aB_add]
    cases b
    · rfl
    · exact c.low.2.2.2.2.2.2.2.1
  have hTs : ∀ b, SV (U b) (T' b) ((s b).regs.read 30) (s b).sp (nMF U g w p'.sc p.sc mA FM cnt b) (r b) none
      (U b).os := fun b => (hr' b).1.cast (R b).1 (hsp b) rfl (fun _ => rfl)
  refine Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨(hTs b).status, (hTs b).pc, (hTs b).sp⟩)) ?_
  have habi : ∀ b, Arm64Ct.AbiReturn (s b) (T' b) := fun b =>
    ⟨(hTs b).status, (hTs b).pc, (hTs b).sp,
      fun i h1 h2 => ((hTs b).regs i).trans ((R b).2 i h1 (by omega)),
      fun i h1 h2 => by rw [(hTs b).vregs]; exact hvl b i h1 h2⟩
  have hR := hrest T' (fun b => (hTs b).mem) (fun b => ((hTs b).regs 0#5).trans (hr' b).2.1)
    (fun b => (hTs b).os) habi
  have hpost : ∀ b, SPost env p w' (s b) (T' b) := fun b => by
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hR b
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := nestOs c hni h4 b
    refine ⟨⟨habi b, m1, m2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, m3, m4, m5, m6, m7⟩
    · rw [(hTs b).os]; exact o1
    · rw [(hTs b).os]; exact o2
    · rw [(hTs b).os]; exact o3
    · rw [(hTs b).os]; exact o4
    · rw [(hTs b).os]; exact o5
    · rw [(hTs b).os]; exact o6
    · rw [(hTs b).os]; exact o7
    · exact (((hTs b).regs 0#5).trans (hr' b).2.1).trans (by rw [hw0])
  obtain ⟨q1, q2, q3, w'', q4, q5⟩ := finalSU (P := SPost env p) c htp hvl hfp hEx w' hTs (fun b j h1 h2 => (R b).2 j h1 h2)
    (fun h => by rw [(hr' false).2.2.2, (hr' true).2.2.2]; exact h31 h)
    (by rw [(hr' false).2.1, (hr' true).2.1]) hldM hek hfr hpe hve hML
    h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hpost
  exact qsx_of w' q1 q2 q3 q4 (fun b => ⟨(q5 b).1, (q5 b).2.1, hpost b⟩) hxw hrn

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP62
/-!
# q812 `alloc_slot` (Brief T): `NestFin`'s image and permission facts

- `wrote_final`: the nested path's final memory `nMF` is the recursive call's return memory with
  the bytes `WB ∨ WC` written (the parent slot, the new `meta`, `ctx.usage_by_class[sc]`,
  `ctx.active[sc]`), all read-write there.
- `wbc_img`: no image byte outside `HeapStatic` is written (slots and `meta`s are off the image,
  the two `ctx` words are `HeapStatic`).
- **`nestImg`**: `NestFin`'s five image/permission clauses: the image stays loaded, image
  permissions and VM metadata and the frozen bytes are the entry's (through both calls'
  `EnvKept` and the prologue's writes), permissions and VM metadata agree in the two runs.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CF4 (Ag)
open Q812CI (GF tA tO tRem enM clG clS cl_mem clG_addr clG_mp fa)

theorem inR_off {B x : BitVec 64} {n : Nat} (h : InRange B n x) :
    x = B + BitVec.ofNat 64 (x.toNat - B.toNat) ∧ x.toNat - B.toNat < n := by
  unfold InRange at h
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat - B.toNat < 2 ^ 64 by omega),
    show B.toNat + (x.toNat - B.toNat) = x.toNat by omega]
  exact (Nat.mod_eq_of_lt x.isLt).symm

/-- A byte of a group mapping is read-write (copy of `Q812AM3.top_rw`, for a claimed state). -/
theorem top_rw_cl {st : MallocngState} {m : Memory} {gid idx : Nat}
    (hg : ∀ g ∈ (clS st gid idx).groups, GroupRep m g) {x : BitVec 64} (h : InTopGroup st x) :
    IsRw m x := by
  obtain ⟨g, hgm, hp, hr⟩ := h
  obtain ⟨e, hlt⟩ := inR_off hr
  have hp' : 0 < (clG gid idx g).mapPages := by rw [clG_mp]; exact hp
  have := ((hg _ (cl_mem hgm)).2.2.2.2.2.2.2.2.2.2.2.1 hp').2 (x.toNat - g.groupAddr.toNat)
    (by rw [clG_mp]; exact hlt)
  rw [clG_addr] at this
  rwa [← e] at this

theorem hs_uAd (sc j : Nat) (hsc : sc < 48) (hj : j < 8) : HeapStatic (uAd sc + BitVec.ofNat 64 j) := by
  left
  unfold InRange
  rw [uAd_toNat sc j hsc hj]
  have e : mallocCtxAddr.toNat = 0x1011218 := rfl
  rw [e]; omega

theorem hs_aAd (sc j : Nat) (hsc : sc < 48) (hj : j < 8) : HeapStatic (aAd sc + BitVec.ofNat 64 j) := by
  left
  unfold InRange
  rw [aAd_toNat sc j hsc hj]
  have e : mallocCtxAddr.toNat = 0x1011218 := rfl
  rw [e]; omega

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem wbc_img (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {sc : Nat} (hsc : sc < 48) {a : BitVec 64}
    (hi : InImage a) (hs : ¬ HeapStatic a) : ¬ (WB st mA sc a ∨ WC mA sc a) := by
  have hmeta : ∀ j, j < 40 → a ≠ mA + BitVec.ofNat 64 j := fun j hj he =>
    (X.hsep.1 _ (Or.inr (Or.inl (he ▸ (meta_byte X hfl hm hj).1)))).2.2.2 hi
  rintro ((((ht | ⟨j, -, hj, rfl⟩)) | ⟨j, hj, rfl⟩) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩))
  · exact (X.hsep.1 a (Or.inl ht)).2.2.2 hi
  · exact hmeta j hj rfl
  · exact hs (hs_uAd sc j hsc hj)
  · exact hmeta j (by omega) rfl
  · exact hs (hs_aAd sc j hsc hj)

end

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

set_option maxHeartbeats 1000000 in
/-- The nested path's final memory: the return memory with `WB ∨ WC` written. -/
theorem wrote_final (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (hld : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) (b : Bool) :
    GF env w.st w.rs p'.L g w.idx ∧ FlightOk w.st p'.fl ∧ mA ∈ p'.fl ∧
      Q772.Wrote (fun a => WB w.st mA p.sc a ∨ WC mA p.sc a) (U b).mem (nMF U g w p'.sc p.sc mA FM cnt b) ∧
      (∀ a, WB w.st mA p.sc a ∨ WC mA p.sc a → IsRw (U b).mem a) := by
  have hsc48 := c.sc48
  have hj27 := inner_lt27 c hni
  obtain ⟨k1, k2, k3, k4, kreq, kjs⟩ := nestCnt c hni h4 cnt hc h20
  obtain ⟨g', hgp', hgsc, hxg, X, hfl, hreq, -⟩ := nestPreMem (fun b => (h4 b).2.2) hld (by omega)
  rw [hgp] at hgp'
  cases hgp'
  obtain ⟨mA', e7, h19, hz08, hMrw⟩ := nestMeta c N hni h4
  have emA : mA' = mA := by
    have := List.append_cancel_left (e7.symm.trans hmA)
    simpa using this
  subst emA
  have hm : mA' ∈ p'.fl := by rw [hmA]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have R : MRep (U b) (clS w.st g.groupId w.idx) ∧ CtxRep (U b).mem w.st := by
    obtain ⟨g2, hgp2, -, -, -, -, -, -, hrep, hctx, -⟩ := innerRep (h4 b).2.2
    rw [hgp] at hgp2
    cases hgp2
    exact ⟨hrep, hctx⟩
  have hgs : g.stride = 16 * sizeClassUnits p'.sc := by
    rw [stride_class X.hsi X.hg (by omega), hgsc]
  have hu1 := (Q812C.units_le p'.sc (by omega)).1
  have hn12 : 12 ≤ nN p'.sc := by unfold nN; omega
  have hreqn : nN p'.sc + 4 ≤ g.stride := by unfold nN; omega
  obtain ⟨hfit, hoff⟩ := off_fit (nB3 U g w.idx) (nH16 U g w.idx) (BitVec.setWidth 64 (nCw w)) hreqn
  have hfit' : 16 * nOff U g w p'.sc + 4 + nN p'.sc ≤ g.stride := hfit
  have hQ : cnt * (sizeClassUnits p.sc * 16) = 16 * (sizeClassUnits p.sc * cnt) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hUc : 1 ≤ sizeClassUnits p.sc := (Q812C.units_le p.sc hsc48).1
  have hQ2 : 2 ≤ sizeClassUnits p.sc * cnt := by
    have := Nat.mul_le_mul hUc k3; omega
  have hcf : 4 + 16 * nOff U g w p'.sc + 12 + cnt * (sizeClassUnits p.sc * 16) ≤ g.stride := by
    rw [hQ]; unfold nN at hfit'; rw [kreq] at hreq; omega
  have ho16 : 4 + 16 * nOff U g w p'.sc + 16 ≤ g.stride := by rw [hQ] at hcf; omega
  have hrw' : ∀ c', c' ≤ g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c') :=
    fun c' hc' => slotZ_rw X R.1 hc'
  have hus : U64At (U b).mem (uAd p.sc) (w.st.usageByClass.getD p.sc 0#64) :=
    R.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hact : U64At (U b).mem (aAd p.sc) (activeHeadMeta w.st p.sc) := R.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hUrw : Q772.RwN (U b).mem (uAd p.sc) 8 := fun i hi => (hus i (by simp [leBytes64]; omega)).1
  have hArw : Q772.RwN (U b).mem (aAd p.sc) 8 := fun i hi => (hact i (by simp [leBytes64]; omega)).1
  have WBb := wrote_nestB X hrw' (hMrw b) hUrw hfit' (by omega) (by omega) hcf ho16 FM
    (nHb U g w p'.sc) (w.st.usageByClass.getD p.sc 0#64) (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 (cnt - 1))
    (BitVec.ofNat 64 (cnt - 1))
    ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
    ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read16 (mA' + 0x20#64))
  have WCb := wrote_mC WBb (hMrw b) hArw
  refine ⟨X, hfl, hm, WCb, ?_⟩
  rintro a ((((ht | ⟨j, -, hj, rfl⟩)) | ⟨j, hj, rfl⟩) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩))
  · exact top_rw_cl R.1.2.2.2.1 ht
  · exact hMrw b j hj
  · exact hUrw j hj
  · exact hMrw b j (by omega)
  · exact hArw j hj

/-- `NestFin`'s image and permission clauses. -/
theorem nestImg (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h2 : ∀ b, ImageLoaded (U b))
    (h3 : Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) :
    (∀ b (u : State), u.mem = nMF U g w p'.sc p.sc mA FM cnt b → ImageLoaded u) ∧
    (∀ b a, InImage a → (nMF U g w p'.sc p.sc mA FM cnt b).perm a = (s b).mem.perm a ∧
      (nMF U g w p'.sc p.sc mA FM cnt b).vmMeta a = (s b).mem.vmMeta a) ∧
    (∀ b a, FrozenStatic a → (nMF U g w p'.sc p.sc mA FM cnt b).read8 a = (s b).mem.read8 a) ∧
    (∀ a, (nMF U g w p'.sc p.sc mA FM cnt false).perm a = (nMF U g w p'.sc p.sc mA FM cnt true).perm a) ∧
    (∀ a, (nMF U g w p'.sc p.sc mA FM cnt false).vmMeta a =
      (nMF U g w p'.sc p.sc mA FM cnt true).vmMeta a) := by
  have W := fun b => wrote_final c N hni h2 h4 cnt hc h20 hgp hmA FM b
  have hsc48 := c.sc48
  have nW : ∀ b a, InImage a → ¬ HeapStatic a → ¬ (WB w.st mA p.sc a ∨ WC mA p.sc a) :=
    fun b a hi hs => wbc_img (W b).1 (W b).2.1 (W b).2.2.1 hsc48 hi hs
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  refine ⟨fun b u hu => ?_, fun b a ha => ?_, fun b a hf => ?_, fun a => ?_, fun a => ?_⟩
  · have Wb := (W b).2.2.2.1
    obtain ⟨g2, -, -, -, -, -, -, -, -, hctx, -⟩ := innerRep (h4 b).2.2
    refine Q812AM3.imageLoaded_img (h2 b) (fun a ha => ?_) (fun a ha hn q hq => ?_)
      (fun a ha => Q812AM3.ctx_rw hctx ha)
    · rw [hu]; exact ⟨Wb.perm a, Wb.vm a, fun hs => Wb.rd a (nW b a ha hs)⟩
    · rw [hu] at hn
      by_cases hw : WB w.st mA p.sc a ∨ WC mA p.sc a
      · exact Q812AM3.rw_frozen ((W b).2.2.2.2 a hw) hq
      · exact absurd ⟨Wb.perm a, Wb.vm a, Wb.rd a hw⟩ hn
  · obtain ⟨v, hv, -⟩ := hV b
    obtain ⟨v0, hv0, -⟩ := hT0 b
    have Wb := (W b).2.2.2.1
    rw [Wb.perm, Wb.vm, ((h4 b).1.2.1 a ha).1, ((h4 b).1.2.1 a ha).2, hv.mem,
      ((P.post b).1.2.1 a ha).1, ((P.post b).1.2.1 a ha).2, hv0.mem]
    exact ⟨(G.wr b).perm a, (G.wr b).vm a⟩
  · obtain ⟨v, hv, -⟩ := hV b
    obtain ⟨v0, hv0, -⟩ := hT0 b
    have Wb := (W b).2.2.2.1
    have hi : InImage a := Q812W2.img_frozen hf
    have hs : ¬ HeapStatic a := fun hs => Q812AM3.heapStatic_not_frozen hs hf
    rw [Wb.rd a (nW b a hi hs), (h4 b).1.2.2 a hf, hv.mem, (P.post b).1.2.2 a hf, hv0.mem]
    refine (G.wr b).rd a ?_
    rintro (h | h)
    · exact (c.faOth b h).2 hi
    · exact hs (G.hwimg a h hi)
  · rw [(W false).2.2.2.1.perm, (W true).2.2.2.1.perm]; exact h3.2.2.2.2.1 a
  · rw [(W false).2.2.2.1.vm, (W true).2.2.2.1.vm]; exact h3.2.2.2.2.2.1 a

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP63
/-!
# q812 `alloc_slot` (Brief T): `NestFin` without its image clauses (`NestFin2`)

`nestImg` (NP62) discharges `NestFin`'s image and permission clauses. **`NestFin2`** is what is
left: the child claim `w'` (`idx = 0`), `Ext`, `RegNew`, the low equivalence of the final memory's
bytes (`hML`), and `SPost`'s memory clauses. `nestFin_of : NestFin2 env → NestFin env`;
**`allocSlot_dev4`**: the published statement from `FastKX`, `AvKX`, `VK.GrpMap (QSX)` and `NestFin2`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2

theorem nestFin_of {env : HeapEnv} (hF : NestFin2 env) : NestFin env := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM
  obtain ⟨w', hw0, hxw, hrn, hML, hrest⟩ := hF p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM
  obtain ⟨i1, i2, i3, i4, i5⟩ := nestImg c N hni h2 h3 h4 cnt hc h20 hgp e7 FM
  exact ⟨w', hw0, hxw, hrn, i1, i2, i3, i4, i5, hML, hrest⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP64
/-!
# q812 `alloc_slot` (Brief T): the final memory's bytes agree in the two runs (`NestFin`'s `hML`)

- `inner_pub`: a byte public for the outer call is public for the inner call (`secN2`'s memory
  secrets are the outer caller's and stack bytes below `sp`s under the outer entry `sp`).
- `ml_mLp`, `ml_nML`, `ml_nMF`: the nested path's stores keep two memories' agreement outside the
  outer secrets, when they store the same values; `nMF`'s only run-dependent values (`hb2`, `H`:
  a byte of the parent slot and a half-word of the new `meta`, read back) are public.
- **`nestML`**: `NestFin`'s `hML`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA ML regA_in tA_add)

theorem ml_mLp {A : BitVec 64 → Prop} {m1 m2 : Memory} (h : ML A m1 m2) (a st : BitVec 64) :
    ∀ i, ML A (mLp m1 a st i) (mLp m2 a st i)
  | 0 => h
  | i + 1 => (ml_mLp h a st i).sized _ _ _

theorem ml_nML {A : BitVec 64 → Prop} {U : Bool → State} {g : GroupDesc} {w : MOut} {j : Nat}
    {mA FM : BitVec 64} {S cnt : Nat} (h : ML A (U false).mem (U true).mem) :
    ML A (nML U g w j mA FM S cnt false) (nML U g w j mA FM S cnt true) := by
  unfold nML mN1
  exact ml_mLp (((Q812CI.ML.enf h _ _ _ _ _).sized _ _ _).sized _ _ _) _ _ _

theorem ml_nMF {A : BitVec 64 → Prop} {U : Bool → State} {g : GroupDesc} {w : MOut} {j sc : Nat}
    {mA FM : BitVec 64} {cnt : Nat}
    (h : ML A (nML U g w j mA FM (sizeClassUnits sc * 16) cnt false)
      (nML U g w j mA FM (sizeClassUnits sc * 16) cnt true))
    (hb : (nML U g w j mA FM (sizeClassUnits sc * 16) cnt false).read8 (nP U g w j + 8#64) =
      (nML U g w j mA FM (sizeClassUnits sc * 16) cnt true).read8 (nP U g w j + 8#64))
    (hH : (nML U g w j mA FM (sizeClassUnits sc * 16) cnt false).read16 (mA + 0x20#64) =
      (nML U g w j mA FM (sizeClassUnits sc * 16) cnt true).read16 (mA + 0x20#64)) :
    ML A (nMF U g w j sc mA FM cnt false) (nMF U g w j sc mA FM cnt true) := by
  unfold nMF mC mB mB6
  rw [hb, hH]
  exact ((((((((((h.sized _ _ _).sized _ _ _).sized _ _ _).sized _ _ _).sized _ _ _).sized _ _ _).sized _ _ _).sized
    _ _ _).w64 _ _).w64 _ _).sized _ _ _

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem inner_pub (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    {a : BitVec 64} (ha : ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a) :
    ¬ (mSecOut p' (fun i => i = 0#5) (T false)).mem a := by
  obtain ⟨X0, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  obtain ⟨v0, hv0, -⟩ := hT0 false
  have h0sp : (T0 false).sp.toNat ≤ (s false).sp.toNat := by rw [hv0.sp, c.aBn]; omega
  have h1sp : (T false).sp.toNat ≤ (s false).sp.toNat := Nat.le_of_lt (N.spl false)
  intro hm
  unfold mSecOut Arm64Ct.Secrets.afterCall at hm
  simp only [e8, e3, V4.K.secN2, pA, mSecOut, Arm64Ct.Secrets.afterCall] at hm
  apply ha
  show p.sec.mem a ∨ stackBelow p.stackLo (s false).sp a
  rcases hm with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr ⟨h.1, by have := h.2; omega⟩
  · exact Or.inr ⟨h.1, by have := h.2; omega⟩

theorem pub_of (c : SC env p s) {a : BitVec 64} (hnl : ¬ InLive p.L a) (hno : ¬ env.others a) :
    ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a := by
  rintro (h | h)
  · rcases (c.sec false).1 a h with h' | h'
    · exact hnl h'
    · exact hno h'
  · exact hno ((c.sec false).2.2 a h)

set_option maxHeartbeats 1000000 in
/-- `NestFin`'s `hML`. -/
theorem nestML (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h2 : ∀ b, ImageLoaded (U b))
    (h3 : Arm64Ct.LowEq (mSecOut p' (fun i => i = 0#5) (T false)) (U false) (U true))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) :
    ∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a →
      (nMF U g w p'.sc p.sc mA FM cnt false).read8 a = (nMF U g w p'.sc p.sc mA FM cnt true).read8 a := by
  have hU : ML (mSecOut p (fun i => i = 0#5) (s false)).mem (U false).mem (U true).mem :=
    fun a ha => h3.2.2.2.2.2.2.1 a (inner_pub c N hni ha)
  have hN := ml_nML (g := g) (w := w) (j := p'.sc) (mA := mA) (FM := FM) (S := sizeClassUnits p.sc * 16)
    (cnt := cnt) hU
  obtain ⟨X, hfl, hm, -, -⟩ := wrote_final c N hni h2 h4 cnt hc h20 hgp hmA FM false
  have e6 : p'.L = p.L := by
    obtain ⟨X0, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, -⟩ := hni
    exact e6
  -- the parent slot's bytes are public
  have hslot : ∀ k, k < g.stride →
      ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem (tA g.groupAddr g.stride w.idx k) := fun k hk => by
    have ha := regA_in (g := g) (idx := w.idx) ⟨k, hk, rfl⟩
    exact pub_of c (e6 ▸ X.live ha) (X.sep ha).1
  -- the new `meta`'s bytes are public
  have hmeta : ∀ i, i < 40 → ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem (mA + BitVec.ofNat 64 i) :=
    fun i hi => by
      have hma := (meta_byte X hfl hm hi).1
      exact pub_of c (e6 ▸ Q812Fr2.meta_noLive X.hsi X.hsep X.habs hma)
        (X.hsep.1 _ (Or.inr (Or.inl hma))).2.2.1
  -- the offset of `P + 8` in the slot
  have hsc48 := c.sc48
  have hj27 := inner_lt27 c hni
  obtain ⟨k1, k2, k3, k4, kreq, kjs⟩ := nestCnt c hni h4 cnt hc h20
  obtain ⟨g', hgp', hgsc, hxg, X', hfl', hreq, -⟩ := nestPreMem (fun b => (h4 b).2.2) h2 (by omega)
  rw [hgp] at hgp'
  cases hgp'
  have hu1 := (Q812C.units_le p'.sc (by omega)).1
  have hgs : g.stride = 16 * sizeClassUnits p'.sc := by
    rw [stride_class X.hsi X.hg (by omega), hgsc]
  have hreqn : nN p'.sc + 4 ≤ g.stride := by unfold nN; omega
  obtain ⟨hfit, hoff⟩ := off_fit (nB3 U g w.idx) (nH16 U g w.idx) (BitVec.setWidth 64 (nCw w)) hreqn
  have hfit' : 16 * nOff U g w p'.sc + 4 + nN p'.sc ≤ g.stride := hfit
  have hn12 : 12 ≤ nN p'.sc := by unfold nN; omega
  have hP8 : nP U g w p'.sc + 8#64 = tA g.groupAddr g.stride w.idx (4 + 16 * nOff U g w p'.sc + 8) := by
    unfold nP
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, tA_add]
  have hb : (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt false).read8 (nP U g w p'.sc + 8#64) =
      (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt true).read8 (nP U g w p'.sc + 8#64) := by
    rw [hP8]; exact hN _ (hslot _ (by omega))
  have hH : (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt false).read16 (mA + 0x20#64) =
      (nML U g w p'.sc mA FM (sizeClassUnits p.sc * 16) cnt true).read16 (mA + 0x20#64) := by
    refine (Q812CI.rd16_congr (hN _ (hmeta 32 (by omega))).symm ?_).symm
    rw [show mA + 0x20#64 + 1#64 = mA + BitVec.ofNat 64 33 by rw [BitVec.add_assoc]; rfl]
    exact (hN _ (hmeta 33 (by omega))).symm
  exact ml_nMF hN hb hH

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP65
/-!
# q812 `alloc_slot` (Brief T): `NestFin3`, the nested path's residual after `nestImg` and `nestML`

**`NestFin3`**: the child claim `w'` (`idx = 0`) with `Ext p w'`, `RegNew p w' (s b)`, and `SPost`'s
memory clauses (`MemFrame`, `PermKept`, `StateInv`, `AvailNotLazy`, `MBody`, `MGrow`, `ClaimOk`) at
any final state whose memory is `nMF`. `nestFin2_of : NestFin3 env → NestFin2 env`;
**`allocSlot_dev5`**: the published statement from `FastKX`, `AvKX`, `VK.GrpMap (QSX)` and `NestFin3`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2

theorem nestFin2_of {env : HeapEnv} (hF : NestFin3 env) : NestFin2 env := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM
  obtain ⟨w', hw0, hxw, hrn, hrest⟩ := hF p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM
  exact ⟨w', hw0, hxw, hrn, nestML c N hni h2 h3 h4 cnt hc h20 hgp e7 FM, hrest⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP66
/-!
# q812 `alloc_slot` (Brief T): the nested insertion's hypotheses `NL` at the recursive return

**`nestNL`**: on the nested path, `NL w.st g w.idx off n p.sc (cnt - 1) mA` holds for the parent
group `g = w.st.groups[w.gPos]` (the inner call's claim), `off = nOff`, `n = nN p'.sc` (the
child's bytes), the outer class `p.sc`, `cnt` slots and alloc_meta's `meta` `mA`. `nP_slot`: the
child group's address `g.slotAddr idx + 16 * off` is `nP`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add)

theorem nP_slot (U : Bool → State) (g : GroupDesc) (w : MOut) (j : Nat) :
    g.slotAddr w.idx + BitVec.ofNat 64 (16 * nOff U g w j) = nP U g w j := by
  unfold nP tA GroupDesc.slotAddr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

set_option maxHeartbeats 1000000 in
theorem nestNL (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h2 : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (hx : Ext p' w)
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA]) :
    NL w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA := by
  have hsc48 := c.sc48
  have hj27 := inner_lt27 c hni
  have hlt := sc_lt_inner c hni
  obtain ⟨k1, k2, k3, k4, kreq, kjs⟩ := nestCnt c hni h4 cnt hc h20
  obtain ⟨g', hgp', hgsc, hxg, X, hfl, hreq, -⟩ := nestPreMem (fun b => (h4 b).2.2) h2 (by omega)
  rw [hgp] at hgp'
  cases hgp'
  obtain ⟨g2, hgp2, -, -, -, -, hbit, -⟩ := innerRep (h4 false).2.2
  rw [hgp] at hgp2
  cases hgp2
  have hu1 := (Q812C.units_le p'.sc (by omega)).1
  have hgs : g.stride = 16 * sizeClassUnits p'.sc := by
    rw [stride_class X.hsi X.hg (by omega), hgsc]
  have hreqn : nN p'.sc + 4 ≤ g.stride := by unfold nN; omega
  obtain ⟨hfit, hoff⟩ := off_fit (nB3 U g w.idx) (nH16 U g w.idx) (BitVec.setWidth 64 (nCw w)) hreqn
  have hfit' : 16 * nOff U g w p'.sc + 4 + nN p'.sc ≤ g.stride := hfit
  have hoff' : nOff U g w p'.sc < 256 := hoff
  rw [hmA] at hfl
  obtain ⟨hcmc, hcmf, hcmg⟩ := cm_last hfl
  have hm : mA ∈ p.fl ++ [mA] := List.mem_append_right _ (List.mem_singleton_self _)
  have hma := (meta_byte X hfl hm (i := 0) (by omega)).1
  rw [show mA + BitVec.ofNat 64 0 = mA by simp] at hma
  have hmA16 := (X.hsep.1 _ (Or.inr (Or.inl hma))).1
  -- the child's first and last bytes lie in the parent's group mapping
  have hP0 := X.hsep.1 _ (Or.inl (slot_top X (c := 4 + 16 * nOff U g w p'.sc) (by omega)))
  have hPn := X.hsep.1 _ (Or.inl (slot_top X (c := 4 + 16 * nOff U g w p'.sc + nN p'.sc) (by omega)))
  have hPt : (nP U g w p'.sc).toNat = g.groupAddr.toNat + (12 + w.idx * g.stride + (4 + 16 * nOff U g w p'.sc)) := by
    have := X.F.fp; have := X.F.bound
    have hm' := mul_succ_le (S := g.stride) (show w.idx < g.lastIdx + 1 by have := X.F.len; have := X.hidx; omega)
    exact toNat_add_ofNat _ _ (by omega)
  have hPnt : (tA g.groupAddr g.stride w.idx (4 + 16 * nOff U g w p'.sc + nN p'.sc)).toNat =
      (nP U g w p'.sc).toNat + nN p'.sc := by
    have := X.F.fp; have := X.F.bound
    have hm' := mul_succ_le (S := g.stride) (show w.idx < g.lastIdx + 1 by have := X.F.len; have := X.hidx; omega)
    rw [hPt]
    rw [show tA g.groupAddr g.stride w.idx (4 + 16 * nOff U g w p'.sc + nN p'.sc) =
      g.groupAddr + BitVec.ofNat 64 (12 + w.idx * g.stride + (4 + 16 * nOff U g w p'.sc + nN p'.sc)) from rfl]
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hga : g.groupAddr.toNat % 16 = 0 := (si_wf X.hsi g X.hg).2.2.2.2.1
  have hZ16 : g.stride % 16 = 0 := by rw [hgs]; omega
  have hUs : sizeClassStride p.sc = 16 * sizeClassUnits p.sc := by unfold sizeClassStride UNIT; omega
  have hQ : (cnt - 1 + 1) * sizeClassStride p.sc = 16 * (sizeClassUnits p.sc * cnt) := by
    rw [hUs, show cnt - 1 + 1 = cnt by omega]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hside : 16 * (sizeClassUnits p.sc * cnt) + 16 ≤ g.stride := by
    rw [kreq] at hreq; omega
  have hub := (Q812C.units_le p'.sc (by omega)).2
  refine ⟨X.hsi, X.hg, X.hidx, X.hfree, hbit, by omega, by omega, by omega, by rw [hgsc]; exact hlt,
    hring_nest c hni hx, ?_, hcmc, hcmf, hcmg, by omega, ?_, ?_, ?_, by rw [hQ]; rw [hgs] at hside; omega, ?_⟩
  · intro h0; rw [h0] at hmA16; simp at hmA16
  · rw [nP_slot]; intro h0; have := hP0.1; rw [show tA g.groupAddr g.stride w.idx (4 + 16 * nOff U g w p'.sc) = nP U g w p'.sc from rfl, h0] at this; simp at this
  · rw [nP_slot, hPt]; have : (w.idx * g.stride) % 16 = 0 := by rw [Nat.mul_mod, hZ16]; simp
    omega
  · rw [nP_slot]; have := hPn.2.1; rw [hPnt] at this; unfold PURE_USER_VA_LIMIT; omega
  · rw [hQ]; rw [kreq] at hreq; rw [hgs] at hreq; unfold nN; omega

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP68
/-!
# q812 `alloc_slot` (Brief T): `PermKept` and `AvailNotLazy` at the nested path's return

- `lazy_vm`: `isLazyFree` is a function of the VM metadata.
- **`nestPK`**: `PermKept env.others` from the entry to the final state (the stores keep
  permissions; both calls' `PermKept`; the prologue's `Wrote`).
- **`nestANL`**: `AvailNotLazy` of the final state for `nW`'s state (`niS` keeps the reservation
  fields; the stores keep VM metadata; the inner call's `AvailNotLazy`).
- **`NestFin5`**: `NestFin4` without these; `nestFin4_of`; **`allocSlot_dev7`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2

theorem lazy_vm {m m' : Memory} {a : BitVec 64} (h : m.vmMeta a = m'.vmMeta a) :
    m.isLazyFree a = m'.isLazyFree a := by
  have e : ∀ m : Memory, m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := fun m => by
    unfold Mem.isLazyFree Mem.vmMeta
    rcases m.cells a with _ | ⟨_ | ⟨pp, v⟩, x⟩ <;> rfl
  rw [e m, e m', h]

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem nestPK (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h2 : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) (T' : Bool → State) (hm : ∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b)
    (b : Bool) : Arm64Ct.PermKept env.others (s b) (T' b) := by
  have Wb := (wrote_final c N hni h2 h4 cnt hc h20 hgp hmA FM b).2.2.2.1
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  obtain ⟨v, hv, -⟩ := hV b
  obtain ⟨v0, hv0, -⟩ := hT0 b
  intro a ha
  rw [hm b, Wb.perm, Wb.vm, ((h4 b).2.2.1.2.2.1 a ha).1, ((h4 b).2.2.1.2.2.1 a ha).2, hv.mem,
    ((P.post b).2.2.1.2.2.1 a ha).1, ((P.post b).2.2.1.2.2.1 a ha).2, hv0.mem]
  exact ⟨(G.wr b).perm a, (G.wr b).vm a⟩

theorem nestANL (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h2 : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) (T' : Bool → State) (hm : ∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b)
    (b : Bool) : AvailNotLazy (T' b) (nW U g w p'.sc p.sc mA cnt).st := by
  have Wb := (wrote_final c N hni h2 h4 cnt hc h20 hgp hmA FM b).2.2.2.1
  intro i hi
  show (T' b).mem.isLazyFree (w.st.availMetaAreaBrk + BitVec.ofNat 64 i) = false
  rw [hm b, lazy_vm (Wb.vm _)]
  exact (h4 b).2.2.2.2.2.1 i hi

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP69
/-!
# q812 `alloc_slot` (Brief T): `RegNew` on the nested path

- `reg_ni`: the regions of the state after the nested insertion are those of the state before
  (the child group has no mapping of its own).
- `none_back`: a byte unmapped at a call's return was unmapped at entry or lies in the call's
  input regions (`MCallPost`'s `MemFrame`/`PermKept`, `EnvKept` on the image).
- **`nestRegNew`**: `RegNew p (nW ..) (s b)`: through the inner call's `RegNew`, alloc_meta's,
  and the prologue (`GS`: `X = stM p.st f ar`, same regions).
- **`NestFin6`**: `NestFin5` without `RegNew`; `nestFin5_of`; **`allocSlot_dev8`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (cmG cmG_mp cmG_addr)

theorem reg_ni {st : MallocngState} {g : GroupDesc} {idx off preq sc lastIdx : Nat} {cm : BitVec 64}
    {rs : List (BitVec 64 × Nat)} {a : BitVec 64}
    (h : InMRegion (niS st g idx off preq sc lastIdx cm) rs a) : InMRegion st rs a := by
  rcases h with h | h | h | h
  · left
    obtain ⟨y, hy, hp, hr⟩ := h
    have hy' : y ∈ st.groups.map (cmG g.groupId idx (niSl st preq off)) ++
        [niC st g idx off preq sc lastIdx cm] := hy
    rcases List.mem_append.1 hy' with hy' | hy'
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy'
      rw [_root_.Q812CI.cmG_mp] at hp
      rw [_root_.Q812CI.cmG_mp, _root_.Q812CI.cmG_addr] at hr
      exact ⟨x, hx, hp, hr⟩
    · rw [List.mem_singleton] at hy'
      subst hy'
      exact absurd hp (by simp [niC])
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem none_back {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {lo : BitVec 64} {s0 s1 : State}
    (hc : MCallPost env L st rs fl lo s0 s1) (hk : EnvKept s0 s1)
    (hstk : ∀ a, stackBelow lo s0.sp a → env.others a) {a : BitVec 64} (h : s1.mem.perm a = none) :
    s0.mem.perm a = none ∨ InMRegion st rs a := by
  by_cases hi : InImage a
  · left; rw [← (hk.2.1 a hi).1]; exact h
  by_cases hm : MFp L st rs fl lo s0 a
  · rcases hm with ⟨hr, -, -⟩ | hs | ⟨hn, -⟩ | hs | he
    · exact Or.inr hr
    · exact absurd (heapStatic_image hs) hi
    · exact Or.inl hn
    · left; rw [← (hc.2.2.1 a (hstk a hs)).1]; exact h
    · exact absurd (errno_img he) hi
  · left; rw [← (hc.2.1 a hm).1]; exact h

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem nestRegNew (c : SC env p s) (hni : V4.K.NIvK env p s p' T) (hr : ∀ b, RegNew p' w (T b))
    {g : GroupDesc} {mA : BitVec 64} (cnt : Nat) (b : Bool) :
    RegNew p (nW U g w p'.sc p.sc mA cnt) (s b) := by
  intro a ha
  have ha' : InMRegion w.st w.rs a := reg_ni ha
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  obtain ⟨v, hv, -⟩ := hV b
  obtain ⟨v0, hv0, -⟩ := hT0 b
  obtain ⟨f, ar, hf, hX⟩ := G.gm
  have hsP : (T0 b).mem.perm a = none → (s b).mem.perm a = none := fun h => by
    rw [← (G.wr b).perm, ← hv0.mem]; exact h
  have hXr : InMRegion X p.rs a → InMRegion p.st p.rs a := fun h => by
    rw [hX] at h; exact hf.rt.reg h
  have hsp : (s b).sp = (s false).sp := by
    cases b
    · rfl
    · exact c.low.2.2.2.2.2.2.2.1.symm
  have hstk : ∀ a, stackBelow (pA p (s false) X).stackLo (T0 b).sp a → env.others a := fun a h => by
    refine (c.sec b).2.2 a ⟨h.1, ?_⟩
    have := h.2
    rw [hv0.sp, c.aBn] at this
    rw [hsp]
    have := c.sp96
    omega
  rcases hr b a ha' with h | h
  · rw [e4, e5] at h
    rcases (P.post b).2.2.2.2.2.2.2.2.2.2.2 a h with h | h
    · exact Or.inl (hXr h)
    · exact Or.inr (hsP h)
  · rw [hv.mem] at h
    rcases none_back (P.post b).2.2.1 (P.post b).1 hstk h with h' | h'
    · exact Or.inr (hsP h')
    · exact Or.inl (hXr h')

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP70
/-!
# q812 `alloc_slot` (Brief T): `MGrow` on the nested path

**`nestMGrow`**: `MGrow p.st (nW ..).st p.rs w.rs p.fl (s b) (T' b)` at the nested path's return:
physical memory (`mPhys_ni`, both calls' `MGrow`, `GM.phys`), mapped bytes and regions (both
calls' `MGrow`, `reg_ni'`), and the `meta_area` count: at most one page more, because when
alloc_meta adds a page it leaves `100` `meta`s free (its accounting identity with all earlier
`meta`s in use), so the inner call adds none (`Ext`); the `101` clause from whichever call added
the page. **`NestFin7`**: the residual `MemFrame` and `MBody`; `nestFin6_of`; **`allocSlot_dev9`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (cmG cmG_mp cmG_addr)

theorem reg_ni' {st : MallocngState} {g : GroupDesc} {idx off preq sc lastIdx : Nat} {cm : BitVec 64}
    {rs : List (BitVec 64 × Nat)} {a : BitVec 64}
    (h : InMRegion st rs a) : InMRegion (niS st g idx off preq sc lastIdx cm) rs a := by
  rcases h with h | h | h | h
  · left
    obtain ⟨x, hx, hp, hr⟩ := h
    refine ⟨cmG g.groupId idx (niSl st preq off) x, ?_, by rw [_root_.Q812CI.cmG_mp]; exact hp,
      by rw [_root_.Q812CI.cmG_mp, _root_.Q812CI.cmG_addr]; exact hr⟩
    show _ ∈ st.groups.map (cmG g.groupId idx (niSl st preq off)) ++ [niC st g idx off preq sc lastIdx cm]
    exact List.mem_append_left _ (List.mem_map_of_mem hx)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

set_option maxHeartbeats 1000000 in
theorem nestMGrow (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h2 : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (hx : Ext p' w)
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) (T' : Bool → State) (hm : ∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b)
    (ho : ∀ b, (T' b).os = (U b).os) (b : Bool) :
    MGrow p.st (nW U g w p'.sc p.sc mA cnt).st p.rs (nW U g w p'.sc p.sc mA cnt).rs p.fl (s b) (T' b) := by
  have Wb := (wrote_final c N hni h2 h4 cnt hc h20 hgp hmA FM b).2.2.2.1
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  obtain ⟨v, hv, -⟩ := hV b
  obtain ⟨v0, hv0, -⟩ := hT0 b
  obtain ⟨f, ar, hf, hX⟩ := G.gm
  have mg := (P.post b).2.2.2.2.2.2.1
  have mi := (h4 b).2.2.2.2.2.2.2.1
  have hphX : mPhys X = mPhys p.st := by rw [hX]; exact hf.phys
  have hXp : X.metaAreas = p.st.metaAreas ∧ X.nextAllocId = p.st.nextAllocId := by
    rw [hX]; exact ⟨rfl, rfl⟩
  rw [e4, e5] at mi
  rw [hmA] at mi
  show MGrow p.st (niS w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA) p.rs w.rs p.fl (s b) (T' b)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := mg
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := mi
  have hgl := groups_ni_len (st := w.st) (g := g) (idx := w.idx) (off := nOff U g w p'.sc) (preq := nN p'.sc)
    (sc := p.sc) (lastIdx := cnt - 1) (cm := mA)
  have hwg : w0.st.groups.length ≤ w.st.groups.length := by rw [← e4]; exact hx.2.2
  have a4' : X.metaAreas.length ≤ w0.st.metaAreas.length := a4
  have a5' : w0.st.metaAreas.length ≤ X.metaAreas.length + 1 := a5
  -- the accounting: when alloc_meta adds a page, it leaves `100` `meta`s free
  have hXg : X.groups.length = p.st.groups.length := by rw [hX]; simp [Q812NF.stM]
  have idX : 101 * X.metaAreas.length =
      X.groups.length + X.freeMetaRing.length + X.availMetaCount + p.fl.length :=
    (G.body false).2.2.2.2.2.2.2.2.2.1
  have A := (P.post b).2.2
  have hg := A.2.2.2.2.2.2.1
  have idw0 : 101 * w0.st.metaAreas.length =
      X.groups.length + w0.st.freeMetaRing.length + w0.st.availMetaCount + (p.fl.length + 1) := by
    have := A.2.2.2.1.2.2.2.2.2.2.2.2.2.1
    rw [hg.1, List.length_append, List.length_singleton] at this; exact this
  have n3 : X.metaAreas.length < w0.st.metaAreas.length →
      101 * X.metaAreas.length < X.groups.length + (p.fl.length + 1) := fun h => by
    have := a6 h
    rw [hg.1, List.length_append, List.length_singleton] at this; exact this
  have hms : X.metaAreas.length < w0.st.metaAreas.length → metaShort p'.st (slotDepth p'.sc) = false := by
    intro h
    have h1 := n3 h
    have h5 := a5'
    have : metaShort p'.st (slotDepth p'.sc) =
        decide (p'.st.freeMetaRing.length + p'.st.availMetaCount < slotDepth p'.sc) := rfl
    rw [this, e4]
    apply decide_eq_false
    unfold slotDepth
    omega
  have hwg' : X.groups.length ≤ w.st.groups.length := by
    have : w0.st.groups.length = X.groups.length := congrArg List.length hg.1
    omega
  refine ⟨?_, fun a ha => ?_, fun a ha => ?_, ?_, ?_, fun hl => ?_, b7, ?_⟩
  · show (T' b).os.physMemAvail + _ = (s b).os.physMemAvail + _
    rw [ho b, mPhys_ni, ← hphX]
    have e1' : (U b).os.physMemAvail + mPhys w.st = (T b).os.physMemAvail + mPhys w0.st := b1
    have e2' : (Ua b).os.physMemAvail + mPhys w0.st = (T0 b).os.physMemAvail + mPhys X := a1
    rw [hv.os] at e1'
    rw [hv0.os] at e2'
    omega
  · rw [hm b, Wb.perm] at ha
    rcases b2 a ha with h | h
    · rw [hv.mem] at h
      rcases a2 a h with h' | h'
      · left; rw [← (G.wr b).perm, ← hv0.mem]; exact h'
      · exact Or.inr (reg_ni' (b3 a h'))
    · exact Or.inr (reg_ni' h)
  · have h1 : InMRegion X p.rs a := by rw [hX]; exact hf.rt'.reg ha
    exact reg_ni' (b3 a (a3 a h1))
  · show p.st.metaAreas.length ≤ w.st.metaAreas.length
    rw [← hXp.1]; exact Nat.le_trans a4 b4
  · show w.st.metaAreas.length ≤ p.st.metaAreas.length + 1
    rw [← hXp.1]
    by_cases hadd : X.metaAreas.length < w0.st.metaAreas.length
    · rw [hx.2.1 (hms hadd), e4]; omega
    · omega
  · show 101 * p.st.metaAreas.length < (niS w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA).groups.length + p.fl.length
    rw [hgl, ← hXp.1]
    rw [← hXp.1] at hl
    by_cases hadd : X.metaAreas.length < w0.st.metaAreas.length
    · have := n3 hadd; omega
    · have h' : w0.st.metaAreas.length < w.st.metaAreas.length := by
        have : (niS w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA).metaAreas = w.st.metaAreas := rfl
        rw [this] at hl; omega
      have := b6 h'
      simp only [List.length_append, List.length_singleton] at this
      omega
  · show w.st.nextAllocId = p.st.nextAllocId
    rw [b8, a8]; exact hXp.2

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP71
/-!
# q812 `alloc_slot` (Brief T): the nested path's stores with an exact footprint

`WS`: the bytes the nested path stores: the parent slot's bytes `tA G Z idx c` for `c ≤ Z`, the
new `meta`'s `40` bytes, `ctx.usage_by_class[sc]` and `ctx.active[sc]`. (`WB`/`WC` used the whole
group mapping; `MemFrame` needs the exact bytes.)
- **`wrote_fineL`**, **`wrote_fine`**: `Wrote WS` from the return memory to `nMF`'s shape;
- `nix_hdr`; `slot_noLive`: no parent-slot byte `c < Z` is live;
- **`meta_noFlight`**: no byte of a `meta` appended to the flight list is in flight before
  (carved `meta`s of `4096`-aligned pages are `40` bytes apart).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add enM wrote_enM RegA)

theorem insS {G : BitVec 64} {Z idx : Nat} {mA : BitVec 64} {sc c n : Nat} (hc : c + n ≤ Z + 1) :
    Q772.InSet (WS G Z idx mA sc) (tA G Z idx c) n := fun i hi => by
  rw [tA_add]; exact Or.inl ⟨c + i, by omega, rfl⟩

theorem insM {G : BitVec 64} {Z idx : Nat} {mA : BitVec 64} {sc k n : Nat} (hkn : k + n ≤ 40) :
    Q772.InSet (WS G Z idx mA sc) (mA + BitVec.ofNat 64 k) n := fun i hi =>
  Or.inr (Or.inl ⟨k + i, by omega, addk mA k i⟩)

theorem wrote_fineL {m : Memory} {G : BitVec 64} {Z idx : Nat}
    (hrw : ∀ c, c ≤ Z → IsRw m (tA G Z idx c)) {mA : BitVec 64} {sc : Nat}
    (hM : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i)) {n off o cnt S : Nat}
    (hfit : 16 * off + 4 + n ≤ Z) (hn : 1 ≤ n) (ho3 : 3 ≤ o) (ho : o + 12 + cnt * S ≤ Z)
    (FM : BitVec 64) (hb : BitVec 8) :
    ∀ k, k ≤ cnt + 1 → Q772.Wrote (WS G Z idx mA sc) m
      (mLp (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb) (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) k) := by
  have W1 : Q772.Wrote (WS G Z idx mA sc) m (enM G Z idx n off m) :=
    (wrote_enM hfit hn fun c hc => hrw c (by omega)).mono fun a ⟨c, hc, he⟩ =>
      Or.inl ⟨c, by omega, he⟩
  have W2 : Q772.Wrote (WS G Z idx mA sc) m (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb) := by
    unfold mN1
    have w := wrote_step W1 .X64 (FM &&& 4095#64) (insM (k := 32) (by decide))
      (rwn_meta hM (k := 32) (by decide))
    rw [tA_m3 _ _ _ _ ho3]
    exact wrote_step w .B8 _ (insS (by simp [MemWidth.bytes]; omega))
      (rwn_slot hrw (by simp [MemWidth.bytes]; omega))
  intro k
  induction k with
  | zero => intro _; exact W2
  | succ k ih =>
    intro hk
    have hk' := Nat.mul_le_mul_right S (show k ≤ cnt by omega)
    rw [mLp, st_addr]
    exact wrote_step (ih (by omega)) .B8 _ (insS (by simp [MemWidth.bytes]; omega))
      (rwn_slot hrw (by simp [MemWidth.bytes]; omega))

theorem wrote_fine {m : Memory} {G : BitVec 64} {Z idx : Nat}
    (hrw : ∀ c, c ≤ Z → IsRw m (tA G Z idx c)) {mA : BitVec 64}
    (hM : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i)) {sc : Nat}
    (hU : Q772.RwN m (uAd sc) 8) (hA : Q772.RwN m (aAd sc) 8) {n off o cnt S : Nat}
    (hfit : 16 * off + 4 + n ≤ Z) (hn : 1 ≤ n) (ho3 : 3 ≤ o) (ho : o + 12 + cnt * S ≤ Z)
    (ho16 : o + 16 ≤ Z) (FM : BitVec 64) (hb : BitVec 8) (u x28 a1 c2 : BitVec 64) (hb2 : BitVec 8)
    (H : BitVec 16) :
    Q772.Wrote (WS G Z idx mA sc) m
      (mC (mB (mLp (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb)
        (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)) mA
        (tA G Z idx o) sc u x28 a1 c2 hb2 H) mA sc) := by
  have WLm := wrote_fineL (sc := sc) hrw hM hfit hn ho3 ho FM hb (cnt + 1) (Nat.le_refl _)
  have iU : Q772.InSet (WS G Z idx mA sc) (uAd sc) 8 := fun i hi => Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have iA : Q772.InSet (WS G Z idx mA sc) (aAd sc) 8 := fun i hi => Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  have e8 : tA G Z idx o + 8#64 = tA G Z idx (o + 8) := tA_add _ _ _ _ _
  have WBm : Q772.Wrote (WS G Z idx mA sc) m (mB (mLp (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb)
      (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)) mA (tA G Z idx o) sc u x28 a1 c2 hb2 H) := by
    unfold mB mB6
    rw [e8]
    exact wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step
      (wrote_step WLm .X64 _ iU hU) .W32 _ (insM (k := 24) (n := 4) (by omega)) (rwn_meta hM (n := 4) (by omega)))
      .X64 _ (insM (k := 16) (n := 8) (by omega)) (rwn_meta hM (n := 8) (by omega)))
      .W32 _ (insM (k := 28) (n := 4) (by omega)) (rwn_meta hM (n := 4) (by omega)))
      .X64 _ (insS (c := o) (n := 8) (by omega)) (rwn_slot hrw (n := 8) (by omega)))
      .B8 _ (insS (c := o + 8) (n := 1) (by omega)) (rwn_slot hrw (n := 1) (by omega)))
      .W32 _ (insM (k := 24) (n := 4) (by omega)) (rwn_meta hM (n := 4) (by omega)))
      .H16 _ (insM (k := 32) (n := 2) (by omega)) (rwn_meta hM (n := 2) (by omega))
  unfold mC
  have w1 := WBm.trans (Q772.Wrote.w64 mA (fun i hi => Or.inr (Or.inl ⟨i, by omega, rfl⟩))
    (WBm.rwN (fun i hi => hM i (by omega))))
  have w2 := w1.trans (Q772.Wrote.w64 mA (fun i hi => Or.inr (Or.inl ⟨8 + i, by omega, addk mA 8 i⟩))
    (w1.rwN (rwn_meta hM (k := 8) (n := 8) (by omega))))
  exact wrote_step w2 .X64 mA iA hA

theorem nix_hdr {g : GroupDesc} (F : GFacts g) (j : Nat) : NIX g (12 + j * g.stride) := by
  intro k hk o r hs h
  have := F.slot k hk o r hs
  by_cases hjk : j ≤ k
  · have := Nat.mul_le_mul_right g.stride hjk; omega
  · have := Nat.mul_le_mul_right g.stride (show k + 1 ≤ j by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem slot_noLive (X : GF env st rs L g idx) {c : Nat} (hc : c < g.stride) :
    ¬ InLive L (tA g.groupAddr g.stride idx c) :=
  X.live (Q812CI.regA_in ⟨c, hc, rfl⟩)

end

theorem meta_noFlight {st : MallocngState} (hsi : StateInv st) {fl : List (BitVec 64)} {mA : BitVec 64}
    (hfl : FlightOk st (fl ++ [mA])) {j : Nat} (hj : j < 40) : ¬ InFlight fl (mA + BitVec.ofNat 64 j) := by
  rintro ⟨f, hf, hr⟩
  have hnd := hfl.1
  obtain ⟨⟨ma1, hma1, k1, hk1, rfl⟩, -, -⟩ := hfl.2 f (List.mem_append_left _ hf)
  obtain ⟨⟨ma2, hma2, k2, hk2, e2⟩, -, -⟩ := hfl.2 mA (List.mem_append_right _ (List.mem_singleton_self _))
  have c1 := si_metaAreas hsi ma1 hma1
  have c2 := si_metaAreas hsi ma2 hma2
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at c1 c2
  have t1 : (ma1.base + BitVec.ofNat 64 (24 + 40 * k1)).toNat = ma1.base.toNat + (24 + 40 * k1) :=
    toNat_add_ofNat _ _ (by omega)
  have t2 : mA.toNat = ma2.base.toNat + (24 + 40 * k2) := by
    rw [e2]; exact toNat_add_ofNat _ _ (by omega)
  have t3 : (mA + BitVec.ofNat 64 j).toNat = mA.toNat + j := toNat_add_ofNat _ _ (by omega)
  unfold InRange at hr
  rw [t1, t3, t2] at hr
  have he : ma1.base + BitVec.ofNat 64 (24 + 40 * k1) = mA := by
    apply BitVec.eq_of_toNat_eq
    rw [t1, t2]
    by_cases hb : ma1.base.toNat = ma2.base.toNat
    · rw [hb] at hr ⊢; omega
    · have : ma1.base.toNat + 4096 ≤ ma2.base.toNat ∨ ma2.base.toNat + 4096 ≤ ma1.base.toNat := by omega
      omega
  rw [he] at hf
  have := (List.nodup_append.1 hnd).2.2
  simp at this
  exact this mA hf rfl

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP72
/-!
# q812 `alloc_slot` (Brief T): `MemFrame` on the nested path

- `regChain`: a region byte of the inner call's output state is a region byte at entry or was
  unmapped at entry (inner `RegNew`, alloc_meta's, the prologue's `GM`).
- `wrote_fineF`: the final memory is the return memory with exactly `WS` written.
- **`nestMF`**: `MemFrame (MFp p.L p.st p.rs p.fl p.stackLo (s b)) (s b) (T' b)`, given that the
  parent slot's end byte `tA G Z idx Z` is not live (`hZ`; the child's end marker lands there
  exactly when the child fills the parent slot): a byte outside the outer footprint is outside
  `WS`, the inner call's footprint, alloc_meta's footprint and the prologue's writes.
- **`NestFin8`**: the residual `hZ` and `MBody`; `nestFin7_of`; **`allocSlot_dev10`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS)

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem regChain (c : SC env p s) (hni : V4.K.NIvK env p s p' T) (hr : ∀ b, RegNew p' w (T b))
    (b : Bool) {a : BitVec 64} (ha' : InMRegion w.st w.rs a) :
    InMRegion p.st p.rs a ∨ (s b).mem.perm a = none := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  obtain ⟨v, hv, -⟩ := hV b
  obtain ⟨v0, hv0, -⟩ := hT0 b
  obtain ⟨f, ar, hf, hX⟩ := G.gm
  have hsP : (T0 b).mem.perm a = none → (s b).mem.perm a = none := fun h => by
    rw [← (G.wr b).perm, ← hv0.mem]; exact h
  have hXr : InMRegion X p.rs a → InMRegion p.st p.rs a := fun h => by
    rw [hX] at h; exact hf.rt.reg h
  have hsp : (s b).sp = (s false).sp := by
    cases b
    · rfl
    · exact c.low.2.2.2.2.2.2.2.1.symm
  have hstk : ∀ a, stackBelow (pA p (s false) X).stackLo (T0 b).sp a → env.others a := fun a h => by
    refine (c.sec b).2.2 a ⟨h.1, ?_⟩
    have := h.2
    rw [hv0.sp, c.aBn] at this
    rw [hsp]
    have := c.sp96
    omega
  rcases hr b a ha' with h | h
  · rw [e4, e5] at h
    rcases (P.post b).2.2.2.2.2.2.2.2.2.2.2 a h with h | h
    · exact Or.inl (hXr h)
    · exact Or.inr (hsP h)
  · rw [hv.mem] at h
    rcases none_back (P.post b).2.2.1 (P.post b).1 hstk h with h' | h'
    · exact Or.inr (hsP h')
    · exact Or.inl (hXr h')

set_option maxHeartbeats 1000000 in
/-- The final memory: the return memory with exactly `WS` written. -/
theorem wrote_fineF (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (hld : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) (b : Bool) :
    GF env w.st w.rs p'.L g w.idx ∧ FlightOk w.st p'.fl ∧
      Q772.Wrote (WS g.groupAddr g.stride w.idx mA p.sc) (U b).mem (nMF U g w p'.sc p.sc mA FM cnt b) := by
  have hsc48 := c.sc48
  have hj27 := inner_lt27 c hni
  obtain ⟨k1, k2, k3, k4, kreq, kjs⟩ := nestCnt c hni h4 cnt hc h20
  obtain ⟨g', hgp', hgsc, hxg, X, hfl, hreq, -⟩ := nestPreMem (fun b => (h4 b).2.2) hld (by omega)
  rw [hgp] at hgp'
  cases hgp'
  obtain ⟨mA', e7, h19, hz08, hMrw⟩ := nestMeta c N hni h4
  have emA : mA' = mA := by
    have := List.append_cancel_left (e7.symm.trans hmA)
    simpa using this
  subst emA
  have R : MRep (U b) (clS w.st g.groupId w.idx) ∧ CtxRep (U b).mem w.st := by
    obtain ⟨g2, hgp2, -, -, -, -, -, -, hrep, hctx, -⟩ := innerRep (h4 b).2.2
    rw [hgp] at hgp2
    cases hgp2
    exact ⟨hrep, hctx⟩
  have hgs : g.stride = 16 * sizeClassUnits p'.sc := by
    rw [stride_class X.hsi X.hg (by omega), hgsc]
  have hu1 := (Q812C.units_le p'.sc (by omega)).1
  have hreqn : nN p'.sc + 4 ≤ g.stride := by unfold nN; omega
  obtain ⟨hfit, hoff⟩ := off_fit (nB3 U g w.idx) (nH16 U g w.idx) (BitVec.setWidth 64 (nCw w)) hreqn
  have hfit' : 16 * nOff U g w p'.sc + 4 + nN p'.sc ≤ g.stride := hfit
  have hQ : cnt * (sizeClassUnits p.sc * 16) = 16 * (sizeClassUnits p.sc * cnt) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hcf : 4 + 16 * nOff U g w p'.sc + 12 + cnt * (sizeClassUnits p.sc * 16) ≤ g.stride := by
    rw [hQ]; unfold nN at hfit'; rw [kreq] at hreq; omega
  have hUc : 1 ≤ sizeClassUnits p.sc := (Q812C.units_le p.sc hsc48).1
  have hQ2 : 2 ≤ sizeClassUnits p.sc * cnt := by
    have := Nat.mul_le_mul hUc k3; omega
  have ho16 : 4 + 16 * nOff U g w p'.sc + 16 ≤ g.stride := by rw [hQ] at hcf; omega
  have hrw' : ∀ c', c' ≤ g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c') :=
    fun c' hc' => slotZ_rw X R.1 hc'
  have hus : U64At (U b).mem (uAd p.sc) (w.st.usageByClass.getD p.sc 0#64) :=
    R.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hact : U64At (U b).mem (aAd p.sc) (activeHeadMeta w.st p.sc) := R.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hUrw : Q772.RwN (U b).mem (uAd p.sc) 8 := fun i hi => (hus i (by simp [leBytes64]; omega)).1
  have hArw : Q772.RwN (U b).mem (aAd p.sc) 8 := fun i hi => (hact i (by simp [leBytes64]; omega)).1
  have hn12 : 12 ≤ nN p'.sc := by unfold nN; omega
  have hn1 : 1 ≤ nN p'.sc := by omega
  exact ⟨X, hfl, wrote_fine (n := nN p'.sc) (off := nOff U g w p'.sc) (o := 4 + 16 * nOff U g w p'.sc)
    (cnt := cnt) (S := sizeClassUnits p.sc * 16) hrw' (hMrw b) hUrw hArw hfit' hn1 (by omega) hcf ho16 FM
    (nHb U g w p'.sc) (w.st.usageByClass.getD p.sc 0#64) (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 (cnt - 1))
    (BitVec.ofNat 64 (cnt - 1))
    ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
    ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read16 (mA' + 0x20#64))⟩

set_option maxHeartbeats 2000000 in
theorem nestMF (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (h2 : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (hr : ∀ b, RegNew p' w (T b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) (hZ : ¬ InLive p.L (tA g.groupAddr g.stride w.idx g.stride))
    (T' : Bool → State) (hm : ∀ b, (T' b).mem = nMF U g w p'.sc p.sc mA FM cnt b) (b : Bool) :
    Arm64Ct.MemFrame (MFp p.L p.st p.rs p.fl p.stackLo (s b)) (s b) (T' b) := by
  obtain ⟨X', hfl, Wb⟩ := wrote_fineF c N hni h2 h4 cnt hc h20 hgp hmA FM b
  have RC := fun {a : BitVec 64} (h : InMRegion w.st w.rs a) => regChain c hni hr b h
  have hspl := N.spl b
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hni
  obtain ⟨v, hv, -⟩ := hV b
  obtain ⟨v0, hv0, -⟩ := hT0 b
  obtain ⟨f, ar, hf, hX⟩ := G.gm
  have hXr : ∀ {a}, InMRegion X p.rs a → InMRegion p.st p.rs a := fun h => by
    rw [hX] at h; exact hf.rt.reg h
  have hsp : (s b).sp = (s false).sp := by
    cases b
    · rfl
    · exact c.low.2.2.2.2.2.2.2.1.symm
  have hT0sp : (T0 b).sp.toNat ≤ (s b).sp.toNat := by
    rw [hv0.sp, c.aBn, hsp]; omega
  have hsP : ∀ {a}, (T0 b).mem.perm a = none → (s b).mem.perm a = none := fun h => by
    rw [← (G.wr b).perm, ← hv0.mem]; exact h
  have hflw : FlightOk w.st (p.fl ++ [mA]) := hmA ▸ hfl
  have hmem : mA ∈ p'.fl := by rw [hmA]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hMSw0 : MSep env w0.st w0.rs := (P.post b).2.2.2.2.2.1.2.1
  intro a ha
  have o1 : InMRegion p.st p.rs a → ¬ InLive p.L a → ¬ InFlight p.fl a → False :=
    fun h1 h2 h3 => ha (Or.inl ⟨h1, h2, h3⟩)
  have o2 : ¬ HeapStatic a := fun h => ha (Or.inr (Or.inl h))
  have o3 : (s b).mem.perm a = none → ¬ InImage a → False := fun h1 h2 => ha (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  have o4 : ¬ stackBelow p.stackLo (s b).sp a := fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have o5 : ¬ InErrno a := fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr h))))
  -- A: not stored on the nested path
  have nWS : ¬ WS g.groupAddr g.stride w.idx mA p.sc a := by
    rintro (⟨c', hc', rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · have ht := slot_top X' hc'
      have hsep := X'.hsep.1 _ (Or.inl ht)
      rcases RC (Or.inl ht) with h | h
      · refine o1 h ?_ ?_
        · rcases Nat.lt_or_ge c' g.stride with hl | hl
          · exact e6 ▸ slot_noLive X' hl
          · rw [show c' = g.stride by omega]; exact hZ
        · intro hfl'
          have hm' := fl_meta X'.hsi hfl (show InFlight p'.fl _ from by
            obtain ⟨f', hf', hr'⟩ := hfl'
            exact ⟨f', by rw [hmA]; exact List.mem_append_left _ hf', hr'⟩)
          have h3 := X'.hsep.2.2.1 _ ht
          rcases X'.hsep.2.2.2.2.2.1 _ hm' with h' | h'
          · exact h3.1 h'
          · exact h3.2 h'
      · exact o3 h hsep.2.2.2
    · have hmb := meta_byte X' hfl hmem hj
      rcases RC (Or.inr (Or.inl hmb.1)) with h | h
      · exact o1 h (e6 ▸ meta_noLive X'.hsi X'.hsep X'.habs hmb.1) (meta_noFlight X'.hsi hflw hj)
      · exact o3 h hmb.2.2
    · exact o2 (hs_uAd p.sc j c.sc48 hj)
    · exact o2 (hs_aAd p.sc j c.sc48 hj)
  -- B: outside the inner call's footprint
  have nI : ¬ MFp p'.L p'.st p'.rs p'.fl p'.stackLo (T b) a := by
    rw [e3, e4, e5, e6, hmA]
    rintro (⟨hr0, hl, hfl'⟩ | hs | ⟨hn, hni'⟩ | hs | he)
    · rcases (P.post b).2.2.2.2.2.2.2.2.2.2.2 a hr0 with h | h
      · exact o1 (hXr h) hl (fun ⟨f', hf', hr'⟩ => hfl' ⟨f', List.mem_append_left _ hf', hr'⟩)
      · exact o3 (hsP h) (hMSw0.1 a hr0).2.2.2
    · exact o2 hs
    · rw [hv.mem] at hn
      by_cases hA : MFp p.L X p.rs p.fl p.stackLo (T0 b) a
      · rcases hA with ⟨hrX, hl, hfl'⟩ | hs | ⟨hn0, -⟩ | hs | he
        · exact o1 (hXr hrX) hl hfl'
        · exact o2 hs
        · exact o3 (hsP hn0) hni'
        · exact o4 ⟨hs.1, by have := hs.2; omega⟩
        · exact o5 he
      · have := ((P.post b).2.2.1.2.1 a hA).1
        rw [hn] at this
        exact o3 (hsP this.symm) hni'
    · exact o4 ⟨hs.1, by have := hs.2; omega⟩
    · exact o5 he
  -- C: outside alloc_meta's footprint
  have nA : ¬ MFp p.L X p.rs p.fl p.stackLo (T0 b) a := by
    rintro (⟨hrX, hl, hfl'⟩ | hs | ⟨hn0, hni'⟩ | hs | he)
    · exact o1 (hXr hrX) hl hfl'
    · exact o2 hs
    · exact o3 (hsP hn0) hni'
    · exact o4 ⟨hs.1, by have := hs.2; omega⟩
    · exact o5 he
  -- D: outside the prologue's writes
  have nF : ¬ (FA (aB (s false).sp) a ∨ HW a) := by
    rintro (h | h)
    · exact o4 (c.faStk b h)
    · rcases G.hwfp a h with ⟨h1, h2, h3⟩ | h
      · exact o1 h1 h2 h3
      · exact o2 h
  have kI := (h4 b).2.2.1.2.1 a nI
  have kA := (P.post b).2.2.1.2.1 a nA
  rw [hv.mem] at kI
  rw [hv0.mem] at kA
  rw [hm b, Wb.perm, Wb.vm, Wb.rd a nWS, kI.1, kI.2.1, kI.2.2, kA.1, kA.2.1, kA.2.2]
  exact ⟨(G.wr b).perm a, (G.wr b).vm a, (G.wr b).rd a nF⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP73
/-!
# q812 `alloc_slot` (Brief T): the parent slot's end byte is not live (`NestFin8`'s `hZ`)

`end_step`, **`end_noLive`**: a byte at offset `y ≤ 12 + (lastIdx + 1) * stride` of a group, outside
every slot interior (`NIX`), is not live: inside the footprint by `frame_noLive`; at the
footprint's end (only for a nested group that its slots fill) it is the end of the group's interior
in its parent's slot, again such a byte of the parent (induction on the nesting depth).
**`nestZ`**: `hZ` on the nested path. **`NestFin9`**: the residual `MBody`; `nestFin8_of`;
**`allocSlot_dev11`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA)

section
variable {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}

theorem end_step (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L)
    {h : GroupDesc} (hh : h ∈ st.groups)
    (IH : ∀ pg ∈ st.groups, pg.nestingDepth < h.nestingDepth → ∀ y',
      y' ≤ 12 + (pg.lastIdx + 1) * pg.stride → NIX pg y' → ¬ InLive L (pg.groupAddr + BitVec.ofNat 64 y'))
    {y : Nat} (hy : y ≤ 12 + (h.lastIdx + 1) * h.stride) (hn : NIX h y) :
    ¬ InLive L (h.groupAddr + BitVec.ofNat 64 y) := by
  have F := gfacts (si_wf hsi h hh)
  by_cases hlt : y < fpLen h
  · exact (frame_noLive hsi hsep habs hh hlt hn).1
  · have hfp := F.fp
    have hy' : y = fpLen h := by omega
    have h0 : h.mapPages = 0 := by
      by_cases hp : 0 < h.mapPages
      · have := F.top hp; omega
      · omega
    obtain ⟨pg, hc⟩ := parent_of hsi hh h0
    obtain ⟨hpg, -, hmp, hdep, idx', hidx', off', hs', hb', haddr⟩ := hc
    have Fp := gfacts (si_wf hsi pg hpg)
    have hfl : fpLen h = h.nestedBytes := by unfold fpLen; simp [h0]
    have hm := mul_succ_le (S := pg.stride) (show idx' < pg.lastIdx + 1 by have := Fp.len; omega)
    have hpfp := Fp.fp
    have hpb := Fp.bound
    have hb := F.bound
    have h1 := slotAddr_toNat hsi hpg hidx' off' (by omega)
    rw [← haddr] at h1
    have e : h.groupAddr + BitVec.ofNat 64 y =
        pg.groupAddr + BitVec.ofNat 64 (16 + idx' * pg.stride + 16 * off' + h.nestedBytes) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), h1, toNat_add_ofNat _ _ (by omega)]
      omega
    rw [e]
    refine IH pg hpg (by omega) _ (by omega) ?_
    intro k hk o r hsl hin
    by_cases hki : k = idx'
    · subst hki
      rw [hs'] at hsl
      simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hsl
      obtain ⟨rfl, rfl⟩ := hsl
      omega
    · have := Fp.slot k hk o r hsl
      rcases Nat.lt_or_ge k idx' with hk' | hk'
      · have := Nat.mul_le_mul_right pg.stride (show k + 1 ≤ idx' by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · have := Nat.mul_le_mul_right pg.stride (show idx' + 1 ≤ k by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega

theorem end_noLive (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) :
    ∀ n, ∀ h ∈ st.groups, h.nestingDepth < n → ∀ y, y ≤ 12 + (h.lastIdx + 1) * h.stride → NIX h y →
      ¬ InLive L (h.groupAddr + BitVec.ofNat 64 y) := by
  intro n
  induction n with
  | zero => intro h hh hd; omega
  | succ n ih =>
    intro h hh hd y hy hn
    exact end_step hsi hsep habs hh (fun pg hpg hlt y' hy' hn' => ih pg hpg (by omega) y' hy' hn') hy hn

end

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem nestZ (c : SC env p s) (hni : V4.K.NIvK env p s p' T)
    (h2 : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) :
    ¬ InLive p.L (tA g.groupAddr g.stride w.idx g.stride) := by
  have hj27 := inner_lt27 c hni
  obtain ⟨g', hgp', hgsc, hxg, X, hfl, hreq, -⟩ := nestPreMem (fun b => (h4 b).2.2) h2 (by omega)
  rw [hgp] at hgp'
  cases hgp'
  have e6 : p'.L = p.L := by
    obtain ⟨X0, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, -⟩ := hni
    exact e6
  rw [← e6]
  have F := X.F
  have hix : w.idx < g.lastIdx + 1 := by have := F.len; have := X.hidx; omega
  have hm := mul_succ_le (S := g.stride) hix
  have hn : NIX g (12 + w.idx * g.stride + g.stride) := by
    have := nix_hdr F (w.idx + 1)
    rwa [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at this
  exact end_noLive X.hsi X.hsep X.habs (g.nestingDepth + 1) g X.hg (Nat.lt_succ_self _) _ (by omega) hn

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP74
/-!
# q812 `alloc_slot` (Brief T): `MBody` on the nested path, apart from `MRep` and `MAbs`

The final pure state `S2 = claimSlot (niS st g idx off preq sc lastIdx cm) st.groups.length 0`
keeps every field of `st` but the groups, the next group id and the active rings; its groups are
`st`'s (parent slot now nested, fields `groupId`/`mapPages`/`groupAddr`/`metaAddr` kept) and the
child (`mapPages = 0`, `metaAddr = cm`).
- `mem_s2`, `len_s2`: membership and length;
- **`mbody_nest`**: `MBody` of `S2` with `fl` in flight, from the inner call's `MBody` (of its
  claimed state, `fl ++ [cm]` in flight) and a store footprint off `libc`'s first `0x68` bytes,
  given `MRep` and `MAbs`;
- **`NestFin10`** (residual: `MRep` and `MAbs`), `nestFin9_of`, **`allocSlot_dev12`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG)

section
variable {gid idx : Nat} {sl : SlotStatus} {x : GroupDesc}

theorem cmG_id : (cmG gid idx sl x).groupId = x.groupId := by unfold cmG; split <;> rfl
theorem cmG_addr : (cmG gid idx sl x).groupAddr = x.groupAddr := by unfold cmG; split <;> rfl
theorem cmG_mp : (cmG gid idx sl x).mapPages = x.mapPages := by unfold cmG; split <;> rfl
theorem cmG_meta : (cmG gid idx sl x).metaAddr = x.metaAddr := by unfold cmG; split <;> rfl

end

section
variable {st : MallocngState} {g : GroupDesc} {idx off preq sc li : Nat} {cm : BitVec 64}

theorem groups_s2 : (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0).groups =
    st.groups.map (cmG g.groupId idx (niSl st preq off)) ++
      [{ niC st g idx off preq sc li cm with
        availMask := (niC st g idx off preq sc li cm).availMask &&& ~~~(1#32 <<< 0) }] := by
  unfold claimSlot niS
  show (st.groups.map (cmG g.groupId idx (niSl st preq off)) ++ [niC st g idx off preq sc li cm]).modify
    st.groups.length _ = _
  have e : st.groups.length = (st.groups.map (cmG g.groupId idx (niSl st preq off))).length := by simp
  rw [e, Q812CI.modify_last]

theorem mem_s2 {y : GroupDesc}
    (hy : y ∈ (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0).groups) : KeyOf st cm y := by
  rw [groups_s2, List.mem_append, List.mem_map, List.mem_singleton] at hy
  rcases hy with ⟨x, hx, rfl⟩ | rfl
  · exact Or.inr ⟨x, hx, cmG_id.symm, cmG_mp.symm, cmG_addr.symm, cmG_meta.symm⟩
  · exact Or.inl ⟨rfl, rfl⟩

theorem len_s2 : (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0).groups.length =
    st.groups.length + 1 := by
  rw [groups_s2]; simp

theorem top_s2 {a : BitVec 64}
    (h : InTopGroup (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0) a) : InTopGroup st a := by
  obtain ⟨y, hy, h1, h2⟩ := h
  rcases mem_s2 hy with ⟨h0, -⟩ | ⟨x, hx, e1, e2, e3, -⟩
  · omega
  · exact ⟨x, hx, by rw [e2]; exact h1, by rw [e2, e3]; exact h2⟩

theorem reg_s2 {rs : List (BitVec 64 × Nat)} {a : BitVec 64}
    (h : InMRegion (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0) rs a) : InMRegion st rs a := by
  rcases h with h | h
  · exact Or.inl (top_s2 h)
  · exact Or.inr h

theorem msep_s2 {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (h : MSep env st rs) :
    MSep env (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0) rs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a ha => h1 a (reg_s2 ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
    fun a ha => h3 a (top_s2 ha), h4, h5, h6, h7, h8⟩
  rcases mem_s2 hy1 with ⟨h0, -⟩ | ⟨x1, hx1, a1, b1, c1, -⟩
  · omega
  rcases mem_s2 hy2 with ⟨h0, -⟩ | ⟨x2, hx2, a2, b2, c2, -⟩
  · omega
  rw [← b1] at p1; rw [← b2] at p2; rw [← a1, ← a2] at hid; rw [← b1, ← c1] at r1
  rw [← b2, ← c2]
  exact h2 x1 hx1 x2 hx2 p1 p2 hid a r1

theorem flight_s2 {fl : List (BitVec 64)} (h : FlightOk st (fl ++ [cm])) :
    FlightOk (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0) fl := by
  obtain ⟨hnd, hm⟩ := h
  have hnd' := List.nodup_append.1 hnd
  refine ⟨hnd'.1, fun m hmf => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hm m (List.mem_append_left _ hmf)
  refine ⟨h1, h2, fun hg => ?_⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hg
  rcases mem_s2 hy with ⟨-, e2⟩ | ⟨x, hx, -, -, -, e4⟩
  · have := hnd'.2.2
    simp at this
    exact this m hmf (e ▸ e2 ▸ rfl)
  · exact h3 (List.mem_map.2 ⟨x, hx, e4.trans e⟩)

theorem manon_s2 {s : State} (h : MAnon s st) :
    MAnon s (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0) := by
  intro y hy hmp i hi
  rcases mem_s2 hy with ⟨h0, -⟩ | ⟨x, hx, -, e2, e3, -⟩
  · omega
  · rw [← e3]; rw [← e2] at hmp hi; exact h x hx hmp i hi

end

theorem libc_ne_ctx {x j k sc : Nat} (hxj : x + j < 0x68) (hk : k < 8) (hsc : sc < 48) (o : Nat)
    (ho : o = 0x1d0 ∨ o = 0x50) :
    libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j ≠
      mallocCtxAddr + BitVec.ofNat 64 (o + 8 * sc) + BitVec.ofNat 64 k := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [libcAddr, mallocCtxAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

/-- No byte of `libc`'s first `0x68` bytes is stored by the nested path. -/
theorem ws_libc {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {sc : Nat} (hsc : sc < 48) :
    ∀ x j, x + j < 0x68 → ¬ WS g.groupAddr g.stride idx mA sc (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := by
  intro x j hxj hw
  have himg := libc_image (libc_in j x hxj)
  rcases hw with ⟨c, hc, he⟩ | ⟨k, hk, he⟩ | ⟨k, hk, he⟩ | ⟨k, hk, he⟩
  · rw [he] at himg
    exact (X.hsep.1 _ (Or.inl (slot_top X hc))).2.2.2 himg
  · rw [he] at himg
    exact (meta_byte X hfl hm hk).2.2 himg
  · exact libc_ne_ctx hxj hk hsc _ (Or.inl rfl) he
  · exact libc_ne_ctx hxj hk hsc _ (Or.inr rfl) he

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP75
/-!
# q812 `alloc_slot` (Brief T): `MAbs` on the nested path

The nested insertion turns the parent's free slot into a `.nestedGroup` slot and adds a child all
of whose slots are free: neither is a user block, so the user blocks are the inner call's.
- `filterMap_set_none`, `fm_rep`, `flatMap_congr_mem`: list lemmas;
- `ub_cmG`, `ub_child`, **`ub_s2`**: `userBlocks` of the final state;
- **`NestFin11`** (residual: `MRep` only), `nestFin10_of`, **`allocSlot_dev13`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG)

theorem filterMap_set_none {α β : Type} (φ : α → Option β) {y : α} (hy : φ y = none) :
    ∀ (M : List α) (i : Nat), (∀ h : i < M.length, φ M[i] = none) → (M.set i y).filterMap φ = M.filterMap φ
  | [], _, _ => by simp
  | x :: l, 0, h => by
    have hx : φ x = none := h (by simp)
    rw [List.set_cons_zero, List.filterMap_cons, List.filterMap_cons, hx, hy]
  | x :: l, i + 1, h => by
    have := filterMap_set_none φ hy l i (fun hi => h (by simp; omega))
    rw [List.set_cons_succ, List.filterMap_cons, List.filterMap_cons, this]

theorem fm_rep {β : Type} {s : SlotStatus} (F : SlotStatus × Nat → Option β) (hF : ∀ k, F (s, k) = none) :
    ∀ n k, ((List.replicate n s).zipIdx k).filterMap F = []
  | 0, k => by simp
  | n + 1, k => by
    rw [List.replicate_succ, List.zipIdx_cons, List.filterMap_cons, hF]
    exact fm_rep F hF n (k + 1)

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_congr_mem l (fun x hx => h x (by simp [hx]))]

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: l, h, x, y, hx, hy, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd (List.mem_map.2 ⟨y, hy', he.symm⟩) h.1
    · exact absurd (List.mem_map.2 ⟨x, hx', he⟩) h.1
    · exact nodup_map_inj h.2 hx' hy' he

theorem ub_cmG {gid idx G pr o : Nat} {x : GroupDesc}
    (hx : x.groupId = gid → ∃ hi : idx < x.slots.length, ∃ h, x.slots[idx] = .free h) :
    Q812Rq.UB (cmG gid idx (.nestedGroup G pr o) x) = Q812Rq.UB x := by
  by_cases he : x.groupId = gid
  · obtain ⟨hi, h, hs⟩ := hx he
    have e : cmG gid idx (.nestedGroup G pr o) x =
        { x with availMask := x.availMask &&& ~~~(1#32 <<< idx), slots := x.slots.set idx (.nestedGroup G pr o) } := by
      unfold cmG; rw [if_pos he]
    rw [e]
    unfold Q812Rq.UB
    rw [Q812Rq.zipIdx_set]
    rw [filterMap_set_none _ rfl]
    · rfl
    · intro h'
      simp only [List.getElem_zipIdx, Nat.zero_add, hs]
  · unfold cmG; rw [if_neg he]

section
variable {st : MallocngState} {g : GroupDesc} {idx off preq sc li : Nat} {cm : BitVec 64}

theorem ub_child :
    Q812Rq.UB { niC st g idx off preq sc li cm with
      availMask := (niC st g idx off preq sc li cm).availMask &&& ~~~(1#32 <<< 0) } = [] := by
  unfold Q812Rq.UB
  exact fm_rep _ (fun k => rfl) _ _

theorem ub_s2 (hsi : StateInv st) (hg : g ∈ st.groups) (hidx : idx < g.slots.length)
    (hfree : ∃ h, g.slots[idx] = .free h) :
    userBlocks (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0) = userBlocks st := by
  rw [Q812Rq.ub_eq, Q812Rq.ub_eq, groups_s2, List.flatMap_append, List.flatMap_map]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [ub_child, List.append_nil]
  apply flatMap_congr_mem
  intro x hx
  show Q812Rq.UB (cmG g.groupId idx (.nestedGroup st.nextGroupId preq off) x) = Q812Rq.UB x
  apply ub_cmG
  intro he
  have : x = g := nodup_map_inj (si_ids hsi) hx hg he
  subst this
  exact ⟨hidx, hfree⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP76
/-!
# q812 `alloc_slot` (Brief T): the nested path's output with `usage_by_class` updated

`alloc_group` adds the new group's slot count to `ctx.usage_by_class[sc]`: the final memory `nMF`
holds `usageByClass[sc] + cnt` there. The output `nW` (NP67) kept `usageByClass`, so its `MRep`
(`CtxRep`) was false; `nWu` updates it. Every clause but `MRep` reads no `usageByClass` (`StateInv`
only its length), so the earlier lemmas for `nW` carry over.
- `uU`, **`nWu`**: the corrected output; `stateInv_u`;
- **`mbody_nest_u`**: `MBody` of `nWu`'s claimed state apart from `MRep`;
- **`NestFin12`** (residual: `MRep` of `nWu`'s claimed state), **`nestFin3_of_u`** (straight to
  `NestFin3`, bypassing `NestFin4`..`NestFin11`, which are stated for `nW`), **`allocSlot_dev14`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG)

theorem stateInv_u {st : MallocngState} (h : StateInv st) {u : List (BitVec 64)}
    (hu : u.length = 48) : StateInv { st with usageByClass := u } := by
  obtain ⟨c1, c2, c3, rest⟩ := h
  exact ⟨c1, c2, hu, rest⟩

/-- `MBody` of the nested path's final state with `usageByClass` replaced, given `MRep`. -/
theorem mbody_nest_u {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {cm : BitVec 64} {s s' : State} {A : BitVec 64 → Prop}
    {g : GroupDesc} {idx off preq sc li : Nat} {u : List (BitVec 64)} (hsi : StateInv st)
    (hg : g ∈ st.groups) (hidx : idx < g.slots.length) (hfree : ∃ h, g.slots[idx] = .free h)
    (hinit : st.initDone = 1)
    (hB : MBody env L (clS st g.groupId idx) rs (fl ++ [cm]) s)
    (W : Q772.Wrote A s.mem s'.mem)
    (hlA : ∀ x j, x + j < 0x68 → ¬ A (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j))
    (hrep : MRep s' (claimSlot { niS st g idx off preq sc li cm with usageByClass := u } st.groups.length 0)) :
    MBody env L (claimSlot { niS st g idx off preq sc li cm with usageByClass := u } st.groups.length 0) rs fl s' := by
  obtain ⟨-, hsep, habs, hlive, -, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := Q812CI.mbody_cl.1 hB
  have hlibc : ∀ x j, x + j < 0x68 → s'.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
      s.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x j h => W.rd _ (hlA x j h)
  have hS : MSep env (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0) rs := msep_s2 hsep
  have hF : FlightOk (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0) fl := flight_s2 hfl
  have hU := ub_s2 (off := off) (preq := preq) (sc := sc) (li := li) (cm := cm) hsi hg hidx hfree
  have hl := len_s2 (st := st) (g := g) (idx := idx) (off := off) (preq := preq) (sc := sc) (li := li) (cm := cm)
  refine ⟨hrep, hS, ?_, ?_, ?_, ?_, ?_, hair, ?_, ?_, hF, ?_, ?_⟩
  · show L.Perm (userBlocks (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0))
    rw [hU]; exact habs
  · refine ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => ?_⟩⟩
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    refine ⟨?_, y, z⟩
    unfold IsRw at *
    rw [W.perm, Q812Fr2.metaReadable_eq (W.vm a)]
    exact x
  · intro h0
    exact absurd (h0.symm.trans hinit) (by decide)
  · intro y hy hm i hi
    rw [Q812X3.isAnon_congr (W.vm _)]
    exact manon_s2 hanon y hy hm i hi
  · intro a h; rw [W.perm]; exact hom a h
  · intro a h; rw [W.perm]; exact hrm a h
  · show 101 * st.metaAreas.length =
      (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0).groups.length +
        st.freeMetaRing.length + st.availMetaCount + fl.length
    rw [hl]
    simp only [List.length_append, List.length_singleton] at hcnt
    exact hcnt.trans (by omega)
  · have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48

theorem nestFin3_of_u {env : HeapEnv} (hF : NestFin12 env) : NestFin3 env := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM
  have L := nestNL c N hni h2 h4 hx cnt hc h20 hgp e7
  obtain ⟨g2, hgp2, -, -, -, hX, -⟩ := innerRep (h4 false).2.2
  rw [hgp] at hgp2
  cases hgp2
  have hxw : Ext p (nW U g w p'.sc p.sc mA cnt) := ext_nest c N hni hx L rfl
  refine ⟨nWu U g w p'.sc p.sc mA cnt, rfl, hxw, fun b => nestRegNew c hni hr cnt b,
    fun T' hm h0 ho habi b => ?_⟩
  have hrep := hF p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0 ho habi b
  have e6 : p'.L = p.L := by
    obtain ⟨X0, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, -⟩ := hni
    exact e6
  have hsc48 := c.sc48
  have hsi : StateInv w.st := (h4 b).2.2.2.2.1
  have hlen : (uU w p.sc cnt).length = 48 := by
    unfold uU; rw [List.length_set]; exact hsi.2.2.1
  obtain ⟨X, hfl, W⟩ := wrote_fineF c N hni h2 h4 cnt hc h20 hgp e7 FM b
  rw [← hm b] at W
  have hB := (h4 b).2.2.2.2.2.2.1
  have hinit : w.st.initDone = 1 := (h4 b).2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  rw [Q812CI.claim_eq hgp (si_ids hsi), e6, e7] at hB
  rw [e7] at hfl
  have hMB := mbody_nest_u (u := uU w p.sc cnt) hsi X.hg X.hidx X.hfree hinit hB W
    (ws_libc X hfl (List.mem_append_right _ (List.mem_singleton_self _)) hsc48) hrep
  have hPK := nestPK c N hni h2 h4 cnt hc h20 hgp e7 FM T' hm b
  have hANL := nestANL c N hni h2 h4 cnt hc h20 hgp e7 FM T' hm b
  have hMG := nestMGrow c N hni h2 h4 hx cnt hc h20 hgp e7 FM T' hm ho b
  have hMF := nestMF c N hni h2 h4 hr cnt hc h20 hgp e7 FM (nestZ c hni h2 h4 hgp) T' hm b
  exact ⟨hMF, hPK, stateInv_u (stateInv_ni L) hlen, hANL, hMB, hMG, claimOk_ni L hX c.fit (T' b)⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP77
/-!
# q812 `alloc_slot` (Brief T): `MRep` on the nested path, apart from the context and the groups

The nested path's stores `WS` miss every byte `MRep` reads of the `meta_area` page headers and of
the free `meta`s: those lie in `meta_area` pages (off every top group and the image), outside the
new `meta`'s `40` bytes (carved `meta`s of `4096`-aligned pages are `40` bytes apart, page headers
take the first `24` bytes).
- `hdr_ne_meta`, `meta_eq_of`: arithmetic; `ws_meta_area`;
- `metaRep_nest`, `freeRep_nest`, **`mrep_nest`**: `MRep` of the final state from the inner call's,
  given `CtxRep` and every `GroupRep`;
- **`NestFin13`** (residual: `CtxRep` and `GroupRep` of every group of the final state),
  `nestFin12_of`, **`allocSlot_dev15`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG)

theorem hdr_ne_meta {b1 b2 : BitVec 64} (h1 : b1.toNat % 4096 = 0) (h2 : b2.toNat % 4096 = 0)
    (h1' : b1.toNat + 4096 ≤ 2 ^ 48) (h2' : b2.toNat + 4096 ≤ 2 ^ 48) {y k j : Nat} (hy : y < 24)
    (hk : k < 101) (hj : j < 40) :
    b1 + BitVec.ofNat 64 y ≠ b2 + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 j := by
  intro h
  have := congrArg BitVec.toNat h
  rw [add_ofNat_add, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  by_cases hb : b1.toNat = b2.toNat
  · omega
  · have : b1.toNat + 4096 ≤ b2.toNat ∨ b2.toNat + 4096 ≤ b1.toNat := by omega
    omega

theorem meta_eq_of {b1 b2 : BitVec 64} (h1 : b1.toNat % 4096 = 0) (h2 : b2.toNat % 4096 = 0)
    (h1' : b1.toNat + 4096 ≤ 2 ^ 48) (h2' : b2.toNat + 4096 ≤ 2 ^ 48) {k1 k2 i j : Nat}
    (hk1 : k1 < 101) (hk2 : k2 < 101) (hi : i < 40) (hj : j < 40)
    (h : b1 + BitVec.ofNat 64 (24 + 40 * k1) + BitVec.ofNat 64 i =
      b2 + BitVec.ofNat 64 (24 + 40 * k2) + BitVec.ofNat 64 j) :
    b1 + BitVec.ofNat 64 (24 + 40 * k1) = b2 + BitVec.ofNat 64 (24 + 40 * k2) := by
  have := congrArg BitVec.toNat h
  rw [add_ofNat_add, add_ofNat_add, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  by_cases hb : b1.toNat = b2.toNat
  · rw [hb] at this ⊢; omega
  · have : b1.toNat + 4096 ≤ b2.toNat ∨ b2.toNat + 4096 ≤ b1.toNat := by omega
    omega

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

/-- A byte of a `meta_area` page outside the new `meta` is not stored. -/
theorem ws_meta_area (X : GF env st rs L g idx) {mA : BitVec 64} {sc : Nat} (hsc : sc < 48)
    {a : BitVec 64} (ha : InMetaArea st a) (hn : ∀ j, j < 40 → a ≠ mA + BitVec.ofNat 64 j) :
    ¬ WS g.groupAddr g.stride idx mA sc a := by
  have hni : ¬ InImage a := (X.hsep.1 a (Or.inr (Or.inl ha))).2.2.2
  rintro (⟨c, hc, he⟩ | ⟨k, hk, he⟩ | ⟨k, hk, he⟩ | ⟨k, hk, he⟩)
  · have ht := slot_top X hc
    rw [← he] at ht
    have h1 := X.hsep.2.2.1 a ht
    rcases X.hsep.2.2.2.2.2.1 a ha with h | h
    · exact h1.1 h
    · exact h1.2 h
  · exact hn k hk he
  · rw [he] at hni; exact hni (heapStatic_image (hs_uAd sc k hsc hk))
  · rw [he] at hni; exact hni (heapStatic_image (hs_aAd sc k hsc hk))

theorem mA_carved {fl : List (BitVec 64)} {mA : BitVec 64} (hfl : FlightOk st (fl ++ [mA])) :
    (∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, mA = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
      mA ∉ st.freeMetaRing :=
  let h := hfl.2 mA (List.mem_append_right _ (List.mem_singleton_self _))
  ⟨h.1, h.2.1⟩

theorem metaRep_nest (X : GF env st rs L g idx) {fl : List (BitVec 64)} {mA : BitVec 64}
    (hfl : FlightOk st (fl ++ [mA])) {sc : Nat} (hsc : sc < 48) {m m' : Memory}
    (W : Q772.Wrote (WS g.groupAddr g.stride idx mA sc) m m') {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas)
    (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  have hsi := X.hsi
  have hp : PV m m' := fun a => ⟨W.perm a, W.vm a⟩
  obtain ⟨⟨ma2, hma2, k2, hk2, e2⟩, -⟩ := mA_carved hfl
  have c1 := si_metaAreas hsi ma hma
  have c2 := si_metaAreas hsi ma2 hma2
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at c1 c2
  have hH : ∀ y, y < 24 → ¬ WS g.groupAddr g.stride idx mA sc (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => ws_meta_area X hsc (inMeta_of hsi hma (by omega)) (fun j hj he => by
      rw [e2] at he
      exact hdr_ne_meta c1.2.1 c2.2.1 c1.2.2.2.1 c2.2.2.2.1 hy (by omega) hj he)
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨rwAt_tr hp h1, bytesAt_tr hp W.rd (fun i hi => hH i (by rw [len_leBytes64] at hi; omega)) h2,
    fun hn => bytesAt_tr hp W.rd (fun i hi => ?_) (h3 hn), bytesAt_tr hp W.rd (fun i hi => ?_) h4⟩
  · rw [show ma.base + 8#64 = ma.base + BitVec.ofNat 64 8 from rfl, add_ofNat_add]
    exact hH _ (by rw [len_leBytes64] at hi; omega)
  · rw [show ma.base + 16#64 = ma.base + BitVec.ofNat 64 16 from rfl, add_ofNat_add]
    exact hH _ (by rw [len_leBytes32] at hi; omega)

theorem freeRep_nest (X : GF env st rs L g idx) {fl : List (BitVec 64)} {mA : BitVec 64}
    (hfl : FlightOk st (fl ++ [mA])) {sc : Nat} (hsc : sc < 48) {m m' : Memory}
    (W : Q772.Wrote (WS g.groupAddr g.stride idx mA sc) m m') {x : BitVec 64} (hx : x ∈ st.freeMetaRing)
    {i : Nat} (h : FreeMetaRep m st.freeMetaRing i x) : FreeMetaRep m' st.freeMetaRing i x := by
  have hsi := X.hsi
  have hp : PV m m' := fun a => ⟨W.perm a, W.vm a⟩
  obtain ⟨⟨ma2, hma2, k2, hk2, e2⟩, hnf⟩ := mA_carved hfl
  obtain ⟨-, ma, hma, k, hk, hxe⟩ := si_freeMeta hsi x hx
  have hne : x ≠ mA := fun e => hnf (e ▸ hx)
  have c1 := si_metaAreas hsi ma hma
  have c2 := si_metaAreas hsi ma2 hma2
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at c1 c2
  have hF : ∀ y, y < 16 → ¬ WS g.groupAddr g.stride idx mA sc (x + BitVec.ofNat 64 y) := by
    intro y hy
    refine ws_meta_area X hsc ?_ (fun j hj he => hne ?_)
    · rw [hxe, add_ofNat_add]; exact inMeta_of hsi hma (by omega)
    · rw [hxe, e2] at he ⊢
      exact meta_eq_of c1.2.1 c2.2.1 c1.2.2.2.1 c2.2.2.2.1 (by omega) (by omega) (by omega) hj he
  obtain ⟨h1, h2⟩ := h
  refine ⟨bytesAt_tr hp W.rd (fun i hi => hF i (by rw [len_leBytes64] at hi; omega)) h1,
    bytesAt_tr hp W.rd (fun i hi => ?_) h2⟩
  rw [show x + 8#64 = x + BitVec.ofNat 64 8 from rfl, add_ofNat_add]
  exact hF _ (by rw [len_leBytes64] at hi; omega)

end

/-- `MRep` of the nested path's final state from the inner call's, given the context and the groups. -/
theorem mrep_nest {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {fl : List (BitVec 64)} {mA : BitVec 64}
    (hfl : FlightOk st (fl ++ [mA])) {sc : Nat} (hsc : sc < 48) {s s' : State}
    (W : Q772.Wrote (WS g.groupAddr g.stride idx mA sc) s.mem s'.mem) (hos : s'.os = s.os)
    (hR : MRep s (clS st g.groupId idx)) {off preq sc' li : Nat} {u : List (BitVec 64)}
    (hctx : CtxRep s'.mem (claimSlot { niS st g idx off preq sc' li mA with usageByClass := u } st.groups.length 0))
    (hgr : ∀ y ∈ (claimSlot { niS st g idx off preq sc' li mA with usageByClass := u } st.groups.length 0).groups,
      GroupRep s'.mem y) :
    MRep s' (claimSlot { niS st g idx off preq sc' li mA with usageByClass := u } st.groups.length 0) := by
  obtain ⟨-, hmas, hfree, -, hav, hb1, hb2⟩ := hR
  refine ⟨hctx, fun ma hma => metaRep_nest X hfl hsc W hma (hmas ma hma),
    fun i hi => freeRep_nest X hfl hsc W (List.getElem_mem hi) (hfree i hi), hgr,
    fun i hi => by rw [W.perm]; exact hav i hi, ?_, ?_⟩
  · show s'.os.brk = st.brkCur
    rw [hos]; exact hb1
  · show s'.os.brkStart = st.brkStart
    rw [hos]; exact hb2

theorem nestFin12_of {env : HeapEnv} (hF : NestFin13 env) : NestFin12 env := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0 ho habi b
  obtain ⟨hctx, hgr⟩ := hF p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0
    ho habi b
  have hsc48 := c.sc48
  have hsi : StateInv w.st := (h4 b).2.2.2.2.1
  obtain ⟨X, hfl, W⟩ := wrote_fineF c N hni h2 h4 cnt hc h20 hgp e7 FM b
  rw [← hm b] at W
  have hB := (h4 b).2.2.2.2.2.2.1
  rw [Q812CI.claim_eq hgp (si_ids hsi)] at hB
  rw [e7] at hfl
  exact mrep_nest X hfl hsc48 W (ho b) hB.1 hctx hgr

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP78
/-!
# q812 `alloc_slot` (Brief T): the context on the nested path

- `ahm_head`, `ahm_none`: `activeHeadMeta` by the ring's head;
- `fmeta_s2`: `find?` by id in the final state is `niS`'s; **`ahm_s2_ne`**: the active head of every
  other class is the inner call's; **`ahm_s2_sc`**: class `sc`'s is the new `meta`;
- **`ctx_nest`**: `CtxRep` after stores into the context's `active[sc]` and `usage_by_class[sc]`
  only, given the two new words.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG clG)

theorem ahm_head {X : MallocngState} {sc gid : Nat} (h : (X.activeRings.getD sc []).head? = some gid) :
    activeHeadMeta X sc = Q812Rq.fmeta X gid := by
  unfold activeHeadMeta; rw [h]; rfl

theorem ahm_none {X : MallocngState} {sc : Nat} (h : (X.activeRings.getD sc []).head? = none) :
    activeHeadMeta X sc = 0#64 := by
  unfold activeHeadMeta; rw [h]

section
variable {st : MallocngState} {g : GroupDesc} {idx off preq sc li : Nat} {cm : BitVec 64}

theorem fmeta_s2 (N : NL st g idx off preq sc li cm) (u : List (BitVec 64)) (i : Nat) :
    Q812Rq.fmeta (claimSlot { niS st g idx off preq sc li cm with usageByClass := u } st.groups.length 0) i =
      Q812Rq.fmeta (niS st g idx off preq sc li cm) i := by
  show Q812Rq.fmeta (claimSlot (niS st g idx off preq sc li cm) st.groups.length 0) i = _
  have hg : (niS st g idx off preq sc li cm).groups[st.groups.length]? = some (niC st g idx off preq sc li cm) := by
    simp [niS]
  rw [Q812CI.claim_eq hg (si_ids (stateInv_ni N))]
  exact Q812CI.fmeta_cl _ _ _ i

theorem ahm_s2_ne (N : NL st g idx off preq sc li cm) (u : List (BitVec 64)) {sc' : Nat} (hne : sc' ≠ sc)
    (hsc' : sc' < 48) :
    activeHeadMeta (claimSlot { niS st g idx off preq sc li cm with usageByClass := u } st.groups.length 0) sc' =
      activeHeadMeta (clS st g.groupId idx) sc' := by
  have hsi := N.hsi
  have hr : (claimSlot { niS st g idx off preq sc li cm with usageByClass := u } st.groups.length 0).activeRings.getD
      sc' [] = st.activeRings.getD sc' [] := ring_ni_ne (st := st) (g := g) (idx := idx) (off := off) (preq := preq)
        (lastIdx := li) (cm := cm) sc' hne
  have hr' : (clS st g.groupId idx).activeRings.getD sc' [] = st.activeRings.getD sc' [] := rfl
  cases hh : (st.activeRings.getD sc' []).head? with
  | none => rw [ahm_none (hr ▸ hh), ahm_none (hr' ▸ hh)]
  | some h =>
    rw [ahm_head (hr ▸ hh), ahm_head (hr' ▸ hh)]
    have hlen : sc' < st.activeRings.length := by rw [hsi.2.2.2.2.2.1]; exact hsc'
    have hmem : h ∈ st.activeRings[sc']'hlen := by
      have : (st.activeRings.getD sc' []) = st.activeRings[sc']'hlen := by
        simp [List.getD_eq_getElem?_getD, hlen]
      rw [← this]
      exact List.mem_of_mem_head? hh
    obtain ⟨x, hx, hxid, -⟩ := Q812CI.si_rings hsi sc' hlen h hmem
    have hnx : h ≠ st.nextGroupId := by rw [← hxid]; exact N.ne_next hx
    rw [fmeta_s2 N u, find_ni N h hnx]
    exact (Q812CI.fmeta_cl st g.groupId idx h).symm

theorem ahm_s2_sc (N : NL st g idx off preq sc li cm) (u : List (BitVec 64)) (hsc : sc < 48) :
    activeHeadMeta (claimSlot { niS st g idx off preq sc li cm with usageByClass := u } st.groups.length 0) sc = cm := by
  have hlen : sc < st.activeRings.length := by rw [N.hsi.2.2.2.2.2.1]; exact hsc
  have hr : (claimSlot { niS st g idx off preq sc li cm with usageByClass := u } st.groups.length 0).activeRings.getD
      sc [] = [st.nextGroupId] := ring_ni_sc (st := st) (g := g) (idx := idx) (off := off) (preq := preq)
        (lastIdx := li) (cm := cm) hlen
  rw [ahm_head (show _ = some st.nextGroupId by rw [hr]; rfl), fmeta_s2 N u, find_ni_new N]

end

/-- `CtxRep` after stores into `active[sc]` and `usage_by_class[sc]` only. -/
theorem ctx_nest {m m' : Memory} (hp : PV m m') {st st' : MallocngState} {sc : Nat} (hsc : sc < 48)
    (hs : ∀ a, HeapStatic a ∧ ¬ InRange (uAd sc) 8 a ∧ ¬ InRange (aAd sc) 8 a → m'.read8 a = m.read8 a)
    (h : CtxRep m st)
    (f1 : st'.secret = st.secret) (f2 : st'.initDone = st.initDone) (f3 : st'.mmapCounter = st.mmapCounter)
    (f4 : st'.freeMetaRing = st.freeMetaRing) (f5 : st'.availMeta = st.availMeta)
    (f6 : st'.availMetaCount = st.availMetaCount) (f7 : st'.availMetaAreas = st.availMetaAreas)
    (f8 : st'.metaAllocShift = st.metaAllocShift) (f9 : st'.metaAreaHead = st.metaAreaHead)
    (f10 : st'.metaAreaTail = st.metaAreaTail) (f11 : st'.availMetaAreaBrk = st.availMetaAreaBrk)
    (f14 : st'.unmapSeq = st.unmapSeq) (f15 : st'.bounces = st.bounces) (f16 : st'.seq = st.seq)
    (f18 : st'.ctxBrk = st.ctxBrk)
    (hA : ∀ sc', sc' < 48 → sc' ≠ sc → activeHeadMeta st' sc' = activeHeadMeta st sc')
    (hU : ∀ sc', sc' < 48 → sc' ≠ sc → st'.usageByClass.getD sc' 0#64 = st.usageByClass.getD sc' 0#64)
    (hA0 : U64At m' (aAd sc) (activeHeadMeta st' sc))
    (hU0 : U64At m' (uAd sc) (st'.usageByClass.getD sc 0#64)) :
    CtxRep m' st' := by
  dsimp only [CtxRep] at h ⊢
  rw [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f14, f15, f16, f18]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨bytesAt_tr hp hs ?_ c1, bytesAt_tr hp hs ?_ c2, bytesAt_tr hp hs ?_ c3,
    bytesAt_tr hp hs ?_ c4, bytesAt_tr hp hs ?_ c5, bytesAt_tr hp hs ?_ c6, bytesAt_tr hp hs ?_ c7,
    bytesAt_tr hp hs ?_ c8, bytesAt_tr hp hs ?_ c9, bytesAt_tr hp hs ?_ c10,
    bytesAt_tr hp hs ?_ c11, fun sc' hsc' => ?_, fun sc' hsc' => ?_,
    fun sc hsc => bytesAt_tr hp hs ?_ (c14 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c15 sc hsc), bytesAt_tr hp hs ?_ c16,
    bytesAt_tr hp hs ?_ c17, bytesAt_tr hp hs ?_ c18, bytesAt_tr hp hs ?_ c19,
    bytesAt_tr hp hs ?_ c20⟩
  rotate_left 11
  · by_cases he : sc' = sc
    · subst he; exact hA0
    · rw [hA sc' hsc' he]
      refine bytesAt_tr hp hs ?_ (c12 sc' hsc')
      intro i hi
      simp only [len_leBytes64] at hi
      simp only [HeapStatic, InRange, uAd, aAd, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
      refine ⟨by bv_omega, by bv_omega, ?_⟩
      intro hc
      have : 8 * sc' + i < 8 * sc ∨ 8 * sc + 8 ≤ 8 * sc' + i := by omega
      bv_omega
  · by_cases he : sc' = sc
    · subst he; exact hU0
    · rw [hU sc' hsc' he]
      refine bytesAt_tr hp hs ?_ (c13 sc' hsc')
      intro i hi
      simp only [len_leBytes64] at hi
      simp only [HeapStatic, InRange, uAd, aAd, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
      refine ⟨by bv_omega, ?_, by bv_omega⟩
      intro hc
      have : 8 * sc' + i < 8 * sc ∨ 8 * sc + 8 ≤ 8 * sc' + i := by omega
      bv_omega
  all_goals
    intro i hi
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, InRange, uAd, aAd, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    refine ⟨by bv_omega, by bv_omega, by bv_omega⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP79
/-!
# q812 `alloc_slot` (Brief T): the context words on the nested path (`NestFin13`'s `CtxRep`)

- `WSx`: the stores after `usage_by_class[sc]` (slot bytes, the new `meta`, `active[sc]`);
  **`wrote_tail`**: the store chain from just after the `usage_by_class[sc]` store;
- **`nest_ctx_mem`**: the final memory holds `usage_by_class[sc] + cnt` at `uAd sc` and the new
  `meta` at `aAd sc`; `ctx_hs`: every other static byte is the inner call's;
- **`NestFin14`** (residual: `GroupRep` of every group of the final state), `nestFin13_of`,
  **`allocSlot_dev16`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add clS cmG clG)

theorem insSx {G : BitVec 64} {Z idx : Nat} {mA : BitVec 64} {sc c n : Nat} (hc : c + n ≤ Z + 1) :
    Q772.InSet (WSx G Z idx mA sc) (tA G Z idx c) n := fun i hi => by
  rw [tA_add]; exact Or.inl ⟨c + i, by omega, rfl⟩

theorem insMx {G : BitVec 64} {Z idx : Nat} {mA : BitVec 64} {sc k n : Nat} (hkn : k + n ≤ 40) :
    Q772.InSet (WSx G Z idx mA sc) (mA + BitVec.ofNat 64 k) n := fun i hi =>
  Or.inr (Or.inl ⟨k + i, by omega, addk mA k i⟩)

theorem wsx_ws {G : BitVec 64} {Z idx : Nat} {mA : BitVec 64} {sc : Nat} {a : BitVec 64}
    (h : WSx G Z idx mA sc a) : WS G Z idx mA sc a := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- The store chain from just after the `usage_by_class[sc]` store to the end of `mC` but the last
store (`active[sc]`). -/
theorem wrote_tail {M1 : Memory} {G : BitVec 64} {Z idx : Nat}
    (hrw : ∀ c, c ≤ Z → IsRw M1 (tA G Z idx c)) {mA : BitVec 64}
    (hM : ∀ i, i < 40 → IsRw M1 (mA + BitVec.ofNat 64 i)) {sc o : Nat} (ho16 : o + 16 ≤ Z)
    (a1 c2 : BitVec 64) (hb2 : BitVec 8) (H : BitVec 16) :
    Q772.Wrote (WSx G Z idx mA sc) M1
      ((((((((((M1.writeSized .W32 (mA + 0x18#64) (avV a1)).writeSized .X64 (mA + 0x10#64) (tA G Z idx o)).writeSized
        .W32 (mA + 0x1c#64) (frV a1 c2)).writeSized .X64 (tA G Z idx o) mA).writeSized .B8 (tA G Z idx o + 8#64)
        (hdV hb2 a1)).writeSized .W32 (mA + 0x18#64) (sub1V (avV a1))).writeSized .H16 (mA + 0x20#64)
        (w2V sc c2 H)).write64 mA mA).write64 (mA + 8#64) mA)) := by
  have e8 : tA G Z idx o + 8#64 = tA G Z idx (o + 8) := tA_add _ _ _ _ _
  rw [e8]
  have W0 := Q772.Wrote.refl (WSx G Z idx mA sc) M1
  have W1 := wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step W0
      .W32 (avV a1) (insMx (k := 24) (n := 4) (by omega)) (rwn_meta hM (n := 4) (by omega)))
      .X64 (tA G Z idx o) (insMx (k := 16) (n := 8) (by omega)) (rwn_meta hM (n := 8) (by omega)))
      .W32 (frV a1 c2) (insMx (k := 28) (n := 4) (by omega)) (rwn_meta hM (n := 4) (by omega)))
      .X64 mA (insSx (c := o) (n := 8) (by omega)) (rwn_slot hrw (n := 8) (by omega)))
      .B8 (hdV hb2 a1) (insSx (c := o + 8) (n := 1) (by omega)) (rwn_slot hrw (n := 1) (by omega)))
      .W32 (sub1V (avV a1)) (insMx (k := 24) (n := 4) (by omega)) (rwn_meta hM (n := 4) (by omega)))
      .H16 (w2V sc c2 H) (insMx (k := 32) (n := 2) (by omega)) (rwn_meta hM (n := 2) (by omega))
  have w1 := W1.trans (Q772.Wrote.w64 mA (fun i hi => Or.inr (Or.inl ⟨i, by omega, rfl⟩))
    (W1.rwN (fun i hi => hM i (by omega))))
  exact w1.trans (Q772.Wrote.w64 mA (fun i hi => Or.inr (Or.inl ⟨8 + i, by omega, addk mA 8 i⟩))
    (w1.rwN (rwn_meta hM (k := 8) (n := 8) (by omega))))

theorem uAd_ne_aAd {sc i j : Nat} (hsc : sc < 48) (hi : i < 8) (hj : j < 8) :
    uAd sc + BitVec.ofNat 64 i ≠ aAd sc + BitVec.ofNat 64 j := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [uAd, aAd, mallocCtxAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

set_option maxHeartbeats 1000000 in
/-- The two context words of the final memory. -/
theorem nest_ctx_mem (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (hld : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) (b : Bool) :
    U64At (nMF U g w p'.sc p.sc mA FM cnt b) (aAd p.sc) mA ∧
      U64At (nMF U g w p'.sc p.sc mA FM cnt b) (uAd p.sc) (w.st.usageByClass.getD p.sc 0#64 + BitVec.ofNat 64 cnt) := by
  have hsc48 := c.sc48
  have hj27 := inner_lt27 c hni
  obtain ⟨k1, k2, k3, k4, kreq, kjs⟩ := nestCnt c hni h4 cnt hc h20
  obtain ⟨g', hgp', hgsc, hxg, X, hfl, hreq, -⟩ := nestPreMem (fun b => (h4 b).2.2) hld (by omega)
  rw [hgp] at hgp'
  cases hgp'
  obtain ⟨mA', e7, h19, hz08, hMrw⟩ := nestMeta c N hni h4
  have emA : mA' = mA := by
    have := List.append_cancel_left (e7.symm.trans hmA)
    simpa using this
  subst emA
  have R : MRep (U b) (clS w.st g.groupId w.idx) ∧ CtxRep (U b).mem w.st := by
    obtain ⟨g2, hgp2, -, -, -, -, -, -, hrep, hctx, -⟩ := innerRep (h4 b).2.2
    rw [hgp] at hgp2
    cases hgp2
    exact ⟨hrep, hctx⟩
  have hgs : g.stride = 16 * sizeClassUnits p'.sc := by
    rw [stride_class X.hsi X.hg (by omega), hgsc]
  have hu1 := (Q812C.units_le p'.sc (by omega)).1
  have hreqn : nN p'.sc + 4 ≤ g.stride := by unfold nN; omega
  obtain ⟨hfit, hoff⟩ := off_fit (nB3 U g w.idx) (nH16 U g w.idx) (BitVec.setWidth 64 (nCw w)) hreqn
  have hfit' : 16 * nOff U g w p'.sc + 4 + nN p'.sc ≤ g.stride := hfit
  have hQ : cnt * (sizeClassUnits p.sc * 16) = 16 * (sizeClassUnits p.sc * cnt) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hcf : 4 + 16 * nOff U g w p'.sc + 12 + cnt * (sizeClassUnits p.sc * 16) ≤ g.stride := by
    rw [hQ]; unfold nN at hfit'; rw [kreq] at hreq; omega
  have hUc : 1 ≤ sizeClassUnits p.sc := (Q812C.units_le p.sc hsc48).1
  have hQ2 : 2 ≤ sizeClassUnits p.sc * cnt := by
    have := Nat.mul_le_mul hUc k3; omega
  have ho16 : 4 + 16 * nOff U g w p'.sc + 16 ≤ g.stride := by rw [hQ] at hcf; omega
  have hrw' : ∀ c', c' ≤ g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c') :=
    fun c' hc' => slotZ_rw X R.1 hc'
  have hus : U64At (U b).mem (uAd p.sc) (w.st.usageByClass.getD p.sc 0#64) :=
    R.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hact : U64At (U b).mem (aAd p.sc) (activeHeadMeta w.st p.sc) := R.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hUrw : Q772.RwN (U b).mem (uAd p.sc) 8 := fun i hi => (hus i (by simp [leBytes64]; omega)).1
  have hArw : Q772.RwN (U b).mem (aAd p.sc) 8 := fun i hi => (hact i (by simp [leBytes64]; omega)).1
  have hn12 : 12 ≤ nN p'.sc := by unfold nN; omega
  have hn1 : 1 ≤ nN p'.sc := by omega
  -- the memory before the `usage_by_class[sc]` store
  have WL := wrote_fineL (sc := p.sc) hrw' (hMrw b) hfit' hn1 (show 3 ≤ 4 + 16 * nOff U g w p'.sc by omega) hcf FM
    (nHb U g w p'.sc) (cnt + 1) (Nat.le_refl _)
  have iU : Q772.InSet (WS g.groupAddr g.stride w.idx mA' p.sc) (uAd p.sc) 8 :=
    fun i hi => Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have WM1 := wrote_step WL .X64 (w.st.usageByClass.getD p.sc 0#64 + BitVec.ofNat 64 cnt) iU hUrw
  have hM1u := u64At_w64 (v := w.st.usageByClass.getD p.sc 0#64 + BitVec.ofNat 64 cnt) (WL.rwN hUrw)
  have Wt := wrote_tail (sc := p.sc) (o := 4 + 16 * nOff U g w p'.sc)
    (fun c' hc' => WM1.isRw (hrw' c' hc')) (fun i hi => WM1.isRw (hMrw b i hi)) ho16
    (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1))
    ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
    ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read16 (mA' + 0x20#64))
  have iA : Q772.InSet (WSx g.groupAddr g.stride w.idx mA' p.sc) (aAd p.sc) 8 :=
    fun i hi => Or.inr (Or.inr ⟨i, hi, rfl⟩)
  have WY := WM1.trans (Wt.mono fun a h => wsx_ws h)
  have WF := wrote_step Wt .X64 mA' iA (WM1.rwN hArw)
  have hm : mA' ∈ p'.fl := by rw [e7]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hnot : ∀ i, i < (leBytes64 (w.st.usageByClass.getD p.sc 0#64 + BitVec.ofNat 64 cnt)).length →
      ¬ WSx g.groupAddr g.stride w.idx mA' p.sc (uAd p.sc + BitVec.ofNat 64 i) := by
    intro i hi
    simp only [len_leBytes64] at hi
    have himg := heapStatic_image (hs_uAd p.sc i hsc48 hi)
    rintro (⟨c', hc', he⟩ | ⟨j, hj, he⟩ | ⟨j, hj, he⟩)
    · rw [he] at himg; exact (X.hsep.1 _ (Or.inl (slot_top X hc'))).2.2.2 himg
    · rw [he] at himg; exact (meta_byte X hfl hm hj).2.2 himg
    · exact uAd_ne_aAd hsc48 hi hj he
  unfold nMF mC mB mB6 nML
  exact ⟨u64At_w64 (WY.rwN hArw), Q812CI.bytesAt_wrote WF hnot hM1u⟩

end

theorem inR_uAd {sc j : Nat} (hsc : sc < 48) (hj : j < 8) : InRange (uAd sc) 8 (uAd sc + BitVec.ofNat 64 j) := by
  simp only [InRange, uAd, mallocCtxAddr]; bv_omega

theorem inR_aAd {sc j : Nat} (hsc : sc < 48) (hj : j < 8) : InRange (aAd sc) 8 (aAd sc + BitVec.ofNat 64 j) := by
  simp only [InRange, aAd, mallocCtxAddr]; bv_omega

/-- Every static byte of the final memory but the two context words is the inner call's. -/
theorem ctx_hs {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {fl : List (BitVec 64)} (hfl : FlightOk st fl)
    {mA : BitVec 64} (hm : mA ∈ fl) {sc : Nat} (hsc : sc < 48) {m m' : Memory}
    (W : Q772.Wrote (WS g.groupAddr g.stride idx mA sc) m m') :
    ∀ a, HeapStatic a ∧ ¬ InRange (uAd sc) 8 a ∧ ¬ InRange (aAd sc) 8 a → m'.read8 a = m.read8 a := by
  rintro a ⟨hs, hu, ha⟩
  apply W.rd
  have himg := heapStatic_image hs
  rintro (⟨c', hc', he⟩ | ⟨j, hj, he⟩ | ⟨j, hj, he⟩ | ⟨j, hj, he⟩)
  · rw [he] at himg; exact (X.hsep.1 _ (Or.inl (slot_top X hc'))).2.2.2 himg
  · rw [he] at himg; exact (meta_byte X hfl hm hj).2.2 himg
  · rw [he] at hu; exact hu (inR_uAd hsc hj)
  · rw [he] at ha; exact ha (inR_aAd hsc hj)

theorem uU_ne {w : MOut} {sc cnt sc' : Nat} (h : sc' ≠ sc) :
    (uU w sc cnt).getD sc' 0#64 = w.st.usageByClass.getD sc' 0#64 := by
  unfold uU
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h]

theorem uU_sc {w : MOut} {sc cnt : Nat} (h : sc < w.st.usageByClass.length) :
    (uU w sc cnt).getD sc 0#64 = w.st.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt := by
  unfold uU
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, h]

theorem nestFin13_of {env : HeapEnv} (hF : NestFin14 env) : NestFin13 env := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0 ho habi b
  refine ⟨?_, hF p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0 ho habi b⟩
  have hsc48 := c.sc48
  have L := nestNL c N hni h2 h4 hx cnt hc h20 hgp e7
  have hsi : StateInv w.st := (h4 b).2.2.2.2.1
  obtain ⟨X, hfl, W⟩ := wrote_fineF c N hni h2 h4 cnt hc h20 hgp e7 FM b
  rw [← hm b] at W
  have hmA : mA ∈ p'.fl := by rw [e7]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨R1, R2⟩ := nest_ctx_mem c N hni h2 h4 cnt hc h20 hgp e7 FM b
  rw [← hm b] at R1 R2
  have hB := (h4 b).2.2.2.2.2.2.1
  rw [Q812CI.claim_eq hgp (si_ids hsi)] at hB
  have hctx0 : CtxRep (U b).mem (clS w.st g.groupId w.idx) := hB.1.1
  have hp : PV (U b).mem (T' b).mem := fun a => ⟨W.perm a, W.vm a⟩
  have hlen : p.sc < w.st.usageByClass.length := by rw [hsi.2.2.1]; exact hsc48
  exact ctx_nest hp hsc48 (ctx_hs X hfl hmA hsc48 W) hctx0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (fun sc' h1 h2 => ahm_s2_ne L (uU w p.sc cnt) h2 h1) (fun sc' h1 h2 => uU_ne h2)
    ((congrArg (U64At (T' b).mem (aAd p.sc)) (ahm_s2_sc L (uU w p.sc cnt) hsc48)).mpr R1)
    ((congrArg (U64At (T' b).mem (uAd p.sc)) (uU_sc hlen)).mpr R2)

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP80
/-!
# q812 `alloc_slot` (Brief T): the other groups on the nested path

- **`nix_disj`**: footprint bytes outside slot interiors (`NIX`) of two distinct groups differ;
- **`grp_other_nest`**: every group of the inner call's state but the parent keeps its `GroupRep`
  through the nested path's stores when the parent slot's end byte `tA G Z idx Z` (written, as `0`,
  only when the child fills the parent slot) lies inside the parent's footprint;
- **`NestFin15`** (residual: `GroupRep` of the parent with its slot nested, `GroupRep` of the child,
  and, in the boundary case where that byte is the parent's own end, inside an ancestor, the other
  groups' `GroupRep`: a value-based condition there could be false, the byte may be a free slot's
  stale header byte), `nestFin14_of`, **`allocSlot_dev17`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add clS cmG clG)

/-- Footprint bytes outside slot interiors of two distinct groups differ. -/
theorem nix_disj {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} (hsi : StateInv st)
    (hsep : MSep env st rs) {g x : GroupDesc} (hg : g ∈ st.groups) (hx : x ∈ st.groups) (hne : x ≠ g)
    {y y2 : Nat} (hy : y < fpLen g) (hn1 : NIX g y) (hy2 : y2 < fpLen x) (hn2 : NIX x y2) :
    g.groupAddr + BitVec.ofNat 64 y ≠ x.groupAddr + BitVec.ofNat 64 y2 := by
  intro he
  have F := gfacts (si_wf hsi g hg)
  have F2 := gfacts (si_wf hsi x hx)
  have t1 : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
    toNat_add_ofNat _ _ (by have := F.bound; omega)
  have t2 : (x.groupAddr + BitVec.ofNat 64 y2).toNat = x.groupAddr.toNat + y2 :=
    toNat_add_ofNat _ _ (by have := F2.bound; omega)
  rw [← he] at t2
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [t1]; omega
  have hfp2 : InFp x (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [t2]; omega
  rcases tri hsi hsep _ g x hg hx (Nat.lt_succ_self _) hfp hfp2 with e | e | e
  · exact hne e.symm
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp2
      · exact anc_fp hsi hcg hfp2
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have hin := (hiff _).1 hca
    unfold InSlotInt at hin; rw [t1] at hin
    exact hn1 k hk o c.nestedBytes (by rw [hsk]; rfl) ⟨by omega, by omega⟩
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp
      · exact anc_fp hsi hcg hfp
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have hin := (hiff _).1 hca
    unfold InSlotInt at hin; rw [t2] at hin
    exact hn2 k hk o c.nestedBytes (by rw [hsk]; rfl) ⟨by omega, by omega⟩

/-- Every other group keeps its `GroupRep` through the nested path's stores. -/
theorem grp_other_nest {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx : Nat} (X : GF env st rs L g idx) {fl : List (BitVec 64)} {mA : BitVec 64}
    (hfl : FlightOk st (fl ++ [mA])) {sc : Nat} (hsc : sc < 48) {m m' : Memory}
    (W : Q772.Wrote (WS g.groupAddr g.stride idx mA sc) m m')
    (hlt : 12 + (idx + 1) * g.stride < fpLen g)
    {x : GroupDesc} (hx : x ∈ st.groups) (hne : x ≠ g) (h : GroupRep m x) : GroupRep m' x := by
  have hsi := X.hsi
  have hp : PV m m' := fun a => ⟨W.perm a, W.vm a⟩
  have F := X.F
  have F2 := gfacts (si_wf hsi x hx)
  have hm : mA ∈ fl ++ [mA] := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨⟨ma2, hma2, k2, hk2, e2⟩, -⟩ := mA_carved hfl
  have hng : mA ∉ st.groups.map GroupDesc.metaAddr := (hfl.2 mA hm).2.2
  refine groupRep_tr hp F2 (fun y2 hy2 hn2 => ?_) (fun j hj => ?_) h
  · obtain ⟨-, htop⟩ := frame_noLive hsi X.hsep X.habs hx hy2 hn2
    by_cases hB : x.groupAddr + BitVec.ofNat 64 y2 = tA g.groupAddr g.stride idx g.stride
    · exfalso
      have hn := nix_hdr F (idx + 1)
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at hn
      exact nix_disj hsi X.hsep X.hg hx hne (y := 12 + idx * g.stride + g.stride)
        (by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at hlt; exact hlt) hn hy2 hn2 hB.symm
    · apply W.rd
      have hni := (X.hsep.1 _ (Or.inl htop)).2.2.2
      rintro (⟨c', hc', he⟩ | ⟨j, hj, he⟩ | ⟨j, hj, he⟩ | ⟨j, hj, he⟩)
      · rcases Nat.lt_or_ge c' g.stride with hlt | hge
        · exact X.other (Q812CI.regA_in ⟨c', hlt, rfl⟩) hx hne hy2 hn2 he.symm
        · exact hB (by rw [he, show c' = g.stride by omega])
      · have h3 := X.hsep.2.2.1 _ htop
        rw [he] at h3
        rcases X.hsep.2.2.2.2.2.1 _ (meta_byte X hfl hm hj).1 with h4 | h4
        · exact h3.1 h4
        · exact h3.2 h4
      · rw [he] at hni; exact hni (heapStatic_image (hs_uAd sc j hsc hj))
      · rw [he] at hni; exact hni (heapStatic_image (hs_aAd sc j hsc hj))
  · apply W.rd
    obtain ⟨-, -, ⟨ma, hma, k, hk, hmeq⟩, -⟩ := si_wf hsi x hx
    have c1 := si_metaAreas hsi ma hma
    have c2 := si_metaAreas hsi ma2 hma2
    unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at c1 c2
    refine ws_meta_area X hsc (Q812Rq.metaIn hsi hx hj) (fun j' hj' he => hng ?_)
    have : x.metaAddr = mA := by
      rw [hmeq, e2] at he ⊢
      exact meta_eq_of c1.2.1 c2.2.1 c1.2.2.2.1 c2.2.2.2.1 (by omega) (by omega) hj hj' he
    exact List.mem_map.2 ⟨x, hx, this⟩

theorem nestFin14_of {env : HeapEnv} (hF : NestFin15 env) : NestFin14 env := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0 ho habi b y hy
  obtain ⟨hpar, hchild, hEnd⟩ :=
    hF p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0 ho habi b
  have hsc48 := c.sc48
  have hsi : StateInv w.st := (h4 b).2.2.2.2.1
  obtain ⟨X, hfl, W⟩ := wrote_fineF c N hni h2 h4 cnt hc h20 hgp e7 FM b
  rw [← hm b] at W
  rw [e7] at hfl
  have hB := (h4 b).2.2.2.2.2.2.1
  rw [Q812CI.claim_eq hgp (si_ids hsi)] at hB
  have hgr := hB.1.2.2.2.1
  change y ∈ (claimSlot (niS w.st g w.idx (nOff U g w p'.sc) (nN p'.sc) p.sc (cnt - 1) mA)
    w.st.groups.length 0).groups at hy
  rw [groups_s2, List.mem_append, List.mem_map, List.mem_singleton] at hy
  rcases hy with ⟨x, hx, rfl⟩ | rfl
  · by_cases hxg : x.groupId = g.groupId
    · have := nodup_map_inj (si_ids hsi) hx X.hg hxg
      subst this
      exact hpar
    · rw [Q812CI.cmG_ne hxg]
      have hgx := hgr (clG g.groupId w.idx x) (List.mem_map_of_mem hx)
      rw [Q812CI.clG_ne hxg] at hgx
      by_cases hlt : 12 + (w.idx + 1) * g.stride < fpLen g
      · exact grp_other_nest X hfl hsc48 W hlt hx (fun h => hxg (h ▸ rfl)) hgx
      · exact hEnd (by omega) x hx (fun h => hxg (h ▸ rfl)) hgx
  · exact hchild

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP81
/-!
# q812 `alloc_slot` (Brief T): the parent group on the nested path

The parent slot's end byte `B = tA G Z idx Z` is the next slot's header byte `slot - 4` or the
parent's end canary (or, past a parent that its slots fill, a byte of an ancestor of the same kind):
`SlotRep` asks `0` there for every slot status, `GroupRep` asks `0` of the canary, and the child's
end marker, the only store that can reach `B`, writes `0`. So `B` keeps its value; we take that as
a residual (`R1`) and finish the parent and the other groups from it.
- **`grp_parent_nest`**: the parent's `GroupRep` with slot `idx` nested, from the inner call's,
  `R1` and the new slot's `SlotRep` (`R2`);
- **`grp_other_B`**: every other group's `GroupRep` from `R1`;
- **`NestFin16`** (residual: `R1`, `R2`, the child's `GroupRep`), `nestFin15_of`,
  **`allocSlot_dev18`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add clS cmG clG)

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem fp_byte_top (X : GF env st rs L g idx) {y : Nat} (hy : y < fpLen g) :
    InTopGroup st (g.groupAddr + BitVec.ofNat 64 y) := by
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [X.toNat hy]; omega
  exact fp_top X.hsi _ g X.hg (Nat.lt_succ_self _) hfp

/-- A byte of the parent's footprint outside slot `idx`'s region and other than `B` is not stored. -/
theorem ws_parent (X : GF env st rs L g idx) {fl : List (BitVec 64)} {mA : BitVec 64}
    (hfl : FlightOk st (fl ++ [mA])) {sc : Nat} (hsc : sc < 48) {y : Nat} (hy : y < fpLen g)
    (hout : y < 12 + idx * g.stride ∨ 12 + idx * g.stride + g.stride ≤ y)
    (hB : g.groupAddr + BitVec.ofNat 64 y ≠ tA g.groupAddr g.stride idx g.stride) :
    ¬ WS g.groupAddr g.stride idx mA sc (g.groupAddr + BitVec.ofNat 64 y) := by
  have htop := fp_byte_top X hy
  have hni := (X.hsep.1 _ (Or.inl htop)).2.2.2
  have hm : mA ∈ fl ++ [mA] := List.mem_append_right _ (List.mem_singleton_self _)
  rintro (⟨c', hc', he⟩ | ⟨j, hj, he⟩ | ⟨j, hj, he⟩ | ⟨j, hj, he⟩)
  · rcases Nat.lt_or_ge c' g.stride with hlt | hge
    · exact X.self (Q812CI.regA_in ⟨c', hlt, rfl⟩) hy hout he.symm
    · exact hB (by rw [he, show c' = g.stride by omega])
  · have h3 := X.hsep.2.2.1 _ htop
    rw [he] at h3
    rcases X.hsep.2.2.2.2.2.1 _ (meta_byte X hfl hm hj).1 with h4 | h4
    · exact h3.1 h4
    · exact h3.2 h4
  · rw [he] at hni; exact hni (heapStatic_image (hs_uAd sc j hsc hj))
  · rw [he] at hni; exact hni (heapStatic_image (hs_aAd sc j hsc hj))

/-- A byte of a group's `meta` other than the new one is not stored. -/
theorem ws_meta_other (X : GF env st rs L g idx) {fl : List (BitVec 64)} {mA : BitVec 64}
    (hfl : FlightOk st (fl ++ [mA])) {sc : Nat} (hsc : sc < 48) {x : GroupDesc} (hx : x ∈ st.groups)
    {j : Nat} (hj : j < 40) : ¬ WS g.groupAddr g.stride idx mA sc (x.metaAddr + BitVec.ofNat 64 j) := by
  have hsi := X.hsi
  have hm : mA ∈ fl ++ [mA] := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨⟨ma2, hma2, k2, hk2, e2⟩, -⟩ := mA_carved hfl
  have hng : mA ∉ st.groups.map GroupDesc.metaAddr := (hfl.2 mA hm).2.2
  obtain ⟨-, -, ⟨ma, hma, k, hk, hmeq⟩, -⟩ := si_wf hsi x hx
  have c1 := si_metaAreas hsi ma hma
  have c2 := si_metaAreas hsi ma2 hma2
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at c1 c2
  refine ws_meta_area X hsc (Q812Rq.metaIn hsi hx hj) (fun j' hj' he => hng ?_)
  have : x.metaAddr = mA := by
    rw [hmeq, e2] at he ⊢
    exact meta_eq_of c1.2.1 c2.2.1 c1.2.2.2.1 c2.2.2.2.1 (by omega) (by omega) hj hj' he
  exact List.mem_map.2 ⟨x, hx, this⟩

/-- The parent's `GroupRep` with slot `idx` nested. -/
theorem grp_parent_nest (X : GF env st rs L g idx) {fl : List (BitVec 64)} {mA : BitVec 64}
    (hfl : FlightOk st (fl ++ [mA])) {sc : Nat} (hsc : sc < 48) {m m' : Memory}
    (W : Q772.Wrote (WS g.groupAddr g.stride idx mA sc) m m')
    (hBeq : m'.read8 (tA g.groupAddr g.stride idx g.stride) = m.read8 (tA g.groupAddr g.stride idx g.stride))
    {sl : SlotStatus} (hnew : SlotRep m' g sl idx) (hold : GroupRep m (clG g.groupId idx g)) :
    GroupRep m' (cmG g.groupId idx sl g) := by
  have hp : PV m m' := fun a => ⟨W.perm a, W.vm a⟩
  have F0 := X.F
  have F : GFacts { g with availMask := g.availMask &&& ~~~(1#32 <<< idx) } :=
    ⟨F0.stride, F0.len, F0.fp, F0.top, F0.bound, F0.slot⟩
  rw [Q812CI.cmG_self]
  unfold clG at hold; rw [if_pos rfl] at hold
  refine Q812CI.grp_slot hp F X.hidx sl (fun y hy => ?_) (fun j hj => W.rd _ (ws_meta_other X hfl hsc X.hg hj))
    hnew hold
  by_cases hB : g.groupAddr + BitVec.ofNat 64 y = tA g.groupAddr g.stride idx g.stride
  · show m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y)
    rw [hB]; exact hBeq
  · exact W.rd _ (ws_parent X hfl hsc hy.1 hy.2 hB)

/-- Every other group's `GroupRep`, given that `B` keeps its value. -/
theorem grp_other_B (X : GF env st rs L g idx) {fl : List (BitVec 64)} {mA : BitVec 64}
    (hfl : FlightOk st (fl ++ [mA])) {sc : Nat} (hsc : sc < 48) {m m' : Memory}
    (W : Q772.Wrote (WS g.groupAddr g.stride idx mA sc) m m')
    (hBeq : m'.read8 (tA g.groupAddr g.stride idx g.stride) = m.read8 (tA g.groupAddr g.stride idx g.stride))
    {x : GroupDesc} (hx : x ∈ st.groups) (hne : x ≠ g) (h : GroupRep m x) : GroupRep m' x := by
  have hsi := X.hsi
  have hp : PV m m' := fun a => ⟨W.perm a, W.vm a⟩
  have F2 := gfacts (si_wf hsi x hx)
  have hm : mA ∈ fl ++ [mA] := List.mem_append_right _ (List.mem_singleton_self _)
  refine groupRep_tr hp F2 (fun y2 hy2 hn2 => ?_) (fun j hj => W.rd _ (ws_meta_other X hfl hsc hx hj)) h
  obtain ⟨-, htop⟩ := frame_noLive hsi X.hsep X.habs hx hy2 hn2
  by_cases hB : x.groupAddr + BitVec.ofNat 64 y2 = tA g.groupAddr g.stride idx g.stride
  · rw [hB]; exact hBeq
  · apply W.rd
    have hni := (X.hsep.1 _ (Or.inl htop)).2.2.2
    rintro (⟨c', hc', he⟩ | ⟨j, hj, he⟩ | ⟨j, hj, he⟩ | ⟨j, hj, he⟩)
    · rcases Nat.lt_or_ge c' g.stride with hlt | hge
      · exact X.other (Q812CI.regA_in ⟨c', hlt, rfl⟩) hx hne hy2 hn2 he.symm
      · exact hB (by rw [he, show c' = g.stride by omega])
    · have h3 := X.hsep.2.2.1 _ htop
      rw [he] at h3
      rcases X.hsep.2.2.2.2.2.1 _ (meta_byte X hfl hm hj).1 with h4 | h4
      · exact h3.1 h4
      · exact h3.2 h4
    · rw [he] at hni; exact hni (heapStatic_image (hs_uAd sc j hsc hj))
    · rw [he] at hni; exact hni (heapStatic_image (hs_aAd sc j hsc hj))

end

theorem nestFin15_of {env : HeapEnv} (hF : NestFin16 env) : NestFin15 env := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0 ho habi b
  obtain ⟨hBeq, hnew, hchild⟩ :=
    hF p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0 ho habi b
  have hsc48 := c.sc48
  have hsi : StateInv w.st := (h4 b).2.2.2.2.1
  obtain ⟨X, hfl, W⟩ := wrote_fineF c N hni h2 h4 cnt hc h20 hgp e7 FM b
  rw [← hm b] at W
  rw [e7] at hfl
  have hB := (h4 b).2.2.2.2.2.2.1
  rw [Q812CI.claim_eq hgp (si_ids hsi)] at hB
  have hgr := hB.1.2.2.2.1
  refine ⟨grp_parent_nest X hfl hsc48 W hBeq hnew (hgr _ (List.mem_map_of_mem X.hg)), hchild,
    fun _ x hx hne hgx => grp_other_B X hfl hsc48 W hBeq hx hne hgx⟩

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP82
/-!
# q812 `alloc_slot` (Brief T): slot-boundary bytes are zero

Under `GroupRep`, the byte at offset `12 + j * stride` of a group, `1 ≤ j ≤ lastIdx + 1`, is `0`:
for `j ≤ lastIdx` it is slot `j`'s `slot - 4` byte (`SlotRep` asks `0` there for every status); for
`j = lastIdx + 1` it is the end canary (`0` when `GroupRep` asks for it), or, past a nested group its
slots fill, the `pEnd` byte of its parent slot (`0` when the slack is positive) or, with no slack,
the parent's next boundary byte (induction on the nesting depth).
- `GParts`, `gparts_cl`; `slot_m4_zero`; `bnd_step`, **`bnd_zero`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add clS cmG clG)

theorem gparts_cl {m : Memory} {gid idx : Nat} {h : GroupDesc} (hg : GroupRep m (clG gid idx h)) :
    GParts m h := by
  unfold clG at hg
  split at hg
  · dsimp only [GroupRep] at hg
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13⟩ := hg
    exact ⟨fun k hk => h11 k hk, fun hp => (h12 hp).1, h13⟩
  · dsimp only [GroupRep] at hg
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13⟩ := hg
    exact ⟨fun k hk => h11 k hk, fun hp => (h12 hp).1, h13⟩

theorem bytesAt_zero0 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (hb : 0 < bs.length)
    (h : BytesAt m a bs) (h0 : bs[0] = 0#8) : m.read8 a = 0#8 := by
  have := (h 0 hb).2
  rw [show a + BitVec.ofNat 64 0 = a by simp] at this
  rw [this, h0]

theorem slot_m4_zero {m : Memory} {h : GroupDesc} {sl : SlotStatus} {k : Nat} (hs : SlotRep m h sl k) :
    m.read8 (h.groupAddr + BitVec.ofNat 64 (12 + k * h.stride)) = 0#8 := by
  rw [← sa_sub4]
  cases sl with
  | free o =>
    cases o with
    | none =>
      dsimp only [SlotRep] at hs
      exact bytesAt_zero0 (by simp) hs rfl
    | some p =>
      obtain ⟨b3, o16⟩ := p
      dsimp only [SlotRep] at hs
      exact bytesAt_zero0 (by simp) hs rfl
  | userAlloc aid req off =>
    dsimp only [SlotRep] at hs
    have hp := hs.1
    unfold SlotPrefixRep at hp
    split at hp
    · exact bytesAt_zero0 (by simp [ibHeaderBytes]) hp (by simp [ibHeaderBytes])
    · exact bytesAt_zero0 (by simp) hp.1 rfl
  | nestedGroup gid preq off =>
    dsimp only [SlotRep] at hs
    have hp := hs.1
    unfold SlotPrefixRep at hp
    split at hp
    · exact bytesAt_zero0 (by simp) hp rfl
    · exact bytesAt_zero0 (by simp) hp.1 rfl

theorem ga_eq (a : BitVec 64) {x y : Nat} (h : x = y) : a + BitVec.ofNat 64 x = a + BitVec.ofNat 64 y := by
  rw [h]

theorem sa_add (g : GroupDesc) (k x : Nat) :
    g.slotAddr k + BitVec.ofNat 64 x = g.groupAddr + BitVec.ofNat 64 (16 + k * g.stride + x) := by
  unfold GroupDesc.slotAddr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem se_sub5 (g : GroupDesc) (k : Nat) :
    g.slotEndAddr k - 5#64 = g.groupAddr + BitVec.ofNat 64 (12 + (k + 1) * g.stride) - 5#64 := rfl

theorem sub5_eq (a : BitVec 64) (K : Nat) : a + BitVec.ofNat 64 (12 + K) - 5#64 = a + BitVec.ofNat 64 (7 + K) := by
  bv_omega

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {m : Memory}

theorem bnd_step (hsi : StateInv st) (P : ∀ h ∈ st.groups, GParts m h) {h : GroupDesc} (hh : h ∈ st.groups)
    (IH : ∀ pg ∈ st.groups, pg.nestingDepth < h.nestingDepth → ∀ j, 1 ≤ j → j ≤ pg.lastIdx + 1 →
      m.read8 (pg.groupAddr + BitVec.ofNat 64 (12 + j * pg.stride)) = 0#8)
    {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ h.lastIdx + 1) :
    m.read8 (h.groupAddr + BitVec.ofNat 64 (12 + j * h.stride)) = 0#8 := by
  have F := gfacts (si_wf hsi h hh)
  have hlen := F.len
  by_cases hjl : j < h.lastIdx + 1
  · exact slot_m4_zero ((P h hh).slot j (by omega))
  · obtain rfl : j = h.lastIdx + 1 := by omega
    by_cases hp : 0 < h.mapPages
    · exact bytesAt_zero0 (by simp) ((P h hh).top hp) rfl
    · have h0 : h.mapPages = 0 := by omega
      have hfp := F.fp
      have hfl : fpLen h = h.nestedBytes := by unfold fpLen; simp [h0]
      by_cases hlt : 12 + (h.lastIdx + 1) * h.stride < h.nestedBytes
      · exact bytesAt_zero0 (by simp) ((P h hh).nest h0 hlt) rfl
      · have heq : 12 + (h.lastIdx + 1) * h.stride = h.nestedBytes := by omega
        obtain ⟨pg, hc⟩ := parent_of hsi hh h0
        obtain ⟨hpg, -, hmp, hdep, idx', hidx', off', hs', hb', haddr⟩ := hc
        have Fp := gfacts (si_wf hsi pg hpg)
        have hsr := (P pg hpg).slot idx' hidx'
        rw [hs'] at hsr
        dsimp only [SlotRep] at hsr
        obtain ⟨-, hsuf⟩ := hsr
        have eB : h.groupAddr + BitVec.ofNat 64 (12 + (h.lastIdx + 1) * h.stride) =
            pg.groupAddr + BitVec.ofNat 64 (16 + idx' * pg.stride + (16 * off' + h.nestedBytes)) := by
          rw [heq, haddr, ← sa_add, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [eB]
        unfold SlotSuffixRep at hsuf
        rw [sa_add] at hsuf
        have hlp := Fp.len
        split at hsuf
        · rename_i r0
          rw [ga_eq pg.groupAddr (show 16 + idx' * pg.stride + (16 * off' + h.nestedBytes) =
              12 + (idx' + 1) * pg.stride by rw [Nat.add_mul, Nat.one_mul]; omega)]
          exact IH pg hpg (by omega) (idx' + 1) (by omega) (by omega)
        split at hsuf
        · exact bytesAt_zero0 (by simp) hsuf rfl
        split at hsuf
        · rename_i r0 r4 r5
          rw [se_sub5, sub5_eq] at hsuf
          rw [ga_eq pg.groupAddr (show 16 + idx' * pg.stride + (16 * off' + h.nestedBytes) =
              7 + (idx' + 1) * pg.stride by rw [Nat.add_mul, Nat.one_mul]; omega)]
          exact bytesAt_zero0 (by simp) hsuf rfl
        · exact bytesAt_zero0 (by simp) hsuf.1 rfl

theorem bnd_zero (hsi : StateInv st) (P : ∀ h ∈ st.groups, GParts m h) :
    ∀ n, ∀ h ∈ st.groups, h.nestingDepth < n → ∀ j, 1 ≤ j → j ≤ h.lastIdx + 1 →
      m.read8 (h.groupAddr + BitVec.ofNat 64 (12 + j * h.stride)) = 0#8 := by
  intro n
  induction n with
  | zero => intro h hh hd; omega
  | succ n ih =>
    intro h hh hd j hj1 hj
    exact bnd_step hsi P hh (fun pg hpg hlt j' h1 h2 => ih pg hpg (by omega) j' h1 h2) hj1 hj

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP83
/-!
# q812 `alloc_slot` (Brief T): the parent slot's end byte stays `0`

`B = tA G Z idx Z`. Every store of the nested path other than the child's end markers (`mLp`,
`B8` stores of `0`) misses `B`: `WSB` is `WS` without `B`. So a `0` at `B` stays `0`.
- `tA_ne_Z`, `WSB`, `insSB`, `insMB`; `mLp_zero`;
- **`zero_fine`**: `read8 B = 0` from the return memory to `nMF`'s shape.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA tA_add enM wrote_enM RegA)

theorem tA_ne_Z (G : BitVec 64) {Z idx c : Nat} (hc : c < Z) (hZ : Z < 2 ^ 64) :
    tA G Z idx c ≠ tA G Z idx Z := by
  unfold tA
  generalize 12 + idx * Z = K
  intro h
  have h3 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h3
  omega

theorem insSB {G : BitVec 64} {Z idx : Nat} {mA : BitVec 64} {sc c n : Nat} (hc : c + n ≤ Z) (hZ : Z < 2 ^ 64) :
    Q772.InSet (WSB G Z idx mA sc) (tA G Z idx c) n := fun i hi => by
  rw [tA_add]; exact ⟨Or.inl ⟨c + i, by omega, rfl⟩, tA_ne_Z G (by omega) hZ⟩

theorem insMB {G : BitVec 64} {Z idx : Nat} {mA : BitVec 64} {sc k n : Nat} (hkn : k + n ≤ 40)
    (hMB : ∀ j, j < 40 → mA + BitVec.ofNat 64 j ≠ tA G Z idx Z) :
    Q772.InSet (WSB G Z idx mA sc) (mA + BitVec.ofNat 64 k) n := fun i hi => by
  rw [addk]; exact ⟨Or.inr (Or.inl ⟨k + i, by omega, rfl⟩), hMB _ (by omega)⟩

theorem mLp_zero {M : Memory} {a st x : BitVec 64} (h : M.read8 x = 0#8) : ∀ k, (mLp M a st k).read8 x = 0#8
  | 0 => h
  | k + 1 => by
    rw [mLp]
    simp only [Mem.writeSized]
    rw [Q772.read8_write8]
    split
    · rfl
    · exact mLp_zero h k

set_option maxHeartbeats 1000000 in
theorem zero_fine {m : Memory} {G : BitVec 64} {Z idx : Nat} (hZ : Z < 2 ^ 64)
    (hrw : ∀ c, c ≤ Z → IsRw m (tA G Z idx c)) {mA : BitVec 64}
    (hM : ∀ i, i < 40 → IsRw m (mA + BitVec.ofNat 64 i)) {sc : Nat}
    (hU : Q772.RwN m (uAd sc) 8) (hA : Q772.RwN m (aAd sc) 8)
    (hMB : ∀ j, j < 40 → mA + BitVec.ofNat 64 j ≠ tA G Z idx Z)
    (hUB : ∀ j, j < 8 → uAd sc + BitVec.ofNat 64 j ≠ tA G Z idx Z)
    (hAB : ∀ j, j < 8 → aAd sc + BitVec.ofNat 64 j ≠ tA G Z idx Z)
    {n off o cnt S : Nat}
    (hfit : 16 * off + 4 + n ≤ Z) (hn : 1 ≤ n) (ho3 : 3 ≤ o) (ho : o + 12 + cnt * S ≤ Z)
    (ho16 : o + 16 ≤ Z) (FM : BitVec 64) (hb : BitVec 8) (u x28 a1 c2 : BitVec 64) (hb2 : BitVec 8)
    (H : BitVec 16) (h0 : m.read8 (tA G Z idx Z) = 0#8) :
    (mC (mB (mLp (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb)
        (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1)) mA
        (tA G Z idx o) sc u x28 a1 c2 hb2 H) mA sc).read8 (tA G Z idx Z) = 0#8 := by
  have W1 : Q772.Wrote (WSB G Z idx mA sc) m (enM G Z idx n off m) :=
    (wrote_enM hfit hn fun c hc => hrw c (by omega)).mono fun a ⟨c, hc, he⟩ =>
      ⟨Or.inl ⟨c, by omega, he⟩, he ▸ tA_ne_Z G hc hZ⟩
  have W2 : Q772.Wrote (WSB G Z idx mA sc) m (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb) := by
    unfold mN1
    have w := wrote_step W1 .X64 (FM &&& 4095#64) (insMB (k := 32) (by decide) hMB)
      (rwn_meta hM (k := 32) (by decide))
    rw [tA_m3 _ _ _ _ ho3]
    exact wrote_step w .B8 _ (insSB (by simp [MemWidth.bytes]; omega) hZ)
      (rwn_slot hrw (by simp [MemWidth.bytes]; omega))
  have WL := wrote_fineL (sc := sc) hrw hM hfit hn ho3 ho FM hb (cnt + 1) (Nat.le_refl _)
  have z2 : (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb).read8 (tA G Z idx Z) = 0#8 := by
    rw [W2.rd _ (fun h => h.2 rfl)]; exact h0
  have z3 := mLp_zero (a := tA G Z idx o + 0xc#64) (st := BitVec.ofNat 64 S) z2 (cnt + 1)
  generalize hM' : mLp (mN1 (enM G Z idx n off m) mA FM (tA G Z idx o) hb)
    (tA G Z idx o + 0xc#64) (BitVec.ofNat 64 S) (cnt + 1) = M' at WL z3 ⊢
  have hrw' : ∀ c, c ≤ Z → IsRw M' (tA G Z idx c) := fun c hc => WL.isRw (hrw c hc)
  have hM2 : ∀ i, i < 40 → IsRw M' (mA + BitVec.ofNat 64 i) := fun i hi => WL.isRw (hM i hi)
  have hU' : Q772.RwN M' (uAd sc) 8 := WL.rwN hU
  have hA' : Q772.RwN M' (aAd sc) 8 := WL.rwN hA
  have iU : Q772.InSet (WSB G Z idx mA sc) (uAd sc) 8 := fun i hi =>
    ⟨Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)), hUB i hi⟩
  have iA : Q772.InSet (WSB G Z idx mA sc) (aAd sc) 8 := fun i hi =>
    ⟨Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)), hAB i hi⟩
  have e8 : tA G Z idx o + 8#64 = tA G Z idx (o + 8) := tA_add _ _ _ _ _
  have WBm : Q772.Wrote (WSB G Z idx mA sc) M' (mB M' mA (tA G Z idx o) sc u x28 a1 c2 hb2 H) := by
    unfold mB mB6
    rw [e8]
    exact wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step (wrote_step
      (wrote_step (Q772.Wrote.refl _ M') .X64 _ iU hU')
      .W32 _ (insMB (k := 24) (n := 4) (by omega) hMB) (rwn_meta hM2 (n := 4) (by omega)))
      .X64 _ (insMB (k := 16) (n := 8) (by omega) hMB) (rwn_meta hM2 (n := 8) (by omega)))
      .W32 _ (insMB (k := 28) (n := 4) (by omega) hMB) (rwn_meta hM2 (n := 4) (by omega)))
      .X64 _ (insSB (c := o) (n := 8) (by omega) hZ) (rwn_slot hrw' (n := 8) (by omega)))
      .B8 _ (insSB (c := o + 8) (n := 1) (by omega) hZ) (rwn_slot hrw' (n := 1) (by omega)))
      .W32 _ (insMB (k := 24) (n := 4) (by omega) hMB) (rwn_meta hM2 (n := 4) (by omega)))
      .H16 _ (insMB (k := 32) (n := 2) (by omega) hMB) (rwn_meta hM2 (n := 2) (by omega))
  unfold mC
  have w1 := WBm.trans (Q772.Wrote.w64 mA (by
      have := insMB (sc := sc) (k := 0) (n := 8) (by omega) hMB
      simpa using this)
    (WBm.rwN (by have := rwn_meta hM2 (k := 0) (n := 8) (by omega); simpa using this)))
  have w2 := w1.trans (Q772.Wrote.w64 mA (insMB (k := 8) (n := 8) (by omega) hMB)
    (w1.rwN (rwn_meta hM2 (k := 8) (n := 8) (by omega))))
  have W := wrote_step w2 .X64 mA iA hA'
  rw [W.rd _ (fun h => h.2 rfl)]
  exact z3

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP84
/-!
# q812 `alloc_slot` (Brief T): residual `R1` discharged

- **`zero_fineF`**: the parent slot's end byte `B` is `0` in the return memory (`bnd_zero`) and
  in `nMF`'s (`zero_fine`; `B` is in the top-level group, so off the new `meta` and the context);
- **`NestFin17`** (residual: `R2`, the child's `GroupRep`), `nestFin16_of`, **`allocSlot_dev19`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812CI (GF tA clS cmG clG)

section
variable {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}

theorem zero_fineF (c : SC env p s) (N : NestCall env p s p' T) (hni : V4.K.NIvK env p s p' T)
    (hld : ∀ b, ImageLoaded (U b))
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (cnt : Nat) (hc : cnt ≤ 127) (h20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 cnt)
    {g : GroupDesc} (hgp : w.st.groups[w.gPos]? = some g) {mA : BitVec 64} (hmA : p'.fl = p.fl ++ [mA])
    (FM : BitVec 64) (b : Bool) :
    (nMF U g w p'.sc p.sc mA FM cnt b).read8 (tA g.groupAddr g.stride w.idx g.stride) = 0#8 ∧
      (U b).mem.read8 (tA g.groupAddr g.stride w.idx g.stride) = 0#8 := by
  have hsc48 := c.sc48
  have hj27 := inner_lt27 c hni
  obtain ⟨k1, k2, k3, k4, kreq, kjs⟩ := nestCnt c hni h4 cnt hc h20
  obtain ⟨g', hgp', hgsc, hxg, X, hfl, hreq, -⟩ := nestPreMem (fun b => (h4 b).2.2) hld (by omega)
  rw [hgp] at hgp'
  cases hgp'
  obtain ⟨mA', e7, h19, hz08, hMrw⟩ := nestMeta c N hni h4
  have emA : mA' = mA := by
    have := List.append_cancel_left (e7.symm.trans hmA)
    simpa using this
  subst emA
  have R : MRep (U b) (clS w.st g.groupId w.idx) ∧ CtxRep (U b).mem w.st := by
    obtain ⟨g2, hgp2, -, -, -, -, -, -, hrep, hctx, -⟩ := innerRep (h4 b).2.2
    rw [hgp] at hgp2
    cases hgp2
    exact ⟨hrep, hctx⟩
  have hgs : g.stride = 16 * sizeClassUnits p'.sc := by
    rw [stride_class X.hsi X.hg (by omega), hgsc]
  have hu1 := (Q812C.units_le p'.sc (by omega)).1
  have hreqn : nN p'.sc + 4 ≤ g.stride := by unfold nN; omega
  obtain ⟨hfit, hoff⟩ := off_fit (nB3 U g w.idx) (nH16 U g w.idx) (BitVec.setWidth 64 (nCw w)) hreqn
  have hfit' : 16 * nOff U g w p'.sc + 4 + nN p'.sc ≤ g.stride := hfit
  have hQ : cnt * (sizeClassUnits p.sc * 16) = 16 * (sizeClassUnits p.sc * cnt) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hcf : 4 + 16 * nOff U g w p'.sc + 12 + cnt * (sizeClassUnits p.sc * 16) ≤ g.stride := by
    rw [hQ]; unfold nN at hfit'; rw [kreq] at hreq; omega
  have hUc : 1 ≤ sizeClassUnits p.sc := (Q812C.units_le p.sc hsc48).1
  have hQ2 : 2 ≤ sizeClassUnits p.sc * cnt := by
    have := Nat.mul_le_mul hUc k3; omega
  have ho16 : 4 + 16 * nOff U g w p'.sc + 16 ≤ g.stride := by rw [hQ] at hcf; omega
  have hrw' : ∀ c', c' ≤ g.stride → IsRw (U b).mem (tA g.groupAddr g.stride w.idx c') :=
    fun c' hc' => slotZ_rw X R.1 hc'
  have hus : U64At (U b).mem (uAd p.sc) (w.st.usageByClass.getD p.sc 0#64) :=
    R.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hact : U64At (U b).mem (aAd p.sc) (activeHeadMeta w.st p.sc) := R.2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc48
  have hUrw : Q772.RwN (U b).mem (uAd p.sc) 8 := fun i hi => (hus i (by simp [leBytes64]; omega)).1
  have hArw : Q772.RwN (U b).mem (aAd p.sc) 8 := fun i hi => (hact i (by simp [leBytes64]; omega)).1
  have hn12 : 12 ≤ nN p'.sc := by unfold nN; omega
  have hn1 : 1 ≤ nN p'.sc := by omega
  have F := X.F
  have hZ : g.stride < 2 ^ 64 := by have := F.bound; have := X.reg_lt; omega
  have htop := slot_top X (Nat.le_refl g.stride)
  have hniB := (X.hsep.1 _ (Or.inl htop)).2.2.2
  have hmf : mA' ∈ p'.fl := by rw [hmA]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hMB : ∀ j, j < 40 → mA' + BitVec.ofNat 64 j ≠ tA g.groupAddr g.stride w.idx g.stride := by
    intro j hj he
    have h3 := X.hsep.2.2.1 _ htop
    rw [← he] at h3
    rcases X.hsep.2.2.2.2.2.1 _ (meta_byte X hfl hmf hj).1 with h4 | h4
    · exact h3.1 h4
    · exact h3.2 h4
  have hUB : ∀ j, j < 8 → uAd p.sc + BitVec.ofNat 64 j ≠ tA g.groupAddr g.stride w.idx g.stride :=
    fun j hj he => hniB (he ▸ heapStatic_image (hs_uAd p.sc j hsc48 hj))
  have hAB : ∀ j, j < 8 → aAd p.sc + BitVec.ofNat 64 j ≠ tA g.groupAddr g.stride w.idx g.stride :=
    fun j hj he => hniB (he ▸ heapStatic_image (hs_aAd p.sc j hsc48 hj))
  have hgr := R.1.2.2.2.1
  have P : ∀ h ∈ w.st.groups, GParts (U b).mem h := fun h hh =>
    gparts_cl (hgr _ (List.mem_map_of_mem hh))
  have hlen := F.len
  have hix := X.hidx
  have h0 : (U b).mem.read8 (tA g.groupAddr g.stride w.idx g.stride) = 0#8 := by
    have := bnd_zero X.hsi P (g.nestingDepth + 1) g X.hg (Nat.lt_succ_self _) (w.idx + 1) (by omega)
      (by omega)
    unfold tA
    rw [ga_eq g.groupAddr (show 12 + w.idx * g.stride + g.stride = 12 + (w.idx + 1) * g.stride by
      rw [Nat.add_mul, Nat.one_mul]; omega)]
    exact this
  refine ⟨?_, h0⟩
  exact zero_fine hZ (n := nN p'.sc) (off := nOff U g w p'.sc) (o := 4 + 16 * nOff U g w p'.sc)
    (cnt := cnt) (S := sizeClassUnits p.sc * 16) hrw' (hMrw b) hUrw hArw hMB hUB hAB hfit' hn1 (by omega) hcf ho16 FM
    (nHb U g w p'.sc) (w.st.usageByClass.getD p.sc 0#64) (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 (cnt - 1))
    (BitVec.ofNat 64 (cnt - 1))
    ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read8 (nP U g w p'.sc + 8#64))
    ((nML U g w p'.sc mA' FM (sizeClassUnits p.sc * 16) cnt b).read16 (mA' + 0x20#64)) h0

end

theorem nestFin16_of {env : HeapEnv} (hF : NestFin17 env) : NestFin16 env := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0 ho habi b
  obtain ⟨z1, z2⟩ := zero_fineF c N hni h2 h4 cnt hc h20 hgp e7 FM b
  refine ⟨?_, hF p s c p' T N hni w U h1 h2 h3 h4 hx hr cnt hc h20 g hgp mA e7 h19 FM hFM T' hm h0 ho habi b⟩
  rw [hm b, z1, z2]

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC32
/-!
# q812 `alloc_slot` (Brief T, integration): the memory residual `GrpMMem3`

`MF3` at `mmap`'s entry on every mapped-group path: the `mmap` frame window and the 0x60-byte frame
are stack bytes below the entry `sp` (read-write at entry, kept by `alloc_group`'s writes and by
alloc_meta as `others`); the length is a positive multiple of 4096 of at most 264 pages
(`glen_len`); the gap from alloc_meta's address-space room (`inner_va`, depth 0) and the physical
budget (`inner_phys`, depth 0); alloc_meta's `meta` is a carved slot of a `meta_area` page of its
output state (`FlightOk`), read-write (`MetaAreaRep`), off the image and off `others` (`MSep`).
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS.VM

open Q812L2

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem win_stk {p : MArgs} {s : Bool → State} (c : SC env p s) (b : Bool) {a : BitVec 64}
    (h : Win (aB (s false).sp) 0x40 a) : stackBelow p.stackLo (s b).sp a := by
  have h1 := (c.stk false).1; unfold allocSlotStack at h1
  have h2 := c.aBn
  unfold Win at h; unfold stackBelow; rw [c.sp b]; omega

/-- A stack byte below the entry `sp`: read-write at alloc_meta's return, off the image, `others`. -/
theorem frame_rwU {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) (b : Bool) {a : BitVec 64}
    (h : stackBelow p.stackLo (s b).sp a) : IsRw (U b).mem a ∧ ¬ InImage a ∧ env.others a := by
  obtain ⟨c, HW, M, T, G, hT, -, P, -⟩ := H
  obtain ⟨hrw, himg⟩ := (c.stk b).2.2 a h
  have hoth : env.others a := (c.sec b).2.2 a h
  obtain ⟨wT, hwT⟩ := hT b
  have hM : IsRw (T b).mem a := by
    rw [hwT.1.mem]; exact Q772.isRw_congr ⟨(G.wr b).perm a, (G.wr b).vm a⟩ hrw
  exact ⟨Q772.isRw_congr ((P.post b).2.2.1.2.2.1 a hoth) hM, himg, hoth⟩

/-- alloc_meta's `meta`: a carved slot of a `meta_area` page of its output state. -/
theorem x0_geom {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) :
    ∃ ma ∈ w.st.metaAreas, ∃ j, j < 101 ∧
      (U false).regs.read 0 = ma.base + BitVec.ofNat 64 (24 + 40 * j) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 := by
  obtain ⟨c, HW, M, T, G, hT, -, P, -⟩ := H
  have A := (P.post false).2.2
  have hfo := A.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
  exact Q812CI.meta_geom A.2.1 ((hfo.2 _ (by simp)).1)

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC33
/-!
# q812 `alloc_slot` (Brief T, integration): the memory after the `seq` wrap

`mSqW U X sc b = mW (bMem (U b).mem X sc)`: the bounce byte, then `unmap_seq` zeroed and `seq = 1`
(the wrap's analogue of `mSq`). Its permissions are `U b`'s (`mSqW_perm`), its VM metadata too when
the context is mapped read-write (`mSqW_vm`), read-write bytes stay read-write (`isRw_mSqW`), and
bytes off the three stores keep their values (`mSqW_keep`). Used by the replayed chain
(`AllocSlot_IC34`…, namespace `Q812AS.VM.VW`).
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812AS.VM.VW

open Q812L2
open Q812CI (zz zz_wrote)

theorem zz_perm (m : Memory) (A a : BitVec 64) : ∀ n, (zz m A n).perm a = m.perm a
  | 0 => rfl
  | n + 1 => by
    show ((zz m A n).write8 (A + BitVec.ofNat 64 n) 0#8).perm a = _
    rw [Q772.perm_write8, zz_perm m A a n]

theorem zz_bytes {m : Memory} {A a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs) :
    ∀ n, (∀ i, i < bs.length → ∀ j, j < n → a + BitVec.ofNat 64 i ≠ A + BitVec.ofNat 64 j) →
      BytesAt (zz m A n) a bs
  | 0, _ => h
  | n + 1, hd => by
    show BytesAt ((zz m A n).write8 (A + BitVec.ofNat 64 n) 0#8) a bs
    exact bytesAt_w8 _ (zz_bytes h n (fun i hi j hj => hd i hi j (by omega)))
      (fun i hi => hd i hi n (by omega))

theorem mSqW_perm (U : Bool → State) (X : MallocngState) (sc : Nat) (b : Bool) (a : BitVec 64) :
    (mSqW U X sc b).perm a = (U b).mem.perm a := by
  unfold mSqW mW
  simp only [Mem.writeSized, Q772.perm_write8]
  rw [zz_perm]
  unfold bMem; split <;> simp only [Mem.writeSized, Q772.perm_write8]

theorem ctxW_rw {m : Memory} {st : MallocngState} (h : CtxRep m st) (X : MallocngState) (sc : Nat)
    {o : Nat} (ho : o < 0x3a0) : IsRw (bMem m X sc) (mallocCtxAddr + BitVec.ofNat 64 o) := by
  have q := bMem_rw m X sc (mallocCtxAddr + BitVec.ofNat 64 o) 1 (fun i hi => by
    have : i = 0 := by omega
    subst this; simpa using ctxB_rw h ho) 0 (by decide)
  simpa using q

theorem uqA_add (j : Nat) : uqA + BitVec.ofNat 64 j = mallocCtxAddr + BitVec.ofNat 64 (0x350 + j) := by
  unfold uqA; rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem mSqW_vm (U : Bool → State) (X : MallocngState) (sc : Nat) (b : Bool) (a : BitVec 64)
    {st : MallocngState} (hsc : sc < 48) (hctx : CtxRep (U b).mem st) :
    (mSqW U X sc b).vmMeta a = (U b).mem.vmMeta a := by
  have hz : ∀ j, j < 32 → IsRw (bMem (U b).mem X sc) (uqA + BitVec.ofNat 64 j) := fun j hj => by
    rw [uqA_add]; exact ctxW_rw hctx X sc (by omega)
  have W := zz_wrote (bMem (U b).mem X sc) uqA hz 32 (Nat.le_refl _)
  have hs : IsRw (zz (bMem (U b).mem X sc) uqA 32) seqAddr :=
    W.isRw (ctxW_rw hctx X sc (o := 0x390) (by omega))
  unfold mSqW mW
  simp only [Mem.writeSized]
  rw [Q772.vmMeta_write8 _ _ _ _ hs, W.vm a]
  unfold bMem
  split
  · next h =>
    have h7 : 7 ≤ sc := by unfold acct at h; simp at h; omega
    rw [Q772.vmMeta_write8 _ _ _ _ (show IsRw (U b).mem (bAddr sc) from ctxB_rw hctx (o := 0x370 + (sc - 7)) (by omega))]
  · rfl

theorem mSqW_keep {U : Bool → State} {X : MallocngState} {sc : Nat} {b : Bool} {a : BitVec 64}
    {bs : List (BitVec 8)} (h : BytesAt (U b).mem a bs)
    (hx : sc ≤ 38 → ∀ i, i < bs.length → a + BitVec.ofNat 64 i ≠ bAddr sc)
    (hy : ∀ i, i < bs.length → a + BitVec.ofNat 64 i ≠ seqAddr)
    (hz : ∀ i, i < bs.length → ∀ j, j < 32 → a + BitVec.ofNat 64 i ≠ uqA + BitVec.ofNat 64 j) :
    BytesAt (mSqW U X sc b) a bs := by
  have h1 : BytesAt (bMem (U b).mem X sc) a bs := by
    unfold bMem
    split
    · next hc =>
      have h38 : sc ≤ 38 := by unfold acct at hc; simp at hc; omega
      exact bytesAt_w8 _ h (hx h38)
    · exact h
  unfold mSqW mW
  simp only [Mem.writeSized]
  exact bytesAt_w8 _ (zz_bytes h1 32 hz) hy

/-- Bytes far from the context (`[a, a + n)` entirely below or above it) miss the three stores. -/
theorem off_ctxW {a : BitVec 64} {n sc : Nat} (hsc : sc < 48) (ha2 : a.toNat + n < 2 ^ 64)
    (hd : a.toNat + n ≤ 16847384 ∨ 16847384 + 0x398 ≤ a.toNat) :
    (sc ≤ 38 → ∀ i, i < n → a + BitVec.ofNat 64 i ≠ bAddr sc) ∧
      (∀ i, i < n → a + BitVec.ofNat 64 i ≠ seqAddr) ∧
      (∀ i, i < n → ∀ j, j < 32 → a + BitVec.ofNat 64 i ≠ uqA + BitVec.ofNat 64 j) := by
  refine ⟨fun _ i hi => ne_tn ?_, fun i hi => ne_tn ?_, fun i hi j hj => ne_tn ?_⟩
  · rw [toNat_addc _ _ (by omega), tBA sc hsc]; omega
  · rw [toNat_addc _ _ (by omega), tSq]; omega
  · rw [uqA_add, toNat_addc _ _ (by omega), toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega

end Q812AS.VM.VW
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC39
/-!
# q812 `alloc_slot` (Brief T, integration): TB's mapped obligation with `x31` (`GrpMapX`)

`VK.GrpMap` (the mapped group at `0x100c180`) carries no fact on the raw register `x31`, but the
return's `LowEq` needs `x31` equal in the two runs when the caller keeps it public: from `VK.GrpMap`
alone that is not provable. `GrpMapX` adds `v 31 = u.regs.read 31` (alloc_meta's return, as
`VK.GrpNst` has). Copies in namespace `Q812AS.VK.X` of TB's threading from the mapped obligation
(`grpK_of` .. `grpPreX_nest`, `AllocSlot_NP33`..`NP36`) with `GrpMapX` for `GrpMap` (tools/ic/gen_vkx.py);
in `grpK_of` the mapped branch passes `x31` as the nested branch does.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VK.X

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (sBc t_csel32 deb_read' bf_ok')
open Q812CF4 (sLd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : QT}

theorem grpK_of (hP : GrpMapX k env NI Q) (hQ : GrpNst k env NI Q) : GrpK k env NI Q := by
  intro p s c X HW M T G hT hN w U P V hV
  have hsc := c.sc48
  have hu := Q812C.units_le p.sc hsc
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hk := fun b => (hv b).2.1
  have h31 := fun b => (hv b).2.2
  have u24 : ∀ b, (U b).regs.read 24#5 = BitVec.ofNat 64 (sizeClassUnits p.sc * 16) := fun b => by
    obtain ⟨wT, hwT⟩ := hT b
    rw [(P.post b).2.2.1.1.2.2.2.1 24#5 (by decide) (by decide), hwT.1.regs]; exact hwT.2.2.2.2.2.1
  have hC := cntOf_le p.sc (X.usageByClass.getD p.sc 0#64).toNat hsc
  -- the common size test from `0x100c168` with count `cc`
  have common : ∀ (cc : Nat) (S : Bool → State) (r : Bool → BitVec 5 → BitVec 64),
      cc = c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat → cc ≤ 32 →
      (∀ b, SV (U b) (S b) 0x100c168#64 (aB (s false).sp) (U b).mem (r b) none (U b).os) →
      (∀ b, r b 28#5 = BitVec.ofNat 64 cc) → (∀ b, r b 20#5 = BitVec.ofNat 64 cc) →
      (∀ b, r b 1#5 = 2048#64) →
      (∀ b, r b 19#5 = (U b).regs.read 0) → (∀ b, r b 2#5 = X.usageByClass.getD p.sc 0#64) →
      (∀ b, r b 4#5 = 4096#64) →
      (∀ b (j : BitVec 5), 21 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 28#5 → r b j = (U b).regs.read j) →
      (∀ b, r b 31#5 = (U b).regs.read 31#5) →
      TR k s S (Q p s) := by
    intro cc S r hcc h32 hS r28 r20 r1 r19 r2 r4 rj r31
    have r24 : ∀ b, r b 24#5 = BitVec.ofNat 64 (sizeClassUnits p.sc * 16) := fun b => by
      rw [rj b 24#5 (by decide) (by decide) (by decide), u24 b]
    have hsz : sizeClassUnits p.sc * 16 * cc ≤ 131056 * 32 := Nat.mul_le_mul (by omega) h32
    -- mul x0, x24, x28
    refine stR hS hlt 0xb168 (.dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 24#5) (.gpr 28#5) .xzr) 0x100c16c#64
      0#5 (fun _ => BitVec.ofNat 64 (sizeClassUnits p.sc * 16 * cc)) rfl
      (fun b => by
        rw [x_mulN _ (sizeClassUnits p.sc * 16) cc (by omega) (by omega) (by omega) (by rw [(hS b).regs, r24 b])
          (by rw [(hS b).regs, r28 b]), (hS b).pc]; rfl) (fun T1 hT1 => ?_)
    -- add x3, x0, #0x10
    refine stR hT1 hlt 0xb16c (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) 0x010#12 false) 0x100c170#64
      3#5 (fun _ => BitVec.ofNat 64 (sizeClassUnits p.sc * 16 * cc + 16)) rfl
      (fun b => by
        rw [x_add16 _ 3#5 0#5 (sizeClassUnits p.sc * 16 * cc) (by omega) (by rw [(hT1 b).regs]; simp [upd]) rfl rfl, (hT1 b).pc]; rfl)
      (fun T2 hT2 => ?_)
    -- cmp x3, x1
    refine stF hT2 hlt 0xb170 (.addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 1#5) .LSL 0) 0x100c174#64
      (fun _ => fsub64 (BitVec.ofNat 64 (sizeClassUnits p.sc * 16 * cc + 16)) 2048#64) rfl
      (fun b => by simp [(hT2 b).regs, (hT2 b).pc, fsub64, upd, r1 b]) (fun T3 hT3 => ?_)
    have e : (BitVec.ofNat 64 (sizeClassUnits p.sc * 16 * cc + 16)).toNat =
        sizeClassUnits p.sc * 16 * cc + 16 := by simp; omega
    have kr : ∀ b, KR3 (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat)
        (upd (upd (r b) 0#5 (BitVec.ofNat 64 (sizeClassUnits p.sc * 16 * cc))) 3#5
          (BitVec.ofNat 64 (sizeClassUnits p.sc * 16 * cc + 16))) := fun b => by
      rw [← hcc]
      refine ⟨by simp [upd, r19 b], by simp [upd, r2 b], by simp [upd, r4 b], by simp [upd, r20 b],
        by simp [upd, r28 b], by simp [upd, r1 b], by simp [upd], fun j a1 a2 a3 => ?_⟩
      have n0 : j ≠ 0#5 := fun e => by subst e; simp at a1
      have n3 : j ≠ 3#5 := fun e => by subst e; simp at a1
      simp [upd, n0, n3, rj b j a1 a2 a3]
    by_cases hle : sizeClassUnits p.sc * 16 * cc + 16 ≤ 2048
    · refine sBc hT3 hlt 0xb174 .LS 0x314#64 0x100c488#64 rfl
        (by rw [Q812CF4.c_ls64, e, decide_eq_true (by simpa using hle)]; rfl) (fun T4 hT4 => ?_)
      exact hQ p s c X HW M T G hT hN w U P (by rw [← hcc]; exact hle) T4
        (fun b => ⟨_, (hT4 b).weak, kr b, by rw [← hcc]; simp [upd], by simp [upd, r31 b]⟩)
    · refine sBc hT3 hlt 0xb174 .LS 0x314#64 0x100c178#64 rfl
        (by rw [Q812CF4.c_ls64, e, decide_eq_false (by simpa using hle)]; rfl) (fun T4 hT4 => ?_)
      -- lsl w6, w20, #2
      refine stR (fun b => (hT4 b).weak) hlt 0xb178 (.bitfield .W32 .UBFM (.gpr 6#5) (.gpr 20#5) 30 29)
        0x100c17c#64 6#5 (fun _ => BitVec.ofNat 64 (4 * cc)) rfl
        (fun b => by
          rw [x_lslN _ 6#5 20#5 cc (by omega) (by rw [(hT4 b).regs]; simp [upd, r20 b]) rfl rfl,
            (hT4 b).pc]; rfl) (fun T5 hT5 => ?_)
      -- sxtw x6, w6
      refine stR hT5 hlt 0xb17c (.bitfield .W64 .SBFM (.gpr 6#5) (.gpr 6#5) 0 31) 0x100c180#64 6#5
        (fun _ => BitVec.ofNat 64 (4 * cc)) rfl
        (fun b => by
          rw [x_sxtwN _ 6#5 6#5 (4 * cc) (by omega) (by rw [(hT5 b).regs]; simp [upd]) rfl rfl,
            (hT5 b).pc]; rfl) (fun T6 hT6 => ?_)
      refine hP p s c X HW M T G hT hN w U P (by rw [← hcc]; omega) T6
        (fun b => ⟨_, hT6 b, ?_, by rw [← hcc]; simp [upd], by simp [upd, r31 b]⟩)
      have K := kr b
      obtain ⟨k19, k2, k4, k20, k28, k1, k0, kj⟩ := K
      refine ⟨by simp [upd] at k19 ⊢; exact k19, by simp [upd] at k2 ⊢; exact k2,
        by simp [upd] at k4 ⊢; exact k4, by simp [upd] at k20 ⊢; exact k20,
        by simp [upd] at k28 ⊢; exact k28, by simp [upd] at k1 ⊢; exact k1,
        by simp [upd] at k0 ⊢; exact k0, fun j a1 a2 a3 => ?_⟩
      have n6 : j ≠ 6#5 := fun e => by subst e; simp at a1
      have := kj j a1 a2 a3
      simp [upd, n6] at this ⊢; exact this
  -- sxtw x28, w20
  have v20 := fun b => (hk b).2.2.2.1
  refine stR (fun b => (hv b).1) hlt 0xb158 (.bitfield .W64 .SBFM (.gpr 28#5) (.gpr 20#5) 0 31)
    0x100c15c#64 28#5 (fun _ => BitVec.ofNat 64 (cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat)) rfl
    (fun b => by
      rw [x_sxtwN _ 28#5 20#5 (cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat) (by omega) (by rw [((hv b).1).regs, v20 b]) rfl rfl, ((hv b).1).pc]; rfl)
    (fun T1 hT1 => ?_)
  -- cmp w20, #1
  refine stF hT1 hlt 0xb15c (.addSubImm .W32 .SUBS .xzr (.gpr 20#5) 0x001#12 false) 0x100c160#64
    (fun _ => fsub32 (BitVec.ofNat 64 (cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat))
      (BitVec.setWidth 64 0x001#12)) rfl
    (fun b => by simp [(hT1 b).regs, (hT1 b).pc, fsub32, upd, v20 b]) (fun T2 hT2 => ?_)
  -- lsr x1, x4, #1
  refine stR hT2 hlt 0xb160 (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 4#5) 1 63) 0x100c164#64 1#5
    (fun _ => 2048#64) rfl
    (fun b => by rw [x_lsr4 _ (by rw [(hT2 b).regs]; simp [upd, (hk b).2.2.1]), (hT2 b).pc]; rfl)
    (fun T3 hT3 => ?_)
  have hz : ConditionHolds .EQ (fsub32 (BitVec.ofNat 64 (cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat))
      (BitVec.setWidth 64 0x001#12)) = decide (cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat = 1) := by
    have e1 : (BitVec.ofNat 64 (cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat)).toNat =
        cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp only [ConditionHolds]
    rw [Q812C.fsub32_z _ _ (by rw [e1]; omega) (by decide), e1]
    rfl
  have rj0 : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 28#5 → v b j = (U b).regs.read j :=
    fun b j a1 a2 _ => (hk b).2.2.2.2 j a1 a2
  by_cases h1 : cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat = 1
  · refine sBc hT3 hlt 0xb164 .EQ 0x70#64 0x100c1d4#64 rfl
      (by rw [hz, decide_eq_true h1]; rfl) (fun T4 hT4 => ?_)
    -- add x0, x24, #0x10
    refine stR (fun b => (hT4 b).weak) hlt 0xb1d4 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 24#5) 0x010#12 false)
      0x100c1d8#64 0#5 (fun _ => BitVec.ofNat 64 (sizeClassUnits p.sc * 16 + 16)) rfl
      (fun b => by
        rw [x_add16 _ 0#5 24#5 (sizeClassUnits p.sc * 16) (by omega)
          (by rw [(hT4 b).regs]; simp [upd, rj0 b 24#5 (by decide) (by decide) (by decide), u24 b]) rfl rfl,
          (hT4 b).pc]; rfl) (fun T5 hT5 => ?_)
    -- cmp x0, x1
    refine stF hT5 hlt 0xb1d8 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 1#5) .LSL 0) 0x100c1dc#64
      (fun _ => fsub64 (BitVec.ofNat 64 (sizeClassUnits p.sc * 16 + 16)) 2048#64) rfl
      (fun b => by simp [(hT5 b).regs, (hT5 b).pc, fsub64, upd]) (fun T6 hT6 => ?_)
    have e : (BitVec.ofNat 64 (sizeClassUnits p.sc * 16 + 16)).toNat = sizeClassUnits p.sc * 16 + 16 := by
      simp; omega
    by_cases hb : 2048 < sizeClassUnits p.sc * 16 + 16
    · refine sBc hT6 hlt 0xb1dc .HI 0x10#64 0x100c1ec#64 rfl
        (by rw [c_hi64', e, decide_eq_true (by simpa using hb)]; rfl) (fun T7 hT7 => ?_)
      have hc2 : c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat = 1 := by
        unfold c2; rw [if_neg (by omega), h1]
      -- mov x0, x24
      refine stR (fun b => (hT7 b).weak) hlt 0xb1ec (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 24#5) .LSL 0)
        0x100c1f0#64 0#5 (fun _ => BitVec.ofNat 64 (sizeClassUnits p.sc * 16)) rfl
        (fun b => by
          rw [Q812W2.x_movx _ _ _ rfl rfl, (hT7 b).regs, (hT7 b).pc]
          simp [upd, rj0 b 24#5 (by decide) (by decide) (by decide), u24 b]) (fun T8 hT8 => ?_)
      -- mov x6, #4
      refine stR hT8 hlt 0xb1f0 (.moveWide .W64 .MOVZ (.gpr 6#5) 0x0004#16 0) 0x100c1f4#64 6#5
        (fun _ => 4#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT8 b).pc]; rfl) (fun T9 hT9 => ?_)
      -- b 0x100c180
      refine stJ hT9 hlt 0xb1f4 (.b 0xffffffffffffff8c#64) 0x100c180#64 rfl
        (fun b => by rw [Q812NF.k_x_b, (hT9 b).pc]; rfl) (fun T10 hT10 => ?_)
      refine hP p s c X HW M T G hT hN w U P (by rw [hc2]; omega) T10
        (fun b => ⟨_, hT10 b, ?_, by rw [hc2]; simp [upd], by simp [upd, h31 b]⟩)
      rw [hc2]
      refine ⟨by simp [upd, (hk b).1], by simp [upd, (hk b).2.1], by simp [upd, (hk b).2.2.1],
        by have h1' := h1; simp at h1'; simp [upd, v20 b, h1'],
        by have h1' := h1; simp at h1'; simp [upd, h1'], by simp [upd], by simp [upd], fun j a1 a2 a3 => ?_⟩
      have n0 : j ≠ 0#5 := fun e => by subst e; simp at a1
      have n1 : j ≠ 1#5 := fun e => by subst e; simp at a1
      have n6 : j ≠ 6#5 := fun e => by subst e; simp at a1
      simp [upd, n0, n1, n6, a3, rj0 b j a1 a2 a3]
    · refine sBc hT6 hlt 0xb1dc .HI 0x10#64 0x100c1e0#64 rfl
        (by rw [c_hi64', e, decide_eq_false (by simpa using hb)]; rfl) (fun T7 hT7 => ?_)
      have hc2 : c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat = 2 := by
        unfold c2; rw [if_pos ⟨h1, by omega⟩]
      -- mov x28, #2
      refine stR (fun b => (hT7 b).weak) hlt 0xb1e0 (.moveWide .W64 .MOVZ (.gpr 28#5) 0x0002#16 0)
        0x100c1e4#64 28#5 (fun _ => 2#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT7 b).pc]; rfl)
        (fun T8 hT8 => ?_)
      -- mov w20, w28
      refine stR hT8 hlt 0xb1e4 (.logicalShift .W32 .ORR (.gpr 20#5) .xzr (.gpr 28#5) .LSL 0)
        0x100c1e8#64 20#5 (fun _ => 2#64) rfl
        (fun b => by rw [x_movw _ _ _ rfl rfl, (hT8 b).regs, (hT8 b).pc]; simp [upd]) (fun T9 hT9 => ?_)
      -- b 0x100c168
      refine stJ hT9 hlt 0xb1e8 (.b 0xffffffffffffff80#64) 0x100c168#64 rfl
        (fun b => by rw [Q812NF.k_x_b, (hT9 b).pc]; rfl) (fun T10 hT10 => ?_)
      refine common 2 T10 _ hc2.symm (by decide) hT10 (fun b => by simp [upd]) (fun b => by simp [upd])
        (fun b => by simp [upd]) (fun b => by simp [upd, (hk b).1]) (fun b => by simp [upd, (hk b).2.1])
        (fun b => by simp [upd, (hk b).2.2.1]) (fun b j a1 a2 a3 => ?_) (fun b => by simp [upd, h31 b])
      have n0 : j ≠ 0#5 := fun e => by subst e; simp at a1
      have n1 : j ≠ 1#5 := fun e => by subst e; simp at a1
      have n20 : j ≠ 20#5 := fun e => by subst e; simp at a1
      simp [upd, n0, n1, n20, a3, rj0 b j a1 a2 a3]
  · refine sBc hT3 hlt 0xb164 .EQ 0x70#64 0x100c168#64 rfl
      (by rw [hz, decide_eq_false h1]; rfl) (fun T4 hT4 => ?_)
    have hc2 : c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat = cntOf p.sc (X.usageByClass.getD p.sc 0#64).toNat := by
      unfold c2; rw [if_neg (fun h => h1 h.1)]
    refine common _ T4 _ hc2.symm hC (fun b => (hT4 b).weak) (fun b => by simp [upd])
      (fun b => by simp [upd, v20 b]) (fun b => by simp [upd]) (fun b => by simp [upd, (hk b).1])
      (fun b => by simp [upd, (hk b).2.1]) (fun b => by simp [upd, (hk b).2.2.1]) (fun b j a1 a2 a3 => ?_)
      (fun b => by simp [upd, h31 b])
    have n1 : j ≠ 1#5 := fun e => by subst e; simp at a1
    simp [upd, n1, a3, rj0 b j a1 a2 a3]


/-- `GrpPre` from the mapped and nested obligations. -/
theorem grpPre_of_MN (hk : Arm64Ct.KernelOk k) (hP : GrpMapX k env NI Q) (hQ : GrpNst k env NI Q) :
    GrpPre k env NI Q :=
  grpPre_of_K hk (grpK_of hP hQ)


/-- `GrpPre` from the mapped obligation and the obligation at the nested `bl`. -/
theorem grpPre_of_MC {k : State → State} {env : HeapEnv} {NI : NIT} {Q : QT} (hk : Arm64Ct.KernelOk k)
    (hP : GrpMapX k env NI Q) (hC : GrpNC k env NI Q) : GrpPre k env NI Q :=
  grpPre_of_MN hk hP (grpNst_of hC)



/-- `GrpPre` from the mapped obligation and the obligation at the inner entry. -/
theorem grpPre_of_MI (hk : Arm64Ct.KernelOk k) (hP : GrpMapX k env NI Q) (hI : GrpIn k env NI Q) :
    GrpPre k env NI Q :=
  grpPre_of_MC hk hP (grpNC_of hI)



/-- `GrpPre` from the mapped obligation and the inner parameter's choice. -/
theorem grpPre_of_MCh (hk : Arm64Ct.KernelOk k) (hP : GrpMapX k env NI Q) (hC : V4.K.GrpChoose env NI) :
    GrpPre k env NI Q :=
  grpPre_of_MI hk hP (grpIn_of hC)


/-- `GrpPre` from the mapped obligation and `V4.K.GrpChoose2`. -/
theorem grpPre_of_MCh2 {k : State → State} (hk : Arm64Ct.KernelOk k) (hP : GrpMapX k env NI Q)
    (hC : V4.K.GrpChoose2 env NI) : GrpPre k env NI Q :=
  grpPre_of_MCh hk hP (V4.K.grpChoose_of hC)


/-- `GrpPre` from the mapped obligation and `V4.K.GrpChoose3`. -/
theorem grpPre_of_MCh3 {k : State → State} (hk : Arm64Ct.KernelOk k) (hP : GrpMapX k env NI Q)
    (hC : V4.K.GrpChoose3 env NI) : GrpPre k env NI Q :=
  grpPre_of_MCh2 hk hP (V4.K.grpChoose2_of hC)


/-- `GrpPre` from the mapped obligation and `V4.K.GrpChoose4`. -/
theorem grpPre_of_MCh4 {k : State → State} (hk : Arm64Ct.KernelOk k) (hP : GrpMapX k env NI Q)
    (hC : V4.K.GrpChoose4 env NI) : GrpPre k env NI Q :=
  grpPre_of_MCh3 hk hP (V4.K.grpChoose3_of hC)


/-- `GrpPre` from the mapped obligation and `V4.K.GrpChoose5`. -/
theorem grpPre_of_MCh5 {k : State → State} (hk : Arm64Ct.KernelOk k) (hP : GrpMapX k env NI Q)
    (hC : V4.K.GrpChoose5 env NI) : GrpPre k env NI Q :=
  grpPre_of_MCh4 hk hP (V4.K.grpChoose4_of hC)


/-- `GrpPre` from the mapped obligation and `V4.K.GrpChoose6`. -/
theorem grpPre_of_MCh6 {k : State → State} (hk : Arm64Ct.KernelOk k) (hP : GrpMapX k env NI Q)
    (hC : V4.K.GrpChoose6 env NI) : GrpPre k env NI Q :=
  grpPre_of_MCh5 hk hP (V4.K.grpChoose5_of hC)


/-- `GrpPre` from the mapped obligation and `V4.K.GrpChoose7`. -/
theorem grpPre_of_MCh7 {k : State → State} (hk : Arm64Ct.KernelOk k) (hP : GrpMapX k env NI Q)
    (hC : V4.K.GrpChoose7 env NI) : GrpPre k env NI Q :=
  grpPre_of_MCh6 hk hP (V4.K.grpChoose6_of hC)


/-- `GrpPre` with the outer data `NIv`, from the mapped obligation alone. -/
theorem grpPre_nest (hk : Arm64Ct.KernelOk k) (hP : GrpMapX k env V4.K.NIvK Q) : GrpPre k env V4.K.NIvK Q :=
  grpPre_of_MCh7 hk hP V4.K.grpChoose7_vK


/-- The strengthened contract's `alloc_group` obligation from the mapped one. -/
theorem grpPreX_nest {k : State → State} {env : HeapEnv} (hk : Arm64Ct.KernelOk k)
    (hP : GrpMapX k env V4.K.NIvK (QSX env)) : GrpPreX k env V4.K.NIvK :=
  grpPre_nest hk hP


end

end Q812AS.VK.X
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC49
/-!
# q812 `alloc_slot` (Brief T, integration): the published type from the two return residuals (with `x31`)

`VX.W.grpMSW_of hk hRtW : VX.GrpMSW`: the composition of the wrapped `x31` chain (`AllocSlot_IC45`..`IC48`)
with `VX.W.mmem3`. **`allocSlot_dev25`**: `ChachaPolyCt.ml2_allocSlotOk_v2`'s type from `VM.VX.GrpMRet` and
`VM.VX.W.GrpMRet` (stop `QSX`, outer data `NIvK`) through `VK.X.grpPreX_nest` (the mapped obligation
with `x31`, `AllocSlot_IC39`), `fastKX`, `avKX` and TB's nested chain (`nestFin18_of`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

namespace Q812AS

/-- The published type from the two return residuals with `x31` (no wrap / wrap). -/
theorem allocSlot_dev25
    (hRt : ∀ k, Arm64Ct.KernelOk k → ∀ env, VM.VX.GrpMRet k env V4.K.NIvK (QSX env))
    (hRtW : ∀ k, Arm64Ct.KernelOk k → ∀ env, VM.VX.W.GrpMRet k env V4.K.NIvK (QSX env)) :
    ASGoal :=
  allocSlot_ofX V4.K.NIvK (fun _ _ _ => fastKX) (fun _ _ _ => avKX_q851l)
    (fun k hk env => VK.X.grpPreX_nest hk
      (VM.VX.grpMapX_of_q851l hk (hRt k hk env) (VM.VX.W.grpMSW_of_q851l hk (hRtW k hk env))))
    (fun k hk env => nestPostX_of_q851l (nestBridge_of_q851l (nestBridgeK_of (nestFin_of (nestFin2_of (nestFin3_of_u
      (nestFin12_of (nestFin13_of (nestFin14_of (nestFin15_of (nestFin16_of (nestFin17_of_q851l nestFin18_of_q851l))))))))))))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC50
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped group's return reduced to its final memory

`GrpMRet` (both variants, `VX` over `mSq` and `VX.W` over the wrap's `mSqW`) at `alloc_slot`'s return
after the mapped group: the stop, the restored registers (the outer frame survives `mq`, the `mmap`
wrapper's window, `mapZero` and `mGF`'s stores: `frameFin`, then `restore`), the return address and
`sp`, `tpidr_el0`, `v8`–`v15`, `fpsr`, `exclFails`, `x31` (alloc_meta's `LowEq`), the `os` fields
(`execMmapAt` only moves `physMemAvail`) and `AbiReturn` are discharged here (`retCore`). What is
left, **`GrpMFin`**, is about the final memory `mGF ..` only (`FinOut`, as `NestFin` for the nested
path): the claim `w'` (`idx = 0`), `Ext`, `RegNew`, the image and low-equivalence facts of `finalSU`,
and `SPost`'s memory clauses. **`grpMRet_of`**, **`grpMRetW_of`**, and in `Q812AS`
**`allocSlot_dev26 hF`**: the published type from `GrpMFin` alone.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa)

/-- A store of at most 8 bytes at `ea` misses a byte `a` off `[ea, ea + 8)`. -/
theorem rdW (m : Memory) (sz : MemWidth) (ea v : BitVec 64) {a : BitVec 64}
    (h : ea.toNat + 8 < 2 ^ 64 ∧ (a.toNat < ea.toNat ∨ ea.toNat + 8 ≤ a.toNat)) :
    (m.writeSized sz ea v).read8 a = m.read8 a := by
  obtain ⟨he, hd⟩ := h
  have hne : ∀ i, i < 8 → a ≠ ea + BitVec.ofNat 64 i := fun i hi e => by
    have := congrArg BitVec.toNat e; rw [toNat_addc _ _ (by omega)] at this; omega
  have h0 : a ≠ ea := fun e => by subst e; omega
  cases sz <;> simp only [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64, Q772.read8_write8,
    hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hne 4 (by decide),
    hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), h0, if_false]

theorem rdW64 (m : Memory) (ea v : BitVec 64) {a : BitVec 64}
    (h : ea.toNat + 8 < 2 ^ 64 ∧ (a.toNat < ea.toNat ∨ ea.toNat + 8 ≤ a.toNat)) :
    (m.write64 ea v).read8 a = m.read8 a :=
  rdW m .X64 ea v h

/-- A byte off the new `meta` (40 bytes), off the group header at `x`, and off `ctx` keeps its
value through `mGF`'s stores. -/
theorem kGF (m : Memory) (mA x len : BitVec 64) (cn : BitVec 32) (sc c sz : Nat) (u : BitVec 64)
    (hb : BitVec 8) {a : BitVec 64} (hsc : sc < 48) (hA : mA.toNat + 64 < 2 ^ 64)
    (hmA : a.toNat < mA.toNat ∨ mA.toNat + 40 ≤ a.toNat) (hX : x.toNat + 16 < 2 ^ 64)
    (hxa : a.toNat < x.toNat ∨ x.toNat + 16 ≤ a.toNat)
    (hC : a.toNat < 16847384 ∨ 16847384 + 0x398 ≤ a.toNat) :
    (mGF m mA x len cn sc c sz u hb).read8 a = m.read8 a := by
  have t : ∀ o, o ≤ 0x20 → (mA + BitVec.ofNat 64 o).toNat = mA.toNat + o :=
    fun o ho => toNat_addc _ _ (by omega)
  have tx : (x + 8#64).toNat = x.toNat + 8 := toNat_addc _ _ (by omega)
  have tU := tUAd sc hsc
  have tA := tAAd sc hsc
  have tC := tC0c
  unfold mGF mC mB mB6 mA2
  rw [rdW _ _ _ _ ⟨by rw [tA]; omega, by rw [tA]; omega⟩,
    rdW64 _ _ _ ⟨by rw [t 8 (by omega)]; omega, by rw [t 8 (by omega)]; omega⟩,
    rdW64 _ _ _ ⟨by omega, by omega⟩,
    rdW _ _ _ _ ⟨by rw [t 0x20 (by omega)]; omega, by rw [t 0x20 (by omega)]; omega⟩,
    rdW _ _ _ _ ⟨by rw [t 0x18 (by omega)]; omega, by rw [t 0x18 (by omega)]; omega⟩,
    rdW _ _ _ _ ⟨by rw [tx]; omega, by rw [tx]; omega⟩,
    rdW _ _ _ _ ⟨by omega, by omega⟩,
    rdW _ _ _ _ ⟨by rw [t 0x1c (by omega)]; omega, by rw [t 0x1c (by omega)]; omega⟩,
    rdW _ _ _ _ ⟨by rw [t 0x10 (by omega)]; omega, by rw [t 0x10 (by omega)]; omega⟩,
    rdW _ _ _ _ ⟨by rw [t 0x18 (by omega)]; omega, by rw [t 0x18 (by omega)]; omega⟩,
    rdW _ _ _ _ ⟨by rw [tU]; omega, by rw [tU]; omega⟩,
    rdW _ _ _ _ ⟨by rw [tC]; omega, by rw [tC]; omega⟩,
    rdW _ _ _ _ ⟨by rw [t 0x20 (by omega)]; omega, by rw [t 0x20 (by omega)]; omega⟩]

theorem bs1 {m : Memory} {a : BitVec 64} (h : IsRw m a) : BytesAt m a [m.read8 a] := fun i hi => by
  have : i = 0 := by simp at hi; omega
  subst this; simpa using h

theorem of_bs1 {m : Memory} {a : BitVec 64} {r : BitVec 8} (h : BytesAt m a [r]) :
    IsRw m a ∧ m.read8 a = r := by
  simpa using h 0 (by simp)

theorem mq_sq (U : Bool → State) (X : MallocngState) {sc : Nat} (hsc : sc < 48) : MQ U (mSq U X sc) :=
  fun b a hrw ha hC => of_bs1 (mSq_keep (bs1 hrw)
    (fun _ i hi => ne_tn (by
      simp only [List.length_singleton] at hi
      rw [toNat_addc _ _ (by omega), tBA sc hsc]; omega))
    (fun i hi => ne_tn (by
      simp only [List.length_singleton] at hi
      rw [toNat_addc _ _ (by omega), tSq]; omega)))

theorem mq_sqW (U : Bool → State) (X : MallocngState) {sc : Nat} (hsc : sc < 48) :
    MQ U (VW.mSqW U X sc) := fun b a hrw ha hC => by
  obtain ⟨d1, d2, d3⟩ := VW.off_ctxW (a := a) (n := 1) hsc ha (by omega)
  exact of_bs1 (VW.mSqW_keep (bs1 hrw) (fun h i hi => d1 h i (by simpa using hi))
    (fun i hi => d2 i (by simpa using hi)) (fun i hi j hj => d3 i (by simpa using hi) j hj))

theorem fr_rd {m m' : Memory} {u : State} {B : BitVec 64} (hK : ∀ a, FA B a → m'.read8 a = m.read8 a)
    (h1 : FR m u B) (h2 : FR2 m u B) : FR m' u B ∧ FR2 m' u B := by
  have e : ∀ i, i < 12 → m'.read64 (fa B i) = m.read64 (fa B i) :=
    fun i hi => rd64c fun j hj => hK _ (fa_inSetA _ i hi j hj)
  obtain ⟨f0, f1, f4, f5, f6, f7, f8, f9⟩ := h1
  obtain ⟨g2, g3, g10, g11⟩ := h2
  exact ⟨⟨(e 0 (by decide)).trans f0, (e 1 (by decide)).trans f1, (e 4 (by decide)).trans f4,
    (e 5 (by decide)).trans f5, (e 6 (by decide)).trans f6, (e 7 (by decide)).trans f7,
    (e 8 (by decide)).trans f8, (e 9 (by decide)).trans f9⟩,
    ⟨(e 2 (by decide)).trans g2, (e 3 (by decide)).trans g3, (e 10 (by decide)).trans g10,
      (e 11 (by decide)).trans g11⟩⟩

/-- `mmap` (read-write, within budget) only moves `physMemAvail`. -/
theorem mmapOs (u : State) (base : BitVec 64) (size : Nat) (h : size ≤ u.os.physMemAvail) :
    (execMmapAt u base size MMAP_PROT_RW).os = { u.os with physMemAvail := u.os.physMemAvail - size } := by
  unfold execMmapAt
  have h1 : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
  have h2 : decide (size ≤ u.physMemAvail + 0) = true := decide_eq_true (by show size ≤ u.os.physMemAvail + 0; omega)
  simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem aB_le {p : MArgs} {s : Bool → State} (c : SC env p s) {a : BitVec 64} (h : FA (aB (s false).sp) a) :
    (aB (s false).sp).toNat ≤ a.toNat ∧ a.toNat < (aB (s false).sp).toNat + 0x60 := by
  obtain ⟨c', hc', e⟩ := h
  rw [e, toNat_add_ofNat _ _ (by rw [c.aBn]; have := c.sp96; have := (s false).sp.isLt; omega)]
  omega

/-- The outer frame at alloc_meta's return (alloc_meta keeps the frame: `others`, off the image). -/
theorem frameU {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) (b : Bool) :
    FR (U b).mem (s b) (aB (s false).sp) ∧ FR2 (U b).mem (s b) (aB (s false).sp) := by
  obtain ⟨c, HW, M0, T0, G, hT0, -, P, -⟩ := H
  refine fr_rd (fun a hFA => ?_) (G.toGS.fr b) (G.toGS.fr2 b)
  have hoth := c.faOth b hFA
  have hB := (aB_le c hFA).1
  have r0 : IsRw (M0 b) a := (G.toGS.wr b).isRw (c.faRw b hFA)
  obtain ⟨v0, hv0, -⟩ := hT0 b
  have hT0m : (T0 b).mem = M0 b := hv0.mem
  have r1 : IsRw (T0 b).mem a := by rw [hT0m]; exact r0
  have hsepX : MSep env X p.rs := (G.toGS.body b).2.1
  have k1 := ((P.post b).2.2.1.2.1 a (not_mfp hsepX hoth.1 hoth.2 r1 (by rw [hv0.sp]; exact hB))).2.2
  rw [k1, hT0m]

/-- The outer frame on the mapped group's final memory. -/
theorem frameFin {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) {mq : Bool → Memory} (hmq : MQ U mq)
    (hA : ((U false).regs.read 0).toNat + 64 < 2 ^ 64) {len : BitVec 64} {Y : Bool → State}
    {M : Bool → Memory} {x : BitVec 64}
    (W1 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mq b) (Y b).mem)
    (hY : ∀ b, ValidMmapAddr (Y b).mem x (pageAlignUp len.toNat))
    (W2 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b))
    (cn : Bool → BitVec 32) (c : Nat) (u : Bool → BitVec 64) (b : Bool) :
    FR (mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8)
        (s b) (aB (s false).sp) ∧
      FR2 (mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8)
        (s b) (aB (s false).sp) := by
  have hc := H.1
  have hsc := hc.sc48
  have FU := frameU H b
  have hFr : ∀ a, stackBelow p.stackLo (s b).sp a → IsRw (U b).mem a ∧ ¬ InImage a ∧ env.others a :=
    fun a h => Q812AS.VM.frame_rwU H b h
  obtain ⟨ma, hma, j, hj, e0, hb0, hb48⟩ := Q812AS.VM.x0_geom H
  have hx0 : ((U false).regs.read 0).toNat = ma.base.toNat + (24 + 40 * j) := by
    rw [e0, Q812Fr2.toNat_add_ofNat _ _ (by omega)]
  obtain ⟨-, HW, M0, T0, G, hT0, -, P, -⟩ := H
  have hsep := (P.post false).2.2.2.2.2.1.2.1
  have hreg : ∀ a, ma.base.toNat ≤ a.toNat → a.toNat < ma.base.toNat + 4096 → ¬ env.others a := fun a h1 h2 =>
    (hsep.1 a (Or.inr (Or.inl ⟨ma, hma, h1, h2⟩))).2.2.1
  refine fr_rd (fun a hFA => ?_) FU.1 FU.2
  obtain ⟨hB, hB2⟩ := aB_le hc hFA
  have hBf : (aB (s false).sp).toNat + 0x60 < 2 ^ 64 := by
    rw [hc.aBn]; have := hc.sp96; have := (s false).sp.isLt; omega
  obtain ⟨hrw, himg, hoth⟩ := hFr a (hc.faStk b hFA)
  have hC : a.toNat < 16847384 ∨ 16847384 + 0x398 ≤ a.toNat := by
    simp only [InImage, InRange, BitVec.toNat_ofNat] at himg; omega
  have hmA : a.toNat < ((U false).regs.read 0).toNat ∨ ((U false).regs.read 0).toNat + 40 ≤ a.toNat := by
    by_cases h1 : ((U false).regs.read 0).toNat ≤ a.toNat
    · by_cases h2 : a.toNat < ((U false).regs.read 0).toNat + 40
      · exact absurd hoth (hreg a (by omega) (by omega))
      · omega
    · omega
  obtain ⟨hq1, hq2⟩ := hmq b a hrw (by omega) hC
  have hYrw : IsRw (Y b).mem a := (W1 b).isRw hq1
  have hv := hY b
  have hnm := mapped_not_in hv (by rw [hYrw.1]; rfl)
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hv
  unfold PAGE_SIZE at v2
  unfold USER_VA_LIMIT at v5
  have hxa : a.toNat < x.toNat ∨ x.toNat + 16 ≤ a.toNat := by
    rw [BitVec.toNat_sub] at hnm
    have := a.isLt; have := x.isLt
    by_cases h : x.toNat ≤ a.toNat
    · right
      have e : (2 ^ 64 - x.toNat + a.toNat) % 2 ^ 64 = a.toNat - x.toNat := by omega
      rw [e] at hnm; omega
    · left; omega
  have hnW : ¬ Win (aB (s false).sp) 0x40 a := fun h => by unfold Win at h; omega
  rw [kGF _ _ _ _ _ _ _ _ _ _ hsc hA hmA (by omega) hxa hC, (W2 b).rd a hnW,
    (Q812CI.mo_mapZero _ x _).rd (Q812CI.isSome_of_rw hYrw), (W1 b).rd a hnW, hq2]

/-- The `os` fields `MCallPost` keeps, from the entry to alloc_meta's return. -/
theorem grpOs {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) (b : Bool) :
    (U b).os.brkStart = (s b).os.brkStart ∧ (U b).os.fs = (s b).os.fs ∧
    (U b).os.trace = (s b).os.trace ∧ (U b).os.sigActions = (s b).os.sigActions ∧
    (U b).os.sigAltStack = (s b).os.sigAltStack ∧ (U b).os.sigMask = (s b).os.sigMask ∧
    (U b).os.sigPending = (s b).os.sigPending := by
  obtain ⟨c, HW, M0, T0, G, hT0, -, P, -⟩ := H
  obtain ⟨v0, hv0, -⟩ := hT0 b
  obtain ⟨-, -, -, q1, q2, q3, q4, q5, q6, q7⟩ := (P.post b).2.2.1
  rw [hv0.os] at q1 q2 q3 q4 q5 q6 q7
  exact ⟨q1, q2, q3, q4, q5, q6, q7⟩

set_option maxHeartbeats 1000000 in
/-- The common end of both `GrpMRet` variants: `QSX` from `FinOut`. -/
theorem retCore {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) {mq : Bool → Memory} (hmq : MQ U mq) {c : Nat} {len : BitVec 64}
    {cn : Bool → BitVec 32} {u : Bool → BitVec 64}
    (hA : ((U false).regs.read 0).toNat + 64 < 2 ^ 64)
    (hph : ∀ b, pageAlignUp len.toNat ≤ (U b).os.physMemAvail)
    (hpo : (U false).os.physMemAvail = (U true).os.physMemAvail)
    {z : Bool → BitVec 64} (hz : ∀ b, z b = (U b).regs.read 31#5)
    {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}
    (W1 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mq b) (Y b).mem) (hYos : ∀ b, (Y b).os = (U b).os)
    (hY : ∀ b, ValidMmapAddr (Y b).mem x (pageAlignUp len.toNat) ∧
      k (Y b) = execMmapAt (Y b) x (pageAlignUp len.toNat) MMAP_PROT_RW)
    (W2 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b))
    (R : FinOut env p s
      (fun b => mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8)
      (fun b => (k (Y b)).os))
    {T : Bool → State} (hT : ∀ b, ∃ r : BitVec 5 → BitVec 64,
      SV (U b) (T b) ((mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b)
          0#8).read64 (aB (s false).sp + 8#64)) (aB (s false).sp + 0x60#64)
        (mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8) r none
        (k (Y b)).os ∧
      RetR (mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8)
        (aB (s false).sp) (z b) r) :
    Q812C.TR k s T (QSX env p s) := by
  obtain ⟨w', hw0, hxw, hrn, hldM, hek, hfr, hpe, hve, hML, hrest⟩ := R
  have FF := fun b => frameFin H hmq hA W1 (fun b => (hY b).1) W2 cn c u b
  have hO := grpOs H
  have c0 := H.1
  obtain ⟨-, HW, M0, T0, G, hT0, -, P, -⟩ := H
  obtain ⟨r, hr'⟩ := Q812CI.exW hT
  have Rr : ∀ b, (mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b)
      0#8).read64 (aB (s false).sp + 8#64) = (s b).regs.read 30 ∧
      ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → r b j = (s b).regs.read j := by
    intro b
    obtain ⟨q0, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31⟩ := (hr' b).2
    exact Q812AS.restore (FF b).1 (FF b).2 ⟨q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30⟩
  have hsp : ∀ b, aB (s false).sp + 0x60#64 = (s b).sp := fun b => by
    rw [aB_add]
    cases b
    · rfl
    · exact c0.low.2.2.2.2.2.2.2.1
  have hTs : ∀ b, SV (U b) (T b) ((s b).regs.read 30) (s b).sp
      (mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8) (r b) none
      (k (Y b)).os := fun b => (hr' b).1.cast (Rr b).1 (hsp b) rfl (fun _ => rfl)
  have eO : ∀ b, (k (Y b)).os = { (U b).os with physMemAvail := (U b).os.physMemAvail - pageAlignUp len.toNat } :=
    fun b => by
      rw [(hY b).2, mmapOs _ _ _ (by rw [hYos b]; exact hph b), hYos b]
  refine Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨(hTs b).status, (hTs b).pc, (hTs b).sp⟩)) ?_
  have htp : ∀ b, (U b).tpidrEl0 = (s b).tpidrEl0 := fun b => by
    obtain ⟨v0, hv0, -⟩ := hT0 b
    rw [(P.post b).1.1, hv0.tp]
  have hvl : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((U b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64 := fun b i h1 h2 => by
    obtain ⟨v0, hv0, -⟩ := hT0 b
    rw [(P.post b).2.2.1.1.2.2.2.2 i h1 h2, hv0.vregs]
  obtain ⟨lr, -, -, -, -, -, -, -, -, -, lfp, -, lex, -, los⟩ := P.low
  have habi : ∀ b, Arm64Ct.AbiReturn (s b) (T b) := fun b =>
    ⟨(hTs b).status, (hTs b).pc, (hTs b).sp,
      fun i h1 h2 => ((hTs b).regs i).trans ((Rr b).2 i h1 (by omega)),
      fun i h1 h2 => by rw [(hTs b).vregs]; exact hvl b i h1 h2⟩
  have hr0 : ∀ b, (T b).regs.read 0 = 0#64 := fun b => ((hTs b).regs 0#5).trans (hr' b).2.1
  have hR := hrest T (fun b => (hTs b).mem) hr0 (fun b => (hTs b).os) habi
  have hpost : ∀ b, SPostT env p w' (s b) (T b) := fun b => by
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hR b
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hO b
    refine ⟨⟨habi b, m1, m2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, m3, m4, m5, m6, m7⟩
    · rw [(hTs b).os, eO b]; exact o1
    · rw [(hTs b).os, eO b]; exact o2
    · rw [(hTs b).os, eO b]; exact o3
    · rw [(hTs b).os, eO b]; exact o4
    · rw [(hTs b).os, eO b]; exact o5
    · rw [(hTs b).os, eO b]; exact o6
    · rw [(hTs b).os, eO b]; exact o7
    · exact (hr0 b).trans (by rw [hw0])
  have hos : Arm64Ct.OsLowEq (k (Y false)).os (k (Y true)).os := by
    rw [eO false, eO true]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := los
    exact ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, by simp only [hpo]⟩
  have h31 : ∀ b, r b 31#5 = (U b).regs.read 31#5 := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, q31⟩ := (hr' b).2
    rw [q31, hz b]
  obtain ⟨q1, q2, q3, w'', q4, q5⟩ := finalSU (P := SPostT env p) c0 htp hvl lfp lex w' hTs (fun b j h1 h2 => (Rr b).2 j h1 h2)
    (fun h => by
      rw [h31 false, h31 true]
      exact lr 31#5 (by simp [mSecOut, Arm64Ct.Secrets.afterCall, pA]; exact h))
    (by rw [(hr' false).2.1, (hr' true).2.1]) hldM hek hfr hpe hve hML hos hpost
  exact ⟨q1, q2, q3, w', q4, fun b => ⟨(q5 b).1, (q5 b).2.1, hpost b, hxw, hrn b⟩⟩

/-- `GrpMRet` (no wrap) from `GrpMFin`. -/
theorem grpMRet_of (hF : GrpMFin k env NI (QSX env)) : GrpMRet k env NI (QSX env) := by
  intro p s X w U H hff c len hL cn u F z hz Y M x W1 hYos hY W2 T hT
  exact retCore H (mq_sq U X H.1.sc48) F.hA F.hph F.hpo hz W1 hYos hY W2
    (hF p s X w U H c len hL cn u _ (Or.inl ⟨hff, rfl, F⟩) Y M x W1 hYos hY W2) hT

/-- `GrpMRet` after the `seq` wrap from `GrpMFin`. -/
theorem grpMRetW_of (hF : GrpMFin k env NI (QSX env)) : W.GrpMRet k env NI (QSX env) := by
  intro p s X w U H hff c len hL cn u F z hz Y M x W1 hYos hY W2 T hT
  exact retCore H (mq_sqW U X H.1.sc48) F.hA F.hph F.hpo hz W1 hYos hY W2
    (hF p s X w U H c len hL cn u _ (Or.inr ⟨hff, rfl, F⟩) Y M x W1 hYos hY W2) hT

end

end Q812AS.VM.VX

namespace Q812AS

/-- The published statement from the mapped group's final-memory residual `GrpMFin` alone. -/
theorem allocSlot_dev26
    (hF : ∀ k, Arm64Ct.KernelOk k → ∀ env, VM.VX.GrpMFin k env V4.K.NIvK (QSX env)) :
    ASGoal :=
  allocSlot_dev25 (fun k hk env => VM.VX.grpMRet_of (hF k hk env))
    (fun k hk env => VM.VX.grpMRetW_of (hF k hk env))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC51
/-!
# q812 `alloc_slot` (Brief T, integration): `GrpMFin`'s image and permission clauses

- `MQI`, `mqi_sq`, `mqi_sqW`: the memory before `mmap` (`mSq`, the wrap's `mSqW`) has alloc_meta's
  permissions and VM metadata, and its bytes off `ctx`;
- `WG`, **`wrote_mGF`**: `mGF`'s stores write exactly the new `meta` (40 bytes), the group header
  (16 bytes at `x`), and three `ctx` words, all read-write;
- `nimg_reg`: the `mmap`ed range misses the image (each image page has a byte mapped at entry,
  `AllocMetaV3`'s `nimg_page` with the region asked unmapped only on image bytes);
- `mz_perm_congr`, `mz_vm_congr`: `mapZero` is a function of the permissions and VM metadata;
- **`grpImg`**: `FinOut`'s five image/permission clauses for the final memory;
- **`GrpMFin2`** (`FinOut2`: `FinOut` without them), **`grpMFin_of`**, **`allocSlot_dev27`**.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa zz)

theorem zz_rd (m : Memory) (A a : BitVec 64) :
    ∀ n, (∀ j, j < n → a ≠ A + BitVec.ofNat 64 j) → (zz m A n).read8 a = m.read8 a
  | 0, _ => rfl
  | n + 1, h => by
    show ((zz m A n).write8 (A + BitVec.ofNat 64 n) 0#8).read8 a = _
    rw [Q772.read8_write8, if_neg (h n (by omega)), zz_rd m A a n (fun j hj => h j (by omega))]

theorem bMem_rd (m : Memory) (X : MallocngState) {sc : Nat} (hsc : sc < 48) {a : BitVec 64}
    (hC : a.toNat < 16847384 ∨ 16847384 + 0x398 ≤ a.toNat) : (bMem m X sc).read8 a = m.read8 a := by
  unfold bMem
  split
  · next hc =>
    have h38 : sc ≤ 38 := by unfold acct at hc; simp at hc; omega
    have t := tBA sc hsc
    have hne : ¬ (a = bAddr sc) := fun e => by
      have := congrArg BitVec.toNat e
      rw [t] at this
      omega
    rw [Q772.read8_write8, if_neg hne]
  · rfl

theorem mqi_sq (U : Bool → State) (X : MallocngState) {sc : Nat} (hsc : sc < 48) {st : MallocngState}
    (hctx : ∀ b, CtxRep (U b).mem st) : MQI U (mSq U X sc) := fun b a => by
  refine ⟨mSq_perm U X sc b a, mSq_vm U X sc b a hsc
    (fun _ => show IsRw (U b).mem (bAddr sc) from ctxB_rw (hctx b) (o := 0x370 + (sc - 7)) (by omega))
    (VW.ctxW_rw (hctx b) X sc (o := 0x390) (by omega)), fun hC => ?_⟩
  unfold mSq
  rw [rdW _ _ _ _ ⟨by rw [tSq]; omega, by rw [tSq]; omega⟩, bMem_rd _ X hsc hC]

theorem mqi_sqW (U : Bool → State) (X : MallocngState) {sc : Nat} (hsc : sc < 48) {st : MallocngState}
    (hctx : ∀ b, CtxRep (U b).mem st) : MQI U (VW.mSqW U X sc) := fun b a => by
  refine ⟨VW.mSqW_perm U X sc b a, VW.mSqW_vm U X sc b a hsc (hctx b), fun hC => ?_⟩
  unfold VW.mSqW mW
  rw [rdW _ _ _ _ ⟨by rw [tSq]; omega, by rw [tSq]; omega⟩,
    zz_rd _ _ _ 32 (fun j hj => ne_tn (by
      rw [VW.uqA_add, toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega)),
    bMem_rd _ X hsc hC]

theorem wrote_mGF {M : Memory} {mA x len : BitVec 64} {cn : BitVec 32} {sc c sz : Nat} {u : BitVec 64}
    {hb : BitVec 8} (hrA : ∀ i, i < 40 → IsRw M (mA + BitVec.ofNat 64 i))
    (hrx : ∀ i, i < 16 → IsRw M (x + BitVec.ofNat 64 i)) (hu : Q772.RwN M (uAd sc) 8)
    (hac : Q772.RwN M (aAd sc) 8) (hcn : Q772.RwN M (mallocCtxAddr + 0x0c#64) 4) :
    Q772.Wrote (WG mA x sc) M (mGF M mA x len cn sc c sz u hb) := by
  have iM : ∀ k n, k + n ≤ 40 → Q772.InSet (WG mA x sc) (mA + BitVec.ofNat 64 k) n :=
    fun k n h i hi => Or.inl ⟨k + i, by omega, addk mA k i⟩
  have rM : ∀ k n, k + n ≤ 40 → Q772.RwN M (mA + BitVec.ofNat 64 k) n :=
    fun k n h i hi => by rw [addk]; exact hrA _ (by omega)
  have iM0 : Q772.InSet (WG mA x sc) mA 8 := fun i hi => Or.inl ⟨i, by omega, rfl⟩
  have rM0 : Q772.RwN M mA 8 := fun i hi => hrA i (by omega)
  have iX0 : Q772.InSet (WG mA x sc) x 8 := fun i hi => Or.inr (Or.inl ⟨i, by omega, rfl⟩)
  have rX0 : Q772.RwN M x 8 := fun i hi => hrx i (by omega)
  have iX8 : Q772.InSet (WG mA x sc) (x + 8#64) 1 := fun i hi => Or.inr (Or.inl ⟨8 + i, by omega, addk x 8 i⟩)
  have rX8 : Q772.RwN M (x + 8#64) 1 := fun i hi => by rw [addk]; exact hrx _ (by omega)
  have iU : Q772.InSet (WG mA x sc) (uAd sc) 8 := fun i hi => Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have iA : Q772.InSet (WG mA x sc) (aAd sc) 8 := fun i hi => Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
  have iC : Q772.InSet (WG mA x sc) (mallocCtxAddr + 0x0c#64) 4 :=
    fun i hi => Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
  unfold mGF mC mB mB6 mA2
  refine wrote_step (sz := .X64) ?_ _ iA hac
  refine wrote_step (sz := .X64) ?_ _ (iM 8 8 (by omega)) (rM 8 8 (by omega))
  refine wrote_step (sz := .X64) ?_ _ iM0 rM0
  refine wrote_step (sz := .H16) ?_ _ (iM 0x20 2 (by omega)) (rM 0x20 2 (by omega))
  refine wrote_step (sz := .W32) ?_ _ (iM 0x18 4 (by omega)) (rM 0x18 4 (by omega))
  refine wrote_step (sz := .B8) ?_ _ iX8 rX8
  refine wrote_step (sz := .X64) ?_ _ iX0 rX0
  refine wrote_step (sz := .W32) ?_ _ (iM 0x1c 4 (by omega)) (rM 0x1c 4 (by omega))
  refine wrote_step (sz := .X64) ?_ _ (iM 0x10 8 (by omega)) (rM 0x10 8 (by omega))
  refine wrote_step (sz := .W32) ?_ _ (iM 0x18 4 (by omega)) (rM 0x18 4 (by omega))
  refine wrote_step (sz := .X64) ?_ _ iU hu
  refine wrote_step (sz := .W32) ?_ _ iC hcn
  refine wrote_step (sz := .X64) ?_ _ (iM 0x20 8 (by omega)) (rM 0x20 8 (by omega))
  exact Q772.Wrote.refl _ _

theorem sub_lt {a x : BitVec 64} {n : Nat} (hx : x.toNat + n ≤ 2 ^ 64) :
    (a - x).toNat < n ↔ x.toNat ≤ a.toNat ∧ a.toNat < x.toNat + n := by
  rw [BitVec.toNat_sub]
  have := a.isLt; have := x.isLt
  by_cases h : x.toNat ≤ a.toNat
  · have e : (2 ^ 64 - x.toNat + a.toNat) % 2 ^ 64 = a.toNat - x.toNat := by omega
    rw [e]; omega
  · have e : (2 ^ 64 - x.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - x.toNat + a.toNat := by omega
    rw [e]; omega

/-- A page-aligned range unmapped on the image misses the image (`Q812AM3.nimg_page`, asking the
range unmapped only on image bytes). -/
theorem nimg_reg {u : State} (ld : ImageLoaded u) (eok : EnvOk u) {x : BitVec 64} {n : Nat}
    (hv : ∀ a, (a - x).toNat < n → InImage a → u.mem.perm a = none) (hal : x.toNat % 4096 = 0)
    (hn : n % 4096 = 0) (hx : x.toNat + n ≤ 2 ^ 48) {a : BitVec 64} (ha : (a - x).toNat < n) :
    ¬ InImage a := by
  intro hi
  have hi' := hi
  unfold InImage InRange at hi'
  have e0 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e0] at hi'
  have hxa := (sub_lt (by omega)).1 ha
  have key : ∀ w : BitVec 64, a.toNat / 4096 * 4096 ≤ w.toNat →
      w.toNat < a.toNat / 4096 * 4096 + 4096 → (u.mem.perm w).isSome → False := by
    intro w h1 h2 h3
    have wi : InImage w := by
      unfold InImage InRange; rw [e0]; omega
    have := hv w ((sub_lt (by omega)).2 ⟨by omega, by omega⟩) wi
    rw [this] at h3; cases h3
  have wr : ∀ w : BitVec 64, InWritableImage w → (u.mem.perm w).isSome := fun w h => by
    rw [(eok.2.1 w h).1]; rfl
  by_cases p0 : a.toNat < 0x1001000
  · obtain ⟨q, hq, -⟩ := (Q812C.roData_of_loaded ld 0 (by omega)).1
    refine key (0x1000000#64 + BitVec.ofNat 64 0) (by simp; omega) (by simp; omega) ?_
    rw [hq]; rfl
  by_cases p1 : a.toNat < 0x100f000
  · have := (Q772.code_of_loaded ld (a.toNat / 4096 * 4096 - 0x1001000) (by omega)).1
    have et : (0x1001000#64 + BitVec.ofNat 64 (a.toNat / 4096 * 4096 - 0x1001000)).toNat =
        a.toNat / 4096 * 4096 := by
      rw [toNat_add_ofNat _ _ (by simp; omega)]; simp; omega
    exact key _ (by rw [et]; omega) (by rw [et]; omega) (by rw [this]; rfl)
  by_cases p2 : a.toNat < 0x1010000
  · exact key 0x100fe10#64 (by simp; omega) (by simp; omega)
      (wr _ (Or.inl (by unfold InRange; simp)))
  by_cases p3 : a.toNat < 0x1011000
  · exact key 0x1010e78#64 (by simp; omega) (by simp; omega)
      (wr _ (Or.inr (by unfold InRange; simp)))
  · exact key 0x1011000#64 (by simp; omega) (by simp; omega)
      (wr _ (Or.inr (by unfold InRange; simp)))

theorem mz_some {m : Memory} {x a : BitVec 64} {n : Nat} (h : (m.perm a).isSome) :
    (m.mapZero x n).perm a = m.perm a ∧ (m.mapZero x n).vmMeta a = m.vmMeta a ∧
      (m.mapZero x n).read8 a = m.read8 a := by
  have e := Q812CI.mo_mapZero m x n a h
  unfold Mem.perm Mem.vmMeta Mem.read8
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

theorem mz_out {m : Memory} {x a : BitVec 64} {n : Nat} (h : (m.perm a).isSome ∨ ¬ (a - x).toNat < n) :
    (m.mapZero x n).perm a = m.perm a ∧ (m.mapZero x n).vmMeta a = m.vmMeta a ∧
      (m.mapZero x n).read8 a = m.read8 a := by
  rcases h with h | h
  · exact mz_some h
  · exact Q812AM3.mapZ_out h

theorem mz_congr {m m' : Memory} {x a : BitVec 64} {n : Nat} (hp : m.perm a = m'.perm a)
    (hv : m.vmMeta a = m'.vmMeta a) :
    (m.mapZero x n).perm a = (m'.mapZero x n).perm a ∧ (m.mapZero x n).vmMeta a = (m'.mapZero x n).vmMeta a := by
  by_cases hs : (m.perm a).isSome
  · have h1 := mz_some (x := x) (n := n) hs
    have h2 := mz_some (m := m') (x := x) (n := n) (by rw [← hp]; exact hs)
    exact ⟨by rw [h1.1, h2.1, hp], by rw [h1.2.1, h2.2.1, hv]⟩
  · have hn : m.perm a = none := by simpa using hs
    by_cases hr : (a - x).toNat < n
    · have h1 := Q812AM3.mapZ_in hn hr
      have h2 := Q812AM3.mapZ_in (m := m') (hp ▸ hn) hr
      exact ⟨by rw [h1.1, h2.1], by rw [h1.2.1, h2.2.1]⟩
    · have h1 := Q812AM3.mapZ_out (m := m) hr
      have h2 := Q812AM3.mapZ_out (m := m') hr
      exact ⟨by rw [h1.1, h2.1, hp], by rw [h1.2.1, h2.2.1, hv]⟩

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

set_option maxHeartbeats 2000000 in
/-- `FinOut`'s image and permission clauses for the mapped group's final memory. -/
theorem grpImg {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) {mq : Bool → Memory} (hmq : MQI U mq)
    (hA : ((U false).regs.read 0).toNat + 64 < 2 ^ 64) {len : BitVec 64} {Y : Bool → State}
    {M : Bool → Memory} {x : BitVec 64}
    (W1 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mq b) (Y b).mem)
    (hY : ∀ b, ValidMmapAddr (Y b).mem x (pageAlignUp len.toNat))
    (W2 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b))
    (cn : Bool → BitVec 32) (c : Nat) (u : Bool → BitVec 64)
    (hrA : ∀ b i, i < 40 → IsRw (mq b) ((U false).regs.read 0 + BitVec.ofNat 64 i))
    (hu : ∀ b, Q772.RwN (mq b) (uAd p.sc) 8) (hac : ∀ b, Q772.RwN (mq b) (aAd p.sc) 8)
    (hcn : ∀ b, Q772.RwN (mq b) (mallocCtxAddr + 0x0c#64) 4)
    (hW : ∀ b a, Win (aB (s false).sp) 0x40 a → IsRw (mq b) a) :
    let F := fun b => mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8
    (∀ b (v : State), v.mem = F b → ImageLoaded v) ∧
    (∀ b a, InImage a → (F b).perm a = (s b).mem.perm a ∧ (F b).vmMeta a = (s b).mem.vmMeta a) ∧
    (∀ b a, FrozenStatic a → (F b).read8 a = (s b).mem.read8 a) ∧
    (∀ a, (F false).perm a = (F true).perm a) ∧
    (∀ a, (F false).vmMeta a = (F true).vmMeta a) := by
  intro F
  have hc := H.1
  have hsc := hc.sc48
  obtain ⟨ma, hma, j, hj, e0, hb0, hb48⟩ := Q812AS.VM.x0_geom H
  have hx0 : ((U false).regs.read 0).toNat = ma.base.toNat + (24 + 40 * j) := by
    rw [e0, Q812Fr2.toNat_add_ofNat _ _ (by omega)]
  obtain ⟨-, HW, M0, T0, G, hT0, -, P, -⟩ := H
  have hsep := (P.post false).2.2.2.2.2.1.2.1
  have hreg : ∀ a, ma.base.toNat ≤ a.toNat → a.toNat < ma.base.toNat + 4096 → ¬ InImage a := fun a h1 h2 =>
    (hsep.1 a (Or.inr (Or.inl ⟨ma, hma, h1, h2⟩))).2.2.2
  have hctx : ∀ b, CtxRep (U b).mem w.st := fun b => ((P.post b).2.2.2.2.2.1).1.1
  -- the image at alloc_meta's return is the entry's
  have imgU : ∀ b a, InImage a → (U b).mem.perm a = (s b).mem.perm a ∧ (U b).mem.vmMeta a = (s b).mem.vmMeta a :=
    fun b a ha => by
      obtain ⟨v0, hv0, -⟩ := hT0 b
      rw [((P.post b).1.2.1 a ha).1, ((P.post b).1.2.1 a ha).2, hv0.mem]
      exact ⟨(G.toGS.wr b).perm a, (G.toGS.wr b).vm a⟩
  -- the placement
  have hvY := hY false
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hvY
  unfold PAGE_SIZE at v2 v4
  unfold USER_VA_LIMIT at v5
  have hn0 : 4096 ≤ pageAlignUp len.toNat := by omega
  have hun : ∀ b a, (a - x).toNat < pageAlignUp len.toNat → (Y b).mem.perm a = none := fun b a ha => by
    have := Q812AM3.canMap_none (hY b).2.2.2.2.2 ha
    rwa [show x + BitVec.ofNat 64 (a - x).toNat = a by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at this
  have hunU : ∀ b a, (a - x).toNat < pageAlignUp len.toNat → (U b).mem.perm a = none := fun b a ha => by
    rw [← (hmq b a).1, ← (W1 b).perm a]; exact hun b a ha
  have nimgX : ∀ a, (a - x).toNat < pageAlignUp len.toNat → ¬ InImage a := fun a ha =>
    nimg_reg (hc.ld false) (hc.eok false) (fun a' h1 h2 => by rw [← (imgU false a' h2).1]; exact hunU false a' h1)
      v4 v2 v5 ha
  -- the window is off the image
  have winI : ∀ a, Win (aB (s false).sp) 0x40 a → ¬ InImage a := fun a h =>
    ((hc.stk false).2.2 a (win_stk hc false h)).2
  -- the stores
  have hxr : ∀ b i, i < 16 → IsRw (M b) (x + BitVec.ofNat 64 i) := fun b i hi => by
    have hd : (x + BitVec.ofNat 64 i - x).toNat < pageAlignUp len.toNat := by
      rw [addsub]; simp; omega
    exact (W2 b).isRw (Q812CI.mz_new hd (hun b _ hd)).2.1
  have WGb : ∀ b, Q772.Wrote (WG ((U false).regs.read 0) x p.sc) (M b) (F b) := fun b =>
    wrote_mGF (fun i hi => trR (W1 b) (W2 b) (hrA b i hi)) (hxr b)
      (fun i hi => trR (W1 b) (W2 b) (hu b i hi)) (fun i hi => trR (W1 b) (W2 b) (hac b i hi))
      (fun i hi => trR (W1 b) (W2 b) (hcn b i hi))
  have wgX : ∀ j, j < 16 → (x + BitVec.ofNat 64 j - x).toNat < pageAlignUp len.toNat := fun j hj => by
    rw [addsub]; simp; omega
  have wgI : ∀ a, WG ((U false).regs.read 0) x p.sc a → InImage a → HeapStatic a := by
    rintro a (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) hi
    · exact absurd hi (hreg _ (by rw [toNat_addc _ _ (by omega)]; omega) (by rw [toNat_addc _ _ (by omega)]; omega))
    · exact absurd hi (nimgX _ (wgX j hj))
    · exact hs_uAd p.sc j hsc hj
    · exact hs_aAd p.sc j hsc hj
    · left; unfold InRange
      rw [toNat_addc _ _ (by rw [tC0c]; omega), tC0c, tCtx]; omega
  -- perms and VM metadata of the final memory are those of `Y`, off the new mapping
  have pvF : ∀ b a, (F b).perm a = ((Y b).mem.mapZero x (pageAlignUp len.toNat)).perm a ∧
      (F b).vmMeta a = ((Y b).mem.mapZero x (pageAlignUp len.toNat)).vmMeta a := fun b a =>
    ⟨((WGb b).perm a).trans ((W2 b).perm a), ((WGb b).vm a).trans ((W2 b).vm a)⟩
  have offC : ∀ a, ¬ HeapStatic a → InImage a → (a.toNat < 16847384 ∨ 16847384 + 0x398 ≤ a.toNat) :=
    fun a hs hi => by
      by_cases h1 : a.toNat < 16847384
      · exact Or.inl h1
      by_cases h2 : 16847384 + 0x398 ≤ a.toNat
      · exact Or.inr h2
      exact absurd (Or.inl (by unfold InRange; rw [tCtx]; omega)) hs
  -- an image byte off `HeapStatic`: kept from alloc_meta's return
  have keepI : ∀ b a, InImage a → (F b).perm a = (U b).mem.perm a ∧ (F b).vmMeta a = (U b).mem.vmMeta a ∧
      (¬ HeapStatic a → (F b).read8 a = (U b).mem.read8 a) := fun b a hi => by
    have hnr : ¬ (a - x).toNat < pageAlignUp len.toNat := fun h => nimgX a h hi
    have z := Q812AM3.mapZ_out (m := (Y b).mem) hnr
    have hnw : ¬ Win (aB (s false).sp) 0x40 a := fun h => winI a h hi
    refine ⟨by rw [(pvF b a).1, z.1, (W1 b).perm a, (hmq b a).1],
      by rw [(pvF b a).2, z.2.1, (W1 b).vm a, (hmq b a).2.1], fun hs => ?_⟩
    rw [(WGb b).rd a (fun h => hs (wgI a h hi)), (W2 b).rd a hnw, z.2.2, (W1 b).rd a hnw,
      (hmq b a).2.2 (offC a hs hi)]
  refine ⟨fun b v hv => ?_, fun b a ha => ?_, fun b a hf => ?_, fun a => ?_, fun a => ?_⟩
  · refine Q812AM3.imageLoaded_img (s := U b) (P.ld b) (fun a ha => by rw [hv]; exact keepI b a ha)
      (fun a ha hn q hq => ?_) (fun a ha => Q812AM3.ctx_rw (hctx b) ha)
    rw [hv] at hn
    have hrU : ∀ {a'}, IsRw (mq b) a' → IsRw (U b).mem a' := fun {a'} h =>
      Q772.isRw_congr ⟨(hmq b a').1.symm, (hmq b a').2.1.symm⟩ h
    by_cases hw : Win (aB (s false).sp) 0x40 a
    · exact Q812AM3.rw_frozen (hrU (hW b a hw)) hq
    by_cases hg : WG ((U false).regs.read 0) x p.sc a
    · rcases hg with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Q812AM3.rw_frozen (hrU (hrA b j hj)) hq
      · rw [hunU b _ (wgX j hj)] at hq; cases hq
      · exact Q812AM3.rw_frozen (hrU (hu b j hj)) hq
      · exact Q812AM3.rw_frozen (hrU (hac b j hj)) hq
      · exact Q812AM3.rw_frozen (hrU (hcn b j hj)) hq
    by_cases hr : (a - x).toNat < pageAlignUp len.toNat
    · rw [hunU b a hr] at hq; cases hq
    exfalso
    apply hn
    have z := Q812AM3.mapZ_out (m := (Y b).mem) hr
    have hC : a.toNat < 16847384 ∨ 16847384 + 0x398 ≤ a.toNat := by
      simp only [InImage, InRange, BitVec.toNat_ofNat] at ha; omega
    refine ⟨by rw [(pvF b a).1, z.1, (W1 b).perm a, (hmq b a).1],
      by rw [(pvF b a).2, z.2.1, (W1 b).vm a, (hmq b a).2.1], ?_⟩
    rw [(WGb b).rd a hg, (W2 b).rd a hw, z.2.2, (W1 b).rd a hw, (hmq b a).2.2 hC]
  · obtain ⟨k1, k2, -⟩ := keepI b a ha
    rw [k1, k2]; exact imgU b a ha
  · have hi : InImage a := Q812W2.img_frozen hf
    have hs : ¬ HeapStatic a := fun hs => Q812AM3.heapStatic_not_frozen hs hf
    obtain ⟨v0, hv0, -⟩ := hT0 b
    rw [(keepI b a hi).2.2 hs, (P.post b).1.2.2 a hf, hv0.mem]
    refine (G.toGS.wr b).rd a ?_
    rintro (h | h)
    · exact (hc.faOth b h).2 hi
    · exact hs (G.toGS.hwimg a h hi)
  · obtain ⟨lr, lvl, lvh, lf, lp, lv, -⟩ := P.low
    have q := mz_congr (x := x) (n := pageAlignUp len.toNat)
      (show (Y false).mem.perm a = (Y true).mem.perm a by
        rw [(W1 false).perm, (W1 true).perm, (hmq false a).1, (hmq true a).1]; exact lp a)
      (show (Y false).mem.vmMeta a = (Y true).mem.vmMeta a by
        rw [(W1 false).vm, (W1 true).vm, (hmq false a).2.1, (hmq true a).2.1]; exact lv a)
    rw [(pvF false a).1, (pvF true a).1]; exact q.1
  · obtain ⟨lr, lvl, lvh, lf, lp, lv, -⟩ := P.low
    have q := mz_congr (x := x) (n := pageAlignUp len.toNat)
      (show (Y false).mem.perm a = (Y true).mem.perm a by
        rw [(W1 false).perm, (W1 true).perm, (hmq false a).1, (hmq true a).1]; exact lp a)
      (show (Y false).mem.vmMeta a = (Y true).mem.vmMeta a by
        rw [(W1 false).vm, (W1 true).vm, (hmq false a).2.1, (hmq true a).2.1]; exact lv a)
    rw [(pvF false a).2, (pvF true a).2]; exact q.2

theorem grpMFin_of (hF : GrpMFin2 k env NI Q) : GrpMFin k env NI Q := by
  intro p s X w U H c len hL cn u mq hq Y M x W1 hYos hY W2
  obtain ⟨w', hw0, hx, hr, hML, hrest⟩ := hF p s X w U H c len hL cn u mq hq Y M x W1 hYos hY W2
  have hsc := H.1.sc48
  have hctx : ∀ b, CtxRep (U b).mem w.st := by
    have H' := H
    obtain ⟨-, HW, M0, T0, G, hT0, -, P, -⟩ := H'
    exact fun b => ((P.post b).2.2.2.2.2.1).1.1
  rcases hq with ⟨hff, rfl, F⟩ | ⟨hff, rfl, F⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := grpImg H (mqi_sq U X hsc hctx) F.hA W1 (fun b => (hY b).1) W2 cn c u
      F.hrA (fun b i hi => (F.hu b i (by simp [leBytes64]; omega)).1)
      (fun b i hi => (F.hac b i (by simp [leBytes64]; omega)).1)
      (fun b i hi => (F.hcn b i (by simp [leBytes32]; omega)).1) F.hW
    exact ⟨w', hw0, hx, hr, i1, i2, i3, i4, i5, hML, hrest⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := grpImg H (mqi_sqW U X hsc hctx) F.hA W1 (fun b => (hY b).1) W2 cn c u
      F.hrA (fun b i hi => (F.hu b i (by simp [leBytes64]; omega)).1)
      (fun b i hi => (F.hac b i (by simp [leBytes64]; omega)).1)
      (fun b i hi => (F.hcn b i (by simp [leBytes32]; omega)).1) F.hW
    exact ⟨w', hw0, hx, hr, i1, i2, i3, i4, i5, hML, hrest⟩

end

end Q812AS.VM.VX

namespace Q812AS

/-- The published statement from `GrpMFin2` alone. -/
theorem allocSlot_dev27
    (hF : ∀ k, Arm64Ct.KernelOk k → ∀ env, VM.VX.GrpMFin2 k env V4.K.NIvK (QSX env)) :
    ASGoal :=
  allocSlot_dev26 (fun k hk env => VM.VX.grpMFin_of (hF k hk env))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC52
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped group's final bytes agree in the two runs

`FinOut2`'s `hML`: outside the outer call's memory secrets (`p.sec`'s bytes, the stack below the
entry `sp`) the final memories of the two runs agree.
- `am_pub`: a byte public for `alloc_slot` is public for alloc_meta's call (`pA`);
- `ml_sq`, `ml_sqW`: `mq`'s stores are the same in both runs; `ml_mz`: so are `mapZero`'s (same
  permissions); the wrapper's window is stack below the entry `sp` (secret);
- `mq_lo`: `mq` keeps `ctx`'s bytes below `unmap_seq`, so `ctx.mmap_counter` and
  `ctx.usage_by_class[sc]` (read before `mGF`'s stores: `cn`, `u`) are the pure state's in both
  runs; the new `meta`'s word at `+0x20` (read by `segA`) is public (`meta_area` bytes are neither
  live nor `others`);
- `ml_mGF`; **`grpML`**; **`GrpMFin3`** (`FinOut2` without `hML`), `grpMFin2_of`, **`allocSlot_dev28`**.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa zz ML)

section
variable {S : BitVec 64 → Prop}

theorem ml_zz {m1 m2 : Memory} (h : ML S m1 m2) (A : BitVec 64) : ∀ n, ML S (zz m1 A n) (zz m2 A n)
  | 0 => h
  | n + 1 => (ml_zz h A n).w8 _ _

theorem ml_bMem {m1 m2 : Memory} (h : ML S m1 m2) (X : MallocngState) (sc : Nat) :
    ML S (bMem m1 X sc) (bMem m2 X sc) := by
  unfold bMem
  by_cases hc : acct X sc = true
  · rw [if_pos hc, if_pos hc]; exact h.w8 _ _
  · rw [if_neg hc, if_neg hc]; exact h

theorem ml_sq {U : Bool → State} (h : ML S (U false).mem (U true).mem) (X : MallocngState) (sc : Nat) :
    ML S (mSq U X sc false) (mSq U X sc true) := by
  unfold mSq; exact (ml_bMem h X sc).sized _ _ _

theorem ml_sqW {U : Bool → State} (h : ML S (U false).mem (U true).mem) (X : MallocngState) (sc : Nat) :
    ML S (VW.mSqW U X sc false) (VW.mSqW U X sc true) := by
  unfold VW.mSqW mW; exact (ml_zz (ml_bMem h X sc) _ 32).sized _ _ _

theorem ml_mz {m1 m2 : Memory} (h : ML S m1 m2) (hp : ∀ a, m1.perm a = m2.perm a) (x : BitVec 64) (n : Nat) :
    ML S (m1.mapZero x n) (m2.mapZero x n) := fun a ha => by
  by_cases hs : (m1.perm a).isSome ∨ ¬ (a - x).toNat < n
  · have hs2 : (m2.perm a).isSome ∨ ¬ (a - x).toNat < n := by rw [← hp a]; exact hs
    rw [(mz_out hs).2.2, (mz_out hs2).2.2]; exact h a ha
  · have hn : m1.perm a = none := by
      cases e : m1.perm a
      · rfl
      · exact absurd (Or.inl (by rw [e]; rfl)) hs
    have hr : (a - x).toNat < n := by
      by_cases q : (a - x).toNat < n
      · exact q
      · exact absurd (Or.inr q) hs
    rw [(Q812AM3.mapZ_in hn hr).2.2.1, (Q812AM3.mapZ_in (m := m2) (hp a ▸ hn) hr).2.2.1]

theorem ml_win {m1 m2 m1' m2' : Memory} {B : BitVec 64} (h : ML S m1 m2) (hw : ∀ a, Win B 0x40 a → S a)
    (W1 : Q772.Wrote (Win B 0x40) m1 m1') (W2 : Q772.Wrote (Win B 0x40) m2 m2') : ML S m1' m2' :=
  fun a ha => by
    have hn : ¬ Win B 0x40 a := fun h' => ha (hw a h')
    rw [W1.rd a hn, W2.rd a hn]; exact h a ha

theorem ml_mGF {M1 M2 : Memory} (h : ML S M1 M2) {mA x len : BitVec 64} {cn : BitVec 32} {sc c sz : Nat}
    {u : BitVec 64} {hb : BitVec 8} (hr : M1.read64 (mA + 0x20#64) = M2.read64 (mA + 0x20#64)) :
    ML S (mGF M1 mA x len cn sc c sz u hb) (mGF M2 mA x len cn sc c sz u hb) := by
  unfold mGF mC mB mB6 mA2 hHV
  rw [hr]
  exact ((((((((((((h.sized _ _ _).sized _ _ _).sized _ _ _).sized _ _ _).sized _ _ _).sized _ _ _).sized
    _ _ _).sized _ _ _).sized _ _ _).sized _ _ _).w64 _ _).w64 _ _).sized _ _ _

end

theorem rd32c {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 4 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem bMem_lo (m : Memory) (X : MallocngState) {sc : Nat} (hsc : sc < 48) {a : BitVec 64}
    (hC : a.toNat < 16847384 + 0x350) : (bMem m X sc).read8 a = m.read8 a := by
  unfold bMem
  split
  · have t := tBA sc hsc
    have hne : ¬ (a = bAddr sc) := fun e => by
      have := congrArg BitVec.toNat e
      rw [t] at this
      omega
    rw [Q772.read8_write8, if_neg hne]
  · rfl

theorem mql_sq (U : Bool → State) (X : MallocngState) {sc : Nat} (hsc : sc < 48) : MQL U (mSq U X sc) :=
  fun b a hC => by
    unfold mSq
    rw [rdW _ _ _ _ ⟨by rw [tSq]; omega, by rw [tSq]; omega⟩, bMem_lo _ X hsc hC]

theorem mql_sqW (U : Bool → State) (X : MallocngState) {sc : Nat} (hsc : sc < 48) : MQL U (VW.mSqW U X sc) :=
  fun b a hC => by
    unfold VW.mSqW mW
    rw [rdW _ _ _ _ ⟨by rw [tSq]; omega, by rw [tSq]; omega⟩,
      zz_rd _ _ _ 32 (fun j hj => ne_tn (by
        rw [VW.uqA_add, toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega)),
      bMem_lo _ X hsc hC]

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- A byte public for `alloc_slot` is public for alloc_meta's call. -/
theorem am_pub {p : MArgs} {s : Bool → State} {X : MallocngState} {T0 : Bool → State}
    (h0sp : (T0 false).sp.toNat ≤ (s false).sp.toNat) {a : BitVec 64}
    (ha : ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a) :
    ¬ (mSecOut (pA p (s false) X) (fun i => i = 0#5) (T0 false)).mem a := by
  intro hm
  apply ha
  simp only [pA, mSecOut, Arm64Ct.Secrets.afterCall] at hm
  show p.sec.mem a ∨ stackBelow p.stackLo (s false).sp a
  rcases hm with (h | h) | h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr ⟨h.1, by have := h.2; omega⟩

set_option maxHeartbeats 2000000 in
/-- `FinOut2`'s `hML` for the mapped group's final memory. -/
theorem grpML {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) {mq : Bool → Memory} (hmq : MQI U mq) (hml : MQL U mq)
    (hmlq : ML (mSecOut p (fun i => i = 0#5) (s false)).mem (U false).mem (U true).mem →
      ML (mSecOut p (fun i => i = 0#5) (s false)).mem (mq false) (mq true))
    {len : BitVec 64} {Y : Bool → State} {M : Bool → Memory} {x : BitVec 64}
    (W1 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mq b) (Y b).mem)
    (W2 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b))
    (cn : Bool → BitVec 32) (c : Nat) (u : Bool → BitVec 64)
    (hcn : ∀ b, U32At (mq b) (mallocCtxAddr + 0x0c#64) (cn b)) (hu : ∀ b, U64At (mq b) (uAd p.sc) (u b)) :
    ∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a →
      (mGF (M false) ((U false).regs.read 0) x len (cn false) p.sc c (sizeClassUnits p.sc * 16) (u false) 0#8).read8 a =
      (mGF (M true) ((U false).regs.read 0) x len (cn true) p.sc c (sizeClassUnits p.sc * 16) (u true) 0#8).read8 a := by
  have hc := H.1
  have hsc := hc.sc48
  obtain ⟨ma, hma, j, hj, e0, hb0, hb48⟩ := Q812AS.VM.x0_geom H
  obtain ⟨-, HW, M0, T0, G, hT0, -, P, -⟩ := H
  obtain ⟨v0, hv0, -⟩ := hT0 false
  have h0sp : (T0 false).sp.toNat ≤ (s false).sp.toNat := by rw [hv0.sp, hc.aBn]; omega
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, -⟩ := P.low
  have hU : ML (mSecOut p (fun i => i = 0#5) (s false)).mem (U false).mem (U true).mem :=
    fun a ha => lm a (am_pub h0sp ha)
  have hw : ∀ a, Win (aB (s false).sp) 0x40 a → (mSecOut p (fun i => i = 0#5) (s false)).mem a :=
    fun a h => Or.inr (win_stk hc false h)
  have hY := ml_win (hmlq hU) hw (W1 false) (W1 true)
  have hYp : ∀ a, (Y false).mem.perm a = (Y true).mem.perm a := fun a => by
    rw [(W1 false).perm, (W1 true).perm, (hmq false a).1, (hmq true a).1]; exact lp a
  have hM := ml_win (ml_mz hY hYp x (pageAlignUp len.toNat)) hw (W2 false) (W2 true)
  -- the values read before the stores
  have hctx : ∀ b, CtxRep (U b).mem w.st := fun b => ((P.post b).2.2.2.2.2.1).1.1
  have ecn : ∀ b, cn b = BitVec.ofNat 32 w.st.mmapCounter := fun b => by
    rw [← (Q812C.u32_read (hcn b)).1, ← (Q812C.u32_read (hctx b).2.2.1).1]
    exact rd32c fun i hi => hml b _ (by rw [toNat_addc _ _ (by rw [tC0c]; omega), tC0c]; omega)
  have eu : ∀ b, u b = w.st.usageByClass.getD p.sc 0#64 := fun b => by
    have hU64 := (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc
    rw [← (Q812C.u64_read (hu b)).1, ← (Q812C.u64_read hU64).1]
    have e : mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * p.sc) = uAd p.sc := rfl
    rw [e]
    exact rd64c fun i hi => hml b _ (by rw [toNat_addc _ _ (by rw [tUAd p.sc hsc]; omega), tUAd p.sc hsc]; omega)
  have hsep := (P.post false).2.2.2.2.2.1.2.1
  have hsi := (P.post false).2.2.2.1
  have habs := (P.post false).2.2.2.2.2.1.2.2.1
  have hx0 : ((U false).regs.read 0).toNat = ma.base.toNat + (24 + 40 * j) := by
    rw [e0, Q812Fr2.toNat_add_ofNat _ _ (by omega)]
  have hFM : (M false).read64 ((U false).regs.read 0 + 0x20#64) = (M true).read64 ((U false).regs.read 0 + 0x20#64) := by
    refine (rd64c fun i hi => ?_).symm
    rw [addk]
    have hin : InMetaArea w.st ((U false).regs.read 0 + BitVec.ofNat 64 (0x20 + i)) :=
      ⟨ma, hma, by rw [toNat_addc _ _ (by omega)]; omega, by rw [toNat_addc _ _ (by omega)]; omega⟩
    exact (hM _ (pub_of hc (Q812Fr2.meta_noLive hsi hsep habs hin)
      (hsep.1 _ (Or.inr (Or.inl hin))).2.2.1)).symm
  intro a ha
  rw [ecn false, ecn true, eu false, eu true]
  exact ml_mGF hM hFM a ha

theorem grpMFin2_of (hF : GrpMFin3 k env NI Q) : GrpMFin2 k env NI Q := by
  intro p s X w U H c len hL cn u mq hq Y M x W1 hYos hY W2
  obtain ⟨w', hw0, hx, hr, hrest⟩ := hF p s X w U H c len hL cn u mq hq Y M x W1 hYos hY W2
  have hsc := H.1.sc48
  have hctx : ∀ b, CtxRep (U b).mem w.st := by
    have H' := H
    obtain ⟨-, HW, M0, T0, G, hT0, -, P, -⟩ := H'
    exact fun b => ((P.post b).2.2.2.2.2.1).1.1
  rcases hq with ⟨hff, rfl, F⟩ | ⟨hff, rfl, F⟩
  · exact ⟨w', hw0, hx, hr, grpML H (mqi_sq U X hsc hctx) (mql_sq U X hsc) (fun h => ml_sq h X p.sc)
      W1 W2 cn c u F.hcn F.hu, hrest⟩
  · exact ⟨w', hw0, hx, hr, grpML H (mqi_sqW U X hsc hctx) (mql_sqW U X hsc) (fun h => ml_sqW h X p.sc)
      W1 W2 cn c u F.hcn F.hu, hrest⟩

end

end Q812AS.VM.VX

namespace Q812AS

/-- The published statement from `GrpMFin3` alone. -/
theorem allocSlot_dev28
    (hF : ∀ k, Arm64Ct.KernelOk k → ∀ env, VM.VX.GrpMFin3 k env V4.K.NIvK (QSX env)) :
    ASGoal :=
  allocSlot_dev27 (fun k hk env => VM.VX.grpMFin2_of (hF k hk env))

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC53
/-!
# q812 `alloc_slot` (Brief T, integration): `MemFrame` and `PermKept` on the mapped-group path

- `amReg`: an allocator region byte of alloc_meta's output was a region at entry or unmapped then;
- `mfp_up`: alloc_meta's footprint (entered at `T0`) lies in `alloc_slot`'s (entered at `s`);
- **`uFrame`**: a byte off `alloc_slot`'s footprint `MFp` has, at alloc_meta's return, the entry's
  permission, VM metadata and value (the prologue's writes and alloc_meta's `MemFrame`);
- **`grpPK`**: `PermKept env.others` for the final memory (`others` bytes are mapped, so `mapZero`
  misses them; `mGF`'s and the window's writes keep permissions);
- **`grpMF`**: `MemFrame` for the final memory: `mGF`'s footprint (the new `meta`: a region byte
  neither live nor in flight, or unmapped at entry; the header: inside the fresh mapping; three `ctx`
  words), the window (stack), the fresh mapping (unmapped at entry, off the image) and `mq`'s `ctx`
  bytes all lie in `MFp`;
- **`GrpMFin4`** (`FinOut4`: `FinOut3` without `MemFrame`, `PermKept`), `grpMFin3_of`,
  **`allocSlot_dev29`**.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX

open Q812L2
open Q812CI (fa zz ML)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- alloc_meta's `RegNew`, carried to `alloc_slot`'s entry. -/
theorem amReg {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) (b : Bool) {a : BitVec 64} (ha : InMRegion w.st w.rs a) :
    InMRegion p.st p.rs a ∨ (s b).mem.perm a = none := by
  obtain ⟨c, HW, M0, T0, G, hT0, -, P, -⟩ := H
  obtain ⟨v0, hv0, -⟩ := hT0 b
  obtain ⟨f, ar, hf, hX⟩ := G.toGS.gm
  rcases (P.post b).2.2.2.2.2.2.2.2.2.2.2 a ha with h | h
  · left; rw [show (pA p (s false) X).st = X from rfl, hX] at h; exact hf.rt.reg h
  · right; rw [← (G.toGS.wr b).perm, ← hv0.mem]; exact h

/-- A byte off `alloc_slot`'s footprint is the entry's at alloc_meta's return. -/
theorem uFrame {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) (b : Bool) {a : BitVec 64}
    (ha : ¬ MFp p.L p.st p.rs p.fl p.stackLo (s b) a) :
    (U b).mem.perm a = (s b).mem.perm a ∧ (U b).mem.vmMeta a = (s b).mem.vmMeta a ∧
      (U b).mem.read8 a = (s b).mem.read8 a := by
  obtain ⟨c, HW, M0, T0, G, hT0, -, P, -⟩ := H
  obtain ⟨v0, hv0, -⟩ := hT0 b
  obtain ⟨f, ar, hf, hX⟩ := G.toGS.gm
  have hsp : (T0 b).sp.toNat ≤ (s b).sp.toNat := by rw [hv0.sp, c.aBn, c.sp b]; omega
  have hW : ¬ (FA (aB (s false).sp) a ∨ HW a) := by
    rintro (h | h)
    · exact ha (Or.inr (Or.inr (Or.inr (Or.inl (c.faStk b h)))))
    · rcases G.toGS.hwfp a h with h' | h'
      · exact ha (Or.inl h')
      · exact ha (Or.inr (Or.inl h'))
  have hm : ¬ MFp (pA p (s false) X).L (pA p (s false) X).st (pA p (s false) X).rs (pA p (s false) X).fl
      (pA p (s false) X).stackLo (T0 b) a := by
    rintro (⟨hr, hl, hfl⟩ | hs | ⟨hn, hi⟩ | hs | he)
    · rw [show (pA p (s false) X).st = X from rfl, hX] at hr
      exact ha (Or.inl ⟨hf.rt.reg hr, hl, hfl⟩)
    · exact ha (Or.inr (Or.inl hs))
    · refine ha (Or.inr (Or.inr (Or.inl ⟨?_, hi⟩)))
      rw [← (G.toGS.wr b).perm, ← hv0.mem]; exact hn
    · exact ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs.1, by have := hs.2; omega⟩))))
    · exact ha (Or.inr (Or.inr (Or.inr (Or.inr he))))
  obtain ⟨q1, q2, q3⟩ := (P.post b).2.2.1.2.1 a hm
  rw [q1, q2, q3, hv0.mem]
  exact ⟨(G.toGS.wr b).perm a, (G.toGS.wr b).vm a, (G.toGS.wr b).rd a hW⟩

set_option maxHeartbeats 2000000 in
/-- `PermKept` and `MemFrame` for the mapped group's final memory. -/
theorem grpPKMF {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) {mq : Bool → Memory} (hmq : MQI U mq)
    (hA : ((U false).regs.read 0).toNat + 64 < 2 ^ 64) {len : BitVec 64} {Y : Bool → State}
    {M : Bool → Memory} {x : BitVec 64}
    (W1 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) (mq b) (Y b).mem)
    (hY : ∀ b, ValidMmapAddr (Y b).mem x (pageAlignUp len.toNat))
    (W2 : ∀ b, Q772.Wrote (Win (aB (s false).sp) 0x40) ((Y b).mem.mapZero x (pageAlignUp len.toNat)) (M b))
    (cn : Bool → BitVec 32) (c : Nat) (u : Bool → BitVec 64)
    (hrA : ∀ b i, i < 40 → IsRw (mq b) ((U false).regs.read 0 + BitVec.ofNat 64 i))
    (hu : ∀ b, Q772.RwN (mq b) (uAd p.sc) 8) (hac : ∀ b, Q772.RwN (mq b) (aAd p.sc) 8)
    (hcn : ∀ b, Q772.RwN (mq b) (mallocCtxAddr + 0x0c#64) 4)
    (T' : Bool → State)
    (hT' : ∀ b, (T' b).mem = mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8)
    (b : Bool) :
    Arm64Ct.MemFrame (MFp p.L p.st p.rs p.fl p.stackLo (s b)) (s b) (T' b) ∧
      Arm64Ct.PermKept env.others (s b) (T' b) := by
  have hc := H.1
  have hsc := hc.sc48
  have hUF := fun {a} (h : ¬ MFp p.L p.st p.rs p.fl p.stackLo (s b) a) => uFrame H b h
  have hamR := fun {a} (h : InMRegion w.st w.rs a) => amReg H b h
  obtain ⟨ma, hma, j, hj, e0, hb0, hb48⟩ := Q812AS.VM.x0_geom H
  have hx0 : ((U false).regs.read 0).toNat = ma.base.toNat + (24 + 40 * j) := by
    rw [e0, Q812Fr2.toNat_add_ofNat _ _ (by omega)]
  obtain ⟨-, HW, M0, T0, G, hT0, -, P, -⟩ := H
  obtain ⟨v0, hv0, -⟩ := hT0 b
  have hsep := (P.post false).2.2.2.2.2.1.2.1
  have hsi := (P.post false).2.2.2.1
  have habs := (P.post false).2.2.2.2.2.1.2.2.1
  have hflo := (P.post false).2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
  have hoth := (P.post b).2.2.2.2.2.1.2.2.2.2.2.2.1
  -- the placement
  have hvY := hY false
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hvY
  unfold PAGE_SIZE at v2 v4
  unfold USER_VA_LIMIT at v5
  have hun : ∀ b a, (a - x).toNat < pageAlignUp len.toNat → (Y b).mem.perm a = none := fun b a ha => by
    have := Q812AM3.canMap_none (hY b).2.2.2.2.2 ha
    rwa [show x + BitVec.ofNat 64 (a - x).toNat = a by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at this
  have hunU : ∀ b a, (a - x).toNat < pageAlignUp len.toNat → (U b).mem.perm a = none := fun b a ha => by
    rw [← (hmq b a).1, ← (W1 b).perm a]; exact hun b a ha
  have imgU : ∀ b a, InImage a → (U b).mem.perm a = (s b).mem.perm a := fun b a ha => by
    obtain ⟨v0, hv0, -⟩ := hT0 b
    rw [((P.post b).1.2.1 a ha).1, hv0.mem]; exact (G.toGS.wr b).perm a
  have nimgX : ∀ a, (a - x).toNat < pageAlignUp len.toNat → ¬ InImage a := fun a ha =>
    nimg_reg (hc.ld false) (hc.eok false) (fun a' h1 h2 => by
      rw [← imgU false a' h2]; exact hunU false a' h1) v4 v2 v5 ha
  have hxr : ∀ i, i < 16 → IsRw (M b) (x + BitVec.ofNat 64 i) := fun i hi => by
    have hd : (x + BitVec.ofNat 64 i - x).toNat < pageAlignUp len.toNat := by
      rw [addsub]; simp; omega
    exact (W2 b).isRw (Q812CI.mz_new hd (hun b _ hd)).2.1
  have WGb : Q772.Wrote (WG ((U false).regs.read 0) x p.sc) (M b)
      (mGF (M b) ((U false).regs.read 0) x len (cn b) p.sc c (sizeClassUnits p.sc * 16) (u b) 0#8) :=
    wrote_mGF (fun i hi => trR (W1 b) (W2 b) (hrA b i hi)) hxr
      (fun i hi => trR (W1 b) (W2 b) (hu b i hi)) (fun i hi => trR (W1 b) (W2 b) (hac b i hi))
      (fun i hi => trR (W1 b) (W2 b) (hcn b i hi))
  have pvF : ∀ a, (T' b).mem.perm a = ((Y b).mem.mapZero x (pageAlignUp len.toNat)).perm a ∧
      (T' b).mem.vmMeta a = ((Y b).mem.mapZero x (pageAlignUp len.toNat)).vmMeta a := fun a => by
    rw [hT' b]; exact ⟨(WGb.perm a).trans ((W2 b).perm a), (WGb.vm a).trans ((W2 b).vm a)⟩
  have winS : ∀ a, Win (aB (s false).sp) 0x40 a → stackBelow p.stackLo (s b).sp a := fun a h =>
    win_stk hc b h
  refine ⟨fun a ha => ?_, fun a ho => ?_⟩
  · obtain ⟨u1, u2, u3⟩ := hUF ha
    have hnw : ¬ Win (aB (s false).sp) 0x40 a := fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl (winS a h)))))
    have hnr : ¬ (a - x).toNat < pageAlignUp len.toNat := fun h =>
      ha (Or.inr (Or.inr (Or.inl ⟨by rw [← u1]; exact hunU b a h, nimgX a h⟩)))
    have hnS : ¬ HeapStatic a := fun h => ha (Or.inr (Or.inl h))
    have hC : a.toNat < 16847384 ∨ 16847384 + 0x398 ≤ a.toNat := by
      by_cases h1 : a.toNat < 16847384
      · exact Or.inl h1
      by_cases h2 : 16847384 + 0x398 ≤ a.toNat
      · exact Or.inr h2
      exact absurd (Or.inl (by unfold InRange; rw [tCtx]; omega)) hnS
    have hng : ¬ WG ((U false).regs.read 0) x p.sc a := by
      rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · have hin : InMetaArea w.st ((U false).regs.read 0 + BitVec.ofNat 64 i) :=
          ⟨ma, hma, by rw [toNat_addc _ _ (by omega)]; omega, by rw [toNat_addc _ _ (by omega)]; omega⟩
        have hni : ¬ InImage ((U false).regs.read 0 + BitVec.ofNat 64 i) := (hsep.1 _ (Or.inr (Or.inl hin))).2.2.2
        rcases hamR (Or.inr (Or.inl hin)) with h | h
        · refine ha (Or.inl ⟨h, Q812Fr2.meta_noLive hsi hsep habs hin, ?_⟩)
          exact meta_noFlight hsi hflo hi
        · exact ha (Or.inr (Or.inr (Or.inl ⟨h, hni⟩)))
      · have hd : (x + BitVec.ofNat 64 i - x).toNat < pageAlignUp len.toNat := by
          rw [addsub]; simp; omega
        exact hnr hd
      · exact hnS (hs_uAd p.sc i hsc hi)
      · exact hnS (hs_aAd p.sc i hsc hi)
      · refine hnS (Or.inl ?_)
        unfold InRange
        rw [toNat_addc _ _ (by rw [tC0c]; omega), tC0c, tCtx]; omega
    have z := Q812AM3.mapZ_out (m := (Y b).mem) hnr
    refine ⟨?_, ?_, ?_⟩
    · rw [(pvF a).1, z.1, (W1 b).perm a, (hmq b a).1, u1]
    · rw [(pvF a).2, z.2.1, (W1 b).vm a, (hmq b a).2.1, u2]
    · rw [hT' b, WGb.rd a hng, (W2 b).rd a hnw, z.2.2, (W1 b).rd a hnw, (hmq b a).2.2 hC, u3]
  · have hsm : ((Y b).mem.perm a).isSome := by
      rw [(W1 b).perm a, (hmq b a).1]; exact hoth a ho
    have z := mz_some (x := x) (n := pageAlignUp len.toNat) hsm
    obtain ⟨k1, k2⟩ := (P.post b).2.2.1.2.2.1 a ho
    refine ⟨?_, ?_⟩
    · rw [(pvF a).1, z.1, (W1 b).perm a, (hmq b a).1, k1, hv0.mem]; exact (G.toGS.wr b).perm a
    · rw [(pvF a).2, z.2.1, (W1 b).vm a, (hmq b a).2.1, k2, hv0.mem]; exact (G.toGS.wr b).vm a

theorem grpMFin3_of (hF : GrpMFin4 k env NI Q) : GrpMFin3 k env NI Q := by
  intro p s X w U H c len hL cn u mq hq Y M x W1 hYos hY W2
  obtain ⟨w', hw0, hx, hr, hrest⟩ := hF p s X w U H c len hL cn u mq hq Y M x W1 hYos hY W2
  have hsc := H.1.sc48
  have hctx : ∀ b, CtxRep (U b).mem w.st := by
    have H' := H
    obtain ⟨-, HW, M0, T0, G, hT0, -, P, -⟩ := H'
    exact fun b => ((P.post b).2.2.2.2.2.1).1.1
  refine ⟨w', hw0, hx, hr, fun T' hm h0 hos habi b => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := hrest T' hm h0 hos habi b
  rcases hq with ⟨hff, rfl, F⟩ | ⟨hff, rfl, F⟩
  · obtain ⟨q1, q2⟩ := grpPKMF H (mqi_sq U X hsc hctx) F.hA W1 (fun b => (hY b).1) W2 cn c u
      F.hrA (fun b i hi => (F.hu b i (by simp [leBytes64]; omega)).1)
      (fun b i hi => (F.hac b i (by simp [leBytes64]; omega)).1)
      (fun b i hi => (F.hcn b i (by simp [leBytes32]; omega)).1) T' hm b
    exact ⟨q1, q2, r1, r2, r3, r4, r5⟩
  · obtain ⟨q1, q2⟩ := grpPKMF H (mqi_sqW U X hsc hctx) F.hA W1 (fun b => (hY b).1) W2 cn c u
      F.hrA (fun b i hi => (F.hu b i (by simp [leBytes64]; omega)).1)
      (fun b i hi => (F.hac b i (by simp [leBytes64]; omega)).1)
      (fun b i hi => (F.hcn b i (by simp [leBytes32]; omega)).1) T' hm b
    exact ⟨q1, q2, r1, r2, r3, r4, r5⟩

end

end Q812AS.VM.VX

namespace Q812AS

/-- The published statement from `GrpMFin4` alone. -/
theorem allocSlot_dev29_q851l_oai
    (hF : ∀ k, Arm64Ct.KernelOk k → ∀ env, VM.VX.GrpMFin4 k env V4.K.NIvK (QSX env)) :
    ASGoal :=
  allocSlot_dev28 (fun k hk env => VM.VX.grpMFin3_of (hF k hk env))

end Q812AS
end

theorem solution : type_of% @Q812AS.allocSlot_dev29_q851l_oai := @Q812AS.allocSlot_dev29_q851l_oai
