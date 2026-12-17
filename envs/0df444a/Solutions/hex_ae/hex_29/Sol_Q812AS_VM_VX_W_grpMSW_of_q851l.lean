-- Prove2me | solution 1 for Q812AS.VM.VX.W.grpMSW_of_q851l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:43:59.701576+00:00
-- url     : https://prove2.me/submissions/bf06e44a-3ec7-49c9-ae7c-352a5e08c99c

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
import Theorems.hex_dd.hex_31.Thm_Arm64Ct_ctTraceEquiv_append
import Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_66.hex_cc.Thm_ChachaPolyCt_ml2_vaRoomGap
import Theorems.hex_ee.hex_fc.Thm_ChachaPolyCt_ml2_vaRoomStep

section
-- module Solutions.Q851L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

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

theorem code_write32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Code m) (ha : RwN m a 4) :
    Code (m.write32 a v) := by
  unfold Mem.write32
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))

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
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem toNat_add_ofNat (G : BitVec 64) (x : Nat) (h : G.toNat + x < 2 ^ 64) :
    (G + BitVec.ofNat 64 x).toNat = G.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  rw [this]; exact Nat.mod_eq_of_lt h

theorem add_ofNat_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  bv_omega

/-! ## Geometry of groups -/

theorem si_metaAreas {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h


/-! ## User blocks -/


/-! ## Memory transfer -/

/-! ## Groups in memory -/


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

end Q812Fr2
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

theorem wrote_w64' {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') (a v : BitVec 64)
    (ha : Q772.InSet A a 8) (h : Q772.RwN m a 8) : Q772.Wrote A m (m'.write64 a v) :=
  w.trans (Q772.Wrote.w64 v ha (w.rwN h))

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

theorem c_cs64 (x y : BitVec 64) :
    ConditionHolds .CS (fsub64 x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, fsub64_c]

end Q812C
end

section
-- module Solutions.Q851L.Q812.Calloc2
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

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).fst = x - y := by
  unfold AddWithCarry64; simp; bv_omega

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

theorem le16 (v : BitVec 16) : v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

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

theorem u16_read {m : Memory} {a : BitVec 64} {v : BitVec 16} (h : BytesAt m a (leBytes16 v)) :
    m.read16 a = v ∧ m.canRead a 2 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 2 (Nat.le_refl _))⟩
  unfold Mem.read16
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le16 v

/-! ## The flags word of a `meta` -/

/-! ## Read-only data: the size-class table -/

theorem units_le : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc ∧ sizeClassUnits sc ≤ 8191 := by
  decide

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q851L.Q812.ReallocFlags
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
-- module Solutions.Q851L.Q812.ReallocL
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `realloc`: the inlined `get_meta` (`0x100cd60`–`0x100ce40`)

From the end of the prologue (`x19 = p`, `x21 = n`) through the in-band header, the group
`meta`, its `mem` back pointer, the `last_idx`, `avail_mask`/`freed_mask` checks, the
`meta_area` check word and the size-class checks, reading what `Q812C.AZ` describes (the same
reads as `__malloc_allzerop`). The run ends at `0x100ce40` with the decoded view `vC`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR fsub64 fsub32 flog)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_csel64 (u : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) u
      = { u with regs := u.regs.write d (if ConditionHolds c u.pstate then u.regs.read n
          else u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm]

/-! ## The whole decode, and the dispatch at `0x100ceec` -/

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

/-! ## The size class of the request (brute force over the requests that fit in place) -/

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized


/-! ## `set_size` instruction semantics -/

/-! ## The representation facts across `set_size`'s stores -/



/-! ## The in-place path -/

end Q812Re
end

section
-- module Solutions.Q851L.Q812.Svc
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
  · exact Q772.code_write64 _ (Q772.code_write64 _ (hS b).code (hw1 b))
      (Q772.rwN_write64 _ _ (hw2 b))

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
  · exact Q772.code_write64 _ (hS b).code (hw b)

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

theorem SV.cast {E u : State} {X SP X' SP' : BitVec 64} {m m' : Memory}
    {v v' : BitVec 5 → BitVec 64} {ps : Option PState} {O : LinuxOsState}
    (h : SV E u X SP m v ps O) (hX : X = X') (hSP : SP = SP') (hm : m = m')
    (hv : ∀ j, v j = v' j) : SV E u X' SP' m' v' ps O := by
  subst hX; subst hSP; subst hm; exact h.regs_eq hv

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
-- module Solutions.Q851L.Q812.L2Sub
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
  refine stR h2 hlA 0xa204 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100b208#64 29 (fun b => (T2 b).sp) rfl
    (fun b => by rw [Q812W2.x_movsp]; rw [(h2 b).pc]; rfl) (fun T3 h3 => ?_)
    (hi := fun e => by cases e)
  -- str x19, [sp, #0x10]
  refine stStr h3 hlA hAl 0xa208 19 16#64 0x100b20c#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w16 b))) (fun T4 h4 => ?_)
  -- mov x19, x0
  refine stR h4 hlA 0xa20c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) 0x100b210#64 19 (fun _ => x) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (h4 b).regs]; simp only [upd_apply]; rw [hx b, (h4 b).pc]; rfl)
    (fun T5 h5 => ?_)
  -- b.hi (not taken)
  refine stJ h5 hlA 0xa210 (.bCond .HI 16#64) 0x100b214#64 rfl
    (fun b => by rw [Q812R3S.x_bcN _ _ _ (by rw [(h5 b).fl _ rfl]; exact c_hi_cmn x hx4), (h5 b).pc]; rfl)
    (fun T6 h6 => ?_)
  -- the frame's memory
  have F := fun b => rd_frame3 (m b) (SP + 0xffffffffffffffe0#64) (v b 29) (v b 30) (v b 19)
    (by rw [hAn]; omega)
  -- ldr x19, [sp, #0x10]
  refine stLdrSp h6 hlA hAl 0xa214 19 16#64 0x100b218#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w16 b))))
    (fun T7 h7 => ?_)
  -- ldp x29, x30, [sp], #0x20
  refine stLdpPost h7 hlA hAl 0xa218 0x20#64 0x100b21c#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w0 b))))
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w8 b))))
    (fun T8 h8 => ?_)
  have hSP : SP + 0xffffffffffffffe0#64 + 0x20#64 = SP := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero SP
  have H8 := fun b => (h8 b).cast rfl hSP rfl (upd_restore (v b) _ _ _ _ _ (F b).2.2 (F b).1 (F b).2.1)
  -- ret
  refine stJ H8 hlt 0xa21c (.ret (.gpr 30#5)) r rfl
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
-- module Solutions.Q851L.Q812.L2Kern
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

/-! ## Cross-run equality of the non-placing calls -/

theorem allPerm_congr {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a) (p : Option Perm → Bool) :
    ∀ (n : Nat) (a : BitVec 64), m₁.allPerm p a n = m₂.allPerm p a n
  | 0, _ => rfl
  | n + 1, a => by
    unfold Mem.allPerm
    rw [hp a, allPerm_congr hp p n]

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
-- module Solutions.Q851L.Q812.L2Wrap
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

theorem x_b (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.setPC]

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

theorem valid_congr {m m' : Memory} {base : BitVec 64} {size : Nat} (hp : ∀ a, m'.perm a = m.perm a)
    (h : ValidMmapAddr m base size) : ValidMmapAddr m' base size := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  unfold Mem.canMap at *
  rw [allPerm_congr hp]; exact h6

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
-- module Solutions.Q851L.Q812.AllocMetaV3_G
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
open Q812CF4 (Ag sLd )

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
  · exact Q772.code_write64 _ (Q772.code_write64 _ (hS b).code (hw1 b))
      (Q772.rwN_write64 _ _ (hw2 b))

end

/-! ## The frame -/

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
  refine stR h2 hlA 0xc11c (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100d120#64 29
    (fun _ => B + 0xffffffffffffffc0#64) rfl
    (fun b => by
      rw [Q812W2.x_movsp, show (T2 b).regs.write 29 (T2 b).sp =
        (T2 b).regs.write 29 (B + 0xffffffffffffffc0#64) by rw [(h2 b).sp], (h2 b).pc]
      rfl) (fun T3 h3 => ?_)
    (hi := fun e => by cases e)
  -- b.ne (not taken)
  refine stJ h3 hlA 0xc120 (.bCond .NE 0x70#64) 0x100d124#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcN _ _ _ (by rw [(h3 b).fl _ rfl]; exact c_ne_tst _ (by rw [h5]; rfl)), (h3 b).pc]
      rfl) (fun T4 h4 => ?_)
  -- stp x19, x20, [sp, #0x10]
  refine stStp h4 hlA hAl 0xc124 19 20 16#64 0x100d128#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w16 b)))
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w24 b))) (fun T5 h5' => ?_)
  -- mov x20, x0
  refine stR h5' hlA 0xc128 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) 0x100d12c#64 20
    (fun _ => av 0#5) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T5 b).regs.read 0#5 = av 0#5 from ((h5' b).regs 0#5).trans (hva b 0#5 (by decide)), (h5' b).pc]
      rfl) (fun T6 h6 => ?_)
  -- mov x0, #0x7ffffffffffffffe
  refine stR h6 hlA 0xc12c (.logicalImm .W64 .ORR (.gpr 0#5) .xzr 0x7ffffffffffffffe#64) 0x100d130#64 0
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
  refine stJ h8 hlA 0xc134 (.bCond .HI 0x74#64) 0x100d138#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcN _ _ _ (by
        rw [(h8 b).fl _ rfl, Q812Re.c_hi64]
        exact decide_eq_false (by show ¬ (9223372036854775806 < (av 1#5).toNat); omega)), (h8 b).pc]
      rfl) (fun T9 h9 => ?_)
  -- stp x21, x22, [sp, #0x20]
  refine stStp h9 hlA hAl 0xc138 21 22 32#64 0x100d13c#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
      (Q772.rwN_write64 _ _ (w32 b)))))
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
      (Q772.rwN_write64 _ _ (w40 b))))) (fun T10 h10 => ?_)
  have W3 : ∀ b, Q772.Wrote (Win B 0x40) (m b) (((((((m b).write64 (B + 0xffffffffffffffc0#64) (v b 29)).write64
      (B + 0xffffffffffffffc0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffc0#64 + 16#64)
      (v b 19)).write64 (B + 0xffffffffffffffc0#64 + 16#64 + 8#64) (v b 20)).write64
      (B + 0xffffffffffffffc0#64 + 32#64) (v b 21)).write64 (B + 0xffffffffffffffc0#64 + 32#64 + 8#64) (v b 22)) :=
    fun b => Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64'
      (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b)) _ _ i8 (w8 b))
      _ _ i16 (w16 b)) _ _ i24 (w24 b)) _ _ i32 (w32 b)) _ _ i40 (w40 b)
  -- mov w19, w3
  refine stR h10 hlA 0xc13c (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0) 0x100d140#64 19
    (fun _ => zx (av 3#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T10 b).regs.read 3#5 = av 3#5 from ((h10 b).regs 3#5).trans (hva b 3#5 (by decide)), (h10 b).pc]
      rfl) (fun T11 h11 => ?_)
  -- mov w22, w2
  refine stR h11 hlA 0xc140 (.logicalShift .W32 .ORR (.gpr 22#5) .xzr (.gpr 2#5) .LSL 0) 0x100d144#64 22
    (fun _ => zx (av 2#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T11 b).regs.read 2#5 = av 2#5 from ((h11 b).regs 2#5).trans (hva b 2#5 (by decide)), (h11 b).pc]
      rfl) (fun T12 h12 => ?_)
  -- mov w21, w4
  refine stR h12 hlA 0xc144 (.logicalShift .W32 .ORR (.gpr 21#5) .xzr (.gpr 4#5) .LSL 0) 0x100d148#64 21
    (fun _ => zx (av 4#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T12 b).regs.read 4#5 = av 4#5 from ((h12 b).regs 4#5).trans (hva b 4#5 (by decide)), (h12 b).pc]
      rfl) (fun T13 h13 => ?_)
  -- tbnz w19, #4 (not taken)
  refine stJ h13 hlA 0xc148 (.tbz .W32 true (.gpr 19#5) 4 0x74#64) 0x100d14c#64 rfl
    (fun b => by
      rw [x_tbnz4N _ 19#5 rfl (by rw [show (T13 b).regs.read 19#5 = zx (av 3#5) from (h13 b).regs 19#5]; exact hfx),
        (h13 b).pc]
      rfl) (fun T14 h14 => ?_)
  -- sxtw x2, w22
  refine stR h14 hlA 0xc14c (.bitfield .W64 .SBFM (.gpr 2#5) (.gpr 22#5) 0 31) 0x100d150#64 2
    (fun _ => sxtwV (zx (av 2#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T14 b).regs.read 22#5 = zx (av 2#5) from (h14 b).regs 22#5, (h14 b).pc]
      rfl) (fun T15 h15 => ?_)
  -- sxtw x4, w21
  refine stR h15 hlA 0xc150 (.bitfield .W64 .SBFM (.gpr 4#5) (.gpr 21#5) 0 31) 0x100d154#64 4
    (fun _ => sxtwV (zx (av 4#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T15 b).regs.read 21#5 = zx (av 4#5) from (h15 b).regs 21#5, (h15 b).pc]
      rfl) (fun T16 h16 => ?_)
  -- mov x0, x20
  refine stR h16 hlA 0xc154 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) 0x100d158#64 0
    (fun _ => av 0#5) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T16 b).regs.read 20#5 = av 0#5 from (h16 b).regs 20#5, (h16 b).pc]
      rfl) (fun T17 h17 => ?_)
  -- sxtw x3, w19
  refine stR h17 hlA 0xc158 (.bitfield .W64 .SBFM (.gpr 3#5) (.gpr 19#5) 0 31) 0x100d15c#64 3
    (fun _ => sxtwV (zx (av 3#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T17 b).regs.read 19#5 = zx (av 3#5) from (h17 b).regs 19#5, (h17 b).pc]
      rfl) (fun T18 h18 => ?_)
  -- movz x8, #222
  refine stR h18 hlA 0xc15c (.moveWide .W64 .MOVZ (.gpr 8#5) 0xde#16 0) 0x100d160#64 8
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
      (by rw [e1]; obtain ⟨base, hb⟩ := hgap b; exact ⟨base, valid_congr (fun a => (WU b).perm a) hb⟩)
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
        rw [((WU b).isRw (hW b a ha)).1]; rfl
  have WK : ∀ b a, Win B 0x40 a → IsRw (wrapSvcState (T19 b) (k (T19 b))).mem a := fun b a ha =>
    cells_isRw (CK b a ha) ((WU b).isRw (hW b a ha))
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
  refine stJ h22 hlA 0xc16c (.bCond .NE 0x14#64) 0x100d180#64 rfl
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
    Q772.read64_congr (P := Win B 0x40) (fun a ha => R b a ha) x hx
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
  have H26 := fun b => (h26 b).cast rfl hSP rfl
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
  refine stJ H26 hlt 0xc18c (.b 0xffffffffffffe070#64) 0x100b1fc#64 rfl
    (fun b => by rw [x_b, (H26 b).pc]; rfl) (fun T27 h27 => ?_)
  have X4 : ((k (T19 false)).regs.read 0).toNat + 4096 < 2 ^ 64 := by omega
  refine sysretRun (r := r) (x := (k (T19 false)).regs.read 0) h27 hlt hal (by omega)
    (fun b a ha => WK b a (sBB a ha)) (fun b => by simp only [mmRegsI, upd]; exact hr b) (fun b => rfl) X4 (fun T28 M28 W28 h28 => ?_)
  exact h T28 T19 M28 _ WU (fun b => ⟨e0 b, e1 b, e2 b, e3 b⟩) (fun b => (h19 b).os) PL
    (fun b => (W28 b).mono sBB) h28

end Q812CI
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

/-! ## Writes -/

theorem rw_wS {m : Memory} {a : BitVec 64} (sz : MemWidth) (ea x : BitVec 64) (h : IsRw m a) :
    IsRw (m.writeSized sz ea x) a := by
  cases sz <;> simp only [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64] <;>
    repeat (first | exact h | apply Q772.isRw_write8)

theorem code_wS {m : Memory} (sz : MemWidth) (ea x : BitVec 64) (h : Q772.Code m)
    (hw : Q772.RwN m ea sz.bytes) : Q772.Code (m.writeSized sz ea x) := by
  have k : ∀ i, i < sz.bytes → IsRw m (ea + BitVec.ofNat 64 i) := hw
  cases sz
  · exact Q772.code_write8 _ h (by have := k 0 (by decide); simpa using this)
  · simp only [Mem.writeSized, Mem.write16]
    refine Q772.code_write8 _ (Q772.code_write8 _ h ?_) ?_
    · exact k 0 (by decide)
    · exact Q772.isRw_write8 _ _ _ _ (k 1 (by decide))
  · exact Q772.code_write32 _ h hw
  · exact Q772.code_write64 _ h hw

theorem rd_wS_ne {m : Memory} (sz : MemWidth) (ea x a : BitVec 64)
    (h : ∀ j, j < sz.bytes → a ≠ ea + BitVec.ofNat 64 j) :
    (m.writeSized sz ea x).read8 a = m.read8 a := by
  cases sz
  · simp only [Mem.writeSized]; rw [Q772.read8_write8, if_neg]
    have := h 0 (by decide); simpa using this
  · simp only [Mem.writeSized, Mem.write16]
    rw [Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]
  · simp only [Mem.writeSized, Mem.write32]
    rw [Q772.read8_write8, if_neg (h 3 (by decide)), Q772.read8_write8, if_neg (h 2 (by decide)),
      Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]
  · simp only [Mem.writeSized, Mem.write64]
    rw [Q772.read8_write8, if_neg (h 7 (by decide)), Q772.read8_write8, if_neg (h 6 (by decide)),
      Q772.read8_write8, if_neg (h 5 (by decide)), Q772.read8_write8, if_neg (h 4 (by decide)),
      Q772.read8_write8, if_neg (h 3 (by decide)), Q772.read8_write8, if_neg (h 2 (by decide)),
      Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]

theorem bytesAt_wS {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (sz : MemWidth)
    (ea x : BitVec 64) (hb : BytesAt m a bs)
    (h : ∀ i, i < bs.length → ∀ j, j < sz.bytes → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j) :
    BytesAt (m.writeSized sz ea x) a bs := fun i hi =>
  ⟨rw_wS sz ea x (hb i hi).1, by rw [rd_wS_ne sz ea x _ (h i hi)]; exact (hb i hi).2⟩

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

/-- A carved `meta` record: `base + 24 + 40 k` of a `meta_area` page. -/
theorem meta_geom {st : MallocngState} (hsi : StateInv st) {M : BitVec 64}
    (h : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, M = ma.base + BitVec.ofNat 64 (24 + 40 * k)) :
    ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  have := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at this
  exact ⟨ma, hma, k, by omega, rfl, this.2.1, this.2.2.2.1⟩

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

theorem c_eq_cmn1 (x : BitVec 64) (h : x.toNat < 2 ^ 48) :
    ConditionHolds .EQ (AddWithCarry64 x 1#64 false).2 = false := by
  have e : (AddWithCarry64 x 1#64 false).2.z = ((AddWithCarry64 x 1#64 false).1 == 0#64) := rfl
  simp only [ConditionHolds, e, Q812W2.addWC_add]
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h'; have := congrArg BitVec.toNat h'
  rw [BitVec.toNat_add] at this; simp at this; omega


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

theorem pau_pos (n : Nat) (h : 0 < n) : 0 < pageAlignUp n := by
  unfold pageAlignUp PAGE_SIZE
  have := Nat.div_mul_le_self (n + 4095) 4096
  have : 4096 ≤ n + 4095 := by omega
  have : 1 ≤ (n + 4095) / 4096 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  omega

theorem pau_mod (n : Nat) : pageAlignUp n % 4096 = 0 := by
  unfold pageAlignUp PAGE_SIZE; exact Nat.mul_mod_left _ _

theorem pau_ge (n : Nat) : n ≤ pageAlignUp n := by
  unfold pageAlignUp PAGE_SIZE
  have := Nat.lt_div_mul_add (a := n + 4095) (b := 4096) (by omega)
  omega

/-- A read-write placement with the budget: memory `mapZero`, the budget less `size`. -/
theorem mmapRW (u : State) (x : BitVec 64) (size : Nat) (hs : size ≤ u.physMemAvail) :
    (execMmapAt u x size MMAP_PROT_RW).mem = u.mem.mapZero x size ∧
    (execMmapAt u x size MMAP_PROT_RW).os = { u.os with physMemAvail := u.physMemAvail - size } := by
  unfold execMmapAt
  rw [if_neg (by decide), if_neg (by simp; omega)]
  exact ⟨rfl, rfl⟩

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

theorem mz_old {m : Memory} {x a : BitVec 64} {n : Nat} (h : ¬ ((a - x).toNat < n ∧ m.perm a = none)) :
    (m.mapZero x n).cells a = m.cells a := by
  rw [mz_cells, if_neg h]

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

theorem wrapZ_eq (u r : State) (x : BitVec 64) (n : Nat) (hr : r.mem = u.mem.mapZero x n) :
    (wrapSvcState u r).mem = u.mem.mapZero x n := by
  cases hm : (wrapSvcState u r).mem with
  | mk c =>
  cases hz : u.mem.mapZero x n with
  | mk c' =>
  congr 1
  funext a
  have e1 : c a = (wrapSvcState u r).mem.cells a := by rw [hm]
  have e2 : c' a = (u.mem.mapZero x n).cells a := by rw [hz]
  rw [e1, e2, Q812Sv.wrap_cells, hr]
  split
  · rename_i hf
    have : u.mem.perm a ≠ none := by intro h; rw [h] at hf; cases hf
    rw [mz_old (fun h => this h.2)]
  · rfl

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

theorem SC.sec (c : SC env p s) (b : Bool) : MSecPre env p (s b) := (c.pre b).2.2.2.2.2.1
theorem SC.s0 (c : SC env p s) : ¬ p.sec.regs 0 := (c.pre false).2.2.2.2.2.2.1
theorem SC.stk (c : SC env p s) (b : Bool) : StackOk p.stackLo (allocSlotStack p.sc) (s b) :=
  (c.pre b).2.2.2.2.2.2.2.2.1
theorem SC.sc48 (c : SC env p s) : p.sc < 48 := (c.pre false).2.2.2.2.2.2.2.2.2.2.2.1
theorem SC.phys (c : SC env p s) (b : Bool) :
    (if metaShort p.st (slotDepth p.sc) then 8192 else 0) + 1081344 ≤ (s b).physMemAvail :=
  (c.pre b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem SC.bB (c : SC env p s) : 1081344 ≤ p.B := (c.pre false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem SC.va (c : SC env p s) (b : Bool) :
    VaRoom (s b).mem ((if metaShort p.st (slotDepth p.sc) then 1 else 0) + 1) p.B :=
  (c.pre b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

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

/-- The frame lies in the stack below the entry `sp`. -/
theorem SC.faStk (c : SC env p s) (b : Bool) {a : BitVec 64} (h : FA (aB (s false).sp) a) :
    stackBelow p.stackLo (s b).sp a := by
  obtain ⟨c', hc', rfl⟩ := h
  have h1 := (c.stk false).1; unfold allocSlotStack at h1
  have h2 := c.aBn
  unfold stackBelow; rw [c.sp b, toNat_add_ofNat _ _ (by omega)]; omega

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
open Q812CI (fa clM MX hgOf avOf fmOf clS AvB u32At_w32 ML)

theorem aB_add (SP : BitVec 64) : aB SP + 0x60#64 = SP := by
  unfold aB
  rw [BitVec.add_assoc, show (0xffffffffffffffa0#64 + 0x60#64 : BitVec 64) = 0#64 from by decide,
    BitVec.add_zero]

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

open Q812CI (fa hgOf ML)
open Q812L2
open Q812C (TR upd)

theorem vr_tr {m m' : Memory} {k k' B : Nat} (hp : ∀ a, m'.perm a = m.perm a) (hk : k' ≤ k)
    (h : VaRoom m k B) : VaRoom m' k' B := by
  obtain ⟨I, T, ⟨ivs, h1, h2, h3⟩, h4⟩ := h
  refine ⟨I, T, ⟨ivs, h1, h2, fun a ha hm => h3 a ha (by rw [← hp]; exact hm)⟩, ?_⟩
  have : k' * B ≤ k * B := Nat.mul_le_mul_right _ hk
  have : (I + k' + 1) * (B + 8192) ≤ (I + k + 1) * (B + 8192) := Nat.mul_le_mul_right _ (by omega)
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
open Q812CI (sBc )
open Q812CF4 (sLd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem sw_01 (x : Bool) : BitVec.setWidth 64 (BitVec.setWidth 32 (if x = true then 0#64 else 1#64)) =
    (if x = true then 0#64 else 1#64) := by cases x <;> rfl

theorem x_cset (u : State) (d : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false) :
    execInstPure (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) u =
      { u with regs := u.regs.write d (if ConditionHolds c u.pstate = true then 0#64 else 1#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg64, CpuState.writeReg, CpuState.advancePC, hd, sw_01]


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
-- module Solutions.Q851L.Q851.AllocSlot_GA13
/-!
# q812 `alloc_slot` (Brief T): the mapped group's tests at `0x100c214`–`0x100c22c`

`cmp w21, #0x1f; cset w1, le; bics wzr, w1, w21; b.ne 0x100c37c` (class `≤ 31` and even: obligation
`GrpMA`); `cmp w7, #0; ccmp x2, x6, #2, ne; b.lo 0x100c394` (not bouncing and `usage < 4·cnt`: obligation
`GrpMR`, count reduction); otherwise `0x100c230` (obligation `GrpMC`).
`grpMS_of hA hR hC : GrpMS`; `grpPre_of_MT hk hA hR hC hW hN8 : GrpPre`.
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

theorem cls_gt : ∀ sc, sc < 48 → ConditionHolds .GT (fsub32 (BitVec.ofNat 64 sc) 31#64) = decide (31 < sc) := by
  decide

theorem bics_ne : ∀ sc, sc < 48 → ConditionHolds .NE (bF (leV sc) sc) = decide (sc ≤ 31 ∧ sc % 2 = 0) := by
  decide

theorem z_b (B : Bool) : (fsub32 (if B = true then 0#64 else 1#64) 0#64).z = B := by cases B <;> decide

theorem cc_b4 : ConditionHolds .CC (PState.ofBits4 2#4) = false := by decide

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
-- module Solutions.Q851L.Q851.AllocSlot_GA16
/-!
# q812 `alloc_slot` (Brief T): count reduction, `0x100c394`–`0x100c3e8`

`and w1, w21, #3`, then by `sc % 4` and the group size `A = size·cnt` against `4096 << k`:
`sc%4 = 0`: `A > 32768 → cnt = 3`, `A > 8192 → cnt = 5`; `sc%4 = 1`: `A > 32768 → cnt = 2`;
`sc%4 = 2`: `A > 16384 → cnt = 3`; otherwise no change (`0x100c230`). A new count goes to
`0x100c3ec` with `x0 = x20 = cnt`. One generic theorem `red_of` over the register predicate serves
both entries (`GrpMR`: usage of `sc`; `GrpMAR`: paired usage): `grpMR_of`, `grpMAR_of`.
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

theorem and3 : ∀ sc, sc < 48 → BitVec.setWidth 64 (BitVec.ofNat 32 sc) &&& 3#64 = BitVec.ofNat 64 (sc % 4) := by
  decide

theorem c2_le (sc u : Nat) (hsc : sc < 48) : c2 sc u ≤ 32 := by
  unfold c2; split
  · omega
  · exact cntOf_le sc u hsc

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA17
/-!
# q812 `alloc_slot` (Brief T): count reduction for both entries

`grpMR_of h0 h3 : GrpMR` and `grpMAR_of h0 h3 : GrpMAR` from `red_of` (GA16): obligations at
`0x100c230` (no new count) and `0x100c3ec` (new count `n` in `x0`, `x20`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem gA_lt (X : MallocngState) (sc : Nat) (hsc : sc < 48) : gA X sc < 2 ^ 32 := by
  unfold gA
  have hu := Q812C.units_le sc hsc
  have hc := c2_le sc (X.usageByClass.getD sc 0#64).toNat hsc
  have := Nat.mul_le_mul (Nat.mul_le_mul_right 16 hu.2) hc
  omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA18
/-!
# q812 `alloc_slot` (Brief T): the reduced group's size, `0x100c3ec`–`0x100c404`

`mul x0, x24, x0; sub x3, x4, #1; mov x26, #-16; sub x26, x26, x0; add x0, x0, #16;
and x26, x26, x3; add x26, x26, x0`: `x0 = size·n + 16`, `x3 = 4095`, `x26` the page-rounded group
mapping size, then trimming at `0x100c408`. Generic `t3ec_of`; `grpRedS_of` for both entries.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem c4095 : (AddWithCarry64 4096#64 18446744073709551614#64 true).fst = 4095#64 := by decide

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA19
/-!
# q812 `alloc_slot` (Brief T): the group size and the trimming test, `0x100c230`–`0x100c25c`

`smull x27, w27, w20` (`a = 16·units·cnt`), `cmp w20, #7`, `sub x3, x4, #1`, `mov x26, #-16`,
`sub x26, x26, x27`, `eor w1, w5, #1`, `cset w0, le`, `add x27, x27, #16`, `and x26, x26, x3`,
`tst w0, w1`, `add x26, x26, x27`, `b.ne 0x100c408`: trimming (`cnt ≤ 7` and not bouncing) at
`0x100c408`, else the `mmap` set-up at `0x100c260`. Generic `t230_of`; `e230_of` for an entry
predicate; `grpMC_of`, `grpMAC_of`, `grpRedN_of`.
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

theorem x_tst (u : State) (q r : Bool) (h0 : u.regs.read 0#5 = if q = true then 0#64 else 1#64)
    (h1 : u.regs.read 1#5 = if r = true then 0#64 else 1#64) :
    execInstPure (.logicalShift .W32 .ANDS .xzr (.gpr 0#5) (.gpr 1#5) .LSL 0) u =
      { u with pstate := tF q r, pc := u.pc + 4#64 } := by
  cases q <;> cases r <;> simp [h0, h1, tF]

theorem ne_tF (q r : Bool) : ConditionHolds .NE (tF q r) = !(q || r) := by cases q <;> cases r <;> rfl

theorem c_gt7 : ∀ c, c ≤ 32 → ConditionHolds .GT (fsub32 (BitVec.ofNat 64 c) 7#64) = decide (7 < c) := by
  decide

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA21
/-!
# q812 `alloc_slot` (Brief T): single-slot trimming, `0x100c408`–`0x100c450`

`rr = round_up(req + 20, 4096)` in `x25`; if `rr < 16·units + 16` the group is one slot of `rr`
bytes (`x26 = rr`, `w20 = 1`); else if `rr < 16384` nothing changes; else if `usage ≥ 2·cnt`
nothing changes, otherwise one slot. All paths go to the `mmap` set-up `0x100c260`. Generic
`trim_of` over the register predicate; the outcomes are listed by `TrimRes`.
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

theorem lsl_v : ∀ c, c ≤ 32 → BitVec.setWidth 64 (BitVec.setWidth 32
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then BitVec.setWidth 64 (BitVec.ofNat 32 c <<< 1)
      else BitVec.setWidth 64 ((BitVec.ofNat 32 c &&& 2147483647#32) <<< 1))) = BitVec.ofNat 64 (2 * c) := by
  decide

theorem sxtw_v : ∀ c, c ≤ 64 → (BitVec.ofNat 64 c &&& 4294967295#64 |||
    (if (BitVec.ofNat 64 c)[31] = true then 18446744073709551615#64 else 0#64) &&& 18446744069414584320#64) =
      BitVec.ofNat 64 c := by
  decide

theorem sw_cnt2 : ∀ c, c ≤ 32 →
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 c))) = BitVec.ofNat 64 c := by
  decide

theorem sw_cnt3 : ∀ c, c ≤ 32 → BitVec.setWidth 64 (BitVec.ofNat 32 c) = BitVec.ofNat 64 c := by
  decide

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA22
/-!
# q812 `alloc_slot` (Brief T): trimming for every entry

`trim_of` (GA21) for the four `GrpX … 0x100c408 … trimC` entries (`grpXtrim_of`) and the two
reduced-count entries `GrpT408` (`grpT408_of`): obligations at the `mmap` set-up `0x100c260` with the
trimming outcome `TrimRes`. `grpPre_of_MM` collects every remaining obligation.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem newCnt_le (sc A n : Nat) (h : newCnt sc A = some n) : n ≤ 5 := by
  unfold newCnt at h
  split at h
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h
  · split at h
    · split at h
      · cases h; omega
      · cases h
    · split at h
      · split at h
        · cases h; omega
        · cases h
      · cases h

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM1
/-!
# q812 `alloc_slot` (Brief T): the mapped group's set-up, part 1 (`0x100c27c`–`0x100c2c4`)

After `mmap` returned `x0 = base`: `cmn x0, #1; b.eq` (not taken: `base < 2^48`), then the start of
the group's set-up: `x26 = len >> 12` (pages), `x3 = m->flags` word with the pages inserted
(`bfi x3, x26, #12, #52`) stored back, `x1 = (0xff0 / size) - 1` clamped to `[0, cnt - 1]` (the
`active_idx`), `x2 = cnt - 1`, `x28 = sxtw cnt`, `ctx.mmap_counter += 1`.

`segA`: generic in the memory and the registers.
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

/-! ## Instructions -/

theorem xg_udiv (u : State) (n : BitVec 64) (hn : u.regs.read 24#5 = n) (h0 : n ≠ 0#64) :
    execInstPure (.dataProc2 .W64 .UDIV (.gpr 1#5) (.gpr 2#5) (.gpr 24#5)) u =
      { u with regs := u.regs.write 1#5 (u.regs.read 2#5 / n), pc := u.pc + 4#64 } := by
  simp [execDataProc2, hn, h0]

theorem xg_lsr26 (u : State) :
    execInstPure (.bitfield .W64 .UBFM (.gpr 26#5) (.gpr 26#5) 12 63) u =
      { u with regs := u.regs.write 26#5 (pgV (u.regs.read 26#5)), pc := u.pc + 4#64 } := by
  simp; rw [if_pos (by decide)]; rfl

theorem xg_bfi3 (u : State) :
    execInstPure (.bitfield .W64 .BFM (.gpr 3#5) (.gpr 26#5) 52 51) u =
      { u with regs := u.regs.write 3#5 (u.regs.read 3#5 &&& 4095#64 |||
        (u.regs.read 26#5 &&& 4503599627370495#64) <<< 12), pc := u.pc + 4#64 } := by
  simp; rw [if_neg (by decide)]

theorem xg_sub1 (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) 0x001#12 false) u =
      { u with regs := u.regs.write d (sub1V (u.regs.read n)), pc := u.pc + 4#64 } := by
  simp [hd, hn]; rfl

theorem xg_add1 (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .ADD (.gpr d) (.gpr n) 0x001#12 false) u =
      { u with regs := u.regs.write d (add1V (u.regs.read n)), pc := u.pc + 4#64 } := by
  simp [hd, hn]; rfl

theorem xg_cmp (u : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) u =
      { u with pstate := cmpF (u.regs.read n) (u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execAddSubShift, hn, hm]; rfl

theorem xg_cmp0 (u : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) 0x000#12 false) u =
      { u with pstate := cmp0F (u.regs.read n), pc := u.pc + 4#64 } := by
  simp [hn]; rfl

theorem xg_cselLT (u : State) :
    execInstPure (.condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) (.gpr 2#5) .LT) u =
      { u with regs := u.regs.write 1#5 (selLT u.pstate (u.regs.read 1#5) (u.regs.read 2#5)), pc := u.pc + 4#64 } := by
  simp [execCondSelect]; rfl

theorem xg_cselGE (u : State) :
    execInstPure (.condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) .xzr .GE) u =
      { u with regs := u.regs.write 1#5 (selGE u.pstate (u.regs.read 1#5)), pc := u.pc + 4#64 } := by
  simp [execCondSelect]; rfl

theorem xg_cmn1 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 0x001#12 false) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 1#64 false).2, pc := u.pc + 4#64 } := by
  simp

theorem xg_bcN (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = false) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + 4#64 } := by
  simp only [execInstPure, h]; rfl

theorem xg_sxtw28 (u : State) :
    execInstPure (.bitfield .W64 .SBFM (.gpr 28#5) (.gpr 20#5) 0 31) u
      = { u with regs := u.regs.write 28#5 (sxtwV (u.regs.read 20#5)), pc := u.pc + 4#64 } :=
  x_sxtw u 28#5 20#5 rfl rfl

/-- A register write with effects `eff` (both runs). -/
theorem stRE {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (d : BitVec 5) (x : Bool → BitVec 64) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := (S b).regs.write d (x b), pc := Y })
    (he : ∀ b, instEffects (S b) { S b with regs := (S b).regs.write d (x b), pc := Y } i = eff)
    (hc : Arm64Ct.Clean eff)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec hx he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, fun j => by
    show ((S b).regs.write d (x b)).read j = _
    rw [Q812C.rd_wr]; unfold upd; split
    · rfl
    · exact H.regs j, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os, H.code⟩

/-! ## The run -/

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

/-- `0x100c27c`–`0x100c2c4`. -/
theorem segA {S : Bool → State} {ps : Bool → Option PState} {x mA len : BitVec 64} {c sz : Nat}
    {cn : Bool → BitVec 32}
    (hS : ∀ b, SV (E b) (S b) 0x100c27c#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h0 : ∀ b, v b 0#5 = x) (hx : x.toNat < 2 ^ 48) (h19 : ∀ b, v b 19#5 = mA)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 c) (h22 : ∀ b, v b 22#5 = 0x1011000#64)
    (h24 : ∀ b, v b 24#5 = BitVec.ofNat 64 sz) (hsz : BitVec.ofNat 64 sz ≠ 0#64)
    (h26 : ∀ b, v b 26#5 = len)
    (hrA : ∀ b, Q772.RwN (m b) (mA + 0x20#64) 8)
    (hcn : ∀ b, U32At (m b) (mallocCtxAddr + 0x0c#64) (cn b))
    (hd : ∀ i, i < 4 → ∀ j, j < 8 → mallocCtxAddr + 0x0c#64 + BitVec.ofNat 64 i ≠ mA + 0x20#64 + BitVec.ofNat 64 j)
    (h : ∀ (T : Bool → State) (pp : Bool → Option PState),
      (∀ b, ∃ w, SV (E b) (T b) 0x100c2c8#64 SP (mA2 (m b) mA len (cn b)) w (pp b) (O b) ∧
        w 1#5 = aiV sz c ∧ w 2#5 = sub1V (BitVec.ofNat 64 c) ∧ w 3#5 = add1V (BitVec.setWidth 64 (cn b)) ∧
        w 4#5 = mallocCtxAddr ∧ w 26#5 = pgV len ∧ w 28#5 = sxtwV (BitVec.ofNat 64 c) ∧
        ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 26#5 → j ≠ 28#5 → w j = v b j) →
      TR k s T Q) :
    TR k s S Q := by
  -- cmn x0, #1
  refine stF hS hlt 0xb27c (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 0x001#12 false) 0x100c280#64
    (fun _ => (AddWithCarry64 x 1#64 false).2) rfl
    (fun b => by rw [xg_cmn1, (hS b).regs, h0 b, (hS b).pc]; rfl) (fun T1 h1 => ?_)
  -- b.eq (not taken)
  refine stJ h1 hlt 0xb280 (.bCond .EQ 0x1d4#64) 0x100c284#64 rfl
    (fun b => by rw [xg_bcN _ _ _ (by rw [(h1 b).fl _ rfl]; exact Q812CI.c_eq_cmn1 x hx), (h1 b).pc]; rfl)
    (fun T2 h2 => ?_)
  -- movz x2, #0xff0
  refine stR h2 hlt 0xb284 (.moveWide .W64 .MOVZ (.gpr 2#5) 0x0ff0#16 0) 0x100c288#64 2#5
    (fun _ => 0xff0#64) rfl (fun b => by simp [(h2 b).pc, execMoveWide]) (fun T3 h3 => ?_)
  -- lsr x26, x26, #12
  refine stR h3 hlt 0xb288 (.bitfield .W64 .UBFM (.gpr 26#5) (.gpr 26#5) 12 63) 0x100c28c#64 26#5
    (fun _ => pgV len) rfl (fun b => by rw [xg_lsr26, (h3 b).regs, (h3 b).pc]; simp [upd, h26 b]) (fun T4 h4 => ?_)
  -- ldr x3, [x19, #0x20]
  refine sLd h4 hlt 0xb28c .W64 .X64 3#5 (.Offset (.gpr 19#5) 0x20#64) (mA + 0x20#64)
    (fun b => (m b).read64 (mA + 0x20#64)) rfl
    (fun b => by simp [(h4 b).regs, upd, h19 b])
    (fun b => Q772.canRead_rw (hrA b)) (fun b => by simp) (fun T5 h5 => ?_)
  -- add x4, x22, #0x218
  refine stR h5 hlt 0xb290 (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 22#5) 0x218#12 false) 0x100c294#64 4#5
    (fun _ => mallocCtxAddr) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (h5 b).regs, (h5 b).pc]; simp [upd, h22 b]; rfl) (fun T6 h6 => ?_)
  -- udiv x1, x2, x24
  refine stRE h6 hlt 0xb294 (.dataProc2 .W64 .UDIV (.gpr 1#5) (.gpr 2#5) (.gpr 24#5)) 0x100c298#64 1#5
    (fun _ => 0xff0#64 / BitVec.ofNat 64 sz) [.divOp .W64 false 0xff0#64 (BitVec.ofNat 64 sz)] rfl
    (fun b => by
      rw [xg_udiv _ _ (by rw [(h6 b).regs]; simp [upd, h24 b]) hsz, (h6 b).regs, (h6 b).pc]; simp [upd])
    (fun b => by
      simp [instEffects, instEffectsBase, isDitCovered, (h6 b).dit, CpuState.readReg, (h6 b).regs, upd, h24 b])
    (fun e he => by simp at he; subst he; rfl)
    (fun T7 h7 => ?_)
  -- sub w2, w20, #1
  refine stR h7 hlt 0xb298 (.addSubImm .W32 .SUB (.gpr 2#5) (.gpr 20#5) 0x001#12 false) 0x100c29c#64 2#5
    (fun _ => sub1V (BitVec.ofNat 64 c)) rfl
    (fun b => by rw [xg_sub1 _ _ _ rfl rfl, (h7 b).regs, (h7 b).pc]; simp [upd, h20 b]) (fun T8 h8 => ?_)
  -- sxtw x28, w20
  refine stR h8 hlt 0xb29c (.bitfield .W64 .SBFM (.gpr 28#5) (.gpr 20#5) 0 31) 0x100c2a0#64 28#5
    (fun _ => sxtwV (BitVec.ofNat 64 c)) rfl
    (fun b => by rw [xg_sxtw28, (h8 b).regs, (h8 b).pc]; simp [upd, h20 b]) (fun T9 h9 => ?_)
  -- bfi x3, x26, #12, #52
  refine stR h9 hlt 0xb2a0 (.bitfield .W64 .BFM (.gpr 3#5) (.gpr 26#5) 52 51) 0x100c2a4#64 3#5
    (fun b => x3aV ((m b).read64 (mA + 0x20#64)) len) rfl
    (fun b => by rw [xg_bfi3, (h9 b).regs, (h9 b).regs, (h9 b).pc]; simp [upd]; rfl) (fun T10 h10 => ?_)
  -- str x3, [x19, #0x20]
  refine sSt h10 hlt 0xb2a4 .X64 (.gpr 3#5) (.Offset (.gpr 19#5) 0x20#64) (mA + 0x20#64)
    (fun b => x3aV ((m b).read64 (mA + 0x20#64)) len) rfl
    (fun b => by simp [(h10 b).regs, upd, h19 b]) hrA
    (fun b => by simp [(h10 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h10 b).code (hrA b)) (fun T11 h11 => ?_)
  -- sub w1, w1, #1
  refine stR h11 hlt 0xb2a8 (.addSubImm .W32 .SUB (.gpr 1#5) (.gpr 1#5) 0x001#12 false) 0x100c2ac#64 1#5
    (fun _ => w1aV sz) rfl (fun b => by rw [xg_sub1 _ _ _ rfl rfl, (h11 b).regs, (h11 b).pc]; simp [upd]; rfl)
    (fun T12 h12 => ?_)
  -- ldr w3, [x4, #0xc]
  have hcn2 : ∀ b, U32At ((m b).writeSized .X64 (mA + 0x20#64) (x3aV ((m b).read64 (mA + 0x20#64)) len))
      (mallocCtxAddr + 0x0c#64) (cn b) := fun b => Q812CI.bytesAt_wS _ _ _ (hcn b) (fun i hi => hd i (by simpa [leBytes32] using hi))
  refine sLd h12 hlt 0xb2ac .W32 .W32 3#5 (.Offset (.gpr 4#5) 0xc#64) (mallocCtxAddr + 0x0c#64)
    (fun b => BitVec.setWidth 64 (cn b)) rfl
    (fun b => by simp [(h12 b).regs, upd])
    (fun b => (Q812C.u32_read (hcn2 b)).2)
    (fun b => by
      simp only [Q772.ldVal, Mem.readSized, (Q812C.u32_read (hcn2 b)).1]
      apply BitVec.eq_of_toNat_eq; simp) (fun T13 h13 => ?_)
  -- cmp w1, w20
  refine stF h13 hlt 0xb2b0 (.addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 20#5) .LSL 0) 0x100c2b4#64
    (fun _ => cmpF (w1aV sz) (BitVec.ofNat 64 c)) rfl
    (fun b => by rw [xg_cmp _ _ _ rfl rfl, (h13 b).regs, (h13 b).regs, (h13 b).pc]; simp [upd, h20 b])
    (fun T14 h14 => ?_)
  -- csel w1, w1, w2, lt
  refine stR h14 hlt 0xb2b4 (.condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) (.gpr 2#5) .LT) 0x100c2b8#64 1#5
    (fun _ => selLT (cmpF (w1aV sz) (BitVec.ofNat 64 c)) (w1aV sz) (sub1V (BitVec.ofNat 64 c))) rfl
    (fun b => by
      rw [xg_cselLT, (h14 b).regs, (h14 b).regs, (h14 b).pc]; simp [upd, (h14 b).fl _ rfl])
    (fun T15 h15 => ?_)
  -- add w3, w3, #1
  refine stR h15 hlt 0xb2b8 (.addSubImm .W32 .ADD (.gpr 3#5) (.gpr 3#5) 0x001#12 false) 0x100c2bc#64 3#5
    (fun b => add1V (BitVec.setWidth 64 (cn b))) rfl
    (fun b => by rw [xg_add1 _ _ _ rfl rfl, (h15 b).regs, (h15 b).pc]; simp [upd]) (fun T16 h16 => ?_)
  -- cmp w1, #0
  refine stF h16 hlt 0xb2bc (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 0x000#12 false) 0x100c2c0#64
    (fun _ => cmp0F (selLT (cmpF (w1aV sz) (BitVec.ofNat 64 c)) (w1aV sz) (sub1V (BitVec.ofNat 64 c)))) rfl
    (fun b => by rw [xg_cmp0 _ _ rfl, (h16 b).regs, (h16 b).pc]; simp [upd])
    (fun T17 h17 => ?_)
  -- str w3, [x4, #0xc]
  have hrC : ∀ b, Q772.RwN ((m b).writeSized .X64 (mA + 0x20#64) (x3aV ((m b).read64 (mA + 0x20#64)) len))
      (mallocCtxAddr + 0x0c#64) 4 := fun b => Q812C.rwN_of (hcn2 b) 4 (by simp [leBytes32])
  refine sSt h17 hlt 0xb2c0 .W32 (.gpr 3#5) (.Offset (.gpr 4#5) 0xc#64) (mallocCtxAddr + 0x0c#64)
    (fun b => add1V (BitVec.setWidth 64 (cn b))) rfl
    (fun b => by simp [(h17 b).regs, upd]) hrC
    (fun b => by simp [(h17 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h17 b).code (hrC b)) (fun T18 h18 => ?_)
  -- csel w1, w1, wzr, ge
  refine stR h18 hlt 0xb2c4 (.condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) .xzr .GE) 0x100c2c8#64 1#5
    (fun _ => aiV sz c) rfl
    (fun b => by rw [xg_cselGE, (h18 b).regs, (h18 b).pc]; simp [upd, (h18 b).fl _ rfl]; rfl)
    (fun T19 h19' => ?_)
  refine h T19 _ (fun b => ⟨_, h19' b, by simp [upd], by simp [upd], by simp [upd], by simp [upd],
    by simp [upd], by simp [upd], fun j a1 a2 a3 a4 a26 a28 => by simp [upd, a1, a2, a3, a4, a26, a28]⟩)

end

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

theorem uAd_eq : ∀ sc, sc < 48 →
    mallocCtxAddr + (AddWithCarry64 (BitVec.ofNat 64 sc) 58#64 false).fst <<< 3 = uAd sc := by decide

theorem sw_sub1 (x : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 (sub1V x)) = sub1V x := by
  unfold sub1V; apply BitVec.eq_of_toNat_eq; simp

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

/-- Distinct bytes of two disjoint ranges. -/
theorem neB {a e : BitVec 64} {n k : Nat} (ha : a.toNat + n < 2 ^ 64) (he : e.toNat + k < 2 ^ 64)
    (h : a.toNat + n ≤ e.toNat ∨ e.toNat + k ≤ a.toNat) :
    ∀ i, i < n → ∀ j, j < k → a + BitVec.ofNat 64 i ≠ e + BitVec.ofNat 64 j := by
  intro i hi j hj hx
  have := congrArg BitVec.toNat hx
  rw [toNat_addc _ _ (by omega), toNat_addc _ _ (by omega)] at this
  omega

/-- Bytes of one range at distinct offsets. -/
theorem neO {a : BitVec 64} {x n y k : Nat} (ha : a.toNat + 64 < 2 ^ 64) (hx : x + n ≤ 64) (hy : y + k ≤ 64)
    (h : x + n ≤ y ∨ y + k ≤ x) :
    ∀ i, i < n → ∀ j, j < k → a + BitVec.ofNat 64 x + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 y + BitVec.ofNat 64 j := by
  intro i hi j hj hx'
  have := congrArg BitVec.toNat hx'
  rw [add_ofNat_add, add_ofNat_add, toNat_addc _ _ (by omega), toNat_addc _ _ (by omega)] at this
  omega

theorem nb {a ea : BitVec 64} {n k : Nat} (ha : a.toNat + n < 2 ^ 64) (he : ea.toNat + k < 2 ^ 64)
    (h : a.toNat + n ≤ ea.toNat ∨ ea.toNat + k ≤ a.toNat) (bs : List (BitVec 8)) (hbs : bs.length = n)
    (sz : MemWidth) (hsz : sz.bytes = k) :
    ∀ i, i < bs.length → ∀ j, j < sz.bytes → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j :=
  fun i hi j hj => neB ha he h i (by omega) j (by omega)

theorem rwO {m : Memory} {a : BitVec 64} (h : ∀ i, i < 40 → IsRw m (a + BitVec.ofNat 64 i))
    {x n : Nat} (hn : x + n ≤ 40) : Q772.RwN m (a + BitVec.ofNat 64 x) n := fun i hi => by
  rw [add_ofNat_add]; exact h _ (by omega)

/-! ## Instructions -/

theorem xg_andI (u : State) (d n : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) imm) u =
      { u with regs := u.regs.write d (and32 (u.regs.read n) (BitVec.setWidth 64 (BitVec.setWidth 32 imm))), pc := u.pc + 4#64 } := by
  simp [execLogicalImm, hd, hn, and32]

theorem xg_orrI (u : State) (d n : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .ORR (.gpr d) (.gpr n) imm) u =
      { u with regs := u.regs.write d (orr32 (u.regs.read n) (BitVec.setWidth 64 (BitVec.setWidth 32 imm))), pc := u.pc + 4#64 } := by
  simp [execLogicalImm, hd, hn, orr32]

theorem xg_lslv (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.dataProc2 .W32 .LSLV (.gpr d) (.gpr n) (.gpr m)) u =
      { u with regs := u.regs.write d (lslv32 (u.regs.read n) (u.regs.read m)), pc := u.pc + 4#64 } := by
  simp [execDataProc2, hd, hn, hm, lslv32]

theorem xg_orrL6 (u : State) :
    execInstPure (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 6) u =
      { u with regs := u.regs.write 2#5 (orrL6 (u.regs.read 2#5) (u.regs.read 21#5)), pc := u.pc + 4#64 } := by
  simp [execLogicalShift, orrL6]

theorem xg_orr0 (u : State) :
    execInstPure (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 0) u =
      { u with regs := u.regs.write 2#5 (orr0 (u.regs.read 2#5) (u.regs.read 21#5)), pc := u.pc + 4#64 } := by
  simp [execLogicalShift, orr0]

theorem xg_mvn (u : State) :
    execInstPure (.logicalShift .W32 .ORN (.gpr 4#5) .xzr (.gpr 4#5) .LSL 0) u =
      { u with regs := u.regs.write 4#5 (mvn32 (u.regs.read 4#5)), pc := u.pc + 4#64 } := by
  simp [execLogicalShift, mvn32]

theorem xg_add32 (u : State) :
    execInstPure (.addSubShift .W32 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) u =
      { u with regs := u.regs.write 3#5 (add32 (u.regs.read 3#5) (u.regs.read 4#5)), pc := u.pc + 4#64 } := by
  simp [execAddSubShift, add32]

theorem xg_bfi5 (u : State) :
    execInstPure (.bitfield .W32 .BFM (.gpr 3#5) (.gpr 1#5) 0 4) u =
      { u with regs := u.regs.write 3#5 (bfi5 (u.regs.read 3#5) (u.regs.read 1#5)), pc := u.pc + 4#64 } := by
  simp [bfi5]

theorem xg_add64 (u : State) :
    execInstPure (.addSubShift .W64 .ADD (.gpr 0x1c#5) (.gpr 5#5) (.gpr 0x1c#5) .LSL 0) u =
      { u with regs := u.regs.write 28#5 (u.regs.read 5#5 + u.regs.read 28#5), pc := u.pc + 4#64 } := by
  simp [execAddSubShift, Q812W2.addWC_add]

theorem xg_add3a (u : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 6#5) (.gpr 0x17#5) 0x03a#12 false) u =
      { u with regs := u.regs.write 6#5 (AddWithCarry64 (u.regs.read 23#5) 58#64 false).fst, pc := u.pc + 4#64 } := by
  simp

theorem xg_cbzT (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r = 0#64) :
    execInstPure (.cbz .W64 false (.gpr r) off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.setPC]

/-! ## The run -/

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

/-- `0x100c2c8`–`0x100c348` (then `queue` at `0x100c6f0`). -/
theorem segB {S : Bool → State} {ps : Bool → Option PState} {base mA a1 c2 x28 : BitVec 64} {sc : Nat}
    {u : Bool → BitVec 64} {hb : Bool → BitVec 8} {H : Bool → BitVec 16}
    (hS : ∀ b, SV (E b) (S b) 0x100c2c8#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (e0 : ∀ b, v b 0#5 = base) (e1 : ∀ b, v b 1#5 = a1) (e2 : ∀ b, v b 2#5 = c2)
    (e19 : ∀ b, v b 19#5 = mA) (e21 : ∀ b, v b 21#5 = BitVec.ofNat 64 sc)
    (e22 : ∀ b, v b 22#5 = 0x1011000#64) (e23 : ∀ b, v b 23#5 = BitVec.ofNat 64 sc)
    (e28 : ∀ b, v b 28#5 = x28) (hsc : sc < 48)
    (hA : mA.toNat + 64 < 2 ^ 64) (hBs : base.toNat + 16 < 2 ^ 64)
    (dMB : mA.toNat + 40 ≤ base.toNat ∨ base.toNat + 16 ≤ mA.toNat)
    (dMC : mA.toNat + 40 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ mA.toNat)
    (dBC : base.toNat + 16 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ base.toNat)
    (hrA : ∀ b i, i < 40 → IsRw (m b) (mA + BitVec.ofNat 64 i))
    (hrB : ∀ b i, i < 16 → IsRw (m b) (base + BitVec.ofNat 64 i))
    (hu : ∀ b, U64At (m b) (uAd sc) (u b))
    (hnx : ∀ b, U64At (m b) (mA + 8#64) 0#64)
    (hhb : ∀ b, (m b).read8 (base + 8#64) = hb b)
    (hH : ∀ b, BytesAt (m b) (mA + 0x20#64) (leBytes16 (H b)))
    (h : ∀ (T : Bool → State) (pp : Bool → Option PState),
      (∀ b, ∃ w, SV (E b) (T b) 0x100c6f0#64 SP (mB (m b) mA base sc (u b) x28 a1 c2 (hb b) (H b)) w (pp b) (O b) ∧
        w 0#5 = sub1V (avV a1) ∧ w 22#5 = mallocCtxAddr ∧
        ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 21#5 →
          j ≠ 22#5 → j ≠ 28#5 → w j = v b j) →
      TR k s T Q) :
    TR k s S Q := by
  have tC : mallocCtxAddr.toNat = 16847384 := rfl
  have tU : (uAd sc).toNat = 16847384 + 0x1d0 + 8 * sc := by
    unfold uAd; rw [toNat_addc _ _ (by rw [tC]; omega), tC]; omega
  have t8 : (mA + 8#64).toNat = mA.toNat + 8 := toNat_addc mA 8 (by omega)
  have t10 : (mA + 0x10#64).toNat = mA.toNat + 16 := toNat_addc mA 16 (by omega)
  have t18 : (mA + 0x18#64).toNat = mA.toNat + 24 := toNat_addc mA 24 (by omega)
  have t1c : (mA + 0x1c#64).toNat = mA.toNat + 28 := toNat_addc mA 28 (by omega)
  have t20 : (mA + 0x20#64).toNat = mA.toNat + 32 := toNat_addc mA 32 (by omega)
  have tb8 : (base + 8#64).toNat = base.toNat + 8 := toNat_addc base 8 (by omega)
  rw [tC] at dMC dBC
  have hc : ∀ b, Q772.Code (m b) := fun b => (hS b).code
  -- add x22, x22, #0x218
  refine stR hS hlt 0xb2c8 (.addSubImm .W64 .ADD (.gpr 22#5) (.gpr 22#5) 0x218#12 false) 0x100c2cc#64 22#5
    (fun _ => mallocCtxAddr) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc, e22 b]; rfl) (fun T1 h1 => ?_)
  -- add x6, x23, #0x3a
  refine stR h1 hlt 0xb2cc (.addSubImm .W64 .ADD (.gpr 6#5) (.gpr 0x17#5) 0x03a#12 false) 0x100c2d0#64 6#5
    (fun _ => (AddWithCarry64 (BitVec.ofNat 64 sc) 58#64 false).fst) rfl
    (fun b => by rw [xg_add3a, (h1 b).regs, (h1 b).pc]; simp [upd, e23 b]) (fun T2 h2 => ?_)
  -- movz w3, #2
  refine stR h2 hlt 0xb2d0 (.moveWide .W32 .MOVZ (.gpr 3#5) 0x0002#16 0) 0x100c2d4#64 3#5
    (fun _ => 2#64) rfl (fun b => by simp [(h2 b).pc, execMoveWide]) (fun T3 h3 => ?_)
  -- and w21, w21, #0x3f
  refine stR h3 hlt 0xb2d4 (.logicalImm .W32 .AND (.gpr 0x15#5) (.gpr 0x15#5) 0x0000003f0000003f#64) 0x100c2d8#64 21#5
    (fun _ => and32 (BitVec.ofNat 64 sc) 63#64) rfl
    (fun b => by rw [xg_andI _ _ _ _ rfl rfl, (h3 b).regs, (h3 b).pc]; simp [upd, e21 b]) (fun T4 h4 => ?_)
  -- lsl w4, w3, w1
  refine stR h4 hlt 0xb2d8 (.dataProc2 .W32 .LSLV (.gpr 4#5) (.gpr 3#5) (.gpr 1#5)) 0x100c2dc#64 4#5
    (fun _ => lslv32 2#64 a1) rfl
    (fun b => by rw [xg_lslv _ _ _ _ rfl rfl rfl, (h4 b).regs, (h4 b).regs, (h4 b).pc]; simp [upd, e1 b])
    (fun T5 h5 => ?_)
  -- sub w4, w4, #1
  refine stR h5 hlt 0xb2dc (.addSubImm .W32 .SUB (.gpr 4#5) (.gpr 4#5) 0x001#12 false) 0x100c2e0#64 4#5
    (fun _ => avV a1) rfl
    (fun b => by rw [xg_sub1 _ _ _ rfl rfl, (h5 b).regs, (h5 b).pc]; simp [upd]; rfl) (fun T6 h6 => ?_)
  -- ldr x5, [x22, x6, lsl #3]
  refine sLd h6 hlt 0xb2e0 .W64 .X64 5#5 (.RegOffset (.gpr 0x16#5) (.gpr 0x06#5) .UXTX 3) (uAd sc)
    (fun b => u b) rfl
    (fun b => by simp [(h6 b).regs, upd]; exact uAd_eq sc hsc)
    (fun b => (Q812C.u64_read (hu b)).2)
    (fun b => by simp [(Q812C.u64_read (hu b)).1]) (fun T7 h7 => ?_)
  -- lsl w3, w3, w2
  refine stR h7 hlt 0xb2e4 (.dataProc2 .W32 .LSLV (.gpr 3#5) (.gpr 3#5) (.gpr 2#5)) 0x100c2e8#64 3#5
    (fun _ => lslv32 2#64 c2) rfl
    (fun b => by rw [xg_lslv _ _ _ _ rfl rfl rfl, (h7 b).regs, (h7 b).regs, (h7 b).pc]; simp [upd, e2 b])
    (fun T8 h8 => ?_)
  -- and w2, w2, #0x1f
  refine stR h8 hlt 0xb2e8 (.logicalImm .W32 .AND (.gpr 2#5) (.gpr 2#5) 0x0000001f0000001f#64) 0x100c2ec#64 2#5
    (fun _ => and32 c2 31#64) rfl
    (fun b => by rw [xg_andI _ _ _ _ rfl rfl, (h8 b).regs, (h8 b).pc]; simp [upd, e2 b]) (fun T9 h9 => ?_)
  -- add x28, x5, x28
  refine stR h9 hlt 0xb2ec (.addSubShift .W64 .ADD (.gpr 0x1c#5) (.gpr 5#5) (.gpr 0x1c#5) .LSL 0) 0x100c2f0#64 28#5
    (fun b => u b + x28) rfl
    (fun b => by rw [xg_add64, (h9 b).regs, (h9 b).regs, (h9 b).pc]; simp [upd, e28 b]) (fun T10 h10 => ?_)
  -- str x28, [x22, x6, lsl #3]
  have rU : ∀ b, Q772.RwN (m b) (uAd sc) 8 := fun b => Q812C.rwN_of (hu b) 8 (by simp [leBytes64])
  refine sSt h10 hlt 0xb2f0 .X64 (.gpr 0x1c#5) (.RegOffset (.gpr 0x16#5) (.gpr 0x06#5) .UXTX 3) (uAd sc)
    (fun b => u b + x28) rfl
    (fun b => by simp [(h10 b).regs, upd]; exact uAd_eq sc hsc) rU
    (fun b => by simp [(h10 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (hc b) (rU b)) (fun T11 h11 => ?_)
  -- str w4, [x19, #0x18]
  have r18 : ∀ b, Q772.RwN (m b) (mA + 0x18#64) 4 := fun b => rwO (hrA b) (x := 24) (n := 4) (by omega)
  have r10 : ∀ b, Q772.RwN (m b) (mA + 0x10#64) 8 := fun b => rwO (hrA b) (x := 16) (n := 8) (by omega)
  have r1c : ∀ b, Q772.RwN (m b) (mA + 0x1c#64) 4 := fun b => rwO (hrA b) (x := 28) (n := 4) (by omega)
  have r20 : ∀ b, Q772.RwN (m b) (mA + 0x20#64) 2 := fun b => rwO (hrA b) (x := 32) (n := 2) (by omega)
  have rB0 : ∀ b, Q772.RwN (m b) base 8 := fun b i hi => hrB b i (by omega)
  have rB8 : ∀ b, Q772.RwN (m b) (base + 8#64) 1 := fun b i hi => by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add]; exact hrB b _ (by omega)
  have kw : ∀ {mm : Memory} {a : BitVec 64} {n : Nat} (sz : MemWidth) (ea x : BitVec 64),
      Q772.RwN mm a n → Q772.RwN (mm.writeSized sz ea x) a n := fun sz ea x h i hi => Q812CI.rw_wS sz ea x (h i hi)
  refine sSt h11 hlt 0xb2f4 .W32 (.gpr 4#5) (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => avV a1) rfl
    (fun b => by simp [(h11 b).regs, upd, e19 b]) (fun b => kw _ _ _ (r18 b))
    (fun b => by simp [(h11 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h11 b).code (kw _ _ _ (r18 b))) (fun T12 h12 => ?_)
  -- orr w2, w2, #0x20
  refine stR h12 hlt 0xb2f8 (.logicalImm .W32 .ORR (.gpr 2#5) (.gpr 2#5) 0x0000002000000020#64) 0x100c2fc#64 2#5
    (fun _ => orr32 (and32 c2 31#64) 32#64) rfl
    (fun b => by rw [xg_orrI _ _ _ _ rfl rfl, (h12 b).regs, (h12 b).pc]; simp [upd]) (fun T13 h13 => ?_)
  -- str x0, [x19, #0x10]
  refine sSt h13 hlt 0xb2fc .X64 (.gpr 0#5) (.Offset (.gpr 0x13#5) 0x10#64) (mA + 0x10#64)
    (fun _ => base) rfl
    (fun b => by simp [(h13 b).regs, upd, e19 b]) (fun b => kw _ _ _ (kw _ _ _ (r10 b)))
    (fun b => by simp [(h13 b).regs, upd, e0 b])
    (fun b => Q812CI.code_wS _ _ _ (h13 b).code (kw _ _ _ (kw _ _ _ (r10 b)))) (fun T14 h14 => ?_)
  -- orr w2, w2, w21, lsl #6
  refine stR h14 hlt 0xb300 (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 6) 0x100c304#64 2#5
    (fun _ => orrL6 (orr32 (and32 c2 31#64) 32#64) (and32 (BitVec.ofNat 64 sc) 63#64)) rfl
    (fun b => by rw [xg_orrL6, (h14 b).regs, (h14 b).regs, (h14 b).pc]; simp [upd]) (fun T15 h15 => ?_)
  -- ldr w4, [x19, #0x18]
  have av1 : ∀ b, U32At ((((m b).writeSized .X64 (uAd sc) (u b + x28)).writeSized .W32 (mA + 0x18#64)
      (avV a1)).writeSized .X64 (mA + 0x10#64) base) (mA + 0x18#64) (BitVec.setWidth 32 (avV a1)) := fun b =>
    Q812CI.bytesAt_wS _ _ _ (Q812CI.u32At_w32 _ (kw _ _ _ (r18 b)))
      (fun i hi j hj => neO (a := mA) (x := 24) (n := 4) (y := 16) (k := 8) hA (by omega) (by omega) (by omega)
        i (by simpa [leBytes32] using hi) j hj)
  refine sLd h15 hlt 0xb304 .W32 .W32 4#5 (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => avV a1) rfl
    (fun b => by simp [(h15 b).regs, upd, e19 b])
    (fun b => (Q812C.u32_read (av1 b)).2)
    (fun b => by simp only [Q772.ldVal, Mem.readSized, (Q812C.u32_read (av1 b)).1]; simp [sw_sub1, avV])
    (fun T16 h16 => ?_)
  -- mvn w4, w4
  refine stR h16 hlt 0xb308 (.logicalShift .W32 .ORN (.gpr 4#5) .xzr (.gpr 4#5) .LSL 0) 0x100c30c#64 4#5
    (fun _ => mvn32 (avV a1)) rfl
    (fun b => by rw [xg_mvn, (h16 b).regs, (h16 b).pc]; simp [upd]) (fun T17 h17 => ?_)
  -- add w3, w3, w4
  refine stR h17 hlt 0xb30c (.addSubShift .W32 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) 0x100c310#64 3#5
    (fun _ => frV a1 c2) rfl
    (fun b => by rw [xg_add32, (h17 b).regs, (h17 b).regs, (h17 b).pc]; simp [upd]; rfl) (fun T18 h18 => ?_)
  -- str w3, [x19, #0x1c]
  refine sSt h18 hlt 0xb310 .W32 (.gpr 3#5) (.Offset (.gpr 0x13#5) 0x1c#64) (mA + 0x1c#64)
    (fun _ => frV a1 c2) rfl
    (fun b => by simp [(h18 b).regs, upd, e19 b]) (fun b => kw _ _ _ (kw _ _ _ (kw _ _ _ (r1c b))))
    (fun b => by simp [(h18 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h18 b).code (kw _ _ _ (kw _ _ _ (kw _ _ _ (r1c b))))) (fun T19 h19 => ?_)
  -- str x19, [x0]
  refine sSt h19 hlt 0xb314 .X64 (.gpr 0x13#5) (.Offset (.gpr 0#5) 0#64) base
    (fun _ => mA) rfl
    (fun b => by simp [(h19 b).regs, upd, e0 b]) (fun b => kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB0 b)))))
    (fun b => by simp [(h19 b).regs, upd, e19 b])
    (fun b => Q812CI.code_wS _ _ _ (h19 b).code (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB0 b))))))
    (fun T20 h20 => ?_)
  -- ldr x0, [x19, #0x10]
  have dbs : ∀ i, i < 8 → ∀ j, j < 8 → mA + 0x10#64 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j :=
    neB (by omega) (by omega) (by omega)
  have bs1 : ∀ b, U64At ((((((m b).writeSized .X64 (uAd sc) (u b + x28)).writeSized .W32 (mA + 0x18#64)
      (avV a1)).writeSized .X64 (mA + 0x10#64) base).writeSized .W32 (mA + 0x1c#64) (frV a1 c2)).writeSized
      .X64 base mA) (mA + 0x10#64) base := fun b =>
    Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (u64At_w64 (kw _ _ _ (kw _ _ _ (r10 b))))
      (fun i hi j hj => neO (a := mA) (x := 16) (n := 8) (y := 28) (k := 4) hA (by omega) (by omega) (by omega)
        i (by simpa [leBytes64] using hi) j hj))
      (fun i hi j hj => dbs i (by simpa [leBytes64] using hi) j hj)
  refine sLd h20 hlt 0xb318 .W64 .X64 0#5 (.Offset (.gpr 0x13#5) 0x10#64) (mA + 0x10#64)
    (fun _ => base) rfl
    (fun b => by simp [(h20 b).regs, upd, e19 b])
    (fun b => (Q812C.u64_read (bs1 b)).2)
    (fun b => by simp [(Q812C.u64_read (bs1 b)).1]) (fun T21 h21 => ?_)
  -- ldrb w3, [x0, #8]
  have hb0 : ∀ b, BytesAt (m b) (base + 8#64) [hb b] := fun b i hi => by
    have : i = 0 := by simpa using hi
    subst this
    refine ⟨by simpa using (rB8 b) 0 (by omega), by simpa using hhb b⟩
  have W1 := fun b (P : BitVec 64) (n : Nat) (bs : List (BitVec 8)) (h : BytesAt (m b) P bs) (hl : bs.length = n)
      (d1 : P.toNat + n < 2 ^ 64) (d2 : P.toNat + n ≤ (uAd sc).toNat ∨ (uAd sc).toNat + 8 ≤ P.toNat) =>
    Q812CI.bytesAt_wS .X64 (uAd sc) (u b + x28) h (nb d1 (by omega) d2 bs hl .X64 rfl)
  have hb5 : ∀ b, BytesAt ((((((m b).writeSized .X64 (uAd sc) (u b + x28)).writeSized .W32 (mA + 0x18#64)
      (avV a1)).writeSized .X64 (mA + 0x10#64) base).writeSized .W32 (mA + 0x1c#64) (frV a1 c2)).writeSized
      .X64 base mA) (base + 8#64) [hb b] := fun b =>
    Q812CI.bytesAt_wS .X64 base mA (Q812CI.bytesAt_wS .W32 (mA + 0x1c#64) (frV a1 c2)
      (Q812CI.bytesAt_wS .X64 (mA + 0x10#64) base (Q812CI.bytesAt_wS .W32 (mA + 0x18#64) (avV a1)
        (W1 b _ 1 _ (hb0 b) rfl (by omega) (by omega))
        (nb (a := base + 8#64) (ea := mA + 0x18#64) (n := 1) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := base + 8#64) (ea := mA + 0x10#64) (n := 1) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := base + 8#64) (ea := mA + 0x1c#64) (n := 1) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := base + 8#64) (ea := base) (n := 1) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl)
  refine sLd h21 hlt 0xb31c .W32 .B8 3#5 (.Offset (.gpr 0#5) 8#64) (base + 8#64)
    (fun b => BitVec.setWidth 64 (hb b)) rfl
    (fun b => by simp [(h21 b).regs, upd])
    (fun b => Q772.canRead_rw (fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; simpa using ((hb5 b) 0 (by simp)).1))
    (fun b => by have := ((hb5 b) 0 (by simp)).2; simp at this; simp [this]) (fun T22 h22 => ?_)
  -- bfi w3, w1, #0, #5
  refine stR h22 hlt 0xb320 (.bitfield .W32 .BFM (.gpr 3#5) (.gpr 1#5) 0 4) 0x100c324#64 3#5
    (fun b => hdV (hb b) a1) rfl
    (fun b => by rw [xg_bfi5, (h22 b).regs, (h22 b).regs, (h22 b).pc]; simp [upd, e1 b]; rfl) (fun T23 h23 => ?_)
  -- strb w3, [x0, #8]
  refine sSt h23 hlt 0xb324 .B8 (.gpr 3#5) (.Offset (.gpr 0#5) 8#64) (base + 8#64)
    (fun b => hdV (hb b) a1) rfl
    (fun b => by simp [(h23 b).regs, upd])
    (fun b => kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB8 b))))))
    (fun b => by simp [(h23 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h23 b).code (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB8 b)))))))
    (fun T24 h24 => ?_)
  -- the three words read back from `mB6`
  have kH : ∀ b, BytesAt (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) (mA + 0x20#64) (leBytes16 (H b)) :=
    fun b => by
      unfold mB6
      exact Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _
        (Q812CI.bytesAt_wS _ _ _ (W1 b _ 2 _ (hH b) rfl (by omega) (by omega))
        (nb (a := mA + 0x20#64) (ea := mA + 0x18#64) (n := 2) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 0x20#64) (ea := mA + 0x10#64) (n := 2) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 0x20#64) (ea := mA + 0x1c#64) (n := 2) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 0x20#64) (ea := base) (n := 2) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 0x20#64) (ea := base + 8#64) (n := 2) (k := 1) (by omega) (by omega) (by omega) _ rfl .B8 rfl)
  have kA : ∀ b, U32At (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) (mA + 0x18#64) (BitVec.setWidth 32 (avV a1)) :=
    fun b => by
      unfold mB6
      exact Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (av1 b)
        (nb (a := mA + 0x18#64) (ea := mA + 0x1c#64) (n := 4) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 0x18#64) (ea := base) (n := 4) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 0x18#64) (ea := base + 8#64) (n := 4) (k := 1) (by omega) (by omega) (by omega) _ rfl .B8 rfl)
  have kN : ∀ b, U64At (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) (mA + 8#64) 0#64 :=
    fun b => by
      unfold mB6
      exact Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _
        (Q812CI.bytesAt_wS _ _ _ (W1 b _ 8 _ (hnx b) rfl (by omega) (by omega))
        (nb (a := mA + 8#64) (ea := mA + 0x18#64) (n := 8) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 8#64) (ea := mA + 0x10#64) (n := 8) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 8#64) (ea := mA + 0x1c#64) (n := 8) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 8#64) (ea := base) (n := 8) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 8#64) (ea := base + 8#64) (n := 8) (k := 1) (by omega) (by omega) (by omega) _ rfl .B8 rfl)
  -- ldrh w21, [x19, #0x20]
  refine sLd h24 hlt 0xb328 .W32 .H16 21#5 (.Offset (.gpr 0x13#5) 0x20#64) (mA + 0x20#64)
    (fun b => BitVec.setWidth 64 (H b)) rfl
    (fun b => by simp [(h24 b).regs, upd, e19 b])
    (fun b => (Q812C.u16_read (kH b)).2)
    (fun b => by have e := (Q812C.u16_read (kH b)).1; unfold mB6 at e; simp [e]) (fun T25 h25 => ?_)
  -- ldr w0, [x19, #0x18]
  refine sLd h25 hlt 0xb32c .W32 .W32 0#5 (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => avV a1) rfl
    (fun b => by simp [(h25 b).regs, upd, e19 b])
    (fun b => (Q812C.u32_read (kA b)).2)
    (fun b => by
      have e := (Q812C.u32_read (kA b)).1; unfold mB6 at e
      simp only [Q772.ldVal, Mem.readSized, e]; simp [sw_sub1, avV])
    (fun T26 h26 => ?_)
  -- ldr x1, [x19, #8]
  refine sLd h26 hlt 0xb330 .W64 .X64 1#5 (.Offset (.gpr 0x13#5) 8#64) (mA + 8#64)
    (fun _ => 0#64) rfl
    (fun b => by simp [(h26 b).regs, upd, e19 b])
    (fun b => (Q812C.u64_read (kN b)).2)
    (fun b => by have e := (Q812C.u64_read (kN b)).1; unfold mB6 at e; simp [e]) (fun T27 h27 => ?_)
  -- and w21, w21, #0xfffff000
  refine stR h27 hlt 0xb334 (.logicalImm .W32 .AND (.gpr 0x15#5) (.gpr 0x15#5) 0xfffff000fffff000#64) 0x100c338#64 21#5
    (fun b => and32 (BitVec.setWidth 64 (H b)) 4294963200#64) rfl
    (fun b => by rw [xg_andI _ _ _ _ rfl rfl, (h27 b).regs, (h27 b).pc]; simp [upd]) (fun T28 h28 => ?_)
  -- orr w2, w2, w21
  refine stR h28 hlt 0xb338 (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 0) 0x100c33c#64 2#5
    (fun b => w2V sc c2 (H b)) rfl
    (fun b => by rw [xg_orr0, (h28 b).regs, (h28 b).regs, (h28 b).pc]; simp [upd]; rfl) (fun T29 h29 => ?_)
  -- sub w0, w0, #1
  refine stR h29 hlt 0xb33c (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false) 0x100c340#64 0#5
    (fun _ => sub1V (avV a1)) rfl
    (fun b => by rw [xg_sub1 _ _ _ rfl rfl, (h29 b).regs, (h29 b).pc]; simp [upd]) (fun T30 h30 => ?_)
  -- str w0, [x19, #0x18]
  have r6 : ∀ b {a : BitVec 64} {n : Nat}, Q772.RwN (m b) a n →
      Q772.RwN (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) a n := fun b {a n} h => by
    unfold mB6; exact kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ h)))))
  refine sSt h30 hlt 0xb340 .W32 (.gpr 0#5) (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => sub1V (avV a1)) rfl
    (fun b => by simp [(h30 b).regs, upd, e19 b]) (fun b => r6 b (r18 b))
    (fun b => by simp [(h30 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h30 b).code (r6 b (r18 b))) (fun T31 h31 => ?_)
  -- strh w2, [x19, #0x20]
  refine sSt h31 hlt 0xb344 .H16 (.gpr 2#5) (.Offset (.gpr 0x13#5) 0x20#64) (mA + 0x20#64)
    (fun b => w2V sc c2 (H b)) rfl
    (fun b => by simp [(h31 b).regs, upd, e19 b]) (fun b => kw _ _ _ (r6 b (r20 b)))
    (fun b => by simp [(h31 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h31 b).code (kw _ _ _ (r6 b (r20 b)))) (fun T32 h32 => ?_)
  -- cbz x1 (taken)
  refine stJ h32 hlt 0xb348 (.cbz .W64 false (.gpr 1#5) 0x3a8#64) 0x100c6f0#64 rfl
    (fun b => by rw [xg_cbzT _ _ _ rfl (by rw [(h32 b).regs]; simp [upd]), (h32 b).pc]; rfl)
    (fun T33 h33 => ?_)
  refine h T33 _ (fun b => ⟨_, h33 b, by simp [upd], by simp [upd], fun j a0 a1 a2 a3 a4 a5 a6 a21 a22 a28 => by
    simp [upd, a0, a1, a2, a3, a4, a5, a6, a21, a22, a28]⟩)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM3
/-!
# q812 `alloc_slot` (Brief T): `queue` and the return (`0x100c6f0`–`0x100c074`)

`assert(!m->prev)` (`cbz`, taken), the ring `ctx.active[sc]` empty (`cbz`, taken to `0x100c734`):
`m->prev = m->next = m`, `ctx.active[sc] = m`, `x0 = 0`; the restores of `x19`, `x20`, `x27`, `x28`
(`0x100c740`), then `b 0x100c064`: the restores of `x21`–`x26`, `x29`, `x30` and `ret`.

`segC`: generic in the memory and the registers; `mC` is the memory it leaves.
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

theorem aAd_eq : ∀ sc, sc < 48 →
    mallocCtxAddr + (BitVec.ofNat 64 sc <<< 3 + 80#64) = aAd sc := by decide

theorem xg_add10 (u : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 0x17#5) (.gpr 0x17#5) 0x00a#12 false) u =
      { u with regs := u.regs.write 23#5 (u.regs.read 23#5 + 10#64), pc := u.pc + 4#64 } := by
  simp [Q812W2.addWC_add]

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

/-- `0x100c6f0` to the return. -/
theorem segC {S : Bool → State} {ps : Bool → Option PState} {mA : BitVec 64} {sc : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100c6f0#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0)
    (hle : ∀ b, (B + 0x60#64).toNat ≤ (s b).sp.toNat)
    (hra : ∀ b, (0x100c074#64 : BitVec 64) ≠ (s b).regs.read 30)
    (e19 : ∀ b, v b 19#5 = mA) (e22 : ∀ b, v b 22#5 = mallocCtxAddr) (e23 : ∀ b, v b 23#5 = BitVec.ofNat 64 sc)
    (hsc : sc < 48)
    (hpv : ∀ b, U64At (m b) mA 0#64) (hnx : ∀ b, Q772.RwN (m b) (mA + 8#64) 8)
    (hac : ∀ b, U64At (m b) (aAd sc) 0#64)
    (hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (H : ∀ T : Bool → State, (∀ b, ∃ r : BitVec 5 → BitVec 64,
      SV (E b) (T b) ((mC (m b) mA sc).read64 (B + 8#64)) (B + 0x60#64) (mC (m b) mA sc) r none (O b) ∧
      r 0#5 = 0#64 ∧
      r 19#5 = (mC (m b) mA sc).read64 (B + 0x10#64) ∧
      r 20#5 = (mC (m b) mA sc).read64 (B + 0x10#64 + 8#64) ∧
      r 21#5 = (mC (m b) mA sc).read64 (B + 0x20#64) ∧
      r 22#5 = (mC (m b) mA sc).read64 (B + 0x20#64 + 8#64) ∧
      r 23#5 = (mC (m b) mA sc).read64 (B + 0x30#64) ∧
      r 24#5 = (mC (m b) mA sc).read64 (B + 0x30#64 + 8#64) ∧
      r 25#5 = (mC (m b) mA sc).read64 (B + 0x40#64) ∧
      r 26#5 = (mC (m b) mA sc).read64 (B + 0x40#64 + 8#64) ∧
      r 27#5 = (mC (m b) mA sc).read64 (B + 0x50#64) ∧
      r 28#5 = (mC (m b) mA sc).read64 (B + 0x50#64 + 8#64) ∧
      r 29#5 = (mC (m b) mA sc).read64 B ∧
      r 30#5 = (mC (m b) mA sc).read64 (B + 8#64) ∧
      r 31#5 = v b 31#5) →
      TR k s T Q) :
    TR k s S Q := by
  have kw : ∀ {mm : Memory} {a : BitVec 64} {n : Nat} (sz : MemWidth) (ea x : BitVec 64),
      Q772.RwN mm a n → Q772.RwN (mm.writeSized sz ea x) a n := fun sz ea x h i hi => Q812CI.rw_wS sz ea x (h i hi)
  have kw64 : ∀ {mm : Memory} {a : BitVec 64} {n : Nat} (ea x : BitVec 64),
      Q772.RwN mm a n → Q772.RwN (mm.write64 ea x) a n := fun ea x h => kw .X64 ea x h
  have hfrC : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (((m b).write64 mA mA).write64 (mA + 8#64) mA |>.writeSized .X64 (aAd sc) mA) (B + BitVec.ofNat 64 o) 8 := fun b o ho => by
    exact kw _ _ _ (kw64 _ _ (kw64 _ _ (hfr b o ho)))
  -- ldr x0, [x19]
  refine sLd hS hlt 0xb6f0 .W64 .X64 0#5 (.Offset (.gpr 0x13#5) 0#64) mA
    (fun _ => 0#64) rfl
    (fun b => by simp [(hS b).regs, e19 b])
    (fun b => (Q812C.u64_read (hpv b)).2)
    (fun b => by simp [(Q812C.u64_read (hpv b)).1]) (fun T1 h1 => ?_)
  -- cbz x0 (taken)
  refine stJ h1 hlt 0xb6f4 (.cbz .W64 false (.gpr 0#5) 0xc#64) 0x100c700#64 rfl
    (fun b => by rw [xg_cbzT _ _ _ rfl (by rw [(h1 b).regs]; simp [upd]), (h1 b).pc]; rfl)
    (fun T2 h2 => ?_)
  -- add x23, x23, #0xa
  refine stR h2 hlt 0xb700 (.addSubImm .W64 .ADD (.gpr 0x17#5) (.gpr 0x17#5) 0x00a#12 false) 0x100c704#64 23#5
    (fun _ => BitVec.ofNat 64 sc + 10#64) rfl
    (fun b => by rw [xg_add10, (h2 b).regs, (h2 b).pc]; simp [upd, e23 b]) (fun T3 h3 => ?_)
  -- ldr x1, [x22, x23, lsl #3]
  refine sLd h3 hlt 0xb704 .W64 .X64 1#5 (.RegOffset (.gpr 0x16#5) (.gpr 0x17#5) .UXTX 3) (aAd sc)
    (fun _ => 0#64) rfl
    (fun b => by simp [(h3 b).regs, upd, e22 b]; exact aAd_eq sc hsc)
    (fun b => (Q812C.u64_read (hac b)).2)
    (fun b => by simp [(Q812C.u64_read (hac b)).1]) (fun T4 h4 => ?_)
  -- cbz x1 (taken)
  refine stJ h4 hlt 0xb708 (.cbz .W64 false (.gpr 1#5) 0x2c#64) 0x100c734#64 rfl
    (fun b => by rw [xg_cbzT _ _ _ rfl (by rw [(h4 b).regs]; simp [upd]), (h4 b).pc]; rfl)
    (fun T5 h5 => ?_)
  -- stp x19, x19, [x19]
  have r0 : ∀ b, Q772.RwN (m b) mA 8 := fun b => Q812C.rwN_of (hpv b) 8 (by simp [leBytes64])
  refine Q812AM3.sStpG h5 hlt 0xb734 (.gpr 0x13#5) (.gpr 0x13#5) (.Offset (.gpr 0x13#5) 0#64) mA
    (fun _ => mA) (fun _ => mA) rfl
    (fun b => by simp [(h5 b).regs, upd, e19 b]) r0 hnx
    (fun b => by simp [(h5 b).regs, upd, e19 b]) (fun b => by simp [(h5 b).regs, upd, e19 b])
    (fun T6 h6 => ?_)
  -- movz w0, #0
  refine stR h6 hlt 0xb738 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0000#16 0) 0x100c73c#64 0#5
    (fun _ => 0#64) rfl (fun b => by simp [(h6 b).pc, execMoveWide]) (fun T7 h7 => ?_)
  -- str x19, [x22, x23, lsl #3]
  have rA : ∀ b, Q772.RwN (((m b).write64 mA mA).write64 (mA + 8#64) mA) (aAd sc) 8 := fun b =>
    kw64 _ _ (kw64 _ _ (Q812C.rwN_of (hac b) 8 (by simp [leBytes64])))
  refine sSt h7 hlt 0xb73c .X64 (.gpr 0x13#5) (.RegOffset (.gpr 0x16#5) (.gpr 0x17#5) .UXTX 3) (aAd sc)
    (fun _ => mA) rfl
    (fun b => by simp [(h7 b).regs, upd, e22 b]; exact aAd_eq sc hsc) rA
    (fun b => by simp [(h7 b).regs, upd, e19 b])
    (fun b => Q812CI.code_wS _ _ _ (h7 b).code (rA b)) (fun T8 h8 => ?_)
  -- the restores
  have e28 : ∀ o : Nat, B + BitVec.ofNat 64 o + 8#64 = B + BitVec.ofNat 64 (o + 8) := fun o => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine stLdp h8 hlt hal 0xb740 19 20 0x10#64 0x100c744#64 rfl (fun b => hfrC b 0x10 (by omega))
    (fun b => by rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, e28]; exact hfrC b 0x18 (by omega))
    (fun T9 h9 => ?_)
  refine stLdp h9 hlt hal 0xb744 27 28 0x50#64 0x100c748#64 rfl (fun b => hfrC b 0x50 (by omega))
    (fun b => by rw [show (0x50#64 : BitVec 64) = BitVec.ofNat 64 0x50 from rfl, e28]; exact hfrC b 0x58 (by omega))
    (fun T10 h10 => ?_)
  refine stJ h10 hlt 0xb748 (.b 0xfffffffffffff91c#64) 0x100c064#64 rfl
    (fun b => by rw [x_b, (h10 b).pc]; rfl) (fun T11 h11 => ?_)
  refine stLdp h11 hlt hal 0xb064 21 22 0x20#64 0x100c068#64 rfl (fun b => hfrC b 0x20 (by omega))
    (fun b => by rw [show (0x20#64 : BitVec 64) = BitVec.ofNat 64 0x20 from rfl, e28]; exact hfrC b 0x28 (by omega))
    (fun T12 h12 => ?_)
  refine stLdp h12 hlt hal 0xb068 23 24 0x30#64 0x100c06c#64 rfl (fun b => hfrC b 0x30 (by omega))
    (fun b => by rw [show (0x30#64 : BitVec 64) = BitVec.ofNat 64 0x30 from rfl, e28]; exact hfrC b 0x38 (by omega))
    (fun T13 h13 => ?_)
  refine stLdp h13 hlt hal 0xb06c 25 26 0x40#64 0x100c070#64 rfl (fun b => hfrC b 0x40 (by omega))
    (fun b => by rw [show (0x40#64 : BitVec 64) = BitVec.ofNat 64 0x40 from rfl, e28]; exact hfrC b 0x48 (by omega))
    (fun T14 h14 => ?_)
  refine stLdpPost h14 hlt hal 0xb070 0x60#64 0x100c074#64 rfl
    (fun b => by simpa using hfrC b 0 (by omega)) (fun b => hfrC b 8 (by omega)) (fun T15 h15 => ?_)
  -- ret
  refine Q812CF4.gst0 h15 hle hra 0xb074 (.ret (.gpr 30#5)) []
    (fun b => { T15 b with pc := (T15 b).regs.read 30 }) rfl
    (fun b => by rw [x_ret])
    (fun b => Q812W2.e_nil _ _ _ (h15 b).dit rfl rfl) Q772.clean_nil (H _ (fun b => ?_))
  have h := h15 b
  refine ⟨_, ⟨by show (T15 b).regs.read 30 = _; rw [h.regs]; simp [upd, mC], h.sp, h.mem, h.regs,
    fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp, h.fpsr, h.excl, h.os, h.code⟩,
    by simp [upd], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC],
    by simp [upd, mC], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC],
    by simp [upd, mC], by simp [upd]⟩

end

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

theorem kp {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {n k : Nat} (sz : MemWidth) (ea x : BitVec 64)
    (h : BytesAt m a bs) (hl : bs.length = n) (hk : sz.bytes = k) (ha : a.toNat + n < 2 ^ 64)
    (he : ea.toNat + k < 2 ^ 64) (hd : a.toNat + n ≤ ea.toNat ∨ ea.toNat + k ≤ a.toNat) :
    BytesAt (m.writeSized sz ea x) a bs :=
  Q812CI.bytesAt_wS sz ea x h (nb ha he hd bs hl sz hk)

theorem b16_of {m : Memory} {a y : BitVec 64} (h : BytesAt m a (leBytes64 y)) :
    BytesAt m a (leBytes16 (BitVec.setWidth 16 y)) := by
  intro i hi
  have hi2 : i < 2 := by simpa [leBytes16] using hi
  obtain ⟨r, e⟩ := h i (by simp [leBytes64]; omega)
  refine ⟨r, ?_⟩
  rw [e]
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [leBytes64, leBytes16, hj, show j < 16 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [leBytes64, leBytes16, hj, show 8 + j < 16 by omega]

theorem rw_mA2 {m : Memory} {a : BitVec 64} (mA len : BitVec 64) (cn : BitVec 32) (h : IsRw m a) :
    IsRw (mA2 m mA len cn) a := by
  unfold mA2; exact Q812CI.rw_wS _ _ _ (Q812CI.rw_wS _ _ _ h)

theorem rw_mB {m : Memory} {a : BitVec 64} (mA x : BitVec 64) (sc : Nat) (u x28 a1 c2 : BitVec 64)
    (hb : BitVec 8) (H : BitVec 16) (h : IsRw m a) : IsRw (mB m mA x sc u x28 a1 c2 hb H) a := by
  unfold mB mB6
  repeat (first | exact h | apply Q812CI.rw_wS)

theorem tCtx : mallocCtxAddr.toNat = 16847384 := rfl

theorem tUAd (sc : Nat) (hsc : sc < 48) : (uAd sc).toNat = 16847384 + 0x1d0 + 8 * sc := by
  unfold uAd; rw [toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega

theorem tAAd (sc : Nat) (hsc : sc < 48) : (aAd sc).toNat = 16847384 + 0x50 + 8 * sc := by
  unfold aAd; rw [toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega

theorem tC0c : (mallocCtxAddr + 0x0c#64).toNat = 16847384 + 12 := rfl

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

/-- `0x100c27c` (after `mmap`) to `alloc_slot`'s return, on the mapped-group path. -/
theorem segAC {S : Bool → State} {ps : Bool → Option PState} {x mA len : BitVec 64} {c sz sc : Nat}
    {cn : Bool → BitVec 32} {u : Bool → BitVec 64} {hb : Bool → BitVec 8}
    (hS : ∀ b, SV (E b) (S b) 0x100c27c#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0)
    (hle : ∀ b, (B + 0x60#64).toNat ≤ (s b).sp.toNat)
    (hra : ∀ b, (0x100c074#64 : BitVec 64) ≠ (s b).regs.read 30)
    (h0 : ∀ b, v b 0#5 = x) (hx : x.toNat < 2 ^ 48) (h19 : ∀ b, v b 19#5 = mA)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 c) (h21 : ∀ b, v b 21#5 = BitVec.ofNat 64 sc)
    (h22 : ∀ b, v b 22#5 = 0x1011000#64) (h23 : ∀ b, v b 23#5 = BitVec.ofNat 64 sc)
    (h24 : ∀ b, v b 24#5 = BitVec.ofNat 64 sz) (hsz : BitVec.ofNat 64 sz ≠ 0#64)
    (h26 : ∀ b, v b 26#5 = len) (hsc : sc < 48)
    (hA : mA.toNat + 64 < 2 ^ 64)
    (dMB : mA.toNat + 40 ≤ x.toNat ∨ x.toNat + 16 ≤ mA.toNat)
    (dMC : mA.toNat + 40 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ mA.toNat)
    (dBC : x.toNat + 16 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ x.toNat)
    (hrA : ∀ b i, i < 40 → IsRw (m b) (mA + BitVec.ofNat 64 i))
    (hrB : ∀ b i, i < 16 → IsRw (m b) (x + BitVec.ofNat 64 i))
    (hcn : ∀ b, U32At (m b) (mallocCtxAddr + 0x0c#64) (cn b))
    (hu : ∀ b, U64At (m b) (uAd sc) (u b))
    (hpv : ∀ b, U64At (m b) mA 0#64) (hnx : ∀ b, U64At (m b) (mA + 8#64) 0#64)
    (hhb : ∀ b, (m b).read8 (x + 8#64) = hb b)
    (hac : ∀ b, U64At (m b) (aAd sc) 0#64)
    (hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (H : ∀ T : Bool → State, (∀ b, ∃ r : BitVec 5 → BitVec 64,
      SV (E b) (T b) ((mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 8#64)) (B + 0x60#64)
        (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)) r none (O b) ∧
      r 0#5 = 0#64 ∧
      r 19#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 0x10#64) ∧
      r 20#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 0x10#64 + 8#64) ∧
      r 21#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 0x20#64) ∧
      r 22#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 0x20#64 + 8#64) ∧
      r 23#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 0x30#64) ∧
      r 24#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 0x30#64 + 8#64) ∧
      r 25#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 0x40#64) ∧
      r 26#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 0x40#64 + 8#64) ∧
      r 27#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 0x50#64) ∧
      r 28#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 0x50#64 + 8#64) ∧
      r 29#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 B ∧
      r 30#5 = (mGF (m b) mA x len (cn b) sc c sz (u b) (hb b)).read64 (B + 8#64) ∧
      r 31#5 = v b 31#5) →
      TR k s T Q) :
    TR k s S Q := by
  have hx16 : x.toNat + 16 < 2 ^ 64 := by omega
  have tU := tUAd sc hsc
  have tAa := tAAd sc hsc
  rw [tCtx] at dMC dBC
  have t8 : (mA + 8#64).toNat = mA.toNat + 8 := toNat_addc mA 8 (by omega)
  have t10 : (mA + 0x10#64).toNat = mA.toNat + 16 := toNat_addc mA 16 (by omega)
  have t18 : (mA + 0x18#64).toNat = mA.toNat + 24 := toNat_addc mA 24 (by omega)
  have t1c : (mA + 0x1c#64).toNat = mA.toNat + 28 := toNat_addc mA 28 (by omega)
  have t20 : (mA + 0x20#64).toNat = mA.toNat + 32 := toNat_addc mA 32 (by omega)
  have tb8 : (x + 8#64).toNat = x.toNat + 8 := toNat_addc x 8 (by omega)
  have tc := tC0c
  -- segA's hypotheses
  have hrA20 : ∀ b, Q772.RwN (m b) (mA + 0x20#64) 8 := fun b => rwO (hrA b) (x := 32) (n := 8) (by omega)
  have hd : ∀ i, i < 4 → ∀ j, j < 8 → mallocCtxAddr + 0x0c#64 + BitVec.ofNat 64 i ≠ mA + 0x20#64 + BitVec.ofNat 64 j :=
    neB (by omega) (by omega) (by omega)
  refine segA hS hlt h0 hx h19 h20 h22 h24 hsz h26 hrA20 hcn hd (fun T1 pp1 hT1 => ?_)
  -- segB's hypotheses on `mA2`
  have kA : ∀ b {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}, BytesAt (m b) a bs → bs.length = n →
      a.toNat + n < 2 ^ 64 → (a.toNat + n ≤ mA.toNat + 32 ∨ mA.toNat + 40 ≤ a.toNat) →
      (a.toNat + n ≤ 16847384 + 12 ∨ 16847384 + 16 ≤ a.toNat) →
      BytesAt (mA2 (m b) mA len (cn b)) a bs := by
    intro b a bs n h hl ha d1 d2
    unfold mA2
    exact kp (k := 4) .W32 _ _ (kp (k := 8) .X64 _ _ h hl rfl ha (by omega) (by omega)) hl rfl ha (by omega) (by omega)
  have hu2 : ∀ b, U64At (mA2 (m b) mA len (cn b)) (uAd sc) (u b) := fun b =>
    kA b (n := 8) (hu b) rfl (by omega) (by omega) (by omega)
  have hnx2 : ∀ b, U64At (mA2 (m b) mA len (cn b)) (mA + 8#64) 0#64 := fun b =>
    kA b (n := 8) (hnx b) rfl (by omega) (by omega) (by omega)
  have hhb2 : ∀ b, (mA2 (m b) mA len (cn b)).read8 (x + 8#64) = hb b := fun b => by
    have h1 : BytesAt (m b) (x + 8#64) [hb b] := fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; exact ⟨by simpa [add_ofNat_add] using hrB b 8 (by omega), by simpa using hhb b⟩
    have h2 := kA b (n := 1) h1 rfl (by omega) (by omega) (by omega)
    simpa using (h2 0 (by simp)).2
  have hH2 : ∀ b, BytesAt (mA2 (m b) mA len (cn b)) (mA + 0x20#64) (leBytes16 (hHV (m b) mA len)) := fun b => by
    have w := u64At_w64 (v := x3aV ((m b).read64 (mA + 0x20#64)) len) (hrA20 b)
    have w2 := b16_of w
    unfold mA2
    exact kp (n := 2) (k := 4) .W32 _ _ w2 rfl rfl (by omega) (by omega) (by omega)
  have T1v := fun b => (hT1 b)
  refine segB (base := x) (a1 := aiV sz c) (c2 := sub1V (BitVec.ofNat 64 c))
    (x28 := sxtwV (BitVec.ofNat 64 c)) (sc := sc) (u := u) (hb := hb) (H := fun b => hHV (m b) mA len)
    (m := fun b => mA2 (m b) mA len (cn b))
    (v := fun b => Classical.choose (hT1 b)) (fun b => (Classical.choose_spec (hT1 b)).1) hlt
    (fun b => by have := (Classical.choose_spec (hT1 b)).2; rw [this.2.2.2.2.2.2 0#5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h0 b])
    (fun b => (Classical.choose_spec (hT1 b)).2.1)
    (fun b => (Classical.choose_spec (hT1 b)).2.2.1)
    (fun b => by have := (Classical.choose_spec (hT1 b)).2; rw [this.2.2.2.2.2.2 19#5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h19 b])
    (fun b => by have := (Classical.choose_spec (hT1 b)).2; rw [this.2.2.2.2.2.2 21#5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h21 b])
    (fun b => by have := (Classical.choose_spec (hT1 b)).2; rw [this.2.2.2.2.2.2 22#5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h22 b])
    (fun b => by have := (Classical.choose_spec (hT1 b)).2; rw [this.2.2.2.2.2.2 23#5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h23 b])
    (fun b => (Classical.choose_spec (hT1 b)).2.2.2.2.2.2.1) hsc hA hx16 dMB (by rw [tCtx]; omega)
    (by rw [tCtx]; omega)
    (fun b i hi => rw_mA2 _ _ _ (hrA b i hi)) (fun b i hi => rw_mA2 _ _ _ (hrB b i hi))
    hu2 hnx2 hhb2 hH2 (fun T2 pp2 hT2 => ?_)
  -- segC's hypotheses on `mB`
  have kB : ∀ b {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}, BytesAt (mA2 (m b) mA len (cn b)) a bs →
      bs.length = n → a.toNat + n < 2 ^ 64 →
      (a.toNat + n ≤ (uAd sc).toNat ∨ (uAd sc).toNat + 8 ≤ a.toNat) →
      (a.toNat + n ≤ mA.toNat + 16 ∨ mA.toNat + 40 ≤ a.toNat) →
      (a.toNat + n ≤ x.toNat ∨ x.toNat + 16 ≤ a.toNat) →
      BytesAt (mB (mA2 (m b) mA len (cn b)) mA x sc (u b) (sxtwV (BitVec.ofNat 64 c)) (aiV sz c)
        (sub1V (BitVec.ofNat 64 c)) (hb b) (hHV (m b) mA len)) a bs := by
    intro b a bs n h hl ha d1 d2 d3
    unfold mB mB6
    exact kp (k := 2) .H16 _ _ (kp (k := 4) .W32 _ _ (kp (k := 1) .B8 _ _ (kp (k := 8) .X64 _ _ (kp (k := 4) .W32 _ _ (kp (k := 8) .X64 _ _ (kp (k := 4) .W32 _ _
      (kp (k := 8) .X64 _ _ h hl rfl ha (by omega) (by omega)) hl rfl ha (by omega) (by omega)) hl rfl ha (by omega)
      (by omega)) hl rfl ha (by omega) (by omega)) hl rfl ha (by omega) (by omega)) hl rfl ha (by omega)
      (by omega)) hl rfl ha (by omega) (by omega)) hl rfl ha (by omega) (by omega)
  have hpv3 : ∀ b, U64At (mB (mA2 (m b) mA len (cn b)) mA x sc (u b) (sxtwV (BitVec.ofNat 64 c)) (aiV sz c)
      (sub1V (BitVec.ofNat 64 c)) (hb b) (hHV (m b) mA len)) mA 0#64 := fun b =>
    kB b (n := 8) (kA b (n := 8) (hpv b) rfl (by omega) (by omega) (by omega)) rfl (by omega) (by omega) (by omega) (by omega)
  have hac3 : ∀ b, U64At (mB (mA2 (m b) mA len (cn b)) mA x sc (u b) (sxtwV (BitVec.ofNat 64 c)) (aiV sz c)
      (sub1V (BitVec.ofNat 64 c)) (hb b) (hHV (m b) mA len)) (aAd sc) 0#64 := fun b =>
    kB b (n := 8) (kA b (n := 8) (hac b) rfl (by omega) (by omega) (by omega)) rfl (by omega) (by omega) (by omega) (by omega)
  have T2s := fun b => Classical.choose_spec (hT2 b)
  have T1s := fun b => Classical.choose_spec (hT1 b)
  refine segC (v := fun b => Classical.choose (hT2 b)) (fun b => (T2s b).1) hlt hal hle hra
    (fun b => by
      rw [(T2s b).2.2.2 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), (T1s b).2.2.2.2.2.2.2 19#5 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h19 b])
    (fun b => (T2s b).2.2.1)
    (fun b => by
      rw [(T2s b).2.2.2 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), (T1s b).2.2.2.2.2.2.2 23#5 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h23 b])
    hsc hpv3
    (fun b i hi => by
      have := (hnx b) i (by simp [leBytes64]; omega)
      exact rw_mB _ _ _ _ _ _ _ _ _ (rw_mA2 _ _ _ this.1))
    hac3
    (fun b o ho i hi => rw_mB _ _ _ _ _ _ _ _ _ (rw_mA2 _ _ _ (hfr b o ho i hi)))
    (fun T hT => H T (fun b => ?_))
  obtain ⟨r, hr, r0, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩ := hT b
  refine ⟨r, hr, r0, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, ?_⟩
  rw [r31, (T2s b).2.2.2 31#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), (T1s b).2.2.2.2.2.2.2 31#5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]

end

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

/-- Mapped bytes and unmapped bytes are disjoint ranges. -/
theorem rngD {mm : Memory} {a e : BitVec 64} {n k : Nat} (ha : a.toNat + n < 2 ^ 64)
    (he : e.toNat + k < 2 ^ 64) (hk : 0 < k) (hn : 0 < n)
    (h1 : ∀ i, i < n → (mm.perm (a + BitVec.ofNat 64 i)).isSome)
    (h2 : ∀ j, j < k → mm.perm (e + BitVec.ofNat 64 j) = none) :
    a.toNat + n ≤ e.toNat ∨ e.toNat + k ≤ a.toNat := by
  by_cases c1 : a.toNat + n ≤ e.toNat
  · exact Or.inl c1
  by_cases c2 : e.toNat + k ≤ a.toNat
  · exact Or.inr c2
  exfalso
  rcases Nat.le_total a.toNat e.toNat with hl | hl
  · have q1 := h1 (e.toNat - a.toNat) (by omega)
    have eq : a + BitVec.ofNat 64 (e.toNat - a.toNat) = e + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_addc _ _ (by omega), toNat_addc _ _ (by omega)]; omega
    rw [eq, h2 0 hk] at q1; simp at q1
  · have q1 := h1 0 hn
    have eq : a + BitVec.ofNat 64 0 = e + BitVec.ofNat 64 (a.toNat - e.toNat) := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_addc _ _ (by omega), toNat_addc _ _ (by omega)]; omega
    rw [eq, h2 _ (by omega)] at q1; simp at q1

/-- Bytes outside the `mmap` wrapper's stack window survive the wrapper and the `mapZero`. -/
theorem trB {m U M : Memory} {B x a : BitVec 64} {n : Nat} {bs : List (BitVec 8)}
    (W1 : Q772.Wrote (Win B 0x40) m U) (W2 : Q772.Wrote (Win B 0x40) (U.mapZero x n) M)
    (hb : BytesAt m a bs) (hw : ∀ i, i < bs.length → ¬ Win B 0x40 (a + BitVec.ofNat 64 i)) :
    BytesAt M a bs := by
  intro i hi
  obtain ⟨r, e⟩ := hb i hi
  have r1 := W1.isRw r
  have r2 := (Q812CI.mo_mapZero U x n).isRw r1
  refine ⟨W2.isRw r2, ?_⟩
  rw [W2.rd _ (hw i hi), (Q812CI.mo_mapZero U x n).rd (Q812CI.isSome_of_rw r1), W1.rd _ (hw i hi), e]

theorem trR {m U M : Memory} {B x a : BitVec 64} {n : Nat}
    (W1 : Q772.Wrote (Win B 0x40) m U) (W2 : Q772.Wrote (Win B 0x40) (U.mapZero x n) M)
    (hb : IsRw m a) : IsRw M a :=
  W2.isRw ((Q812CI.mo_mapZero U x n).isRw (W1.isRw hb))

theorem lo5 (i : BitVec 5) (hi : i.toNat ≤ 5) :
    i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 := by
  have h : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 := by omega
  rcases h with h | h | h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))))

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

/-- `mmap`'s entry (`0x100d114`, return `0x100c27c`) to `alloc_slot`'s return on the mapped-group
path, generic in the memory and the registers. -/
theorem mmAC (hk : KernelOk k) {S : Bool → State} {ps : Bool → Option PState} {mA len : BitVec 64}
    {c sz sc : Nat} {cn : Bool → BitVec 32} {u : Bool → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100d114#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x40 ≤ B.toNat)
    (hBf : B.toNat + 0x60 < 2 ^ 64)
    (hle : ∀ b, (B + 0x60#64).toNat ≤ (s b).sp.toNat)
    (hra : ∀ b, (0x100c074#64 : BitVec 64) ≠ (s b).regs.read 30)
    (hW : ∀ b a, Win B 0x40 a → IsRw (m b) a)
    (hv0 : ∀ b, v b 0#5 = 0#64) (hv1 : ∀ b, v b 1#5 = len) (hv2 : ∀ b, v b 2#5 = 3#64)
    (hv3 : ∀ b, v b 3#5 = 0x22#64) (hv4 : ∀ b, v b 4#5 = 0xffffffff#64) (hv5 : ∀ b, v b 5#5 = 0#64)
    (hv30 : ∀ b, v b 30#5 = 0x100c27c#64)
    (h19 : ∀ b, v b 19#5 = mA) (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 c)
    (h21 : ∀ b, v b 21#5 = BitVec.ofNat 64 sc) (h22 : ∀ b, v b 22#5 = 0x1011000#64)
    (h23 : ∀ b, v b 23#5 = BitVec.ofNat 64 sc) (h24 : ∀ b, v b 24#5 = BitVec.ofNat 64 sz)
    (hsz : BitVec.ofNat 64 sz ≠ 0#64) (h26 : ∀ b, v b 26#5 = len) (hsc : sc < 48)
    (hl0 : len.toNat ≠ 0) (hlB : len.toNat ≤ 0x7ffffffffffffffe)
    (hgap : ∀ b, ∃ base, ValidMmapAddr (m b) base (pageAlignUp len.toNat))
    (hph : ∀ b, pageAlignUp len.toNat ≤ (O b).physMemAvail)
    (hpe : ∀ a, (m false).perm a = (m true).perm a) (hve : ∀ a, (m false).vmMeta a = (m true).vmMeta a)
    (hpo : (O false).physMemAvail = (O true).physMemAvail)
    (hA : mA.toNat + 64 < 2 ^ 64)
    (dMC : mA.toNat + 40 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ mA.toNat)
    (dWA : ∀ a, Win B 0x40 a → a.toNat < mA.toNat ∨ mA.toNat + 40 ≤ a.toNat)
    (dWC : ∀ a, Win B 0x40 a → a.toNat < mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ a.toNat)
    (hCm : ∀ b i, i < 0x398 → ((m b).perm (mallocCtxAddr + BitVec.ofNat 64 i)).isSome)
    (hrA : ∀ b i, i < 40 → IsRw (m b) (mA + BitVec.ofNat 64 i))
    (hcn : ∀ b, U32At (m b) (mallocCtxAddr + 0x0c#64) (cn b))
    (hu : ∀ b, U64At (m b) (uAd sc) (u b))
    (hpv : ∀ b, U64At (m b) mA 0#64) (hnx : ∀ b, U64At (m b) (mA + 8#64) 0#64)
    (hac : ∀ b, U64At (m b) (aAd sc) 0#64)
    (hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (H : ∀ (U : Bool → State) (M : Bool → Memory) (x : BitVec 64),
      (∀ b, Q772.Wrote (Win B 0x40) (m b) (U b).mem) → (∀ b, (U b).os = O b) →
      (∀ b, ValidMmapAddr (U b).mem x (pageAlignUp len.toNat) ∧
        k (U b) = execMmapAt (U b) x (pageAlignUp len.toNat) MMAP_PROT_RW) →
      (∀ b, Q772.Wrote (Win B 0x40) ((U b).mem.mapZero x (pageAlignUp len.toNat)) (M b)) →
      ∀ T : Bool → State, (∀ b, ∃ r : BitVec 5 → BitVec 64,
      SV (E b) (T b) ((mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 8#64)) (B + 0x60#64)
        (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8) r none (k (U b)).os ∧
      r 0#5 = 0#64 ∧
      r 19#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 0x10#64) ∧
      r 20#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 0x10#64 + 8#64) ∧
      r 21#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 0x20#64) ∧
      r 22#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 0x20#64 + 8#64) ∧
      r 23#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 0x30#64) ∧
      r 24#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 0x30#64 + 8#64) ∧
      r 25#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 0x40#64) ∧
      r 26#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 0x40#64 + 8#64) ∧
      r 27#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 0x50#64) ∧
      r 28#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 0x50#64 + 8#64) ∧
      r 29#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 B ∧
      r 30#5 = (mGF (M b) mA x len (cn b) sc c sz (u b) 0#8).read64 (B + 8#64) ∧
      r 31#5 = v b 31#5) →
      TR k s T Q) :
    TR k s S Q := by
  have e1 : (v false 1#5).toNat = len.toNat := by rw [hv1]
  refine Q812CI.mmapRunI (av := v false) (r := 0x100c27c#64) hk hS hlt hal hB hW
    (fun b i hi => by
      rcases lo5 i hi with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hv0, hv0]
      · rw [hv1, hv1]
      · rw [hv2, hv2]
      · rw [hv3, hv3]
      · rw [hv4, hv4]
      · rw [hv5, hv5])
    hv30 (hv5 false) (by rw [e1]; exact hlB) (by rw [e1]; exact hl0) (by rw [hv3]; decide)
    (Or.inl (by rw [hv2]; rfl)) (Or.inl (by rw [hv3]; rfl)) (fun b => by rw [e1]; exact hgap b)
    (fun _ b => by rw [e1]; exact hph b) hpe hve hpo (fun T U M x WU hUr hUo PL WM hT => ?_)
  have e2 : sxtwV (zx (v false 2#5)) = MMAP_PROT_RW := by rw [hv2]; rfl
  rw [e1, e2] at PL
  have pz := Q812CI.pau_pos len.toNat (by omega)
  have pg := Q812CI.pau_ge len.toNat
  have pm := Q812CI.pau_mod len.toNat
  have x48 : x.toNat + pageAlignUp len.toNat ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, h5v, -⟩ := (PL false).1
    unfold USER_VA_LIMIT at h5v; exact h5v
  have hMz : ∀ b, (wrapSvcState (U b) (k (U b))).mem = (U b).mem.mapZero x (pageAlignUp len.toNat) := fun b =>
    Q812CI.wrapZ_eq _ _ x _ (by rw [(PL b).2]; exact (Q812CI.mmapRW _ _ _ (by
      show _ ≤ (U b).os.physMemAvail; rw [hUo b]; exact hph b)).1)
  have WM' : ∀ b, Q772.Wrote (Win B 0x40) ((U b).mem.mapZero x (pageAlignUp len.toNat)) (M b) := fun b => by
    rw [← hMz b]; exact WM b
  -- the fresh bytes
  have hun : ∀ b j, j < pageAlignUp len.toNat → (U b).mem.perm (x + BitVec.ofNat 64 j) = none := fun b j hj =>
    Q812AM3.canMap_none (PL b).1.2.2.2.2.2 hj
  have hwN : ∀ b a, Win B 0x40 a → ((U b).mem.perm a).isSome := fun b a ha => by
    rw [(WU b).perm]; exact Q812CI.isSome_of_rw (hW b a ha)
  have hxW : ∀ b j, j < pageAlignUp len.toNat → ¬ Win B 0x40 (x + BitVec.ofNat 64 j) := fun b j hj hw => by
    have := hwN b _ hw; rw [hun b j hj] at this; simp at this
  have hxz : ∀ b j, j < pageAlignUp len.toNat →
      IsRw (M b) (x + BitVec.ofNat 64 j) ∧ (M b).read8 (x + BitVec.ofNat 64 j) = 0#8 := fun b j hj => by
    have hd : (x + BitVec.ofNat 64 j - x).toNat < pageAlignUp len.toNat := by
      rw [addsub]; simp; omega
    have z := Q812CI.mz_new hd (hun b j hj)
    exact ⟨(WM' b).isRw z.2.1, by rw [(WM' b).rd _ (hxW b j hj)]; exact z.1⟩
  -- disjointness from the placement
  have dMB : mA.toNat + 40 ≤ x.toNat ∨ x.toNat + 16 ≤ mA.toNat :=
    rngD (mm := (U false).mem) (by omega) (by omega) (by decide) (by decide)
      (fun i hi => by rw [(WU false).perm]; exact Q812CI.isSome_of_rw (hrA false i hi))
      (fun j hj => hun false j (by omega))
  have dBC : x.toNat + 16 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ x.toNat := by
    have := rngD (mm := (U false).mem) (a := mallocCtxAddr) (n := 0x398) (k := 16) (by decide) (by omega)
      (by decide) (by decide)
      (fun i hi => by rw [(WU false).perm]; exact hCm false i hi)
      (fun j hj => hun false j (by omega))
    omega
  -- the facts outside the window
  have nwA : ∀ o n, o + n ≤ 40 → ∀ i, i < n → ¬ Win B 0x40 (mA + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n ho i hi hw => by
      have := dWA _ hw; rw [add_ofNat_add, toNat_addc _ _ (by omega)] at this; omega
  have nwC : ∀ o n, o + n ≤ 0x398 → ∀ i, i < n →
      ¬ Win B 0x40 (mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o n ho i hi hw => by
    have := dWC _ hw; rw [add_ofNat_add, toNat_addc _ _ (by rw [tCtx]; omega)] at this; omega
  have tU := tUAd sc hsc
  have tAa := tAAd sc hsc
  have hTv := fun b => hT b
  refine segAC (m := M) (v := fun b => Q812CI.mmRegsI (v b) (v false) x) (O := fun b => (k (U b)).os)
    (x := x) (mA := mA) (len := len) (c := c) (sz := sz) (sc := sc) (cn := cn) (u := u) (hb := fun _ => 0#8)
    hT hlt hal hle hra (fun b => by simp [Q812CI.mmRegsI, upd]) (by omega)
    (fun b => by simp [Q812CI.mmRegsI, upd, h19 b]) (fun b => by simp [Q812CI.mmRegsI, upd, h20 b])
    (fun b => by simp [Q812CI.mmRegsI, upd, h21 b]) (fun b => by simp [Q812CI.mmRegsI, upd, h22 b])
    (fun b => by simp [Q812CI.mmRegsI, upd, h23 b]) (fun b => by simp [Q812CI.mmRegsI, upd, h24 b]) hsz
    (fun b => by simp [Q812CI.mmRegsI, upd, h26 b]) hsc hA dMB dMC dBC
    (fun b i hi => trR (WU b) (WM' b) (hrA b i hi))
    (fun b i hi => (hxz b i (by omega)).1)
    (fun b => trB (WU b) (WM' b) (hcn b) (fun i hi => by
      have := nwC 0x0c 4 (by omega) i (by simpa [leBytes32] using hi); simpa using this))
    (fun b => trB (WU b) (WM' b) (hu b) (fun i hi => by
      have := nwC (0x1d0 + 8 * sc) 8 (by omega) i (by simpa [leBytes64] using hi); simpa [uAd] using this))
    (fun b => trB (WU b) (WM' b) (hpv b) (fun i hi => by
      have := nwA 0 8 (by omega) i (by simpa [leBytes64] using hi); simpa using this))
    (fun b => trB (WU b) (WM' b) (hnx b) (fun i hi => by
      have := nwA 8 8 (by omega) i (by simpa [leBytes64] using hi); simpa using this))
    (fun b => (hxz b 8 (by omega)).2)
    (fun b => trB (WU b) (WM' b) (hac b) (fun i hi => by
      have := nwC (0x50 + 8 * sc) 8 (by omega) i (by simpa [leBytes64] using hi); simpa [aAd] using this))
    (fun b o ho i hi => trR (WU b) (WM' b) (hfr b o ho i hi))
    (fun T' hT' => H U M x WU hUo PL WM' T' (fun b => ?_))
  obtain ⟨r, hr, r0, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩ := hT' b
  exact ⟨r, hr, r0, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, by rw [r31]; simp [Q812CI.mmRegsI, upd]⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM7
/-!
# q812 `alloc_slot` (Brief T): the ten `mmap`-entry obligations

Each of `grpPre_of_MMM`'s ten mapped-group arguments is `grpM_gen` (`AllocSlot_GM6`) at its `(cnt, len)`
(a `GLen` case) and with its register predicate weakened to `MmG`. `ten_of` packages them;
`grpPre_of_GM` is `grpPre_of_MMM` with the ten replaced by the two residuals `GrpMMem`, `GrpMRet`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

theorem bg_keep {u : State} {v v0 : BitVec 5 → BitVec 64} (h : BG u v0)
    (k19 : v 19#5 = v0 19#5) (k21 : v 21#5 = v0 21#5) (k22 : v 22#5 = v0 22#5) (k23 : v 23#5 = v0 23#5)
    (k24 : v 24#5 = v0 24#5) : BG u v := by
  obtain ⟨a, b, c, d, e⟩ := h
  exact ⟨k19.trans a, k21.trans b, k22.trans c, k23.trans d, k24.trans e⟩

theorem pb_keep {u : State} {c : Nat} {v v0 : BitVec 5 → BitVec 64} (h : PB u c v0)
    (k19 : v 19#5 = v0 19#5) (k20 : v 20#5 = v0 20#5) (k21 : v 21#5 = v0 21#5) (k22 : v 22#5 = v0 22#5)
    (k23 : v 23#5 = v0 23#5) (k24 : v 24#5 = v0 24#5) : PB u c v :=
  ⟨bg_keep h.1 k19 k21 k22 k23 k24, k20.trans h.2⟩

theorem rf1_pb {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    (hR : ∀ u X sc c v, R u X sc c v → PB u c v) {u : State} {X : MallocngState} {sc c : Nat}
    {v : BitVec 5 → BitVec 64} (h : RF1 R u X sc c v) : PB u c v := by
  obtain ⟨v0, h0, hj⟩ := h
  exact pb_keep (hR _ _ _ _ _ h0) (hj _ (by decide)) (hj _ (by decide)) (hj _ (by decide)) (hj _ (by decide))
    (hj _ (by decide)) (hj _ (by decide))

theorem k230_pb {R0 : (BitVec 5 → BitVec 64) → Prop} {u : State} {c : Nat} (hR : ∀ v, R0 v → PB u c v)
    {a : BitVec 64} {v : BitVec 5 → BitVec 64} (h : K230 R0 a v) : PB u c v ∧ v 26#5 = rnd a := by
  obtain ⟨v0, h0, hj, -, h26, -⟩ := h
  refine ⟨pb_keep (hR _ h0) ?_ ?_ ?_ ?_ ?_ ?_, h26⟩ <;>
    exact hj _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem kt_bg {R0 : (BitVec 5 → BitVec 64) → Prop} {u : State} (hR : ∀ v, R0 v → BG u v)
    {rr n26 n20 : BitVec 64} {v : BitVec 5 → BitVec 64} (h : KT R0 rr n26 n20 v) :
    BG u v ∧ v 20#5 = n20 ∧ v 26#5 = n26 := by
  obtain ⟨v0, h0, hj, -, h26, h20⟩ := h
  refine ⟨bg_keep (hR _ h0) ?_ ?_ ?_ ?_ ?_, h20, h26⟩ <;>
    exact hj _ (by decide) (by decide) (by decide) (by decide)

theorem k408_bg {R0 : (BitVec 5 → BitVec 64) → Prop} {u : State} (hR : ∀ v, R0 v → BG u v)
    {a : BitVec 64} {v : BitVec 5 → BitVec 64} (h : K408 R0 a v) : BG u v := by
  obtain ⟨v0, h0, hj, -⟩ := h
  exact bg_keep (hR _ h0) (hj _ (by decide) (by decide) (by decide)) (hj _ (by decide) (by decide) (by decide))
    (hj _ (by decide) (by decide) (by decide)) (hj _ (by decide) (by decide) (by decide))
    (hj _ (by decide) (by decide) (by decide))

/-- The trimmed count is `1` or `cnt`. -/
theorem trim_c {rr y26 x2 n26 n20 : BitVec 64} {u16 cnt : Nat} (h : TrimRes rr y26 x2 u16 cnt n26 n20) :
    ∃ c, (c = 1 ∨ c = cnt) ∧ n20 = BitVec.ofNat 64 c := by
  rcases h with ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, -, e⟩ | ⟨-, -, -, -, e⟩
  · exact ⟨1, Or.inl rfl, e⟩
  · exact ⟨cnt, Or.inr rfl, e⟩
  · exact ⟨cnt, Or.inr rfl, e⟩
  · exact ⟨1, Or.inl rfl, e⟩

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

theorem u16_ne : ∀ sc, sc < 48 → BitVec.ofNat 64 (sizeClassUnits sc * 16) ≠ 0#64 := by decide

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

theorem ne_tn {x y : BitVec 64} (h : x.toNat ≠ y.toNat) : x ≠ y := fun e => h (congrArg BitVec.toNat e)

theorem tBA (sc : Nat) (hsc : sc < 48) : (bAddr sc).toNat = 16847384 + 0x370 + (sc - 7) := by
  unfold bAddr; rw [toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega

theorem tSq : seqAddr.toNat = 16847384 + 0x390 := rfl

/-- A `ctx` word below `0x370` misses the `bounces` byte and `seq`. -/
theorem ctx_lo {a : BitVec 64} {n sc : Nat} (hsc : sc < 48) (ha : a.toNat + n ≤ 16847384 + 0x370)
    (ha2 : a.toNat + n < 2 ^ 64) :
    (sc ≤ 38 → ∀ i, i < n → a + BitVec.ofNat 64 i ≠ bAddr sc) ∧
      (∀ i, i < n → a + BitVec.ofNat 64 i ≠ seqAddr) := by
  refine ⟨fun _ i hi => ne_tn ?_, fun i hi => ne_tn ?_⟩
  · rw [toNat_addc _ _ (by omega), tBA sc hsc]; omega
  · rw [toNat_addc _ _ (by omega), tSq]; omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC17
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA16` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `RAt`, `red_of` (the declarations of `AllocSlot_GA16` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem red_of (p : MArgs) (s U : Bool → State) (m : Bool → Memory) (R0 : Bool → (BitVec 5 → BitVec 64) → Prop)
    (A : Nat) (hA : A < 2 ^ 32) (hsc : p.sc < 48) (hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat)
    (hR : ∀ b v, R0 b v → v 21#5 = BitVec.ofNat 64 p.sc ∧ v 0#5 = BitVec.ofNat 64 A ∧ v 4#5 = 4096#64)
    (hN : newCnt p.sc A = none → RAt k env Q p s U 0x100c230#64 m
      (fun b v => ∃ v0, R0 b v0 ∧ ∀ j : BitVec 5, j ≠ 1#5 → v j = v0 j))
    (hS : ∀ n, newCnt p.sc A = some n → RAt k env Q p s U 0x100c3ec#64 m
      (fun b v => ∃ v0, R0 b v0 ∧ (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 20#5 → v j = v0 j) ∧
        v 0#5 = BitVec.ofNat 64 n ∧ v 20#5 = BitVec.ofNat 64 n)) :
    RAt k env Q p s U 0x100c394#64 m R0 := by
  intro V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have r21 := fun b => (hR b (v b) (hv b).2).1
  have r0 := fun b => (hR b (v b) (hv b).2).2.1
  have r4 := fun b => (hR b (v b) (hv b).2).2.2
  have tA : (BitVec.ofNat 64 A).toNat = A := by simp; omega
  have fN : ∀ (S : Bool → State) (ps : Bool → Option PState), newCnt p.sc A = none →
      (∀ b, SV (U b) (S b) 0x100c230#64 (aB (s false).sp) (m b) (upd (v b) 1#5 (BitVec.ofNat 64 (p.sc % 4)))
        (ps b) (U b).os) → TR k s S (Q p s) := fun S ps hn hX =>
    hN hn S (fun b => ⟨_, (hX b).weak, v b, (hv b).2, fun j n1 => by simp [upd, n1]⟩)
  have fS : ∀ (S : Bool → State) (ps : Bool → Option PState) (n : Nat), newCnt p.sc A = some n →
      (∀ b, SV (U b) (S b) 0x100c3ec#64 (aB (s false).sp) (m b)
        (upd (upd (upd (v b) 1#5 (BitVec.ofNat 64 (p.sc % 4))) 0#5 (BitVec.ofNat 64 n)) 20#5 (BitVec.ofNat 64 n))
        (ps b) (U b).os) → TR k s S (Q p s) := fun S ps n hn hX =>
    hS n hn S (fun b => ⟨_, (hX b).weak, v b, (hv b).2, fun j n0 n1 n20 => by simp [upd, n0, n1, n20],
      by simp [upd], by simp [upd]⟩)
  -- and w1, w21, #3
  refine stR (fun b => (hv b).1) hlt 0xb394 (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 21#5) 0x0000000300000003#64)
    0x100c398#64 1#5 (fun _ => BitVec.ofNat 64 (p.sc % 4)) rfl
    (fun b => by simp [((hv b).1).regs, ((hv b).1).pc, r21 b]; rw [and3 p.sc hsc]) (fun T1 hT1 => ?_)
  have m4 := Nat.mod_lt p.sc (show 0 < 4 by omega)
  -- cmp w1, #1
  refine stF hT1 hlt 0xb398 (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 0x001#12 false) 0x100c39c#64
    (fun _ => fsub32 (BitVec.ofNat 64 (p.sc % 4)) 1#64) rfl
    (fun b => by simp [(hT1 b).regs, (hT1 b).pc, fsub32, upd]) (fun T2 hT2 => ?_)
  have e1 : ConditionHolds .EQ (fsub32 (BitVec.ofNat 64 (p.sc % 4)) 1#64) = decide (p.sc % 4 = 1) := by
    generalize p.sc % 4 = r at m4 ⊢; revert r; decide
  by_cases h1 : p.sc % 4 = 1
  · refine sBc hT2 hlt 0xb39c .EQ 0x2c#64 0x100c3c8#64 rfl (by rw [e1, decide_eq_true h1]; rfl) (fun T3 hT3 => ?_)
    refine stF (fun b => (hT3 b).weak) hlt 0xb3c8 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 4#5) .LSL 3)
      0x100c3cc#64 (fun _ => fsub64 (BitVec.ofNat 64 A) 32768#64) rfl
      (fun b => by simp [(hT3 b).regs, (hT3 b).pc, upd, r0 b, r4 b, fsub64]) (fun T4 hT4 => ?_)
    by_cases hb : A ≤ 32768
    · refine sBc hT4 hlt 0xb3cc .LS 0xfffffffffffffe64#64 0x100c230#64 rfl
        (by rw [Q812CF4.c_ls64, decide_eq_true (by rw [tA]; exact hb)]; rfl) (fun T5 hT5 => ?_)
      exact fN T5 _ (by unfold newCnt; simp [h1, Nat.not_lt.mpr hb]) hT5
    refine sBc hT4 hlt 0xb3cc .LS 0xfffffffffffffe64#64 0x100c3d0#64 rfl
      (by rw [Q812CF4.c_ls64, decide_eq_false (by rw [tA]; exact hb)]; rfl) (fun T5 hT5 => ?_)
    refine stR (fun b => (hT5 b).weak) hlt 0xb3d0 (.moveWide .W64 .MOVZ (.gpr 0#5) 0x0002#16 0) 0x100c3d4#64 0#5
      (fun _ => BitVec.ofNat 64 2) rfl (fun b => by simp [(hT5 b).pc]) (fun T6 hT6 => ?_)
    refine stR hT6 hlt 0xb3d4 (.logicalShift .W32 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) 0x100c3d8#64 20#5
      (fun _ => BitVec.ofNat 64 2) rfl (fun b => by simp [(hT6 b).regs, (hT6 b).pc, upd]) (fun T7 hT7 => ?_)
    refine stJ hT7 hlt 0xb3d8 (.b 0x14#64) 0x100c3ec#64 rfl
      (fun b => by rw [Q812NF.k_x_b, (hT7 b).pc]; rfl) (fun T8 hT8 => ?_)
    exact fS T8 _ 2 (by unfold newCnt; simp [h1, Nat.lt_of_not_le hb]) hT8
  refine sBc hT2 hlt 0xb39c .EQ 0x2c#64 0x100c3a0#64 rfl (by rw [e1, decide_eq_false h1]; rfl) (fun T3 hT3 => ?_)
  -- cmp w1, #2
  refine stF (fun b => (hT3 b).weak) hlt 0xb3a0 (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 0x002#12 false) 0x100c3a4#64
    (fun _ => fsub32 (BitVec.ofNat 64 (p.sc % 4)) 2#64) rfl
    (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub32, upd]) (fun T4 hT4 => ?_)
  have e2 : ConditionHolds .EQ (fsub32 (BitVec.ofNat 64 (p.sc % 4)) 2#64) = decide (p.sc % 4 = 2) := by
    generalize p.sc % 4 = r at m4 ⊢; revert r; decide
  -- the shared tail `mov x0, #3; mov w20, w0` at `0x100c3e4`
  have t3 : ∀ (S : Bool → State) (ps : Bool → Option PState), newCnt p.sc A = some 3 →
      (∀ b, SV (U b) (S b) 0x100c3e4#64 (aB (s false).sp) (m b) (upd (v b) 1#5 (BitVec.ofNat 64 (p.sc % 4)))
        (ps b) (U b).os) → TR k s S (Q p s) := by
    intro S ps hn hS
    refine stR (fun b => (hS b).weak) hlt 0xb3e4 (.moveWide .W64 .MOVZ (.gpr 0#5) 0x0003#16 0) 0x100c3e8#64 0#5
      (fun _ => BitVec.ofNat 64 3) rfl (fun b => by simp [(hS b).pc]) (fun T6 hT6 => ?_)
    refine stR hT6 hlt 0xb3e8 (.logicalShift .W32 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) 0x100c3ec#64 20#5
      (fun _ => BitVec.ofNat 64 3) rfl (fun b => by simp [(hT6 b).regs, (hT6 b).pc, upd]) (fun T7 hT7 => ?_)
    exact fS T7 _ 3 hn hT7
  by_cases h2 : p.sc % 4 = 2
  · refine sBc hT4 hlt 0xb3a4 .EQ 0x38#64 0x100c3dc#64 rfl (by rw [e2, decide_eq_true h2]; rfl) (fun T5 hT5 => ?_)
    refine stF (fun b => (hT5 b).weak) hlt 0xb3dc (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 4#5) .LSL 2)
      0x100c3e0#64 (fun _ => fsub64 (BitVec.ofNat 64 A) 16384#64) rfl
      (fun b => by simp [(hT5 b).regs, (hT5 b).pc, upd, r0 b, r4 b, fsub64]) (fun T6 hT6 => ?_)
    by_cases hb : A ≤ 16384
    · refine sBc hT6 hlt 0xb3e0 .LS 0xfffffffffffffe50#64 0x100c230#64 rfl
        (by rw [Q812CF4.c_ls64, decide_eq_true (by rw [tA]; exact hb)]; rfl) (fun T7 hT7 => ?_)
      exact fN T7 _ (by unfold newCnt; simp [h2, Nat.not_lt.mpr hb]) hT7
    refine sBc hT6 hlt 0xb3e0 .LS 0xfffffffffffffe50#64 0x100c3e4#64 rfl
      (by rw [Q812CF4.c_ls64, decide_eq_false (by rw [tA]; exact hb)]; rfl) (fun T7 hT7 => ?_)
    exact t3 T7 _ (by unfold newCnt; simp [h2, Nat.lt_of_not_le hb]) hT7
  refine sBc hT4 hlt 0xb3a4 .EQ 0x38#64 0x100c3a8#64 rfl (by rw [e2, decide_eq_false h2]; rfl) (fun T5 hT5 => ?_)
  by_cases h3 : p.sc % 4 = 3
  · -- cbnz w1 taken
    refine stJ (fun b => (hT5 b).weak) hlt 0xb3a8 (.cbz .W32 true (.gpr 1#5) 0xfffffffffffffe88#64) 0x100c230#64 rfl
      (fun b => by simp [(hT5 b).regs, (hT5 b).pc, upd, h3]) (fun T6 hT6 => ?_)
    exact fN T6 _ (by unfold newCnt; simp [h3]) hT6
  have h0 : p.sc % 4 = 0 := by omega
  refine stJ (fun b => (hT5 b).weak) hlt 0xb3a8 (.cbz .W32 true (.gpr 1#5) 0xfffffffffffffe88#64) 0x100c3ac#64 rfl
    (fun b => by simp [(hT5 b).regs, (hT5 b).pc, upd, h0]) (fun T6 hT6 => ?_)
  refine stF hT6 hlt 0xb3ac (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 4#5) .LSL 3)
    0x100c3b0#64 (fun _ => fsub64 (BitVec.ofNat 64 A) 32768#64) rfl
    (fun b => by simp [(hT6 b).regs, (hT6 b).pc, upd, r0 b, r4 b, fsub64]) (fun T7 hT7 => ?_)
  by_cases hb : 32768 < A
  · refine sBc hT7 hlt 0xb3b0 .HI 0x34#64 0x100c3e4#64 rfl
      (by rw [c_hi64', decide_eq_true (by rw [tA]; exact hb)]; rfl) (fun T8 hT8 => ?_)
    exact t3 T8 _ (by unfold newCnt; simp [h0, hb]) hT8
  refine sBc hT7 hlt 0xb3b0 .HI 0x34#64 0x100c3b4#64 rfl
    (by rw [c_hi64', decide_eq_false (by rw [tA]; exact hb)]; rfl) (fun T8 hT8 => ?_)
  refine stF (fun b => (hT8 b).weak) hlt 0xb3b4 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 4#5) .LSL 1)
    0x100c3b8#64 (fun _ => fsub64 (BitVec.ofNat 64 A) 8192#64) rfl
    (fun b => by simp [(hT8 b).regs, (hT8 b).pc, upd, r0 b, r4 b, fsub64]) (fun T9 hT9 => ?_)
  by_cases hc : A ≤ 8192
  · refine sBc hT9 hlt 0xb3b8 .LS 0xfffffffffffffe78#64 0x100c230#64 rfl
      (by rw [Q812CF4.c_ls64, decide_eq_true (by rw [tA]; exact hc)]; rfl) (fun T10 hT10 => ?_)
    exact fN T10 _ (by unfold newCnt; simp [h0, hb, Nat.not_lt.mpr hc]) hT10
  refine sBc hT9 hlt 0xb3b8 .LS 0xfffffffffffffe78#64 0x100c3bc#64 rfl
    (by rw [Q812CF4.c_ls64, decide_eq_false (by rw [tA]; exact hc)]; rfl) (fun T10 hT10 => ?_)
  refine stR (fun b => (hT10 b).weak) hlt 0xb3bc (.moveWide .W64 .MOVZ (.gpr 0#5) 0x0005#16 0) 0x100c3c0#64 0#5
    (fun _ => BitVec.ofNat 64 5) rfl (fun b => by simp [(hT10 b).pc]) (fun T11 hT11 => ?_)
  refine stR hT11 hlt 0xb3c0 (.logicalShift .W32 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) 0x100c3c4#64 20#5
    (fun _ => BitVec.ofNat 64 5) rfl (fun b => by simp [(hT11 b).regs, (hT11 b).pc, upd]) (fun T12 hT12 => ?_)
  refine stJ hT12 hlt 0xb3c4 (.b 0x28#64) 0x100c3ec#64 rfl
    (fun b => by rw [Q812NF.k_x_b, (hT12 b).pc]; rfl) (fun T13 hT13 => ?_)
  exact fS T13 _ 5 (by unfold newCnt; simp [h0, hb, Nat.lt_of_not_le hc]) hT13

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC19
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA18` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `t3ec_of`, `GrpT408`, `Keeps24`, `grpRedS_of`, `keeps24_KRT`, `keeps24_KRA` (the declarations of `AllocSlot_GA18` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem t3ec_of (p : MArgs) (s U : Bool → State) (m : Bool → Memory) (R0 : Bool → (BitVec 5 → BitVec 64) → Prop)
    (g n : BitVec 64) (hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat)
    (hR : ∀ b v, R0 b v → v 24#5 = g ∧ v 4#5 = 4096#64 ∧ v 0#5 = n)
    (hO : RAt k env Q p s U 0x100c408#64 m (fun b v => K408 (R0 b) (g * n) v)) :
    RAt k env Q p s U 0x100c3ec#64 m R0 := by
  intro V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have r24 := fun b => (hR b (v b) (hv b).2).1
  have r4 := fun b => (hR b (v b) (hv b).2).2.1
  have r0 := fun b => (hR b (v b) (hv b).2).2.2
  refine stR (fun b => (hv b).1) hlt 0xb3ec (.dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 24#5) (.gpr 0#5) .xzr)
    0x100c3f0#64 0#5 (fun _ => g * n) rfl
    (fun b => by simp [((hv b).1).regs, ((hv b).1).pc, r24 b, r0 b]) (fun T1 hT1 => ?_)
  refine stR hT1 hlt 0xb3f0 (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 4#5) 0x001#12 false) 0x100c3f4#64 3#5
    (fun _ => 4095#64) rfl
    (fun b => by simp [(hT1 b).regs, (hT1 b).pc, upd, r4 b, c4095]) (fun T2 hT2 => ?_)
  refine stR hT2 hlt 0xb3f4 (.moveWide .W64 .MOVN (.gpr 26#5) 0x000f#16 0) 0x100c3f8#64 26#5
    (fun _ => 0xfffffffffffffff0#64) rfl
    (fun b => by simp [(hT2 b).pc, execMoveWide]) (fun T3 hT3 => ?_)
  refine stR hT3 hlt 0xb3f8 (.addSubShift .W64 .SUB (.gpr 26#5) (.gpr 26#5) (.gpr 0#5) .LSL 0) 0x100c3fc#64 26#5
    (fun _ => 0xfffffffffffffff0#64 - g * n) rfl
    (fun b => by simp [(hT3 b).regs, (hT3 b).pc, upd, Q812C.awc_sub]) (fun T4 hT4 => ?_)
  refine stR hT4 hlt 0xb3fc (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x010#12 false) 0x100c400#64 0#5
    (fun _ => g * n + 16#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT4 b).regs, (hT4 b).pc]; simp [upd]) (fun T5 hT5 => ?_)
  refine stR hT5 hlt 0xb400 (.logicalShift .W64 .AND (.gpr 26#5) (.gpr 26#5) (.gpr 3#5) .LSL 0) 0x100c404#64 26#5
    (fun _ => (0xfffffffffffffff0#64 - g * n) &&& 4095#64) rfl
    (fun b => by simp [(hT5 b).regs, (hT5 b).pc, upd]) (fun T6 hT6 => ?_)
  refine stR hT6 hlt 0xb404 (.addSubShift .W64 .ADD (.gpr 26#5) (.gpr 26#5) (.gpr 0#5) .LSL 0) 0x100c408#64 26#5
    (fun _ => rnd (g * n)) rfl
    (fun b => by simp [(hT6 b).regs, (hT6 b).pc, upd, Q812W2.addWC_add, rnd]) (fun T7 hT7 => ?_)
  exact hO T7 (fun b => ⟨_, hT7 b, v b, (hv b).2, fun j n0 n3 n26 => by simp [upd, n0, n3, n26],
    by simp [upd], by simp [upd], by simp [upd]⟩)

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC20
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA19` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `t230_of` (the declarations of `AllocSlot_GA19` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem t230_of (p : MArgs) (s U : Bool → State) (m : Bool → Memory) (R0 : Bool → (BitVec 5 → BitVec 64) → Prop)
    (u16 c : Nat) (B : Bool) (hu : u16 < 2 ^ 31) (hc : c ≤ 32)
    (hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat)
    (hR : ∀ b v, R0 b v → v 27#5 = BitVec.ofNat 64 u16 ∧ v 20#5 = BitVec.ofNat 64 c ∧ v 4#5 = 4096#64 ∧
      v 5#5 = (if B = true then 1#64 else 0#64))
    (hTr : c ≤ 7 ∧ B = false → RAt k env Q p s U 0x100c408#64 m
      (fun b v => K230 (R0 b) (BitVec.ofNat 64 u16 * BitVec.ofNat 64 c) v))
    (hMm : ¬ (c ≤ 7 ∧ B = false) → RAt k env Q p s U 0x100c260#64 m
      (fun b v => K230 (R0 b) (BitVec.ofNat 64 u16 * BitVec.ofNat 64 c) v)) :
    RAt k env Q p s U 0x100c230#64 m R0 := by
  intro V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have r27 := fun b => (hR b (v b) (hv b).2).1
  have r20 := fun b => (hR b (v b) (hv b).2).2.1
  have r4 := fun b => (hR b (v b) (hv b).2).2.2.1
  have r5 := fun b => (hR b (v b) (hv b).2).2.2.2
  -- smull x27, w27, w20
  refine stR (fun b => (hv b).1) hlt 0xb230 (.dataProc3 .W64 .SMADDL (.gpr 27#5) (.gpr 27#5) (.gpr 20#5) .xzr)
    0x100c234#64 27#5 (fun _ => BitVec.ofNat 64 u16 * BitVec.ofNat 64 c) rfl
    (fun b => by
      simp [((hv b).1).regs, ((hv b).1).pc, r27 b, r20 b]
      rw [se32 _ hu, se32 _ (by omega)]) (fun T1 hT1 => ?_)
  -- cmp w20, #7
  refine stF hT1 hlt 0xb234 (.addSubImm .W32 .SUBS .xzr (.gpr 20#5) 0x007#12 false) 0x100c238#64
    (fun _ => fsub32 (BitVec.ofNat 64 c) 7#64) rfl
    (fun b => by simp [(hT1 b).regs, (hT1 b).pc, fsub32, upd, r20 b]) (fun T2 hT2 => ?_)
  -- sub x3, x4, #1
  refine stR hT2 hlt 0xb238 (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 4#5) 0x001#12 false) 0x100c23c#64 3#5
    (fun _ => 4095#64) rfl
    (fun b => by simp [(hT2 b).regs, (hT2 b).pc, upd, r4 b, c4095]) (fun T3 hT3 => ?_)
  -- mov x26, #-16
  refine stR hT3 hlt 0xb23c (.moveWide .W64 .MOVN (.gpr 26#5) 0x000f#16 0) 0x100c240#64 26#5
    (fun _ => 0xfffffffffffffff0#64) rfl
    (fun b => by simp [(hT3 b).pc, execMoveWide]) (fun T4 hT4 => ?_)
  -- sub x26, x26, x27
  refine stR hT4 hlt 0xb240 (.addSubShift .W64 .SUB (.gpr 26#5) (.gpr 26#5) (.gpr 27#5) .LSL 0) 0x100c244#64 26#5
    (fun _ => 0xfffffffffffffff0#64 - BitVec.ofNat 64 u16 * BitVec.ofNat 64 c) rfl
    (fun b => by simp [(hT4 b).regs, (hT4 b).pc, upd, Q812C.awc_sub]) (fun T5 hT5 => ?_)
  -- eor w1, w5, #1
  refine stR hT5 hlt 0xb244 (.logicalImm .W32 .EOR (.gpr 1#5) (.gpr 5#5) 0x0000000100000001#64) 0x100c248#64 1#5
    (fun _ => if B = true then 0#64 else 1#64) rfl
    (fun b => by
      have h5 : (T5 b).regs.read 5#5 = if B = true then 1#64 else 0#64 := by rw [(hT5 b).regs]; simp [upd, r5 b]
      cases B <;> simp [h5, (hT5 b).pc]) (fun T6 hT6 => ?_)
  -- cset w0, le
  refine stR hT6 hlt 0xb248 (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .GT) 0x100c24c#64 0#5
    (fun _ => if decide (7 < c) = true then 0#64 else 1#64) rfl
    (fun b => by
      have hcg : ConditionHolds .GT (T6 b).pstate = decide (7 < c) := by
        rw [(hT6 b).fl _ rfl, c_gt7 c hc]
      rw [x_cset _ 0#5 .GT rfl, hcg, (hT6 b).pc]; rfl) (fun T7 hT7 => ?_)
  -- add x27, x27, #16
  refine stR hT7 hlt 0xb24c (.addSubImm .W64 .ADD (.gpr 27#5) (.gpr 27#5) 0x010#12 false) 0x100c250#64 27#5
    (fun _ => BitVec.ofNat 64 u16 * BitVec.ofNat 64 c + 16#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT7 b).regs, (hT7 b).pc]; simp [upd]) (fun T8 hT8 => ?_)
  -- and x26, x26, x3
  refine stR hT8 hlt 0xb250 (.logicalShift .W64 .AND (.gpr 26#5) (.gpr 26#5) (.gpr 3#5) .LSL 0) 0x100c254#64 26#5
    (fun _ => (0xfffffffffffffff0#64 - BitVec.ofNat 64 u16 * BitVec.ofNat 64 c) &&& 4095#64) rfl
    (fun b => by simp [(hT8 b).regs, (hT8 b).pc, upd]) (fun T9 hT9 => ?_)
  -- tst w0, w1
  refine stF hT9 hlt 0xb254 (.logicalShift .W32 .ANDS .xzr (.gpr 0#5) (.gpr 1#5) .LSL 0) 0x100c258#64
    (fun _ => tF (decide (7 < c)) B) rfl
    (fun b => by
      rw [x_tst _ (decide (7 < c)) B (by rw [(hT9 b).regs]; simp [upd]) (by rw [(hT9 b).regs]; simp [upd]), (hT9 b).pc]; rfl)
    (fun T10 hT10 => ?_)
  -- add x26, x26, x27
  refine stR hT10 hlt 0xb258 (.addSubShift .W64 .ADD (.gpr 26#5) (.gpr 26#5) (.gpr 27#5) .LSL 0) 0x100c25c#64 26#5
    (fun _ => rnd (BitVec.ofNat 64 u16 * BitVec.ofNat 64 c)) rfl
    (fun b => by simp [(hT10 b).regs, (hT10 b).pc, upd, Q812W2.addWC_add, rnd]) (fun T11 hT11 => ?_)
  have fin : ∀ (Y : BitVec 64) (S : Bool → State) (ps : Bool → Option PState),
      RAt k env Q p s U Y m (fun b v => K230 (R0 b) (BitVec.ofNat 64 u16 * BitVec.ofNat 64 c) v) →
      (∀ b, SV (U b) (S b) Y (aB (s false).sp) (m b)
        (upd (upd (upd (upd (upd (upd (upd (v b) 27#5 (BitVec.ofNat 64 u16 * BitVec.ofNat 64 c)) 3#5 4095#64)
          26#5 0xfffffffffffffff0#64) 26#5 (0xfffffffffffffff0#64 - BitVec.ofNat 64 u16 * BitVec.ofNat 64 c))
          1#5 (if B = true then 0#64 else 1#64)) 0#5 (if decide (7 < c) = true then 0#64 else 1#64))
          27#5 (BitVec.ofNat 64 u16 * BitVec.ofNat 64 c + 16#64) |> fun r => upd (upd r 26#5
            ((0xfffffffffffffff0#64 - BitVec.ofNat 64 u16 * BitVec.ofNat 64 c) &&& 4095#64)) 26#5
            (rnd (BitVec.ofNat 64 u16 * BitVec.ofNat 64 c)))
        (ps b) (U b).os) → TR k s S (Q p s) := by
    intro Y S ps hY hS
    exact hY S (fun b => ⟨_, (hS b).weak, v b, (hv b).2,
      fun j n0 n1 n3 n26 n27 => by simp [upd, n0, n1, n3, n26, n27], by simp [upd], by simp [upd], by simp [upd]⟩)
  by_cases hq : c ≤ 7 ∧ B = false
  · refine sBc hT11 hlt 0xb25c .NE 0x1ac#64 0x100c408#64 rfl
      (by rw [ne_tF, decide_eq_false (by omega), hq.2]; rfl) (fun T12 hT12 => ?_)
    exact fin _ T12 _ (hTr hq) hT12
  refine sBc hT11 hlt 0xb25c .NE 0x1ac#64 0x100c260#64 rfl
    (by
      by_cases h7 : 7 < c
      · rw [ne_tF, decide_eq_true h7]; rfl
      · have hB : B = true := by cases B <;> simp_all
        rw [ne_tF, hB]; simp) (fun T12 hT12 => ?_)
  exact fin _ T12 _ (hMm hq) hT12

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC21
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA20` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `GrpX`, `Keeps230`, `e230_of`, `keeps230_KRT`, `keeps230_KRA`, `keeps230_RF1`, `grpMC_of`, `grpMAC_of`, `grpRedN_of` (the declarations of `AllocSlot_GA20` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem keeps230_RF1 {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    (hK : Keeps230 k env NI Q R) : Keeps230 k env NI Q (RF1 R) := by
  intro p s X w U H b v hK1
  obtain ⟨v1, hR, e⟩ := hK1
  have := hK p s X w U H b v1 hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e 27#5 (by decide)]; exact this.1
  · rw [e 20#5 (by decide)]; exact this.2.1
  · rw [e 4#5 (by decide)]; exact this.2.2.1
  · rw [e 5#5 (by decide)]; exact this.2.2.2

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC22
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA21` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `trim_of` (the declarations of `AllocSlot_GA21` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem trim_of (p : MArgs) (s U : Bool → State) (m : Bool → Memory) (R0 : Bool → (BitVec 5 → BitVec 64) → Prop)
    (req u16 cnt : Nat) (x2 y26 : BitVec 64) (hu : u16 < 2 ^ 32) (hc : cnt ≤ 32)
    (hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat)
    (hR : ∀ b v, R0 b v → v 25#5 = BitVec.ofNat 64 req ∧ v 3#5 = 4095#64 ∧ v 24#5 = BitVec.ofNat 64 u16 ∧
      v 4#5 = 4096#64 ∧ v 2#5 = x2 ∧ v 20#5 = BitVec.ofNat 64 cnt ∧ v 26#5 = y26)
    (hO : ∀ n26 n20, TrimRes (rrq req) y26 x2 u16 cnt n26 n20 →
      RAt k env Q p s U 0x100c260#64 m (fun b v => KT (R0 b) (rrq req) n26 n20 v)) :
    RAt k env Q p s U 0x100c408#64 m R0 := by
  intro V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  obtain ⟨r25, r3, r24, r4, r2, r20, r26⟩ := And.intro (fun b => (hR b (v b) (hv b).2).1)
    (And.intro (fun b => (hR b (v b) (hv b).2).2.1) (And.intro (fun b => (hR b (v b) (hv b).2).2.2.1)
    (And.intro (fun b => (hR b (v b) (hv b).2).2.2.2.1) (And.intro (fun b => (hR b (v b) (hv b).2).2.2.2.2.1)
    (And.intro (fun b => (hR b (v b) (hv b).2).2.2.2.2.2.1) (fun b => (hR b (v b) (hv b).2).2.2.2.2.2.2))))))
  have fin : ∀ (S : Bool → State) (ps : Bool → Option PState) (r : Bool → BitVec 5 → BitVec 64) (n26 n20 : BitVec 64),
      TrimRes (rrq req) y26 x2 u16 cnt n26 n20 →
      (∀ b, SV (U b) (S b) 0x100c260#64 (aB (s false).sp) (m b) (r b) (ps b) (U b).os) →
      (∀ b j, j ≠ 0#5 → j ≠ 20#5 → j ≠ 25#5 → j ≠ 26#5 → r b j = v b j) →
      (∀ b, r b 25#5 = rrq req) → (∀ b, r b 26#5 = n26) → (∀ b, r b 20#5 = n20) →
      TR k s S (Q p s) := by
    intro S ps r n26 n20 hres hS hr h25 h26 h20
    exact hO n26 n20 hres S (fun b => ⟨_, (hS b).weak, v b, (hv b).2, hr b, h25 b, h26 b, h20 b⟩)
  have tu : (BitVec.ofNat 64 u16 + 16#64).toNat = u16 + 16 := by
    simp; omega
  -- mov x0, #-20
  refine stR (fun b => (hv b).1) hlt 0xb408 (.moveWide .W64 .MOVN (.gpr 0#5) 0x0013#16 0) 0x100c40c#64 0#5
    (fun _ => 0xffffffffffffffec#64) rfl (fun b => by simp [((hv b).1).pc, execMoveWide]) (fun T1 hT1 => ?_)
  refine stR hT1 hlt 0xb40c (.addSubShift .W64 .SUB (.gpr 0#5) (.gpr 0#5) (.gpr 25#5) .LSL 0) 0x100c410#64 0#5
    (fun _ => 0xffffffffffffffec#64 - BitVec.ofNat 64 req) rfl
    (fun b => by simp [(hT1 b).regs, (hT1 b).pc, upd, r25 b, Q812C.awc_sub]) (fun T2 hT2 => ?_)
  refine stR hT2 hlt 0xb410 (.logicalShift .W64 .AND (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .LSL 0) 0x100c414#64 0#5
    (fun _ => (0xffffffffffffffec#64 - BitVec.ofNat 64 req) &&& 4095#64) rfl
    (fun b => by simp [(hT2 b).regs, (hT2 b).pc, upd, r3 b]) (fun T3 hT3 => ?_)
  refine stR hT3 hlt 0xb414 (.addSubImm .W64 .ADD (.gpr 25#5) (.gpr 25#5) 0x014#12 false) 0x100c418#64 25#5
    (fun _ => BitVec.ofNat 64 req + 20#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT3 b).regs, (hT3 b).pc]; simp [upd, r25 b]) (fun T4 hT4 => ?_)
  refine stR hT4 hlt 0xb418 (.addSubShift .W64 .ADD (.gpr 25#5) (.gpr 0#5) (.gpr 25#5) .LSL 0) 0x100c41c#64 25#5
    (fun _ => rrq req) rfl
    (fun b => by simp [(hT4 b).regs, (hT4 b).pc, upd, Q812W2.addWC_add, rrq]) (fun T5 hT5 => ?_)
  refine stR hT5 hlt 0xb41c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 24#5) 0x010#12 false) 0x100c420#64 0#5
    (fun _ => BitVec.ofNat 64 u16 + 16#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT5 b).regs, (hT5 b).pc]; simp [upd, r24 b]) (fun T6 hT6 => ?_)
  refine stF hT6 hlt 0xb420 (.addSubShift .W64 .SUBS .xzr (.gpr 25#5) (.gpr 0#5) .LSL 0) 0x100c424#64
    (fun _ => fsub64 (rrq req) (BitVec.ofNat 64 u16 + 16#64)) rfl
    (fun b => by simp [(hT6 b).regs, (hT6 b).pc, upd, fsub64]) (fun T7 hT7 => ?_)
  by_cases h1 : (rrq req).toNat < u16 + 16
  · refine sBc hT7 hlt 0xb424 .CC 0x24#64 0x100c448#64 rfl
      (by rw [c_cc64, decide_eq_true (by rw [tu]; exact h1)]; rfl) (fun T8 hT8 => ?_)
    refine stR (fun b => (hT8 b).weak) hlt 0xb448 (.logicalShift .W64 .ORR (.gpr 26#5) .xzr (.gpr 25#5) .LSL 0)
      0x100c44c#64 26#5 (fun _ => rrq req) rfl
      (fun b => by simp [(hT8 b).regs, (hT8 b).pc, upd]) (fun T9 hT9 => ?_)
    refine stR hT9 hlt 0xb44c (.moveWide .W32 .MOVZ (.gpr 20#5) 0x0001#16 0) 0x100c450#64 20#5
      (fun _ => 1#64) rfl (fun b => by simp [(hT9 b).pc, execMoveWide]) (fun T10 hT10 => ?_)
    refine stJ hT10 hlt 0xb450 (.b 0xfffffffffffffe10#64) 0x100c260#64 rfl
      (fun b => by rw [Q812NF.k_x_b, (hT10 b).pc]; rfl) (fun T11 hT11 => ?_)
    exact fin T11 _ _ (rrq req) 1#64 (Or.inl ⟨h1, rfl, rfl⟩) hT11
      (fun b j n0 n20 n25 n26 => by simp [upd, n0, n20, n25, n26]) (fun b => by simp [upd])
      (fun b => by simp [upd]) (fun b => by simp [upd])
  refine sBc hT7 hlt 0xb424 .CC 0x24#64 0x100c428#64 rfl
    (by rw [c_cc64, decide_eq_false (by rw [tu]; exact h1)]; rfl) (fun T8 hT8 => ?_)
  refine stF (fun b => (hT8 b).weak) hlt 0xb428 (.addSubShift .W64 .SUBS .xzr (.gpr 25#5) (.gpr 4#5) .LSL 2)
    0x100c42c#64 (fun _ => fsub64 (rrq req) 16384#64) rfl
    (fun b => by simp [(hT8 b).regs, (hT8 b).pc, upd, r4 b, fsub64]) (fun T9 hT9 => ?_)
  by_cases h2 : (rrq req).toNat < 16384
  · refine sBc hT9 hlt 0xb42c .CC 0xfffffffffffffe34#64 0x100c260#64 rfl
      (by rw [c_cc64, decide_eq_true (by simpa using h2)]; rfl) (fun T10 hT10 => ?_)
    exact fin T10 _ _ y26 (BitVec.ofNat 64 cnt) (Or.inr (Or.inl ⟨by omega, h2, rfl, rfl⟩)) hT10
      (fun b j n0 n20 n25 n26 => by simp [upd, n0, n20, n25, n26]) (fun b => by simp [upd])
      (fun b => by simp [upd, r26 b]) (fun b => by simp [upd, r20 b])
  refine sBc hT9 hlt 0xb42c .CC 0xfffffffffffffe34#64 0x100c430#64 rfl
    (by rw [c_cc64, decide_eq_false (by simpa using h2)]; rfl) (fun T10 hT10 => ?_)
  refine stR (fun b => (hT10 b).weak) hlt 0xb430 (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 20#5) 31 30) 0x100c434#64 0#5
    (fun _ => BitVec.ofNat 64 (2 * cnt)) rfl
    (fun b => by simp [(hT10 b).regs, (hT10 b).pc, upd, r20 b]; rw [lsl_v cnt hc]) (fun T11 hT11 => ?_)
  refine stR hT11 hlt 0xb434 (.bitfield .W64 .SBFM (.gpr 0#5) (.gpr 0#5) 0 31) 0x100c438#64 0#5
    (fun _ => BitVec.ofNat 64 (2 * cnt)) rfl
    (fun b => by simp [(hT11 b).regs, (hT11 b).pc, upd]; rw [sxtw_v (2 * cnt) (by omega)]) (fun T12 hT12 => ?_)
  refine stF hT12 hlt 0xb438 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 0#5) .LSL 0) 0x100c43c#64
    (fun _ => fsub64 x2 (BitVec.ofNat 64 (2 * cnt))) rfl
    (fun b => by simp [(hT12 b).regs, (hT12 b).pc, upd, r2 b, fsub64]) (fun T13 hT13 => ?_)
  have t2 : (BitVec.ofNat 64 (2 * cnt)).toNat = 2 * cnt := by simp; omega
  by_cases h3 : 2 * cnt ≤ x2.toNat
  · have hcs : ∀ b, ConditionHolds .CS (T13 b).pstate = true := fun b => by
      rw [(hT13 b).fl _ rfl, Q812C.c_cs64, t2]; exact decide_eq_true h3
    refine stR hT13 hlt 0xb43c (.condSelect .W64 .CSEL (.gpr 26#5) (.gpr 26#5) (.gpr 25#5) .CS) 0x100c440#64 26#5
      (fun _ => y26) rfl
      (fun b => by rw [Q812Re.x_csel64 _ _ _ _ _ rfl rfl rfl, hcs b, if_pos rfl, (hT13 b).regs, (hT13 b).pc]; simp [upd, r26 b])
      (fun T14 hT14 => ?_)
    refine stR hT14 hlt 0xb440 (.condSelect .W32 .CSINC (.gpr 20#5) (.gpr 20#5) .xzr .CS) 0x100c444#64 20#5
      (fun _ => BitVec.ofNat 64 cnt) rfl
      (fun b => by
        have hc' : (T14 b).pstate.c = true := by
          have h := hcs b; rw [(hT13 b).fl _ rfl] at h; rw [(hT14 b).fl _ rfl]; simpa [ConditionHolds] using h
        simp [execCondSelect, (hT14 b).regs, (hT14 b).pc, upd, r20 b, hc', sw_cnt2 cnt hc]
        rw [sw_cnt3 cnt hc]) (fun T15 hT15 => ?_)
    refine stJ hT15 hlt 0xb444 (.b 0xfffffffffffffe1c#64) 0x100c260#64 rfl
      (fun b => by rw [Q812NF.k_x_b, (hT15 b).pc]; rfl) (fun T16 hT16 => ?_)
    exact fin T16 _ _ y26 (BitVec.ofNat 64 cnt) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h3, rfl, rfl⟩))) hT16
      (fun b j n0 n20 n25 n26 => by simp [upd, n0, n20, n25, n26]) (fun b => by simp [upd])
      (fun b => by simp [upd]) (fun b => by simp [upd])
  have hcs : ∀ b, ConditionHolds .CS (T13 b).pstate = false := fun b => by
    rw [(hT13 b).fl _ rfl, Q812C.c_cs64, t2]; exact decide_eq_false h3
  refine stR hT13 hlt 0xb43c (.condSelect .W64 .CSEL (.gpr 26#5) (.gpr 26#5) (.gpr 25#5) .CS) 0x100c440#64 26#5
    (fun _ => rrq req) rfl
    (fun b => by rw [Q812Re.x_csel64 _ _ _ _ _ rfl rfl rfl, hcs b, (hT13 b).pc]; simp [(hT13 b).regs, upd])
    (fun T14 hT14 => ?_)
  refine stR hT14 hlt 0xb440 (.condSelect .W32 .CSINC (.gpr 20#5) (.gpr 20#5) .xzr .CS) 0x100c444#64 20#5
    (fun _ => 1#64) rfl
    (fun b => by
      have hc' : (T14 b).pstate.c = false := by
        have h := hcs b; rw [(hT13 b).fl _ rfl] at h; rw [(hT14 b).fl _ rfl]; simpa [ConditionHolds] using h
      simp [execCondSelect, (hT14 b).regs, (hT14 b).pc, upd, hc']) (fun T15 hT15 => ?_)
  refine stJ hT15 hlt 0xb444 (.b 0xfffffffffffffe1c#64) 0x100c260#64 rfl
    (fun b => by rw [Q812NF.k_x_b, (hT15 b).pc]; rfl) (fun T16 hT16 => ?_)
  exact fin T16 _ _ (rrq req) 1#64 (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, rfl, rfl⟩))) hT16
    (fun b j n0 n20 n25 n26 => by simp [upd, n0, n20, n25, n26]) (fun b => by simp [upd])
    (fun b => by simp [upd]) (fun b => by simp [upd])

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC23
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA22` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `Keeps2`, `GrpXT`, `RN`, `GrpTT`, `keeps2_KRT`, `keeps2_KRA`, `keeps2_RF1`, `keeps24_RF1`, `grpXtrim_of`, `grpT408_of` (the declarations of `AllocSlot_GA22` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem keeps2_RF1 {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    {x2f : MArgs → MallocngState → BitVec 64} (hK : Keeps2 k env NI Q R x2f) : Keeps2 k env NI Q (RF1 R) x2f := by
  intro p s X w U H b v hK1
  obtain ⟨v1, hR, e⟩ := hK1
  have := hK p s X w U H b v1 hR
  exact ⟨by rw [e 25#5 (by decide)]; exact this.1, by rw [e 2#5 (by decide)]; exact this.2⟩

theorem keeps24_RF1 {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    (hK : Keeps24 k env NI Q R) : Keeps24 k env NI Q (RF1 R) := by
  intro p s X w U H b v hK1
  obtain ⟨v1, hR, e⟩ := hK1
  have := hK p s X w U H b v1 hR
  exact ⟨by rw [e 24#5 (by decide)]; exact this.1, by rw [e 4#5 (by decide)]; exact this.2⟩

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC24
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GA23` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `mm_of`, `GrpXM`, `GrpXTM`, `GrpTTM`, `hlt_of`, `grpX_mm`, `grpXT_mm`, `grpTT_mm` (the declarations of `AllocSlot_GA23` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem mm_of (p : MArgs) (s U : Bool → State) (m : Bool → Memory) (R0 : Bool → (BitVec 5 → BitVec 64) → Prop)
    (len : BitVec 64) (hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat)
    (hR : ∀ b v, R0 b v → v 26#5 = len)
    (hO : RAt k env Q p s U 0x100d114#64 m (fun b v => MmR (R0 b) len v)) :
    RAt k env Q p s U 0x100c260#64 m R0 := by
  intro V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have r26 := fun b => hR b (v b) (hv b).2
  refine stR (fun b => (hv b).1) hlt 0xb260 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 26#5) .LSL 0)
    0x100c264#64 1#5 (fun _ => len) rfl
    (fun b => by simp [((hv b).1).regs, ((hv b).1).pc, r26 b]) (fun T1 hT1 => ?_)
  refine stR hT1 hlt 0xb264 (.moveWide .W64 .MOVZ (.gpr 5#5) 0x0000#16 0) 0x100c268#64 5#5
    (fun _ => 0#64) rfl (fun b => by simp [(hT1 b).pc, execMoveWide]) (fun T2 hT2 => ?_)
  refine stR hT2 hlt 0xb268 (.moveWide .W32 .MOVN (.gpr 4#5) 0x0000#16 0) 0x100c26c#64 4#5
    (fun _ => 0xffffffff#64) rfl (fun b => by simp [(hT2 b).pc, execMoveWide]) (fun T3 hT3 => ?_)
  refine stR hT3 hlt 0xb26c (.moveWide .W32 .MOVZ (.gpr 3#5) 0x0022#16 0) 0x100c270#64 3#5
    (fun _ => 0x22#64) rfl (fun b => by simp [(hT3 b).pc, execMoveWide]) (fun T4 hT4 => ?_)
  refine stR hT4 hlt 0xb270 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0003#16 0) 0x100c274#64 2#5
    (fun _ => 3#64) rfl (fun b => by simp [(hT4 b).pc, execMoveWide]) (fun T5 hT5 => ?_)
  refine stR hT5 hlt 0xb274 (.moveWide .W64 .MOVZ (.gpr 0#5) 0x0000#16 0) 0x100c278#64 0#5
    (fun _ => 0#64) rfl (fun b => by simp [(hT5 b).pc, execMoveWide]) (fun T6 hT6 => ?_)
  refine stR hT6 hlt 0xb278 (.bl 0xe9c#64) 0x100d114#64 30#5 (fun _ => 0x100c27c#64) rfl
    (fun b => by rw [x_bl, (hT6 b).pc]; rfl) (fun T7 hT7 => ?_)
  exact hO T7 (fun b => ⟨_, hT7 b, v b, (hv b).2,
    fun j n0 n1 n2 n3 n4 n5 n30 => by simp [upd, n0, n1, n2, n3, n4, n5, n30],
    by simp [upd], by simp [upd], by simp [upd], by simp [upd], by simp [upd], by simp [upd], by simp [upd]⟩)

theorem hlt_of {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := by
  obtain ⟨c, _⟩ := H
  intro b; rw [c.sp b, c.aBn]; have := c.sp96; omega

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC25
/-!
# q812 `alloc_slot` (Brief T, integration): `AllocSlot_GM6` for any stop, `GSK`, v4 `PM`

Copies in namespace `Q812AS.VM` of `GrpMMem`, `GrpMRet`, `uRegs`, `grpM_gen`, `rat_mono` (the declarations of `AllocSlot_GM6` that depend on the stop
predicate, `NI`, `GS` or alloc_meta's result): stop `Q : VK.QT` for `QS env`, `GSK` for `GS`, `V4.PM` for
`PM`, `VK.NestCont`/`VK.GrpMap`. Generated by tools/ic/gen_vm.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM

open Q812L2
open Q812C (TR upd)

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

/-- `x21`–`x24` after `__malloc_alloc_meta` returns: the call's callee-saved values (`GRM`). -/
theorem uRegs {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) (b : Bool) :
    (U b).regs.read 21#5 = BitVec.ofNat 64 p.sc ∧ (U b).regs.read 22#5 = 0x1011000#64 ∧
      (U b).regs.read 23#5 = BitVec.ofNat 64 p.sc ∧
      (U b).regs.read 24#5 = BitVec.ofNat 64 (sizeClassUnits p.sc * 16) := by
  obtain ⟨c, HW, M, T, G, hT, hN, P, -⟩ := H
  obtain ⟨wT, hwT⟩ := hT b
  have habi : Arm64Ct.AbiReturn (T b) (U b) := (P.post b).2.2.1.1
  have hcs : ∀ (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 29 → (U b).regs.read j = wT j :=
    fun j a1 a2 => by rw [habi.2.2.2.1 j a1 a2, hwT.1.regs]
  obtain ⟨-, g21, g22, g23, g24, -⟩ := hwT.2
  exact ⟨by rw [hcs 21#5 (by decide) (by decide), g21], by rw [hcs 22#5 (by decide) (by decide), g22],
    by rw [hcs 23#5 (by decide) (by decide), g23], by rw [hcs 24#5 (by decide) (by decide), g24]⟩

/-- Weakening the register predicate of an `RAt`. -/
theorem rat_mono {p : MArgs} {s U : Bool → State} {pc : BitVec 64} {m : Bool → Memory}
    {R R' : Bool → (BitVec 5 → BitVec 64) → Prop} (h : ∀ b v, R b v → R' b v)
    (hO : RAt k env Q p s U pc m R') : RAt k env Q p s U pc m R :=
  fun V hV => hO V (fun b => by obtain ⟨v, h1, h2⟩ := hV b; exact ⟨v, h1, h b v h2⟩)

end

end Q812AS.VM
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC31
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped group's length bounds

Every `(cnt, len)` of `GLen` has `len` a positive multiple of `4096` of at most `1081344` bytes (264
pages): the group size `size · cnt` is at most `0xfffff` for every class and usage (`gA_le`: small
classes by the table, medium ones by the halving loops), the reduced counts are at most `5`, and a
trimmed group is `round_up(req + 20, 4096)` with `req + 4 ≤ stride`. `glen_len`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

namespace Q812AS

theorem hvU_eq (u : Nat) : ∀ n c, ∃ i, i ≤ n ∧ hvU u n c = c / 2 ^ i := by
  intro n
  induction n with
  | zero => intro c; exact ⟨0, Nat.le_refl _, by simp [hvU]⟩
  | succ n ih =>
    intro c
    show ∃ i, i ≤ n + 1 ∧ (if c % 2 = 0 ∧ u < 4 * c then hvU u n (c / 2) else c) = c / 2 ^ i
    split
    · obtain ⟨i, hi, e⟩ := ih (c / 2)
      refine ⟨i + 1, by omega, ?_⟩
      rw [e, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · exact ⟨0, by omega, by simp⟩

theorem cM_tab : ∀ sc, sc < 48 → ∀ i, i ≤ 6 →
    sizeClassUnits sc * 16 * hvS (sizeClassUnits sc * 16) 6 (mT sc / 2 ^ i) ≤ 0xfffff := by
  decide +kernel

theorem cS_tab : ∀ sc, sc ≤ 8 → ∀ i, i < 3 → sizeClassUnits sc * 16 * sT sc i ≤ 0xfffff := by
  decide +kernel

theorem cntOf_size (sc u : Nat) (hsc : sc < 48) : sizeClassUnits sc * 16 * cntOf sc u ≤ 0xfffff := by
  unfold cntOf
  split
  · rename_i h8
    unfold cS
    split
    · exact cS_tab sc h8 0 (by decide)
    split
    · exact cS_tab sc h8 1 (by decide)
    · exact cS_tab sc h8 2 (by decide)
  · unfold cM
    obtain ⟨i, hi, e⟩ := hvU_eq u 6 (mT sc)
    rw [e]; exact cM_tab sc hsc i hi

theorem gA_le (sc u : Nat) (hsc : sc < 48) : sizeClassUnits sc * 16 * c2 sc u ≤ 0xfffff := by
  unfold c2
  split
  · rename_i h; omega
  · exact cntOf_size sc u hsc

theorem rnd_toNat (a : Nat) (ha : a ≤ 0xfffff) :
    (rnd (BitVec.ofNat 64 a)).toNat = (a + 16 + 4095) / 4096 * 4096 := by
  unfold rnd
  have h1 : (0xfffffffffffffff0#64 - BitVec.ofNat 64 a).toNat = 2 ^ 64 - 16 - a := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp; omega
  have h2 : ((0xfffffffffffffff0#64 - BitVec.ofNat 64 a) &&& 4095#64).toNat = (2 ^ 64 - 16 - a) % 4096 := by
    rw [BitVec.toNat_and, h1, show (4095#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, h2, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [show (16#64 : BitVec 64).toNat = 16 from rfl]
  omega

theorem rrq_toNat (r : Nat) (hr : r ≤ 0xfffff) :
    (rrq r).toNat = (r + 20 + 4095) / 4096 * 4096 := by
  unfold rrq
  have h1 : (0xffffffffffffffec#64 - BitVec.ofNat 64 r).toNat = 2 ^ 64 - 20 - r := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp; omega
  have h2 : ((0xffffffffffffffec#64 - BitVec.ofNat 64 r) &&& 4095#64).toNat = (2 ^ 64 - 20 - r) % 4096 := by
    rw [BitVec.toNat_and, h1, show (4095#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, h2, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [show (20#64 : BitVec 64).toNat = 20 from rfl]
  omega

theorem lenOk_rnd (a : Nat) (ha : a ≤ 0xfffff) : LenOk (rnd (BitVec.ofNat 64 a)) := by
  unfold LenOk; rw [rnd_toNat a ha]; omega

theorem lenOk_rrq (r : Nat) (hr : r ≤ 131072) : LenOk (rrq r) := by
  unfold LenOk; rw [rrq_toNat r (by omega)]; omega

theorem gAv_eq (p : MArgs) (X : MallocngState) (hsc : p.sc < 48) :
    gAv p X = BitVec.ofNat 64 (sizeClassUnits p.sc * 16 * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) := by
  unfold gAv
  apply BitVec.eq_of_toNat_eq
  have := gA_le p.sc (X.usageByClass.getD p.sc 0#64).toNat hsc
  have hu := Q812C.units_le p.sc hsc
  have hc := c2_le p.sc (X.usageByClass.getD p.sc 0#64).toNat hsc
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := sizeClassUnits p.sc * 16) (by omega),
    Nat.mod_eq_of_lt (a := c2 p.sc _) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem lenOk_gAv (p : MArgs) (X : MallocngState) (hsc : p.sc < 48) : LenOk (rnd (gAv p X)) := by
  rw [gAv_eq p X hsc]; exact lenOk_rnd _ (gA_le _ _ hsc)

theorem lenOk_n (sc n : Nat) (hsc : sc < 48) (hn : n ≤ 5) :
    LenOk (rnd (BitVec.ofNat 64 (sizeClassUnits sc * 16) * BitVec.ofNat 64 n)) := by
  have hu := Q812C.units_le sc hsc
  have e : BitVec.ofNat 64 (sizeClassUnits sc * 16) * BitVec.ofNat 64 n =
      BitVec.ofNat 64 (sizeClassUnits sc * 16 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := sizeClassUnits sc * 16) (by omega), Nat.mod_eq_of_lt (a := n) (by omega)]
  rw [e]
  exact lenOk_rnd _ (by have := Nat.mul_le_mul (Nat.mul_le_mul_right 16 hu.2) hn; omega)

theorem lenOk_trim {rr y26 x2 n26 n20 : BitVec 64} {u16 cnt : Nat} (hr : LenOk rr) (hy : LenOk y26)
    (h : TrimRes rr y26 x2 u16 cnt n26 n20) : LenOk n26 := by
  rcases h with ⟨-, e, -⟩ | ⟨-, -, e, -⟩ | ⟨-, -, -, e, -⟩ | ⟨-, -, -, e, -⟩ <;> rw [e] <;> assumption

theorem glen_len {p : MArgs} {X : MallocngState} {c : Nat} {len : BitVec 64} (hsc : p.sc < 48)
    (hreq : p.req + 4 ≤ sizeClassStride p.sc) (h : GLen p X c len) : LenOk len := by
  have hu := Q812C.units_le p.sc hsc
  have hrq : LenOk (rrq p.req) := lenOk_rrq _ (by unfold sizeClassStride at hreq; simp [UNIT] at hreq; omega)
  rcases h with ⟨-, -, -, e⟩ | ⟨-, -, -, ht⟩ | ⟨-, -, -, ht⟩ | ⟨n, hn, -, ht | ht⟩
  · rw [e]; exact lenOk_gAv p X hsc
  · exact lenOk_trim hrq (lenOk_gAv p X hsc) ht
  · exact lenOk_trim hrq (lenOk_gAv p X hsc) ht
  · exact lenOk_trim hrq (lenOk_n p.sc n hsc (newCnt_le _ _ _ hn)) ht.2
  · exact lenOk_trim hrq (lenOk_n p.sc n hsc (newCnt_le _ _ _ hn)) ht.2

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

theorem allPerm_congr {m m' : Memory} (h : ∀ a, m.perm a = m'.perm a) (q : Option Perm → Bool) :
    ∀ n a, m.allPerm q a n = m'.allPerm q a n
  | 0, a => by simp [Mem.allPerm]
  | n + 1, a => by simp only [Mem.allPerm, h a, allPerm_congr h q n]

theorem vma_congr {m m' : Memory} (h : ∀ a, m.perm a = m'.perm a) {base : BitVec 64} {n : Nat}
    (hv : ValidMmapAddr m base n) : ValidMmapAddr m' base n := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hv
  refine ⟨a1, a2, a3, a4, a5, ?_⟩
  unfold Mem.canMap at *
  rw [← allPerm_congr h]; exact a6

theorem pau_id {n : Nat} (h : n % 4096 = 0) : pageAlignUp n = n := by
  unfold pageAlignUp PAGE_SIZE; omega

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

theorem zz_isRw (m : Memory) (A a : BitVec 64) (h : IsRw m a) : ∀ n, IsRw (zz m A n) a
  | 0 => h
  | n + 1 => Q772.isRw_write8 _ _ _ _ (zz_isRw m A a h n)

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

theorem isRw_mSqW {U : Bool → State} {X : MallocngState} {sc : Nat} {b : Bool} {a : BitVec 64}
    (h : IsRw (U b).mem a) : IsRw (mSqW U X sc b) a := by
  have q := bMem_rw (U b).mem X sc a 1 (fun i hi => by
    have : i = 0 := by omega
    subst this; simpa using h) 0 (by decide)
  unfold mSqW mW; simp only [Mem.writeSized]
  exact Q772.isRw_write8 _ _ _ _ (zz_isRw _ _ _ (by simpa using q) 32)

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

/-- The bytes `[a, a + n)` below `unmap_seq` (`ctx + 0x350`) miss the three stores. -/
theorem ctx_loW {a : BitVec 64} {n sc : Nat} (hsc : sc < 48) (ha : a.toNat + n ≤ 16847384 + 0x350)
    (ha2 : a.toNat + n < 2 ^ 64) :
    (sc ≤ 38 → ∀ i, i < n → a + BitVec.ofNat 64 i ≠ bAddr sc) ∧
      (∀ i, i < n → a + BitVec.ofNat 64 i ≠ seqAddr) ∧
      (∀ i, i < n → ∀ j, j < 32 → a + BitVec.ofNat 64 i ≠ uqA + BitVec.ofNat 64 j) := by
  obtain ⟨d1, d2⟩ := ctx_lo (a := a) (n := n) hsc (by omega) ha2
  refine ⟨d1, d2, fun i hi j hj => ne_tn ?_⟩
  rw [uqA_add, toNat_addc _ _ (by omega), toNat_addc _ _ (by rw [tCtx]; omega), tCtx]; omega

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

theorem uA_keepW {U : Bool → State} (X : MallocngState) (sc : Nat) (hs : sc ≤ 31) (val : BitVec 64)
    {b : Bool} (h : U64At (U b).mem (uA sc) val) : U64At (mSqW U X sc b) (uA sc) val := by
  have l8 : (leBytes64 val).length = 8 := by simp [leBytes64, leBytes32, leBytes16]
  have tU : (uA sc).toNat = 16847384 + (0x1d0 + 8 * (sc + 1)) := by
    unfold uA; rw [toNat_addc _ _ (by rw [tCtx]; omega), tCtx]
  obtain ⟨d1, d2, d3⟩ := ctx_loW (a := uA sc) (n := 8) (sc := sc) (by omega) (by rw [tU]; omega) (by rw [tU]; omega)
  exact mSqW_keep h (fun h38 i hi => d1 h38 i (by omega)) (fun i hi => d2 i (by omega))
    (fun i hi j hj => d3 i (by omega) j hj)

end Q812AS.VM.VW
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC42
/-!
# q812 `alloc_slot` (Brief T, integration): the mapped chain with `x31` tracked (3)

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
open Q812CI (zz zz_wrote sBc sSt hgOf)
open Q812CF4 (sLd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}


theorem krb_pb {u : State} {X : MallocngState} {sc c : Nat} {v : BitVec 5 → BitVec 64}
    (h : KRB u X sc c v) : PB u c v := by
  obtain ⟨h19, -, -, h20, -, -, -, -, -, -, hj⟩ := h
  exact ⟨⟨h19, hj 21#5 (by decide) (by decide) (by decide), hj 22#5 (by decide) (by decide) (by decide),
    hj 23#5 (by decide) (by decide) (by decide), hj 24#5 (by decide) (by decide) (by decide)⟩, h20⟩


theorem krb_31 {u : State} {X : MallocngState} {sc c : Nat} {v : BitVec 5 → BitVec 64}
    (h : KRB u X sc c v) : v 31#5 = u.regs.read 31#5 :=
  h.2.2.2.2.2.2.2.2.2.2 31#5 (by decide) (by decide) (by decide)

theorem rf1_31 {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    (hR : ∀ u X sc c v, R u X sc c v → v 31#5 = u.regs.read 31#5) {u : State} {X : MallocngState} {sc c : Nat}
    {v : BitVec 5 → BitVec 64} (h : RF1 R u X sc c v) : v 31#5 = u.regs.read 31#5 := by
  obtain ⟨v0, h0, hj⟩ := h
  rw [hj _ (by decide)]; exact hR _ _ _ _ _ h0

theorem k230_31 {R0 : (BitVec 5 → BitVec 64) → Prop} {u : State} (hR : ∀ v, R0 v → v 31#5 = u.regs.read 31#5)
    {a : BitVec 64} {v : BitVec 5 → BitVec 64} (h : K230 R0 a v) : v 31#5 = u.regs.read 31#5 := by
  obtain ⟨v0, h0, hj, -⟩ := h
  rw [hj _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hR _ h0

theorem kt_31 {R0 : (BitVec 5 → BitVec 64) → Prop} {u : State} (hR : ∀ v, R0 v → v 31#5 = u.regs.read 31#5)
    {rr n26 n20 : BitVec 64} {v : BitVec 5 → BitVec 64} (h : KT R0 rr n26 n20 v) : v 31#5 = u.regs.read 31#5 := by
  obtain ⟨v0, h0, hj, -⟩ := h
  rw [hj _ (by decide) (by decide) (by decide) (by decide)]; exact hR _ h0

theorem k408_31 {R0 : (BitVec 5 → BitVec 64) → Prop} {u : State} (hR : ∀ v, R0 v → v 31#5 = u.regs.read 31#5)
    {a : BitVec 64} {v : BitVec 5 → BitVec 64} (h : K408 R0 a v) : v 31#5 = u.regs.read 31#5 := by
  obtain ⟨v0, h0, hj, -⟩ := h
  rw [hj _ (by decide) (by decide) (by decide)]; exact hR _ h0

theorem mmr_mmg {R0 : (BitVec 5 → BitVec 64) → Prop} {u : State} {c : Nat} {len : BitVec 64}
    (hR : ∀ v, R0 v → BG u v ∧ v 20#5 = BitVec.ofNat 64 c ∧ v 26#5 = len)
    (h31 : ∀ v, R0 v → v 31#5 = u.regs.read 31#5) {v : BitVec 5 → BitVec 64} (h : MmR R0 len v) : MmG u c len v := by
  obtain ⟨v0, h0, hj, a0, a1, a2, a3, a4, a5, a30⟩ := h
  obtain ⟨⟨b19, b21, b22, b23, b24⟩, b20, b26⟩ := hR _ h0
  have k : ∀ j : BitVec 5, 6 ≤ j.toNat → j ≠ 30#5 → v j = v0 j := fun j hj6 h30 =>
    hj j (fun e => by subst e; simp at hj6) (fun e => by subst e; simp at hj6)
      (fun e => by subst e; simp at hj6) (fun e => by subst e; simp at hj6)
      (fun e => by subst e; simp at hj6) (fun e => by subst e; simp at hj6) h30
  exact ⟨a0, a1, a2, a3, a4, a5, a30,
    by rw [k 19#5 (by decide) (by decide), b19], by rw [k 20#5 (by decide) (by decide), b20],
    by rw [k 21#5 (by decide) (by decide), b21], by rw [k 22#5 (by decide) (by decide), b22],
    by rw [k 23#5 (by decide) (by decide), b23], by rw [k 24#5 (by decide) (by decide), b24],
    by rw [k 26#5 (by decide) (by decide), b26],
    by rw [k 31#5 (by decide) (by decide), h31 _ h0]⟩


end

end Q812AS.VM.VX
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC45
/-!
# q812 `alloc_slot` (Brief T, integration): the `x31` chain after the `seq` wrap (1)

Replay in namespace `Q812AS.VM.VX.W` of the `x31` chain (`Q812AS.VM.VX`) for the wrap: memory `mSqW`
(`mW (bMem ..)`) for `mSq`, registers `VX.KRW` for `KRS`, `X.seq = 0xff`. Generated by tools/ic/gen_vxw.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.W

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz zz_wrote sBc sSt hgOf)
open Q812CF4 (sLd)
open Q812AS.VM.VW (mSqW mSqW_perm mSqW_vm mSqW_keep isRw_mSqW ctx_loW off_ctxW uA_keepW)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem krw_pb {u : State} {X : MallocngState} {sc c : Nat} {v : BitVec 5 → BitVec 64}
    (h : KRW u X sc c v) : PB u c v := by
  obtain ⟨⟨v0, h0, hj⟩, -, -⟩ := h
  exact pb_keep (krb_pb h0) (hj _ (by decide) (by decide)) (hj _ (by decide) (by decide))
    (hj _ (by decide) (by decide)) (hj _ (by decide) (by decide)) (hj _ (by decide) (by decide))
    (hj _ (by decide) (by decide))

theorem krw_31 {u : State} {X : MallocngState} {sc c : Nat} {v : BitVec 5 → BitVec 64}
    (h : KRW u X sc c v) : v 31#5 = u.regs.read 31#5 := by
  obtain ⟨⟨v0, h0, hj⟩, -, -⟩ := h
  rw [hj _ (by decide) (by decide)]; exact krb_31 h0



theorem grpMS_of (hA : GrpMA k env NI Q) (hR : GrpMR k env NI Q) (hC : GrpMC k env NI Q) : GrpMS k env NI Q := by
  intro p s X w U H hff V hV
  obtain ⟨c, HW, M, T, G, hT, hN, P, hside⟩ := H
  have hsc := c.sc48
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  generalize hcc : c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat = cc at hv
  have r21 : ∀ b, v b 21#5 = BitVec.ofNat 64 p.sc := fun b => by
    obtain ⟨⟨v0, K, e⟩, _, _⟩ := (hv b).2
    obtain ⟨wT, hwT⟩ := hT b
    rw [e 21#5 (by decide) (by decide), K.2.2.2.2.2.2.2.2.2.2 21#5 (by decide) (by decide) (by decide),
      (P.post b).2.2.1.1.2.2.2.1 21#5 (by decide) (by decide), hwT.1.regs]
    exact hwT.2.2.1
  have r7 : ∀ b, v b 7#5 = (if isBnc X p.sc then 0#64 else 1#64) := fun b => by
    obtain ⟨⟨v0, K, e⟩, _, _⟩ := (hv b).2
    rw [e 7#5 (by decide) (by decide)]; exact K.2.2.2.2.2.2.2.2.2.1
  have r2 : ∀ b, v b 2#5 = X.usageByClass.getD p.sc 0#64 := fun b => by
    obtain ⟨⟨v0, K, e⟩, _, _⟩ := (hv b).2
    rw [e 2#5 (by decide) (by decide)]; exact K.2.1
  have r6 : ∀ b, v b 6#5 = BitVec.ofNat 64 (4 * cc) := fun b => by
    obtain ⟨⟨v0, K, e⟩, _, _⟩ := (hv b).2
    rw [e 6#5 (by decide) (by decide)]; exact K.2.2.2.2.2.2.1
  have fin : ∀ (Y : BitVec 64) (Cd : MArgs → MallocngState → Prop), GrpMSAt k env NI Q Y Cd → Cd p X →
      ∀ (S : Bool → State) (ps : Bool → Option PState),
      (∀ b, SV (U b) (S b) Y (aB (s false).sp)
        (mSqW U X p.sc b)
        (upd (v b) 1#5 (leV p.sc)) (ps b) (U b).os) → TR k s S (Q p s) := by
    intro Y Cd hY hc S ps hS
    refine hY p s X w U ⟨c, HW, M, T, G, hT, hN, P, hside⟩ hff hc S (fun b => ⟨_, (hS b).weak, ?_⟩)
    rw [hcc]
    exact ⟨v b, (hv b).2, fun j n1 => by simp [upd, n1], by simp [upd]⟩
  -- cmp w21, #0x1f
  refine stF (fun b => (hv b).1) hlt 0xb214 (.addSubImm .W32 .SUBS .xzr (.gpr 21#5) 0x01f#12 false)
    0x100c218#64 (fun _ => fsub32 (BitVec.ofNat 64 p.sc) 31#64) rfl
    (fun b => by simp [((hv b).1).regs, ((hv b).1).pc, fsub32, r21 b]) (fun T1 hT1 => ?_)
  -- cset w1, le
  refine stR hT1 hlt 0xb218 (.condSelect .W32 .CSINC (.gpr 1#5) .xzr .xzr .GT) 0x100c21c#64 1#5
    (fun _ => leV p.sc) rfl
    (fun b => by
      have hc : ConditionHolds .GT (T1 b).pstate = decide (31 < p.sc) := by
        rw [(hT1 b).fl _ rfl, cls_gt p.sc hsc]
      rw [x_cset _ 1#5 .GT rfl, hc, (hT1 b).pc]; rfl) (fun T2 hT2 => ?_)
  -- bics wzr, w1, w21
  refine stF hT2 hlt 0xb21c (.logicalShift .W32 .BICS .xzr (.gpr 1#5) (.gpr 21#5) .LSL 0) 0x100c220#64
    (fun _ => bF (leV p.sc) p.sc) rfl
    (fun b => by simp [(hT2 b).regs, (hT2 b).pc, upd, r21 b, bF]) (fun T3 hT3 => ?_)
  by_cases hA' : p.sc ≤ 31 ∧ p.sc % 2 = 0
  · refine sBc hT3 hlt 0xb220 .NE 0x15c#64 0x100c37c#64 rfl
      (by rw [bics_ne p.sc hsc, decide_eq_true hA']; rfl) (fun T4 hT4 => ?_)
    exact fin _ _ hA hA' T4 _ hT4
  refine sBc hT3 hlt 0xb220 .NE 0x15c#64 0x100c224#64 rfl
    (by rw [bics_ne p.sc hsc, decide_eq_false hA']; rfl) (fun T4 hT4 => ?_)
  -- cmp w7, #0
  refine stF (fun b => (hT4 b).weak) hlt 0xb224 (.addSubImm .W32 .SUBS .xzr (.gpr 7#5) 0x000#12 false)
    0x100c228#64 (fun _ => fsub32 (if isBnc X p.sc = true then 0#64 else 1#64) 0#64) rfl
    (fun b => by simp [(hT4 b).regs, (hT4 b).pc, fsub32, upd, r7 b]) (fun T5 hT5 => ?_)
  -- ccmp x2, x6, #2, ne
  refine stF hT5 hlt 0xb228 (.condCompareReg .W64 true (.gpr 2#5) (.gpr 6#5) 0x2#4 .NE) 0x100c22c#64
    (fun _ => if isBnc X p.sc = true then PState.ofBits4 2#4 else
      fsub64 (X.usageByClass.getD p.sc 0#64) (BitVec.ofNat 64 (4 * cc))) rfl
    (fun b => by
      have hz : (T5 b).pstate.z = isBnc X p.sc := by rw [(hT5 b).fl _ rfl, z_b]
      cases hb : isBnc X p.sc <;>
        simp [(hT5 b).regs, (hT5 b).pc, hz, hb, upd, r2 b, r6 b, fsub64]) (fun T6 hT6 => ?_)
  by_cases hR' : redC p X
  · refine sBc hT6 hlt 0xb22c .CC 0x168#64 0x100c394#64 rfl
      (by
        have h2 := hR'.2; rw [hcc] at h2
        rw [hR'.1, if_neg Bool.false_ne_true, c_cc64, decide_eq_true h2]; rfl) (fun T7 hT7 => ?_)
    exact fin _ _ hR ⟨hA', hR'⟩ T7 _ hT7
  refine sBc hT6 hlt 0xb22c .CC 0x168#64 0x100c230#64 rfl
    (by
      by_cases hb : isBnc X p.sc = true
      · rw [if_pos hb, cc_b4]; rfl
      · have h2 : ¬ (X.usageByClass.getD p.sc 0#64).toNat < (BitVec.ofNat 64 (4 * cc)).toNat := by
          intro h; rw [← hcc] at h; exact hR' ⟨by simpa using hb, h⟩
        rw [if_neg hb, c_cc64, decide_eq_false h2]; rfl) (fun T7 hT7 => ?_)
  exact fin _ _ hC ⟨hA', hR'⟩ T7 _ hT7



theorem grpMA_of (hJ : GrpMAJ k env NI Q) : GrpMA k env NI Q := by
  intro p s X w U H hff hA V hV
  have H' := H
  obtain ⟨c, HW, M, T, G, hT, hN, P, hside⟩ := H
  have hsc := c.sc48
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  generalize hcc : c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat = cc at hv
  have r21 : ∀ b, v b 21#5 = BitVec.ofNat 64 p.sc := fun b => by
    obtain ⟨v0, ⟨⟨v00, K, e0⟩, _, _⟩, e, _⟩ := (hv b).2
    obtain ⟨wT, hwT⟩ := hT b
    rw [e 21#5 (by decide), e0 21#5 (by decide) (by decide),
      K.2.2.2.2.2.2.2.2.2.2 21#5 (by decide) (by decide) (by decide),
      (P.post b).2.2.1.1.2.2.2.1 21#5 (by decide) (by decide), hwT.1.regs]
    exact hwT.2.2.1
  have r22 : ∀ b, v b 22#5 = 0x1011000#64 := fun b => by
    obtain ⟨v0, ⟨⟨v00, K, e0⟩, _, _⟩, e, _⟩ := (hv b).2
    obtain ⟨wT, hwT⟩ := hT b
    rw [e 22#5 (by decide), e0 22#5 (by decide) (by decide),
      K.2.2.2.2.2.2.2.2.2.2 22#5 (by decide) (by decide) (by decide),
      (P.post b).2.2.1.1.2.2.2.1 22#5 (by decide) (by decide), hwT.1.regs]
    exact hwT.2.2.2.1
  have r2 : ∀ b, v b 2#5 = X.usageByClass.getD p.sc 0#64 := fun b => by
    obtain ⟨v0, ⟨⟨v00, K, e0⟩, _, _⟩, e, _⟩ := (hv b).2
    rw [e 2#5 (by decide), e0 2#5 (by decide) (by decide)]; exact K.2.1
  have hctx : ∀ b, CtxRep (U b).mem w.st := fun b => ((P.post b).2.2.2.2.2.1).1.1
  have hsame := (P.post false).2.2.2.2.2.2.2.2.1
  have hU : ∀ b, U64At (mSqW U X p.sc b)
      (uA p.sc) (uN X p.sc) := fun b => by
    have := (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.1 (p.sc + 1) (by omega)
    rw [hsame.2.2.1] at this
    exact uA_keepW X p.sc hA.1 _ this
  have hR := fun b => Q812C.u64_read (hU b)
  -- add w1, w21, #1
  refine stR (fun b => (hv b).1) hlt 0xb37c (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 21#5) 0x001#12 false)
    0x100c380#64 1#5 (fun _ => BitVec.ofNat 64 (p.sc + 1)) rfl
    (fun b => by
      rw [Q812Re.t_add32n _ 1#5 21#5 _ p.sc 1 (by rw [((hv b).1).regs]; exact r21 b) (by omega) rfl rfl rfl,
        ((hv b).1).pc]; rfl) (fun T1 hT1 => ?_)
  -- add x3, x22, #0x218
  refine stR hT1 hlt 0xb380 (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 22#5) 0x218#12 false)
    0x100c384#64 3#5 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT1 b).regs, (hT1 b).pc]; simp [upd, r22 b]) (fun T2 hT2 => ?_)
  -- add x1, x3, w1, sxtw #3
  refine stR hT2 hlt 0xb384 (.addSubExt .W64 .ADD (.gpr 1#5) (.gpr 3#5) (.gpr 1#5) .SXTW 3) 0x100c388#64 1#5
    (fun _ => 0x1011218#64 + BitVec.ofNat 64 (p.sc + 1) <<< 3) rfl
    (fun b => by
      simp [(hT2 b).regs, (hT2 b).pc, Q812W2.addWC_add, upd]
      rw [se32 _ (by omega)]) (fun T3 hT3 => ?_)
  -- ldr x1, [x1, #0x1d0]
  refine sLd hT3 hlt 0xb388 .W64 .X64 1#5 (.Offset (.gpr 1#5) 0x1d0#64) (uA p.sc) (fun _ => uN X p.sc) rfl
    (fun b => by
      simp [(hT3 b).regs, upd, uA, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hR b).2) (fun b => by simp [(hR b).1]) (fun T4 hT4 => ?_)
  -- add x2, x2, x1
  refine stR hT4 hlt 0xb38c (.addSubShift .W64 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 1#5) .LSL 0) 0x100c390#64 2#5
    (fun _ => X.usageByClass.getD p.sc 0#64 + uN X p.sc) rfl
    (fun b => by simp [(hT4 b).regs, (hT4 b).pc, Q812W2.addWC_add, upd, r2 b]) (fun T5 hT5 => ?_)
  -- b 0x100c224
  refine stJ hT5 hlt 0xb390 (.b 0xfffffffffffffe94#64) 0x100c224#64 rfl
    (fun b => by rw [Q812NF.k_x_b, (hT5 b).pc]; rfl) (fun T6 hT6 => ?_)
  refine hJ p s X w U H' hff hA T6 (fun b => ⟨_, hT6 b, ?_⟩)
  rw [hcc]
  exact ⟨v b, (hv b).2, fun j n1 n2 n3 => by simp [upd, n1, n2, n3], by simp [upd], by simp [upd],
    by simp [upd]⟩



theorem grpMAJ_of (hR : GrpMAR k env NI Q) (hC : GrpMAC k env NI Q) : GrpMAJ k env NI Q := by
  intro p s X w U H hff hA V hV
  have H' := H
  obtain ⟨c, HW, M, T, G, hT, hN, P, hside⟩ := H
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  generalize hcc : c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat = cc at hv
  have r7 : ∀ b, v b 7#5 = (if isBnc X p.sc then 0#64 else 1#64) := fun b => by
    obtain ⟨v0, ⟨v1, ⟨⟨v00, K, e0⟩, _, _⟩, e1, _⟩, e, _⟩ := (hv b).2
    rw [e 7#5 (by decide) (by decide) (by decide), e1 7#5 (by decide), e0 7#5 (by decide) (by decide)]
    exact K.2.2.2.2.2.2.2.2.2.1
  have r6 : ∀ b, v b 6#5 = BitVec.ofNat 64 (4 * cc) := fun b => by
    obtain ⟨v0, ⟨v1, ⟨⟨v00, K, e0⟩, _, _⟩, e1, _⟩, e, _⟩ := (hv b).2
    rw [e 6#5 (by decide) (by decide) (by decide), e1 6#5 (by decide), e0 6#5 (by decide) (by decide)]
    exact K.2.2.2.2.2.2.1
  have r2 : ∀ b, v b 2#5 = X.usageByClass.getD p.sc 0#64 + uN X p.sc := fun b => by obtain ⟨_, _, _, _, h2, _⟩ := (hv b).2; exact h2
  have fin : ∀ (Y : BitVec 64) (Cd : MArgs → MallocngState → Prop), GrpMAAt k env NI Q Y Cd → Cd p X →
      ∀ (S : Bool → State) (ps : Bool → Option PState),
      (∀ b, SV (U b) (S b) Y (aB (s false).sp)
        (mSqW U X p.sc b)
        (v b) (ps b) (U b).os) → TR k s S (Q p s) := by
    intro Y Cd hY hc S ps hS
    refine hY p s X w U H' hff hA hc S (fun b => ⟨_, (hS b).weak, ?_⟩)
    rw [hcc]; exact (hv b).2
  -- cmp w7, #0
  refine stF (fun b => (hv b).1) hlt 0xb224 (.addSubImm .W32 .SUBS .xzr (.gpr 7#5) 0x000#12 false)
    0x100c228#64 (fun _ => fsub32 (if isBnc X p.sc = true then 0#64 else 1#64) 0#64) rfl
    (fun b => by simp [((hv b).1).regs, ((hv b).1).pc, fsub32, r7 b]) (fun T5 hT5 => ?_)
  -- ccmp x2, x6, #2, ne
  refine stF hT5 hlt 0xb228 (.condCompareReg .W64 true (.gpr 2#5) (.gpr 6#5) 0x2#4 .NE) 0x100c22c#64
    (fun _ => if isBnc X p.sc = true then PState.ofBits4 2#4 else
      fsub64 (X.usageByClass.getD p.sc 0#64 + uN X p.sc) (BitVec.ofNat 64 (4 * cc))) rfl
    (fun b => by
      have hz : (T5 b).pstate.z = isBnc X p.sc := by rw [(hT5 b).fl _ rfl, z_b]
      cases hb : isBnc X p.sc <;>
        simp [(hT5 b).regs, (hT5 b).pc, hz, hb, r2 b, r6 b, fsub64]) (fun T6 hT6 => ?_)
  by_cases hR' : redC2 p X
  · refine sBc hT6 hlt 0xb22c .CC 0x168#64 0x100c394#64 rfl
      (by
        have h2 := hR'.2; rw [hcc] at h2
        rw [hR'.1, if_neg Bool.false_ne_true, c_cc64, decide_eq_true h2]; rfl) (fun T7 hT7 => ?_)
    exact fin _ _ hR hR' T7 _ hT7
  refine sBc hT6 hlt 0xb22c .CC 0x168#64 0x100c230#64 rfl
    (by
      by_cases hb : isBnc X p.sc = true
      · rw [if_pos hb, cc_b4]; rfl
      · have h2 : ¬ (X.usageByClass.getD p.sc 0#64 + uN X p.sc).toNat < (BitVec.ofNat 64 (4 * cc)).toNat := by
          intro h; rw [← hcc] at h; exact hR' ⟨by simpa using hb, h⟩
        rw [if_neg hb, c_cc64, decide_eq_false h2]; rfl) (fun T7 hT7 => ?_)
  exact fin _ _ hC hR' T7 _ hT7



end

end Q812AS.VM.VX.W
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC46
/-!
# q812 `alloc_slot` (Brief T, integration): the `x31` chain after the `seq` wrap (2)

Replay in namespace `Q812AS.VM.VX.W` of the `x31` chain (`Q812AS.VM.VX`) for the wrap: memory `mSqW`
(`mW (bMem ..)`) for `mSq`, registers `VX.KRW` for `KRS`, `X.seq = 0xff`. Generated by tools/ic/gen_vxw.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.W

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz zz_wrote sBc sSt hgOf)
open Q812CF4 (sLd)
open Q812AS.VM.VW (mSqW mSqW_perm mSqW_vm mSqW_keep isRw_mSqW ctx_loW off_ctxW uA_keepW)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem grpMR_of (h0 : GrpRedN k env NI Q cR KRT) (h3 : GrpRedS k env NI Q cR KRT) : GrpMR k env NI Q := by
  intro p s X w U H hff hC V hV
  have H' := H
  obtain ⟨c, HW, M, T, G, hT, hN, P, hside⟩ := H
  have hsc := c.sc48
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  refine red_of p s U (mSqW U X p.sc) (fun b v => KRT (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v)
    (gA X p.sc) (gA_lt X p.sc hsc) hsc hlt ?_ (h0 p s X w U H' hff hC) (h3 p s X w U H' hff hC) V hV
  intro b v hK
  obtain ⟨v0, ⟨⟨v00, K, e0⟩, _, _⟩, e, _⟩ := hK
  obtain ⟨wT, hwT⟩ := hT b
  refine ⟨?_, ?_, ?_⟩
  · rw [e 21#5 (by decide), e0 21#5 (by decide) (by decide),
      K.2.2.2.2.2.2.2.2.2.2 21#5 (by decide) (by decide) (by decide),
      (P.post b).2.2.1.1.2.2.2.1 21#5 (by decide) (by decide), hwT.1.regs]
    exact hwT.2.2.1
  · rw [e 0#5 (by decide), e0 0#5 (by decide) (by decide)]; exact K.2.2.2.2.2.1
  · rw [e 4#5 (by decide), e0 4#5 (by decide) (by decide)]; exact K.2.2.1



theorem grpMAR_of (h0 : GrpRedN k env NI Q cAR KRA) (h3 : GrpRedS k env NI Q cAR KRA) : GrpMAR k env NI Q := by
  intro p s X w U H hff hA hC V hV
  have H' := H
  obtain ⟨c, HW, M, T, G, hT, hN, P, hside⟩ := H
  have hsc := c.sc48
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  refine red_of p s U (mSqW U X p.sc) (fun b v => KRA (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v)
    (gA X p.sc) (gA_lt X p.sc hsc) hsc hlt ?_ (h0 p s X w U H' hff ⟨hA, hC⟩) (h3 p s X w U H' hff ⟨hA, hC⟩) V hV
  intro b v hK
  obtain ⟨v1, ⟨v0, ⟨⟨v00, K, e0⟩, _, _⟩, e, _⟩, e', _⟩ := hK
  obtain ⟨wT, hwT⟩ := hT b
  refine ⟨?_, ?_, ?_⟩
  · rw [e' 21#5 (by decide) (by decide) (by decide), e 21#5 (by decide), e0 21#5 (by decide) (by decide),
      K.2.2.2.2.2.2.2.2.2.2 21#5 (by decide) (by decide) (by decide),
      (P.post b).2.2.1.1.2.2.2.1 21#5 (by decide) (by decide), hwT.1.regs]
    exact hwT.2.2.1
  · rw [e' 0#5 (by decide) (by decide) (by decide), e 0#5 (by decide), e0 0#5 (by decide) (by decide)]
    exact K.2.2.2.2.2.1
  · rw [e' 4#5 (by decide) (by decide) (by decide), e 4#5 (by decide), e0 4#5 (by decide) (by decide)]
    exact K.2.2.1



theorem grpRedS_of {C : MArgs → MallocngState → Prop}
    {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    (hK : Keeps24 k env NI Q R) (hT : GrpT408 k env NI Q C R) : GrpRedS k env NI Q C R := by
  intro p s X w U H hff hC n hn
  have H' := H
  obtain ⟨c, HW, M, T, G, hT0, hN, P, hside⟩ := H
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  refine t3ec_of p s U (mSqW U X p.sc) _ (BitVec.ofNat 64 (sizeClassUnits p.sc * 16)) (BitVec.ofNat 64 n) hlt
    ?_ (hT p s X w U H' hff hC n hn)
  intro b v hv
  obtain ⟨v0, hR0, e, h0, h20⟩ := hv
  have k24 := hK p s X w U H' b v0 hR0
  exact ⟨by rw [e 24#5 (by decide) (by decide) (by decide)]; exact k24.1,
    by rw [e 4#5 (by decide) (by decide) (by decide)]; exact k24.2, h0⟩


theorem keeps24_KRT : Keeps24 k env NI Q KRT := by
  intro p s X w U H b v hK
  obtain ⟨c, HW, M, T, G, hT, hN, P, hside⟩ := H
  obtain ⟨v0, ⟨⟨v00, K, e0⟩, _, _⟩, e, _⟩ := hK
  obtain ⟨wT, hwT⟩ := hT b
  refine ⟨?_, ?_⟩
  · rw [e 24#5 (by decide), e0 24#5 (by decide) (by decide),
      K.2.2.2.2.2.2.2.2.2.2 24#5 (by decide) (by decide) (by decide),
      (P.post b).2.2.1.1.2.2.2.1 24#5 (by decide) (by decide), hwT.1.regs]
    exact hwT.2.2.2.2.2.1
  · rw [e 4#5 (by decide), e0 4#5 (by decide) (by decide)]; exact K.2.2.1



theorem keeps24_KRA : Keeps24 k env NI Q KRA := by
  intro p s X w U H b v hK
  obtain ⟨c, HW, M, T, G, hT, hN, P, hside⟩ := H
  obtain ⟨v1, ⟨v0, ⟨⟨v00, K, e0⟩, _, _⟩, e, _⟩, e', _⟩ := hK
  obtain ⟨wT, hwT⟩ := hT b
  refine ⟨?_, ?_⟩
  · rw [e' 24#5 (by decide) (by decide) (by decide), e 24#5 (by decide), e0 24#5 (by decide) (by decide),
      K.2.2.2.2.2.2.2.2.2.2 24#5 (by decide) (by decide) (by decide),
      (P.post b).2.2.1.1.2.2.2.1 24#5 (by decide) (by decide), hwT.1.regs]
    exact hwT.2.2.2.2.2.1
  · rw [e' 4#5 (by decide) (by decide) (by decide), e 4#5 (by decide), e0 4#5 (by decide) (by decide)]
    exact K.2.2.1



theorem e230_of {C : MArgs → MallocngState → Prop}
    {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    (hK : Keeps230 k env NI Q R) (hT : GrpX k env NI Q 0x100c408#64 C R trimC)
    (hM : GrpX k env NI Q 0x100c260#64 C R ntrimC) :
    ∀ p s X w U, GrpMH k env NI Q p s X w U → X.seq = 0xff#8 → C p X →
      RAt k env Q p s U 0x100c230#64 (mSqW U X p.sc)
        (fun b v => R (U b) X p.sc (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) v) := by
  intro p s X w U H hff hC
  have H' := H
  obtain ⟨c, HW, M, T, G, hT0, hN, P, hside⟩ := H
  have hsc := c.sc48
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hu := Q812C.units_le p.sc hsc
  exact t230_of p s U (mSqW U X p.sc) _ (sizeClassUnits p.sc * 16) _ (isBnc X p.sc) (by omega)
    (c2_le _ _ hsc) hlt (fun b v hv => hK p s X w U H' b v hv)
    (fun h => hT p s X w U H' hff hC h) (fun h => hM p s X w U H' hff hC h)


theorem keeps230_KRT : Keeps230 k env NI Q KRT := by
  intro p s X w U H b v hK
  obtain ⟨c, HW, M, T, G, hT, hN, P, hside⟩ := H
  obtain ⟨v0, ⟨⟨v00, K, e0⟩, _, _⟩, e, _⟩ := hK
  obtain ⟨wT, hwT⟩ := hT b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e 27#5 (by decide), e0 27#5 (by decide) (by decide),
      K.2.2.2.2.2.2.2.2.2.2 27#5 (by decide) (by decide) (by decide),
      (P.post b).2.2.1.1.2.2.2.1 27#5 (by decide) (by decide), hwT.1.regs]
    exact hwT.2.2.2.2.2.2.2.2.1
  · rw [e 20#5 (by decide), e0 20#5 (by decide) (by decide)]; exact K.2.2.2.1
  · rw [e 4#5 (by decide), e0 4#5 (by decide) (by decide)]; exact K.2.2.1
  · rw [e 5#5 (by decide), e0 5#5 (by decide) (by decide)]; exact K.2.2.2.2.2.2.2.2.1



theorem keeps230_KRA : Keeps230 k env NI Q KRA := by
  intro p s X w U H b v hK
  obtain ⟨v1, hK1, e', _⟩ := hK
  have := keeps230_KRT p s X w U H b v1 hK1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e' 27#5 (by decide) (by decide) (by decide)]; exact this.1
  · rw [e' 20#5 (by decide) (by decide) (by decide)]; exact this.2.1
  · rw [e' 4#5 (by decide) (by decide) (by decide)]; exact this.2.2.1
  · rw [e' 5#5 (by decide) (by decide) (by decide)]; exact this.2.2.2



theorem grpMC_of (hT : GrpX k env NI Q 0x100c408#64 cMC KRT trimC) (hM : GrpX k env NI Q 0x100c260#64 cMC KRT ntrimC) :
    GrpMC k env NI Q := fun p s X w U H hff hC => e230_of keeps230_KRT hT hM p s X w U H hff hC



theorem grpMAC_of (hT : GrpX k env NI Q 0x100c408#64 cMAC KRA trimC)
    (hM : GrpX k env NI Q 0x100c260#64 cMAC KRA ntrimC) : GrpMAC k env NI Q :=
  fun p s X w U H hff hA hC => e230_of keeps230_KRA hT hM p s X w U H hff ⟨hA, hC⟩



theorem grpRedN_of {C : MArgs → MallocngState → Prop}
    {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop} (hK : Keeps230 k env NI Q R)
    (hT : GrpX k env NI Q 0x100c408#64 (cRN C) (RF1 R) trimC)
    (hM : GrpX k env NI Q 0x100c260#64 (cRN C) (RF1 R) ntrimC) : GrpRedN k env NI Q C R :=
  fun p s X w U H hff hC hn => e230_of (keeps230_RF1 hK) hT hM p s X w U H hff ⟨hC, hn⟩


theorem keeps2_KRT : Keeps2 k env NI Q KRT uS := by
  intro p s X w U H b v hK
  obtain ⟨c, HW, M, T, G, hT, hN, P, hside⟩ := H
  obtain ⟨v0, ⟨⟨v00, K, e0⟩, _, _⟩, e, _⟩ := hK
  obtain ⟨wT, hwT⟩ := hT b
  refine ⟨?_, ?_⟩
  · rw [e 25#5 (by decide), e0 25#5 (by decide) (by decide),
      K.2.2.2.2.2.2.2.2.2.2 25#5 (by decide) (by decide) (by decide),
      (P.post b).2.2.1.1.2.2.2.1 25#5 (by decide) (by decide), hwT.1.regs]
    exact hwT.2.2.2.2.2.2.1
  · rw [e 2#5 (by decide), e0 2#5 (by decide) (by decide)]; exact K.2.1



theorem keeps2_KRA : Keeps2 k env NI Q KRA uP := by
  intro p s X w U H b v hK
  obtain ⟨v1, hK1, e', _, h2, _⟩ := hK
  have := keeps2_KRT p s X w U H b v1 hK1
  exact ⟨by rw [e' 25#5 (by decide) (by decide) (by decide)]; exact this.1, h2⟩



theorem grpXtrim_of {C : MArgs → MallocngState → Prop}
    {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    {x2f : MArgs → MallocngState → BitVec 64}
    (hK : Keeps230 k env NI Q R) (hK24 : Keeps24 k env NI Q R) (hK2 : Keeps2 k env NI Q R x2f)
    (hO : GrpXT k env NI Q C R x2f) : GrpX k env NI Q 0x100c408#64 C R trimC := by
  intro p s X w U H hff hC hD
  have H' := H
  obtain ⟨c, HW, M, T, G, hT0, hN, P, hside⟩ := H
  have hsc := c.sc48
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hu := Q812C.units_le p.sc hsc
  refine trim_of p s U (mSqW U X p.sc) _ p.req (sizeClassUnits p.sc * 16) _ (x2f p X) (rnd (gAv p X))
    (by omega) (c2_le _ _ hsc) hlt ?_ (hO p s X w U H' hff hC hD)
  intro b v hv
  obtain ⟨v0, hR0, e, h3, h26, h27⟩ := hv
  have f230 := hK p s X w U H' b v0 hR0
  have f24 := hK24 p s X w U H' b v0 hR0
  have f2 := hK2 p s X w U H' b v0 hR0
  refine ⟨?_, h3, ?_, ?_, ?_, ?_, h26⟩
  · rw [e 25#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f2.1
  · rw [e 24#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f24.1
  · rw [e 4#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f24.2
  · rw [e 2#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f2.2
  · rw [e 20#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact f230.2.1


theorem grpT408_of {C : MArgs → MallocngState → Prop}
    {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    {x2f : MArgs → MallocngState → BitVec 64}
    (hK24 : Keeps24 k env NI Q R) (hK2 : Keeps2 k env NI Q R x2f)
    (hO : GrpTT k env NI Q C R x2f) : GrpT408 k env NI Q C R := by
  intro p s X w U H hff hC n hn
  have H' := H
  obtain ⟨c, HW, M, T, G, hT0, hN, P, hside⟩ := H
  have hsc := c.sc48
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hu := Q812C.units_le p.sc hsc
  have hn5 := newCnt_le _ _ _ hn
  refine trim_of p s U (mSqW U X p.sc) _ p.req (sizeClassUnits p.sc * 16) n (x2f p X)
    (rnd (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n))
    (by omega) (by omega) hlt ?_ (hO p s X w U H' hff hC n hn)
  intro b v hv
  obtain ⟨v1, ⟨v0, hR0, e1, h0, h20⟩, e, hx0, h3, h26⟩ := hv
  have f24 := hK24 p s X w U H' b v0 hR0
  have f2 := hK2 p s X w U H' b v0 hR0
  refine ⟨?_, h3, ?_, ?_, ?_, ?_, h26⟩
  · rw [e 25#5 (by decide) (by decide) (by decide), e1 25#5 (by decide) (by decide) (by decide)]; exact f2.1
  · rw [e 24#5 (by decide) (by decide) (by decide), e1 24#5 (by decide) (by decide) (by decide)]; exact f24.1
  · rw [e 4#5 (by decide) (by decide) (by decide), e1 4#5 (by decide) (by decide) (by decide)]; exact f24.2
  · rw [e 2#5 (by decide) (by decide) (by decide), e1 2#5 (by decide) (by decide) (by decide)]; exact f2.2
  · rw [e 20#5 (by decide) (by decide) (by decide)]; exact h20


end

end Q812AS.VM.VX.W
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC47
/-!
# q812 `alloc_slot` (Brief T, integration): the `x31` chain after the `seq` wrap (3)

Replay in namespace `Q812AS.VM.VX.W` of the `x31` chain (`Q812AS.VM.VX`) for the wrap: memory `mSqW`
(`mW (bMem ..)`) for `mSq`, registers `VX.KRW` for `KRS`, `X.seq = 0xff`. Generated by tools/ic/gen_vxw.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.W

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz zz_wrote sBc sSt hgOf)
open Q812CF4 (sLd)
open Q812AS.VM.VW (mSqW mSqW_perm mSqW_vm mSqW_keep isRw_mSqW ctx_loW off_ctxW uA_keepW)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}


theorem grpX_mm {C : MArgs → MallocngState → Prop}
    {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    (hO : GrpXM k env NI Q C R) : GrpX k env NI Q 0x100c260#64 C R ntrimC :=
  fun p s X w U H hff hC hD => mm_of p s U _ _ _ (hlt_of H)
    (fun b v hv => by obtain ⟨_, _, _, _, h26, _⟩ := hv; exact h26) (hO p s X w U H hff hC hD)


theorem grpXT_mm {C : MArgs → MallocngState → Prop}
    {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    {x2f : MArgs → MallocngState → BitVec 64}
    (hO : GrpXTM k env NI Q C R x2f) : GrpXT k env NI Q C R x2f :=
  fun p s X w U H hff hC hD n26 n20 hr => mm_of p s U _ _ _ (hlt_of H)
    (fun b v hv => by obtain ⟨_, _, _, _, h26, _⟩ := hv; exact h26) (hO p s X w U H hff hC hD n26 n20 hr)


theorem grpTT_mm {C : MArgs → MallocngState → Prop}
    {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    {x2f : MArgs → MallocngState → BitVec 64}
    (hO : GrpTTM k env NI Q C R x2f) : GrpTT k env NI Q C R x2f :=
  fun p s X w U H hff hC n hn n26 n20 hr => mm_of p s U _ _ _ (hlt_of H)
    (fun b v hv => by obtain ⟨_, _, _, _, h26, _⟩ := hv; exact h26) (hO p s X w U H hff hC n hn n26 n20 hr)



/-- The one generic proof: every mapped-group path from `mmap`'s entry to `alloc_slot`'s return. -/
theorem grpM_gen (hk : KernelOk k) (hF : GrpMMem k env NI Q) (hR : GrpMRet k env NI Q)
    {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) (hff : X.seq = 0xff#8) {c : Nat} {len : BitVec 64}
    (hL : GLen p X c len) :
    RAt k env Q p s U 0x100d114#64 (mSqW U X p.sc) (fun b v => MmG (U b) c len v) := by
  intro V hV
  obtain ⟨v, hv⟩ := Q812CF4.bchoose hV
  obtain ⟨cn, u, F⟩ := hF p s X w U H hff c len hL
  have hsc : p.sc < 48 := H.1.sc48
  have uR := uRegs H
  have g := fun b => (hv b).2
  refine mmAC (E := U) (m := mSqW U X p.sc) (O := fun b => (U b).os) (v := v)
    (mA := (U false).regs.read 0) (len := len) (c := c) (sz := sizeClassUnits p.sc * 16) (sc := p.sc)
    (cn := cn) (u := u) hk (fun b => (hv b).1) (hlt_of H) F.hal F.hB F.hBf F.hle F.hra F.hW
    (fun b => (g b).1) (fun b => (g b).2.1) (fun b => (g b).2.2.1) (fun b => (g b).2.2.2.1)
    (fun b => (g b).2.2.2.2.1) (fun b => (g b).2.2.2.2.2.1) (fun b => (g b).2.2.2.2.2.2.1)
    (fun b => by rw [(g b).2.2.2.2.2.2.2.1, F.x0e b])
    (fun b => (g b).2.2.2.2.2.2.2.2.1)
    (fun b => by rw [(g b).2.2.2.2.2.2.2.2.2.1, (uR b).1])
    (fun b => by rw [(g b).2.2.2.2.2.2.2.2.2.2.1, (uR b).2.1])
    (fun b => by rw [(g b).2.2.2.2.2.2.2.2.2.2.2.1, (uR b).2.2.1])
    (fun b => by rw [(g b).2.2.2.2.2.2.2.2.2.2.2.2.1, (uR b).2.2.2])
    F.hsz (fun b => (g b).2.2.2.2.2.2.2.2.2.2.2.2.2.1) hsc F.hl0 F.hlB F.hgap F.hph F.hpe F.hve F.hpo
    F.hA F.dMC F.dWA F.dWC F.hCm F.hrA F.hcn F.hu F.hpv F.hnx F.hac F.hfr
    (fun Y M x WU hUo PL WM T hT => hR p s X w U H hff c len hL cn u F (fun b => v b 31#5) (fun b => (g b).2.2.2.2.2.2.2.2.2.2.2.2.2.2) Y M x WU hUo PL WM T
      (fun b => by
        obtain ⟨r, hr, r0, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩ := hT b
        exact ⟨r, hr, r0, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩))



theorem krt_pb {u : State} {X : MallocngState} {sc c : Nat} {v : BitVec 5 → BitVec 64}
    (h : KRT u X sc c v) : PB u c v := by
  obtain ⟨v0, h0, hj, -⟩ := h
  exact pb_keep (krw_pb h0) (hj _ (by decide)) (hj _ (by decide)) (hj _ (by decide)) (hj _ (by decide))
    (hj _ (by decide)) (hj _ (by decide))



theorem kra_pb {u : State} {X : MallocngState} {sc c : Nat} {v : BitVec 5 → BitVec 64}
    (h : KRA u X sc c v) : PB u c v := by
  obtain ⟨v0, h0, hj, -⟩ := h
  exact pb_keep (krt_pb h0) (hj _ (by decide) (by decide) (by decide)) (hj _ (by decide) (by decide) (by decide))
    (hj _ (by decide) (by decide) (by decide)) (hj _ (by decide) (by decide) (by decide))
    (hj _ (by decide) (by decide) (by decide)) (hj _ (by decide) (by decide) (by decide))



theorem krt_31 {u : State} {X : MallocngState} {sc c : Nat} {v : BitVec 5 → BitVec 64}
    (h : KRT u X sc c v) : v 31#5 = u.regs.read 31#5 := by
  obtain ⟨v0, h0, hj, -⟩ := h
  rw [hj _ (by decide)]; exact krw_31 h0


theorem kra_31 {u : State} {X : MallocngState} {sc c : Nat} {v : BitVec 5 → BitVec 64}
    (h : KRA u X sc c v) : v 31#5 = u.regs.read 31#5 := by
  obtain ⟨v0, h0, hj, -⟩ := h
  rw [hj _ (by decide) (by decide) (by decide)]; exact krt_31 h0


theorem rn_31 {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    (hR : ∀ u X sc c v, R u X sc c v → v 31#5 = u.regs.read 31#5) {u : State} {X : MallocngState} {sc c n : Nat}
    {v : BitVec 5 → BitVec 64} (h : RN R u X sc c n v) : v 31#5 = u.regs.read 31#5 := by
  obtain ⟨v0, h0, hj, -⟩ := h
  rw [hj _ (by decide) (by decide) (by decide)]; exact hR _ _ _ _ _ h0


theorem kra_31' : ∀ u X sc c v, KRA u X sc c v → v 31#5 = u.regs.read 31#5 := fun _ _ _ _ _ h => kra_31 h

theorem krt_31' : ∀ u X sc c v, KRT u X sc c v → v 31#5 = u.regs.read 31#5 := fun _ _ _ _ _ h => krt_31 h


theorem kra_pb' : ∀ u X sc c v, KRA u X sc c v → PB u c v := fun _ _ _ _ _ h => kra_pb h


theorem krt_pb' : ∀ u X sc c v, KRT u X sc c v → PB u c v := fun _ _ _ _ _ h => krt_pb h



theorem rn_bg {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    (hR : ∀ u X sc c v, R u X sc c v → PB u c v) {u : State} {X : MallocngState} {sc c n : Nat}
    {v : BitVec 5 → BitVec 64} (h : RN R u X sc c n v) : BG u v := by
  obtain ⟨v0, h0, hj, -⟩ := h
  exact bg_keep (hR _ _ _ _ _ h0).1 (hj _ (by decide) (by decide) (by decide))
    (hj _ (by decide) (by decide) (by decide)) (hj _ (by decide) (by decide) (by decide))
    (hj _ (by decide) (by decide) (by decide)) (hj _ (by decide) (by decide) (by decide))


/-- The no-trimming paths (`GrpXM`), for a base predicate with `PB`. -/
theorem grpXM_of {C : MArgs → MallocngState → Prop}
    {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    (hk : KernelOk k) (hF : GrpMMem k env NI Q) (hRt : GrpMRet k env NI Q)
    (hR : ∀ u X sc c v, R u X sc c v → PB u c v)
    (hR31 : ∀ u X sc c v, R u X sc c v → v 31#5 = u.regs.read 31#5)
    (hC : ∀ p X, C p X → (cRN cAR p X ∨ cMAC p X ∨ cRN cR p X ∨ cMC p X)) :
    GrpXM k env NI Q C R := by
  intro p s X w U H hff hc hn
  exact rat_mono (fun b v hv => mmr_mmg (fun v0 h0 => by
      obtain ⟨⟨b1, b2⟩, b3⟩ := k230_pb (fun v1 h1 => hR _ _ _ _ _ h1) h0
      exact ⟨b1, b2, b3⟩) (fun v0 h0 => k230_31 (fun v1 h1 => hR31 _ _ _ _ _ h1) h0) hv)
    (grpM_gen hk hF hRt H hff (Or.inl ⟨hC p X hc, hn, rfl, rfl⟩))



/-- The trimming paths (`GrpXTM`). -/
theorem grpXTM_of {C : MArgs → MallocngState → Prop}
    {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    {x2f : MArgs → MallocngState → BitVec 64}
    (hk : KernelOk k) (hF : GrpMMem k env NI Q) (hRt : GrpMRet k env NI Q)
    (hR : ∀ u X sc c v, R u X sc c v → PB u c v)
    (hR31 : ∀ u X sc c v, R u X sc c v → v 31#5 = u.regs.read 31#5)
    (hC : ∀ p X n26 c, C p X → trimC p X → (c = 1 ∨ c = cc p X) →
      TrimRes (rrq p.req) (rnd (gAv p X)) (x2f p X) (sizeClassUnits p.sc * 16) (cc p X) n26
        (BitVec.ofNat 64 c) → GLen p X c n26) :
    GrpXTM k env NI Q C R x2f := by
  intro p s X w U H hff hc ht n26 n20 hr
  obtain ⟨c, hc1, rfl⟩ := trim_c hr
  exact rat_mono (fun b v hv => mmr_mmg (fun v0 h0 => by
      obtain ⟨b1, b2, b3⟩ := kt_bg (fun v1 h1 => (k230_pb (fun v2 h2 => hR _ _ _ _ _ h2) h1).1.1) h0
      exact ⟨b1, b2, b3⟩) (fun v0 h0 => kt_31 (fun v1 h1 => k230_31 (fun v2 h2 => hR31 _ _ _ _ _ h2) h1) h0) hv)
    (grpM_gen hk hF hRt H hff (hC p X n26 c hc ht hc1 hr))



/-- The reduced-count paths (`GrpTTM`). -/
theorem grpTTM_of {C : MArgs → MallocngState → Prop}
    {R : State → MallocngState → Nat → Nat → (BitVec 5 → BitVec 64) → Prop}
    {x2f : MArgs → MallocngState → BitVec 64}
    (hk : KernelOk k) (hF : GrpMMem k env NI Q) (hRt : GrpMRet k env NI Q)
    (hR : ∀ u X sc c v, R u X sc c v → PB u c v)
    (hR31 : ∀ u X sc c v, R u X sc c v → v 31#5 = u.regs.read 31#5)
    (hC : ∀ p X n n26 c, C p X → newCnt p.sc (gA X p.sc) = some n → (c = 1 ∨ c = n) →
      TrimRes (rrq p.req) (rnd (BitVec.ofNat 64 (sizeClassUnits p.sc * 16) * BitVec.ofNat 64 n)) (x2f p X)
        (sizeClassUnits p.sc * 16) n n26 (BitVec.ofNat 64 c) → GLen p X c n26) :
    GrpTTM k env NI Q C R x2f := by
  intro p s X w U H hff hc n hn n26 n20 hr
  obtain ⟨c, hc1, rfl⟩ := trim_c hr
  exact rat_mono (fun b v hv => mmr_mmg (fun v0 h0 => by
      obtain ⟨b1, b2, b3⟩ := kt_bg (fun v1 h1 => k408_bg (fun v2 h2 => rn_bg hR h2) h1) h0
      exact ⟨b1, b2, b3⟩) (fun v0 h0 => kt_31 (fun v1 h1 => k408_31 (fun v2 h2 => rn_31 hR31 h2) h1) h0) hv)
    (grpM_gen hk hF hRt H hff (hC p X n n26 c hc hn hc1 hr))



/-- The ten `mmap`-entry obligations of `grpPre_of_MMM`, from the two residuals. -/
theorem ten_of (hk : KernelOk k) (hF : GrpMMem k env NI Q) (hRt : GrpMRet k env NI Q) :
    GrpXTM k env NI Q (cRN cAR) (RF1 KRA) uP ∧ GrpXM k env NI Q (cRN cAR) (RF1 KRA) ∧
    GrpTTM k env NI Q cAR KRA uP ∧
    GrpXTM k env NI Q cMAC KRA uP ∧ GrpXM k env NI Q cMAC KRA ∧
    GrpXTM k env NI Q (cRN cR) (RF1 KRT) uS ∧ GrpXM k env NI Q (cRN cR) (RF1 KRT) ∧
    GrpTTM k env NI Q cR KRT uS ∧
    GrpXTM k env NI Q cMC KRT uS ∧ GrpXM k env NI Q cMC KRT := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact grpXTM_of hk hF hRt (fun _ _ _ _ _ h => rf1_pb kra_pb' h) (fun _ _ _ _ _ h => rf1_31 kra_31' h)
      (fun p X n26 c hc ht hc1 hr => Or.inr (Or.inl ⟨Or.inl hc, ht, hc1, hr⟩))
  · exact grpXM_of hk hF hRt (fun _ _ _ _ _ h => rf1_pb kra_pb' h) (fun _ _ _ _ _ h => rf1_31 kra_31' h) (fun p X h => Or.inl h)
  · exact grpTTM_of hk hF hRt kra_pb' kra_31'
      (fun p X n n26 c hc hn hc1 hr => Or.inr (Or.inr (Or.inr ⟨n, hn, hc1, Or.inl ⟨hc, hr⟩⟩)))
  · exact grpXTM_of hk hF hRt kra_pb' kra_31'
      (fun p X n26 c hc ht hc1 hr => Or.inr (Or.inl ⟨Or.inr hc, ht, hc1, hr⟩))
  · exact grpXM_of hk hF hRt kra_pb' kra_31' (fun p X h => Or.inr (Or.inl h))
  · exact grpXTM_of hk hF hRt (fun _ _ _ _ _ h => rf1_pb krt_pb' h) (fun _ _ _ _ _ h => rf1_31 krt_31' h)
      (fun p X n26 c hc ht hc1 hr => Or.inr (Or.inr (Or.inl ⟨Or.inl hc, ht, hc1, hr⟩)))
  · exact grpXM_of hk hF hRt (fun _ _ _ _ _ h => rf1_pb krt_pb' h) (fun _ _ _ _ _ h => rf1_31 krt_31' h) (fun p X h => Or.inr (Or.inr (Or.inl h)))
  · exact grpTTM_of hk hF hRt krt_pb' krt_31'
      (fun p X n n26 c hc hn hc1 hr => Or.inr (Or.inr (Or.inr ⟨n, hn, hc1, Or.inr ⟨hc, hr⟩⟩)))
  · exact grpXTM_of hk hF hRt krt_pb' krt_31'
      (fun p X n26 c hc ht hc1 hr => Or.inr (Or.inr (Or.inl ⟨Or.inr hc, ht, hc1, hr⟩)))
  · exact grpXM_of hk hF hRt krt_pb' krt_31' (fun p X h => Or.inr (Or.inr (Or.inr h)))



end

end Q812AS.VM.VX.W
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC48
/-!
# q812 `alloc_slot` (Brief T, integration): the `x31` chain after the `seq` wrap (4)

Replay in namespace `Q812AS.VM.VX.W` of the `x31` chain (`Q812AS.VM.VX`) for the wrap: memory `mSqW`
(`mW (bMem ..)`) for `mSq`, registers `VX.KRW` for `KRS`, `X.seq = 0xff`. Generated by tools/ic/gen_vxw.py.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS.VM.VX.W

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (zz zz_wrote sBc sSt hgOf)
open Q812CF4 (sLd)
open Q812AS.VM.VW (mSqW mSqW_perm mSqW_vm mSqW_keep isRw_mSqW ctx_loW off_ctxW uA_keepW)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem mf_of2 {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) {len : BitVec 64} {cn : Bool → BitVec 32} {u : Bool → BitVec 64}
    (F : MF2 p s U X len cn u) : MF p s U X len cn u := by
  have c := H.1
  have s96 := c.sp96
  have hn := c.aBn
  have st := (c.stk false).1
  have st2 := (c.stk false).2.1
  unfold allocSlotStack at st
  obtain ⟨-, HW, M, T, -, -, -, P, -⟩ := H
  have hctx : ∀ b, CtxRep (U b).mem w.st := fun b => ((P.post b).2.2.2.2.2.1).1.1
  have hsc := c.sc48
  have hbA : ∀ b, 7 ≤ p.sc → IsRw (U b).mem (bAddr p.sc) := fun b h7 => ctxB_rw (hctx b) (by omega)
  have hsA : ∀ b, IsRw (bMem (U b).mem X p.sc) seqAddr := fun b => by
    have q := bMem_rw (U b).mem X p.sc seqAddr 1 (fun i hi => by
      have : i = 0 := by omega
      subst this; rw [show seqAddr = mallocCtxAddr + BitVec.ofNat 64 0x390 from rfl]; simpa using ctxB_rw (hctx b) (o := 0x390) (by omega)) 0 (by decide)
    simpa using q
  have hpe : ∀ a, (mSqW U X p.sc false).perm a = (mSqW U X p.sc true).perm a := fun a => by
    rw [mSqW_perm, mSqW_perm]; exact P.low.2.2.2.2.1 a
  have hve : ∀ a, (mSqW U X p.sc false).vmMeta a = (mSqW U X p.sc true).vmMeta a := fun a => by
    rw [mSqW_vm U X p.sc false a hsc (hctx false), mSqW_vm U X p.sc true a hsc (hctx true)]
    exact P.low.2.2.2.2.2.1 a
  have hpo : (U false).os.physMemAvail = (U true).os.physMemAvail :=
    P.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have x0e : ∀ b, (U b).regs.read 0 = (U false).regs.read 0 := fun b => by
    cases b
    · rfl
    · exact (m_pub c P.toPM).symm
  refine ⟨x0e, by rw [hn]; have := c.al false; omega, by rw [hn]; omega, by rw [hn]; omega,
    fun b => by rw [aB_add, c.sp b]; exact Nat.le_refl _, fun b => ?_, F.hW, F.hl0, F.hlB, u16_ne _ c.sc48, F.hgap, F.hph, hpe,
    hve, hpo, F.hA, F.dMC, F.dWA, F.dWC, F.hCm, F.hrA, F.hcn, F.hu, F.hpv, F.hnx, F.hac, F.hfr⟩
  have hr := c.ra b
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with e | e <;> rw [e] <;> decide


theorem mmem_of2 (h : GrpMMem2 k env NI Q) : GrpMMem k env NI Q := fun p s X w U H hff c len hL => by
  obtain ⟨cn, u, F⟩ := h p s X w U H hff c len hL
  exact ⟨cn, u, mf_of2 H F⟩


theorem mf_of3 {p : MArgs} {s : Bool → State} {X : MallocngState} {w : MOut} {U : Bool → State}
    (H : GrpMH k env NI Q p s X w U) {len : BitVec 64} (F : MF3 p s U X len) :
    MF2 p s U X len (fun _ => BitVec.ofNat 32 w.st.mmapCounter)
      (fun _ => w.st.usageByClass.getD p.sc 0#64) := by
  have c := H.1
  have hsc := c.sc48
  obtain ⟨-, HW, M, T, G, -, -, P, -⟩ := H
  have hctx : ∀ b, CtxRep (U b).mem w.st := fun b => ((P.post b).2.2.2.2.2.1).1.1
  have hsame : AllocMetaSame X w.st := (P.post false).2.2.2.2.2.2.2.2.1
  have x0e : ∀ b, (U b).regs.read 0 = (U false).regs.read 0 := fun b => by
    cases b
    · rfl
    · exact (m_pub c P.toPM).symm
  have tC := tCtx
  have hA := F.hA
  have dMC := F.dMC
  rw [tC] at dMC
  refine ⟨F.hW, F.hl0, F.hlB, F.hgap, F.hph, F.hA, F.dMC, F.dWA, F.dWC, ?_, F.hrA, ?_, ?_, ?_, ?_, ?_, F.hfr⟩
  · intro b i hi
    rw [mSqW_perm]; exact Q812CI.isSome_of_rw (ctxB_rw (hctx b) (by omega))
  · intro b
    have h := (hctx b).2.2.1
    obtain ⟨d1, d2, d3⟩ := ctx_loW (a := mallocCtxAddr + 0x0c#64) (n := 4) hsc (by rw [tC0c]; omega) (by rw [tC0c]; omega)
    exact mSqW_keep h (fun h38 i hi => d1 h38 i (by simpa [leBytes32] using hi)) (fun i hi => d2 i (by simpa [leBytes32] using hi)) (fun i hi j hj => d3 i (by simpa [leBytes32] using hi) j hj)
  · intro b
    have h := (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc
    obtain ⟨d1, d2, d3⟩ := ctx_loW (a := uAd p.sc) (n := 8) hsc (by rw [tUAd p.sc hsc]; omega)
      (by rw [tUAd p.sc hsc]; omega)
    exact mSqW_keep h (fun h38 i hi => d1 h38 i (by simpa [leBytes64] using hi)) (fun i hi => d2 i (by simpa [leBytes64] using hi)) (fun i hi j hj => d3 i (by simpa [leBytes64] using hi) j hj)
  · intro b
    have h := (G.emp)
    have hpv := (P.post b).2.2.2.2.2.2.2.2.2.1
    rw [x0e b] at hpv
    have d1 : p.sc ≤ 38 → ∀ i, i < 8 → (U false).regs.read 0 + BitVec.ofNat 64 i ≠ bAddr p.sc := fun h38 i hi => ne_tn (by
      rw [toNat_addc _ _ (by omega), tBA p.sc hsc]; omega)
    have d2 : ∀ i, i < 8 → (U false).regs.read 0 + BitVec.ofNat 64 i ≠ seqAddr := fun i hi => ne_tn (by
      rw [toNat_addc _ _ (by omega), tSq]; omega)
    have d3 := (off_ctxW (a := (U false).regs.read 0) (n := 8) hsc (by omega) (by omega)).2.2
    exact mSqW_keep hpv (fun h38 i hi => d1 h38 i (by simpa [leBytes64] using hi)) (fun i hi => d2 i (by simpa [leBytes64] using hi)) (fun i hi j hj => d3 i (by simpa [leBytes64] using hi) j hj)
  · intro b
    have hnx := (P.post b).2.2.2.2.2.2.2.2.2.2.1
    rw [x0e b] at hnx
    have t8 : ((U false).regs.read 0 + 8#64).toNat = ((U false).regs.read 0).toNat + 8 :=
      toNat_addc _ 8 (by omega)
    have d1 : p.sc ≤ 38 → ∀ i, i < 8 → (U false).regs.read 0 + 8#64 + BitVec.ofNat 64 i ≠ bAddr p.sc := fun h38 i hi => ne_tn (by
      rw [toNat_addc _ _ (by omega), t8, tBA p.sc hsc]; omega)
    have d2 : ∀ i, i < 8 → (U false).regs.read 0 + 8#64 + BitVec.ofNat 64 i ≠ seqAddr := fun i hi => ne_tn (by
      rw [toNat_addc _ _ (by omega), t8, tSq]; omega)
    have d3 := (off_ctxW (a := (U false).regs.read 0 + 8#64) (n := 8) hsc (by rw [t8]; omega) (by rw [t8]; omega)).2.2
    exact mSqW_keep hnx (fun h38 i hi => d1 h38 i (by simpa [leBytes64] using hi)) (fun i hi => d2 i (by simpa [leBytes64] using hi)) (fun i hi j hj => d3 i (by simpa [leBytes64] using hi) j hj)
  · intro b
    have h := (hctx b).2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc
    have e : activeHeadMeta w.st p.sc = 0#64 := by
      unfold activeHeadMeta; rw [hsame.2.1, G.emp]; rfl
    rw [e] at h
    obtain ⟨d1, d2, d3⟩ := ctx_loW (a := aAd p.sc) (n := 8) hsc (by rw [tAAd p.sc hsc]; omega)
      (by rw [tAAd p.sc hsc]; omega)
    exact mSqW_keep h (fun h38 i hi => d1 h38 i (by simpa [leBytes64] using hi)) (fun i hi => d2 i (by simpa [leBytes64] using hi)) (fun i hi j hj => d3 i (by simpa [leBytes64] using hi) j hj)


theorem mmem_of3 (h : GrpMMem3 k env NI Q) : GrpMMem2 k env NI Q := fun p s X w U H hff c len hL =>
  ⟨_, _, mf_of3 H (h p s X w U H hff c len hL)⟩


theorem mmem3 : GrpMMem3 k env NI Q := by
  intro p s X w U H hff c0 len hL
  have hc := H.1
  have hsc := hc.sc48
  have hreq : p.req + 4 ≤ sizeClassStride p.sc := (hc.pre false).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨l1, l2, l3⟩ := glen_len hsc hreq hL
  have hpa : pageAlignUp len.toNat = len.toNat := pau_id l2
  have hbB := hc.bB
  obtain ⟨ma, hma, j, hj, e0, hb0, hb48⟩ := x0_geom H
  have hx0 : ((U false).regs.read 0).toNat = ma.base.toNat + (24 + 40 * j) := by
    rw [e0, Q812Fr2.toNat_add_ofNat _ _ (by omega)]
  have hFr := frame_rwU H
  obtain ⟨-, HW, M, T, G, hT, -, P, -⟩ := H
  have hsep := (P.post false).2.2.2.2.2.1.2.1
  have hreg : ∀ a, ma.base.toNat ≤ a.toNat → a.toNat < ma.base.toNat + 4096 →
      ¬ env.others a ∧ ¬ InImage a := fun a h1 h2 => by
    have := hsep.1 a (Or.inr (Or.inl ⟨ma, hma, h1, h2⟩))
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hbi : ¬ InImage ma.base := (hreg ma.base (Nat.le_refl _) (by omega)).2
  simp only [InImage, InRange, BitVec.toNat_ofNat] at hbi
  have tC := tCtx
  refine ⟨fun b a hw => isRw_mSqW (hFr b (win_stk hc b hw)).1, by omega, by omega, fun b => ?_,
    fun b => ?_, by omega, ?_, fun a hw => ?_, fun a hw => ?_, fun b i hi => ?_, fun b o ho => ?_⟩
  · have hv := inner_va hc G.toGS hT P.toPM (d := 0) (by unfold slotDepth; omega) (by omega) b
    obtain ⟨base, hbase⟩ := ml2_vaRoomGap _ _ p.B (pageAlignUp len.toNat) hv (by rw [hpa]; omega)
      (by rw [hpa]; exact l2) (by rw [hpa]; omega)
    exact ⟨base, vma_congr (fun a => (mSqW_perm U X p.sc b a).symm) hbase⟩
  · have h0 := inner_phys hc G.toGS hT P.toPM (d := 0) (by unfold slotDepth; omega) (by omega) b
    have e : metaShort w.st 0 = false := by simp [metaShort]
    rw [e] at h0
    simp only [Bool.false_eq_true, if_false] at h0
    show pageAlignUp len.toNat ≤ (U b).physMemAvail
    rw [hpa]; omega
  · rw [hx0, tC]; omega
  · have ha := hFr false (win_stk hc false hw)
    by_cases h1 : ((U false).regs.read 0).toNat ≤ a.toNat
    · by_cases h2 : a.toNat < ((U false).regs.read 0).toNat + 40
      · exact absurd ha.2.2 (hreg a (by omega) (by omega)).1
      · omega
    · omega
  · have ha := (hFr false (win_stk hc false hw)).2.1
    simp only [InImage, InRange, BitVec.toNat_ofNat] at ha
    rw [tC]; omega
  · have hrep := ((P.post b).2.2.2.2.2.1.1.2.1 ma hma).1 (24 + 40 * j + i) (by omega)
    have e1 : (U false).regs.read 0 + BitVec.ofNat 64 i = ma.base + BitVec.ofNat 64 (24 + 40 * j + i) := by
      rw [e0, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e1]; exact isRw_mSqW hrep
  · intro i' hi'
    have e1 : aB (s false).sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i' =
        aB (s false).sp + BitVec.ofNat 64 (o + i') := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e1]
    exact isRw_mSqW (hFr b (hc.faStk b ⟨o + i', by omega, rfl⟩)).1


end

end Q812AS.VM.VX.W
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

namespace Q812AS.VM.VX.W

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem grpMSW_of_q851l_oai (hk : Arm64Ct.KernelOk k) (hRt : GrpMRet k env NI Q) : VX.GrpMSW k env NI Q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := ten_of hk (mmem_of2 (mmem_of3 mmem3)) hRt
  have AT := grpXtrim_of (keeps230_RF1 keeps230_KRA) (keeps24_RF1 keeps24_KRA) (keeps2_RF1 keeps2_KRA)
    (grpXT_mm a1)
  have A3 := grpT408_of keeps24_KRA keeps2_KRA (grpTT_mm a3)
  have ACT := grpXtrim_of keeps230_KRA keeps24_KRA keeps2_KRA (grpXT_mm a4)
  have RT := grpXtrim_of (keeps230_RF1 keeps230_KRT) (keeps24_RF1 keeps24_KRT) (keeps2_RF1 keeps2_KRT)
    (grpXT_mm a6)
  have R3 := grpT408_of keeps24_KRT keeps2_KRT (grpTT_mm a8)
  have CT := grpXtrim_of keeps230_KRT keeps24_KRT keeps2_KRT (grpXT_mm a9)
  have hA0 := grpRedN_of keeps230_KRA AT (grpX_mm a2)
  have hAC := grpMAC_of ACT (grpX_mm a5)
  have hR0 := grpRedN_of keeps230_KRT RT (grpX_mm a7)
  have hC := grpMC_of CT (grpX_mm a10)
  have hAR := grpMAR_of hA0 (grpRedS_of keeps24_KRA A3)
  have hR := grpMR_of hR0 (grpRedS_of keeps24_KRT R3)
  have hS := grpMS_of (grpMA_of (grpMAJ_of hAR hAC)) hR hC
  exact fun p s X w U H hff V hV => hS p s X w U H hff V hV

end

end Q812AS.VM.VX.W
end

theorem solution : type_of% @Q812AS.VM.VX.W.grpMSW_of_q851l_oai := @Q812AS.VM.VX.W.grpMSW_of_q851l_oai
