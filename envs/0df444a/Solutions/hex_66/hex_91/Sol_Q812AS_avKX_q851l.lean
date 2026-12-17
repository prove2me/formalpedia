-- Prove2me | solution 1 for Q812AS.avKX_q851l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:14:49.597577+00:00
-- url     : https://prove2.me/submissions/f1759792-5508-4fc0-b87c-6bce11712680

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
import Theorems.hex_8b.hex_63.Thm_Arm64Ct_treach_done
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step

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



theorem rwN_write32 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 32)
    (h : RwN m x n) : RwN (m.write32 a v) x n := by
  unfold Mem.write32
  exact rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ h)))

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

theorem fsub32_c (x y : BitVec 64) (hx : x.toNat < 2^32) (hy : y.toNat < 2^32) :
    (fsub32 x y).c = decide (y.toNat ≤ x.toNat) := by
  unfold fsub32 AddWithCarry32
  simp only [BitVec.msb_eq_decide]
  simp
  omega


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

theorem c_hi32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .HI (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_c x y (by omega) (by omega), fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

theorem c_eq64 (x y : BitVec 64) : ConditionHolds .EQ (fsub64 x y) = decide (x = y) := by
  simp only [ConditionHolds, fsub64_z]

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

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  unfold AddWithCarry32; simp; bv_omega
theorem se32 (n : Nat) (h : n < 2^31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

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

theorem t_madd32 (u : State) (d n m : BitVec 5) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc3 .W32 .MADD (.gpr d) (.gpr n) (.gpr m) .xzr) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x * y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]
  done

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

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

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

theorem toNat_subc (x : BitVec 64) (n : Nat) (hn : n ≤ x.toNat) (hn' : 0 < n) (hn2 : n < 2 ^ 64) :
    (x + BitVec.ofNat 64 (2 ^ 64 - n)).toNat = x.toNat - n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - n < 2 ^ 64 by omega)]
  have := x.isLt
  omega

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

/-! ## `__errno_location` -/

/-! ## `__vm_wait` (the short path: `vmlock` zero) -/

theorem x_cbz32T (u : State) (t : BitVec 5) (off : BitVec 64) (h : u.regs.read t = 0#64)
    (ht : (t == 31#5) = false) :
    execInstPure (.cbz .W32 false (.gpr t) off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, ht, h,
    CpuState.setPC]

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
  refine stJ hS hlt o (.bCond cond off) Y hdec (fun b => ?_) h ha ho h4 hpv (by simp)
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
-- module Solutions.Q851L.Q812.CoreFreeV4_8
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

theorem rwN1 {m : Memory} {a : BitVec 64} (h : IsRw m a) : Q772.RwN m a 1 := by
  intro i hi
  have : i = 0 := by omega
  subst this; simpa using h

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

theorem u64_w64 {m : Memory} {a v : BitVec 64} (h : Q772.RwN m a 8) : U64At (m.write64 a v) a v := by
  have W := Q772.Wrote.w64 (A := fun _ => True) v (fun _ _ => trivial) h
  intro i hi
  rw [len_leBytes64] at hi
  refine ⟨W.isRw (h i hi), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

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
open Q812CF4 (Ag sLd sBc )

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
open Q812CF4 (Ag sLd sBc )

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

theorem le_of_getLsbD {x : BitVec 32} {i : Nat} (h : x.getLsbD i = true) : 2 ^ i ≤ x.toNat := by
  rw [BitVec.getLsbD] at h
  exact Nat.ge_two_pow_of_testBit h

/-! ## The commit -/

theorem clG_ne {gid idx : Nat} {x : GroupDesc} (h : x.groupId ≠ gid) : clG gid idx x = x := by
  unfold clG; rw [if_neg h]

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

/-! ## `MExtraInv`, `NoEmptyTrimmed`, regions, accounting, user blocks -/

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplG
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

open Q812Rq (InReg metaIn)

/-! ## The group after a write confined to one slot's region -/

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

theorem mrep_congr {s s' : State} {st : MallocngState} (h : MRep s st) (hm : s'.mem = s.mem)
    (ho : s'.os = s.os) : MRep s' st := by
  unfold MRep at *; rw [hm, ho]; exact h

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

theorem mgrow_congr {st st' : MallocngState} {rs rs' : List (BitVec 64 × Nat)} {fl : List (BitVec 64)}
    {s₀ s s₀' s' : State} (h : MGrow st st' rs rs' fl s₀ s)
    (h1 : s₀'.physMemAvail = s₀.physMemAvail) (h2 : ∀ a, s₀'.mem.perm a = s₀.mem.perm a)
    (h3 : s'.physMemAvail = s.physMemAvail) (h4 : ∀ a, s'.mem.perm a = s.mem.perm a) :
    MGrow st st' rs rs' fl s₀' s' := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨by rw [h1, h3]; exact a1, fun a ha => ?_, a3⟩
  rw [h4] at ha
  rcases a2 a ha with h' | h'
  · left; rw [h2]; exact h'
  · right; exact h'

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
-- module Solutions.Q851L.Q812.CoreImplD3
/-!
# q812 `__libc_malloc_impl` (Brief N): the context's updates

`ctx_seq` (upstream's `step_seq` on `seq` and `unmap_seq`) and `ctx_cnt` (`mmap_counter`): the
context's representation after the stores. `mbody_gen`: `MBody` after stores into the context
only.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CI

theorem libc_ns {a : BitVec 64} (h : InRange libcAddr 0x68 a) : ¬ HeapStatic a := by
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, libcAddr] at *
  bv_omega

end Q812CI
end

section
-- module Solutions.Q851L.Q812.NtFree_X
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

theorem pack_mod (li sc mp : Nat) :
    packMetaFlags li true sc mp = packMetaFlags li true sc (mp % 2 ^ 52) := by
  unfold packMetaFlags
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem zF_dec {g : GroupDesc} (hli : g.lastIdx < 32) (hsc : g.sc < 64) (hfr : g.freeable = true) :
    ((Q812C.zF g).extractLsb' 0 8).toNat % 32 = g.lastIdx ∧
      ((Q812C.zF g).extractLsb' 8 8 ++ (Q812C.zF g).extractLsb' 0 8).toNat / 64 % 64 = g.sc := by
  have hp := Q812C.toNat_pack g.lastIdx g.sc (g.mapPages % 2 ^ 52) (by omega)
  rw [← pack_mod] at hp
  have e : Q812C.zF g = packMetaFlags g.lastIdx true g.sc g.mapPages := by
    unfold Q812C.zF; rw [hfr]
  rw [Q812C.f16_toNat, e, BitVec.extractLsb'_toNat, hp]
  constructor <;> omega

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
-- module Solutions.Q851L.Q812.NtFree_A2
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

/-! ## Small facts -/

theorem sw32 (z : BitVec 32) : (BitVec.setWidth 64 z).setWidth 32 = z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := z.isLt
  omega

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

theorem c_eqF (x y : BitVec 32) :
    ConditionHolds .EQ (fsub32 (BitVec.setWidth 64 x) (BitVec.setWidth 64 y)) = decide (x = y) := by
  simp only [ConditionHolds, Q812CF4.fsub32_z', sw32]

theorem meta_al {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    (x.metaAddr + 0x1c#64) &&& 3#64 = 0#64 := by
  obtain ⟨B, k, hB, hT, hk, he⟩ := metaForm hsi hx
  apply and3_of
  rw [he, add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## The freed-bit state as `stM` -/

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
-- module Solutions.Q851L.Q812.NtFree_E1
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the ring with one group appended (lists)

`ringPrev`/`ringNext` of `A ++ [a]` against those of `A`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem isEmpty_ne {α : Type} {A : List α} (h : 0 < A.length) : A.isEmpty = false := by
  cases A with
  | nil => simp at h
  | cons _ _ => rfl

/-! ## `sU` with ring links and active rings replaced (after `CoreFree3`'s `UH`) -/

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
-- module Solutions.Q851L.Q812.NtFree_K1
/-!
# q812 `nontrivial_free` (Brief S): the kept empty group (`okay_to_free` returned 0)

When the freed slot was the group's last used one and `okay_to_free` keeps the group, the group is
freeable (GroupWf), has class `sc < 48`, its own mapping (`maplen ≠ 0`), the class stride (not
trimmed) and is alone on its active ring (`g->next == g`). Then `a_or` gives the freed-bit state
`stF`, now with an empty group, and `VD.invK` shows `StateInv`, `MExtraInv` and `NoEmptyTrimmed`
for it (LEVEL2 risk 3, `okay_to_free` against `MExtraInv`): an empty group is on its ring
(`empty_onRing`), a ring whose member links to itself has one member (`ring_alone`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem succ_mod_ne {i n : Nat} (hi : i < n) (hn : 2 ≤ n) : (i + 1) % n ≠ i := by
  by_cases h : i + 1 < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show i + 1 = n by omega, Nat.mod_self]; omega

/-- A ring member whose `next` is itself is the ring's only member. -/
theorem ring_alone {X : MallocngState} (hsi : StateInv X) {sc : Nat} (hsc : sc < X.activeRings.length)
    {x : GroupDesc} (hx : x ∈ X.groups) (hxr : x.groupId ∈ X.activeRings[sc]'hsc)
    (hnx : x.nextMeta = x.metaAddr) {y : GroupDesc} (hy : y ∈ X.groups)
    (hyr : y.groupId ∈ X.activeRings[sc]'hsc) : y.groupId = x.groupId := by
  obtain ⟨d1, d2, d3, d4⟩ := si_ring hsi sc hsc
  generalize hR : X.activeRings[sc]'hsc = R at d1 d2 d3 d4 hxr hyr
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨i, hi, hRi⟩ := List.getElem_of_mem hxr
  obtain ⟨k, hk, hRk⟩ := List.getElem_of_mem hyr
  have hik : i ≠ k := fun e => hne (by subst e; rw [← hRk, ← hRi])
  have hn : 2 ≤ R.length := by omega
  have hj := succ_mod_ne hi hn
  have hjl : (i + 1) % R.length < R.length := Nat.mod_lt _ (by omega)
  obtain ⟨z, hz, hz1, -⟩ := d2 (R[(i + 1) % R.length]'hjl) (List.getElem_mem _)
  have e4 := (d4 i hi x hx hRi.symm).2
  have hids := si_ids hsi
  have hnx' : x.nextMeta = z.metaAddr := by
    rw [e4]
    unfold ringNext
    have hne' : (R.map (fmeta X)).isEmpty = false := by
      cases R with
      | nil => simp at hi
      | cons a l => rfl
    rw [hne']
    simp only [Bool.false_eq_true, if_false, List.length_map]
    simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hjl, Option.map_some,
      Option.getD_some]
    rw [← hz1, fmeta_mem hids hz]
  have hzx : z = x := nodup_map_inj (si_metas' hsi) hz hx (by rw [← hnx', hnx])
  have : R[(i + 1) % R.length]'hjl = R[i]'hi := by rw [← hz1, hzx, hRi]
  have hp := List.pairwise_iff_getElem.1 d1
  rcases Nat.lt_or_gt_of_ne hj with h | h
  · exact hp _ _ hjl hi h this
  · exact hp _ _ hi hjl h this.symm

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_K2
/-!
# q812 `nontrivial_free` (Brief S): the kept group, `0x100b36c`–`0x100b404`

`kHead`: from the entry with `self + mask = all` through the `okay_to_free` prefix (`freeable`,
`sc < 48`, `maplen`, the stride test of a one-slot group) to `0x100b404` (the `g->next != g` test),
on the kept path (`sc < 48`, `maplen ≠ 0`, the class stride fits). `VD.ahmK`: a kept group heads its
ring.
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

theorem zF8_toNat {g : GroupDesc} (hli : g.lastIdx < 32) (hsc : g.sc < 64) (hfr : g.freeable = true) :
    ((Q812C.zF g).extractLsb' 0 8).toNat = g.lastIdx + 32 + g.sc % 4 * 64 := by
  have hp := Q812C.toNat_pack g.lastIdx g.sc (g.mapPages % 2 ^ 52) (by omega)
  rw [← pack_mod] at hp
  have e : Q812C.zF g = packMetaFlags g.lastIdx true g.sc g.mapPages := by
    unfold Q812C.zF; rw [hfr]
  rw [e, BitVec.extractLsb'_toNat, hp]
  omega

theorem b5_of {y : BitVec 8} {li sc : Nat} (hli : li < 32) (hy : y.toNat = li + 32 + sc % 4 * 64) :
    (BitVec.setWidth 64 y).getLsbD 5 = true := by
  rw [BitVec.getLsbD_setWidth]
  simp only [BitVec.getLsbD, hy, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have : (li + 32 + sc % 4 * 64) / 2 ^ 5 % 2 = 1 := by omega
  simp [Nat.one_and_eq_mod_two, this]

theorem x_tbzF5 (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : (u.regs.read r).getLsbD 5 = true) :
    execInstPure (.tbz .W32 false (.gpr r) 5 off) u = { u with pc := u.pc + 4#64 } := by
  have h' : ((u.regs.read r).getLsbD 5 == false) = false := by rw [h]; rfl
  simp only [execInstPure, CpuState.readReg64, hr, Bool.false_eq_true, if_false, h']
  rfl

theorem c_ls32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .LS (fsub32 x y) = decide (x.toNat ≤ y.toNat) := by
  have := Q812C.c_hi32 x y hx hy
  simp only [ConditionHolds] at this ⊢
  rw [this]; by_cases h : x.toNat ≤ y.toNat <;> simp [h] <;> omega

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

theorem k_awc32_res (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry32, if_true]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth, BitVec.toNat_sub]
  omega

theorem k_add32 (u : State) (d n : BitVec 5) (imm : BitVec 12) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x + BitVec.setWidth 32 imm)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx, Q812C.awc32_add]

theorem k_sub32 (u : State) (d n : BitVec 5) (imm : BitVec 12) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x - BitVec.setWidth 32 imm)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx, k_awc32_res]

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

theorem k_sub32n (u : State) (d n : BitVec 5) (imm : BitVec 12) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (ha : c ≤ a) (ha2 : a < 2 ^ 32) (hc : imm.toNat = c)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a - c)), pc := u.pc + 4#64 } := by
  have e : BitVec.ofNat 64 a = BitVec.setWidth 64 (BitVec.ofNat 32 a) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [k_sub32 u d n imm (BitVec.ofNat 32 a) (by rw [hx, e]) hd hn]
  have hi := imm.isLt
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 a - BitVec.setWidth 32 imm) = BitVec.ofNat 64 (a - c) := by
    apply BitVec.eq_of_toNat_eq; simp [hc, BitVec.toNat_sub]; omega
  rw [e2]

theorem k_x_b (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.setPC]

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem ctx_bnc {m : Memory} {st : MallocngState} (h : CtxRep m st) (i : Nat) (hi : i < 32) :
    BytesAt m (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) [st.bounces.getD i 0#8] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, _⟩ := h
  exact h15 i hi

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_K5
/-!
# q812 `nontrivial_free` (Brief S): `okay_to_free` dispatch, entry to `0x100b404`

`dHead`: from the entry with `self + mask = all` to the join points of `okay_to_free`'s first tests:
`0x100b7c8` (`sc > 47`), `0x100b3d8` (`sc < 48` and `maplen = 0`, or a one-slot group whose
`maplen·4096 − 16` is below the class stride: free, `if (g->next)` next), and `0x100b404` (the
`g->next != g` test). `RB`: the registers every join point keeps (`x3` mask, `x19` meta, `x21..`).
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

theorem c_ls32_lo : ∀ sc, sc < 7 →
    ConditionHolds .LS (fsub32 (BitVec.setWidth 64 (BitVec.ofNat 32 sc - BitVec.setWidth 32 0x007#12)) 31#64)
      = false := by decide

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_K17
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

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R2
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

open Q812CI (zz )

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
-- module Solutions.Q851L.Q812.NtFree_R35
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

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R38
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

theorem img_ne {S : BitVec 64} (hni : ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y)) {o : Nat} (ho : o < 40)
    {c : BitVec 64} (hc : ∀ j, j < 8 → InImage (c + BitVec.ofNat 64 j)) {j : Nat} (hj : j < 8) :
    S + BitVec.ofNat 64 o ≠ c + BitVec.ofNat 64 j := fun e => hni o ho (e ▸ hc j hj)

theorem e8 (S : BitVec 64) (j : Nat) : S + 8#64 + BitVec.ofNat 64 j = S + BitVec.ofNat 64 (8 + j) := off8 S j

theorem len8 {i : Nat} {v : BitVec 64} (hi : i < (leBytes64 v).length) : i < 8 := by
  simp [leBytes64] at hi; omega

/-- A word of a meta slot after the two stores to `M`, from the memory before them. -/
theorem JCR.keepM (J : JCR m M Pv N AH sc) {m3 : Memory} (W3 : Q772.Wrote (fun _ => True) m m3)
    {S : BitVec 64} (hS : MS S) {o : Nat} {w : BitVec 64} (ho : o + 8 ≤ 40) (hd : S ≠ M ∨ 16 ≤ o)
    (h : U64At m3 (S + BitVec.ofNat 64 o) w) :
    U64At ((m3.write64 M 0#64).write64 (M + 8#64) 0#64) (S + BitVec.ofNat 64 o) w := by
  have h1 := kw64 (W3.rwN J.r0) 0#64 (fun i hi j hj => by
    rw [add_ofNat_add]
    have := mne hS J.hM (o1 := o + i) (o2 := 0 + j) (by have := len8 hi; omega) (by omega) (by
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by omega))
    simpa using this) h
  have W4 := W3.trans (Q772.Wrote.w64 (A := fun _ => True) 0#64 (fun _ _ => trivial) (W3.rwN J.r0))
  exact kw64 (W4.rwN J.r8) 0#64 (fun i hi j hj => by
    rw [add_ofNat_add, e8]
    exact mne hS J.hM (by have := len8 hi; omega) (by omega) (by
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by omega))) h1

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

theorem JCR.W2 (J : JCR m M Pv N AH sc) : Q772.Wrote (fun _ => True) m (mD1 m Pv N) := by
  have W1 := Q772.Wrote.w64 (A := fun _ => True) N (fun _ _ => trivial) J.rP8
  exact W1.trans (Q772.Wrote.w64 (A := fun _ => True) Pv (fun _ _ => trivial) (W1.rwN J.rN))

theorem JCR.W3 (J : JCR m M Pv N AH sc) :
    Q772.Wrote (fun _ => True) m (if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N) := by
  by_cases h : M = AH
  · rw [if_pos h]
    exact J.W2.trans (Q772.Wrote.w64 (A := fun _ => True) N (fun _ _ => trivial) (J.W2.rwN (J.rA h)))
  · rw [if_neg h]; exact J.W2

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
-- module Solutions.Q851L.Q812.NtFree_R50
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

end Q812NF
end

section
-- module Solutions.Q851L.Q812.NtFree_R53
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
theorem SC.stk (c : SC env p s) (b : Bool) : StackOk p.stackLo (allocSlotStack p.sc) (s b) :=
  (c.pre b).2.2.2.2.2.2.2.2.1
theorem SC.sc48 (c : SC env p s) : p.sc < 48 := (c.pre false).2.2.2.2.2.2.2.2.2.2.2.1
theorem SC.fit (c : SC env p s) : p.req + 4 ≤ Mng.sizeClassStride p.sc :=
  (c.pre false).2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem SC.sp (c : SC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

theorem SC.os (c : SC env p s) : Arm64Ct.OsLowEq (s false).os (s true).os :=
  c.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2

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
open Q812CI (fa clM MX hgOf avOf fmOf hgOf_some avail_facts mextra_ex mrep_av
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
-- module Solutions.Q851L.Q851.AllocSlot_G
/-!
# q812 `alloc_slot` (Brief T): `try_avail` with `avail_mask = 0`, the entry and the lone full group

`0x100be60`–`0x100be70`: `stp x19, x20, [sp, #0x10]; stp x27, x28, [sp, #0x50];
ldr w4, [x2, #0x1c]; ldr x0, [x2, #8]; cbnz w4` (freed mask, `next`). Then
* `freed ≠ 0`: the rotation `0x100bec4` (`AvRot`, open);
* `freed = 0`, `next ≠ m`: `dequeue` of one of several groups (`AvDeqN`, open);
* `freed = 0`, `next = m` (the ring is `[g]`): `cmp; b.eq; str xzr, [x3, x1, lsl #3]; b;
  add x0, x22, #0x218; add x1, x23, #0xa; stp xzr, xzr, [x2]; ldr x2, [x0, x1, lsl #3];
  cbnz x2; b 0x100c0a4` → `alloc_group` with `o = some g` (`GrpCont`): proved here.

`avK_of hR hN : AvK k env`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub64)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa clM MX hgOf avOf fmOf hgOf_some sSt sBc si_len)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- A ring head whose `next` is itself is the ring's only member. -/
theorem ring_single {X : MallocngState} (hsi : StateInv X) {sc : Nat} (hsc : sc < 48) {g : GroupDesc}
    (hg : g ∈ X.groups) (hh : (X.activeRings.getD sc []).head? = some g.groupId)
    (hnx : g.nextMeta = g.metaAddr) : X.activeRings.getD sc [] = [g.groupId] := by
  have hl : sc < X.activeRings.length := by rw [si_len hsi]; exact hsc
  have hgd : X.activeRings.getD sc [] = X.activeRings[sc]'hl := by
    simp [List.getD_eq_getElem?_getD, hl]
  rw [hgd] at hh ⊢
  obtain ⟨d1, d2, d3, d4⟩ := Q812NF.si_ring hsi sc hl
  have hxr : g.groupId ∈ X.activeRings[sc]'hl := List.mem_of_mem_head? hh
  have hall : ∀ y ∈ X.activeRings[sc]'hl, y = g.groupId := by
    intro y hy
    obtain ⟨z, hz, hz1, -⟩ := d2 y hy
    have := Q812NF.ring_alone hsi hl hg hxr hnx hz (by rw [hz1]; exact hy)
    rw [← hz1, this]
  generalize X.activeRings[sc]'hl = R at d1 hh hall
  cases R with
  | nil => simp at hh
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases l with
    | nil => rfl
    | cons c l =>
      have e := hall c (by simp)
      have := (List.nodup_cons.1 d1).1
      exact absurd (by rw [e]; simp) this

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
open Q812CI (fa clM MX hgOf avOf fmOf hgOf_some avail_facts mextra_ex mrep_av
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
-- module Solutions.Q851L.Q851.AllocSlot_I
/-!
# q812 `alloc_slot` (Brief T): rotating an active ring (pure)

`try_avail` with the head group exhausted but with freed slots moves the head to `m->next`
(`*pm = m->next`): the pure ring `a :: l` becomes `l ++ [a]`.

* `rot1`, `rotSt`; `ringNext_rot`, `ringPrev_rot`, `ringOk_rot`, `si_rot`: `StateInv` is kept when
  the old head has `avail = 0` and `freed ≠ 0` (the condition on every non-head member);
* `ctx_ar`: the context's representation after the store of one `ctx.active[sc]` word;
* `mbody_ar`: `MBody` after stores into the context only (copy of `Q812CI.mbody_gen` for a change
  of the active rings);
* `rot_head`: the new head and its `meta` (`= m->next`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (hgOf si_len libc_ns)
open Q812Rq (fmeta)

theorem getD_rot {α : Type} (x : α) (L : List α) (d : α) {j : Nat} (hj : j < L.length + 1) :
    (L ++ [x]).getD j d = (x :: L).getD ((j + 1) % (L.length + 1)) d := by
  rcases Nat.lt_or_ge j L.length with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · have e : j = L.length := by omega
    subst e
    rw [Nat.mod_self]
    simp [List.getD_eq_getElem?_getD]

theorem mod_a {i n : Nat} (hi : i < n) : ((i + n - 1) % n + 1) % n = i := by
  by_cases h : i = 0
  · subst h
    have e1 : (0 + n - 1) % n = n - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (show n - 1 < n by omega)
    rw [e1, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have e1 : (i + n - 1) % n = i - 1 := by
      rw [show i + n - 1 = (i - 1) + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    rw [e1, show i - 1 + 1 = i by omega]; exact Nat.mod_eq_of_lt hi

theorem mod_b {i n : Nat} (hi : i < n) : ((i + 1) % n + n - 1) % n = i := by
  by_cases h : i + 1 < n
  · have e1 : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt (show i + 1 < n from h)
    rw [e1, show i + 1 + n - 1 = i + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hi
  · have e : i + 1 = n := by omega
    rw [e, Nat.mod_self, show 0 + n - 1 = i by omega]; exact Nat.mod_eq_of_lt hi

theorem ringNext_rot (x : BitVec 64) (L : List (BitVec 64)) {i : Nat} (hi : i < L.length + 1) :
    ringNext (L ++ [x]) i = ringNext (x :: L) ((i + 1) % (L.length + 1)) := by
  unfold ringNext
  have h1 : (L ++ [x]).isEmpty = false := by cases L <;> rfl
  have h2 : (x :: L).isEmpty = false := rfl
  rw [h1, h2]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_cons, List.length_nil]
  rw [getD_rot x L 0#64 (Nat.mod_lt _ (by omega))]

theorem ringPrev_rot (x : BitVec 64) (L : List (BitVec 64)) {i : Nat} (hi : i < L.length + 1) :
    ringPrev (L ++ [x]) i = ringPrev (x :: L) ((i + 1) % (L.length + 1)) := by
  unfold ringPrev
  have h1 : (L ++ [x]).isEmpty = false := by cases L <;> rfl
  have h2 : (x :: L).isEmpty = false := rfl
  rw [h1, h2]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_cons, List.length_nil]
  rw [getD_rot x L 0#64 (Nat.mod_lt _ (by omega))]
  congr 1
  rw [mod_a hi, mod_b hi]

theorem mem_rot1 {x : Nat} {R : List Nat} : x ∈ rot1 R ↔ x ∈ R := by
  cases R with
  | nil => rfl
  | cons a l => simp [rot1, or_comm]

/-- The ring invariant after a rotation. -/
theorem ringOk_rot {X : MallocngState} {sc a : Nat} {l : List Nat} (h : Q812NF.RingOk X sc (a :: l))
    (ha : ∀ y ∈ X.groups, y.groupId = a → y.availMask = 0#32 ∧ y.freedMask ≠ 0#32) :
    Q812NF.RingOk X sc (l ++ [a]) := by
  obtain ⟨d1, d2, d3, d4⟩ := h
  refine ⟨(List.perm_append_singleton a l).nodup_iff.2 d1,
    fun gid hg => d2 gid ((List.perm_append_singleton a l).mem_iff.1 hg), fun gid hg y hy e => ?_,
    fun i hi y hy e => ?_⟩
  · cases l with
    | nil => simp at hg
    | cons c l' =>
      simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.mem_append,
        List.mem_singleton] at hg
      rcases hg with hg | hg
      · exact d3 gid (by simp [hg]) y hy e
      · exact ha y hy (e.trans hg)
  · have hn : (l ++ [a]).length = l.length + 1 := by simp
    have hi' : i < l.length + 1 := by rw [← hn]; exact hi
    have hj : (i + 1) % (l.length + 1) < (a :: l).length := by
      simp only [List.length_cons]; exact Nat.mod_lt _ (by omega)
    have eg : (l ++ [a])[i]'hi = (a :: l)[(i + 1) % (l.length + 1)]'hj := by
      have := getD_rot a l 0 hi'
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj, Option.getD_some] at this
      exact this
    obtain ⟨p1, p2⟩ := d4 _ hj y hy (e.trans eg)
    have hm : (l ++ [a]).map (fmeta X) = (l.map (fmeta X)) ++ [fmeta X a] := by simp
    have hm' : (a :: l).map (fmeta X) = fmeta X a :: l.map (fmeta X) := rfl
    have hl : (l.map (fmeta X)).length = l.length := List.length_map _
    refine ⟨?_, ?_⟩
    · rw [p1, hm, hm', ringPrev_rot _ _ (by rw [hl]; exact hi'), hl]
    · rw [p2, hm, hm', ringNext_rot _ _ (by rw [hl]; exact hi'), hl]

theorem rot_get {st : MallocngState} {sc : Nat} (sc' : Nat)
    (h' : sc' < (rotSt st sc).activeRings.length) :
    (rotSt st sc).activeRings[sc']'h' =
      if sc = sc' then rot1 (st.activeRings.getD sc [])
      else st.activeRings[sc']'(by simpa [rotSt] using h') := by
  simp only [rotSt, List.getElem_set]

/-- `StateInv` after rotating ring `sc` whose head `a` is exhausted with freed slots. -/
theorem si_rot {st : MallocngState} (hsi : StateInv st) {sc : Nat} (hsc : sc < 48) {a : Nat}
    {l : List Nat} (hR : st.activeRings.getD sc [] = a :: l)
    (ha : ∀ y ∈ st.groups, y.groupId = a → y.availMask = 0#32 ∧ y.freedMask ≠ 0#32) :
    StateInv (rotSt st sc) := by
  have hl : sc < st.activeRings.length := by rw [si_len hsi]; exact hsc
  have hgd : st.activeRings[sc]'hl = a :: l := by
    rw [← hR]; simp [List.getD_eq_getElem?_getD, hl]
  have hR26 := Q812NF.si_ring hsi sc hl
  rw [hgd] at hR26
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  have key : ∀ x, x ∈ rot1 (st.activeRings.getD sc []) ↔ x ∈ st.activeRings[sc]'hl := fun x => by
    rw [hR, hgd]; exact mem_rot1
  have hmem : ∀ sc' (h' : sc' < (rotSt st sc).activeRings.length) x,
      x ∈ (rotSt st sc).activeRings[sc']'h' ↔ x ∈ st.activeRings[sc']'(by simpa [rotSt] using h') := by
    intro sc' h' x
    rw [rot_get sc' h']
    split
    · rename_i e; subst e
      exact key x
    · exact Iff.rfl
  refine ⟨i1, i2, i3, i4, i5, by simp [rotSt, i6], fun h0 => ?_, i8, i9, i10, i11, i12, i13, i14,
    i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, i25, fun sc' h' => ?_, ⟨i27.1, fun g hg hoff => ?_⟩,
    i28⟩
  · exfalso
    have := (i7 h0).2.2.2.2.2.2
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hsc] at hR
    simp at hR
  · show Q812NF.RingOk (rotSt st sc) sc' ((rotSt st sc).activeRings[sc']'h')
    rw [rot_get sc' h']
    split
    · rename_i e; subst e
      rw [hR]
      exact ringOk_rot (X := st) hR26 ha
    · exact i26 sc' _
  · refine i27.2 g hg ?_
    rcases hoff with h | h
    · exact Or.inl h
    · refine Or.inr (fun hs hm => h (by simpa [rotSt] using hs) ((hmem _ _ _).2 hm))

/-! ## The context after a store of `ctx.active[sc]` -/

theorem ctx_ar {m m' : Memory} (hp : PV m m') {st : MallocngState} {ar : List (List Nat)} {sc : Nat}
    (hsc : sc < 48)
    (hs : ∀ a, HeapStatic a ∧ ¬ ActB sc a → m'.read8 a = m.read8 a) (h : CtxRep m st)
    (hne : ∀ sc', sc' < 48 → sc' ≠ sc → ar.getD sc' [] = st.activeRings.getD sc' [])
    (hv : U64At m' (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc))
      (activeHeadMeta { st with activeRings := ar } sc)) :
    CtxRep m' { st with activeRings := ar } := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  have hact : ∀ sc', sc' < 48 → sc' ≠ sc →
      U64At m' (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc'))
        (activeHeadMeta { st with activeRings := ar } sc') := by
    intro sc' hsc' hne'
    have e : activeHeadMeta { st with activeRings := ar } sc' = activeHeadMeta st sc' := by
      unfold activeHeadMeta; rw [hne sc' hsc' hne']
    rw [e]
    refine bytesAt_tr hp hs ?_ (c12 sc' hsc')
    intro i hi
    simp only [len_leBytes64] at hi
    simp only [HeapStatic, ActB, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    refine ⟨by bv_omega, ?_⟩
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · bv_omega
    · bv_omega
  refine ⟨bytesAt_tr hp hs ?_ c1, bytesAt_tr hp hs ?_ c2, bytesAt_tr hp hs ?_ c3,
    bytesAt_tr hp hs ?_ c4, bytesAt_tr hp hs ?_ c5, bytesAt_tr hp hs ?_ c6, bytesAt_tr hp hs ?_ c7,
    bytesAt_tr hp hs ?_ c8, bytesAt_tr hp hs ?_ c9, bytesAt_tr hp hs ?_ c10,
    bytesAt_tr hp hs ?_ c11,
    fun sc' hsc' => if e : sc' = sc then (by subst e; exact hv) else hact sc' hsc' e,
    fun sc'' hsc'' => bytesAt_tr hp hs ?_ (c13 sc'' hsc''), fun i hi => bytesAt_tr hp hs ?_ (c14 i hi),
    fun i hi => bytesAt_tr hp hs ?_ (c15 i hi), bytesAt_tr hp hs ?_ c16,
    bytesAt_tr hp hs ?_ c17, bytesAt_tr hp hs ?_ c18, bytesAt_tr hp hs ?_ c19,
    bytesAt_tr hp hs ?_ c20⟩
  all_goals
    intro i hi
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, ActB, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    refine ⟨by bv_omega, ?_⟩
    bv_omega

/-- `MBody` after stores into the context only, for a change of the active rings. -/
theorem mbody_ar {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} {ar : List (List Nat)} (hsi : StateInv st)
    (hB : MBody env L st rs fl s) (hp : PV s.mem s'.mem)
    (hbrk : s'.os.brk = s.os.brk) (hbrkS : s'.os.brkStart = s.os.brkStart)
    (hrd : ∀ a, ¬ HeapStatic a → s'.mem.read8 a = s.mem.read8 a)
    (hctx : CtxRep s'.mem { st with activeRings := ar }) :
    MBody env L { st with activeRings := ar } rs fl s' := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := hB
  have hanon' : MAnon s' st := fun g hg hm i hi => by
    rw [Q812X3.isAnon_congr (hp _).2]; exact hanon g hg hm i hi
  have hreg : ∀ a, InMRegion st rs a → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha
    exact hrd a (fun hs => (hsep.1 a ha).2.2.2 (heapStatic_image hs))
  have hlibc : ∀ x j, x + j < 0x68 → s'.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
      s.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x j h =>
    hrd _ (libc_ns (libc_in j x h))
  have hmeta : ∀ a, InMetaArea st a → s'.mem.read8 a = s.mem.read8 a := fun a ha =>
    hreg a (Or.inr (Or.inl ha))
  refine ⟨?_, hsep, habs, ?_, ?_, hanon', fun a h => by rw [(hp a).1]; exact hom a h, hair,
    fun a h => by rw [(hp a).1]; exact hrm a h, hcnt, hfl, ?_, ?_⟩
  · obtain ⟨hctx0, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
    refine ⟨hctx, fun ma hma => metaAreaRep_tr hp hsi hmeta hma (hmas ma hma),
      fun i hi => freeMetaRep_tr hp hsi hmeta (List.getElem_mem hi) (hfree i hi),
      fun g hg => ?_, fun i hi => by rw [(hp _).1]; exact hav i hi,
      by rw [hbrk]; exact hb1, by rw [hbrkS]; exact hb2⟩
    have hwf := si_wf hsi g hg
    have F := gfacts hwf
    refine groupRep_tr hp F (fun y hy hn => ?_) (fun y hy => ?_) (hgroups g hg)
    · exact hreg _ (Or.inl (frame_noLive hsi hsep habs hg hy hn).2)
    · obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := hwf
      have hc := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hc
      rw [hmeq, add_ofNat_add]
      exact hmeta _ (inMeta_of hsi hma (by omega))
  · refine ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => ?_⟩⟩
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨isRw_tr hp x, y, z⟩
  · intro h0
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
      exact hrd _ (fun hs => (henv.2 auxv pairs.length 0 x1 hne).1 _ hin (heapStatic_image hs))
    have hr : ∀ y, y + 8 ≤ 16 * (pairs.length + 1) →
        readLe s'.mem (auxv + BitVec.ofNat 64 y) 8 = readLe s.mem (auxv + BitVec.ofNat 64 y) 8 := by
      intro y hy
      apply readLe_congr
      intro j hj
      rw [add_ofNat_add]; exact hsame _ (by omega)
    have hl8 : readLe s'.mem (libcAddr + 8#64) 8 = readLe s.mem (libcAddr + 8#64) 8 :=
      readLe_congr 8 _ (fun j hj => hlibc 8 j (by omega))
    refine ⟨rfl, ⟨⟨fun a ha => by rw [(hp a).1]; exact henv.1.1 a ha, ?_⟩, ?_⟩, auxv, pairs,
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
  · have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48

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

/-- The new head after a rotation. -/
theorem rot_head {st : MallocngState} (hsi : StateInv st) {sc : Nat} (hsc : sc < 48) {g : GroupDesc}
    (hg : g ∈ st.groups) {l : List Nat} (hR : st.activeRings.getD sc [] = g.groupId :: l) :
    ∃ m ∈ st.groups, hgOf (rotSt st sc) sc = some m ∧
      activeHeadMeta (rotSt st sc) sc = m.metaAddr ∧ m.metaAddr = g.nextMeta := by
  have hl : sc < st.activeRings.length := by rw [si_len hsi]; exact hsc
  have hgd : st.activeRings[sc]'hl = g.groupId :: l := by
    rw [← hR]; simp [List.getD_eq_getElem?_getD, hl]
  obtain ⟨d1, d2, d3, d4⟩ := Q812NF.si_ring hsi sc hl
  have hids := si_ids hsi
  have hX : (rotSt st sc).activeRings.getD sc [] = l ++ [g.groupId] := by
    simp [rotSt, List.getD_eq_getElem?_getD, hl, hgd, rot1]
  have hn := (d4 0 (by rw [hgd]; simp) g hg (by simp [hgd])).2
  rw [hgd] at hn
  -- the new head's id
  obtain ⟨c, hc, hcR, hcN⟩ : ∃ c, (l ++ [g.groupId]).head? = some c ∧
      c ∈ st.activeRings[sc]'hl ∧ g.nextMeta = fmeta st c := by
    cases l with
    | nil =>
      refine ⟨g.groupId, rfl, by rw [hgd]; simp, ?_⟩
      rw [hn]; simp [ringNext]
    | cons c l' =>
      refine ⟨c, rfl, by rw [hgd]; simp, ?_⟩
      rw [hn]
      simp only [ringNext, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, if_false,
        List.length_cons]
      rw [Nat.mod_eq_of_lt (by omega)]
      rfl
  obtain ⟨m, hm, hmid, -⟩ := d2 c hcR
  have hfind : st.groups.find? (fun x => x.groupId == c) = some m := by
    cases hf : st.groups.find? (fun x => x.groupId == c) with
    | none =>
      have := List.find?_eq_none.1 hf m hm
      simp [hmid] at this
    | some z =>
      have hz := List.mem_of_find?_eq_some hf
      have e := List.find?_some hf
      simp only [beq_iff_eq] at e
      rw [nodup_map_inj hids hz hm (e.trans hmid.symm)]
  have hfm : fmeta st c = m.metaAddr := by rw [← hmid]; exact Q812NF.fmeta_mem hids hm
  refine ⟨m, hm, ?_, ?_, by rw [hcN, hfm]⟩
  · unfold hgOf; rw [hX, hc]; exact hfind
  · unfold activeHeadMeta; rw [hX, hc]; dsimp only; rw [show (rotSt st sc).groups = st.groups from rfl,
      hfind]

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_K
/-!
# q812 `alloc_slot` (Brief T): a rotation inside `try_avail` (generic)

`avS_rot`: from an `AvS` state whose ring `sc` is `m :: l` with every member exhausted with freed
slots, the store `ctx.active[sc] := m->next` gives the `AvS` state of `rotSt X sc` (written bytes
`HW ∨ ActB sc`); the new head and the ring condition carry over (`rot_ring`).
Used by the skip of a fully-free group (`0x100bf58`) and the move to the next group
(`0x100bf10`).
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

theorem ActB.hs {sc : Nat} (hsc : sc < 48) {a : BitVec 64} (ha : ActB sc a) : HeapStatic a := by
  simp only [HeapStatic, ActB, InRange, mallocCtxAddr] at ha ⊢
  left; bv_omega

theorem actB_in {sc : Nat} (hsc : sc < 48) :
    Q772.InSet (ActB sc) (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) 8 := by
  intro i hi
  simp only [ActB, InRange, mallocCtxAddr]
  bv_omega

/-- The ring after the rotation: the head moves to `m->next`, every member still exhausted. -/
theorem rot_ring {X : MallocngState} (hsi : StateInv X) {sc : Nat} (hsc : sc < 48) {m : GroupDesc}
    (hm : m ∈ X.groups) (hhm : hgOf X sc = some m) (hR : RingEx X sc) :
    StateInv (rotSt X sc) ∧ RingEx (rotSt X sc) sc ∧
      ∃ m' ∈ X.groups, hgOf (rotSt X sc) sc = some m' ∧
        activeHeadMeta (rotSt X sc) sc = m'.metaAddr ∧ m'.metaAddr = m.nextMeta := by
  have hhead := hgOf_head hhm
  obtain ⟨l, hRl⟩ : ∃ l, X.activeRings.getD sc [] = m.groupId :: l := by
    cases e : X.activeRings.getD sc [] with
    | nil => rw [e] at hhead; simp at hhead
    | cons a l => rw [e] at hhead; simp at hhead; exact ⟨l, by rw [hhead]⟩
  have hids := si_ids hsi
  have ha : ∀ y ∈ X.groups, y.groupId = m.groupId → y.availMask = 0#32 ∧ y.freedMask ≠ 0#32 :=
    fun y hy e => hR y hy (by rw [hRl, e]; simp)
  refine ⟨si_rot hsi hsc hRl ha, fun y hy hyR => hR y hy ?_, rot_head hsi hsc hm hRl⟩
  have hl : sc < X.activeRings.length := by rw [si_len hsi]; exact hsc
  have hX : (rotSt X sc).activeRings.getD sc [] = rot1 (X.activeRings.getD sc []) := by
    simp [rotSt, List.getD_eq_getElem?_getD, hl]
  rw [hX] at hyR
  exact mem_rot1.1 hyR

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The `AvS` state after `ctx.active[sc] := m->next`. -/
theorem avS_rot (c : SC env p s) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : AvS env p s X HW M) {m : GroupDesc} (hm : m ∈ X.groups) (hhm : hgOf X p.sc = some m)
    (hR : RingEx X p.sc) :
    AvS env p s (rotSt X p.sc) (fun a => HW a ∨ ActB p.sc a)
      (fun b => (M b).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) m.nextMeta) := by
  have hsc := c.sc48
  obtain ⟨hsi', hR', m', hm', hhm', hahm, hmN⟩ := rot_ring A.si hsc hm hhm hR
  have rA : ∀ b, Q772.RwN (M b) (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 8 := fun b =>
    Q812C.rwN_of (((A.body b).1.1).2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc) 8 (by simp [leBytes64])
  have WM : ∀ b, Q772.Wrote (ActB p.sc) (M b)
      ((M b).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) m.nextMeta) :=
    fun b => Q772.Wrote.w64 _ (actB_in hsc) (rA b)
  have hpv : ∀ b, PV (M b)
      ((M b).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) m.nextMeta) :=
    fun b a => ⟨(WM b).perm a, (WM b).vm a⟩
  have hFAo : ∀ b a, FA (aB (s false).sp) a → env.others a ∧ ¬ InImage a := fun b a h => c.faOth b h
  refine ⟨hsi', A.mx, A.net, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b a ha => ?_,
    fun a ha hi => ?_, fun a ha => ?_, A.low.w64 _ _, fun b => ?_, fun a h => A.reg a h⟩
  · exact mbody_ar A.si (A.body b) (hpv b) rfl rfl
      (fun a hs => (WM b).rd a (fun hA => hs (hA.hs hsc)))
      (ctx_ar (hpv b) hsc (fun a ha => (WM b).rd a ha.2) (A.body b).1.1
        (fun sc' hsc' hne => by simp [rotSt, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hne])
        (by
          show U64At _ _ (activeHeadMeta (rotSt X p.sc) p.sc)
          rw [hahm, hmN]; exact Q812AM3.u64_w64 (rA b)))
  · exact anl_vm (s := { s b with mem := M b }) (fun a => (WM b).vm a) rfl rfl (A.anl b)
  · exact ((A.wr b).mono (fun a h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))).trans
      ((WM b).mono (fun a h => Or.inr (Or.inr h)))
  · have hfrd : ∀ i, i < 12 →
        ((M b).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) m.nextMeta).read64
          (fa (aB (s false).sp) i) = (M b).read64 (fa (aB (s false).sp) i) := fun i hi =>
      Q772.read64_congr (P := FA (aB (s false).sp))
        (fun a ha => (WM b).rd a (fun hA => (hFAo b a ha).2 (heapStatic_image (hA.hs hsc))))
        _ (fun j hj => fa_inSetA _ i hi j hj)
    unfold FR
    rw [hfrd 0 (by decide), hfrd 1 (by decide), hfrd 4 (by decide), hfrd 5 (by decide),
      hfrd 6 (by decide), hfrd 7 (by decide), hfrd 8 (by decide), hfrd 9 (by decide)]
    exact A.fr b
  · rcases ha with ha | ha
    · exact A.hwrw b a ha
    · exact Q812AM3.ctx_rw (c.mb b).1.1 (ha.hs hsc)
  · rcases ha with ha | ha
    · exact A.hwimg a ha hi
    · exact ha.hs hsc
  · rcases ha with ha | ha
    · exact A.hwfp a ha
    · exact Or.inr (ha.hs hsc)
  · exact Q812CI.mgrow_congr (A.grow b) rfl (fun _ => rfl) rfl (fun a => (WM b).perm a)

/-- `FR2` after the store. -/
theorem fr2_rot (c : SC env p s) (b : Bool) {m : Memory} (hF : FR2 m (s b) (aB (s false).sp))
    (hr : Q772.RwN m (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 8) (V : BitVec 64) :
    FR2 (m.write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) V) (s b)
      (aB (s false).sp) := by
  have hsc := c.sc48
  have WM := Q772.Wrote.w64 (m := m) V (actB_in hsc) hr
  have hfrd : ∀ i, i < 12 →
      (m.write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) V).read64
        (fa (aB (s false).sp) i) = m.read64 (fa (aB (s false).sp) i) := fun i hi =>
    Q772.read64_congr (P := FA (aB (s false).sp))
      (fun a ha => WM.rd a (fun hA => (c.faOth b ha).2 (heapStatic_image (hA.hs hsc))))
      _ (fun j hj => fa_inSetA _ i hi j hj)
  unfold FR2
  rw [hfrd 2 (by decide), hfrd 3 (by decide), hfrd 10 (by decide), hfrd 11 (by decide)]
  exact hF

end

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
open Q812NF (zF8_toNat b5_of x_tbzF5 c_eqF awc32_m1' actM k_x_b)

theorem rd1 (w : BitVec 5 → BitVec 64) (a b c d e f : BitVec 64) :
    upd (upd (upd (upd (upd (upd w 1#5 a) 0#5 b) 4#5 c) 3#5 d) 0#5 e) 0#5 f 1#5 = a := by
  simp [upd]

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- `GR` only reads `x19` and up. -/
theorem gr_of {u : State} {B : BitVec 64} {sc req : Nat} {w w' : BitVec 5 → BitVec 64}
    (h : GR u B sc req w) (e : ∀ j : BitVec 5, 19 ≤ j.toNat → w' j = w j) : GR u B sc req w' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨(e _ (by decide)).trans a1, (e _ (by decide)).trans a2, (e _ (by decide)).trans a3,
    (e _ (by decide)).trans a4, (e _ (by decide)).trans a5, fun j hj => (e j ?_).trans (a6 j hj)⟩
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem lo_ne {j : BitVec 5} (hj : 19 ≤ j.toNat) :
    j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; simp at hj)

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
  rw [← nodup_map_inj (si_ids hsi) hg hm hgid]; exact hgsc

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_M
/-!
# q812 `alloc_slot` (Brief T): `try_avail`'s activation test, `0x100beec` to `0x100bf2c`

`act = (2 << m->mem->active_idx) - 1`; `tst act, freed`:
* nonzero: on to `activate_group` (`0x100bf2c`, the obligation `AvActv`);
* zero, `m->next != m`: `*pm = m->next` (the ring rotated, `avS_rot`), then `0x100bf2c`; the new
  head has `act & freed ≠ 0` (`nz_next`: at most one group of a size class is partly active);
* zero, `m->next == m`: the extension of `active_idx` (`0x100bf74`, the obligation `AvExt`).

`avChk_of hA hE : AvChk k env`.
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
open Q812NF (zF8_toNat b5_of x_tbzF5 c_eqF awc32_m1' actM k_x_b all_ones32)

theorem act_full {ai : Nat} {F : BitVec 32} (h : ai < 32) (hF : F.toNat < 2 ^ (ai + 1)) :
    actM ai &&& F = F := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, all_ones32 ai h, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hF]

theorem ai_mod {B : BitVec 8} {n : Nat} (h : B &&& 0x1f#8 = BitVec.ofNat 8 (n % 32)) :
    B.toNat % 32 = n % 32 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (0x1f % 2 ^ 8 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h1
  omega

/-- A group of the ring whose active range has no freed slot is the one partly active group. -/
theorem nz_next {Y : MallocngState} (hsi : StateInv Y) {sc : Nat} (hsc : sc < 48) {m m' : GroupDesc}
    (hm : m ∈ Y.groups) (hm' : m' ∈ Y.groups) (hmsc : m.sc = sc) (hm'sc : m'.sc = sc)
    (hmF : m.freedMask ≠ 0#32) (hm'F : m'.freedMask ≠ 0#32)
    (hz : actM m.activeIdx &&& m.freedMask = 0#32) (hne : m'.metaAddr ≠ m.metaAddr) :
    actM m'.activeIdx &&& m'.freedMask ≠ 0#32 := by
  intro hz'
  obtain ⟨-, -, -, -, -, hli, hai, -, -, -, -, -, -, -, -, -, -, -, -, -, hfl, -, huq, -⟩ :=
    si_wf hsi m hm
  obtain ⟨-, -, -, -, -, hli', hai', -, -, -, -, -, -, -, -, -, -, -, -, -, hfl', -, -, -⟩ :=
    si_wf hsi m' hm'
  have p1 : m.activeIdx < m.lastIdx := by
    rcases Nat.lt_or_eq_of_le hai with h | h
    · exact h
    · rw [h, act_full hli hfl] at hz; exact absurd hz hmF
  have p2 : m'.activeIdx < m'.lastIdx := by
    rcases Nat.lt_or_eq_of_le hai' with h | h
    · exact h
    · rw [h, act_full hli' hfl'] at hz'; exact absurd hz' hm'F
  have e := huq (by omega) p1 m' hm' (by rw [hm'sc, hmsc]) p2
  rw [nodup_map_inj (si_ids hsi) hm' hm e] at hne
  exact hne rfl

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_N
/-!
# q812 `alloc_slot` (Brief T): `finalS`, `finS`, `claimTail` for any base state `E`

Copies of `finalS` (A), `finS` (F) and `claimTail` (H) whose final `SV` is relative to a state
`E b` that agrees with `s b` but for `exclFails` (the same in both runs): the states after
`activate_group`'s exclusive loop.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa clM MX hgOf avOf fmOf hgOf_some avail_facts mextra_ex mrep_av
  claim_eq mbody_cl clS lsb_ctz anl_vm AvB avB_in avb_of u32At_w32 si_init mrep_congr libc3_img ML)

section
variable {k : State → State} {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- `QS` at a return. -/
theorem finalSE (c : SC env p s) {E : Bool → State}
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails) {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState} (w : MOut)
    (hT : ∀ b, Q812L2.SV (E b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (O b))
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
    · rw [(hT false).vregs, (hT true).vregs, (hE false).1, (hE true).1]
      simp only [mSecOut, Arm64Ct.Secrets.afterCall, not_or, Decidable.not_not] at hi
      exact lvl i hi.1
    · rw [(hT false).mem, (hT true).mem]; exact hpe a
    · rw [(hT false).mem, (hT true).mem]; exact hve a
    · rw [(hT false).mem, (hT true).mem]; exact hML a ha
    · rw [(hT false).sp, (hT true).sp]; exact lsp
    · rw [(hT false).pc, (hT true).pc]; exact lr 30 (c.sec false).2.1
    · rw [(hT false).tp, (hT true).tp, (hE false).2.1, (hE true).2.1]; exact ltp
    · rw [(hT false).fpsr, (hT true).fpsr, (hE false).2.2, (hE true).2.2]; exact lfp
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact hEx
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os]; exact hos
  · have h := hT b
    refine ⟨⟨h.tp.trans (hE b).2.1, fun a ha => ?_, fun a ha => ?_⟩, by rw [h.dit, c.dit b], hpost b⟩
    · rw [h.mem]; exact ⟨(himg b a ha).1, (himg b a ha).2.1⟩
    · rw [h.mem]
      exact (himg b a (Q812W2.img_frozen ha)).2.2
        (fun hs => Q812AM3.heapStatic_not_frozen hs ha)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_O
/-!
# q812 `alloc_slot` (Brief T): the activated state `acS`

`activate_group(m)`: `avail = act & freed`, `freed &= ~act` with `act = (2 << active_idx) - 1`.
`acS st gid` (`map acG`): the group `gid` so activated; every other field of every group is the
same, so the regions, user blocks, counts and `meta` addresses carry over (copies of `CoreImplQ`'s
lemmas for `clS`), and `StateInv`, `MExtraInv`, `NoEmptyTrimmed` hold when the group had
`avail = 0` and heads its ring (`si_ac`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (clS clG)
open Q812NF (actM)

theorem fmeta_ac (st : MallocngState) (gid : Nat) (i : Nat) :
    Q812Rq.fmeta (acS st gid) i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups.map (acG gid)).find? _ with
    | some x => x.metaAddr | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x => x.groupId == i) ∘ acG gid) = (fun x => x.groupId == i) := by
    funext x; rfl
  rw [this]
  cases st.groups.find? (fun x => x.groupId == i) with
  | none => rfl
  | some x => rfl

theorem activeHead_ac (st : MallocngState) (gid : Nat) (sc : Nat) :
    activeHeadMeta (acS st gid) sc = activeHeadMeta st sc := by
  have := fmeta_ac st gid
  unfold Q812Rq.fmeta at this
  unfold activeHeadMeta
  show (match (st.activeRings.getD sc []).head? with
    | none => 0#64
    | some gid' => match (st.groups.map (acG gid)).find? (fun g : GroupDesc => g.groupId == gid') with
      | some g => g.metaAddr | none => 0#64) = _
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i => exact this i


section
variable {gid : Nat} {x : GroupDesc}

theorem acG_id : (acG gid x).groupId = x.groupId := rfl
theorem acG_addr : (acG gid x).groupAddr = x.groupAddr := rfl
theorem acG_mp : (acG gid x).mapPages = x.mapPages := rfl
theorem acG_meta : (acG gid x).metaAddr = x.metaAddr := rfl
theorem acG_phys : (acG gid x).physBytes = x.physBytes := by
  unfold GroupDesc.physBytes; rw [acG_mp]
end

theorem mem_ac {st : MallocngState} {gid : Nat} {y : GroupDesc} (hy : y ∈ (acS st gid).groups) :
    ∃ x ∈ st.groups, acG gid x = y := List.mem_map.1 hy

theorem ac_mem {st : MallocngState} {gid : Nat} {x : GroupDesc} (hx : x ∈ st.groups) :
    acG gid x ∈ (acS st gid).groups := List.mem_map_of_mem hx

theorem top_ac {st : MallocngState} {gid : Nat} {a : BitVec 64} :
    InTopGroup (acS st gid) a ↔ InTopGroup st a := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := mem_ac hy
    rw [acG_mp, acG_addr] at *
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨_, ac_mem hx, by rw [acG_mp]; exact h1, by rw [acG_mp, acG_addr]; exact h2⟩

theorem reg_ac {st : MallocngState} {gid : Nat} {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion (acS st gid) rs a ↔ InMRegion st rs a := by
  unfold InMRegion; rw [top_ac]; exact Iff.rfl

theorem msep_ac {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {gid : Nat} :
    MSep env (acS st gid) rs ↔ MSep env st rs := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_ac.2 ha), fun x1 hx1 x2 hx2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_ac.2 ha), h4, h5, h6, h7, h8⟩
    have := h2 _ (ac_mem hx1) _ (ac_mem hx2) (by rw [acG_mp]; exact p1) (by rw [acG_mp]; exact p2)
      (by rw [acG_id, acG_id]; exact hid) a (by rw [acG_mp, acG_addr]; exact r1)
    rw [acG_mp, acG_addr] at this; exact this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_ac.1 ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_ac.1 ha), h4, h5, h6, h7, h8⟩
    obtain ⟨x1, hx1, rfl⟩ := mem_ac hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_ac hy2
    rw [acG_mp] at p1 p2; rw [acG_id, acG_id] at hid; rw [acG_mp, acG_addr] at r1 ⊢
    exact h2 x1 hx1 x2 hx2 p1 p2 hid a r1

theorem ub_ac (st : MallocngState) (gid : Nat) : userBlocks (acS st gid) = userBlocks st := by
  rw [Q812Rq.ub_eq, Q812Rq.ub_eq]
  show List.flatMap Q812Rq.UB (st.groups.map _) = _
  rw [List.flatMap_map]
  rfl

theorem mabs_ac {st : MallocngState} {gid : Nat} {L : Live} :
    MAbs (acS st gid) L ↔ MAbs st L := by
  unfold MAbs; rw [ub_ac]

theorem manon_ac {s : State} {st : MallocngState} {gid : Nat} :
    MAnon s (acS st gid) ↔ MAnon s st := by
  constructor
  · intro h x hx hm i hi
    have := h _ (ac_mem hx) (by rw [acG_mp]; exact hm) i (by rw [acG_mp]; exact hi)
    rwa [acG_addr] at this
  · intro h y hy hm i hi
    obtain ⟨x, hx, rfl⟩ := mem_ac hy
    rw [acG_mp] at hm hi; rw [acG_addr]
    exact h x hx hm i hi

theorem mPhys_ac (st : MallocngState) (gid : Nat) : mPhys (acS st gid) = mPhys st := by
  unfold mPhys
  show 4096 * st.metaAreas.length + ((st.groups.map (acG gid)).map GroupDesc.physBytes).sum = _
  rw [List.map_map, show (GroupDesc.physBytes ∘ acG gid) = GroupDesc.physBytes from
    funext (fun x => acG_phys)]

theorem len_ac (st : MallocngState) (gid : Nat) :
    (acS st gid).groups.length = st.groups.length := by
  unfold acS; simp

theorem metas_ac (st : MallocngState) (gid : Nat) :
    (acS st gid).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
  unfold acS; rw [List.map_map]; exact List.map_congr_left (fun x _ => acG_meta)

theorem flight_ac {st : MallocngState} {gid : Nat} {fl : List (BitVec 64)} :
    FlightOk (acS st gid) fl ↔ FlightOk st fl := by
  unfold FlightOk; rw [metas_ac]; exact Iff.rfl

theorem mstart_ac {env : HeapEnv} {L : Live} {s : State} {st : MallocngState} {gid : Nat} :
    MStart env L (acS st gid) s ↔ MStart env L st s := Iff.rfl

/-- `MBody` of `st` and of its activated state with the same memory facts, apart from `MRep`. -/
theorem mbody_ac {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s : State} {gid : Nat} :
    MBody env L (acS st gid) rs fl s ↔
      MRep s (acS st gid) ∧ MSep env st rs ∧ MAbs st L ∧ HeapLive env L s ∧ MStart env L st s ∧
      MAnon s st ∧ OthersMapped env s ∧ AvailInReserve st rs ∧ RegionsMapped s st rs ∧
      101 * st.metaAreas.length = st.groups.length + st.freeMetaRing.length + st.availMetaCount + fl.length ∧
      FlightOk st fl ∧
      s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 := by
  unfold MBody
  rw [msep_ac, mabs_ac, mstart_ac, manon_ac, flight_ac, len_ac]
  exact Iff.rfl


/-- The activated state's invariants. -/
theorem si_ac {X : MallocngState} (hsi : StateInv X) {gid : Nat}
    (hav : ∀ x ∈ X.groups, x.groupId = gid → x.availMask = 0#32)
    (hin : ∀ x ∈ X.groups, x.groupId = gid →
      x.sc < 48 ∧ ∀ h : x.sc < X.activeRings.length, gid ∈ X.activeRings[x.sc]'h)
    (hd1 : ∀ sc (h : sc < X.activeRings.length), gid ∉ (X.activeRings[sc]'h).drop 1) :
    StateInv (acS X gid) := by
  have hring := fun sc h => Q812NF.si_ring hsi sc h
  have hfm : Q812Rq.fmeta (acS X gid) = Q812Rq.fmeta X := funext (fmeta_ac X gid)
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  have hwf : ∀ y ∈ (acS X gid).groups, GroupWf (acS X gid) y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_ac hy
    have hw := i24 x hx
    have hli : x.lastIdx < 32 := hw.2.2.2.2.2.1
    have hai : x.activeIdx ≤ x.lastIdx := hw.2.2.2.2.2.2.1
    have hand0 := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ha0 := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hf0 := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hfb0 := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hback : ∀ g2 ∈ (acS X gid).groups, ∃ z ∈ X.groups, z.groupId = g2.groupId ∧
        z.sc = g2.sc ∧ z.activeIdx = g2.activeIdx ∧ z.lastIdx = g2.lastIdx := fun g2 hg2 => by
      obtain ⟨z, hz, rfl⟩ := mem_ac hg2; exact ⟨z, hz, rfl, rfl, rfl, rfl⟩
    have hfwd : ∀ cg ∈ X.groups, cg.mapPages = 0 → ∃ cg' ∈ (acS X gid).groups,
        cg'.groupId = cg.groupId ∧ cg'.sc = cg.sc ∧ cg'.mapPages = cg.mapPages ∧
        cg'.parentSlot = cg.parentSlot ∧ cg'.nestingDepth = cg.nestingDepth ∧
        cg'.groupAddr = cg.groupAddr ∧ cg'.nestedBytes = cg.nestedBytes := fun cg hcg _ =>
      ⟨acG gid cg, ac_mem hcg, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases hc : x.groupId = gid
    · have ea : (acG gid x).availMask = actM x.activeIdx &&& x.freedMask := if_pos hc
      have ef : (acG gid x).freedMask = x.freedMask &&& (0#32 - 2#32 <<< x.activeIdx) := if_pos hc
      show GroupWf (acS X gid) { x with prevMeta := x.prevMeta, nextMeta := x.nextMeta, availMask := (acG gid x).availMask, freedMask := (acG gid x).freedMask }
      rw [ea, ef]
      refine Q812NF.wf_upd hw rfl rfl rfl ?_ (Q812NF.act_and (by omega)) (Q812NF.act_lt (by omega))
        (Nat.lt_of_le_of_lt Q812NF.act_le hf0)
        (fun j h1 h2 => by rw [Q812NF.act_hi (by omega) h1]; exact hfb0 j h1 h2)
        (fun h => Or.inr (Q812NF.act_nz (by omega) h)) hback hfwd
      rw [Q812NF.act_or (by omega), hav x hx hc, BitVec.zero_or]
    · have ea : (acG gid x).availMask = x.availMask := if_neg hc
      have ef : (acG gid x).freedMask = x.freedMask := if_neg hc
      show GroupWf (acS X gid) { x with prevMeta := x.prevMeta, nextMeta := x.nextMeta, availMask := (acG gid x).availMask, freedMask := (acG gid x).freedMask }
      rw [ea, ef]
      exact Q812NF.wf_upd hw rfl rfl rfl rfl hand0 ha0 hf0 hfb0 id hback hfwd
  refine ⟨i1, i2, i3, i4, i5, i6, fun h0 => ?_, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18,
    i19, i20, ?_, ?_, fun m hm => ?_, hwf, ?_, fun sc h => ?_, ⟨?_, fun y hy hoff => ?_⟩,
    ⟨i28.1, fun y hy h0 => ?_, fun y hy h1 h2 h3 => ?_, fun y hy h1 => ?_⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := i7 h0
    refine ⟨a1, a2, a3, a4, a5, ?_, a7⟩
    show X.groups.map (acG gid) = []
    rw [a6]; rfl
  · show ((X.groups.map (acG gid)).map GroupDesc.groupId).Nodup
    rw [List.map_map]; exact i21
  · rw [metas_ac]; exact i22
  · rw [metas_ac]; exact i23 m hm
  · intro y hy pid pidx hp
    obtain ⟨x, hx, rfl⟩ := mem_ac hy
    obtain ⟨pg, hpg, e, h, preq, off, hs⟩ := i25 x hx pid pidx hp
    exact ⟨acG gid pg, ac_mem hpg, e, h, preq, off, hs⟩
  · obtain ⟨r1, r2, r3, r4⟩ := hring sc h
    show Q812NF.RingOk (acS X gid) sc (X.activeRings[sc]'h)
    refine ⟨r1, fun g' hg' => ?_, fun g' hg' y hy e => ?_, fun i hi y hy e => ?_⟩
    · obtain ⟨x, hx, e1, e2⟩ := r2 g' hg'
      exact ⟨acG gid x, ac_mem hx, e1, e2⟩
    · obtain ⟨x, hx, rfl⟩ := mem_ac hy
      have hne : x.groupId ≠ gid := fun e' => hd1 sc h (by rw [← e', show x.groupId = g' from e]; exact hg')
      have ea : (acG gid x).availMask = x.availMask := if_neg hne
      have ef : (acG gid x).freedMask = x.freedMask := if_neg hne
      rw [ea, ef]; exact r3 g' hg' x hx e
    · obtain ⟨x, hx, rfl⟩ := mem_ac hy
      rw [hfm]; exact r4 i hi x hx e
  · show ((X.groups.map (acG gid)).flatMap userAllocIds).Nodup
    rw [List.flatMap_map]; exact i27.1
  · obtain ⟨x, hx, rfl⟩ := mem_ac hy
    by_cases hc : x.groupId = gid
    · exfalso
      obtain ⟨h48, hr⟩ := hin x hx hc
      rcases hoff with h | h
      · exact absurd (show x.sc ≥ 48 from h) (by omega)
      · have hl : x.sc < X.activeRings.length := by rw [i6]; exact h48
        exact h hl (by show x.groupId ∈ _; rw [hc]; exact hr hl)
    · have ea : (acG gid x).availMask = x.availMask := if_neg hc
      have ef : (acG gid x).freedMask = x.freedMask := if_neg hc
      rw [ea, ef]; exact i27.2 x hx hoff
  · obtain ⟨x, hx, rfl⟩ := mem_ac hy; exact i28.2.1 x hx h0
  · obtain ⟨x, hx, rfl⟩ := mem_ac hy; exact i28.2.2.1 x hx h1 h2 h3
  · obtain ⟨x, hx, rfl⟩ := mem_ac hy; exact i28.2.2.2 x hx h1

theorem mx_ac {X : MallocngState} (h : MExtraInv X) (gid : Nat) : MExtraInv (acS X gid) := by
  refine ⟨fun y hy he => ?_, fun y1 hy1 y2 hy2 e1 e2 e => ?_, fun y hy h48 => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_ac hy; exact h.1 x hx he
  · obtain ⟨x1, hx1, rfl⟩ := mem_ac hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_ac hy2
    exact h.2.1 x1 hx1 x2 hx2 e1 e2 e
  · obtain ⟨x, hx, rfl⟩ := mem_ac hy; exact h.2.2 x hx h48

theorem net_ac {X : MallocngState} (h : NoEmptyTrimmed X) (gid : Nat) : NoEmptyTrimmed (acS X gid) := by
  intro y hy ht
  obtain ⟨x, hx, rfl⟩ := mem_ac hy
  exact h x hx ht

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_P
/-!
# q812 `alloc_slot` (Brief T): `MRep` of the activated state

`MkB M`: the 8 mask bytes `M + 24 .. M + 31` of the `meta` `M` (`avail_mask`, `freed_mask`).
Copies of `CoreImplA`'s lemmas for the claim's `avail_mask` write (`AvB`), widened to both masks:
`mrep_ac`: `MRep` of `acS st gid` after a write confined to the group's mask bytes that stores the
activated masks.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (page_eq meta_geom grp_meta si_metas fp_noMeta)

theorem acG_ne {gid : Nat} {x : GroupDesc} (h : x.groupId ≠ gid) : acG gid x = x := by
  unfold acG; rw [if_neg h, if_neg h]

/-- An `avail_mask` byte of `M` is byte `y < 40` of the `meta` record `M'` only if `M' = M`. -/
theorem mkB_meta {st : MallocngState} (hsi : StateInv st) {M M' a : BitVec 64}
    (hM : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (hM' : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M' = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (ha : MkB M a) {y : Nat} (hy : y < 40) (e : a = M' + BitVec.ofNat 64 y) : M' = M := by
  obtain ⟨ma, -, k, hk, rfl, p1, q1⟩ := hM
  obtain ⟨ma', -, k', hk', rfl, p2, q2⟩ := hM'
  obtain ⟨j, hj, rfl⟩ := ha
  rw [add_ofNat_add, add_ofNat_add] at e
  obtain ⟨eb, eo⟩ := page_eq p1 p2 q1 q2 (by omega) (by omega) e
  rw [eb]; congr 2; omega

/-- An `avail_mask` byte is no `meta_area` header byte. -/
theorem mkB_hdr {st : MallocngState} (hsi : StateInv st) {M a : BitVec 64}
    (hM : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (ha : MkB M a) {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 24)
    (e : a = ma.base + BitVec.ofNat 64 y) : False := by
  obtain ⟨ma1, -, k, hk, rfl, p1, q1⟩ := hM
  obtain ⟨j, hj, rfl⟩ := ha
  have := si_metaAreas hsi ma hma
  unfold PURE_USER_VA_LIMIT at this
  rw [add_ofNat_add] at e
  obtain ⟨-, eo⟩ := page_eq p1 this.2.1 q1 this.2.2.2.1 (by omega) (by omega) e
  omega

/-- An `avail_mask` byte is no byte of a free `meta`'s two links. -/
theorem mkB_free {st : MallocngState} (hsi : StateInv st) {M a : BitVec 64}
    (hM : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (ha : MkB M a) {f : BitVec 64} (hf : f ∈ st.freeMetaRing) {y : Nat} (hy : y < 16)
    (e : a = f + BitVec.ofNat 64 y) : False := by
  obtain ⟨ma1, -, k, hk, rfl, p1, q1⟩ := hM
  obtain ⟨ma', -, k', hk', rfl, p2, q2⟩ := meta_geom hsi (si_freeMeta hsi f hf).2
  obtain ⟨j, hj, rfl⟩ := ha
  rw [add_ofNat_add, add_ofNat_add] at e
  obtain ⟨-, eo⟩ := page_eq p1 p2 q1 q2 (by omega) (by omega) e
  omega

/-- An `avail_mask` byte lies in a `meta_area` page. -/
theorem mkB_in {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {a : BitVec 64} (ha : MkB g.metaAddr a) : InMetaArea st a := by
  obtain ⟨j, hj, rfl⟩ := ha
  exact Q812Rq.metaIn hsi hg (by omega)

/-- `GroupRep` after a write of the `avail_mask` only. -/
theorem groupRep_ac {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → NIX g y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 → (y < 24 ∨ 32 ≤ y) →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y))
    {av fm : BitVec 32} (hav : U32At m' (g.metaAddr + 24#64) av)
    (hfm : U32At m' (g.metaAddr + 28#64) fm)
    (h : GroupRep m g) : GroupRep m' { g with availMask := av, freedMask := fm } := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hb' : ∀ y, (y < fpLen g ∧ NIX g y) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  have hm' : ∀ y, (y < 40 ∧ (y < 24 ∨ 32 ≤ y)) →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y) :=
    fun y hy => hm y hy.1 hy.2
  have hfp := F.fp
  have hS := F.stride
  refine ⟨bytesAt_off0 hp _ hm' (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_off hp _ hm' 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_off hp _ hm' 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    hav,
    hfm,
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


/-- `MRep` after `activate_group`'s two mask stores. -/
theorem mrep_ac {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {s : State}
    {m' : Memory} {g : GroupDesc} (hsi : StateInv st) (hsep : MSep env st rs)
    (hg : g ∈ st.groups) (hrep : MRep s st) (hp : PV s.mem m')
    (hun : ∀ a, ¬ MkB g.metaAddr a → m'.read8 a = s.mem.read8 a)
    (hnewA : U32At m' (g.metaAddr + 24#64) (acG g.groupId g).availMask)
    (hnewF : U32At m' (g.metaAddr + 28#64) (acG g.groupId g).freedMask) :
    MRep { s with mem := m' } (acS st g.groupId) := by
  have gM := grp_meta hsi hg
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
  have hnotS : ∀ a, MkB g.metaAddr a → ¬ HeapStatic a := fun a ha hs => by
    have hm := mkB_in hsi hg ha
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
      fun sc hsc => by rw [activeHead_ac]; exact c12 sc hsc,
      c13, c14, c15, c16, c17, c18, c19, c20⟩
  · have hQ : ∀ y, y < 24 →
        m'.read8 (ma.base + BitVec.ofNat 64 y) = s.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => hun _ (fun ha => mkB_hdr hsi gM ha hma hy rfl)
    obtain ⟨h1, h2, h3, h4⟩ := hmas ma hma
    exact ⟨rwAt_tr hp h1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (h3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32] at hi; omega) h4⟩
  · have hx : st.freeMetaRing[i] ∈ st.freeMetaRing := List.getElem_mem hi
    have hQ : ∀ y, y < 16 → m'.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) =
        s.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) :=
      fun y hy => hun _ (fun ha => mkB_free hsi gM ha hx hy rfl)
    obtain ⟨h1, h2⟩ := hfree i hi
    exact ⟨bytesAt_off0 hp _ hQ (fun j hj => by rw [len_leBytes64] at hj; omega) h1,
      bytesAt_off hp _ hQ 8 (fun j hj => by rw [len_leBytes64] at hj; omega) h2⟩
  · obtain ⟨x, hx, rfl⟩ := mem_ac hy
    have F := gfacts (si_wf hsi x hx)
    have hb : ∀ y, y < fpLen x → NIX x y →
        m'.read8 (x.groupAddr + BitVec.ofNat 64 y) = s.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) :=
      fun y hy _ => hun _ (fun ha => fp_noMeta hsi hsep hx hy (by
        have := mkB_in hsi hg ha; exact this))
    by_cases hxg : x.groupId = g.groupId
    · have := nodup_map_inj (si_ids hsi) hx hg hxg
      subst this
      exact groupRep_ac hp F hb (fun y hy hy' => hun _ (fun ha => by
        obtain ⟨j, hj, e⟩ := ha
        obtain ⟨ma, -, k, hk, e1, p1, q1⟩ := gM
        rw [e1, add_ofNat_add, add_ofNat_add] at e
        have := congrArg BitVec.toNat e
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega)) hnewA hnewF (hgroups x hx)
    · rw [acG_ne hxg]
      refine groupRep_tr hp F hb (fun y hy => hun _ (fun ha => hxg ?_)) (hgroups x hx)
      have := mkB_meta hsi gM (grp_meta hsi hx) ha hy rfl
      have := nodup_map_inj (si_metas hsi) hx hg this
      rw [this]


end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_Q
/-!
# q812 `alloc_slot` (Brief T): the `AvS` state after `activate_group`

`avS_ac`: from an `AvS` state whose ring `sc` is headed by `m` (exhausted: `avail = 0`), the two
mask stores of `activate_group(m)` (`Q812NF.mAct`: `freed &= ~act`, then `avail = act & freed`)
give the `AvS` state of `acS X m.groupId`, written bytes `HW ∨ MkB m.metaAddr`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CI (fa hgOf avOf fmOf hgOf_some si_len anl_vm ML AvB avb_of u32At_w32 si_init libc3_img
  mgrow_congr)
open Q812NF (actM mAct)

/-- `Q812CI.mbody_av` for the activated state. -/
theorem mbody_acF {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} {gid : Nat} (hB : MBody env L st rs fl s)
    (h1 : st.initDone = 1)
    (hp : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (hl : ∀ a, InImage a → s'.mem.read8 a = s.mem.read8 a)
    (hrep : MRep s' (acS st gid)) : MBody env L (acS st gid) rs fl s' := by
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
  exact mbody_ac.2 ⟨hrep, hsep, habs, hlive', hstart', hanon', hom', hair, hrm', hcnt, hfl, hl3', hl48'⟩

theorem mgrow_ac {st X : MallocngState} {rs rs' : List (BitVec 64 × Nat)} {fl : List (BitVec 64)}
    {s₀ s : State} (h : MGrow st X rs rs' fl s₀ s) (gid : Nat) :
    MGrow st (acS X gid) rs rs' fl s₀ s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  refine ⟨by rw [mPhys_ac]; exact a1, fun a ha => (a2 a ha).imp id reg_ac.2,
    fun a ha => reg_ac.2 (a3 a ha), a4, a5, fun h => by rw [len_ac]; exact a6 h, a7, a8⟩

theorem e1c (N : BitVec 64) (i : Nat) (hi : i < 4) :
    N + 0x1c#64 + BitVec.ofNat 64 i = N + BitVec.ofNat 64 (24 + (4 + i)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 0x1c + i = 24 + (4 + i) by omega]

theorem e18 (N : BitVec 64) (i : Nat) :
    N + 0x18#64 + BitVec.ofNat 64 i = N + BitVec.ofNat 64 (24 + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem nAvB28 {N : BitVec 64} {i : Nat} (hi : i < 4) : ¬ AvB N (N + 28#64 + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, e⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
  simp only [BitVec.add_right_inj] at e
  have := congrArg BitVec.toNat e
  simp at this
  omega

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The `AvS` state after `activate_group(m)`. -/
theorem avS_ac (c : SC env p s) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : AvS env p s X HW M) {m : GroupDesc} (hm : m ∈ X.groups) (hhm : hgOf X p.sc = some m)
    (hR : RingEx X p.sc) :
    AvS env p s (acS X m.groupId) (fun a => HW a ∨ MkB m.metaAddr a)
      (fun b => mAct (M b) m.metaAddr m.freedMask m.activeIdx) := by
  have hsc := c.sc48
  have hmsc := hd_sc A.si hsc hm hhm
  have hhead := hgOf_head hhm
  have hl : p.sc < X.activeRings.length := by rw [si_len A.si]; exact hsc
  have hids := si_ids A.si
  obtain ⟨l, hgd⟩ : ∃ l, X.activeRings[p.sc]'hl = m.groupId :: l := by
    have e : X.activeRings.getD p.sc [] = X.activeRings[p.sc]'hl := by
      simp [List.getD_eq_getElem?_getD, hl]
    rw [e] at hhead
    cases e2 : X.activeRings[p.sc]'hl with
    | nil => rw [e2] at hhead; simp at hhead
    | cons a l => rw [e2] at hhead; simp at hhead; exact ⟨l, by rw [hhead]⟩
  have hmR : m.groupId ∈ X.activeRings[p.sc]'hl := by rw [hgd]; simp
  have hRm := hR m hm (List.mem_of_mem_head? (hgOf_head hhm))
  -- the pure state
  have hav : ∀ x ∈ X.groups, x.groupId = m.groupId → x.availMask = 0#32 := fun x hx e => by
    rw [nodup_map_inj hids hx hm e]; exact hRm.1
  have hin : ∀ x ∈ X.groups, x.groupId = m.groupId →
      x.sc < 48 ∧ ∀ h : x.sc < X.activeRings.length, m.groupId ∈ X.activeRings[x.sc]'h :=
    fun x hx e => by
      rw [nodup_map_inj hids hx hm e]
      refine ⟨by rw [hmsc]; exact hsc, fun h => ?_⟩
      have : X.activeRings[m.sc]'h = X.activeRings[p.sc]'hl := by simp [hmsc]
      rw [this]; exact hmR
  have hd1 : ∀ sc (h : sc < X.activeRings.length), m.groupId ∉ (X.activeRings[sc]'h).drop 1 := by
    intro sc h hin'
    obtain ⟨-, d2, -, -⟩ := Q812NF.si_ring A.si sc h
    obtain ⟨g, hg, e1, e2⟩ := d2 _ (List.mem_of_mem_drop hin')
    have := nodup_map_inj hids hg hm e1
    subst this
    have hs : sc = p.sc := e2.symm.trans hmsc
    subst hs
    obtain ⟨d1, -, -, -⟩ := Q812NF.si_ring A.si p.sc h
    rw [hgd] at hin' d1
    simp at hin'
    exact (List.nodup_cons.1 d1).1 hin'
  have hsi' := si_ac A.si hav hin hd1
  -- the memory
  have hgr : ∀ b, GroupRep (M b) m := fun b => (A.body b).1.2.2.2.1 m hm
  have rF : ∀ b, Q772.RwN (M b) (m.metaAddr + 0x1c#64) 4 := fun b i hi =>
    ((hgr b).2.2.2.2.1 i (by simp [leBytes32]; exact hi)).1
  have rV : ∀ b, Q772.RwN (M b) (m.metaAddr + 0x18#64) 4 := fun b i hi =>
    ((hgr b).2.2.2.1 i (by simp [leBytes32]; exact hi)).1
  have W1 : ∀ b, Q772.Wrote (MkB m.metaAddr) (M b) ((M b).write32 (m.metaAddr + 0x1c#64)
      (m.freedMask &&& (0#32 - 2#32 <<< m.activeIdx))) := fun b =>
    Q772.Wrote.w32 _ (fun i hi => ⟨4 + i, by omega, e1c _ i hi⟩) (rF b)
  have rV1 : ∀ b, Q772.RwN ((M b).write32 (m.metaAddr + 0x1c#64)
      (m.freedMask &&& (0#32 - 2#32 <<< m.activeIdx))) (m.metaAddr + 0x18#64) 4 := fun b =>
    Q772.rwN_write32 _ _ (rV b)
  have W2 : ∀ b, Q772.Wrote (AvB m.metaAddr) ((M b).write32 (m.metaAddr + 0x1c#64)
      (m.freedMask &&& (0#32 - 2#32 <<< m.activeIdx))) (mAct (M b) m.metaAddr m.freedMask m.activeIdx) :=
    fun b => Q772.Wrote.w32 _ (fun i hi => avb_of hi) (rV1 b)
  have WM : ∀ b, Q772.Wrote (MkB m.metaAddr) (M b) (mAct (M b) m.metaAddr m.freedMask m.activeIdx) :=
    fun b => (W1 b).trans ((W2 b).mono (fun a ⟨j, hj, e⟩ => ⟨j, by omega, e⟩))
  have hpv : ∀ b, PV (M b) (mAct (M b) m.metaAddr m.freedMask m.activeIdx) :=
    fun b a => ⟨(WM b).perm a, (WM b).vm a⟩
  have hnewA : ∀ b, U32At (mAct (M b) m.metaAddr m.freedMask m.activeIdx) (m.metaAddr + 24#64)
      (acG m.groupId m).availMask := fun b => by
    rw [show (acG m.groupId m).availMask = actM m.activeIdx &&& m.freedMask from if_pos rfl]
    exact u32At_w32 _ (rV1 b)
  have hnewF : ∀ b, U32At (mAct (M b) m.metaAddr m.freedMask m.activeIdx) (m.metaAddr + 28#64)
      (acG m.groupId m).freedMask := fun b => by
    rw [show (acG m.groupId m).freedMask = m.freedMask &&& (0#32 - 2#32 <<< m.activeIdx) from
      if_pos rfl]
    refine bytesAt_tr (fun a => ⟨(W2 b).perm a, (W2 b).vm a⟩) (P := fun a => ¬ AvB m.metaAddr a)
      (fun a ha => (W2 b).rd a ha) (fun i hi => nAvB28 (by simpa [leBytes32] using hi))
      (u32At_w32 _ (rF b))
  have hsep0 : MSep env X p.rs := (A.body false).2.1
  have habs0 : MAbs X p.L := (A.body false).2.2.1
  have hmeta : ∀ a, MkB m.metaAddr a → InMetaArea X a := fun a ha => mkB_in A.si hm ha
  have hnI : ∀ a, MkB m.metaAddr a → ¬ InImage a ∧ ¬ env.others a := fun a ha =>
    ⟨(hsep0.1 a (Or.inr (Or.inl (hmeta a ha)))).2.2.2, (hsep0.1 a (Or.inr (Or.inl (hmeta a ha)))).2.2.1⟩
  have hinit := si_init A.si hm
  have hfl : FlightOk X p.fl := (A.body false).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hsi', mx_ac A.mx _, net_ac A.net _, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b a ha => ?_, fun a ha hi => ?_, fun a ha => ?_, (A.low.w32 _ _).w32 _ _, fun b => ?_,
    fun a h => A.reg a (reg_ac.1 h)⟩
  · refine mbody_acF (s := { s b with mem := M b }) (A.body b) hinit (fun a => hpv b a)
      (fun a hi => (WM b).rd a (fun h => (hnI a h).1 hi)) ?_
    exact mrep_ac (s := { s b with mem := M b }) A.si hsep0 hm (A.body b).1 (hpv b) (fun a ha => (WM b).rd a ha) (hnewA b) (hnewF b)
  · exact anl_vm (s := { s b with mem := M b }) (fun a => (WM b).vm a) rfl rfl (A.anl b)
  · exact ((A.wr b).mono (fun a h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))).trans
      ((WM b).mono (fun a h => Or.inr (Or.inr h)))
  · have hfrd : ∀ i, i < 12 → (mAct (M b) m.metaAddr m.freedMask m.activeIdx).read64
        (fa (aB (s false).sp) i) = (M b).read64 (fa (aB (s false).sp) i) := fun i hi =>
      Q772.read64_congr (P := FA (aB (s false).sp))
        (fun a ha => (WM b).rd a (fun hA => (hnI a hA).2 (c.faOth b ha).1))
        _ (fun j hj => fa_inSetA _ i hi j hj)
    unfold FR
    rw [hfrd 0 (by decide), hfrd 1 (by decide), hfrd 4 (by decide), hfrd 5 (by decide),
      hfrd 6 (by decide), hfrd 7 (by decide), hfrd 8 (by decide), hfrd 9 (by decide)]
    exact A.fr b
  · rcases ha with ha | ha
    · exact A.hwrw b a ha
    · have hr' : IsRw (M b) a := by
        obtain ⟨j, hj, rfl⟩ := ha
        rcases Nat.lt_or_ge j 4 with h4 | h4
        · have := ((hgr b).2.2.2.1 j (by simp [leBytes32]; exact h4)).1
          rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
        · have := ((hgr b).2.2.2.2.1 (j - 4) (by simp [leBytes32]; omega)).1
          rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 28 + (j - 4) = 24 + j by omega] at this
      exact Q772.isRw_congr ⟨((A.wr b).perm a).symm, ((A.wr b).vm a).symm⟩ hr'
  · rcases ha with ha | ha
    · exact A.hwimg a ha hi
    · exact absurd hi (hnI a ha).1
  · rcases ha with ha | ha
    · exact A.hwfp a ha
    · have hnf : ¬ InFlight p.fl a := by
        obtain ⟨j, hj, rfl⟩ := ha
        exact Q812NF.meta_noFlight A.si hm (fun m hm => ⟨(hfl.2 m hm).1, (hfl.2 m hm).2.2⟩) (by omega)
      exact Or.inl ⟨A.reg a (Or.inr (Or.inl (hmeta a ha))), meta_noLive A.si hsep0 habs0 (hmeta a ha),
        hnf⟩
  · exact mgrow_congr (mgrow_ac (A.grow b) _) rfl (fun _ => rfl) rfl (fun a => (WM b).perm a)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_R
/-!
# q812 `alloc_slot` (Brief T): `activate_group`'s exclusive loop, `0x100bff0`–`0x100c000`

`ldaxr w6, [x5]; cmp w1, w6; b.ne (not taken: nothing else writes); stlxr w6, w4, [x5];
cbnz w6, 0x100bff0`, until the store succeeds: `Q812NF.actIter`/`actLoop` (nontrivial_free's copy
at `0x100b5cc`) with the registers renamed (`actIter6`, `actLoop6`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub32)
open Q812L2
open Q812NF (eB x_ldxr e_ldxr x_stxrS x_stxrF e_stxr ws32)

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E0 : Bool → State} {SP A : BitVec 64} {m : Bool → Memory} {O : Bool → LinuxOsState}
    {v0 : Bool → BitVec 5 → BitVec 64} {X1 : BitVec 32} {FR : BitVec 32}

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

/-- One round of the loop. -/
theorem actIter6 (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hal : A &&& 3#64 = 0#64) (hrw : ∀ b, Q772.RwN (m b) A 4) (hFR : ∀ b, (m b).read32 A = FR)
    (l : List Bool) (S : Bool → State) (v : Bool → BitVec 5 → BitVec 64)
    (hS : ∀ b, SV (eB (E0 b) l) (S b) 0x100bff0#64 SP (m b) (v b) none (O b))
    (h2 : ∀ b, v b 5#5 = A) (h1 : ∀ b, v b 4#5 = BitVec.setWidth 64 X1)
    (h3 : ∀ b, v b 1#5 = BitVec.setWidth 64 FR)
    (Hf : l.headD false = true → ∀ T : Bool → State,
      (∀ b, SV (eB (E0 b) l.tail) (T b) 0x100bff0#64 SP (m b) (upd (v b) 6#5 1#64) none (O b)) →
      TR k s T Q)
    (Hs : l.headD false = false → ∀ T : Bool → State,
      (∀ b, SV (eB (E0 b) l.tail) (T b) 0x100c004#64 SP ((m b).write32 A X1) (upd (v b) 6#5 0#64)
        none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have hrS : ∀ b, (S b).mem.canRead A 4 = true := fun b => by
    rw [(hS b).mem]; exact Q772.canRead_rw (hrw b)
  refine stL hS hlt 0xaff0 (.ldxr .W32 true (.gpr 5#5) (.gpr 6#5)) 0x100bff4#64 SP
    (fun b => (S b).regs.write 6#5 (BitVec.setWidth 64 FR))
    (fun b => upd (v b) 6#5 (BitVec.setWidth 64 FR)) [.memRead A 4] rfl (fun b => ?_)
    (fun b j => ?_) (fun b => ?_) (Q772.clean_read _ _) (fun T hT => ?_) (by decide) (by decide)
    (by decide) (by unfold InMain; decide) (by simp)
  · have e : (S b).mem.read32 A = FR := by rw [(hS b).mem]; exact hFR b
    rw [x_ldxr (S b) 5#5 6#5 true A rfl rfl (by rw [(hS b).regs, h2]) hal (hrS b), (hS b).pc,
      e, ← (hS b).sp]; rfl
  · show ((S b).regs.write 6#5 _).read j = _
    rw [rd_wr, (hS b).regs]; rfl
  · exact e_ldxr _ _ 5#5 6#5 true A (hS b).dit rfl (by rw [(hS b).regs, h2]) hal (hrS b)
  refine Q812L2.stF hT hlt 0xaff4 (.addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 6#5) .LSL 0) 0x100bff8#64
    (fun _ => fsub32 (BitVec.setWidth 64 FR) (BitVec.setWidth 64 FR)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub32, h3]) (fun T1 hT1 => ?_)
  refine Q812CF4.sBc hT1 hlt 0xaff8 .NE 0xffffffffffffffec#64 0x100bffc#64 rfl
    (by simp only [ConditionHolds, Q812CF4.fsub32_z']; simp) (fun T hT' => ?_)
  clear hT hT1
  have hwT : ∀ b, (T b).mem.canWrite A 4 = true := fun b => by
    rw [(hT' b).mem]; exact Q772.canWrite_rw (hrw b)
  have ha2 : ∀ b, (T b).regs.read 5#5 = A := fun b => by rw [(hT' b).regs]; simp [upd, h2]
  cases hf : l.headD false
  · have hx : ∀ b, execInstPure (.stxr .W32 true (.gpr 6#5) (.gpr 5#5) (.gpr 4#5)) (T b) = xSa6 (T b) A :=
      fun b => x_stxrS (T b) 6#5 5#5 4#5 true A rfl rfl (ha2 b) rfl hal (hwT b)
        (by rw [(hT' b).excl]; exact hf)
    refine gst hT' hlt 0xaffc _ [.memWrite A 4] _ rfl hx
      (fun b => e_stxr _ _ 6#5 5#5 4#5 true A (hT' b).dit rfl (ha2 b) hal (hwT b))
      (Q772.clean_write _ _) ?_ (by decide) (by decide) (by decide) (by unfold InMain; decide)
      (by simp)
    have hU : ∀ b, SV (eB (E0 b) l.tail) (xSa6 (T b) A)
        0x100c000#64 SP ((m b).write32 A X1) (upd (v b) 6#5 0#64) none (O b) := fun b => by
      have H := hT' b
      refine ⟨(by show (T b).pc + 4#64 = _; rw [H.pc]; rfl), H.sp, ?_, fun j => ?_, (fun _ hp => by cases hp),
        H.vregs, H.status, H.dit, H.tp, H.fpsr, (by show (T b).exclFails.tail = _; rw [H.excl]), H.os, ?_⟩
      · show Mem.writeSized (T b).mem MemWidth.W32 A ((T b).regs.read 4#5) = _
        rw [H.mem, H.regs]
        simp only [upd, show (4#5 : BitVec 5) ≠ 6#5 by decide, if_false, h1]; rw [ws32]
      · show ((T b).regs.write 6#5 0#64).read j = _
        rw [rd_wr, H.regs]
        by_cases h0 : j = 6#5 <;> simp [upd, h0]
      · exact Q772.code_write32 _ H.code (hrw b)
    refine stJ hU hlt 0xb000 (.cbz .W32 true (.gpr 6#5) 0xfffffffffffffff0#64) 0x100c004#64 rfl
      (fun b => by simp [(hU b).regs, (hU b).pc]) (fun T2 hT2 => Hs hf T2 hT2)
  · have hx : ∀ b, execInstPure (.stxr .W32 true (.gpr 6#5) (.gpr 5#5) (.gpr 4#5)) (T b) = xFa6 (T b) :=
      fun b => x_stxrF (T b) 6#5 5#5 4#5 true A rfl rfl (ha2 b) hal (hwT b)
        (by rw [(hT' b).excl]; exact hf)
    refine gst hT' hlt 0xaffc _ [.memWrite A 4] _ rfl hx
      (fun b => e_stxr _ _ 6#5 5#5 4#5 true A (hT' b).dit rfl (ha2 b) hal (hwT b))
      (Q772.clean_write _ _) ?_ (by decide) (by decide) (by decide) (by unfold InMain; decide)
      (by simp)
    have hU : ∀ b, SV (eB (E0 b) l.tail) (xFa6 (T b))
        0x100c000#64 SP (m b) (upd (v b) 6#5 1#64) none (O b) := fun b => by
      have H := hT' b
      refine ⟨(by show (T b).pc + 4#64 = _; rw [H.pc]; rfl), H.sp, H.mem, fun j => ?_, (fun _ hp => by cases hp),
        H.vregs, H.status, H.dit, H.tp, H.fpsr, (by show (T b).exclFails.tail = _; rw [H.excl]), H.os, H.code⟩
      show ((T b).regs.write 6#5 1#64).read j = _
      rw [rd_wr, H.regs]
      by_cases h0 : j = 6#5 <;> simp [upd, h0]
    refine stJ hU hlt 0xb000 (.cbz .W32 true (.gpr 6#5) 0xfffffffffffffff0#64) 0x100bff0#64 rfl
      (fun b => by simp [(hU b).regs, (hU b).pc]) (fun T2 hT2 => Hf hf T2 hT2)

/-- The loop, until the store succeeds. -/
theorem actLoop6 (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hal : A &&& 3#64 = 0#64) (hrw : ∀ b, Q772.RwN (m b) A 4) (hFR : ∀ b, (m b).read32 A = FR)
    (H : ∀ (l : List Bool) (T : Bool → State), (∀ b, ∃ u : BitVec 5 → BitVec 64,
      SV (eB (E0 b) l) (T b) 0x100c004#64 SP ((m b).write32 A X1) u none (O b) ∧
      u 6#5 = 0#64 ∧ ∀ j : BitVec 5, j ≠ 6#5 → u j = v0 b j) → TR k s T Q) :
    ∀ (l : List Bool) (S : Bool → State) (v : Bool → BitVec 5 → BitVec 64),
      (∀ b, SV (eB (E0 b) l) (S b) 0x100bff0#64 SP (m b) (v b) none (O b)) →
      (∀ b, v b 5#5 = A) → (∀ b, v b 4#5 = BitVec.setWidth 64 X1) →
      (∀ b, v b 1#5 = BitVec.setWidth 64 FR) →
      (∀ b (j : BitVec 5), j ≠ 6#5 → v b j = v0 b j) → TR k s S Q := by
  intro l
  induction l with
  | nil =>
    intro S v hS h2 h1 h3 hv
    refine actIter6 hlt hal hrw hFR [] S v hS h2 h1 h3 (fun h => by cases h) (fun _ T hT => H [] T
      (fun b => ⟨_, hT b, by simp [upd], fun j j0 => ?_⟩))
    simp [upd, j0, hv b j j0]
  | cons f l ih =>
    intro S v hS h2 h1 h3 hv
    refine actIter6 hlt hal hrw hFR (f :: l) S v hS h2 h1 h3 (fun _ T hT => ih T _ hT
      (fun b => by simp [upd, h2]) (fun b => by simp [upd, h1]) (fun b => by simp [upd, h3])
      (fun b j j0 => ?_))
      (fun _ T hT => H l T (fun b => ⟨_, hT b, by simp [upd], fun j j0 => ?_⟩))
    · simp [upd, j0, hv b j j0]
    · simp [upd, j0, hv b j j0]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_S
/-!
# q812 `alloc_slot` (Brief T): `decay_bounces`' store

`decay_bounces(sc)`: when `7 ≤ sc ≤ 38` and `ctx.bounces[sc-7] ≠ 0`, the byte is decremented.
`bnSt X i x`: the pure state with `bounces[i] := x`; `ctx_bn` (`CtxRep` after the byte store),
`mbody_bn` (a copy of `mbody_ar`), `si_bn`, `avS_bn` (the `AvS` state after the store, written
bytes `HW ∨ BnB i`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CI (fa hgOf si_len anl_vm ML mgrow_congr libc_ns)

theorem BnB.hs {i : Nat} (hi : i < 32) {a : BitVec 64} (ha : BnB i a) : HeapStatic a := by
  simp only [HeapStatic, BnB, InRange, mallocCtxAddr] at ha ⊢
  left; subst ha; bv_omega

theorem ctx_bn {m m' : Memory} (hp : PV m m') {st : MallocngState} {i : Nat} (hi : i < 32)
    (hlen : st.bounces.length = 32) {x : BitVec 8}
    (hs : ∀ a, HeapStatic a ∧ ¬ BnB i a → m'.read8 a = m.read8 a) (h : CtxRep m st)
    (hv : BytesAt m' (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) [x]) :
    CtxRep m' (bnSt st i x) := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  have hb : ∀ i', i' < 32 → BytesAt m' (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i'))
      [((st.bounces.set i x).getD i' 0#8)] := by
    intro i' hi'
    by_cases e : i' = i
    · subst e
      have : (st.bounces.set i' x).getD i' 0#8 = x := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_self, hlen, hi']
      rw [this]; exact hv
    · have : (st.bounces.set i x).getD i' 0#8 = st.bounces.getD i' 0#8 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
      rw [this]
      refine bytesAt_tr hp hs ?_ (c15 i' hi')
      intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      simp only [HeapStatic, BnB, InRange, mallocCtxAddr]
      refine ⟨by bv_omega, ?_⟩
      intro e'
      have := congrArg BitVec.toNat e'
      simp at this
      omega
  refine ⟨bytesAt_tr hp hs ?_ c1, bytesAt_tr hp hs ?_ c2, bytesAt_tr hp hs ?_ c3,
    bytesAt_tr hp hs ?_ c4, bytesAt_tr hp hs ?_ c5, bytesAt_tr hp hs ?_ c6, bytesAt_tr hp hs ?_ c7,
    bytesAt_tr hp hs ?_ c8, bytesAt_tr hp hs ?_ c9, bytesAt_tr hp hs ?_ c10,
    bytesAt_tr hp hs ?_ c11, fun sc' hsc' => bytesAt_tr hp hs ?_ (c12 sc' hsc'),
    fun sc'' hsc'' => bytesAt_tr hp hs ?_ (c13 sc'' hsc''), fun i hi => bytesAt_tr hp hs ?_ (c14 i hi),
    hb, bytesAt_tr hp hs ?_ c16,
    bytesAt_tr hp hs ?_ c17, bytesAt_tr hp hs ?_ c18, bytesAt_tr hp hs ?_ c19,
    bytesAt_tr hp hs ?_ c20⟩
  all_goals
    intro j hj
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hj
    simp only [HeapStatic, BnB, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    refine ⟨by bv_omega, ?_⟩
    bv_omega

theorem si_bn {X : MallocngState} (hsi : StateInv X) (i : Nat) (x : BitVec 8) :
    StateInv (bnSt X i x) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  exact ⟨i1, i2, i3, i4, by simp [bnSt, i5], i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17,
    i18, i19, i20, i21, i22, i23, i24, i25, i26, i27, i28⟩

/-- `MBody` after stores into the context only, for a change of `bounces`. -/
theorem mbody_bn {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} {bn : List (BitVec 8)} (hsi : StateInv st)
    (hB : MBody env L st rs fl s) (hp : PV s.mem s'.mem)
    (hbrk : s'.os.brk = s.os.brk) (hbrkS : s'.os.brkStart = s.os.brkStart)
    (hrd : ∀ a, ¬ HeapStatic a → s'.mem.read8 a = s.mem.read8 a)
    (hctx : CtxRep s'.mem { st with bounces := bn }) :
    MBody env L { st with bounces := bn } rs fl s' := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := hB
  have hanon' : MAnon s' st := fun g hg hm i hi => by
    rw [Q812X3.isAnon_congr (hp _).2]; exact hanon g hg hm i hi
  have hreg : ∀ a, InMRegion st rs a → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha
    exact hrd a (fun hs => (hsep.1 a ha).2.2.2 (heapStatic_image hs))
  have hlibc : ∀ x j, x + j < 0x68 → s'.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
      s.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x j h =>
    hrd _ (libc_ns (libc_in j x h))
  have hmeta : ∀ a, InMetaArea st a → s'.mem.read8 a = s.mem.read8 a := fun a ha =>
    hreg a (Or.inr (Or.inl ha))
  refine ⟨?_, hsep, habs, ?_, ?_, hanon', fun a h => by rw [(hp a).1]; exact hom a h, hair,
    fun a h => by rw [(hp a).1]; exact hrm a h, hcnt, hfl, ?_, ?_⟩
  · obtain ⟨hctx0, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
    refine ⟨hctx, fun ma hma => metaAreaRep_tr hp hsi hmeta hma (hmas ma hma),
      fun i hi => freeMetaRep_tr hp hsi hmeta (List.getElem_mem hi) (hfree i hi),
      fun g hg => ?_, fun i hi => by rw [(hp _).1]; exact hav i hi,
      by rw [hbrk]; exact hb1, by rw [hbrkS]; exact hb2⟩
    have hwf := si_wf hsi g hg
    have F := gfacts hwf
    refine groupRep_tr hp F (fun y hy hn => ?_) (fun y hy => ?_) (hgroups g hg)
    · exact hreg _ (Or.inl (frame_noLive hsi hsep habs hg hy hn).2)
    · obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := hwf
      have hc := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hc
      rw [hmeq, add_ofNat_add]
      exact hmeta _ (inMeta_of hsi hma (by omega))
  · refine ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => ?_⟩⟩
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨isRw_tr hp x, y, z⟩
  · intro h0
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
      exact hrd _ (fun hs => (henv.2 auxv pairs.length 0 x1 hne).1 _ hin (heapStatic_image hs))
    have hr : ∀ y, y + 8 ≤ 16 * (pairs.length + 1) →
        readLe s'.mem (auxv + BitVec.ofNat 64 y) 8 = readLe s.mem (auxv + BitVec.ofNat 64 y) 8 := by
      intro y hy
      apply readLe_congr
      intro j hj
      rw [add_ofNat_add]; exact hsame _ (by omega)
    have hl8 : readLe s'.mem (libcAddr + 8#64) 8 = readLe s.mem (libcAddr + 8#64) 8 :=
      readLe_congr 8 _ (fun j hj => hlibc 8 j (by omega))
    refine ⟨rfl, ⟨⟨fun a ha => by rw [(hp a).1]; exact henv.1.1 a ha, ?_⟩, ?_⟩, auxv, pairs,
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
  · have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48


section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The `AvS` state after `ctx.bounces[i] := x`. -/
theorem avS_bn (c : SC env p s) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : AvS env p s X HW M) {i : Nat} (hi : i < 32) (x : BitVec 8) :
    AvS env p s (bnSt X i x) (fun a => HW a ∨ BnB i a)
      (fun b => (M b).write8 (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) x) := by
  have hlen : X.bounces.length = 32 := A.si.2.2.2.2.1
  have rA : ∀ b, IsRw (M b) (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) := fun b => by
    have := (Q812NF.ctx_bnc (A.body b).1.1 i hi) 0 (by simp)
    simpa using this.1
  have WM : ∀ b, Q772.Wrote (BnB i) (M b)
      ((M b).write8 (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) x) :=
    fun b => Q772.Wrote.w8 _ rfl (rA b)
  have hpv : ∀ b, PV (M b) ((M b).write8 (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) x) :=
    fun b a => ⟨(WM b).perm a, (WM b).vm a⟩
  have hFAo : ∀ b a, FA (aB (s false).sp) a → env.others a ∧ ¬ InImage a := fun b a h => c.faOth b h
  have hv : ∀ b, BytesAt ((M b).write8 (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) x)
      (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) [x] := fun b j hj => by
    have : j = 0 := by simpa using hj
    subst this
    refine ⟨by simpa using (WM b).isRw (rA b), ?_⟩
    simp [Q772.read8_write8]
  refine ⟨si_bn A.si i x, A.mx, A.net, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b a ha => ?_,
    fun a ha hi' => ?_, fun a ha => ?_, A.low.w8 _ _, fun b => ?_, fun a h => A.reg a h⟩
  · exact mbody_bn A.si (A.body b) (hpv b) rfl rfl
      (fun a hs => (WM b).rd a (fun hA => hs (hA.hs hi)))
      (ctx_bn (hpv b) hi hlen (fun a ha => (WM b).rd a ha.2) (A.body b).1.1 (hv b))
  · exact anl_vm (s := { s b with mem := M b }) (fun a => (WM b).vm a) rfl rfl (A.anl b)
  · exact ((A.wr b).mono (fun a h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))).trans
      ((WM b).mono (fun a h => Or.inr (Or.inr h)))
  · have hfrd : ∀ j, j < 12 →
        ((M b).write8 (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) x).read64
          (fa (aB (s false).sp) j) = (M b).read64 (fa (aB (s false).sp) j) := fun j hj =>
      Q772.read64_congr (P := FA (aB (s false).sp))
        (fun a ha => (WM b).rd a (fun hA => (hFAo b a ha).2 (heapStatic_image (hA.hs hi))))
        _ (fun k hk => fa_inSetA _ j hj k hk)
    unfold FR
    rw [hfrd 0 (by decide), hfrd 1 (by decide), hfrd 4 (by decide), hfrd 5 (by decide),
      hfrd 6 (by decide), hfrd 7 (by decide), hfrd 8 (by decide), hfrd 9 (by decide)]
    exact A.fr b
  · rcases ha with ha | ha
    · exact A.hwrw b a ha
    · exact Q812AM3.ctx_rw (c.mb b).1.1 (ha.hs hi)
  · rcases ha with ha | ha
    · exact A.hwimg a ha hi'
    · exact ha.hs hi
  · rcases ha with ha | ha
    · exact A.hwfp a ha
    · exact Or.inr (ha.hs hi)
  · exact mgrow_congr (A.grow b) rfl (fun _ => rfl) rfl (fun a => (WM b).perm a)

/-- `FR2` after the store. -/
theorem fr2_bn (c : SC env p s) (b : Bool) {m : Memory} (hF : FR2 m (s b) (aB (s false).sp))
    {i : Nat} (hi : i < 32) (x : BitVec 8) :
    FR2 (m.write8 (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) x) (s b) (aB (s false).sp) := by
  have hfrd : ∀ j, j < 12 →
      (m.write8 (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) x).read64
        (fa (aB (s false).sp) j) = m.read64 (fa (aB (s false).sp) j) := fun j hj =>
    Q772.read64_congr (P := FA (aB (s false).sp))
      (fun a ha => by
        rw [Q772.read8_write8, if_neg]
        intro e
        exact (c.faOth b ha).2 (heapStatic_image (BnB.hs (a := a) hi e)))
      _ (fun k hk => fa_inSetA _ j hj k hk)
  unfold FR2
  rw [hfrd 2 (by decide), hfrd 3 (by decide), hfrd 10 (by decide), hfrd 11 (by decide)]
  exact hF

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_T
/-!
# q812 `alloc_slot` (Brief T): `decay_bounces` and the lazy restores, `0x100c010` to the claim

From `0x100c010` (after `activate_group`, `x0 = avail ≠ 0`, `x2 = meta`): `sc = meta->sizeclass`;
when `sc - 7 ≤ 31` (unsigned) and `ctx.bounces[sc-7] ≠ 0` the byte is decremented (`avS_bn`);
then `ldp x19, x20`, `ldp x27, x28` (the lazy saves, `FR2`) and `claimTailE`.

* `fin024`, `fin090`: the restores at `0x100c024` and at `0x100c090` (then `b 0x100c02c`);
* `decTail`: `0x100c010` to the stop.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub32 fsub64)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa hgOf si_len anl_vm ML sSt sBc)
open Q812NF (zF_dec k_sub32 k_sub32n c_ls32 c_ls32_lo ctx_bnc k_x_b sw32)

theorem x_cbz32F8 (u : State) (t : BitVec 5) (off : BitVec 64) (y : BitVec 8)
    (h : u.regs.read t = BitVec.setWidth 64 y) (hy : y ≠ 0#8) (ht : (t == 31#5) = false) :
    execInstPure (.cbz .W32 false (.gpr t) off) u = { u with pc := u.pc + 4#64 } := by
  have hz' : BitVec.setWidth 64 y ≠ 0#64 := by
    intro e
    apply hy
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    have hy8 := y.isLt
    simp at this
    simp
    omega
  have hz : BitVec.setWidth 32 (BitVec.setWidth 64 y) ≠ 0#32 := by
    intro e
    apply hy
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    have hy8 := y.isLt
    simp at this
    simp
    omega
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, ht, h,
    CpuState.advancePC, hz, hz']

theorem x_cbz32T8 (u : State) (t : BitVec 5) (off : BitVec 64)
    (h : u.regs.read t = BitVec.setWidth 64 (0#8)) (ht : (t == 31#5) = false) :
    execInstPure (.cbz .W32 false (.gpr t) off) u = { u with pc := u.pc + off } :=
  x_cbz32T u t off (by rw [h]; rfl) ht

theorem ws8 (m : Memory) (a : BitVec 64) (n : Nat) :
    m.writeSized .B8 a (BitVec.ofNat 64 n) = m.write8 a (BitVec.ofNat 8 n) := by
  simp only [Mem.writeSized]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_mod_of_dvd]

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_U
/-!
# q812 `alloc_slot` (Brief T): `activate_group(m)`, `0x100bf2c` to `0x100c010`

`ldr w0, [x2, #0x18]` (`avail = 0`: the `cbnz` to the trap is not taken), `act` from
`m->mem->active_idx`, `freed &= ~act` by the exclusive loop (`actLoop6`), `avail = act & freed`
(nonzero: the `cbz` to the trap is not taken), then `decTail` on the activated state `acS`.

`avActv_of : AvActv k env`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub32 fsub64)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa hgOf si_len anl_vm ML sSt sBc AvB avb_of)
open Q812NF (actM mAct eB awc32_m1' awc32_neg k_x_b x_cbnz32F meta_al ws32 sw32)

theorem x_cbz32F32 (u : State) (t : BitVec 5) (off : BitVec 64) (z : BitVec 32)
    (h : u.regs.read t = BitVec.setWidth 64 z) (hz : z ≠ 0#32) (ht : (t == 31#5) = false) :
    execInstPure (.cbz .W32 false (.gpr t) off) u = { u with pc := u.pc + 4#64 } := by
  have hz' : BitVec.setWidth 64 z ≠ 0#64 := fun e => hz (by rw [← sw32 z, e]; rfl)
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, ht, h,
    CpuState.advancePC, sw32, hz, hz']

/-- The two mask stores write only the mask bytes. -/
theorem wM_ac {m : Memory} {g : GroupDesc} (hgr : GroupRep m g) :
    Q772.Wrote (MkB g.metaAddr) m (mAct m g.metaAddr g.freedMask g.activeIdx) := by
  have rF : Q772.RwN m (g.metaAddr + 0x1c#64) 4 := fun i hi =>
    (hgr.2.2.2.2.1 i (by simp [leBytes32]; exact hi)).1
  have rV : Q772.RwN m (g.metaAddr + 0x18#64) 4 := fun i hi =>
    (hgr.2.2.2.1 i (by simp [leBytes32]; exact hi)).1
  have W1 := Q772.Wrote.w32 (A := MkB g.metaAddr) (g.freedMask &&& (0#32 - 2#32 <<< g.activeIdx))
    (fun i hi => ⟨4 + i, by omega, e1c _ i hi⟩) rF
  have W2 := Q772.Wrote.w32 (A := MkB g.metaAddr) (m := m.write32 (g.metaAddr + 0x1c#64)
    (g.freedMask &&& (0#32 - 2#32 <<< g.activeIdx))) (actM g.activeIdx &&& g.freedMask)
    (fun i hi => ⟨i, by omega, e18 _ i⟩) (Q772.rwN_write32 _ _ rV)
  exact W1.trans W2

/-- `FR2` through a write off the frame. -/
theorem fr2_of {P : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote P m m') {u : State}
    {B : BitVec 64} (hP : ∀ a, FA B a → ¬ P a) (hF : FR2 m u B) : FR2 m' u B := by
  have hfrd : ∀ j, j < 12 → m'.read64 (fa B j) = m.read64 (fa B j) := fun j hj =>
    Q772.read64_congr (P := FA B) (fun a ha => W.rd a (hP a ha)) _ (fun k hk => fa_inSetA _ j hj k hk)
  unfold FR2
  rw [hfrd 2 (by decide), hfrd 3 (by decide), hfrd 10 (by decide), hfrd 11 (by decide)]
  exact hF

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_V
/-!
# q812 `alloc_slot` (Brief T): the extended state `exS`

The `active_idx` extension of a lone group (`0x100bf74`): `m->mem->active_idx = cnt - 1`.
`exS st gid ai` (`map exG`): the group `gid` gets `activeIdx := ai`; every other field of every
group is the same, so the regions, user blocks, counts and `meta` addresses carry over (copies of
`AllocSlot_O`'s lemmas), and `StateInv` holds when `ai` lies in `(activeIdx, lastIdx]` (`si_ex`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

theorem fmeta_ex (st : MallocngState) (gid ai : Nat) (i : Nat) :
    Q812Rq.fmeta (exS st gid ai) i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups.map (exG gid ai)).find? _ with
    | some x => x.metaAddr | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x => x.groupId == i) ∘ exG gid ai) = (fun x => x.groupId == i) := by
    funext x; rfl
  rw [this]
  cases st.groups.find? (fun x => x.groupId == i) with
  | none => rfl
  | some x => rfl

theorem activeHead_ex (st : MallocngState) (gid ai : Nat) (sc : Nat) :
    activeHeadMeta (exS st gid ai) sc = activeHeadMeta st sc := by
  have := fmeta_ex st gid ai
  unfold Q812Rq.fmeta at this
  unfold activeHeadMeta
  show (match (st.activeRings.getD sc []).head? with
    | none => 0#64
    | some gid' => match (st.groups.map (exG gid ai)).find? (fun g : GroupDesc => g.groupId == gid') with
      | some g => g.metaAddr | none => 0#64) = _
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i => exact this i


section
variable {gid ai : Nat} {x : GroupDesc}

theorem exG_id : (exG gid ai x).groupId = x.groupId := rfl
theorem exG_addr : (exG gid ai x).groupAddr = x.groupAddr := rfl
theorem exG_mp : (exG gid ai x).mapPages = x.mapPages := rfl
theorem exG_meta : (exG gid ai x).metaAddr = x.metaAddr := rfl
theorem exG_phys : (exG gid ai x).physBytes = x.physBytes := by
  unfold GroupDesc.physBytes; rw [exG_mp]
end

theorem mem_ex {st : MallocngState} {gid ai : Nat} {y : GroupDesc} (hy : y ∈ (exS st gid ai).groups) :
    ∃ x ∈ st.groups, exG gid ai x = y := List.mem_map.1 hy

theorem ex_mem {st : MallocngState} {gid ai : Nat} {x : GroupDesc} (hx : x ∈ st.groups) :
    exG gid ai x ∈ (exS st gid ai).groups := List.mem_map_of_mem hx

theorem top_ex {st : MallocngState} {gid ai : Nat} {a : BitVec 64} :
    InTopGroup (exS st gid ai) a ↔ InTopGroup st a := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := mem_ex hy
    rw [exG_mp, exG_addr] at *
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨_, ex_mem hx, by rw [exG_mp]; exact h1, by rw [exG_mp, exG_addr]; exact h2⟩

theorem reg_ex {st : MallocngState} {gid ai : Nat} {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion (exS st gid ai) rs a ↔ InMRegion st rs a := by
  unfold InMRegion; rw [top_ex]; exact Iff.rfl

theorem msep_ex {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {gid ai : Nat} :
    MSep env (exS st gid ai) rs ↔ MSep env st rs := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_ex.2 ha), fun x1 hx1 x2 hx2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_ex.2 ha), h4, h5, h6, h7, h8⟩
    have := h2 _ (ex_mem hx1) _ (ex_mem hx2) (by rw [exG_mp]; exact p1) (by rw [exG_mp]; exact p2)
      (by rw [exG_id, exG_id]; exact hid) a (by rw [exG_mp, exG_addr]; exact r1)
    rw [exG_mp, exG_addr] at this; exact this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_ex.1 ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_ex.1 ha), h4, h5, h6, h7, h8⟩
    obtain ⟨x1, hx1, rfl⟩ := mem_ex hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_ex hy2
    rw [exG_mp] at p1 p2; rw [exG_id, exG_id] at hid; rw [exG_mp, exG_addr] at r1 ⊢
    exact h2 x1 hx1 x2 hx2 p1 p2 hid a r1

theorem ub_ex (st : MallocngState) (gid ai : Nat) : userBlocks (exS st gid ai) = userBlocks st := by
  rw [Q812Rq.ub_eq, Q812Rq.ub_eq]
  show List.flatMap Q812Rq.UB (st.groups.map _) = _
  rw [List.flatMap_map]
  rfl

theorem mabs_ex {st : MallocngState} {gid ai : Nat} {L : Live} :
    MAbs (exS st gid ai) L ↔ MAbs st L := by
  unfold MAbs; rw [ub_ex]

theorem manon_ex {s : State} {st : MallocngState} {gid ai : Nat} :
    MAnon s (exS st gid ai) ↔ MAnon s st := by
  constructor
  · intro h x hx hm i hi
    have := h _ (ex_mem hx) (by rw [exG_mp]; exact hm) i (by rw [exG_mp]; exact hi)
    rwa [exG_addr] at this
  · intro h y hy hm i hi
    obtain ⟨x, hx, rfl⟩ := mem_ex hy
    rw [exG_mp] at hm hi; rw [exG_addr]
    exact h x hx hm i hi

theorem mPhys_ex (st : MallocngState) (gid ai : Nat) : mPhys (exS st gid ai) = mPhys st := by
  unfold mPhys
  show 4096 * st.metaAreas.length + ((st.groups.map (exG gid ai)).map GroupDesc.physBytes).sum = _
  rw [List.map_map, show (GroupDesc.physBytes ∘ exG gid ai) = GroupDesc.physBytes from
    funext (fun x => exG_phys)]

theorem len_ex (st : MallocngState) (gid ai : Nat) :
    (exS st gid ai).groups.length = st.groups.length := by
  unfold exS; simp

theorem metas_ex (st : MallocngState) (gid ai : Nat) :
    (exS st gid ai).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
  unfold exS; rw [List.map_map]; exact List.map_congr_left (fun x _ => exG_meta)

theorem flight_ex {st : MallocngState} {gid ai : Nat} {fl : List (BitVec 64)} :
    FlightOk (exS st gid ai) fl ↔ FlightOk st fl := by
  unfold FlightOk; rw [metas_ex]; exact Iff.rfl

theorem mstart_ex {env : HeapEnv} {L : Live} {s : State} {st : MallocngState} {gid ai : Nat} :
    MStart env L (exS st gid ai) s ↔ MStart env L st s := Iff.rfl

/-- `MBody` of `st` and of its activated state with the same memory facts, apart from `MRep`. -/
theorem mbody_ex {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s : State} {gid ai : Nat} :
    MBody env L (exS st gid ai) rs fl s ↔
      MRep s (exS st gid ai) ∧ MSep env st rs ∧ MAbs st L ∧ HeapLive env L s ∧ MStart env L st s ∧
      MAnon s st ∧ OthersMapped env s ∧ AvailInReserve st rs ∧ RegionsMapped s st rs ∧
      101 * st.metaAreas.length = st.groups.length + st.freeMetaRing.length + st.availMetaCount + fl.length ∧
      FlightOk st fl ∧
      s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 := by
  unfold MBody
  rw [msep_ex, mabs_ex, mstart_ex, manon_ex, flight_ex, len_ex]
  exact Iff.rfl



/-- `GroupWf` of `x` with a larger `active_idx`. -/
theorem wf_ex {X Y : MallocngState} {x : GroupDesc} (hwf : GroupWf X x) {ai : Nat}
    (hng : Y.nextGroupId = X.nextGroupId) (hma : Y.metaAreas = X.metaAreas)
    (hna : Y.nextAllocId = X.nextAllocId) (h1 : x.activeIdx ≤ ai) (h2 : ai ≤ x.lastIdx)
    (hu : x.sc < 48 → ai < x.lastIdx → ∀ g2 ∈ Y.groups, g2.sc = x.sc → g2.activeIdx < g2.lastIdx →
      g2.groupId = x.groupId)
    (hfwd : ∀ cg ∈ X.groups, cg.mapPages = 0 → ∃ cg' ∈ Y.groups, cg'.groupId = cg.groupId ∧
      cg'.sc = cg.sc ∧ cg'.mapPages = cg.mapPages ∧ cg'.parentSlot = cg.parentSlot ∧
      cg'.nestingDepth = cg.nestingDepth ∧ cg'.groupAddr = cg.groupAddr ∧
      cg'.nestedBytes = cg.nestedBytes) :
    GroupWf Y { x with activeIdx := ai } := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24⟩ := hwf
  have hwf : GroupWf X x := ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16,
    d17, d18, d19, d20, d21, d22, d23, d24⟩
  refine ⟨by rw [hng]; exact d1, d2, by rw [hma]; exact d3, d4, d5, d6, h2, d8, d9, d10, d11, d12,
    d13, d14, d15, d16, d17, d18,
    Nat.lt_of_lt_of_le d19 (Nat.pow_le_pow_right (n := 2) (by omega) (show x.activeIdx + 1 ≤ ai + 1 by omega)),
    d20, d21, fun j hj hj2 => d22 j (show x.activeIdx < j by dsimp only at hj; omega) hj2, hu, ?_⟩
  intro j hj
  show Q812Rq.SC Y { x with activeIdx := ai } j
    (((x.availMask ||| x.freedMask).getLsbD j) || decide (ai < j)) (x.slots[j]'hj)
  have hs := Q812Rq.sc_of hwf j hj
  have hjl : j ≤ x.lastIdx := by have := d17; simp only at hj; omega
  unfold Q812Rq.SC at hs ⊢
  split at hs
  · by_cases hb : (x.availMask ||| x.freedMask).getLsbD j = true
    · simp [hb]
    · have hx : x.activeIdx < j := by simpa [hb] using hs
      by_cases hj' : ai < j
      · simp [hj']
      · exfalso; apply hb; simp [BitVec.getLsbD_or, d22 j hx hjl]
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
    refine ⟨?_, by rw [hna]; exact a2, a3, a4, a5, a6⟩
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at a1 ⊢
    exact ⟨a1.1, by omega⟩
  · obtain ⟨a1, a2, a3, a4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := hs
    obtain ⟨cg', hcg', e1, e2, e3, e4, e5, e6, e7⟩ := hfwd cg hcg c3
    refine ⟨?_, a2, a3, a4, cg', hcg', by rw [e1]; exact c1, by rw [e2]; exact c2,
      by rw [e3]; exact c3, by rw [e4]; exact c4, by rw [e5]; exact c5, by rw [e6]; exact c6,
      by rw [e7]; exact c7⟩
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at a1 ⊢
    exact ⟨a1.1, by omega⟩

theorem exG_ne {gid ai : Nat} {x : GroupDesc} (h : x.groupId ≠ gid) : exG gid ai x = x := by
  unfold exG; rw [if_neg h]

theorem exG_le {X : MallocngState} (hsi : StateInv X) {gid ai : Nat} {m : GroupDesc}
    (hm : m ∈ X.groups) (hgid : m.groupId = gid) (h1 : m.activeIdx ≤ ai) {x : GroupDesc}
    (hx : x ∈ X.groups) : x.activeIdx ≤ (exG gid ai x).activeIdx := by
  show x.activeIdx ≤ (if x.groupId = gid then ai else x.activeIdx)
  by_cases hc : x.groupId = gid
  · rw [if_pos hc, nodup_map_inj (si_ids hsi) hx hm (hc.trans hgid.symm)]; exact h1
  · rw [if_neg hc]; exact Nat.le_refl _

/-- The extended state's invariants. -/
theorem si_ex {X : MallocngState} (hsi : StateInv X) {gid ai : Nat} {m : GroupDesc}
    (hm : m ∈ X.groups) (hgid : m.groupId = gid) (h1 : m.activeIdx < ai) (h2 : ai ≤ m.lastIdx) :
    StateInv (exS X gid ai) := by
  have hring := fun sc h => Q812NF.si_ring hsi sc h
  have hfm : Q812Rq.fmeta (exS X gid ai) = Q812Rq.fmeta X := funext (fmeta_ex X gid ai)
  have hle := fun x hx => exG_le hsi hm hgid (Nat.le_of_lt h1) (x := x) hx
  have hids := si_ids hsi
  have hmid : ∀ x ∈ X.groups, x.groupId = gid → x = m := fun x hx e =>
    nodup_map_inj hids hx hm (e.trans hgid.symm)
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  have hwf : ∀ y ∈ (exS X gid ai).groups, GroupWf (exS X gid ai) y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_ex hy
    have hw := i24 x hx
    have huq := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hfwd : ∀ cg ∈ X.groups, cg.mapPages = 0 → ∃ cg' ∈ (exS X gid ai).groups,
        cg'.groupId = cg.groupId ∧ cg'.sc = cg.sc ∧ cg'.mapPages = cg.mapPages ∧
        cg'.parentSlot = cg.parentSlot ∧ cg'.nestingDepth = cg.nestingDepth ∧
        cg'.groupAddr = cg.groupAddr ∧ cg'.nestedBytes = cg.nestedBytes := fun cg hcg _ =>
      ⟨exG gid ai cg, ex_mem hcg, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hu : ∀ a', x.activeIdx ≤ a' → x.sc < 48 → a' < x.lastIdx → ∀ g2 ∈ (exS X gid ai).groups,
        g2.sc = x.sc → g2.activeIdx < g2.lastIdx → g2.groupId = x.groupId := by
      intro a' ha' hsc hlt g2 hg2 e1 e2
      obtain ⟨z, hz, rfl⟩ := mem_ex hg2
      exact huq hsc (by omega) z hz e1 (Nat.lt_of_le_of_lt (hle z hz) e2)
    show GroupWf (exS X gid ai) { x with activeIdx := if x.groupId = gid then ai else x.activeIdx }
    by_cases hc : x.groupId = gid
    · rw [if_pos hc]
      have := hmid x hx hc; subst this
      exact wf_ex hw rfl rfl rfl (Nat.le_of_lt h1) h2 (hu ai (Nat.le_of_lt h1)) hfwd
    · rw [if_neg hc]
      exact wf_ex hw rfl rfl rfl (Nat.le_refl _) hw.2.2.2.2.2.2.1 (hu _ (Nat.le_refl _)) hfwd
  refine ⟨i1, i2, i3, i4, i5, i6, fun h0 => ?_, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18,
    i19, i20, ?_, ?_, fun m hm => ?_, hwf, ?_, fun sc h => ?_, ⟨?_, fun y hy hoff => ?_⟩,
    ⟨i28.1, fun y hy h0 => ?_, fun y hy h1 h2 h3 => ?_, fun y hy h1 => ?_⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := i7 h0
    refine ⟨a1, a2, a3, a4, a5, ?_, a7⟩
    show X.groups.map (exG gid ai) = []
    rw [a6]; rfl
  · show ((X.groups.map (exG gid ai)).map GroupDesc.groupId).Nodup
    rw [List.map_map]; exact i21
  · rw [metas_ex]; exact i22
  · rw [metas_ex]; exact i23 m hm
  · intro y hy pid pidx hp
    obtain ⟨x, hx, rfl⟩ := mem_ex hy
    obtain ⟨pg, hpg, e, h, preq, off, hs⟩ := i25 x hx pid pidx hp
    exact ⟨exG gid ai pg, ex_mem hpg, e, h, preq, off, hs⟩
  · obtain ⟨r1, r2, r3, r4⟩ := hring sc h
    show Q812NF.RingOk (exS X gid ai) sc (X.activeRings[sc]'h)
    refine ⟨r1, fun g' hg' => ?_, fun g' hg' y hy e => ?_, fun i hi y hy e => ?_⟩
    · obtain ⟨x, hx, e1, e2⟩ := r2 g' hg'
      exact ⟨exG gid ai x, ex_mem hx, e1, e2⟩
    · obtain ⟨x, hx, rfl⟩ := mem_ex hy
      exact r3 g' hg' x hx e
    · obtain ⟨x, hx, rfl⟩ := mem_ex hy
      rw [hfm]; exact r4 i hi x hx e
  · show ((X.groups.map (exG gid ai)).flatMap userAllocIds).Nodup
    rw [List.flatMap_map]; exact i27.1
  · obtain ⟨x, hx, rfl⟩ := mem_ex hy; exact i27.2 x hx hoff
  · obtain ⟨x, hx, rfl⟩ := mem_ex hy
    show (if x.groupId = gid then ai else x.activeIdx) = x.lastIdx
    by_cases hc : x.groupId = gid
    · exfalso
      have := hmid x hx hc; subst this
      have := i28.2.1 x hx h0; omega
    · rw [if_neg hc]; exact i28.2.1 x hx h0
  · obtain ⟨x, hx, rfl⟩ := mem_ex hy; exact i28.2.2.1 x hx h1 h2 h3
  · obtain ⟨x, hx, rfl⟩ := mem_ex hy; exact i28.2.2.2 x hx h1

theorem mx_ex {X : MallocngState} (h : MExtraInv X) (gid ai : Nat) : MExtraInv (exS X gid ai) := by
  refine ⟨fun y hy he => ?_, fun y1 hy1 y2 hy2 e1 e2 e => ?_, fun y hy h48 => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_ex hy; exact h.1 x hx he
  · obtain ⟨x1, hx1, rfl⟩ := mem_ex hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_ex hy2
    exact h.2.1 x1 hx1 x2 hx2 e1 e2 e
  · obtain ⟨x, hx, rfl⟩ := mem_ex hy; exact h.2.2 x hx h48

theorem net_ex {X : MallocngState} (h : NoEmptyTrimmed X) (gid ai : Nat) :
    NoEmptyTrimmed (exS X gid ai) := by
  intro y hy ht
  obtain ⟨x, hx, rfl⟩ := mem_ex hy
  exact h x hx ht

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_X
/-!
# q812 `alloc_slot` (Brief T): the span loop of the `active_idx` extension, `0x100bfa4`–`0x100bfb4`

`while ((span ^ (span + size - 1)) < 4096) { cnt++; span += size; }` with `span = 16 + cnt * size`
in `w1`, `cnt` in `w3`, `size` in `w6`. `lpGo size n c`: the final count within `n` rounds,
`lpDn size n c`: the loop ends within `n` rounds. `lp_dn`: for every size class but 0 and every
start count below 34 it ends within 200 rounds (checked by `decide`).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub32)
open Q812L2
open Q812CI (sBc)
open Q812NF (k_add32n k_sub32n)

theorem lp_dn : ∀ sc, sc < 48 → 0 < sc → ∀ c, c < 34 →
    lpDn (sizeClassUnits sc * 16) 200 c = true := by decide

theorem lpGo_ge (size : Nat) : ∀ n c, c ≤ lpGo size n c := by
  intro n
  induction n with
  | zero => intro c; exact Nat.le_refl _
  | succ n ih =>
    intro c
    show c ≤ (if lpT size c then lpGo size n (c + 1) else c)
    split
    · exact Nat.le_trans (Nat.le_succ c) (ih (c + 1))
    · exact Nat.le_refl _

theorem k_addr32n (u : State) (d n m : BitVec 5) (a c : Nat)
    (hn : u.regs.read n = BitVec.ofNat 64 a) (hm : u.regs.read m = BitVec.ofNat 64 c)
    (h : a + c < 2 ^ 32) (hd : (d == 31#5) = false) (hn' : (n == 31#5) = false)
    (hm' : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a + c)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64, CpuState.writeReg, CpuState.advancePC, hd, hn', hm',
    hn, hm, Q812C.awc32_add]
  congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

theorem k_eor32n (u : State) (d n m : BitVec 5) (a c : Nat)
    (hn : u.regs.read n = BitVec.ofNat 64 a) (hm : u.regs.read m = BitVec.ofNat 64 c)
    (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (hd : (d == 31#5) = false) (hn' : (n == 31#5) = false)
    (hm' : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a ^^^ c)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64, CpuState.writeReg, CpuState.advancePC, hd, hn', hm',
    hn, hm]
  congr 1
  have e1 : BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 c) = BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e1, e2]

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {O : Bool → LinuxOsState}
  {v0 : Bool → BitVec 5 → BitVec 64}

/-- The span loop from `0x100bfa4` to its exit `0x100bfb8`. -/
theorem spanLoop (hlt : ∀ b, SP.toNat < (s b).sp.toNat) {size cF : Nat} (hsz : size < 2 ^ 18)
    (H : ∀ T : Bool → State, (∀ b, ∃ u : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100bfb8#64 SP (m b) u none (O b) ∧ u 3#5 = BitVec.ofNat 64 cF ∧
      ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → u j = v0 b j) → TR k s T Q) :
    ∀ n c (S : Bool → State) (v : Bool → BitVec 5 → BitVec 64),
      lpDn size n c = true → lpGo size n c = cF → c + n ≤ 400 →
      (∀ b, SV (E b) (S b) 0x100bfa4#64 SP (m b) (v b) none (O b)) →
      (∀ b, v b 1#5 = BitVec.ofNat 64 (16 + c * size)) → (∀ b, v b 3#5 = BitVec.ofNat 64 c) →
      (∀ b, v b 6#5 = BitVec.ofNat 64 size) →
      (∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → v b j = v0 b j) →
      TR k s S Q := by
  intro n
  induction n with
  | zero => intro c S v hd; exact absurd hd (by simp [lpDn])
  | succ n ih =>
    intro c S v hd hg hcn hS h1 h3 h6 hv
    have hcs : c * size ≤ 400 * 2 ^ 18 := Nat.mul_le_mul (by omega) (by omega)
    have hcs' : (c + 1) * size = c * size + size := by rw [Nat.add_mul, Nat.one_mul]
    -- add w2, w6, w1
    refine stR hS hlt 0xafa4 (.addSubShift .W32 .ADD (.gpr 2#5) (.gpr 6#5) (.gpr 1#5) .LSL 0)
      0x100bfa8#64 2#5 (fun _ => BitVec.ofNat 64 (size + (16 + c * size))) rfl
      (fun b => by
        rw [k_addr32n _ 2#5 6#5 1#5 size (16 + c * size) (by rw [(hS b).regs]; exact h6 b)
          (by rw [(hS b).regs]; exact h1 b) (by omega) rfl rfl rfl, (hS b).pc]; rfl)
      (fun T1 hT1 => ?_)
    -- sub w0, w2, #1
    refine stR hT1 hlt 0xafa8 (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 2#5) 0x001#12 false)
      0x100bfac#64 0#5 (fun _ => BitVec.ofNat 64 (size + (16 + c * size) - 1)) rfl
      (fun b => by
        rw [k_sub32n _ 0#5 2#5 _ (size + (16 + c * size)) 1 (by rw [(hT1 b).regs]; simp)
          (by omega) (by omega) rfl rfl rfl, (hT1 b).pc]; rfl)
      (fun T2 hT2 => ?_)
    -- eor w0, w0, w1
    refine stR hT2 hlt 0xafac (.logicalShift .W32 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0)
      0x100bfb0#64 0#5
      (fun _ => BitVec.ofNat 64 ((size + (16 + c * size) - 1) ^^^ (16 + c * size))) rfl
      (fun b => by
        rw [k_eor32n _ 0#5 0#5 1#5 (size + (16 + c * size) - 1) (16 + c * size)
          (by rw [(hT2 b).regs]; simp) (by rw [(hT2 b).regs]; simp [upd, h1 b]) (by omega) (by omega)
          rfl rfl rfl, (hT2 b).pc]; rfl)
      (fun T3 hT3 => ?_)
    have hx : (size + (16 + c * size) - 1) ^^^ (16 + c * size) < 2 ^ 31 :=
      Nat.xor_lt_two_pow (by omega) (by omega)
    -- cmp w0, #0xfff
    refine stF hT3 hlt 0xafb0 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0xfff#12 false) 0x100bfb4#64
      (fun _ => fsub32 (BitVec.ofNat 64 ((size + (16 + c * size) - 1) ^^^ (16 + c * size))) 0xfff#64)
      rfl (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub32]) (fun T4 hT4 => ?_)
    have hc : ConditionHolds .LE
        (fsub32 (BitVec.ofNat 64 ((size + (16 + c * size) - 1) ^^^ (16 + c * size))) 0xfff#64) =
        lpT size c := by
      have e1 : (BitVec.ofNat 64 ((size + (16 + c * size) - 1) ^^^ (16 + c * size))).toNat =
          (size + (16 + c * size) - 1) ^^^ (16 + c * size) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [Q812C.c_le32 _ _ (by rw [e1]; omega) (by decide), e1]; rfl
    by_cases ht : lpT size c = true
    · have hd' : lpDn size n (c + 1) = true := by simpa [lpDn, ht] using hd
      have hg' : lpGo size n (c + 1) = cF := by simpa [lpGo, ht] using hg
      refine sBc hT4 hlt 0xafb4 .LE 0xffffffffffffffe8#64 0x100bf9c#64 rfl
        (by rw [hc, ht]; rfl) (fun T5 hT5 => ?_)
      -- add w3, w3, #1
      refine stR hT5 hlt 0xaf9c (.addSubImm .W32 .ADD (.gpr 3#5) (.gpr 3#5) 0x001#12 false)
        0x100bfa0#64 3#5 (fun _ => BitVec.ofNat 64 (c + 1)) rfl
        (fun b => by
          rw [k_add32n _ 3#5 3#5 _ c 1 (by rw [(hT5 b).regs]; simp [upd, h3 b]) (by omega) rfl rfl rfl,
            (hT5 b).pc]; rfl)
        (fun T6 hT6 => ?_)
      -- mov w1, w2
      refine stR hT6 hlt 0xafa0 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr (.gpr 2#5) .LSL 0)
        0x100bfa4#64 1#5 (fun _ => BitVec.ofNat 64 (size + (16 + c * size))) rfl
        (fun b => by
          rw [x_movw _ 1#5 2#5 rfl rfl, (hT6 b).regs, (hT6 b).pc]
          simp [upd]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega)
        (fun T7 hT7 => ?_)
      refine ih (c + 1) T7 _ hd' hg' (show c + 1 + n ≤ 400 by omega) (fun b => (hT7 b).weak) (fun b => by simp [upd]; congr 1; rw [hcs']; omega)
        (fun b => by simp [upd]) (fun b => by simp [upd, h6 b]) (fun b j a0 a1 a2 a3 => ?_)
      simp [upd, a0, a1, a2, a3, hv b j a0 a1 a2 a3]
    · have hf : lpT size c = false := by simpa using ht
      have hcF : c = cF := by rw [← hg]; simp [lpGo, hf]
      refine sBc hT4 hlt 0xafb4 .LE 0xffffffffffffffe8#64 0x100bfb8#64 rfl
        (by rw [hc, hf]; rfl) (fun T5 hT5 => H T5 (fun b => ⟨_, (hT5 b).weak, ?_, fun j a0 a1 a2 a3 => ?_⟩))
      · simp [upd, h3 b, hcF]
      · simp [upd, a0, a1, a2, a3, hv b j a0 a1 a2 a3]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_Y
/-!
# q812 `alloc_slot` (Brief T): `AvS` of the extended state

`hdr_own`: the header byte `x.groupAddr + 8` (`active_idx`) of a group is no frame byte (`NIX`) of
another group (by the footprint trichotomy `Q812Fr2.tri`). `groupRep_ex`, `mrep_ex`: `GroupRep`
and `MRep` after a store of that byte with the new `active_idx` in its low 5 bits.
`avS_ex`: the `AvS` state after the extension. `AvS.ld`: the image stays loaded in an `AvS` state.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (fa hgOf si_len anl_vm ML mgrow_congr si_init libc3_img grp_meta si_metas)
open Q812L2

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)}

theorem hdr_toNat (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    (x.groupAddr + 8#64).toNat = x.groupAddr.toNat + 8 ∧ 8 < fpLen x := by
  have F := gfacts (si_wf hsi x hx)
  have := Nat.le_mul_of_pos_left x.stride (Nat.succ_pos x.lastIdx)
  have := F.fp; have := F.bound; have := F.stride
  exact ⟨toNat_add_ofNat x.groupAddr 8 (by omega), by omega⟩

theorem hdr_top (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    InTopGroup st (x.groupAddr + 8#64) := by
  obtain ⟨e, h8⟩ := hdr_toNat hsi hx
  exact fp_top hsi _ x hx (Nat.lt_succ_self _) (by unfold InFp InRange; rw [e]; omega)

theorem hdr_notMeta (hsep : MSep env st rs) (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups)
    {a : BitVec 64} (ha : InMetaArea st a) : a ≠ x.groupAddr + 8#64 := fun e =>
  Q812NF.top_notMeta hsep (hdr_top hsi hx) (e ▸ ha)

theorem hdr_reg (hsep : MSep env st rs) (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    2 ^ 16 ≤ (x.groupAddr + 8#64).toNat ∧ (x.groupAddr + 8#64).toNat < 2 ^ 48 ∧
      ¬ env.others (x.groupAddr + 8#64) ∧ ¬ InImage (x.groupAddr + 8#64) :=
  hsep.1 _ (Or.inl (hdr_top hsi hx))

/-- The header byte of `x` is no frame byte of another group. -/
theorem hdr_own (hsi : StateInv st) (hsep : MSep env st rs) {x z : GroupDesc} (hx : x ∈ st.groups)
    (hz : z ∈ st.groups) (hne : z.groupId ≠ x.groupId) {y : Nat} (hy : y < fpLen z) (hn : NIX z y) :
    z.groupAddr + BitVec.ofNat 64 y ≠ x.groupAddr + 8#64 := by
  intro e
  have Fz := gfacts (si_wf hsi z hz)
  obtain ⟨hxN, h8⟩ := hdr_toNat hsi hx
  have hzN : (z.groupAddr + BitVec.ofNat 64 y).toNat = z.groupAddr.toNat + y :=
    toNat_add_ofNat _ _ (by have := Fz.bound; omega)
  have hfz : InFp z (z.groupAddr + BitVec.ofNat 64 y) := by unfold InFp InRange; rw [hzN]; omega
  have hfx : InFp x (z.groupAddr + BitVec.ofNat 64 y) := by
    rw [e]; unfold InFp InRange; rw [hxN]; omega
  have ha : (z.groupAddr + BitVec.ofNat 64 y).toNat = x.groupAddr.toNat + 8 := by rw [e, hxN]
  rcases tri hsi hsep _ z x hz hx (Nat.lt_succ_self _) hfz hfx with e1 | e1 | e1
  · exact hne (by rw [e1])
  · obtain ⟨c, hc, hcx⟩ := anc_dec e1
    have hca : InFp c (z.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcx with rfl | hcx
      · exact hfx
      · exact anc_fp hsi hcx hfx
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have := (hiff _).1 hca
    refine hn k hk o c.nestedBytes (by rw [hsk]; rfl) ?_
    unfold InSlotInt at this; rw [hzN] at this; omega
  · obtain ⟨c, hc, hcz⟩ := anc_dec e1
    have hca : InFp c (z.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcz with rfl | hcz
      · exact hfz
      · exact anc_fp hsi hcz hfz
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have := (hiff _).1 hca
    unfold InSlotInt at this; rw [ha] at this; omega

theorem flight_meta (hsi : StateInv st) {fl : List (BitVec 64)} (hfl : FlightOk st fl) {a : BitVec 64}
    (h : InFlight fl a) : InMetaArea st a := by
  obtain ⟨f, hf, hr⟩ := h
  obtain ⟨⟨ma, hma, k, hk, rfl⟩, -, -⟩ := hfl.2 f hf
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  refine ⟨ma, hma, ?_⟩
  unfold InRange at hr ⊢
  rw [toNat_add_ofNat _ _ (by omega)] at hr
  omega

end

/-- `GroupRep` after a store of the header byte. -/
theorem groupRep_ex {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g) {ai : Nat}
    (hb : ∀ y, y < fpLen g → NIX g y → y ≠ 8 →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y))
    (h9' : m'.read8 (g.groupAddr + 8#64) &&& 0x1f#8 = BitVec.ofNat 8 (ai % 32))
    (h : GroupRep m g) : GroupRep m' { g with activeIdx := ai } := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hb' : ∀ y, (y < fpLen g ∧ NIX g y ∧ y ≠ 8) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2.1 hy.2.2
  have hfp := F.fp
  have hS := F.stride
  have hl := Nat.le_mul_of_pos_left g.stride (Nat.succ_pos g.lastIdx)
  refine ⟨bytesAt_off0 hp _ hm (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_off hp _ hm 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_off hp _ hm 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    bytesAt_off hp _ hm 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4,
    bytesAt_off hp _ hm 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_off hp _ hm 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by
      rw [len_leBytes64] at hi; exact ⟨by omega, nix_lt12 (by omega), by omega⟩) h7,
    isRw_tr hp h8, h9', rwAt_tr hp h10, ?_, ?_, ?_⟩
  · intro idx hidx
    exact slotRep_tr hp F hidx (fun y hy => hb y (SR_nix F hidx hy).1 (SR_nix F hidx hy).2
      (by have := hy.1; omega)) (h11 idx hidx)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    refine ⟨bytesAt_off hp _ hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
    simp at hi; subst hi; simp only [Nat.add_zero]
    have := F.top hpos
    exact ⟨by unfold GroupDesc.stride at *; dsimp only at *; omega, nix_end F, by omega⟩
  · intro h0 hlt
    refine bytesAt_off hp _ hb' _ (fun i hi => ?_) (h13 h0 hlt)
    simp at hi; subst hi; simp only [Nat.add_zero]
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact ⟨by omega, nix_end F, by omega⟩

/-- `MRep` after the header byte store. -/
theorem mrep_ex {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {s : State}
    {m' : Memory} {g : GroupDesc} (hsi : StateInv st) (hsep : MSep env st rs)
    (hg : g ∈ st.groups) (hrep : MRep s st) (hp : PV s.mem m') {ai : Nat}
    (hun : ∀ a, a ≠ g.groupAddr + 8#64 → m'.read8 a = s.mem.read8 a)
    (h9 : m'.read8 (g.groupAddr + 8#64) &&& 0x1f#8 = BitVec.ofNat 8 (ai % 32)) :
    MRep { s with mem := m' } (exS st g.groupId ai) := by
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
  have hR := hdr_reg hsep hsi hg
  have hstat : ∀ a, HeapStatic a → m'.read8 a = s.mem.read8 a :=
    fun a ha => hun a (fun e => hR.2.2.2 (e ▸ heapStatic_image ha))
  have hmeta : ∀ a, InMetaArea st a → m'.read8 a = s.mem.read8 a :=
    fun a ha => hun a (hdr_notMeta hsep hsi hg ha)
  have hctx' : CtxRep m' st := ctxRep_tr hp hstat hctx
  refine ⟨?_, fun ma hma => metaAreaRep_tr hp hsi hmeta hma (hmas ma hma),
    fun i hi => freeMetaRep_tr hp hsi hmeta (List.getElem_mem hi) (hfree i hi), fun y hy => ?_,
    fun i hi => by rw [(hp _).1]; exact hav i hi, hb1, hb2⟩
  · have c := hctx'
    dsimp only [CtxRep] at c ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20⟩ := c
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
      fun sc hsc => by rw [activeHead_ex]; exact c12 sc hsc,
      c13, c14, c15, c16, c17, c18, c19, c20⟩
  · obtain ⟨x, hx, rfl⟩ := mem_ex hy
    have F := gfacts (si_wf hsi x hx)
    have hm : ∀ y, y < 40 →
        m'.read8 (x.metaAddr + BitVec.ofNat 64 y) = s.mem.read8 (x.metaAddr + BitVec.ofNat 64 y) :=
      fun y hy => hmeta _ (Q812Rq.metaIn hsi hx hy)
    by_cases hxg : x.groupId = g.groupId
    · have := nodup_map_inj (si_ids hsi) hx hg hxg
      subst this
      show GroupRep m' { x with activeIdx := if x.groupId = x.groupId then ai else x.activeIdx }
      rw [if_pos rfl]
      obtain ⟨hxN, -⟩ := hdr_toNat hsi hx
      exact groupRep_ex hp F (fun y hy _ h8 => hun _ (fun e => h8 (by
        have := congrArg BitVec.toNat e
        rw [hxN, toNat_add_ofNat _ _ (by have := F.bound; omega)] at this; omega))) hm h9
        (hgroups x hx)
    · rw [exG_ne hxg]
      exact groupRep_tr hp F (fun y hy hn => hun _ (hdr_own hsi hsep hg hx hxg hy hn)) hm
        (hgroups x hx)

theorem mbody_exF {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} {gid ai : Nat} (hB : MBody env L st rs fl s)
    (h1 : st.initDone = 1)
    (hp : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (hl : ∀ a, InImage a → s'.mem.read8 a = s.mem.read8 a)
    (hrep : MRep s' (exS st gid ai)) : MBody env L (exS st gid ai) rs fl s' := by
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
  exact mbody_ex.2 ⟨hrep, hsep, habs, hlive', hstart', hanon', hom', hair, hrm', hcnt, hfl, hl3', hl48'⟩

theorem mgrow_ex {st X : MallocngState} {rs rs' : List (BitVec 64 × Nat)} {fl : List (BitVec 64)}
    {s₀ s : State} (h : MGrow st X rs rs' fl s₀ s) (gid ai : Nat) :
    MGrow st (exS X gid ai) rs rs' fl s₀ s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  refine ⟨by rw [mPhys_ex]; exact a1, fun a ha => (a2 a ha).imp id reg_ex.2,
    fun a ha => reg_ex.2 (a3 a ha), a4, a5, fun h => by rw [len_ex]; exact a6 h, a7, a8⟩

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The image stays loaded in an `AvS` state. -/
theorem AvS.ld (c : SC env p s) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : AvS env p s X HW M) (b : Bool) : ImageLoaded { s b with mem := M b } :=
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

/-- The `AvS` state after the `active_idx` extension of `m` to `ai`. -/
theorem avS_ex (c : SC env p s) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : AvS env p s X HW M) {m : GroupDesc} (hm : m ∈ X.groups) {ai : Nat}
    (h1 : m.activeIdx < ai) (h2 : ai ≤ m.lastIdx) {V : BitVec 8}
    (hV : V &&& 0x1f#8 = BitVec.ofNat 8 (ai % 32)) :
    AvS env p s (exS X m.groupId ai) (fun a => HW a ∨ a = m.groupAddr + 8#64)
      (fun b => (M b).write8 (m.groupAddr + 8#64) V) := by
  have hgr : ∀ b, GroupRep (M b) m := fun b => (A.body b).1.2.2.2.1 m hm
  have hsep0 : MSep env X p.rs := (A.body false).2.1
  have habs0 : MAbs X p.L := (A.body false).2.2.1
  have hR := hdr_reg hsep0 A.si hm
  have hrw : ∀ b, IsRw (M b) (m.groupAddr + 8#64) := fun b => (hgr b).2.2.2.2.2.2.2.1
  have WM : ∀ b, Q772.Wrote (fun a => a = m.groupAddr + 8#64) (M b)
      ((M b).write8 (m.groupAddr + 8#64) V) := fun b => Q772.Wrote.w8 V rfl (hrw b)
  have hpv : ∀ b, PV (M b) ((M b).write8 (m.groupAddr + 8#64) V) :=
    fun b a => ⟨(WM b).perm a, (WM b).vm a⟩
  have hinit := si_init A.si hm
  have hfl : FlightOk X p.fl := (A.body false).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨si_ex A.si hm rfl h1 h2, mx_ex A.mx _ _, net_ex A.net _ _, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b a ha => ?_, fun a ha hi => ?_, fun a ha => ?_,
    A.low.w8 _ _, fun b => ?_, fun a h => A.reg a (reg_ex.1 h)⟩
  · refine mbody_exF (s := { s b with mem := M b }) (A.body b) hinit (fun a => hpv b a)
      (fun a hi => (WM b).rd a (fun e => hR.2.2.2 (e ▸ hi))) ?_
    refine mrep_ex (s := { s b with mem := M b }) A.si hsep0 hm (A.body b).1 (hpv b)
      (fun a ha => (WM b).rd a ha) ?_
    show ((M b).write8 (m.groupAddr + 8#64) V).read8 (m.groupAddr + 8#64) &&& 0x1f#8 = _
    rw [Q772.read8_write8, if_pos rfl]; exact hV
  · exact anl_vm (s := { s b with mem := M b }) (fun a => (WM b).vm a) rfl rfl (A.anl b)
  · exact ((A.wr b).mono (fun a h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))).trans
      ((WM b).mono (fun a h => Or.inr (Or.inr h)))
  · have hfrd : ∀ i, i < 12 → ((M b).write8 (m.groupAddr + 8#64) V).read64
        (fa (aB (s false).sp) i) = (M b).read64 (fa (aB (s false).sp) i) := fun i hi =>
      Q772.read64_congr (P := FA (aB (s false).sp))
        (fun a ha => (WM b).rd a (fun e => hR.2.2.1 (e ▸ (c.faOth b ha).1)))
        _ (fun j hj => fa_inSetA _ i hi j hj)
    unfold FR
    rw [hfrd 0 (by decide), hfrd 1 (by decide), hfrd 4 (by decide), hfrd 5 (by decide),
      hfrd 6 (by decide), hfrd 7 (by decide), hfrd 8 (by decide), hfrd 9 (by decide)]
    exact A.fr b
  · rcases ha with ha | ha
    · exact A.hwrw b a ha
    · subst ha
      exact Q772.isRw_congr ⟨((A.wr b).perm _).symm, ((A.wr b).vm _).symm⟩ (hrw b)
  · rcases ha with ha | ha
    · exact A.hwimg a ha hi
    · exact absurd (ha ▸ hi) hR.2.2.2
  · rcases ha with ha | ha
    · exact A.hwfp a ha
    · subst ha
      have htop := hdr_top A.si hm
      refine Or.inl ⟨A.reg _ (Or.inl htop), ?_, fun hf => Q812NF.top_notMeta hsep0 htop
        (flight_meta A.si hfl hf)⟩
      have := (frame_noLive A.si hsep0 habs0 hm (y := 8) (hdr_toNat A.si hm).2 (nix_lt12 (by omega))).1
      exact this
  · exact mgrow_congr (mgrow_ex (A.grow b) _ _) rfl (fun _ => rfl) rfl (fun a => (WM b).perm a)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_Z
/-!
# q812 `alloc_slot` (Brief T): the `active_idx` extension, `0x100bf74`–`0x100bfe0`

A lone group with `act & freed = 0` (so `active_idx < last_idx`: the head has `freed ≠ 0`):
`cnt = active_idx + 2`, `size = size_classes[sc] * 16`, `span = 16 + size * cnt`, the span loop
(`spanLoop`), `cnt = min (cnt, last_idx + 1)`, `active_idx = cnt - 1` stored into the low 5 bits
of the group header byte (`bfxil`, `strb`), then `activate_group` (`avActv_of`) on `exS`.

`avExt_of : AvExt k env`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub32 fsub64)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa hgOf si_len anl_vm ML sSt sBc)
open Q812NF (actM k_add32n k_sub32n k_x_b zF8_toNat zF_dec)

theorem lpGo_le (size : Nat) : ∀ n c, lpGo size n c ≤ c + n := by
  intro n
  induction n with
  | zero => intro c; exact Nat.le_refl _
  | succ n ih =>
    intro c
    show (if lpT size c then lpGo size n (c + 1) else c) ≤ c + (n + 1)
    split
    · have := ih (c + 1); omega
    · omega

theorem hgOf_ex (X : MallocngState) (gid ai c : Nat) {m : GroupDesc} (h : hgOf X c = some m) :
    hgOf (exS X gid ai) c = some (exG gid ai m) := by
  unfold hgOf at h ⊢
  show (match (X.activeRings.getD c []).head? with
    | none => none
    | some g => (X.groups.map (exG gid ai)).find? (fun x : GroupDesc => x.groupId == g)) = _
  cases hh : (X.activeRings.getD c []).head? with
  | none => rw [hh] at h; cases h
  | some g =>
    rw [hh] at h; dsimp only at h ⊢
    rw [List.find?_map]
    have : ((fun x => x.groupId == g) ∘ exG gid ai) = (fun x => x.groupId == g) := by
      funext x; rfl
    rw [this, h]; rfl

theorem ringEx_ex {X : MallocngState} {sc : Nat} (h : RingEx X sc) (gid ai : Nat) :
    RingEx (exS X gid ai) sc := by
  intro y hy hr
  obtain ⟨x, hx, rfl⟩ := mem_ex hy
  exact h x hx hr

theorem bf_low2 (B : BitVec 8) (a : Nat) (ha : a < 32) :
    BitVec.setWidth 8 ((BitVec.setWidth 64 B &&& 4294967264#64) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 a) &&& 31#64)) &&& 0x1f#8 = BitVec.ofNat 8 (a % 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Nat.mod_eq_of_lt ha]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
      Nat.testBit_mod_two_pow]
  all_goals
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show a < 2 ^ 5 by omega)
        (Nat.pow_le_pow_right (by decide) (by decide)))]
    rfl

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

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
open Q812NF (cR cA cPv cN RingOk ringNext_get ringPrev_get eidx_get' map_eraseIdx' nodup_idx
  ringNext_erase ringPrev_erase fmeta_mem si_ring si_metas' stM)

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812AS

section
variable {X : MallocngState} {y : GroupDesc} {ri : Nat}

theorem DI.R_eq (C : DI X y ri) : _root_.Q812NF.cR X y = X.activeRings[y.sc]'C.hsc := by
  simp [_root_.Q812NF.cR, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem C.hsc]

theorem DI.ring (C : DI X y ri) : RingOk X y.sc (_root_.Q812NF.cR X y) := by
  rw [C.R_eq]; exact si_ring C.hsi y.sc C.hsc

theorem DI.grp (C : DI X y ri) {gid : Nat} (h : gid ∈ _root_.Q812NF.cR X y) :
    ∃ g ∈ X.groups, g.groupId = gid ∧ g.sc = y.sc := C.ring.2.1 gid h

theorem DI.A_get (C : DI X y ri) {k : Nat} (hk : k < (_root_.Q812NF.cR X y).length) {g : GroupDesc}
    (hg : g ∈ X.groups) (e : g.groupId = (_root_.Q812NF.cR X y)[k]) :
    (cA X y)[k]'(by rw [C.A_len]; exact hk) = g.metaAddr := by
  simp only [cA, List.getElem_map]
  rw [← e]; exact fmeta_mem (si_ids C.hsi) hg

theorem DI.A_nodup (C : DI X y ri) : (cA X y).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  refine C.ring.1.imp_of_mem (fun {a b} ha hb hne e => hne ?_)
  obtain ⟨g, hg, e1, -⟩ := C.grp ha
  obtain ⟨g', hg', e1', -⟩ := C.grp hb
  rw [← e1, ← e1', fmeta_mem (si_ids C.hsi) hg, fmeta_mem (si_ids C.hsi) hg'] at e
  rw [← e1, ← e1', nodup_map_inj (si_metas' C.hsi) hg hg' e]

theorem DI.links (C : DI X y ri) : y.prevMeta = cPv X y ri ∧ y.nextMeta = cN X y ri :=
  C.ring.2.2.2 ri C.hri y C.yl C.hR.symm

theorem DI.meta_iff (C : DI X y ri) {z : GroupDesc} (hz : z ∈ X.groups) {o : Nat}
    (ho : o < (_root_.Q812NF.cR X y).length) (e : z.groupId = (_root_.Q812NF.cR X y)[o]) {p : Nat} (hp : p < (_root_.Q812NF.cR X y).length) :
    z.metaAddr = (cA X y)[p]'(by rw [C.A_len]; exact hp) ↔ o = p := by
  rw [← C.A_get ho hz e]
  constructor
  · intro h; exact nodup_idx C.A_nodup _ _ h
  · rintro rfl; rfl

theorem DI.entry_ne (C : DI X y ri) {o : Nat} (ho : o < (_root_.Q812NF.cR X y).length) (hne : o ≠ ri) :
    (_root_.Q812NF.cR X y)[o] ≠ y.groupId := by
  rw [← C.hR]; intro h; exact hne (nodup_idx C.ring.1 ho C.hri h)

theorem DI.np (C : DI X y ri) {z : GroupDesc} (hz : z ∈ X.groups)
    (h : z.metaAddr = cN X y ri ∨ z.metaAddr = cPv X y ri) : z.groupId ∈ _root_.Q812NF.cR X y ∧ z.sc = y.sc := by
  have hn := C.h2
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  have key : ∀ p (hp : p < (_root_.Q812NF.cR X y).length), z.metaAddr = (cA X y)[p]'(by rw [C.A_len]; exact hp) →
      z.groupId ∈ _root_.Q812NF.cR X y ∧ z.sc = y.sc := by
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

/-- `fD` leaves groups off `y`'s ring alone. -/
theorem DI.fD_off (C : DI X y ri) {z : GroupDesc} (hz : z ∈ X.groups)
    (h : z.groupId ∉ _root_.Q812NF.cR X y ∨ z.sc ≠ y.sc) : fD X y ri z = z := by
  have hzy : z.groupId ≠ y.groupId := by
    intro e
    have := nodup_map_inj (si_ids C.hsi) hz C.yl e
    subst this
    rcases h with h | h
    · exact h (C.hR ▸ List.getElem_mem C.hri)
    · exact h rfl
  have hN : z.metaAddr ≠ cN X y ri := fun e => by
    have := C.np hz (Or.inl e)
    rcases h with h | h
    · exact h this.1
    · exact h this.2
  have hP : z.metaAddr ≠ cPv X y ri := fun e => by
    have := C.np hz (Or.inr e)
    rcases h with h | h
    · exact h this.1
    · exact h this.2
  unfold fD
  rw [if_neg hzy, if_neg hzy, if_neg hN, if_neg hP]

theorem DI.ring_ne (C : DI X y ri) {sc : Nat} (hsc : sc < X.activeRings.length) (hne : sc ≠ y.sc) :
    (stD X y ri).activeRings[sc]'(by rw [C.stD_len]; exact hsc) = X.activeRings[sc]'hsc :=
  List.getElem_set_ne (Ne.symm hne) _

theorem DI.ring_eq (C : DI X y ri) :
    (stD X y ri).activeRings[y.sc]'(by rw [C.stD_len]; exact C.hsc) = (_root_.Q812NF.cR X y).eraseIdx ri :=
  List.getElem_set_self _

theorem DI.fm_erase (C : DI X y ri) :
    ((_root_.Q812NF.cR X y).eraseIdx ri).map (fmeta (stD X y ri)) = (cA X y).eraseIdx ri := by
  rw [List.map_congr_left (g := fmeta X) (fun gid _ => fmeta_stD gid)]
  exact map_eraseIdx' _ _ _

/-- The ring of `y` after the unlink. -/
theorem DI.ringSelf (C : DI X y ri) :
    RingOk (stD X y ri) y.sc ((_root_.Q812NF.cR X y).eraseIdx ri) := by
  have hn := C.h2
  have hri := C.hri
  have hl : ((_root_.Q812NF.cR X y).eraseIdx ri).length = (_root_.Q812NF.cR X y).length - 1 := by
    rw [List.length_eraseIdx, if_pos hri]
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  refine ⟨C.ring.1.eraseIdx ri, fun gid hgid => ?_, fun gid hgid g hg hgg => ?_,
    fun j hj g hg hgj => ?_⟩
  · obtain ⟨o, ho, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hgid
    obtain ⟨z, hz, e1, e2⟩ := C.grp (List.getElem_mem ho)
    exact ⟨fD X y ri z, fD_mem hz, e1, e2⟩
  · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
    obtain ⟨j, hj, hjg⟩ := List.getElem_of_mem hgid
    rw [List.getElem_drop] at hjg
    have hj' : 1 + j < ((_root_.Q812NF.cR X y).eraseIdx ri).length := by
      have := List.length_drop (l := (_root_.Q812NF.cR X y).eraseIdx ri) (i := 1); omega
    obtain ⟨o, ho, eo, hO⟩ := eidx_get' hri hj'
    rw [eo] at hjg
    have ho1 : 1 ≤ o := by rw [hO]; split <;> omega
    have hzg : z.groupId = (_root_.Q812NF.cR X y)[o] := hgg.trans hjg.symm
    have hin : gid ∈ (_root_.Q812NF.cR X y).drop 1 := by
      rw [← hjg]
      have : (_root_.Q812NF.cR X y)[o] = ((_root_.Q812NF.cR X y).drop 1)[o - 1]'(by rw [List.length_drop]; omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [this]; exact List.getElem_mem _
    exact C.ring.2.2.1 gid hin z hz (by rw [hzg, hjg])
  · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
    have hj' : j < (_root_.Q812NF.cR X y).length - 1 := hl ▸ hj
    rw [C.fm_erase, ringPrev_erase (by rw [C.A_len]; omega) (by rw [C.A_len]; exact hri)
      (by rw [C.A_len]; exact hj'),
      ringNext_erase (by rw [C.A_len]; omega) (by rw [C.A_len]; exact hri) (by rw [C.A_len]; exact hj')]
    obtain ⟨o, ho, eo, hO⟩ := eidx_get' hri hj
    rw [eo] at hgj
    simp only [C.A_len]
    rw [← hO]
    have hzg : z.groupId = (_root_.Q812NF.cR X y)[o] := hgj
    have hoi : o ≠ ri := by rw [hO]; split <;> omega
    have hzy : z.groupId ≠ y.groupId := by rw [hzg]; exact C.entry_ne ho hoi
    obtain ⟨l1, l2⟩ := C.ring.2.2.2 o ho z hz hzg
    have hN : cN X y ri = (cA X y)[(ri + 1) % (_root_.Q812NF.cR X y).length]'(by
        rw [C.A_len]; exact Nat.mod_lt _ (by omega)) := by
      show ringNext (cA X y) ri = _
      rw [ringNext_get hA0]; simp only [C.A_len]
    have hP : cPv X y ri = (cA X y)[(ri + (_root_.Q812NF.cR X y).length - 1) % (_root_.Q812NF.cR X y).length]'(by
        rw [C.A_len]; exact Nat.mod_lt _ (by omega)) := by
      show ringPrev (cA X y) ri = _
      rw [ringPrev_get hA0]; simp only [C.A_len]
    constructor
    · show (if z.groupId = y.groupId then 0#64 else
        if z.metaAddr = cN X y ri then cPv X y ri else z.prevMeta) = _
      rw [if_neg hzy]
      by_cases h : o = (ri + 1) % (_root_.Q812NF.cR X y).length
      · rw [if_pos h, if_pos (by rw [hN]; exact (C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).2 h)]
      · rw [if_neg h, if_neg (by
          rw [hN]; exact fun e => h ((C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).1 e))]
        exact l1
    · show (if z.groupId = y.groupId then 0#64 else
        if z.metaAddr = cPv X y ri then cN X y ri else z.nextMeta) = _
      rw [if_neg hzy]
      by_cases h : o = (ri + (_root_.Q812NF.cR X y).length - 1) % (_root_.Q812NF.cR X y).length
      · rw [if_pos h, if_pos (by rw [hP]; exact (C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).2 h)]
      · rw [if_neg h, if_neg (by
          rw [hP]; exact fun e => h ((C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).1 e))]
        exact l2

/-- Groups on another ring. -/
theorem DI.ringOther (C : DI X y ri) {sc : Nat} (hsc : sc < X.activeRings.length) (hne : sc ≠ y.sc) :
    RingOk (stD X y ri) sc (X.activeRings[sc]'hsc) := by
  obtain ⟨r1, r2, r3, r4⟩ := si_ring C.hsi sc hsc
  have hids := si_ids C.hsi
  have hsc' : ∀ {z : GroupDesc}, z ∈ X.groups → z.groupId ∈ X.activeRings[sc]'hsc → z.sc = sc := by
    intro z hz hgid
    obtain ⟨g, hg, e1, e2⟩ := r2 _ hgid
    rw [nodup_map_inj hids hz hg e1.symm]; exact e2
  refine ⟨r1, fun gid hgid => ?_, fun gid hgid g hg hgg => ?_, fun j hj g hg hgj => ?_⟩
  · obtain ⟨g, hg, e1, e2⟩ := r2 gid hgid
    exact ⟨fD X y ri g, fD_mem hg, e1, e2⟩
  · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
    exact r3 gid hgid z hz hgg
  · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
    have hin : z.groupId ∈ X.activeRings[sc]'hsc := by
      rw [show z.groupId = _ from hgj]; exact List.getElem_mem hj
    rw [C.fD_off hz (Or.inr (by rw [hsc' hz hin]; exact hne))]
    have hmap : (X.activeRings[sc]'hsc).map (fmeta (stD X y ri)) =
        (X.activeRings[sc]'hsc).map (fmeta X) :=
      List.map_congr_left (fun gid _ => fmeta_stD gid)
    rw [hmap]
    exact r4 j hj z hz hgj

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

theorem DI.si (C : DI X y ri) (hya : y.availMask = 0#32) (hyf : y.freedMask = 0#32) :
    StateInv (stD X y ri) := by
  have hids := si_ids C.hsi
  have hyl := C.yl
  have hsi' := C.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi'
  have hmeta : (stD X y ri).groups.map GroupDesc.metaAddr = X.groups.map GroupDesc.metaAddr :=
    stD_map _ (fun _ => rfl)
  have hgid : (stD X y ri).groups.map GroupDesc.groupId = X.groups.map GroupDesc.groupId :=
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
    exact wf_upd (Y := stD X y ri) hw (p := (fD X y ri z).prevMeta) (n := (fD X y ri z).nextMeta)
      rfl rfl rfl rfl hand0 ha0 hf0 hfb0 id
      (fun g2 hg2 => by
        obtain ⟨z2, hz2, rfl⟩ := mem_stD.1 hg2
        exact ⟨z2, hz2, rfl, rfl, rfl, rfl⟩)
      (fun cg hcg _ => ⟨fD X y ri cg, fD_mem hcg, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · intro g hg pid pidx hp
    obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
    obtain ⟨pg, hpg, h1, h2, preq, off, h3⟩ := c25 z hz pid pidx hp
    exact ⟨fD X y ri pg, fD_mem hpg, h1, h2, preq, off, h3⟩
  · intro sc hsc
    have hsc' : sc < X.activeRings.length := by rw [← C.stD_len]; exact hsc
    show RingOk (stD X y ri) sc ((stD X y ri).activeRings[sc]'hsc)
    by_cases e : sc = y.sc
    · subst e
      rw [C.ring_eq]
      exact C.ringSelf
    · rw [C.ring_ne hsc' e]
      exact C.ringOther hsc' e
  · refine ⟨?_, fun g hg h => ?_⟩
    · have e : (stD X y ri).groups.flatMap userAllocIds = X.groups.flatMap userAllocIds := by
        show (X.groups.map _).flatMap userAllocIds = _
        rw [List.flatMap_map]
        rfl
      rw [e]
      exact c27.1
    · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
      by_cases hzy : z.groupId = y.groupId
      · have := nodup_map_inj hids hz hyl hzy
        subst this
        rw [fD_self hzy]
        exact ⟨rfl, rfl, fun _ => ⟨hya, hyf⟩⟩
      change (z.sc ≥ 48 ∨ ∀ (hsc : z.sc < (stD X y ri).activeRings.length),
        z.groupId ∉ (stD X y ri).activeRings[z.sc]'hsc) at h
      have hstuff : (z.sc ≥ 48 ∨ ∀ (hsc : z.sc < X.activeRings.length),
          z.groupId ∉ X.activeRings[z.sc]'hsc) ∧ (z.groupId ∉ _root_.Q812NF.cR X y ∨ z.sc ≠ y.sc) := by
        rcases h with h | h
        · exact ⟨Or.inl h, Or.inr (fun e => by have := C.h48; omega)⟩
        · by_cases e : z.sc = y.sc
          · have hsc2 : z.sc < (stD X y ri).activeRings.length := by
              rw [C.stD_len, e]; exact C.hsc
            have hh : z.groupId ∉ (stD X y ri).activeRings[z.sc]'hsc2 := h hsc2
            have e2 : (stD X y ri).activeRings[z.sc]'hsc2 = (_root_.Q812NF.cR X y).eraseIdx ri := by
              have := C.ring_eq
              simp only [e]; exact this
            rw [e2] at hh
            have hnin : z.groupId ∉ _root_.Q812NF.cR X y := by
              intro hin'
              obtain ⟨o, ho, eo⟩ := List.getElem_of_mem hin'
              refine hh (List.mem_eraseIdx_iff_getElem.2 ⟨o, ho, fun h' => hzy ?_, eo⟩)
              subst h'
              exact eo.symm.trans C.hR
            refine ⟨Or.inr (fun hsc hin => hnin ?_), Or.inl hnin⟩
            rw [C.R_eq]
            have : X.activeRings[z.sc]'hsc = X.activeRings[y.sc]'C.hsc := by simp only [e]
            rw [← this]; exact hin
          · refine ⟨Or.inr (fun hsc hin => ?_), Or.inr e⟩
            have hsc2 : z.sc < (stD X y ri).activeRings.length := by rw [C.stD_len]; exact hsc
            exact h hsc2 (by rw [C.ring_ne hsc e]; exact hin)
      rw [C.fD_off hz hstuff.2]
      exact c27.2 z hz hstuff.1
  · obtain ⟨e1, e2, e3, e4⟩ := c28
    refine ⟨e1, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_⟩ <;>
    · obtain ⟨z, hz, rfl⟩ := mem_stD.1 hg
      first
        | exact e2 z hz
        | exact e3 z hz
        | exact e4 z hz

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
-- module Solutions.Q851L.Q851.AllocSlot_DQ3
/-!
# q812 `alloc_slot` (Brief T): the memory after the dequeue stores, and its `MRep`

`mDq m M Pv N M sc` (the dequeue of the ring head `M`: `Pv->next = N`, `N->prev = Pv`,
`active[sc] = N`, `M->prev = M->next = 0`; no activation). `QD`, `mq_wrote`: the bytes written.
`JCR.finQ`, `wNQ`, `wPQ`, `wMQ`, `wAQ`, `keepQ`: the words read at the end. `DI.ahmY`: the active
heads of `stD`. `mrepD`: `MRep` of `stD` by `mrepL2`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {m : Memory} {M Pv N : BitVec 64} {sc : Nat}

theorem mq_wrote (hP8 : Q772.RwN m (Pv + 8#64) 8) (hN : Q772.RwN m N 8)
    (hA : Q772.RwN m (activeA sc) 8) (h0 : Q772.RwN m M 8) (h8 : Q772.RwN m (M + 8#64) 8) :
    Q772.Wrote (QD sc M Pv N) m (mDq m M Pv N M sc) := by
  have W1 := wstep (Q772.Wrote.refl (QD sc M Pv N) m)
    (fun j hj => Or.inr (Or.inr (Or.inr (Or.inl ⟨8 + j, by omega, by omega, off8 Pv j⟩)))) hP8 N
  have W2 := wstep W1 (fun j hj => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))) hN Pv
  have W3 := wstep W2 (fun j hj => Or.inl ⟨j, hj, rfl⟩) hA N
  have W4 := wstep W3 (fun j hj => Or.inr (Or.inr (Or.inl ⟨j, by omega, rfl⟩))) h0 0#64
  have W5 := wstep W4 (fun j hj => Or.inr (Or.inr (Or.inl ⟨8 + j, by omega, off8 M j⟩))) h8 0#64
  unfold mDq; rw [if_pos rfl]; exact W5

theorem JCR.wroteQ (J : JCR m M Pv N M sc) : Q772.Wrote (QD sc M Pv N) m (mDq m M Pv N M sc) :=
  mq_wrote J.rP8 J.rN (J.rA rfl) J.r0 J.r8

/-- A meta word after the unlink survives the rest of the dequeue. -/
theorem JCR.finQ (J : JCR m M Pv N M sc) {S : BitVec 64} (hS : MS S) {o : Nat}
    {w : BitVec 64} (ho : o + 8 ≤ 40) (hdM : S ≠ M ∨ 16 ≤ o)
    (hSni : ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y))
    (h : U64At (mD1 m Pv N) (S + BitVec.ofNat 64 o) w) :
    U64At (mDq m M Pv N M sc) (S + BitVec.ofNat 64 o) w := by
  have h3 : U64At (if M = M then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N)
      (S + BitVec.ofNat 64 o) w := by
    rw [if_pos rfl]
    exact kw64 (J.W2.rwN (J.rA rfl)) N (fun i hi j hj => by
      rw [add_ofNat_add]
      exact img_ne hSni (by have := len8 hi; omega) (act_img' J.hsc) hj) h
  exact J.keepM J.W3 hS ho hdM h3

theorem JCR.wNQ (J : JCR m M Pv N M sc) : U64At (mDq m M Pv N M sc) N Pv := by
  have h : U64At (mD1 m Pv N) (N + BitVec.ofNat 64 0) Pv := by
    rw [← a0]; unfold mD1
    exact u64w ((Q772.Wrote.w64 (A := fun _ => True) N (fun _ _ => trivial) J.rP8).rwN J.rN)
  have := J.finQ J.hN (by omega) (Or.inl (Ne.symm J.hMN)) (J.ni N (Or.inr (Or.inr rfl))) h
  rwa [← a0] at this

theorem JCR.wPQ (J : JCR m M Pv N M sc) : U64At (mDq m M Pv N M sc) (Pv + 8#64) N := by
  have h : U64At (mD1 m Pv N) (Pv + BitVec.ofNat 64 8) N := by
    have h1 : U64At (m.write64 (Pv + 8#64) N) (Pv + BitVec.ofNat 64 8) N := u64w J.rP8
    unfold mD1
    exact kw64 ((Q772.Wrote.w64 (A := fun _ => True) N (fun _ _ => trivial) J.rP8).rwN J.rN) Pv
      (fun i hi j hj => by
        rw [add_ofNat_add]
        have := mne J.hPv J.hN (o1 := 8 + i) (o2 := 0 + j) (by have := len8 hi; omega) (by omega)
          (by by_cases e : Pv = N
              · exact Or.inr (by omega)
              · exact Or.inl e)
        simpa using this) h1
  exact J.finQ J.hPv (by omega) (Or.inl (Ne.symm J.hMP)) (J.ni Pv (Or.inr (Or.inl rfl))) h

theorem JCR.wMQ (J : JCR m M Pv N M sc) :
    U64At (mDq m M Pv N M sc) M 0#64 ∧ U64At (mDq m M Pv N M sc) (M + 8#64) 0#64 := by
  have W4 := J.W3.trans (Q772.Wrote.w64 (A := fun _ => True) 0#64 (fun _ _ => trivial) (J.W3.rwN J.r0))
  have h0 : U64At (mDq m M Pv N M sc) (M + BitVec.ofNat 64 0) 0#64 := by
    rw [← a0]
    have h1 : U64At ((if M = M then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N).write64 M 0#64)
        M 0#64 := u64w (J.W3.rwN J.r0)
    unfold mDq
    exact kw64 (W4.rwN J.r8) 0#64 (fun i hi j hj => by
      rw [e8]
      have := mne J.hM J.hM (o1 := 0 + i) (o2 := 8 + j) (by have := len8 hi; omega) (by omega)
        (Or.inr (by have := len8 hi; omega))
      simpa using this) h1
  have h8 : U64At (mDq m M Pv N M sc) (M + BitVec.ofNat 64 8) 0#64 := u64w (W4.rwN J.r8)
  rw [← a0] at h0
  exact ⟨h0, h8⟩

theorem JCR.wAQ (J : JCR m M Pv N M sc) : U64At (mDq m M Pv N M sc) (activeA sc) N := by
  have hni : ∀ S, (S = M ∨ S = Pv ∨ S = N) → ∀ y, y < 40 → ∀ j, j < 8 →
      activeA sc + BitVec.ofNat 64 j ≠ S + BitVec.ofNat 64 y :=
    fun S hS y hy j hj e => J.ni S hS y hy (e ▸ act_img' J.hsc j hj)
  have h3 : U64At (if M = M then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N) (activeA sc) N := by
    rw [if_pos rfl]; exact u64w (J.W2.rwN (J.rA rfl))
  have W4 := J.W3.trans (Q772.Wrote.w64 (A := fun _ => True) 0#64 (fun _ _ => trivial) (J.W3.rwN J.r0))
  have h4 := kw64 (J.W3.rwN J.r0) 0#64 (fun i hi j hj => by
    have := hni M (Or.inl rfl) (0 + j) (by omega) i (len8 hi)
    simpa using this) h3
  exact kw64 (W4.rwN J.r8) 0#64 (fun i hi j hj => by
    rw [e8]; exact hni M (Or.inl rfl) _ (by omega) i (len8 hi)) h4

/-- Meta bytes the dequeue leaves alone. -/
theorem JCR.keepQ (J : JCR m M Pv N M sc) {S : BitVec 64} (hS : MS S)
    (hSni : ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y)) {o : Nat}
    {bs : List (BitVec 8)} (ho : o + bs.length ≤ 40)
    (c : ∀ k, o ≤ k → k < o + bs.length → (S ≠ M ∨ 16 ≤ k) ∧ (S ≠ Pv ∨ k < 8 ∨ 16 ≤ k) ∧ (S ≠ N ∨ 8 ≤ k))
    (h : BytesAt m (S + BitVec.ofNat 64 o) bs) :
    BytesAt (mDq m M Pv N M sc) (S + BitVec.ofNat 64 o) bs :=
  bytesAt_wr J.wroteQ (fun i hi => by
    rw [add_ofNat_add]
    obtain ⟨c1, c2, c3⟩ := c (o + i) (by omega) (by omega)
    rintro (⟨j, hj, he⟩ | hc)
    · exact hSni (o + i) (by omega) (by rw [he]; exact act_img' J.hsc j hj)
    · exact cj_meta J.hsc J.hM J.hPv J.hN hS (by omega) (hSni _ (by omega)) c1 c2 c3
        (fun h => absurd h (by decide)) hc) h

end

section
variable {X : MallocngState} {y : GroupDesc} {ri : Nat}

theorem _root_.Q812AS.DI.ahmY (C : Q812AS.DI X y ri) {Y : MallocngState}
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

/-- The groups at the ring neighbours. -/
theorem _root_.Q812AS.DI.nbr (C : Q812AS.DI X y ri) :
    (∃ x ∈ X.groups, x.metaAddr = cPv X y ri) ∧ (∃ x ∈ X.groups, x.metaAddr = cN X y ri) := by
  have hn := C.h2
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  have key : ∀ p (hp : p < (cR X y).length), ∃ x ∈ X.groups,
      x.metaAddr = (cA X y)[p]'(by rw [C.A_len]; exact hp) := by
    intro p hp
    obtain ⟨g, hg, e1, -⟩ := C.grp (List.getElem_mem hp)
    exact ⟨g, hg, (C.A_get hp hg e1).symm⟩
  constructor
  · rw [show cPv X y ri = ringPrev (cA X y) ri from rfl, ringPrev_get hA0]
    simp only [C.A_len]
    exact key _ (Nat.mod_lt _ (by omega))
  · rw [show cN X y ri = ringNext (cA X y) ri from rfl, ringNext_get hA0]
    simp only [C.A_len]
    exact key _ (Nat.mod_lt _ (by omega))

/-- `MRep` after the dequeue stores. -/
theorem mrepD (C : Q812AS.DI X y 0) {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (hsep : MSep env X rs) {s1 : State} (h1 : MRep s1 X)
    (J : JCR s1.mem y.metaAddr (cPv X y 0) (cN X y 0) y.metaAddr y.sc) :
    MRep { s1 with mem := mDq s1.mem y.metaAddr (cPv X y 0) (cN X y 0) y.metaAddr y.sc }
      (Q812AS.stD X y 0) := by
  have hsi := C.hsi
  have hmet := si_metas' hsi
  have mni : ∀ x ∈ X.groups, ∀ k, k < 40 → ¬ InImage (x.metaAddr + BitVec.ofNat 64 k) :=
    fun x hx k hk => (hsep.1 _ (meta_reg hsi hx hk)).2.2.2
  obtain ⟨⟨xP, hxP, ePv⟩, ⟨xN, hxN, eN⟩⟩ := C.nbr
  have Wc : Q772.Wrote (fun a => LW2 X a ∨ ActW a) s1.mem
      (mDq s1.mem y.metaAddr (cPv X y 0) (cN X y 0) y.metaAddr y.sc) := J.wroteQ.mono (fun a h => by
    rcases h with ⟨j, hj, he⟩ | ⟨h, -⟩ | ⟨k, hk, he⟩ | ⟨k, hk1, hk2, he⟩ | ⟨k, hk, he⟩ | ⟨h, -⟩
    · exact Or.inr ⟨8 * y.sc + j, by have := J.hsc; omega, by rw [he, activeA, ctx_off, Nat.add_assoc]⟩
    · cases h
    · exact Or.inl ⟨y, C.yl, k, Or.inl hk, he⟩
    · exact Or.inl ⟨xP, hxP, k, Or.inl hk2, by rw [ePv]; exact he⟩
    · exact Or.inl ⟨xN, hxN, k, Or.inl (by omega), by rw [eN]; exact he⟩
    · cases h)
  refine mrepL2 hsi hsep rfl rfl (fun x hx => ⟨x, hx, rfl, rfl, rfl⟩)
    (fun x hx => gfacts (si_wf hsi x hx)) (fun x _ => Q812AS.fD_lk x) h1 Wc (fun x hx => ?_)
    (fun sc hsc => ?_) rfl rfl
  · have hxS : MS x.metaAddr := metaForm hsi hx
    have hxni := mni x hx
    have hg := h1.2.2.2.1 x hx
    dsimp only [GroupRep] at hg
    obtain ⟨g1, g2, -, g4, g5, -⟩ := hg
    have g1' : U64At s1.mem (x.metaAddr + BitVec.ofNat 64 0) x.prevMeta := by rw [← a0]; exact g1
    by_cases hxg : x.groupId = y.groupId
    · have exg : x = y := nodup_map_inj (si_ids hsi) hx C.yl hxg
      subst exg
      rw [Q812AS.fD_self hxg]
      have hc : ∀ k, 24 ≤ k → k < 32 → (x.metaAddr ≠ x.metaAddr ∨ 16 ≤ k) ∧
          (x.metaAddr ≠ cPv X x 0 ∨ k < 8 ∨ 16 ≤ k) ∧ (x.metaAddr ≠ cN X x 0 ∨ 8 ≤ k) :=
        fun k h1 h2 => ⟨Or.inr (by omega), Or.inl J.hMP, Or.inl J.hMN⟩
      exact ⟨J.wMQ.1, J.wMQ.2,
        J.keepQ hxS hxni (o := 24) (by simp [leBytes32])
          (fun k h1 h2 => hc k h1 (by simp [leBytes32] at h2; omega)) g4,
        J.keepQ hxS hxni (o := 28) (by simp [leBytes32])
          (fun k h1 h2 => hc k (by omega) (by simp [leBytes32] at h2; omega)) g5⟩
    · have hxM : x.metaAddr ≠ y.metaAddr := by
        intro e
        exact hxg (by rw [nodup_map_inj hmet hx C.yl e])
      refine ⟨?_, ?_, ?_, ?_⟩
      · show U64At _ x.metaAddr (if x.groupId = y.groupId then 0#64 else
          if x.metaAddr = cN X y 0 then cPv X y 0 else x.prevMeta)
        rw [if_neg hxg]
        by_cases hN : x.metaAddr = cN X y 0
        · rw [if_pos hN, hN]; exact J.wNQ
        · rw [if_neg hN]
          have := J.keepQ hxS hxni (o := 0) (by simp [leBytes64])
            (fun k h1 h2 => by
              simp [leBytes64] at h2
              exact ⟨Or.inl hxM, Or.inr (Or.inl (by omega)), Or.inl hN⟩) g1'
          rwa [← a0] at this
      · show U64At _ (x.metaAddr + 8#64) (if x.groupId = y.groupId then 0#64 else
          if x.metaAddr = cPv X y 0 then cN X y 0 else x.nextMeta)
        rw [if_neg hxg]
        by_cases hP : x.metaAddr = cPv X y 0
        · rw [if_pos hP, hP]; exact J.wPQ
        · rw [if_neg hP]
          exact J.keepQ hxS hxni (o := 8) (by simp [leBytes64])
            (fun k h1 h2 => by
              simp [leBytes64] at h2
              exact ⟨Or.inl hxM, Or.inl hP, Or.inr (by omega)⟩) g2
      · exact J.keepQ hxS hxni (o := 24) (by simp [leBytes32])
          (fun k h1 h2 => by
            simp [leBytes32] at h2
            exact ⟨Or.inl hxM, Or.inr (Or.inr (by omega)), Or.inr (by omega)⟩) g4
      · exact J.keepQ hxS hxni (o := 28) (by simp [leBytes32])
          (fun k h1 h2 => by
            simp [leBytes32] at h2
            exact ⟨Or.inl hxM, Or.inr (Or.inr (by omega)), Or.inr (by omega)⟩) g5
  · -- the active heads
    have hY := C.ahmY (Y := Q812AS.stD X y 0) rfl (fun gid _ => Q812AS.fmeta_stD gid) sc
    show U64At (mDq s1.mem y.metaAddr (cPv X y 0) (cN X y 0) y.metaAddr y.sc) _
      (activeHeadMeta (Q812AS.stD X y 0) sc)
    rw [hY]
    unfold hdv
    have hact0 := ctx_act h1.1 sc hsc
    by_cases hs : sc = y.sc ∧ 0 = 0
    · rw [if_pos hs]
      have e : sc = y.sc := hs.1
      subst e
      exact J.wAQ
    · rw [if_neg hs]
      have hne : sc ≠ y.sc := fun e => hs ⟨e, rfl⟩
      refine bytesAt_wr J.wroteQ (fun i hi => ?_) hact0
      have hi8 := len8 hi
      rw [ctx_off]
      rintro (⟨j, hj, he⟩ | hc)
      · rw [activeA, ctx_off] at he
        have := ctx_inj (by omega) (by have := J.hsc; omega) he
        omega
      · exact cj_ctx2 J.ni (by omega) (fun h => absurd h (by decide)) J.hsc hc

end

end Q812NF
end

section
-- module Solutions.Q851L.Q851.AllocSlot_DQ4
/-!
# q812 `alloc_slot` (Brief T): the `AvS` state after the dequeue

`avS_dq`: after the dequeue stores (`mDq` on the frame memory `aM2`), the state `stD p.st g 0`
with the written bytes `QD` is an `AvS` state.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (fa hgOf si_len anl_vm ML)
open Q812NF (cR cA cPv cN QD JCR mDq mD1 mbody_tr)
open Q812L2 (mbody_frame)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- A byte the dequeue writes: an active-head byte or the first 16 bytes of a ring member's meta. -/
theorem qd_cases {X : MallocngState} {g : GroupDesc} (C : DI X g 0) {a : BitVec 64}
    (h : QD g.sc g.metaAddr (cPv X g 0) (cN X g 0) a) :
    HeapStatic a ∨ ∃ x ∈ X.groups, ∃ k, k < 16 ∧ a = x.metaAddr + BitVec.ofNat 64 k := by
  obtain ⟨⟨xP, hxP, ePv⟩, ⟨xN, hxN, eN⟩⟩ := C.nbr
  rcases h with ⟨j, hj, he⟩ | ⟨h, -⟩ | ⟨k, hk, he⟩ | ⟨k, hk1, hk2, he⟩ | ⟨k, hk, he⟩ | ⟨h, -⟩
  · left
    rw [he, Q812NF.activeA, Q812NF.ctx_off]
    exact Q812NF.ctx_hs _ (by have := C.h48; omega)
  · cases h
  · exact Or.inr ⟨g, C.yl, k, hk, he⟩
  · exact Or.inr ⟨xP, hxP, k, hk2, by rw [ePv]; exact he⟩
  · exact Or.inr ⟨xN, hxN, k, by omega, by rw [eN]; exact he⟩
  · cases h

theorem avS_dq (c : SC env p s) {g : GroupDesc} (hg : g ∈ p.st.groups) (C : DI p.st g 0)
    (hAV : g.availMask = 0#32) (hFM : g.freedMask = 0#32)
    (J : ∀ b, JCR (aM2 (s b) (aB (s false).sp)) g.metaAddr (cPv p.st g 0) (cN p.st g 0) g.metaAddr g.sc) :
    AvS env p s (stD p.st g 0) (QD g.sc g.metaAddr (cPv p.st g 0) (cN p.st g 0))
      (fun b => mDq (aM2 (s b) (aB (s false).sp)) g.metaAddr (cPv p.st g 0) (cN p.st g 0) g.metaAddr g.sc) := by
  have hFW : ∀ b c', c' < 0x60 → IsRw (s b).mem (aB (s false).sp + BitVec.ofNat 64 c') :=
    fun b c' hc' => c.faRw b ⟨c', hc', rfl⟩
  have W2 : ∀ b, Q772.Wrote (FA (aB (s false).sp)) (s b).mem (aM2 (s b) (aB (s false).sp)) :=
    fun b => aM2_wrote (hFW b)
  have hFAo : ∀ b a, FA (aB (s false).sp) a → env.others a ∧ ¬ InImage a := fun b a h => c.faOth b h
  have hlo := c.low.2.2.2.2.2.2.1
  have hinit : p.st.initDone = 1 := Q812CI.si_init c.si hg
  have hHF : ∀ b, HeapFrame env p.L (s b) { s b with mem := aM2 (s b) (aB (s false).sp) } := fun b =>
    ⟨fun a => ⟨(W2 b).perm a, (W2 b).vm a⟩,
      fun a hl ho _ => (W2 b).rd a (fun hf => ho (hFAo b a hf).1), rfl, rfl, rfl, rfl⟩
  have hB2 : ∀ b, MBody env p.L p.st p.rs p.fl { s b with mem := aM2 (s b) (aB (s false).sp) } := fun b =>
    mbody_frame c.si (c.mb b) (hHF b)
  have hsep : MSep env p.st p.rs := (hB2 false).2.1
  have habs : MAbs p.st p.L := (hB2 false).2.2.1
  have hfl : FlightOk p.st p.fl := (hB2 false).2.2.2.2.2.2.2.2.2.2.1
  have WQ := fun b => (J b).wroteQ
  -- the written bytes
  have hQ : ∀ a, QD g.sc g.metaAddr (cPv p.st g 0) (cN p.st g 0) a →
      HeapStatic a ∨ ((¬ env.others a ∧ ¬ InImage a) ∧
        (InMRegion p.st p.rs a ∧ ¬ InLive p.L a ∧ ¬ InFlight p.fl a)) := fun a ha => by
    rcases qd_cases C ha with h | ⟨x, hx, k, hk, rfl⟩
    · exact Or.inl h
    · have hs := hsep.1 _ (Or.inr (Or.inl (Q812Rq.metaIn c.si hx (show k < 40 by omega))))
      exact Or.inr ⟨⟨hs.2.2.1, hs.2.2.2⟩, Q812NF.meta_reg c.si hx (by omega),
        meta_noLive c.si hsep habs (Q812Rq.metaIn c.si hx (by omega)),
        Q812NF.meta_noFlight c.si hx (fun m hm => ⟨(hfl.2 m hm).1, (hfl.2 m hm).2.2⟩) (by omega)⟩
  have hQimg : ∀ a, QD g.sc g.metaAddr (cPv p.st g 0) (cN p.st g 0) a → InImage a → HeapStatic a :=
    fun a ha hi => by
      rcases hQ a ha with h | h
      · exact h
      · exact absurd hi h.1.2
  have hQfa : ∀ a, FA (aB (s false).sp) a → ¬ QD g.sc g.metaAddr (cPv p.st g 0) (cN p.st g 0) a :=
    fun a hf hq => by
      rcases hQ a hq with h | h
      · exact (hFAo false a hf).2 (heapStatic_image h)
      · exact h.1.1 (hFAo false a hf).1
  have WT : ∀ b, Q772.Wrote (fun a => FA (aB (s false).sp) a ∨ QD g.sc g.metaAddr (cPv p.st g 0) (cN p.st g 0) a)
      (s b).mem (mDq (aM2 (s b) (aB (s false).sp)) g.metaAddr (cPv p.st g 0) (cN p.st g 0) g.metaAddr g.sc) :=
    fun b => ((W2 b).mono (fun a h => Or.inl h)).trans ((WQ b).mono (fun a h => Or.inr h))
  have hfrd : ∀ b i, i < 12 →
      (mDq (aM2 (s b) (aB (s false).sp)) g.metaAddr (cPv p.st g 0) (cN p.st g 0) g.metaAddr g.sc).read64
        (fa (aB (s false).sp) i) = (aM2 (s b) (aB (s false).sp)).read64 (fa (aB (s false).sp) i) :=
    fun b i hi => Q772.read64_congr (P := FA (aB (s false).sp))
      (fun a ha => (WQ b).rd a (hQfa a ha)) _ (fun j hj => fa_inSetA _ i hi j hj)
  have hcnt := (hB2 false).2.2.2.2.2.2.2.2.2.1
  refine ⟨C.si hAV hFM, mx_stD c.mx, net_stD c.net, fun b => ?_, fun b => ?_, WT, fun b => ?_,
    fun b a ha => ?_, hQimg, fun a ha => ?_, ?_, fun b => ?_, fun a h => fD_gm.rt.reg h⟩
  · have hR : MRep { s b with mem := mDq (aM2 (s b) (aB (s false).sp)) g.metaAddr (cPv p.st g 0) (cN p.st g 0) g.metaAddr g.sc } (stD p.st g 0) :=
      Q812NF.mrepD (s1 := { s b with mem := aM2 (s b) (aB (s false).sp) }) C hsep (hB2 b).1 (J b)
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
  · -- the written bytes were read-write
    have J' := J b
    have hr : IsRw (aM2 (s b) (aB (s false).sp)) a := by
      obtain ⟨⟨xP, hxP, ePv⟩, ⟨xN, hxN, eN⟩⟩ := C.nbr
      rcases ha with ⟨j, hj, he⟩ | ⟨h, -⟩ | ⟨k, hk, he⟩ | ⟨k, hk1, hk2, he⟩ | ⟨k, hk, he⟩ | ⟨h, -⟩
      · rw [he]; exact J'.rA rfl j hj
      · cases h
      · rcases Nat.lt_or_ge k 8 with h8 | h8
        · rw [he]; exact J'.r0 k h8
        · have := J'.r8 (k - 8) (by omega)
          rwa [Q812NF.off8, show 8 + (k - 8) = k by omega, ← he] at this
      · have := J'.rP8 (k - 8) (by omega)
        rwa [Q812NF.off8, show 8 + (k - 8) = k by omega, ← he] at this
      · rw [he]; exact J'.rN k hk
      · cases h
    exact Q772.isRw_congr ⟨((W2 b).perm a).symm, ((W2 b).vm a).symm⟩ hr
  · rcases hQ a ha with h | h
    · exact Or.inr h
    · exact Or.inl h.2
  · show ML _ (mDq _ _ _ _ _ _) (mDq _ _ _ _ _ _)
    unfold mDq mD1
    rw [if_pos rfl, if_pos rfl]
    exact ((((((aM2_ML (A := (mSecOut p (fun i => i = 0#5) (s false)).mem)
        (fun a ha => hlo a (fun h => ha (Or.inl h)))
        (fun a hf => Or.inr (c.faStk false hf))).w64 _ _).w64 _ _).w64 _ _).w64 _ _).w64 _ _)
  · exact ⟨by show (s b).os.physMemAvail + mPhys (stD p.st g 0) = _; exact congrArg _ (Q812NF.GM.phys (st := p.st) (ar := p.st.activeRings.set g.sc ((_root_.Q812NF.cR p.st g).eraseIdx 0)) fD_gm),
      fun a ha => Or.inl (by rw [show (mDq _ _ _ _ _ _).perm a = (s b).mem.perm a from (WT b).perm a] at ha; exact ha),
      fun a h => fD_gm.rt'.reg h, Nat.le_refl _, Nat.le_succ _, fun h => absurd h (Nat.lt_irrefl _),
      hinit, rfl⟩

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
open Q812NF (cR cA cPv cN QD JCR mDq mD1 MS kw64 mne len8 off8 img_ne act_img' ringNext_get
  ringPrev_get)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_ldpR (u : State) (d1 d2 r : BitVec 5) (off ea : BitVec 64) (hr : (r == 31#5) = false)
    (hea : u.regs.read r + off = ea)
    (hr1 : Q772.RwN u.mem ea 8) (hr2 : Q772.RwN u.mem (ea + 8#64) 8)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr r) off)) u
      = { u with regs := ((u.regs.write d1 (u.mem.read64 ea)).write d2
          (u.mem.read64 (ea + 8#64))), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset (.gpr r) off) = (ea, none) := by
    simp only [evalAddrMode, CpuState.readReg64, hr]; simp [hea]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1, h2]

theorem e_ldpR (u u' : State) (d1 d2 r : BitVec 5) (off ea : BitVec 64) (hd : u.dit = true)
    (hr : (r == 31#5) = false) (hea : u.regs.read r + off = ea)
    (hr1 : Q772.RwN u.mem ea 8) (hr2 : Q772.RwN u.mem (ea + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr r) off))
      = [.memRead ea 8, .memRead (ea + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset (.gpr r) off)).1 = ea := by
    simp only [evalAddrMode, CpuState.readReg64, hr]; simp [hea]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
  {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- `ldp xd1, xd2, [xr, #off]`. -/
theorem sLdpR (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (d1 d2 r : BitVec 5) (off ea X' x1 x2 : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr r) off)))
    (hr : (r == 31#5) = false) (hea : ∀ b, (S b).regs.read r + off = ea)
    (hr1 : ∀ b, Q772.RwN (m b) ea 8) (hr2 : ∀ b, Q772.RwN (m b) (ea + 8#64) 8)
    (hv1 : ∀ b, (m b).read64 ea = x1) (hv2 : ∀ b, (m b).read64 (ea + 8#64) = x2)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (upd (v b) d1 x1) d2 x2) (ps b) (O b)) → TR k s T Q)
    (hd1 : (d1 == 31#5) = false := by decide) (hd2 : (d2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have q1 : ∀ b, Q772.RwN (S b).mem ea 8 := fun b => by rw [(hS b).mem]; exact hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem (ea + 8#64) 8 := fun b => by rw [(hS b).mem]; exact hr2 b
  refine stL hS hlt o _ X' SP
    (fun b => ((S b).regs.write d1 ((S b).mem.read64 ea)).write d2 ((S b).mem.read64 (ea + 8#64)))
    _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [x_ldpR _ _ _ _ _ _ hr (hea b) (q1 b) (q2 b) hd1 hd2, (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write d1 _).write d2 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem, hv1 b, hv2 b]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · exact e_ldpR _ _ _ _ _ _ _ (hS b).dit hr (hea b) (q1 b) (q2 b)

end

/-- The head of a ring with another member is neither of its neighbours. -/
theorem DI.ne_nb {X : MallocngState} {y : GroupDesc} (C : DI X y 0) :
    y.metaAddr ≠ cPv X y 0 ∧ y.metaAddr ≠ cN X y 0 := by
  have hn := C.h2
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  constructor
  · intro e
    rw [show cPv X y 0 = ringPrev (cA X y) 0 from rfl, ringPrev_get hA0] at e
    simp only [C.A_len] at e
    have := (C.meta_iff C.yl C.hri C.hR.symm (Nat.mod_lt _ (by omega))).1 e
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  · intro e
    rw [show cN X y 0 = ringNext (cA X y) 0 from rfl, ringNext_get hA0] at e
    simp only [C.A_len] at e
    have := (C.meta_iff C.yl C.hri C.hR.symm (Nat.mod_lt _ (by omega))).1 e
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem ms_ne0 {N : BitVec 64} (h : MS N) : N ≠ 0#64 := by
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := h
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_add_ofNat _ _ (by omega)] at this
  simp at this

end Q812AS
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
open Q812CI (fa clM MX hgOf avOf fmOf hgOf_some avail_facts mextra_ex mrep_av
  claim_eq mbody_cl clS lsb_ctz anl_vm AvB avB_in avb_of u32At_w32 si_init mrep_congr libc3_img ML)

section
variable {k : State → State} {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem finalSEX (c : SC env p s) {E : Bool → State}
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails) {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState} (w : MOut)
    (hx : Ext p w) (hrn : ∀ b, RegNew p w (s b))
    (hT : ∀ b, Q812L2.SV (E b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (O b))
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
  obtain ⟨q1, q2, q3, _w, q4, q5⟩ := finalSE c hE hEx w hT hr hr0 himg hfz hpe hve hML hos hpost
  exact qsx_of w q1 q2 q3 q4 (fun b => ⟨(q5 b).1, (q5 b).2.1, hpost b⟩) hx hrn

/-- `QSX` at the return of a path that wrote the frame and the bytes `HW`, with no system call. -/
theorem finSEX (c : SC env p s) {E : Bool → State}
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails) {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} (w : MOut) (hx : Ext p w) (hrn : ∀ b, RegNew p w (s b)) (HW : BitVec 64 → Prop)
    (hT : ∀ b, SV (E b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (s b).os)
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
  refine finalSEX c hE hEx w hx hrn hT hr ((hr0 false).trans (hr0 true).symm)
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
      rw [h.vregs, (hE b).1]⟩, fun a ha => ?_, fun a _ => hpv b a, by rw [h.os], by rw [h.os], by rw [h.os],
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
variable {k : State → State} {env : HeapEnv} {p : MArgs} {s : Bool → State}


/-- The claim tail: `0x100c02c` to the stop, for any `try_avail` state. -/
theorem claimTailEX (c : SC env p s) {E : Bool → State}
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : AvS env p s X HW M) (hx : ExtS p X) {h : GroupDesc} {gPos : Nat} (hgp : X.groups[gPos]? = some h)
    (hhd : (X.activeRings.getD p.sc []).head? = some h.groupId) (hgsc : h.sc = p.sc)
    (hne : h.availMask ≠ 0#32) {S : Bool → State} {v : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100c02c#64 (aB (s false).sp) (M b) (v b) none (s b).os)
    (h0 : ∀ b, v b 0#5 = BitVec.setWidth 64 h.availMask) (h2 : ∀ b, v b 2#5 = h.metaAddr)
    (hlo : ∀ b (j : BitVec 5), (j = 19#5 ∨ j = 20#5 ∨ j = 27#5 ∨ j = 28#5 ∨ j = 31#5) →
      v b j = (s b).regs.read j) :
    TR k s S (QSX env p s) := by
  have hh : h ∈ X.groups := List.mem_of_getElem? hgp
  generalize hBd : aB (s false).sp = B at hS
  have hBn : B.toNat = (s false).sp.toNat - 0x60 := by rw [← hBd]; exact c.aBn
  have h96 := c.sp96
  have hFA : ∀ b a, FA B a → env.others a ∧ ¬ InImage a := fun b a h => c.faOth b (hBd ▸ h)
  have hFAr : ∀ b a, FA B a → IsRw (s b).mem a := fun b a h => c.faRw b (by rw [hBd]; exact h)
  have hBsp : ∀ b, B + 0x60#64 = (s b).sp := fun b => by
    rw [c.sp b, ← hBd]; exact aB_add _
  obtain ⟨hrep0, hsep0, habs0, -⟩ := A.body false
  have hmeta : ∀ a, AvB h.metaAddr a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := by
    intro a ha
    have hm := avB_in A.si hh ha
    have := hsep0.1 a (Or.inr (Or.inl hm))
    exact ⟨this.2.2.1, this.2.2.2, meta_noLive A.si hsep0 habs0 hm⟩
  have hgr : ∀ b, GroupRep (M b) h := fun b => (A.body b).1.2.2.2.1 h hh
  have hav : ∀ b, U32At (M b) (h.metaAddr + 0x18#64) h.availMask := fun b => (hgr b).2.2.2.1
  have hrw4 : ∀ b, Q772.RwN (M b) (h.metaAddr + 0x18#64) 4 := fun b i hi =>
    (hav b i (by simp [leBytes32]; exact hi)).1
  have WA : ∀ b, Q772.Wrote (AvB h.metaAddr) (M b) (clM (M b) h.metaAddr h.availMask) :=
    fun b => Q772.Wrote.w32 _ (fun i hi => avb_of hi) (hrw4 b)
  have WT : ∀ b, Q772.Wrote (fun a => FA B a ∨ (HW a ∨ AvB h.metaAddr a)) (s b).mem
      (clM (M b) h.metaAddr h.availMask) := fun b => by
    have w1 := A.wr b
    rw [hBd] at w1
    exact (w1.mono (fun a h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))).trans
      ((WA b).mono (fun a h => Or.inr (Or.inr h)))
  have hsl : ∀ b, ImageLoaded { s b with mem := clM (M b) h.metaAddr h.availMask } := fun b =>
    Q812AM3.imageLoaded_img (c.ld b) (fun a ha => ⟨(WT b).perm a, (WT b).vm a, fun hs => (WT b).rd a (by
      rintro (h' | h' | h')
      · exact (hFA b a h').2 ha
      · exact hs (A.hwimg a h' ha)
      · exact (hmeta a h').2.1 ha)⟩)
      (fun a ha hn q hq => by
        by_cases hw : FA B a ∨ (HW a ∨ AvB h.metaAddr a)
        · rcases hw with h' | h' | h'
          · exact Q812AM3.rw_frozen (hFAr b a h') hq
          · exact Q812AM3.rw_frozen (A.hwrw b a h') hq
          · have hr : IsRw (M b) a := by
              obtain ⟨j, hj, rfl⟩ := h'
              have := (hav b j (by simp [leBytes32]; exact hj)).1
              rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
            exact Q812AM3.rw_frozen (Q772.isRw_congr ⟨((A.wr b).perm a).symm, ((A.wr b).vm a).symm⟩ hr) hq
        · exact absurd ⟨(WT b).perm a, (WT b).vm a, (WT b).rd a hw⟩ hn)
      (fun a ha => Q812AM3.ctx_rw (c.mb b).1.1 ha)
  have hfrd : ∀ b i, i < 12 → (clM (M b) h.metaAddr h.availMask).read64 (fa B i) =
      (M b).read64 (fa B i) := fun b i hi =>
    Q772.read64_congr (P := FA B)
      (fun a ha => (WA b).rd a (fun hA => (hmeta a hA).1 (hFA b a ha).1)) (fa B i)
      (fun j hj => fa_inSetA B i hi j hj)
  have hFR : ∀ b, FR (M b) (s b) B := fun b => by have := A.fr b; rw [hBd] at this; exact this
  obtain ⟨e0, e1, -, -, e4, e5, e6, e7, e8, e9, -, -⟩ := fa_eqsA B
  refine claimRun (k := k) (s := s) (Q := QSX env p s) (E := E) (S := S) (B := B)
    (m := M) (O := fun b => (s b).os) (v := v) (MT := h.metaAddr) (AV := h.availMask)
    hS (fun b => by rw [c.sp b]; omega)
    (by have := c.al false; omega) (fun b => by rw [hBsp b]; exact Nat.le_refl _)
    (fun b => c.ra_ne' b (by decide) (by decide))
    h0 h2 hne hav
    (fun b => Q812C.roData_of_loaded (hsl b)) (fun b => Q772.code_of_loaded (hsl b))
    (fun b o ho i hi => (WT b).isRw (hFAr b _ ⟨o + i, by omega, by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩)) (fun T' hT' => ?_)
  obtain ⟨r, hr⟩ := Q812CI.exW hT'
  have hpc : ∀ b, (clM (M b) h.metaAddr h.availMask).read64 (B + 8#64) = (s b).regs.read 30 :=
    fun b => by rw [e1, hfrd b 1 (by decide)]; exact (hFR b).2.1
  have hTs : ∀ b, SV (E b) (T' b) ((s b).regs.read 30) (s b).sp
      (clM (M b) h.metaAddr h.availMask) (r b) none (s b).os :=
    fun b => (hr b).1.cast (hpc b) (hBsp b) rfl (fun _ => rfl)
  refine Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨(hTs b).status, (hTs b).pc, (hTs b).sp⟩)) ?_
  obtain ⟨hlsbE, hbit, hc32⟩ := lsb_ctz hne
  obtain ⟨hstrS, hntrim, hfreeF⟩ := avail_facts A.si hh (by rw [hgsc]; exact c.sc48) hne
  have hinit := si_init A.si hh
  have hcl := claim_eq (idx := ctz32Pure h.availMask) hgp (si_ids A.si)
  have hTm : ∀ b, (T' b).mem = clM (M b) h.metaAddr h.availMask := fun b => (hTs b).mem
  have hTo : ∀ b, (T' b).os = (s b).os := fun b => (hTs b).os
  have hfl : FlightOk X p.fl := (A.body false).2.2.2.2.2.2.2.2.2.2.1
  refine finSEX c hE hEx ⟨X, p.rs, gPos, ctz32Pure h.availMask⟩ hx (fun b a h => Or.inl (A.reg a h)) (fun a => HW a ∨ AvB h.metaAddr a) hTs
    (fun b j hj => ?_) (fun b => (hr b).2.1) (fun b => by rw [hBd]; exact WT b)
    (fun b a ha => ?_) (fun a ha hi => ?_) (fun a ha => ?_) ?_ (fun b => ?_)
  · obtain ⟨-, -, h21, h22, h23, h24, h25, h26, h29, h30, hlo'⟩ := hr b
    rcases j_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hlo' _ (Or.inl rfl)]; exact hlo b _ (Or.inl rfl)
    · rw [hlo' _ (Or.inr (Or.inl rfl))]; exact hlo b _ (Or.inr (Or.inl rfl))
    · rw [h21, e4, hfrd b 4 (by decide)]; exact (hFR b).2.2.1
    · rw [h22, e5, hfrd b 5 (by decide)]; exact (hFR b).2.2.2.1
    · rw [h23, e6, hfrd b 6 (by decide)]; exact (hFR b).2.2.2.2.1
    · rw [h24, e7, hfrd b 7 (by decide)]; exact (hFR b).2.2.2.2.2.1
    · rw [h25, e8, hfrd b 8 (by decide)]; exact (hFR b).2.2.2.2.2.2.1
    · rw [h26, e9, hfrd b 9 (by decide)]; exact (hFR b).2.2.2.2.2.2.2
    · rw [hlo' _ (Or.inr (Or.inr (Or.inl rfl)))]; exact hlo b _ (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hlo' _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
      exact hlo b _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [h29]
      exact ((congrArg (Mem.read64 (clM (M b) h.metaAddr h.availMask)) e0).trans
        (hfrd b 0 (by decide))).trans (hFR b).1
    · rw [h30]; exact hpc b
    · rw [hlo' _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
      exact hlo b _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rcases ha with ha | ha
    · exact A.hwrw b a ha
    · have hr' : IsRw (M b) a := by
        obtain ⟨j, hj, rfl⟩ := ha
        have := (hav b j (by simp [leBytes32]; exact hj)).1
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
      exact Q772.isRw_congr ⟨((A.wr b).perm a).symm, ((A.wr b).vm a).symm⟩ hr'
  · rcases ha with ha | ha
    · exact A.hwimg a ha hi
    · exact absurd hi (hmeta a ha).2.1
  · rcases ha with ha | ha
    · exact A.hwfp a ha
    · have hnf : ¬ InFlight p.fl a := by
        obtain ⟨j, hj, rfl⟩ := ha
        exact Q812NF.meta_noFlight A.si hh (fun m hm => ⟨(hfl.2 m hm).1, (hfl.2 m hm).2.2⟩) (by omega)
      exact Or.inl ⟨A.reg a (Or.inr (Or.inl (avB_in A.si hh ha))), (hmeta a ha).2.2, hnf⟩
  · intro a ha
    exact (A.low.w32 _ _) a ha
  refine ⟨A.si, anl_vm (s := { s b with mem := M b })
    (fun a => by rw [hTm b]; exact (WA b).vm a) rfl rfl (A.anl b), ?_, ?_, ?_⟩
  · have hr2 := mrep_av (s := { s b with mem := M b }) (m' := clM (M b) h.metaAddr h.availMask)
      (idx := ctz32Pure h.availMask) A.si (A.body b).2.1 hgp (A.body b).1
      (fun a => ⟨(WA b).perm a, (WA b).vm a⟩) (fun a ha => (WA b).rd a ha)
      (u32At_w32 _ (hrw4 b))
    rw [hcl] at hr2 ⊢
    exact mbody_avF (A.body b) hinit
      (fun a => by rw [hTm b]; exact ⟨(WA b).perm a, (WA b).vm a⟩)
      (fun a ha => by rw [hTm b]; exact (WA b).rd a (fun h' => (hmeta a h').2.1 ha))
      (mrep_congr hr2 (hTm b) (hTo b))
  · exact Q812CI.mgrow_congr (A.grow b) rfl (fun _ => rfl)
      (by show (T' b).os.physMemAvail = (s b).os.physMemAvail; rw [hTo b])
      (fun a => by rw [hTm b]; exact (WA b).perm a)
  · refine ⟨h, hgp, hgsc, hhd, hfreeF _ hbit, hbit, ?_, mextra_ex A.mx A.net _,
      fun ht => absurd ht hntrim⟩
    have := c.fit
    rw [← hgsc] at this
    omega


end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC2
/-!
# q812 `alloc_slot` (Brief T, integration): `AvSX`, the `try_avail` state with `Ext`

`AvSX env p s X HW M := AvS … ∧ ExtS p X` (rings below `p.sc` as at entry, `meta_area` count and group
count unchanged in the sense of `Ext`). Every `try_avail` step keeps `ExtS`: the ring rotation and the
dequeue touch ring `p.sc` only, activation / `active_idx` extension / `bounces` change no ring, no
`meta_area` and no group count. Wrappers `avS_rotX`, `avS_acX`, `avS_bnX`, `avS_exX`, `avS_dqX` of the
`AvS` step lemmas.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812CI (hgOf)
open Q812NF (cR cA cPv cN QD JCR mDq mD1 mAct)

theorem extS_step {p : MArgs} {X X' : MallocngState} (h : ExtS p X)
    (hr : ∀ c, c ≠ p.sc → X'.activeRings.getD c [] = X.activeRings.getD c [])
    (hm : X'.metaAreas = X.metaAreas) (hg : X'.groups.length = X.groups.length) : ExtS p X' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c hc => (hr c (Nat.ne_of_lt hc)).trans (h1 c hc), fun hs => ?_, ?_⟩
  · show X'.metaAreas.length = _
    rw [hm]; exact h2 hs
  · show _ ≤ X'.groups.length
    rw [hg]; exact h3

theorem extS_self (p : MArgs) : ExtS p p.st := ⟨fun _ _ => rfl, fun _ => rfl, Nat.le_refl _⟩

theorem getD_set_ne {L : List (List Nat)} {i c : Nat} (x : List Nat) (h : c ≠ i) :
    (L.set i x).getD c [] = L.getD c [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h]

theorem extS_rot {p : MArgs} {X : MallocngState} (h : ExtS p X) : ExtS p (rotSt X p.sc) :=
  extS_step h (fun c hc => getD_set_ne _ hc) rfl rfl

theorem extS_ac {p : MArgs} {X : MallocngState} (h : ExtS p X) (gid : Nat) : ExtS p (acS X gid) :=
  extS_step h (fun _ _ => rfl) rfl (List.length_map _)

theorem extS_ex {p : MArgs} {X : MallocngState} (h : ExtS p X) (gid ai : Nat) : ExtS p (exS X gid ai) :=
  extS_step h (fun _ _ => rfl) rfl (List.length_map _)

theorem extS_bn {p : MArgs} {X : MallocngState} (h : ExtS p X) (i : Nat) (x : BitVec 8) :
    ExtS p (bnSt X i x) :=
  extS_step h (fun _ _ => rfl) rfl rfl

theorem extS_dq {p : MArgs} {g : GroupDesc} (hgsc : g.sc = p.sc) (ri : Nat) : ExtS p (stD p.st g ri) :=
  extS_step (extS_self p) (fun c hc => by
      show (p.st.activeRings.set g.sc _).getD c [] = _
      rw [hgsc]; exact getD_set_ne _ hc) rfl (List.length_map _)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem avS_rotX (c : SC env p s) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : AvSX env p s X HW M) {m : GroupDesc} (hm : m ∈ X.groups) (hhm : hgOf X p.sc = some m)
    (hR : RingEx X p.sc) :
    AvSX env p s (rotSt X p.sc) (fun a => HW a ∨ ActB p.sc a)
      (fun b => (M b).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) m.nextMeta) :=
  ⟨avS_rot c A.toAvS hm hhm hR, extS_rot A.ext⟩

theorem avS_acX (c : SC env p s) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : AvSX env p s X HW M) {m : GroupDesc} (hm : m ∈ X.groups) (hhm : hgOf X p.sc = some m)
    (hR : RingEx X p.sc) :
    AvSX env p s (acS X m.groupId) (fun a => HW a ∨ MkB m.metaAddr a)
      (fun b => mAct (M b) m.metaAddr m.freedMask m.activeIdx) :=
  ⟨avS_ac c A.toAvS hm hhm hR, extS_ac A.ext _⟩

theorem avS_bnX (c : SC env p s) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : AvSX env p s X HW M) {i : Nat} (hi : i < 32) (x : BitVec 8) :
    AvSX env p s (bnSt X i x) (fun a => HW a ∨ BnB i a)
      (fun b => (M b).write8 (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) x) :=
  ⟨avS_bn c A.toAvS hi x, extS_bn A.ext _ _⟩

theorem avS_exX (c : SC env p s) {X : MallocngState} {HW : BitVec 64 → Prop} {M : Bool → Memory}
    (A : AvSX env p s X HW M) {m : GroupDesc} (hm : m ∈ X.groups) {ai : Nat}
    (h1 : m.activeIdx < ai) (h2 : ai ≤ m.lastIdx) {V : BitVec 8}
    (hV : V &&& 0x1f#8 = BitVec.ofNat 8 (ai % 32)) :
    AvSX env p s (exS X m.groupId ai) (fun a => HW a ∨ a = m.groupAddr + 8#64)
      (fun b => (M b).write8 (m.groupAddr + 8#64) V) :=
  ⟨avS_ex c A.toAvS hm h1 h2 hV, extS_ex A.ext _ _⟩

theorem avS_dqX (c : SC env p s) {g : GroupDesc} (hg : g ∈ p.st.groups) (C : DI p.st g 0)
    (hAV : g.availMask = 0#32) (hFM : g.freedMask = 0#32)
    (J : ∀ b, JCR (aM2 (s b) (aB (s false).sp)) g.metaAddr (cPv p.st g 0) (cN p.st g 0) g.metaAddr g.sc)
    (hgsc : g.sc = p.sc) :
    AvSX env p s (stD p.st g 0) (QD g.sc g.metaAddr (cPv p.st g 0) (cN p.st g 0))
      (fun b => mDq (aM2 (s b) (aB (s false).sp)) g.metaAddr (cPv p.st g 0) (cN p.st g 0) g.metaAddr g.sc) :=
  ⟨avS_dq c hg C hAV hFM J, extS_dq hgsc 0⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC3
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_G` for `QSX`

Declarations `AvRot`, `AvDeqN`, `avK_of` of `AllocSlot_G`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub64)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa clM MX hgOf avOf fmOf hgOf_some sSt sBc si_len)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv}

theorem avK_ofX (hR : AvRotX k env) (hN : AvDeqNX k env) : AvKX k env := by
  intro p s c hAH hAV hG T hT
  obtain ⟨g, hg, hhg, hMT⟩ := hgOf_some hAH
  have hAVg : g.availMask = 0#32 := by unfold avOf at hAV; rw [hhg] at hAV; exact hAV
  have hFMg : fmOf p.st p.sc = g.freedMask := by unfold fmOf; rw [hhg]
  have hsc := c.sc48
  have hal := c.al false
  have h96 := c.sp96
  have hBn := c.aBn
  have hFW : ∀ b c', c' < 0x60 → IsRw (s b).mem (aB (s false).sp + BitVec.ofNat 64 c') :=
    fun b c' hc' => c.faRw b ⟨c', hc', rfl⟩
  have M2 := mxA c (fun b => aM2_wrote (hFW b))
  have W2 : ∀ b, Q772.Wrote (FA (aB (s false).sp)) (s b).mem (aM2 (s b) (aB (s false).sp)) :=
    fun b => aM2_wrote (hFW b)
  have hFAo : ∀ b a, FA (aB (s false).sp) a → env.others a := fun b a h => (c.faOth b h).1
  generalize hB : aB (s false).sp = B at hT hFW M2 W2 hFAo hBn
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [c.sp b]; omega
  have hal' : B.toNat % 16 = 0 := by omega
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := fa_eqsA B
  have hw : ∀ b i, i < 12 → Q772.RwN (s b).mem (fa B i) 8 := fun b i hi => fa_rwNA (hFW b) i hi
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
  -- the head group's `meta` words at `aM2`
  obtain ⟨hrep0, hsep0, -⟩ := c.mb false
  have hmo : ∀ y, y < 40 → ¬ env.others (g.metaAddr + BitVec.ofNat 64 y) ∧
      ¬ InImage (g.metaAddr + BitVec.ofNat 64 y) := fun y hy => by
    have := hsep0.1 _ (Or.inr (Or.inl (Q812Rq.metaIn c.si hg hy)))
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hgr : ∀ b, GroupRep (s b).mem g := fun b => (c.mb b).1.2.2.2.1 g hg
  have hnx : ∀ b, U64At (aM2 (s b) B) (g.metaAddr + 8#64) g.nextMeta := fun b =>
    Q812AM3.bytesAt_wrote (W2 b) (fun i hi hf => by
      have hi8 : i < 8 := by simpa [leBytes64] using hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hf
      exact (hmo _ (by omega)).1 (hFAo b _ hf)) (hgr b).2.1
  have hm0 : ∀ b, U64At (aM2 (s b) B) g.metaAddr g.prevMeta := fun b =>
    Q812AM3.bytesAt_wrote (W2 b) (fun i hi hf => by
      have hi8 : i < 8 := by simpa [leBytes64] using hi
      exact (hmo _ (by omega)).1 (hFAo b _ hf)) (hgr b).1
  have hfm : ∀ b, U32At (aM2 (s b) B) (g.metaAddr + 0x1c#64) g.freedMask := fun b => by
    have := M2.fm b p.sc hsc hAH; rw [hMT, hFMg] at this; exact this
  have hT1 : ∀ b, SV (s b) (T b) 0x100be60#64 B (aM (s b) B)
      (upd (aR (s b) B p.sc p.req g.metaAddr) 0#5 0#64) none (s b).os := fun b => by
    have := hT b; rw [hMT] at this; exact this
  clear hT
  -- stp x19, x20, [sp, #0x10]
  refine stStp hT1 hlt hal' 0xae60 19 20 0x10#64 0x100be64#64 rfl
    (fun b => by rw [e2]; exact r2 b) (fun b => by rw [e3]; exact r3 b) (fun T hT => ?_)
  clear hT1
  -- stp x27, x28, [sp, #0x50]
  refine stStp hT hlt hal' 0xae64 27 28 0x50#64 0x100be68#64 rfl
    (fun b => by rw [e10]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (r10 b)))
    (fun b => by rw [e11]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (r11 b)))
    (fun T hT' => ?_)
  clear hT
  have hT0 : ∀ b, SV (s b) (T b) 0x100be68#64 B (aM2 (s b) B)
      (upd (aR (s b) B p.sc p.req g.metaAddr) 0#5 0#64) none (s b).os := fun b =>
    (hT' b).cast rfl rfl (by unfold aM2; rw [← e2, ← e3, ← e10, ← e11]; simp [upd, aR]) (fun _ => rfl)
  clear hT'
  -- ldr w4, [x2, #0x1c]
  have hv := fun b => Q812C.u32_read (hfm b)
  refine sLd hT0 hlt 0xae68 .W32 .W32 4#5 (.Offset (.gpr 2#5) 0x1c#64)
    (g.metaAddr + 0x1c#64) (fun _ => BitVec.setWidth 64 g.freedMask) rfl
    (fun b => by simp [(hT0 b).regs, aR]) (fun b => (hv b).2) (fun b => by simp [(hv b).1])
    (fun T hT => ?_)
  clear hT0
  -- ldr x0, [x2, #8]
  have hn := fun b => Q812C.u64_read (hnx b)
  refine sLd hT hlt 0xae6c .W64 .X64 0#5 (.Offset (.gpr 2#5) 8#64)
    (g.metaAddr + 8#64) (fun _ => g.nextMeta) rfl
    (fun b => by simp [(hT b).regs, aR]) (fun b => (hn b).2) (fun b => by simp [(hn b).1])
    (fun T hT' => ?_)
  clear hT
  by_cases hf' : g.freedMask ≠ 0#32
  · -- cbnz w4 taken: rotation
    refine stJ hT' hlt 0xae70 (.cbz .W32 true (.gpr 4#5) 0x54#64) 0x100bec4#64 rfl
      (fun b => by simp [(hT' b).regs, (hT' b).pc, Q812CI.sw_ne hf']) (fun T hT => ?_)
    refine hR p s c g hg hhg hMT hAVg hf' hG T (fun b => ?_)
    rw [hB]; exact (hT b).cast rfl rfl rfl (fun _ => rfl)
  have hf : g.freedMask = 0#32 := Classical.not_not.1 hf'
  refine stJ hT' hlt 0xae70 (.cbz .W32 true (.gpr 4#5) 0x54#64) 0x100be74#64 rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, hf]) (fun T hT => ?_)
  clear hT'
  by_cases hnm : g.nextMeta ≠ g.metaAddr
  · refine hN p s c g hg hhg hMT hAVg hf hnm hG T (fun b => ?_)
    rw [hB]; exact (hT b).cast rfl rfl rfl (fun _ => rfl)
  have hnm' : g.nextMeta = g.metaAddr := Classical.not_not.1 hnm
  -- cmp x2, x0; b.eq
  refine stF hT hlt 0xae74 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 0#5) .LSL 0)
    0x100be78#64 (fun _ => fsub64 g.metaAddr g.nextMeta) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub64, aR]) (fun T hT' => ?_)
  clear hT
  refine sBc hT' hlt 0xae78 .EQ 0x44#64 0x100bebc#64 rfl
    (by rw [Q812C.c_eq64]; simp [hnm']) (fun T hT => ?_)
  clear hT'
  -- str xzr, [x3, x1, lsl #3]
  have hA := fun b => M2.ah b p.sc hsc
  rw [hMT] at hA
  have rA : ∀ b, Q772.RwN (aM2 (s b) B) (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 8 :=
    fun b => Q812C.rwN_of (hA b) 8 (by simp [leBytes64])
  refine sSt hT hlt 0xaebc .X64 .xzr (.RegOffset (.gpr 3#5) (.gpr 1#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) (fun _ => 0#64) rfl
    (fun b => by
      simp [(hT b).regs, mallocCtxAddr, aR]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    rA (fun b => by simp)
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64 _ (hT b).code (rA b))
    (fun T hT' => ?_)
  clear hT
  -- b 0x100be98
  refine stJ hT' hlt 0xaec0 (.b 0xffffffffffffffd8#64) 0x100be98#64 rfl
    (fun b => by simp [(hT' b).pc]) (fun T hT => ?_)
  clear hT'
  -- add x0, x22, #0x218
  refine stR hT hlt 0xae98 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5) 0x218#12 false)
    0x100be9c#64 0 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp [aR]) (fun T hT' => ?_)
  clear hT
  -- add x1, x23, #0xa
  refine stR hT' hlt 0xae9c (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 23#5) 0x00a#12 false) 0x100bea0#64 1
    (fun _ => BitVec.ofNat 64 (p.sc + 10)) rfl (fun b => by
      have e : BitVec.ofNat 64 p.sc + 10#64 = BitVec.ofNat 64 (p.sc + 10) := by
        apply BitVec.eq_of_toNat_eq; simp; try omega
      simp [(hT' b).regs, (hT' b).pc, Q812W2.addWC_add, aR]
      rw [e]) (fun T hT => ?_)
  clear hT'
  -- stp xzr, xzr, [x2]
  have rM : ∀ b, Q772.RwN ((aM2 (s b) B).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 0#64)
      g.metaAddr 8 := fun b => Q772.rwN_write64 _ _ (Q812C.rwN_of (hm0 b) 8 (by simp [leBytes64]))
  have rM8 : ∀ b, Q772.RwN ((aM2 (s b) B).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 0#64)
      (g.metaAddr + 8#64) 8 := fun b => Q772.rwN_write64 _ _ (Q812C.rwN_of (hnx b) 8 (by simp [leBytes64]))
  refine Q812AM3.sStpG hT hlt 0xaea0 .xzr .xzr (.Offset (.gpr 2#5) 0#64) g.metaAddr (fun _ => 0#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT b).regs, aR])
    (fun b => by simp only [Mem.writeSized]; exact rM b) (fun b => by simp only [Mem.writeSized]; exact rM8 b)
    (fun b => by simp) (fun b => by simp) (fun T hT' => ?_)
  clear hT
  -- ldr x2, [x0, x1, lsl #3]
  have hz : ∀ b, U64At ((((aM2 (s b) B).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 0#64).write64
      g.metaAddr 0#64).write64 (g.metaAddr + 8#64) 0#64)
      (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 0#64 := fun b => by
    have W1 := Q772.Wrote.w64 (A := fun a => ¬ InImage a) (m := (aM2 (s b) B).write64
      (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 0#64) 0#64
      (fun i hi => (hmo i (by omega)).2) (rM b)
    have W2' := Q772.Wrote.w64 (A := fun a => ¬ InImage a) (m := ((aM2 (s b) B).write64
      (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 0#64).write64 g.metaAddr 0#64) 0#64
      (fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hmo _ (by omega)).2)
      (W1.rwN (rM8 b))
    refine Q812AM3.bytesAt_wrote (W1.trans W2') (fun i hi hn => hn ?_) (Q812AM3.u64_w64 (rA b))
    have hi8 : i < 8 := by simpa [leBytes64] using hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Q812CI.ctx_img2 (by omega)
  have hzr := fun b => Q812C.u64_read (hz b)
  refine sLd hT' hlt 0xaea4 .W64 .X64 2#5 (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) (fun _ => 0#64) rfl
    (fun b => by
      simp [(hT' b).regs, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hzr b).2) (fun b => by simp [Mem.writeSized, (hzr b).1]) (fun T hT => ?_)
  clear hT'
  -- cbnz x2 (not taken); b 0x100c0a4
  refine stJ hT hlt 0xaea8 (.cbz .W64 true (.gpr 2#5) 0x24#64) 0x100beac#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT' => ?_)
  clear hT
  refine stJ hT' hlt 0xaeac (.b 0x1f8#64) 0x100c0a4#64 rfl (fun b => by simp [(hT' b).pc])
    (fun T hT => ?_)
  clear hT'
  refine hG (some g) T ⟨hhg, ring_single c.si hsc hg (Q812AS.hgOf_head hhg) hnm', hAVg, hf⟩
    (fun b => ⟨upd (upd (upd (upd (upd (upd (aR (s b) B p.sc p.req g.metaAddr) 0#5 0#64) 4#5
      (BitVec.setWidth 64 g.freedMask)) 0#5 g.nextMeta) (0 : BitVec 5) 0x1011218#64) (1 : BitVec 5)
      (BitVec.ofNat 64 (p.sc + 10))) 2#5 0#64, ?_, ?_⟩)
  · rw [hB]; exact ((hT b).weak).cast rfl rfl (by simp only [gM, Mem.writeSized]) (fun _ => rfl)
  · rw [hB]
    unfold GR
    refine ⟨by simp [aR], by simp [aR], by simp [aR], by simp [aR], by simp [aR], fun j hj => ?_⟩
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [aR]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC4
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_J` for `QSX`

Declarations `AvAt`, `avRot_of` of `AllocSlot_J`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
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

section
variable {k : State → State} {env : HeapEnv}

theorem avRot_ofX (hA : AvAtX k env) : AvRotX k env := by
  intro p s c g hg hhg hMT hAV hFM hG T hT
  have hsc := c.sc48
  have hhead := hgOf_head hhg
  -- the ring `g :: l`
  obtain ⟨l, hR⟩ : ∃ l, p.st.activeRings.getD p.sc [] = g.groupId :: l := by
    cases e : p.st.activeRings.getD p.sc [] with
    | nil => rw [e] at hhead; simp at hhead
    | cons a l => rw [e] at hhead; simp at hhead; exact ⟨l, by rw [hhead]⟩
  have hl : p.sc < p.st.activeRings.length := by rw [si_len c.si]; exact hsc
  have hgd : p.st.activeRings[p.sc]'hl = g.groupId :: l := by
    rw [← hR]; simp [List.getD_eq_getElem?_getD, hl]
  obtain ⟨d1, d2, d3, d4⟩ := Q812NF.si_ring c.si p.sc hl
  have hids := si_ids c.si
  have ha : ∀ y ∈ p.st.groups, y.groupId = g.groupId → y.availMask = 0#32 ∧ y.freedMask ≠ 0#32 :=
    fun y hy e => by rw [nodup_map_inj hids hy hg e]; exact ⟨hAV, hFM⟩
  have hsi' := si_rot c.si hsc hR ha
  have hinit : p.st.initDone = 1 := Q812CI.si_init c.si hg
  obtain ⟨m, hm, hhm, hahm, hmN⟩ := rot_head c.si hsc hg hR
  -- frame facts
  have hFW : ∀ b c', c' < 0x60 → IsRw (s b).mem (aB (s false).sp + BitVec.ofNat 64 c') :=
    fun b c' hc' => c.faRw b ⟨c', hc', rfl⟩
  have W2 : ∀ b, Q772.Wrote (FA (aB (s false).sp)) (s b).mem (aM2 (s b) (aB (s false).sp)) :=
    fun b => aM2_wrote (hFW b)
  have M2 := mxA c W2
  have hFAo : ∀ b a, FA (aB (s false).sp) a → env.others a ∧ ¬ InImage a := fun b a h => c.faOth b h
  have hal := c.al false
  have h96 := c.sp96
  have hBn := c.aBn
  have hlo := c.low.2.2.2.2.2.2.1
  generalize hB : aB (s false).sp = B at hT hFW W2 M2 hFAo hBn
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [c.sp b]; omega
  -- `mov x2, x0`
  refine stR hT hlt 0xaec4 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 0#5) .LSL 0) 0x100bec8#64 2
    (fun _ => g.nextMeta) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp [avR]) (fun T hT' => ?_)
  clear hT
  -- `str x0, [x3, x1, lsl #3]`
  have hAc := fun b => M2.ah b p.sc hsc
  have rA : ∀ b, Q772.RwN (aM2 (s b) B) (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 8 :=
    fun b => Q812C.rwN_of (hAc b) 8 (by simp [leBytes64])
  refine sSt hT' hlt 0xaec8 .X64 (.gpr 0#5) (.RegOffset (.gpr 3#5) (.gpr 1#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) (fun _ => g.nextMeta) rfl
    (fun b => by
      simp [(hT' b).regs, mallocCtxAddr, avR, aR]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    rA (fun b => by simp [(hT' b).regs, avR])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64 _ (hT' b).code (rA b))
    (fun T hT => ?_)
  clear hT'
  -- the state at `0x100becc`
  have hActS : ∀ a, ActB p.sc a → HeapStatic a := fun a ha => by
    simp only [HeapStatic, ActB, InRange, mallocCtxAddr] at ha ⊢
    left; bv_omega
  have hActI : ∀ a, ActB p.sc a → InImage a := fun a ha => heapStatic_image (hActS a ha)
  have hInA : Q772.InSet (ActB p.sc) (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 8 := by
    intro i hi
    simp only [ActB, InRange, mallocCtxAddr]
    bv_omega
  have WM : ∀ b, Q772.Wrote (ActB p.sc) (aM2 (s b) B)
      ((aM2 (s b) B).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) g.nextMeta) :=
    fun b => Q772.Wrote.w64 _ hInA (rA b)
  have WT : ∀ b, Q772.Wrote (fun a => FA (aB (s false).sp) a ∨ ActB p.sc a) (s b).mem
      ((aM2 (s b) B).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) g.nextMeta) :=
    fun b => by
      rw [hB]
      exact ((W2 b).mono (fun a h => Or.inl h)).trans ((WM b).mono (fun a h => Or.inr h))
  have hfrd : ∀ b i, i < 12 →
      ((aM2 (s b) B).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) g.nextMeta).read64
        (fa B i) = (aM2 (s b) B).read64 (fa B i) := fun b i hi =>
    Q772.read64_congr (P := FA B) (fun a ha => (WM b).rd a (fun hA => (hFAo b a ha).2 (hActI a hA)))
      (fa B i) (fun j hj => fa_inSetA B i hi j hj)
  have hHF : ∀ b, HeapFrame env p.L (s b) { s b with mem := aM2 (s b) B } := fun b =>
    ⟨fun a => ⟨(W2 b).perm a, (W2 b).vm a⟩,
      fun a hl ho _ => (W2 b).rd a (fun hf => ho (hFAo b a hf).1), rfl, rfl, rfl, rfl⟩
  have hB2 : ∀ b, MBody env p.L p.st p.rs p.fl { s b with mem := aM2 (s b) B } := fun b =>
    mbody_frame c.si (c.mb b) (hHF b)
  have hpv : ∀ b, PV (aM2 (s b) B)
      ((aM2 (s b) B).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) g.nextMeta) :=
    fun b a => ⟨(WM b).perm a, (WM b).vm a⟩
  have hbody : ∀ b, MBody env p.L (rotSt p.st p.sc) p.rs p.fl
      { s b with mem := ((aM2 (s b) B).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc))
        g.nextMeta) } := fun b =>
    mbody_ar c.si (hB2 b) (hpv b) rfl rfl
      (fun a hs => (WM b).rd a (fun hA => hs (hActS a hA)))
      (ctx_ar (hpv b) hsc (fun a ha => (WM b).rd a ha.2) (hB2 b).1.1
        (fun sc' hsc' hne => by
          simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hne])
        (by
          show U64At _ _ (activeHeadMeta (rotSt p.st p.sc) p.sc)
          rw [hahm, hmN]; exact Q812AM3.u64_w64 (rA b)))
  refine hA p s c (rotSt p.st p.sc) (ActB p.sc)
    (fun b => (aM2 (s b) B).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) g.nextMeta)
    m T ⟨⟨hsi', c.mx, c.net, hbody,
      fun b => anl_vm (s := s b) (fun a => (WT b).vm a) rfl rfl (c.anl b), WT,
      fun b => by
        rw [hB]; unfold FR
        rw [hfrd b 0 (by decide), hfrd b 1 (by decide), hfrd b 4 (by decide), hfrd b 5 (by decide),
          hfrd b 6 (by decide), hfrd b 7 (by decide), hfrd b 8 (by decide), hfrd b 9 (by decide)]
        exact aM2_fr (s b) B,
      fun b a ha => Q812AM3.ctx_rw (c.mb b).1.1 (hActS a ha), fun a ha _ => hActS a ha,
      fun a ha => Or.inr (hActS a ha),
      ((aM2_ML (A := (mSecOut p (fun i => i = 0#5) (s false)).mem)
        (fun a ha => hlo a (fun h => ha (Or.inl h)))
        (fun a hf => Or.inr (c.faStk false (by rw [hB]; exact hf)))).w64 _ _),
      fun b => ⟨by show (s b).os.physMemAvail + mPhys (rotSt p.st p.sc) = _; rfl,
        fun a ha => Or.inl (by rw [show ((aM2 (s b) B).write64 _ _).perm a = (s b).mem.perm a from
          (WT b).perm a] at ha; exact ha),
        fun a h => h, Nat.le_refl _, Nat.le_succ _, fun h => absurd h (Nat.lt_irrefl _),
        hinit, rfl⟩,
      fun a h => h⟩, extS_rot (extS_self p)⟩
    hm hhm ?_ (fun b => ?_)
    (fun b => ⟨upd (avR (s b) B p.sc p.req g.metaAddr g.freedMask g.nextMeta) 2#5 g.nextMeta, ?_, ?_, ?_⟩)
  · intro y hy hyR
    have hX : (rotSt p.st p.sc).activeRings.getD p.sc [] = l ++ [g.groupId] := by
      simp [rotSt, List.getD_eq_getElem?_getD, hl, hgd, rot1]
    rw [hX, List.mem_append, List.mem_singleton] at hyR
    rcases hyR with h | h
    · exact d3 y.groupId (by rw [hgd]; simp [h]) y hy rfl
    · exact ha y hy h
  · rw [hB]; unfold FR2
    rw [hfrd b 2 (by decide), hfrd b 3 (by decide), hfrd b 10 (by decide), hfrd b 11 (by decide)]
    exact aM2_fr2 (s b) B
  · rw [hB]; exact ((hT b).cast rfl rfl (by simp only [Mem.writeSized]) (fun _ => rfl))
  · simp [hmN]
  · rw [hB]; unfold GR
    refine ⟨by simp [avR, aR], by simp [avR, aR], by simp [avR, aR], by simp [avR, aR],
      by simp [avR, aR], fun j hj => ?_⟩
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [avR, aR]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC5
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_L` for `QSX`

Declarations `AvChk`, `avAt_of` of `AllocSlot_L`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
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
open Q812NF (zF8_toNat b5_of x_tbzF5 c_eqF awc32_m1' actM k_x_b)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv}

theorem avAt_ofX (hC : AvChkX k env) : AvAtX k env := by
  intro p s c X HW M m T A hm hhm hR hF2 hT
  have hsc := c.sc48
  obtain ⟨w, hw⟩ := Q812CF4.bchoose hT
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hgr : ∀ b, GroupRep (M b) m := fun b => (A.body b).1.2.2.2.1 m hm
  have hwf := si_wf A.si m hm
  have hli : m.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hfr : m.freeable = true := hwf.2.2.2.2.2.2.2.1
  have hmsc : m.sc = p.sc := hd_sc A.si hsc hm hhm
  have h8v := zF8_toNat hli (by omega) hfr
  have w2 : ∀ b, w b 2#5 = m.metaAddr := fun b => (hw b).2.1
  have hgw : ∀ b, GR (s b) (aB (s false).sp) p.sc p.req (w b) := fun b => (hw b).2.2
  -- ldrb w1, [x2, #0x20]
  have hF : ∀ b, (M b).read8 (m.metaAddr + 32#64) = (Q812C.zF m).extractLsb' 0 8 ∧
      (M b).canRead (m.metaAddr + 32#64) 1 = true := fun b =>
    (Q812C.u64_low (hgr b).2.2.2.2.2.1).2.2
  refine sLd (fun b => (hw b).1) hlt 0xaecc .W32 .B8 1#5 (.Offset (.gpr 2#5) 0x20#64)
    (m.metaAddr + 32#64) (fun _ => BitVec.setWidth 64 ((Q812C.zF m).extractLsb' 0 8)) rfl
    (fun b => by simp [((hw b).1).regs, w2]) (fun b => (hF b).2)
    (fun b => by simp [(hF b).1]) (fun T1 hT1 => ?_)
  -- mov w0, #2
  refine stR hT1 hlt 0xaed0 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0002#16 0) 0x100bed4#64 0#5
    (fun _ => 2#64) rfl (fun b => by simp [(hT1 b).pc, execMoveWide]) (fun T2 hT2 => ?_)
  -- ldr w4, [x2, #0x1c]
  have hFm : ∀ b, (M b).read32 (m.metaAddr + 0x1c#64) = m.freedMask ∧
      (M b).canRead (m.metaAddr + 0x1c#64) 4 = true := fun b => Q812C.u32_read (hgr b).2.2.2.2.1
  refine sLd hT2 hlt 0xaed4 .W32 .W32 4#5 (.Offset (.gpr 2#5) 0x1c#64) (m.metaAddr + 0x1c#64)
    (fun _ => BitVec.setWidth 64 m.freedMask) rfl (fun b => by simp [(hT2 b).regs, w2])
    (fun b => (hFm b).2) (fun b => by simp [(hFm b).1]) (fun T3 hT3 => ?_)
  -- ubfx x3, x1, #0, #5
  refine stR hT3 hlt 0xaed8 (.bitfield .W64 .UBFM (.gpr 3#5) (.gpr 1#5) 0 4) 0x100bedc#64 3#5
    (fun _ => BitVec.ofNat 64 m.lastIdx) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT3 b).regs, (hT3 b).pc]; rw [Q812C.v1, h8v]
      congr 2; omega) (fun T4 hT4 => ?_)
  -- lsl w0, w0, w3
  have mi : m.lastIdx % 32 = m.lastIdx := Nat.mod_eq_of_lt hli
  refine stR hT4 hlt 0xaedc (.dataProc2 .W32 .LSLV (.gpr 0#5) (.gpr 0#5) (.gpr 3#5)) 0x100bee0#64 0#5
    (fun _ => BitVec.setWidth 64 (2#32 <<< m.lastIdx)) rfl
    (fun b => by simp [(hT4 b).regs, (hT4 b).pc, mi]; done) (fun T5 hT5 => ?_)
  -- sub w0, w0, #1
  refine stR hT5 hlt 0xaee0 (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false) 0x100bee4#64 0#5
    (fun _ => BitVec.setWidth 64 (actM m.lastIdx)) rfl
    (fun b => by simp [(hT5 b).regs, (hT5 b).pc, awc32_m1']; done) (fun T6 hT6 => ?_)
  -- cmp w4, w0
  refine stF hT6 hlt 0xaee4 (.addSubShift .W32 .SUBS .xzr (.gpr 4#5) (.gpr 0#5) .LSL 0) 0x100bee8#64
    (fun _ => fsub32 (BitVec.setWidth 64 m.freedMask) (BitVec.setWidth 64 (actM m.lastIdx))) rfl
    (fun b => by simp [(hT6 b).regs, (hT6 b).pc, fsub32]) (fun T7 hT7 => ?_)
  by_cases hfull : m.freedMask ≠ actM m.lastIdx
  · -- not fully free: on to `0x100beec`
    refine sBc hT7 hlt 0xaee8 .EQ 0x70#64 0x100beec#64 rfl
      (by rw [c_eqF, decide_eq_false hfull]; rfl) (fun T8 hT8 => ?_)
    refine hC p s c X HW M m T8 A hm hhm hR hF2 (fun b => ⟨_, (hT8 b).weak, ?_, ?_, ?_⟩)
    · simp [w2]
    · simp
    · exact gr_of (hgw b) (fun j hj => by
        obtain ⟨n0, n1, n2, n3, n4, -⟩ := lo_ne hj
        simp [n0, n1, n2, n3, n4])
  -- fully free: skipped
  have hfull : m.freedMask = actM m.lastIdx := Classical.not_not.1 hfull
  refine sBc hT7 hlt 0xaee8 .EQ 0x70#64 0x100bf58#64 rfl
    (by rw [c_eqF, decide_eq_true hfull]; rfl) (fun T8 hT8 => ?_)
  -- tbz w1, #5 (freeable: not taken)
  refine stJ hT8 hlt 0xaf58 (.tbz .W32 false (.gpr 1#5) 5 0xffffffffffffff94#64) 0x100bf5c#64 rfl
    (fun b => by
      rw [x_tbzF5 _ 1#5 _ rfl (by rw [(hT8 b).regs, rd1]; exact b5_of hli h8v),
        (hT8 b).pc]; rfl) (fun T9 hT9 => ?_)
  -- add x0, x22, #0x218
  have g22 : ∀ b, w b 22#5 = 0x1011000#64 := fun b => (hgw b).2.1
  have g23 : ∀ b, w b 23#5 = BitVec.ofNat 64 p.sc := fun b => (hgw b).2.2.1
  refine stR hT9 hlt 0xaf5c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5) 0x218#12 false)
    0x100bf60#64 0#5 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT9 b).regs, (hT9 b).pc]; simp [g22]) (fun T10 hT10 => ?_)
  -- add x1, x23, #0xa
  refine stR hT10 hlt 0xaf60 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 23#5) 0x00a#12 false) 0x100bf64#64 1#5
    (fun _ => BitVec.ofNat 64 (p.sc + 10)) rfl (fun b => by
      have e : BitVec.ofNat 64 p.sc + 10#64 = BitVec.ofNat 64 (p.sc + 10) := by
        apply BitVec.eq_of_toNat_eq; simp; try omega
      simp [(hT10 b).regs, (hT10 b).pc, Q812W2.addWC_add, g23]
      rw [e]) (fun T11 hT11 => ?_)
  -- ldr x2, [x2, #8]
  have hN : ∀ b, (M b).read64 (m.metaAddr + 8#64) = m.nextMeta ∧
      (M b).canRead (m.metaAddr + 8#64) 8 = true := fun b => Q812C.u64_read (hgr b).2.1
  refine sLd hT11 hlt 0xaf64 .W64 .X64 2#5 (.Offset (.gpr 2#5) 8#64) (m.metaAddr + 8#64)
    (fun _ => m.nextMeta) rfl (fun b => by simp [(hT11 b).regs, w2]) (fun b => (hN b).2)
    (fun b => by simp [(hN b).1]) (fun T12 hT12 => ?_)
  -- str x2, [x0, x1, lsl #3]
  have rA : ∀ b, Q772.RwN (M b) (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 8 := fun b =>
    Q812C.rwN_of (((A.body b).1.1).2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc) 8 (by simp [leBytes64])
  refine sSt hT12 hlt 0xaf68 .X64 (.gpr 2#5) (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) (fun _ => m.nextMeta) rfl
    (fun b => by
      simp [(hT12 b).regs, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    rA (fun b => by simp [(hT12 b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64 _ (hT12 b).code (rA b))
    (fun T13 hT13 => ?_)
  -- the rotated state
  have A' := avS_rotX c A hm hhm hR
  obtain ⟨-, hR', m', hm', hhm', hahm, hmN⟩ := rot_ring A.si hsc hm hhm hR
  have hgr' : ∀ b, GroupRep ((M b).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc))
      m.nextMeta) m' := fun b => (A'.body b).1.2.2.2.1 m' hm'
  -- ldr w4, [x2, #0x1c]
  have hFm' : ∀ b, ((M b).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc))
      m.nextMeta).read32 (m'.metaAddr + 0x1c#64) = m'.freedMask ∧
      ((M b).write64 (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc))
        m.nextMeta).canRead (m'.metaAddr + 0x1c#64) 4 = true := fun b =>
    Q812C.u32_read (hgr' b).2.2.2.2.1
  refine sLd hT13 hlt 0xaf6c .W32 .W32 4#5
    (.Offset (.gpr 2#5) 0x1c#64) (m'.metaAddr + 0x1c#64)
    (fun _ => BitVec.setWidth 64 m'.freedMask) rfl
    (fun b => by simp [(hT13 b).regs, hmN]) (fun b => (hFm' b).2) (fun b => by simp only [Mem.writeSized]; simp [(hFm' b).1])
    (fun T14 hT14 => ?_)
  -- b 0x100beec
  refine stJ hT14 hlt 0xaf70 (.b 0xffffffffffffff7c#64) 0x100beec#64 rfl
    (fun b => by rw [k_x_b, (hT14 b).pc]; rfl) (fun T15 hT15 => ?_)
  refine hC p s c (rotSt X p.sc) _ _ m' T15 A' hm' hhm' hR'
    (fun b => fr2_rot c b (hF2 b) (rA b) _) (fun b => ⟨_, (hT15 b).weak, ?_, ?_, ?_⟩)
  · simp [hmN]
  · simp
  · exact gr_of (hgw b) (fun j hj => by
      obtain ⟨n0, n1, n2, n3, n4, -⟩ := lo_ne hj
      simp [n0, n1, n2, n3, n4])

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC6
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_M` for `QSX`

Declarations `AvActv`, `AvExt`, `avChk_of` of `AllocSlot_M`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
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
open Q812NF (zF8_toNat b5_of x_tbzF5 c_eqF awc32_m1' actM k_x_b all_ones32)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv}

theorem avChk_ofX (hA : AvActvX k env) (hE : AvExtX k env) : AvChkX k env := by
  intro p s c X HW M m T A hm hhm hR hF2 hT
  have hsc := c.sc48
  obtain ⟨w, hw⟩ := Q812CF4.bchoose hT
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hgr : ∀ b, GroupRep (M b) m := fun b => (A.body b).1.2.2.2.1 m hm
  obtain ⟨-, -, -, -, -, hli, hai, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    si_wf A.si m hm
  have hmsc : m.sc = p.sc := hd_sc A.si hsc hm hhm
  have hai32 : m.activeIdx < 32 := by omega
  have w2 : ∀ b, w b 2#5 = m.metaAddr := fun b => (hw b).2.1
  have w4 : ∀ b, w b 4#5 = BitVec.setWidth 64 m.freedMask := fun b => (hw b).2.2.1
  have hgw : ∀ b, GR (s b) (aB (s false).sp) p.sc p.req (w b) := fun b => (hw b).2.2.2
  have hRm := hR m hm (List.mem_of_mem_head? (hgOf_head hhm))
  -- ldr x5, [x2, #0x10]
  have hG : ∀ b, (M b).read64 (m.metaAddr + 0x10#64) = m.groupAddr ∧
      (M b).canRead (m.metaAddr + 0x10#64) 8 = true := fun b => Q812C.u64_read (hgr b).2.2.1
  refine sLd (fun b => (hw b).1) hlt 0xaeec .W64 .X64 5#5 (.Offset (.gpr 2#5) 0x10#64)
    (m.metaAddr + 0x10#64) (fun _ => m.groupAddr) rfl
    (fun b => by simp [((hw b).1).regs, w2]) (fun b => (hG b).2)
    (fun b => by simp [(hG b).1]) (fun T1 hT1 => ?_)
  -- mov w0, #2
  refine stR hT1 hlt 0xaef0 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0002#16 0) 0x100bef4#64 0#5
    (fun _ => 2#64) rfl (fun b => by simp [(hT1 b).pc, execMoveWide]) (fun T2 hT2 => ?_)
  -- ldrb w1, [x5, #8]
  have hI : ∀ b, ((M b).read8 (m.groupAddr + 8#64)).toNat % 32 = m.activeIdx := fun b => by
    rw [ai_mod (hgr b).2.2.2.2.2.2.2.2.1]; omega
  have hIr : ∀ b, (M b).canRead (m.groupAddr + 8#64) 1 = true := fun b =>
    Q772.canRead_rw (Q812CF4.rwN1 (hgr b).2.2.2.2.2.2.2.1)
  refine sLd hT2 hlt 0xaef4 .W32 .B8 1#5 (.Offset (.gpr 5#5) 8#64) (m.groupAddr + 8#64)
    (fun b => BitVec.setWidth 64 ((M b).read8 (m.groupAddr + 8#64))) rfl
    (fun b => by simp [(hT2 b).regs]) (fun b => hIr b) (fun b => by simp) (fun T3 hT3 => ?_)
  -- and w3, w1, #0x1f
  refine stR hT3 hlt 0xaef8 (.logicalImm .W32 .AND (.gpr 3#5) (.gpr 1#5) 0x0000001f0000001f#64)
    0x100befc#64 3#5 (fun _ => BitVec.ofNat 64 m.activeIdx) rfl
    (fun b => by simp [(hT3 b).regs, (hT3 b).pc]; rw [Q812C.v1, hI b]) (fun T4 hT4 => ?_)
  -- ubfx x1, x1, #0, #5
  refine stR hT4 hlt 0xaefc (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 1#5) 0 4) 0x100bf00#64 1#5
    (fun _ => BitVec.ofNat 64 m.activeIdx) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT4 b).regs, (hT4 b).pc]; rw [Q812C.v1, hI b])
    (fun T5 hT5 => ?_)
  -- lsl w0, w0, w1
  have mi : m.activeIdx % 32 = m.activeIdx := Nat.mod_eq_of_lt hai32
  refine stR hT5 hlt 0xaf00 (.dataProc2 .W32 .LSLV (.gpr 0#5) (.gpr 0#5) (.gpr 1#5)) 0x100bf04#64 0#5
    (fun _ => BitVec.setWidth 64 (2#32 <<< m.activeIdx)) rfl
    (fun b => by simp [(hT5 b).regs, (hT5 b).pc, mi]; done) (fun T6 hT6 => ?_)
  -- sub w0, w0, #1
  refine stR hT6 hlt 0xaf04 (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false) 0x100bf08#64 0#5
    (fun _ => BitVec.setWidth 64 (actM m.activeIdx)) rfl
    (fun b => by simp [(hT6 b).regs, (hT6 b).pc, awc32_m1']; done) (fun T7 hT7 => ?_)
  -- tst w0, w4
  refine stF hT7 hlt 0xaf08 (.logicalShift .W32 .ANDS .xzr (.gpr 0#5) (.gpr 4#5) .LSL 0) 0x100bf0c#64
    (fun _ => { n := (actM m.activeIdx).msb && (m.freedMask).msb, z := (actM m.activeIdx &&& m.freedMask) == 0#32 })
    rfl (fun b => by simp [(hT7 b).regs, (hT7 b).pc, w4]; done) (fun T8 hT8 => ?_)
  by_cases hnz : actM m.activeIdx &&& m.freedMask ≠ 0#32
  · -- b.ne taken: `activate_group(m)`
    refine sBc hT8 hlt 0xaf0c .NE 0x20#64 0x100bf2c#64 rfl (by simp [hnz]) (fun T9 hT9 => ?_)
    refine hA p s c X HW M m T9 A hm hhm hR hnz hF2 (fun b => ⟨_, (hT9 b).weak, ?_, ?_⟩)
    · simp [w2]
    · exact gr_of (hgw b) (fun j hj => by
        obtain ⟨n0, n1, n2, n3, n4, n5, -⟩ := lo_ne hj
        simp [n0, n1, n2, n3, n4, n5])
  have hz : actM m.activeIdx &&& m.freedMask = 0#32 := Classical.not_not.1 hnz
  refine sBc hT8 hlt 0xaf0c .NE 0x20#64 0x100bf10#64 rfl (by simp [hz]) (fun T9 hT9 => ?_)
  -- ldr x4, [x2, #8]
  have hN : ∀ b, (M b).read64 (m.metaAddr + 8#64) = m.nextMeta ∧
      (M b).canRead (m.metaAddr + 8#64) 8 = true := fun b => Q812C.u64_read (hgr b).2.1
  refine sLd hT9 hlt 0xaf10 .W64 .X64 4#5 (.Offset (.gpr 2#5) 8#64) (m.metaAddr + 8#64)
    (fun _ => m.nextMeta) rfl (fun b => by simp [(hT9 b).regs, w2]) (fun b => (hN b).2)
    (fun b => by simp [(hN b).1]) (fun T10 hT10 => ?_)
  -- cmp x2, x4
  refine stF hT10 hlt 0xaf14 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 4#5) .LSL 0) 0x100bf18#64
    (fun _ => fsub64 m.metaAddr m.nextMeta) rfl
    (fun b => by simp [(hT10 b).regs, (hT10 b).pc, fsub64, w2]) (fun T11 hT11 => ?_)
  by_cases hself : m.metaAddr = m.nextMeta
  · -- the lone group: the extension
    refine sBc hT11 hlt 0xaf18 .EQ 0x5c#64 0x100bf74#64 rfl
      (by rw [Q812C.c_eq64, decide_eq_true hself]; rfl) (fun T12 hT12 => ?_)
    refine hE p s c X HW M m T12 A hm hhm hR hz hself.symm hF2
      (fun b => ⟨_, (hT12 b).weak, ?_, ?_, ?_, ?_, ?_⟩)
    · simp [w2]
    · simp
    · simp [hself]
    · simp
    · exact gr_of (hgw b) (fun j hj => by
        obtain ⟨n0, n1, n2, n3, n4, n5, -⟩ := lo_ne hj
        simp [n0, n1, n2, n3, n4, n5])
  refine sBc hT11 hlt 0xaf18 .EQ 0x5c#64 0x100bf1c#64 rfl
    (by rw [Q812C.c_eq64, decide_eq_false hself]; rfl) (fun T12 hT12 => ?_)
  -- add x0, x22, #0x218
  have g22 : ∀ b, w b 22#5 = 0x1011000#64 := fun b => (hgw b).2.1
  have g23 : ∀ b, w b 23#5 = BitVec.ofNat 64 p.sc := fun b => (hgw b).2.2.1
  refine stR hT12 hlt 0xaf1c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5) 0x218#12 false)
    0x100bf20#64 0#5 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT12 b).regs, (hT12 b).pc]; simp [g22])
    (fun T13 hT13 => ?_)
  -- add x1, x23, #0xa
  refine stR hT13 hlt 0xaf20 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 23#5) 0x00a#12 false) 0x100bf24#64 1#5
    (fun _ => BitVec.ofNat 64 (p.sc + 10)) rfl (fun b => by
      have e : BitVec.ofNat 64 p.sc + 10#64 = BitVec.ofNat 64 (p.sc + 10) := by
        apply BitVec.eq_of_toNat_eq; simp; try omega
      simp [(hT13 b).regs, (hT13 b).pc, Q812W2.addWC_add, g23]
      rw [e]) (fun T14 hT14 => ?_)
  -- mov x2, x4
  refine stR hT14 hlt 0xaf24 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 4#5) .LSL 0) 0x100bf28#64 2#5
    (fun _ => m.nextMeta) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hT14 b).regs, (hT14 b).pc]; simp)
    (fun T15 hT15 => ?_)
  -- str x4, [x0, x1, lsl #3]
  have rA : ∀ b, Q772.RwN (M b) (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) 8 := fun b =>
    Q812C.rwN_of (((A.body b).1.1).2.2.2.2.2.2.2.2.2.2.2.1 p.sc hsc) 8 (by simp [leBytes64])
  refine sSt hT15 hlt 0xaf28 .X64 (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc)) (fun _ => m.nextMeta) rfl
    (fun b => by
      simp [(hT15 b).regs, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    rA (fun b => by simp [(hT15 b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64 _ (hT15 b).code (rA b))
    (fun T16 hT16 => ?_)
  -- the rotated state, its head `m'`
  have A' := avS_rotX c A hm hhm hR
  obtain ⟨-, hR', m', hm', hhm', hahm, hmN⟩ := rot_ring A.si hsc hm hhm hR
  have hm'sc : m'.sc = p.sc := hd_sc A'.si hsc hm' hhm'
  have hRm' := hR' m' hm' (List.mem_of_mem_head? (hgOf_head hhm'))
  have hnz' : actM m'.activeIdx &&& m'.freedMask ≠ 0#32 :=
    nz_next A.si hsc hm hm' hmsc hm'sc hRm.2 hRm'.2 hz (by rw [hmN]; exact Ne.symm hself)
  refine hA p s c (rotSt X p.sc) _ _ m' T16 A' hm' hhm' hR' hnz'
    (fun b => fr2_rot c b (hF2 b) (rA b) _) (fun b => ⟨_, (hT16 b).weak, ?_, ?_⟩)
  · simp [hmN]
  · exact gr_of (hgw b) (fun j hj => by
      obtain ⟨n0, n1, n2, n3, n4, n5, -⟩ := lo_ne hj
      simp [n0, n1, n2, n3, n4, n5])

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC7
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_T` for `QSX`

Declarations `fin024`, `fin090`, `decTail` of `AllocSlot_T`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub32 fsub64)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa hgOf si_len anl_vm ML sSt sBc)
open Q812NF (zF_dec k_sub32 k_sub32n c_ls32 c_ls32_lo ctx_bnc k_x_b sw32)

section
variable {k : State → State} {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The restores at `0x100c024`, then the claim. -/
theorem fin024X (c : SC env p s) {E : Bool → State}
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails) {Y : MallocngState} {HW : BitVec 64 → Prop}
    {M : Bool → Memory} (A : AvSX env p s Y HW M) {h : GroupDesc} {gPos : Nat}
    (hgp : Y.groups[gPos]? = some h) (hhd : (Y.activeRings.getD p.sc []).head? = some h.groupId)
    (hgsc : h.sc = p.sc) (hne : h.availMask ≠ 0#32) (hF2 : ∀ b, FR2 (M b) (s b) (aB (s false).sp))
    {S : Bool → State} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100c024#64 (aB (s false).sp) (M b) (v b) (ps b) (s b).os)
    (h0 : ∀ b, v b 0#5 = BitVec.setWidth 64 h.availMask) (h2 : ∀ b, v b 2#5 = h.metaAddr)
    (hg : ∀ b, GR (s b) (aB (s false).sp) p.sc p.req (v b)) :
    TR k s S (QSX env p s) := by
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hal : (aB (s false).sp).toNat % 16 = 0 := by
    have := c.al false; have := c.aBn; have := c.sp96; omega
  have fR : ∀ b i, i < 12 → Q772.RwN (M b) (fa (aB (s false).sp) i) 8 := fun b i hi j hj =>
    (A.wr b).isRw (c.faRw b (fa_inSetA _ i hi j hj))
  obtain ⟨-, -, e2, e3, -, -, -, -, -, -, e10, e11⟩ := fa_eqsA (aB (s false).sp)
  refine stLdp hS hlt hal 0xb024 19#5 20#5 0x10#64 0x100c028#64 rfl
    (fun b => by rw [e2]; exact fR b 2 (by decide)) (fun b => by rw [e3]; exact fR b 3 (by decide))
    (fun T1 hT1 => ?_)
  refine stLdp hT1 hlt hal 0xb028 27#5 28#5 0x50#64 0x100c02c#64 rfl
    (fun b => by rw [e10]; exact fR b 10 (by decide)) (fun b => by rw [e11]; exact fR b 11 (by decide))
    (fun T2 hT2 => ?_)
  refine claimTailEX c hE hEx A.toAvS A.ext hgp hhd hgsc hne (fun b => (hT2 b).weak) (fun b => ?_) (fun b => ?_)
    (fun b j hj => ?_)
  · simp [upd, h0 b]
  · simp [upd, h2 b]
  · rcases hj with rfl | rfl | rfl | rfl | rfl
    · simp [upd]; rw [e2]; exact (hF2 b).1
    · simp [upd]; rw [e3]; exact (hF2 b).2.1
    · simp [upd]; rw [e10]; exact (hF2 b).2.2.1
    · simp [upd]; rw [e11]; exact (hF2 b).2.2.2
    · simp [upd]; exact (hg b).2.2.2.2.2 31#5 (by simp)

/-- The restores at `0x100c090`, `b 0x100c02c`, then the claim. -/
theorem fin090X (c : SC env p s) {E : Bool → State}
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails) {Y : MallocngState} {HW : BitVec 64 → Prop}
    {M : Bool → Memory} (A : AvSX env p s Y HW M) {h : GroupDesc} {gPos : Nat}
    (hgp : Y.groups[gPos]? = some h) (hhd : (Y.activeRings.getD p.sc []).head? = some h.groupId)
    (hgsc : h.sc = p.sc) (hne : h.availMask ≠ 0#32) (hF2 : ∀ b, FR2 (M b) (s b) (aB (s false).sp))
    {S : Bool → State} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100c090#64 (aB (s false).sp) (M b) (v b) (ps b) (s b).os)
    (h0 : ∀ b, v b 0#5 = BitVec.setWidth 64 h.availMask) (h2 : ∀ b, v b 2#5 = h.metaAddr)
    (hg : ∀ b, GR (s b) (aB (s false).sp) p.sc p.req (v b)) :
    TR k s S (QSX env p s) := by
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hal : (aB (s false).sp).toNat % 16 = 0 := by
    have := c.al false; have := c.aBn; have := c.sp96; omega
  have fR : ∀ b i, i < 12 → Q772.RwN (M b) (fa (aB (s false).sp) i) 8 := fun b i hi j hj =>
    (A.wr b).isRw (c.faRw b (fa_inSetA _ i hi j hj))
  obtain ⟨-, -, e2, e3, -, -, -, -, -, -, e10, e11⟩ := fa_eqsA (aB (s false).sp)
  refine stLdp hS hlt hal 0xb090 19#5 20#5 0x10#64 0x100c094#64 rfl
    (fun b => by rw [e2]; exact fR b 2 (by decide)) (fun b => by rw [e3]; exact fR b 3 (by decide))
    (fun T1 hT1 => ?_)
  refine stLdp hT1 hlt hal 0xb094 27#5 28#5 0x50#64 0x100c098#64 rfl
    (fun b => by rw [e10]; exact fR b 10 (by decide)) (fun b => by rw [e11]; exact fR b 11 (by decide))
    (fun T2 hT2 => ?_)
  refine stJ hT2 hlt 0xb098 (.b 0xffffffffffffff94#64) 0x100c02c#64 rfl
    (fun b => by rw [k_x_b, (hT2 b).pc]; rfl) (fun T3 hT3 => ?_)
  refine claimTailEX c hE hEx A.toAvS A.ext hgp hhd hgsc hne (fun b => (hT3 b).weak) (fun b => ?_) (fun b => ?_)
    (fun b j hj => ?_)
  · simp [upd, h0 b]
  · simp [upd, h2 b]
  · rcases hj with rfl | rfl | rfl | rfl | rfl
    · simp [upd]; rw [e2]; exact (hF2 b).1
    · simp [upd]; rw [e3]; exact (hF2 b).2.1
    · simp [upd]; rw [e10]; exact (hF2 b).2.2.1
    · simp [upd]; rw [e11]; exact (hF2 b).2.2.2
    · simp [upd]; exact (hg b).2.2.2.2.2 31#5 (by simp)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- `0x100c010` (after `activate_group`) to the stop. -/
theorem decTailX (c : SC env p s) {E : Bool → State}
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails) {Y : MallocngState} {HW : BitVec 64 → Prop}
    {M : Bool → Memory} (A : AvSX env p s Y HW M) {h : GroupDesc} {gPos : Nat}
    (hgp : Y.groups[gPos]? = some h) (hhd : (Y.activeRings.getD p.sc []).head? = some h.groupId)
    (hgsc : h.sc = p.sc) (hne : h.availMask ≠ 0#32) (hF2 : ∀ b, FR2 (M b) (s b) (aB (s false).sp))
    {S : Bool → State} {v : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100c010#64 (aB (s false).sp) (M b) (v b) none (s b).os)
    (h0 : ∀ b, v b 0#5 = BitVec.setWidth 64 h.availMask) (h2 : ∀ b, v b 2#5 = h.metaAddr)
    (hg : ∀ b, GR (s b) (aB (s false).sp) p.sc p.req (v b)) :
    TR k s S (QSX env p s) := by
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hh : h ∈ Y.groups := List.mem_of_getElem? hgp
  have hgr : ∀ b, GroupRep (M b) h := fun b => (A.body b).1.2.2.2.1 h hh
  obtain ⟨-, -, -, -, -, hli, -, hfr, -, -⟩ := si_wf A.si h hh
  have hsc : h.sc < 48 := by rw [hgsc]; exact c.sc48
  have h16 := (zF_dec hli (by omega) hfr).2
  -- registers kept
  have keep : ∀ b (w : BitVec 5 → BitVec 64), (∀ j, j ≠ 1#5 → j ≠ 3#5 → w j = v b j) →
      w 0#5 = BitVec.setWidth 64 h.availMask ∧ w 2#5 = h.metaAddr ∧
        GR (s b) (aB (s false).sp) p.sc p.req w := fun b w hw =>
    ⟨(hw _ (by decide) (by decide)).trans (h0 b), (hw _ (by decide) (by decide)).trans (h2 b),
      gr_of (hg b) (fun j hj => hw j (lo_ne hj).2.1 (lo_ne hj).2.2.2.1)⟩
  -- ldrh w1, [x2, #0x20]
  have hF16 : ∀ b, (M b).read16 (h.metaAddr + 0x20#64) = Q812C.zF16 h ∧
      (M b).canRead (h.metaAddr + 0x20#64) 2 = true := fun b =>
    ⟨(Q812C.u64_low (hgr b).2.2.2.2.2.1).1, (Q812C.u64_low (hgr b).2.2.2.2.2.1).2.1⟩
  refine sLd hS hlt 0xb010 .W32 .H16 1#5 (.Offset (.gpr 2#5) 0x20#64) (h.metaAddr + 0x20#64)
    (fun _ => BitVec.setWidth 64 (Q812C.zF16 h)) rfl (fun b => by simp [(hS b).regs, h2 b])
    (fun b => (hF16 b).2) (fun b => by simp [(hF16 b).1]) (fun T1 hT1 => ?_)
  -- ubfx x1, x1, #6, #6
  refine stR hT1 hlt 0xb014 (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 1#5) 6 11) 0x100c018#64 1#5
    (fun _ => BitVec.ofNat 64 h.sc) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT1 b).regs, (hT1 b).pc]; rw [Q812C.v_sc]
      rw [show (Q812C.zF16 h).toNat / 64 % 64 = h.sc from h16])
    (fun T2 hT2 => ?_)
  -- the lazy restores when no bounce is decayed
  have F24 : ∀ (T : Bool → State) (w : Bool → BitVec 5 → BitVec 64) (ps : Bool → Option PState),
      (∀ b, SV (E b) (T b) 0x100c024#64 (aB (s false).sp) (M b) (w b) (ps b) (s b).os) →
      (∀ b j, j ≠ 1#5 → j ≠ 3#5 → w b j = v b j) → TR k s T (QSX env p s) :=
    fun T w ps hT hw => fin024X c hE hEx A hgp hhd hgsc hne hF2 hT (fun b => (keep b _ (hw b)).1)
      (fun b => (keep b _ (hw b)).2.1) (fun b => (keep b _ (hw b)).2.2)
  by_cases h7 : 7 ≤ h.sc
  · -- sub w1, w1, #7
    refine stR hT2 hlt 0xb018 (.addSubImm .W32 .SUB (.gpr 1#5) (.gpr 1#5) 0x007#12 false) 0x100c01c#64 1#5
      (fun _ => BitVec.ofNat 64 (h.sc - 7)) rfl
      (fun b => by
        rw [k_sub32n _ 1#5 1#5 _ h.sc 7 (by rw [(hT2 b).regs]; simp) h7 (by omega) rfl rfl rfl,
          (hT2 b).pc]; rfl) (fun T3 hT3 => ?_)
    -- cmp w1, #0x1f
    refine stF hT3 hlt 0xb01c (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 0x01f#12 false) 0x100c020#64
      (fun _ => fsub32 (BitVec.ofNat 64 (h.sc - 7)) 31#64) rfl
      (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub32]) (fun T4 hT4 => ?_)
    rcases Nat.lt_or_ge 38 h.sc with h38 | h38
    · refine sBc hT4 hlt 0xb020 .LS 0x58#64 0x100c024#64 rfl
        (by rw [c_ls32 _ _ (by simp; omega) (by decide),
          decide_eq_false (show ¬ (BitVec.ofNat 64 (h.sc - 7)).toNat ≤ (31#64 : BitVec 64).toNat by
            simp; omega)]; rfl)
        (fun T5 hT5 => F24 T5 _ _ hT5 (fun b j a1 a3 => by simp [a1]))
    refine sBc hT4 hlt 0xb020 .LS 0x58#64 0x100c078#64 rfl
      (by rw [c_ls32 _ _ (by simp; omega) (by decide),
        decide_eq_true (show (BitVec.ofNat 64 (h.sc - 7)).toNat ≤ (31#64 : BitVec 64).toNat by
          simp; omega)]; rfl)
      (fun T5 hT5 => ?_)
    have g22 : ∀ b, v b 22#5 = 0x1011000#64 := fun b => (hg b).2.1
    -- add x3, x22, #0x218
    refine stR hT5 hlt 0xb078 (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 22#5) 0x218#12 false)
      0x100c07c#64 3#5 (fun _ => 0x1011218#64) rfl
      (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT5 b).regs, (hT5 b).pc]; simp [g22]) (fun T6 hT6 => ?_)
    -- add x1, x3, w1, sxtw
    refine stR hT6 hlt 0xb07c (.addSubExt .W64 .ADD (.gpr 1#5) (.gpr 3#5) (.gpr 1#5) .SXTW 0) 0x100c080#64
      1#5 (fun _ => 0x1011218#64 + BitVec.ofNat 64 (h.sc - 7)) rfl
      (fun b => by
        simp [(hT6 b).regs, (hT6 b).pc, Q812W2.addWC_add]
        rw [Q812C.se32 _ (by omega)]) (fun T7 hT7 => ?_)
    -- ldrb w3, [x1, #0x370]
    have hi : h.sc - 7 < 32 := by omega
    have hB := fun b => Q812C.u8_read (ctx_bnc (A.body b).1.1 (h.sc - 7) hi)
    refine sLd hT7 hlt 0xb080 .W32 .B8 3#5 (.Offset (.gpr 1#5) 0x370#64)
      (mallocCtxAddr + BitVec.ofNat 64 (0x370 + (h.sc - 7)))
      (fun _ => BitVec.setWidth 64 (Y.bounces.getD (h.sc - 7) 0#8)) rfl
      (fun b => by
        simp [(hT7 b).regs, mallocCtxAddr]
        apply BitVec.eq_of_toNat_eq; simp; omega)
      (fun b => (hB b).2) (fun b => by simp [(hB b).1]) (fun T8 hT8 => ?_)
    by_cases hz : Y.bounces.getD (h.sc - 7) 0#8 = 0#8
    · -- cbz taken: no decay
      refine stJ hT8 hlt 0xb084 (.cbz .W32 false (.gpr 3#5) 0xffffffffffffffa0#64) 0x100c024#64 rfl
        (fun b => by
          rw [x_cbz32T8 _ 3#5 _ (by
            rw [(hT8 b).regs]; simp only [upd, eq_self_iff_true, ↓reduceIte]; rw [hz]) rfl, (hT8 b).pc]; rfl)
        (fun T9 hT9 => F24 T9 _ _ hT9 (fun b j a1 a3 => by simp [a1, a3]))
    refine stJ hT8 hlt 0xb084 (.cbz .W32 false (.gpr 3#5) 0xffffffffffffffa0#64) 0x100c088#64 rfl
      (fun b => by
        rw [x_cbz32F8 _ 3#5 _ (Y.bounces.getD (h.sc - 7) 0#8) (by rw [(hT8 b).regs]; simp) hz rfl,
          (hT8 b).pc]; rfl)
      (fun T9 hT9 => ?_)
    -- sub w3, w3, #1
    have hx1 : 1 ≤ (Y.bounces.getD (h.sc - 7) 0#8).toNat := by
      rcases Nat.eq_zero_or_pos (Y.bounces.getD (h.sc - 7) 0#8).toNat with e | e
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) hz
      · exact e
    have hx8 := (Y.bounces.getD (h.sc - 7) 0#8).isLt
    refine stR hT9 hlt 0xb088 (.addSubImm .W32 .SUB (.gpr 3#5) (.gpr 3#5) 0x001#12 false) 0x100c08c#64 3#5
      (fun _ => BitVec.ofNat 64 ((Y.bounces.getD (h.sc - 7) 0#8).toNat - 1)) rfl
      (fun b => by
        rw [k_sub32n _ 3#5 3#5 _ (Y.bounces.getD (h.sc - 7) 0#8).toNat 1
          (by rw [(hT9 b).regs]; simp; try (apply BitVec.eq_of_toNat_eq; simp)) hx1 (by omega) rfl rfl rfl,
          (hT9 b).pc]; rfl) (fun T10 hT10 => ?_)
    -- strb w3, [x1, #0x370]
    have rB : ∀ b, IsRw (M b) (mallocCtxAddr + BitVec.ofNat 64 (0x370 + (h.sc - 7))) := fun b => by
      have := (ctx_bnc (A.body b).1.1 (h.sc - 7) hi) 0 (by simp)
      simpa using this.1
    refine sSt hT10 hlt 0xb08c .B8 (.gpr 3#5) (.Offset (.gpr 1#5) 0x370#64)
      (mallocCtxAddr + BitVec.ofNat 64 (0x370 + (h.sc - 7)))
      (fun _ => BitVec.ofNat 64 ((Y.bounces.getD (h.sc - 7) 0#8).toNat - 1)) rfl
      (fun b => by
        simp [(hT10 b).regs, mallocCtxAddr]
        apply BitVec.eq_of_toNat_eq; simp; omega)
      (fun b => Q812CF4.rwN1 (rB b)) (fun b => by simp [(hT10 b).regs])
      (fun b => by rw [ws8]; exact Q772.code_write8 _ (hT10 b).code (rB b))
      (fun T11 hT11 => ?_)
    have A' := avS_bnX c A hi (BitVec.ofNat 8 ((Y.bounces.getD (h.sc - 7) 0#8).toNat - 1))
    refine fin090X c hE hEx A' hgp hhd hgsc hne
      (fun b => fr2_bn c b (hF2 b) hi _) (fun b => (hT11 b).cast rfl rfl (ws8 _ _ _) (fun _ => rfl))
      (fun b => ?_) (fun b => ?_) (fun b => ?_)
    · simp [h0 b]
    · simp [h2 b]
    · exact gr_of (hg b) (fun j hj => by
        obtain ⟨n0, n1, n2, n3, -⟩ := lo_ne hj
        simp [n1, n3])
  · -- `sc < 7`: no bounce
    refine stR hT2 hlt 0xb018 (.addSubImm .W32 .SUB (.gpr 1#5) (.gpr 1#5) 0x007#12 false) 0x100c01c#64 1#5
      (fun _ => BitVec.setWidth 64 (BitVec.ofNat 32 h.sc - BitVec.setWidth 32 0x007#12)) rfl
      (fun b => by
        rw [k_sub32 _ 1#5 1#5 _ (BitVec.ofNat 32 h.sc) (by
          rw [(hT2 b).regs]; simp; try (apply BitVec.eq_of_toNat_eq; simp; omega)) rfl rfl, (hT2 b).pc]; rfl)
      (fun T3 hT3 => ?_)
    refine stF hT3 hlt 0xb01c (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 0x01f#12 false) 0x100c020#64
      (fun _ => fsub32 (BitVec.setWidth 64 (BitVec.ofNat 32 h.sc - BitVec.setWidth 32 0x007#12)) 31#64) rfl
      (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub32]) (fun T4 hT4 => ?_)
    refine sBc hT4 hlt 0xb020 .LS 0x58#64 0x100c024#64 rfl
      (by rw [c_ls32_lo h.sc (by omega)]; rfl)
      (fun T5 hT5 => F24 T5 _ _ hT5 (fun b j a1 a3 => by simp [a1]))

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC8
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_U` for `QSX`

Declarations `avActv_of` of `AllocSlot_U`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub32 fsub64)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa hgOf si_len anl_vm ML sSt sBc AvB avb_of)
open Q812NF (actM mAct eB awc32_m1' awc32_neg k_x_b x_cbnz32F meta_al ws32 sw32)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv}

theorem avActv_ofX : AvActvX k env := by
  intro p s c X HW M m T A hm hhm hR hnz hF2 hT
  have hsc := c.sc48
  obtain ⟨w, hw⟩ := Q812CF4.bchoose hT
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hgr : ∀ b, GroupRep (M b) m := fun b => (A.body b).1.2.2.2.1 m hm
  obtain ⟨-, -, -, -, -, hli, hai, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    si_wf A.si m hm
  have hmsc : m.sc = p.sc := hd_sc A.si hsc hm hhm
  have hai32 : m.activeIdx < 32 := by omega
  have w2 : ∀ b, w b 2#5 = m.metaAddr := fun b => (hw b).2.1
  have hgw : ∀ b, GR (s b) (aB (s false).sp) p.sc p.req (w b) := fun b => (hw b).2.2
  have hRm := hR m hm (List.mem_of_mem_head? (hgOf_head hhm))
  -- ldr w0, [x2, #0x18]
  have hAv : ∀ b, (M b).read32 (m.metaAddr + 0x18#64) = m.availMask ∧
      (M b).canRead (m.metaAddr + 0x18#64) 4 = true := fun b => Q812C.u32_read (hgr b).2.2.2.1
  refine sLd (fun b => (hw b).1) hlt 0xaf2c .W32 .W32 0#5 (.Offset (.gpr 2#5) 0x18#64)
    (m.metaAddr + 0x18#64) (fun _ => 0#64) rfl (fun b => by simp [((hw b).1).regs, w2])
    (fun b => (hAv b).2) (fun b => by simp [(hAv b).1, hRm.1]) (fun T1 hT1 => ?_)
  -- cbnz w0 (not taken)
  refine stJ hT1 hlt 0xaf30 (.cbz .W32 true (.gpr 0#5) 0x41c#64) 0x100bf34#64 rfl
    (fun b => by rw [x_cbnz32F _ 0#5 _ (by rw [(hT1 b).regs]; simp) rfl, (hT1 b).pc]; rfl)
    (fun T2 hT2 => ?_)
  -- ldr x0, [x2, #0x10]
  have hG : ∀ b, (M b).read64 (m.metaAddr + 0x10#64) = m.groupAddr ∧
      (M b).canRead (m.metaAddr + 0x10#64) 8 = true := fun b => Q812C.u64_read (hgr b).2.2.1
  refine sLd hT2 hlt 0xaf34 .W64 .X64 0#5 (.Offset (.gpr 2#5) 0x10#64) (m.metaAddr + 0x10#64)
    (fun _ => m.groupAddr) rfl (fun b => by simp [(hT2 b).regs, w2]) (fun b => (hG b).2)
    (fun b => by simp [(hG b).1]) (fun T3 hT3 => ?_)
  -- mov w3, #2
  refine stR hT3 hlt 0xaf38 (.moveWide .W32 .MOVZ (.gpr 3#5) 0x0002#16 0) 0x100bf3c#64 3#5
    (fun _ => 2#64) rfl (fun b => by simp [(hT3 b).pc, execMoveWide]) (fun T4 hT4 => ?_)
  -- add x5, x2, #0x1c
  refine stR hT4 hlt 0xaf3c (.addSubImm .W64 .ADD (.gpr 5#5) (.gpr 2#5) 0x01c#12 false) 0x100bf40#64 5#5
    (fun _ => m.metaAddr + 0x1c#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT4 b).regs, (hT4 b).pc]; simp [w2]) (fun T5 hT5 => ?_)
  -- ldrb w0, [x0, #8]
  have hI : ∀ b, ((M b).read8 (m.groupAddr + 8#64)).toNat % 32 = m.activeIdx := fun b => by
    rw [ai_mod (hgr b).2.2.2.2.2.2.2.2.1]; omega
  have hIr : ∀ b, (M b).canRead (m.groupAddr + 8#64) 1 = true := fun b =>
    Q772.canRead_rw (Q812CF4.rwN1 (hgr b).2.2.2.2.2.2.2.1)
  refine sLd hT5 hlt 0xaf40 .W32 .B8 0#5 (.Offset (.gpr 0#5) 8#64) (m.groupAddr + 8#64)
    (fun b => BitVec.setWidth 64 ((M b).read8 (m.groupAddr + 8#64))) rfl
    (fun b => by simp [(hT5 b).regs]) (fun b => hIr b) (fun b => by simp) (fun T6 hT6 => ?_)
  -- ubfx x0, x0, #0, #5
  refine stR hT6 hlt 0xaf44 (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 0 4) 0x100bf48#64 0#5
    (fun _ => BitVec.ofNat 64 m.activeIdx) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT6 b).regs, (hT6 b).pc]; rw [Q812C.v1, hI b])
    (fun T7 hT7 => ?_)
  -- lsl w3, w3, w0
  have mi : m.activeIdx % 32 = m.activeIdx := Nat.mod_eq_of_lt hai32
  refine stR hT7 hlt 0xaf48 (.dataProc2 .W32 .LSLV (.gpr 3#5) (.gpr 3#5) (.gpr 0#5)) 0x100bf4c#64 3#5
    (fun _ => BitVec.setWidth 64 (2#32 <<< m.activeIdx)) rfl
    (fun b => by simp [(hT7 b).regs, (hT7 b).pc, mi]; done) (fun T8 hT8 => ?_)
  -- sub w0, w3, #1
  refine stR hT8 hlt 0xaf4c (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 3#5) 0x001#12 false) 0x100bf50#64 0#5
    (fun _ => BitVec.setWidth 64 (actM m.activeIdx)) rfl
    (fun b => by simp [(hT8 b).regs, (hT8 b).pc, awc32_m1']; done) (fun T9 hT9 => ?_)
  -- neg w3, w3
  refine stR hT9 hlt 0xaf50 (.addSubShift .W32 .SUB (.gpr 3#5) .xzr (.gpr 3#5) .LSL 0) 0x100bf54#64 3#5
    (fun _ => BitVec.setWidth 64 (0#32 - 2#32 <<< m.activeIdx)) rfl
    (fun b => by simp [(hT9 b).regs, (hT9 b).pc, awc32_neg]) (fun T10 hT10 => ?_)
  -- b 0x100bfe8
  refine stJ hT10 hlt 0xaf54 (.b 0x94#64) 0x100bfe8#64 rfl
    (fun b => by rw [k_x_b, (hT10 b).pc]; rfl) (fun T11 hT11 => ?_)
  -- ldr w1, [x2, #0x1c]
  have hFm : ∀ b, (M b).read32 (m.metaAddr + 0x1c#64) = m.freedMask ∧
      (M b).canRead (m.metaAddr + 0x1c#64) 4 = true := fun b => Q812C.u32_read (hgr b).2.2.2.2.1
  refine sLd hT11 hlt 0xafe8 .W32 .W32 1#5 (.Offset (.gpr 2#5) 0x1c#64) (m.metaAddr + 0x1c#64)
    (fun _ => BitVec.setWidth 64 m.freedMask) rfl (fun b => by simp [(hT11 b).regs, w2])
    (fun b => (hFm b).2) (fun b => by simp [(hFm b).1]) (fun T12 hT12 => ?_)
  -- and w4, w1, w3
  refine stR hT12 hlt 0xafec (.logicalShift .W32 .AND (.gpr 4#5) (.gpr 1#5) (.gpr 3#5) .LSL 0)
    0x100bff0#64 4#5 (fun _ => BitVec.setWidth 64 (m.freedMask &&& (0#32 - 2#32 <<< m.activeIdx))) rfl
    (fun b => by simp [(hT12 b).regs, (hT12 b).pc]) (fun T13 hT13 => ?_)
  -- the exclusive loop
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, lex, -, -⟩ := c.low
  have hT13' := fun b => Q812NF.SV.rebase (E' := eB (s b) (s false).exclFails) (hT13 b) rfl rfl rfl
    (by cases b <;> simp [lex])
  have rF : ∀ b, Q772.RwN (M b) (m.metaAddr + 0x1c#64) 4 := fun b i hi =>
    ((hgr b).2.2.2.2.1 i (by simp [leBytes32]; exact hi)).1
  refine actLoop6 (FR := m.freedMask) (X1 := m.freedMask &&& (0#32 - 2#32 <<< m.activeIdx))
    hlt (meta_al A.si hm) rF (fun b => (hFm b).1) (fun l' T14 hT14 => ?_) _ T13 _ hT13'
    (fun b => by simp) (fun b => by simp) (fun b => by simp) (fun b j _ => rfl)
  obtain ⟨u, hU⟩ := Q812CF4.bchoose hT14
  have hU1 := fun b => (hU b).1
  have u0 : ∀ b, u b 0#5 = BitVec.setWidth 64 (actM m.activeIdx) := fun b => by
    rw [(hU b).2.2 0#5 (by decide)]; simp
  have u1 : ∀ b, u b 1#5 = BitVec.setWidth 64 m.freedMask := fun b => by
    rw [(hU b).2.2 1#5 (by decide)]; simp
  have u2 : ∀ b, u b 2#5 = m.metaAddr := fun b => by
    rw [(hU b).2.2 2#5 (by decide)]; simp [w2]
  -- and w0, w0, w1
  refine stR hU1 hlt 0xb004 (.logicalShift .W32 .AND (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0)
    0x100c008#64 0#5 (fun _ => BitVec.setWidth 64 (actM m.activeIdx &&& m.freedMask)) rfl
    (fun b => by simp [(hU1 b).regs, (hU1 b).pc, u0 b, u1 b]) (fun T15 hT15 => ?_)
  -- str w0, [x2, #0x18]
  have rV1 : ∀ b, Q772.RwN ((M b).write32 (m.metaAddr + 0x1c#64)
      (m.freedMask &&& (0#32 - 2#32 <<< m.activeIdx))) (m.metaAddr + 0x18#64) 4 := fun b =>
    Q772.rwN_write32 _ _ (fun i hi => ((hgr b).2.2.2.1 i (by simp [leBytes32]; exact hi)).1)
  refine sSt hT15 hlt 0xb008 .W32 (.gpr 0#5) (.Offset (.gpr 2#5) 0x18#64) (m.metaAddr + 0x18#64)
    (fun _ => BitVec.setWidth 64 (actM m.activeIdx &&& m.freedMask)) rfl
    (fun b => by simp [(hT15 b).regs, u2 b]) rV1 (fun b => by simp [(hT15 b).regs])
    (fun b => by rw [ws32]; exact Q772.code_write32 _ (hU1 b).code (rV1 b))
    (fun T16 hT16 => ?_)
  -- cbz w0 (not taken)
  refine stJ hT16 hlt 0xb00c (.cbz .W32 false (.gpr 0#5) 0x340#64) 0x100c010#64 rfl
    (fun b => by
      rw [x_cbz32F32 _ 0#5 _ (actM m.activeIdx &&& m.freedMask) (by rw [(hT16 b).regs]; simp) hnz rfl,
        (hT16 b).pc]; rfl) (fun T17 hT17 => ?_)
  -- the activated state
  have A' := avS_acX c A hm hhm hR
  obtain ⟨gPos, hgp⟩ := List.getElem?_of_mem hm
  have hsep0 : MSep env X p.rs := (A.body false).2.1
  refine decTailX (E := fun b => eB (s b) l') c (fun b => ⟨rfl, rfl, rfl⟩) rfl A'
    (h := acG m.groupId m) (gPos := gPos)
    (by show (X.groups.map (acG m.groupId))[gPos]? = _; rw [List.getElem?_map, hgp]; rfl)
    (show (X.activeRings.getD p.sc []).head? = some m.groupId from hgOf_head hhm) hmsc
    (by show (if m.groupId = m.groupId then _ else _) ≠ _; rw [if_pos rfl]; exact hnz)
    (fun b => fr2_of (wM_ac (hgr b)) (fun a ha hk =>
      (hsep0.1 a (Or.inr (Or.inl (mkB_in A.si hm hk)))).2.2.1 (c.faOth b ha).1) (hF2 b))
    (fun b => (hT17 b).cast rfl rfl (by rw [ws32]; rfl) (fun _ => rfl))
    (fun b => ?_) (fun b => ?_) (fun b => ?_)
  · show _ = BitVec.setWidth 64 (if m.groupId = m.groupId then _ else _)
    rw [if_pos rfl]; simp
  · simp [u2 b]; rfl
  · refine gr_of (hgw b) (fun j hj => ?_)
    obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := lo_ne hj
    have h6 : j ≠ 6#5 := by rintro rfl; simp at hj
    simp [n0, (hU b).2.2 j h6, n1, n2, n3, n4, n5]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC9
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_Z` for `QSX`

Declarations `avExt_of` of `AllocSlot_Z`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
-/
open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd fsub32 fsub64)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa hgOf si_len anl_vm ML sSt sBc)
open Q812NF (actM k_add32n k_sub32n k_x_b zF8_toNat zF_dec)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv}

theorem avExt_ofX : AvExtX k env := by
  intro p s c X HW M m T A hm hhm hR hz hnx hF2 hT
  have hsc := c.sc48
  obtain ⟨w, hw⟩ := Q812CF4.bchoose hT
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by
    rw [c.sp b, c.aBn]; have := c.sp96; omega
  have hgr : ∀ b, GroupRep (M b) m := fun b => (A.body b).1.2.2.2.1 m hm
  obtain ⟨-, -, -, -, -, hli, hai, hfr, -, -, -, -, -, -, -, -, -, -, -, -, hfl, hfb, -, -⟩ :=
    si_wf A.si m hm
  have hmsc : m.sc = p.sc := hd_sc A.si hsc hm hhm
  have hsc' : m.sc < 48 := by rw [hmsc]; exact hsc
  have hRm := hR m hm (List.mem_of_mem_head? (hgOf_head hhm))
  have hal : m.activeIdx < m.lastIdx := by
    rcases Nat.lt_or_ge m.activeIdx m.lastIdx with h | h
    · exact h
    · exfalso; apply hRm.2
      have e : m.activeIdx = m.lastIdx := by omega
      rw [← hz, e, act_full hli hfl]
  have hsc0 : 0 < m.sc := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, i28⟩ := A.si
    rcases Nat.eq_zero_or_pos m.sc with h | h
    · have := i28.2.1 m hm h; omega
    · exact h
  have hu := Q812C.units_le m.sc hsc'
  have w2 : ∀ b, w b 2#5 = m.metaAddr := fun b => (hw b).2.1
  have w3 : ∀ b, w b 3#5 = BitVec.ofNat 64 m.activeIdx := fun b => (hw b).2.2.1
  have w4 : ∀ b, w b 4#5 = m.metaAddr := fun b => (hw b).2.2.2.1
  have w5 : ∀ b, w b 5#5 = m.groupAddr := fun b => (hw b).2.2.2.2.1
  have hgw : ∀ b, GR (s b) (aB (s false).sp) p.sc p.req (w b) := fun b => (hw b).2.2.2.2.2
  have h16 := (zF_dec hli (by omega) hfr).2
  -- ldrh w1, [x4, #0x20]
  have hF16 : ∀ b, (M b).read16 (m.metaAddr + 0x20#64) = Q812C.zF16 m ∧
      (M b).canRead (m.metaAddr + 0x20#64) 2 = true := fun b =>
    ⟨(Q812C.u64_low (hgr b).2.2.2.2.2.1).1, (Q812C.u64_low (hgr b).2.2.2.2.2.1).2.1⟩
  refine sLd (fun b => (hw b).1) hlt 0xaf74 .W32 .H16 1#5 (.Offset (.gpr 4#5) 0x20#64)
    (m.metaAddr + 0x20#64) (fun _ => BitVec.setWidth 64 (Q812C.zF16 m)) rfl
    (fun b => by simp [((hw b).1).regs, w4]) (fun b => (hF16 b).2) (fun b => by simp [(hF16 b).1])
    (fun T1 hT1 => ?_)
  -- nop
  refine stJ hT1 hlt 0xaf78 .nop 0x100bf7c#64 rfl (fun b => by rw [x_nop, (hT1 b).pc]; rfl)
    (fun T2 hT2 => ?_)
  -- adr x0, size_classes
  refine stR hT2 hlt 0xaf7c (.adr false (.gpr 0#5) 0xffffffffffff455c#64) 0x100bf80#64 0#5
    (fun _ => 0x10004d8#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT2 b).pc]; rfl)
    (fun T3 hT3 => ?_)
  -- add w3, w3, #2
  refine stR hT3 hlt 0xaf80 (.addSubImm .W32 .ADD (.gpr 3#5) (.gpr 3#5) 0x002#12 false) 0x100bf84#64
    3#5 (fun _ => BitVec.ofNat 64 (m.activeIdx + 2)) rfl
    (fun b => by
      rw [k_add32n _ 3#5 3#5 _ m.activeIdx 2 (by rw [(hT3 b).regs]; simp [w3]) (by omega) rfl rfl rfl,
        (hT3 b).pc]; rfl) (fun T4 hT4 => ?_)
  -- ubfx x1, x1, #6, #6
  refine stR hT4 hlt 0xaf84 (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 1#5) 6 11) 0x100bf88#64 1#5
    (fun _ => BitVec.ofNat 64 m.sc) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT4 b).regs, (hT4 b).pc]; rw [Q812C.v_sc]
      rw [show (Q812C.zF16 m).toNat / 64 % 64 = m.sc from h16])
    (fun T5 hT5 => ?_)
  -- ldrh w6, [x0, x1, lsl #1]
  have htr := fun b => Q812C.table_read (Q812C.roData_of_loaded (AvS.ld c A.toAvS b)) hsc'
  refine sLd hT5 hlt 0xaf88 .W32 .H16 6#5 (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * m.sc))
    (fun _ => BitVec.setWidth 64 (BitVec.ofNat 16 (sizeClassUnits m.sc))) rfl
    (fun b => by
      simp [(hT5 b).regs]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (htr b).2)
    (fun b => by simp [(htr b).1]) (fun T6 hT6 => ?_)
  -- lsl w6, w6, #4
  refine stR hT6 hlt 0xaf8c (.bitfield .W32 .UBFM (.gpr 6#5) (.gpr 6#5) 28 27) 0x100bf90#64 6#5
    (fun _ => BitVec.ofNat 64 (sizeClassUnits m.sc * 16)) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT6 b).regs, (hT6 b).pc]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun T7 hT7 => ?_)
  -- mul w0, w3, w6
  have hsz : sizeClassUnits m.sc * 16 < 2 ^ 18 := by omega
  have hmul : (m.activeIdx + 2) * (sizeClassUnits m.sc * 16) ≤ 34 * 2 ^ 18 :=
    Nat.mul_le_mul (by omega) (by omega)
  refine stR hT7 hlt 0xaf90 (.dataProc3 .W32 .MADD (.gpr 0#5) (.gpr 3#5) (.gpr 6#5) .xzr) 0x100bf94#64 0#5
    (fun _ => BitVec.ofNat 64 ((m.activeIdx + 2) * (sizeClassUnits m.sc * 16))) rfl
    (fun b => by
      rw [Q812Re.t_madd32 _ 0#5 3#5 6#5 (BitVec.ofNat 32 (m.activeIdx + 2))
        (BitVec.ofNat 32 (sizeClassUnits m.sc * 16))
        (by rw [(hT7 b).regs]; simp; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [(hT7 b).regs]; simp; apply BitVec.eq_of_toNat_eq; simp; omega) rfl rfl rfl, (hT7 b).pc]
      congr 2; apply BitVec.eq_of_toNat_eq; simp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact (Nat.mod_eq_of_lt (by omega)).symm) (fun T8 hT8 => ?_)
  -- add w1, w0, #0x10
  refine stR hT8 hlt 0xaf94 (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 0#5) 0x010#12 false) 0x100bf98#64
    1#5 (fun _ => BitVec.ofNat 64 ((m.activeIdx + 2) * (sizeClassUnits m.sc * 16) + 16)) rfl
    (fun b => by
      rw [k_add32n _ 1#5 0#5 _ ((m.activeIdx + 2) * (sizeClassUnits m.sc * 16)) 16 (by rw [(hT8 b).regs]; simp) (by omega) rfl rfl rfl,
        (hT8 b).pc]; rfl) (fun T9 hT9 => ?_)
  -- b 0x100bfa4
  refine stJ hT9 hlt 0xaf98 (.b 0xc#64) 0x100bfa4#64 rfl
    (fun b => by rw [k_x_b, (hT9 b).pc]; rfl) (fun T10 hT10 => ?_)
  -- the span loop
  refine spanLoop (E := s) hlt (size := sizeClassUnits m.sc * 16)
    (cF := lpGo (sizeClassUnits m.sc * 16) 200 (m.activeIdx + 2)) hsz (fun T11 hT11 => ?_) 200
    (m.activeIdx + 2) T10 _ (lp_dn m.sc hsc' hsc0 _ (by omega)) rfl (by omega) hT10
    (fun b => by simp; congr 1; omega) (fun b => by simp) (fun b => by simp) (fun b j _ _ _ _ => rfl)
  obtain ⟨u, hU⟩ := Q812CF4.bchoose hT11
  have hU1 := fun b => (hU b).1
  have hcF1 := lpGo_ge (sizeClassUnits m.sc * 16) 200 (m.activeIdx + 2)
  have hcF2 := lpGo_le (sizeClassUnits m.sc * 16) 200 (m.activeIdx + 2)
  generalize hcF : lpGo (sizeClassUnits m.sc * 16) 200 (m.activeIdx + 2) = cF at hcF1 hcF2 hU
  have u3 : ∀ b, u b 3#5 = BitVec.ofNat 64 cF := fun b => (hU b).2.1
  have u4 : ∀ b, u b 4#5 = m.metaAddr := fun b => by
    rw [(hU b).2.2 4#5 (by decide) (by decide) (by decide) (by decide)]; simp [w4]
  have u5 : ∀ b, u b 5#5 = m.groupAddr := fun b => by
    rw [(hU b).2.2 5#5 (by decide) (by decide) (by decide) (by decide)]; simp [w5]
  have ug : ∀ b (j : BitVec 5), 19 ≤ j.toNat → u b j = w b j := fun b j hj => by
    obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := lo_ne hj
    rw [(hU b).2.2 j n0 n1 n2 n3]
    have h6 : j ≠ 6#5 := by rintro rfl; simp at hj
    simp [n0, n1, n2, n3, n4, n5, h6]
  -- ldrb w0, [x4, #0x20]
  have h8v := zF8_toNat hli (by omega) hfr
  have hF : ∀ b, (M b).read8 (m.metaAddr + 32#64) = (Q812C.zF m).extractLsb' 0 8 ∧
      (M b).canRead (m.metaAddr + 32#64) 1 = true := fun b =>
    (Q812C.u64_low (hgr b).2.2.2.2.2.1).2.2
  refine sLd hU1 hlt 0xafb8 .W32 .B8 0#5 (.Offset (.gpr 4#5) 0x20#64)
    (m.metaAddr + 32#64) (fun _ => BitVec.setWidth 64 ((Q812C.zF m).extractLsb' 0 8)) rfl
    (fun b => by simp [(hU1 b).regs, u4]) (fun b => (hF b).2)
    (fun b => by simp [(hF b).1]) (fun T12 hT12 => ?_)
  -- mov x2, x4
  refine stR hT12 hlt 0xafbc (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 4#5) .LSL 0) 0x100bfc0#64
    2#5 (fun _ => m.metaAddr) rfl
    (fun b => by rw [Q812W2.x_movx _ 2#5 4#5 rfl rfl, (hT12 b).regs, (hT12 b).pc]; simp [u4])
    (fun T13 hT13 => ?_)
  -- ldrb w1, [x5, #8]
  have hsep0 : MSep env X p.rs := (A.body false).2.1
  have habs0 : MAbs X p.L := (A.body false).2.2.1
  have hR8 := hdr_reg hsep0 A.si hm
  have hpub : ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem (m.groupAddr + 8#64) := by
    have hnl := (frame_noLive A.si hsep0 habs0 hm (y := 8) (hdr_toNat A.si hm).2
      (nix_lt12 (by omega))).1
    intro h
    simp only [mSecOut, Arm64Ct.Secrets.afterCall] at h
    rcases h with hs | hb
    · rcases (c.sec false).1 _ hs with hl | ho
      · exact hnl hl
      · exact hR8.2.2.1 ho
    · exact hR8.2.2.1 ((c.sec false).2.2 _ hb)
  have hbyte : ∀ b, (M b).read8 (m.groupAddr + 8#64) = (M false).read8 (m.groupAddr + 8#64) := by
    intro b; cases b
    · rfl
    · exact (A.low _ hpub).symm
  have hrw8 : ∀ b, IsRw (M b) (m.groupAddr + 8#64) := fun b => (hgr b).2.2.2.2.2.2.2.1
  refine sLd hT13 hlt 0xafc0 .W32 .B8 1#5 (.Offset (.gpr 5#5) 8#64) (m.groupAddr + 8#64)
    (fun _ => BitVec.setWidth 64 ((M false).read8 (m.groupAddr + 8#64))) rfl
    (fun b => by simp [(hT13 b).regs, u5]) (fun b => Q772.canRead_rw (Q812CF4.rwN1 (hrw8 b)))
    (fun b => by simp [hbyte b]) (fun T14 hT14 => ?_)
  -- and w0, w0, #0x1f
  refine stR hT14 hlt 0xafc4 (.logicalImm .W32 .AND (.gpr 0#5) (.gpr 0#5) 0x0000001f0000001f#64)
    0x100bfc8#64 0#5 (fun _ => BitVec.ofNat 64 m.lastIdx) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT14 b).regs, (hT14 b).pc]
      rw [Q812C.v1, h8v]; congr 2; omega)
    (fun T15 hT15 => ?_)
  -- add w0, w0, #1
  refine stR hT15 hlt 0xafc8 (.addSubImm .W32 .ADD (.gpr 0#5) (.gpr 0#5) 0x001#12 false) 0x100bfcc#64
    0#5 (fun _ => BitVec.ofNat 64 (m.lastIdx + 1)) rfl
    (fun b => by
      rw [k_add32n _ 0#5 0#5 _ m.lastIdx 1 (by rw [(hT15 b).regs]; simp) (by omega) rfl rfl rfl,
        (hT15 b).pc]; rfl) (fun T16 hT16 => ?_)
  -- cmp w0, w3
  refine stF hT16 hlt 0xafcc (.addSubShift .W32 .SUBS .xzr (.gpr 0#5) (.gpr 3#5) .LSL 0) 0x100bfd0#64
    (fun _ => fsub32 (BitVec.ofNat 64 (m.lastIdx + 1)) (BitVec.ofNat 64 cF)) rfl
    (fun b => by simp [(hT16 b).regs, (hT16 b).pc, fsub32, u3 b]) (fun T17 hT17 => ?_)
  -- csel w0, w0, w3, le
  have hle : ConditionHolds .LE (fsub32 (BitVec.ofNat 64 (m.lastIdx + 1)) (BitVec.ofNat 64 cF)) =
      decide (m.lastIdx + 1 ≤ cF) := by
    rw [Q812C.c_le32 _ _ (by simp; omega) (by simp; omega)]; simp; omega
  refine stR hT17 hlt 0xafd0 (.condSelect .W32 .CSEL (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .LE) 0x100bfd4#64
    0#5 (fun _ => BitVec.ofNat 64 (min (m.lastIdx + 1) cF)) rfl
    (fun b => by
      rw [Q812CI.t_csel32 _ 0#5 0#5 3#5 .LE (BitVec.ofNat 32 (m.lastIdx + 1)) (BitVec.ofNat 32 cF)
        (by rw [(hT17 b).regs]; simp; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [(hT17 b).regs]; simp [u3 b]; apply BitVec.eq_of_toNat_eq; simp; omega) rfl rfl rfl,
        (hT17 b).pc]
      have hc : ConditionHolds .LE (T17 b).pstate = decide (m.lastIdx + 1 ≤ cF) := by
        rw [(hT17 b).fl _ rfl, hle]
      rw [hc]
      by_cases h : m.lastIdx + 1 ≤ cF
      · simp only [h, decide_true, if_true]; congr 2
        rw [Nat.min_eq_left h]; apply BitVec.eq_of_toNat_eq; simp; omega
      · simp only [h, decide_false, if_false]; congr 2
        rw [Nat.min_eq_right (by omega : cF ≤ m.lastIdx + 1)]; apply BitVec.eq_of_toNat_eq; simp; omega)
    (fun T18 hT18 => ?_)
  -- sub w0, w0, #1
  refine stR hT18 hlt 0xafd4 (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false) 0x100bfd8#64
    0#5 (fun _ => BitVec.ofNat 64 (min (m.lastIdx + 1) cF - 1)) rfl
    (fun b => by
      rw [k_sub32n _ 0#5 0#5 _ (min (m.lastIdx + 1) cF) 1 (by rw [(hT18 b).regs]; simp) (by omega)
        (by omega) rfl rfl rfl, (hT18 b).pc]; rfl) (fun T19 hT19 => ?_)
  generalize hai' : min (m.lastIdx + 1) cF - 1 = ai' at hT19
  have hai1 : m.activeIdx < ai' := by omega
  have hai2 : ai' ≤ m.lastIdx := by omega
  -- bfxil w1, w0, #0, #5
  refine stR hT19 hlt 0xafd8 (.bitfield .W32 .BFM (.gpr 1#5) (.gpr 0#5) 0 4) 0x100bfdc#64
    1#5 (fun _ => (BitVec.setWidth 64 ((M false).read8 (m.groupAddr + 8#64)) &&& 4294967264#64) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 ai') &&& 31#64)) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT19 b).regs, (hT19 b).pc])
    (fun T20 hT20 => ?_)
  -- strb w1, [x5, #8]
  refine sSt hT20 hlt 0xafdc .B8 (.gpr 1#5) (.Offset (.gpr 5#5) 8#64) (m.groupAddr + 8#64)
    (fun _ => (BitVec.setWidth 64 ((M false).read8 (m.groupAddr + 8#64)) &&& 4294967264#64) |||
      (BitVec.setWidth 64 (BitVec.ofNat 32 ai') &&& 31#64)) rfl
    (fun b => by simp [(hT20 b).regs, u5]) (fun b => Q812CF4.rwN1 (hrw8 b))
    (fun b => by simp [(hT20 b).regs])
    (fun b => Q772.code_write8 _ (hT20 b).code (hrw8 b))
    (fun T21 hT21 => ?_)
  -- b 0x100bf2c
  refine stJ hT21 hlt 0xafe0 (.b 0xffffffffffffff4c#64) 0x100bf2c#64 rfl
    (fun b => by rw [k_x_b, (hT21 b).pc]; rfl) (fun T22 hT22 => ?_)
  have hV := bf_low2 ((M false).read8 (m.groupAddr + 8#64)) ai' (by omega)
  have A' := avS_exX c A hm hai1 hai2 hV
  have hnz : actM (exG m.groupId ai' m).activeIdx &&& (exG m.groupId ai' m).freedMask ≠ 0#32 := by
    show actM (if m.groupId = m.groupId then ai' else m.activeIdx) &&& m.freedMask ≠ 0#32
    rw [if_pos rfl]
    intro h0
    have := congrArg (fun x => x.getLsbD (m.activeIdx + 1)) h0
    simp only [BitVec.getLsbD_and, Q812NF.actM_bit (show ai' < 32 by omega),
      hfb (m.activeIdx + 1) (by omega) (by omega), BitVec.getLsbD_zero] at this
    simp at this; omega
  refine avActv_ofX p s c _ _ _ (exG m.groupId ai' m) T22 A' (ex_mem hm)
    (hgOf_ex X m.groupId ai' p.sc hhm) (ringEx_ex hR _ _) hnz
    (fun b => fr2_of (Q772.Wrote.w8 _ rfl (hrw8 b))
      (fun a ha e => hR8.2.2.1 (e ▸ (c.faOth b ha).1)) (hF2 b))
    (fun b => ⟨_, ((hT22 b).weak).cast rfl rfl (by simp only [Mem.writeSized]) (fun _ => rfl), ?_, ?_⟩)
  · simp [u4 b]; rfl
  · refine gr_of (hgw b) (fun j hj => ?_)
    obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := lo_ne hj
    simp [n0, n1, n2, ug b j hj]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC10
/-!
# q812 `alloc_slot` (Brief T, integration): copy of `AllocSlot_DQ5` for `QSX`

Declarations `avDeqN_of` of `AllocSlot_DQ5`, renamed with suffix `X`: stop `QSX`, `try_avail` states `AvSX`
(`AvS` with `ExtS`), `GrpContX`. Generated by tools/ic/gen_avk.py; proofs are the originals'.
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
open Q812NF (cR cA cPv cN QD JCR mDq mD1 MS kw64 mne len8 off8 img_ne act_img' ringNext_get
  ringPrev_get)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {env : HeapEnv}

theorem avDeqN_ofX (hA : AvAtX k env) : AvDeqNX k env := by
  intro p s c g hg hhg hMT hAV hFM hnm hG T hT
  have hsc := c.sc48
  have hgsc : g.sc = p.sc := hd_sc c.si hsc hg hhg
  have hhead := hgOf_head hhg
  obtain ⟨l, hR⟩ : ∃ l, p.st.activeRings.getD p.sc [] = g.groupId :: l := by
    cases e : p.st.activeRings.getD p.sc [] with
    | nil => rw [e] at hhead; simp at hhead
    | cons a l => rw [e] at hhead; simp at hhead; exact ⟨l, by rw [hhead]⟩
  have hl : p.sc < p.st.activeRings.length := by rw [si_len c.si]; exact hsc
  have hgd : p.st.activeRings[p.sc]'hl = g.groupId :: l := by
    rw [← hR]; simp [List.getD_eq_getElem?_getD, hl]
  obtain ⟨d1, d2, d3, d4⟩ := Q812NF.si_ring c.si p.sc hl
  have hids := si_ids c.si
  have hcR : Q812NF.cR p.st g = g.groupId :: l := by
    show p.st.activeRings.getD g.sc [] = _; rw [hgsc, hR]
  -- the second member `c'`, the new head
  obtain ⟨c', l', rfl⟩ : ∃ c' l', l = c' :: l' := by
    cases l with
    | nil =>
      exfalso
      have := (d4 0 (by rw [hgd]; simp) g hg (by simp [hgd])).2
      rw [hgd] at this
      apply hnm
      rw [this]
      simp [ringNext, Q812NF.fmeta_mem hids hg]
    | cons c' l' => exact ⟨c', l', rfl⟩
  have hri : 0 < (Q812NF.cR p.st g).length := by rw [hcR]; simp
  have C : DI p.st g 0 := ⟨c.si, hg, by rw [hgsc]; exact hsc, hri,
    (List.getElem_of_eq hcR hri).trans (by simp), by rw [hcR]; simp⟩
  obtain ⟨m, hm, hmid, -⟩ := d2 c' (by rw [hgd]; simp)
  have hmN : m.metaAddr = cN p.st g 0 := by
    rw [show cN p.st g 0 = ringNext (cA p.st g) 0 from rfl]
    simp only [cA, hcR, ringNext, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, if_false,
      List.length_cons]
    rw [Nat.mod_eq_of_lt (by omega)]
    show m.metaAddr = Q812Rq.fmeta p.st c'
    rw [← hmid, Q812NF.fmeta_mem hids hm]
  obtain ⟨⟨xP, hxP, ePv⟩, -⟩ := C.nbr
  have hPv : g.prevMeta = cPv p.st g 0 := C.links.1
  have hNx : g.nextMeta = cN p.st g 0 := C.links.2
  obtain ⟨hMP, hMN⟩ := C.ne_nb
  -- frame facts
  have hFW : ∀ b c', c' < 0x60 → IsRw (s b).mem (aB (s false).sp + BitVec.ofNat 64 c') :=
    fun b c' hc' => c.faRw b ⟨c', hc', rfl⟩
  have W2 : ∀ b, Q772.Wrote (FA (aB (s false).sp)) (s b).mem (aM2 (s b) (aB (s false).sp)) :=
    fun b => aM2_wrote (hFW b)
  have M2 := mxA c W2
  have hFAo : ∀ b a, FA (aB (s false).sp) a → env.others a ∧ ¬ InImage a := fun b a h => c.faOth b h
  have hal := c.al false
  have h96 := c.sp96
  have hBn := c.aBn
  have hlt : ∀ b, (aB (s false).sp).toNat < (s b).sp.toNat := fun b => by rw [c.sp b]; omega
  have hHF : ∀ b, HeapFrame env p.L (s b) { s b with mem := aM2 (s b) (aB (s false).sp) } := fun b =>
    ⟨fun a => ⟨(W2 b).perm a, (W2 b).vm a⟩,
      fun a hl ho _ => (W2 b).rd a (fun hf => ho (hFAo b a hf).1), rfl, rfl, rfl, rfl⟩
  have hB2 : ∀ b, MBody env p.L p.st p.rs p.fl { s b with mem := aM2 (s b) (aB (s false).sp) } :=
    fun b => mbody_frame c.si (c.mb b) (hHF b)
  have hsep : MSep env p.st p.rs := (hB2 false).2.1
  have hgr : ∀ x ∈ p.st.groups, ∀ b, GroupRep (aM2 (s b) (aB (s false).sp)) x :=
    fun x hx b => (hB2 b).1.2.2.2.1 x hx
  have hni : ∀ x ∈ p.st.groups, ∀ y, y < 40 → ¬ InImage (x.metaAddr + BitVec.ofNat 64 y) :=
    fun x hx y hy => (hsep.1 _ (Or.inr (Or.inl (Q812Rq.metaIn c.si hx hy)))).2.2.2
  have hMs : MS g.metaAddr := Q812CF.metaForm c.si hg
  have hPs : MS (cPv p.st g 0) := by rw [← ePv]; exact Q812CF.metaForm c.si hxP
  have hNs : MS (cN p.st g 0) := by rw [← hmN]; exact Q812CF.metaForm c.si hm
  have hAa : Q812NF.activeA g.sc = mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * p.sc) := by
    show _ + _ = _; rw [hgsc]
  have hAh : ∀ b, U64At (aM2 (s b) (aB (s false).sp)) (Q812NF.activeA g.sc) g.metaAddr := fun b => by
    rw [hAa]; have := M2.ah b p.sc hsc; rw [hMT] at this; exact this
  have J : ∀ b, JCR (aM2 (s b) (aB (s false).sp)) g.metaAddr (cPv p.st g 0) (cN p.st g 0) g.metaAddr g.sc :=
    fun b => {
      hM := hMs, hPv := hPs, hN := hNs, hMP := hMP, hMN := hMN, hsc := by rw [hgsc]; exact hsc
      rP8 := by rw [← ePv]; exact Q812C.rwN_of (hgr xP hxP b).2.1 8 (by simp [leBytes64])
      rN := by rw [← hmN]; exact Q812C.rwN_of (hgr m hm b).1 8 (by simp [leBytes64])
      r0 := Q812C.rwN_of (hgr g hg b).1 8 (by simp [leBytes64])
      r8 := Q812C.rwN_of (hgr g hg b).2.1 8 (by simp [leBytes64])
      rA := fun _ => Q812C.rwN_of (hAh b) 8 (by simp [leBytes64])
      r18 := fun _ => by
        rw [← hmN]; exact fun i hi => ((hgr m hm b).2.2.2.1 i (by simp [leBytes32]; exact hi)).1
      r1c := fun _ => by
        rw [← hmN]; exact fun i hi => ((hgr m hm b).2.2.2.2.1 i (by simp [leBytes32]; exact hi)).1
      ni := fun S hS y hy => by
        rcases hS with rfl | rfl | rfl
        · exact hni g hg y hy
        · rw [← ePv]; exact hni xP hxP y hy
        · rw [← hmN]; exact hni m hm y hy }
  -- the words read on the way
  have hm0 : ∀ b, U64At (aM2 (s b) (aB (s false).sp)) g.metaAddr (cPv p.st g 0) := fun b => by
    rw [← hPv]; exact (hgr g hg b).1
  have hm8 : ∀ b, U64At (aM2 (s b) (aB (s false).sp)) (g.metaAddr + 8#64) (cN p.st g 0) := fun b => by
    rw [← hNx]; exact (hgr g hg b).2.1
  have hm0' : ∀ b, U64At ((aM2 (s b) (aB (s false).sp)).write64 (cPv p.st g 0 + 8#64) (cN p.st g 0))
      g.metaAddr (cPv p.st g 0) := fun b =>
    kw64 (J b).rP8 _ (fun i hi j hj => by
      rw [off8]; exact mne hMs hPs (o1 := i) (by have := len8 hi; omega) (by omega) (Or.inl hMP)) (hm0 b)
  have hm8' : ∀ b, U64At ((aM2 (s b) (aB (s false).sp)).write64 (cPv p.st g 0 + 8#64) (cN p.st g 0))
      (g.metaAddr + 8#64) (cN p.st g 0) := fun b =>
    kw64 (J b).rP8 _ (fun i hi j hj => by
      rw [off8, off8]; exact mne hMs hPs (by have := len8 hi; omega) (by omega) (Or.inl hMP)) (hm8 b)
  have rN1 : ∀ b, Q772.RwN ((aM2 (s b) (aB (s false).sp)).write64 (cPv p.st g 0 + 8#64) (cN p.st g 0))
      (cN p.st g 0) 8 := fun b => Q772.rwN_write64 _ _ (J b).rN
  have hm8'' : ∀ b, U64At (mD1 (aM2 (s b) (aB (s false).sp)) (cPv p.st g 0) (cN p.st g 0))
      (g.metaAddr + 8#64) (cN p.st g 0) := fun b =>
    kw64 (rN1 b) _ (fun i hi j hj => by
      rw [off8]
      have := mne hMs hNs (o1 := 8 + i) (o2 := 0 + j) (by have := len8 hi; omega) (by omega) (Or.inl hMN)
      simpa using this) (hm8' b)
  have hAh2 : ∀ b, U64At (mD1 (aM2 (s b) (aB (s false).sp)) (cPv p.st g 0) (cN p.st g 0))
      (Q812NF.activeA g.sc) g.metaAddr := fun b => by
    have hc : ∀ j, j < 8 → InImage (Q812NF.activeA g.sc + BitVec.ofNat 64 j) :=
      act_img' (by rw [hgsc]; exact hsc)
    have h1 := kw64 (J b).rP8 (cN p.st g 0) (fun i hi j hj e => by
      rw [off8] at e; exact hni xP hxP (8 + j) (by omega) (by rw [ePv, ← e]; exact hc i (len8 hi))) (hAh b)
    exact kw64 (rN1 b) _ (fun i hi j hj e => by
      exact hni m hm j (by omega) (by rw [hmN, ← e]; exact hc i (len8 hi))) h1
  have rA2 : ∀ b, Q772.RwN (mD1 (aM2 (s b) (aB (s false).sp)) (cPv p.st g 0) (cN p.st g 0))
      (Q812NF.activeA g.sc) 8 := fun b =>
    Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ ((J b).rA rfl))
  have eA : ∀ x : BitVec 64, x = BitVec.ofNat 64 (p.sc + 10) →
      0x1011218#64 + (x <<< 3) = Q812NF.activeA g.sc := by
    rintro x rfl
    rw [hAa]
    simp [mallocCtxAddr]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  -- cmp x2, x0; b.eq (not taken)
  refine stF hT hlt 0xae74 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 0#5) .LSL 0)
    0x100be78#64 (fun _ => fsub64 g.metaAddr g.nextMeta) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub64, avR, aR]) (fun T1 hT1 => ?_)
  refine sBc hT1 hlt 0xae78 .EQ 0x44#64 0x100be7c#64 rfl
    (by rw [Q812C.c_eq64]; simp [Ne.symm hnm]) (fun T2 hT2 => ?_)
  -- ldr x4, [x2]
  have hr0 := fun b => Q812C.u64_read (hm0 b)
  refine sLd hT2 hlt 0xae7c .W64 .X64 4#5 (.Offset (.gpr 2#5) 0#64) g.metaAddr
    (fun _ => cPv p.st g 0) rfl (fun b => by simp [(hT2 b).regs, avR, aR]) (fun b => (hr0 b).2)
    (fun b => by simp [(hr0 b).1]) (fun T3 hT3 => ?_)
  -- str x0, [x4, #8]
  refine sSt hT3 hlt 0xae80 .X64 (.gpr 0#5) (.Offset (.gpr 4#5) 8#64) (cPv p.st g 0 + 8#64)
    (fun _ => cN p.st g 0) rfl (fun b => by simp [(hT3 b).regs])
    (fun b => (J b).rP8) (fun b => by simp [(hT3 b).regs, avR, hNx])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64 _ (hT3 b).code ((J b).rP8))
    (fun T4 hT4 => ?_)
  have hT4' : ∀ b, SV (s b) (T4 b) 0x100be84#64 (aB (s false).sp)
      ((aM2 (s b) (aB (s false).sp)).write64 (cPv p.st g 0 + 8#64) (cN p.st g 0))
      (upd (avR (s b) (aB (s false).sp) p.sc p.req g.metaAddr g.freedMask g.nextMeta) 4#5
        (cPv p.st g 0)) none (s b).os := fun b =>
    ((hT4 b).weak).cast (by decide) rfl (by simp only [Mem.writeSized]) (fun _ => rfl)
  clear hT4
  -- ldp x4, x0, [x2]
  refine sLdpR hT4' hlt 0xae84 4#5 0#5 2#5 0#64 g.metaAddr 0x100be88#64 (cPv p.st g 0) (cN p.st g 0)
    rfl rfl (fun b => by simp [(hT4' b).regs, avR, aR])
    (fun b => Q812C.rwN_of (hm0' b) 8 (by simp [leBytes64]))
    (fun b => Q812C.rwN_of (hm8' b) 8 (by simp [leBytes64]))
    (fun b => (Q812C.u64_read (hm0' b)).1) (fun b => (Q812C.u64_read (hm8' b)).1) (fun T5 hT5 => ?_)
  -- str x4, [x0]
  refine sSt hT5 hlt 0xae88 .X64 (.gpr 4#5) (.Offset (.gpr 0#5) 0#64) (cN p.st g 0)
    (fun _ => cPv p.st g 0) rfl (fun b => by simp [(hT5 b).regs])
    rN1 (fun b => by simp [(hT5 b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64 _ (hT5 b).code (rN1 b))
    (fun T6 hT6 => ?_)
  have hT6' : ∀ b, SV (s b) (T6 b) 0x100be8c#64 (aB (s false).sp)
      (mD1 (aM2 (s b) (aB (s false).sp)) (cPv p.st g 0) (cN p.st g 0))
      (upd (upd (upd (avR (s b) (aB (s false).sp) p.sc p.req g.metaAddr g.freedMask g.nextMeta) 4#5
        (cPv p.st g 0)) 4#5 (cPv p.st g 0)) 0#5 (cN p.st g 0)) none (s b).os :=
    fun b => (hT6 b).cast rfl rfl (by simp only [Mem.writeSized]; rfl) (fun _ => rfl)
  clear hT6 hT5
  -- ldr x0, [x3, x1, lsl #3]; cmp x2, x0; b.eq (taken)
  have hra := fun b => Q812C.u64_read (hAh2 b)
  refine sLd hT6' hlt 0xae8c .W64 .X64 0#5 (.RegOffset (.gpr 3#5) (.gpr 1#5) .UXTX 3)
    (Q812NF.activeA g.sc) (fun _ => g.metaAddr) rfl
    (fun b => by simp [(hT6' b).regs, avR, aR]; exact eA _ rfl)
    (fun b => (hra b).2) (fun b => by simp [(hra b).1]) (fun T7 hT7 => ?_)
  refine stF hT7 hlt 0xae90 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 0#5) .LSL 0)
    0x100be94#64 (fun _ => fsub64 g.metaAddr g.metaAddr) rfl
    (fun b => by simp [(hT7 b).regs, (hT7 b).pc, fsub64, avR, aR]) (fun T8 hT8 => ?_)
  refine sBc hT8 hlt 0xae94 .EQ 0x1c#64 0x100beb0#64 rfl
    (by rw [Q812C.c_eq64]; simp) (fun T9 hT9 => ?_)
  -- ldr x0, [x2, #8]; str x0, [x3, x1, lsl #3]; b
  have hr8 := fun b => Q812C.u64_read (hm8'' b)
  refine sLd hT9 hlt 0xaeb0 .W64 .X64 0#5 (.Offset (.gpr 2#5) 8#64) (g.metaAddr + 8#64)
    (fun _ => cN p.st g 0) rfl (fun b => by simp [(hT9 b).regs, avR, aR]) (fun b => (hr8 b).2)
    (fun b => by simp [(hr8 b).1]) (fun T10 hT10 => ?_)
  refine sSt hT10 hlt 0xaeb4 .X64 (.gpr 0#5) (.RegOffset (.gpr 3#5) (.gpr 1#5) .UXTX 3)
    (Q812NF.activeA g.sc) (fun _ => cN p.st g 0) rfl
    (fun b => by simp [(hT10 b).regs, avR, aR]; exact eA _ rfl) rA2
    (fun b => by simp [(hT10 b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64 _ (hT10 b).code (rA2 b))
    (fun T11 hT11 => ?_)
  refine stJ hT11 hlt 0xaeb8 (.b 0xffffffffffffffe0#64) 0x100be98#64 rfl
    (fun b => by simp [(hT11 b).pc]) (fun T12 hT12 => ?_)
  clear hT11 hT10 hT9 hT8 hT7 hT6'
  -- add x0, x22, #0x218; add x1, x23, #0xa
  refine stR hT12 hlt 0xae98 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5) 0x218#12 false)
    0x100be9c#64 0 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT12 b).regs, (hT12 b).pc]; simp [avR, aR])
    (fun T13 hT13 => ?_)
  clear hT12
  refine stR hT13 hlt 0xae9c (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 23#5) 0x00a#12 false) 0x100bea0#64 1
    (fun _ => BitVec.ofNat 64 (p.sc + 10)) rfl (fun b => by
      have e : BitVec.ofNat 64 p.sc + 10#64 = BitVec.ofNat 64 (p.sc + 10) := by
        apply BitVec.eq_of_toNat_eq; simp; try omega
      simp [(hT13 b).regs, (hT13 b).pc, Q812W2.addWC_add, avR, aR]
      rw [e]) (fun T14 hT14 => ?_)
  clear hT13
  -- stp xzr, xzr, [x2]
  have W3 := fun b => (J b).W3
  have rM : ∀ b, Q772.RwN ((mD1 (aM2 (s b) (aB (s false).sp)) (cPv p.st g 0) (cN p.st g 0)).write64
      (Q812NF.activeA g.sc) (cN p.st g 0)) g.metaAddr 8 := fun b =>
    Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (J b).r0))
  have rM8 : ∀ b, Q772.RwN ((mD1 (aM2 (s b) (aB (s false).sp)) (cPv p.st g 0) (cN p.st g 0)).write64
      (Q812NF.activeA g.sc) (cN p.st g 0)) (g.metaAddr + 8#64) 8 := fun b =>
    Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (J b).r8))
  refine Q812AM3.sStpG hT14 hlt 0xaea0 .xzr .xzr (.Offset (.gpr 2#5) 0#64) g.metaAddr (fun _ => 0#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT14 b).regs, avR, aR])
    (fun b => by simp only [Mem.writeSized]; exact rM b)
    (fun b => by simp only [Mem.writeSized]; exact rM8 b)
    (fun b => by simp) (fun b => by simp) (fun T15 hT15 => ?_)
  clear hT14
  have em : ∀ b, ((((mD1 (aM2 (s b) (aB (s false).sp)) (cPv p.st g 0) (cN p.st g 0)).writeSized .X64
      (Q812NF.activeA g.sc) (cN p.st g 0)).write64 g.metaAddr 0#64).write64 (g.metaAddr + 8#64) 0#64) =
      mDq (aM2 (s b) (aB (s false).sp)) g.metaAddr (cPv p.st g 0) (cN p.st g 0) g.metaAddr g.sc :=
    fun b => by unfold mDq; rw [if_pos rfl]; rfl
  have hT15' := fun b => (hT15 b).cast rfl rfl (em b) (fun _ => rfl)
  clear hT15
  -- ldr x2, [x0, x1, lsl #3]
  have hrq := fun b => Q812C.u64_read (J b).wAQ
  refine sLd hT15' hlt 0xaea4 .W64 .X64 2#5 (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 3)
    (Q812NF.activeA g.sc) (fun _ => cN p.st g 0) rfl
    (fun b => by simp [(hT15' b).regs]; exact eA _ rfl)
    (fun b => (hrq b).2) (fun b => by simp [(hrq b).1]) (fun T16 hT16 => ?_)
  clear hT15'
  -- cbnz x2 (taken)
  have hN0 := ms_ne0 hNs
  refine stJ hT16 hlt 0xaea8 (.cbz .W64 true (.gpr 2#5) 0x24#64) 0x100becc#64 rfl
    (fun b => by simp [(hT16 b).regs, (hT16 b).pc, hN0]) (fun T17 hT17 => ?_)
  clear hT16
  -- the obligation at `0x100becc`
  have A := avS_dqX c hg C hAV hFM J hgsc
  have hmD : fD p.st g 0 m ∈ (stD p.st g 0).groups := fD_mem hm
  have hRD : (stD p.st g 0).activeRings.getD p.sc [] = c' :: l' := by
    show (p.st.activeRings.set g.sc ((Q812NF.cR p.st g).eraseIdx 0)).getD p.sc [] = _
    rw [List.getD_eq_getElem?_getD, ← hgsc, List.getElem?_set_self (by rw [hgsc]; exact hl), hcR]
    rfl
  have hfind : p.st.groups.find? (fun x => x.groupId == c') = some m := by
    cases hf : p.st.groups.find? (fun x => x.groupId == c') with
    | none =>
      have := List.find?_eq_none.1 hf m hm
      simp [hmid] at this
    | some z =>
      have hz := List.mem_of_find?_eq_some hf
      have e := List.find?_some hf
      simp only [beq_iff_eq] at e
      rw [nodup_map_inj hids hz hm (e.trans hmid.symm)]
  have hhm : hgOf (stD p.st g 0) p.sc = some (fD p.st g 0 m) := by
    unfold hgOf
    rw [hRD]
    show (p.st.groups.map (fD p.st g 0)).find? (fun x => x.groupId == c') = _
    rw [List.find?_map]
    show (p.st.groups.find? (fun x => x.groupId == c')).map _ = _
    rw [hfind]; rfl
  refine hA p s c (stD p.st g 0) _ _ (fD p.st g 0 m) T17 A hmD hhm ?_ (fun b => ?_)
    (fun b => ⟨_, (hT17 b).weak, ?_, ?_⟩)
  · intro y hy hyR
    rw [hRD] at hyR
    obtain ⟨z, hz, rfl⟩ := mem_stD.1 hy
    exact d3 z.groupId (by rw [hgd]; exact hyR) z hz rfl
  · refine fr2_of ((J b).wroteQ) (fun a ha hq => ?_) (aM2_fr2 (s b) _)
    rcases qd_cases C hq with h | ⟨x, hx, k', hk', rfl⟩
    · exact (hFAo b _ ha).2 (heapStatic_image h)
    · exact (hsep.1 _ (Or.inr (Or.inl (Q812Rq.metaIn c.si hx (show k' < 40 by omega))))).2.2.1
        (hFAo b _ ha).1
  · show _ = m.metaAddr
    simp [hmN]
  · unfold GR
    refine ⟨by simp [avR, aR], by simp [avR, aR], by simp [avR, aR], by simp [avR, aR],
      by simp [avR, aR], fun j hj => ?_⟩
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [avR, aR]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_IC11
/-!
# q812 `alloc_slot` (Brief T, integration): `AvKX`, and the dev theorem from the mapped group alone

`avKX : AvKX k env` (the `try_avail` chain IC3..IC10 on `QSX`/`AvSX`), and
`allocSlot_dev22 hP`: the published type from `VK.GrpMap k env V4.K.NIvK (QSX env)` (TB's
`allocSlot_dev21` with `fastKX` (IC1) and `avKX`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

namespace Q812AS

theorem avKX_q851l_oai {k : State → State} {env : HeapEnv} : AvKX k env :=
  avK_ofX (avRot_ofX (avAt_ofX (avChk_ofX avActv_ofX avExt_ofX)))
    (avDeqN_ofX (avAt_ofX (avChk_ofX avActv_ofX avExt_ofX)))

end Q812AS
end

theorem solution : type_of% @Q812AS.avKX_q851l_oai := @Q812AS.avKX_q851l_oai
