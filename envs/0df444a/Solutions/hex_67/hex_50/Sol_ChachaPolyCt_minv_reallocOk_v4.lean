-- Prove2me | solution 1 for ChachaPolyCt.minv_reallocOk_v4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T02:52:15.000121+00:00
-- url     : https://prove2.me/submissions/a76e765a-4b87-4965-bf22-a097f7256947
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Std.Tactic.BVDecide
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_20.hex_48.Thm_Arm64Ct_ctCallOut_of_treach
import Theorems.hex_5f.hex_84.Thm_Arm64Ct_lowEq_mono
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Theorems.hex_d2.hex_ec.Thm_ChachaPolyCt_memOk
import Theorems.hex_fb.hex_88.Thm_Arm64Ct_treach_call
import Theorems.hex_8b.hex_63.Thm_Arm64Ct_treach_done
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_00.hex_d1.Thm_ChachaPolyCt_minv_mallocImplZOk_nested_v4
import Theorems.hex_c0.hex_26.Thm_ChachaPolyCt_minv_libcFreeOk_nested_v4
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_dd.hex_31.Thm_Arm64Ct_ctTraceEquiv_append
import Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean

section
section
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

/-- The code segment as `m` holds it. -/
def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

/-- The instruction word at file offset `o` of the code segment. -/
def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

end Q772

end
end

section
section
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

/-- `n` writable bytes at `a`. -/
def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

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

/-- `x` is not among the `n` bytes at `a`. -/
def Off (x a : BitVec 64) (n : Nat) : Prop := n ≤ (x - a).toNat

theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write32_off (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Off x a 4) :
    (m.write32 a v).read8 x = m.read8 x := by
  unfold Mem.write32
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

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

/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

theorem read64_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 8 a 4) :
    (m.write32 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off m a y v hy) x h

end Q772

namespace Q772

end Q772

end
end

section
section
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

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

theorem clean_nonDit (l : List (BitVec 64)) : Clean [.nonDit l] := by
  intro e h; simp at h; subst h; rfl

/-! ## Register-only and control-flow instructions -/

theorem exec_adrp (s : State) (d : BitVec 5) (off pcv v : BitVec 64) (hd : (d == 31#5) = false)
    (hpc : s.pc = pcv) (h : (pcv &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hpc; subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

/-! ## Loads and stores -/

/-- The value a load of width `w` writes to its register. -/
def ldVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (x.truncate 32).zeroExtend 64
  | .W64 => x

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
end

section
section
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## What a leaf call keeps -/

/-- `T` differs from `E` at most in `x0`–`x18`, the flags and the program counter (and memory,
which is said separately). -/
structure Fr (E T : State) : Prop where
  regs : ∀ i : BitVec 5, 18 < i.toNat → T.regs.read i = E.regs.read i
  sp : T.sp = E.sp
  vregs : T.vregs = E.vregs
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os

theorem Fr.upd {E T : State} (h : Fr E T) (r : RegFile) (pc : BitVec 64) (ps : PState)
    (hr : ∀ j : BitVec 5, 18 < j.toNat → r.read j = T.regs.read j) :
    Fr E { T with regs := r, pc := pc, pstate := ps } :=
  ⟨fun j hj => (hr j hj).trans (h.regs j hj), h.sp, h.vregs, h.status, h.tp, h.fpsr, h.dit,
    h.excl, h.os⟩

end Q772

namespace Q772

end Q772

end
end

section
section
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


def InSet (A : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → A (a + BitVec.ofNat 64 i)

/-- Two ranges, one inside `A` and one outside it, are apart. -/
theorem apart_set {A : BitVec 64 → Prop} {a x : BitVec 64} {n k : Nat} (ha : InSet A a n)
    (hx : ∀ i, i < k → ¬ A (x + BitVec.ofNat 64 i)) : Apart x k a n := by
  intro i hi
  unfold Off
  refine Nat.le_of_not_lt fun h => hx i hi ?_
  have := ha _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this


/-- `m'` is `m` with some writable bytes of `A` overwritten. -/
structure Wrote (A : BitVec 64 → Prop) (m m' : Memory) : Prop where
  perm : ∀ x, m'.perm x = m.perm x
  vm : ∀ x, m'.vmMeta x = m.vmMeta x
  rd : ∀ x, ¬ A x → m'.read8 x = m.read8 x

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
end

section
section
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

theorem x_b (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp only [execInstPure, CpuState.setPC]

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

theorem x_ldp' (u : State) (d1 d2 : BitVec 5) (off v1 v2 : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hv1 : u.mem.read64 (u.sp + off) = v1) (hv2 : u.mem.read64 (u.sp + off + 8#64) = v2) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)) u
      = { u with regs := (u.regs.write d1 v1).write d2 v2, pc := u.pc + 4#64 } := by
  rw [x_ldp u d1 d2 off hal hr1 hr2 h1 h2, hv1, hv2]

theorem x_ldpPost' (u : State) (off v1 v2 : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8)
    (hv1 : u.mem.read64 u.sp = v1) (hv2 : u.mem.read64 (u.sp + 8#64) = v2) :
    execInstPure (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) u
      = { u with regs := (u.regs.write 29 v1).write 30 v2, sp := u.sp + off, pc := u.pc + 4#64 } := by
  rw [x_ldpPost u off hal hr1 hr2, hv1, hv2]

/-! ## The states of the prefix -/

/-- The stack pointer inside `__libc_realloc`'s frame. -/
def Bp (s : State) : BitVec 64 := s.sp + 0xffffffffffffffb0#64

theorem bp_add (s : State) : Bp s + 0x50#64 = s.sp := by
  unfold Bp
  rw [BitVec.add_assoc, show (0xffffffffffffffb0#64 + 0x50#64 : BitVec 64) = 0#64 by decide]
  exact BitVec.add_zero _

theorem bp_toNat {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) :
    (Bp s).toNat + 0x50 = s.sp.toNat := by
  have h1 := hS.1
  unfold heapStackNeed at h1
  unfold Bp
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := s.sp.isLt
  omega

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

theorem set_of {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) (x : BitVec 64)
    (o n : Nat) (hx : x.toNat + 0x50 = s.sp.toNat + o) (hon : o + n ≤ 0x50) :
    Q772.InSet (stackBelow lo s.sp) x n := by
  intro i hi
  have h1 := hS.1
  have h2 := hS.2.1
  unfold heapStackNeed at h1
  unfold stackBelow
  rw [Q772.toNat_add_of x i (by omega)]
  omega

theorem rw_of {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) {x : BitVec 64}
    {n : Nat} (h : Q772.InSet (stackBelow lo s.sp) x n) : Q772.RwN s.mem x n :=
  fun i hi => (hS.2.2 _ (h i hi)).1

theorem bpo {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) (o : Nat)
    (ho : o ≤ 0x50) : (Bp s + BitVec.ofNat 64 o).toNat = (Bp s).toNat + o := by
  have := bp_toNat hS
  have := s.sp.isLt
  exact Q772.toNat_add_of _ _ (by omega)

theorem wrote_w64' {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') (a v : BitVec 64)
    (ha : Q772.InSet A a 8) (h : Q772.RwN m a 8) : Q772.Wrote A m (m'.write64 a v) :=
  w.trans (Q772.Wrote.w64 v ha (w.rwN h))

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Q772.Code m) (w : Q772.Wrote A m m')
    (hA : ∀ a, A a → IsRw m a) : Q772.Code m' := by
  intro i hi
  obtain ⟨hp, hr⟩ := hc i hi
  refine ⟨(w.perm _).trans hp, ?_⟩
  rw [w.rd _ ?_]
  · exact hr
  · intro ha
    have := (hA _ ha).1
    rw [hp] at this
    exact absurd this (by decide)

theorem apartT {x a : BitVec 64} (h : x.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ x.toNat)
    (hx : x.toNat + 8 ≤ 2 ^ 64) (ha : a.toNat + 8 ≤ 2 ^ 64) : Q772.Apart x 8 a 8 := by
  intro i hi
  unfold Q772.Off
  rw [BitVec.toNat_sub, Q772.toNat_add_of x i (by omega)]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - a.toNat + (x.toNat + i) = (x.toNat + i - a.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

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
end

section
section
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

theorem nns {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : (t.regs.read 30).toNat < 0x100b238) (hpv : 0x100b238 ≤ pcv.toNat)
    (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ InMain pcv) : ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [hpc] at h1; rw [← h1] at hra; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

abbrev TR (k : State → State) (s : Bool → State) (S : Bool → State) (Q : (Bool → State) → Prop) :
    Prop :=
  Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q

/-- One instruction, the same in both runs, with the next states given. -/
theorem cst {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ pcv.toNat ∧ ¬ InMain pcv := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) pcv o i eff (fun b _ => T b) hdec ha ho h4 hi hg hpc
    (fun b => nns (hg b).2.1 (hpc b) (hra b) hpv.1 (hsp b) hpv.2) hx he hc h

/-! ## Register files -/

theorem rd_wr (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

/-- `v` with register `d` set to `x`. -/
def upd (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun j => if j = d then x else v j

/-! ## The leaf's states -/

/-- Context of the leaf's run inside `calloc`: the entry states `E` are good, below the `calloc`
entry's stack pointer, inside a `calloc` call entered at `s`. -/
structure LC (s E : Bool → State) : Prop where
  code : ∀ b, Q772.Code (E b).mem
  run : ∀ b, (E b).status = .Running
  dit : ∀ b, (E b).dit = true
  ra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238
  sp : ∀ b, (E b).sp.toNat ≤ (s b).sp.toNat

end Q812C

namespace Q812C

/-! ## Flags of a subtraction -/

def fsub64 (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

def fsub32 (x y : BitVec 64) : PState :=
  (AddWithCarry32 (x.setWidth 32) (~~~(y.setWidth 32)) true).2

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

theorem c_ge32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .GE (fsub32 x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, fsub32_ge x y hx hy]

theorem c_lt32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .LT (fsub32 x y) = decide (x.toNat < y.toNat) := by
  have := fsub32_ge x y hx hy
  simp only [ConditionHolds]
  revert this
  cases (fsub32 x y).n <;> cases (fsub32 x y).v <;> simp <;> omega

theorem c_hi32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .HI (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_c x y (by omega) (by omega), fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

theorem c_ne32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .NE (fsub32 x y) = decide (x.toNat ≠ y.toNat) := by
  simp only [ConditionHolds, fsub32_z x y hx hy]; simp

theorem c_ne64 (x y : BitVec 64) : ConditionHolds .NE (fsub64 x y) = decide (x ≠ y) := by
  simp only [ConditionHolds, fsub64_z]; simp

theorem c_cc64 (x y : BitVec 64) :
    ConditionHolds .CC (fsub64 x y) = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, fsub64_c]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

/-- The flags of `ANDS`/`TST` with result `r`. -/
def flog (r : BitVec 64) : PState := { n := r.msb, z := r == 0#64, c := false, v := false }

theorem c_eq_log (r : BitVec 64) : ConditionHolds .EQ (flog r) = decide (r = 0#64) := by
  simp only [ConditionHolds, flog]
  by_cases h : r = 0#64
  · subst h; rfl
  · simp [h]

end Q812C

end
end

section
section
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

/-- The inputs of the leaf, the same in both runs. -/
structure AZ (m : Memory) (P M F K : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8)
    (AV FM : BitVec 32) (U : BitVec 16) : Prop where
  r4 : m.read8 (P + 0xfffffffffffffffc#64) = 0#8
  r3 : m.read8 (P + 0xfffffffffffffffd#64) = hb
  r2 : m.read16 (P + 0xfffffffffffffffe#64) = W
  rG : m.read64 (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))) = M
  rM16 : m.read64 (M + 0x10#64) = P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))
  rF8 : m.read8 (M + 0x20#64) = F8
  rAV : m.read32 (M + 0x18#64) = AV
  rFM : m.read32 (M + 0x1c#64) = FM
  rK1 : m.read64 (0x1011000#64 + 0x218#64) = K
  rK2 : m.read64 ((M &&& 0xfffffffffffff000#64) + 0#64) = K
  rF16 : m.read16 (M + 0x20#64) = F16
  rF : m.read64 (M + 0x20#64) = F
  c4 : m.canRead (P + 0xfffffffffffffffc#64) 1 = true
  c3 : m.canRead (P + 0xfffffffffffffffd#64) 1 = true
  c2 : m.canRead (P + 0xfffffffffffffffe#64) 2 = true
  cG : m.canRead (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))) 8 = true
  cM16 : m.canRead (M + 0x10#64) 8 = true
  cF8 : m.canRead (M + 0x20#64) 1 = true
  cAV : m.canRead (M + 0x18#64) 4 = true
  cFM : m.canRead (M + 0x1c#64) 4 = true
  cK1 : m.canRead (0x1011000#64 + 0x218#64) 8 = true
  cK2 : m.canRead ((M &&& 0xfffffffffffff000#64) + 0#64) 8 = true
  cF16 : m.canRead (M + 0x20#64) 2 = true
  cF : m.canRead (M + 0x20#64) 8 = true


theorem v1 (hb : BitVec 8) : BitVec.setWidth 64 hb &&& 31#64 = BitVec.ofNat 64 (hb.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and]
  have := hb.isLt
  rw [show (31 : Nat) = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem v2 (W : BitVec 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 W <<< 4) = BitVec.ofNat 64 (16 * W.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := W.isLt
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem v3 (W : BitVec 16) :
    (AddWithCarry64 (18446744073709551600#64)
      (~~~BitVec.signExtend 64 (BitVec.ofNat 32 (16 * W.toNat))) true).fst
      = 18446744073709551600#64 - BitVec.ofNat 64 (16 * W.toNat) := by
  have := W.isLt
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · unfold AddWithCarry64
    simp
    bv_omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem lsb_shr (AV : BitVec 32) (i : Nat) (hi : i < 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 AV >>> i))).getLsbD 0
      = AV.getLsbD i := by
  simp [BitVec.getLsbD_setWidth]
  omega

/-- The leaf's result. -/
def azRes (F16 : BitVec 16) (F8 : BitVec 8) (F : BitVec 64) (U : BitVec 16) : BitVec 64 :=
  if F16.toNat / 64 % 64 = 63 ∨ (F16.toNat / 64 % 64 ≤ 47 ∧ F8.toNat % 32 = 0 ∧
      0 < F.toNat / 4096 ∧ F.toNat / 4096 * 4096 - 16 < U.toNat * 16) then 1#64 else 0#64

theorem v_sc (F16 : BitVec 16) :
    BitVec.setWidth 64 F16 >>> 6 &&& 63#64 = BitVec.ofNat 64 (F16.toNat / 64 % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (63 : Nat) = 2^6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := F16.isLt
  omega

theorem and4032 (n : Nat) : n &&& 4032 = (n / 64 % 64) * 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (64 : Nat) = 2^6 by rfl, Nat.testBit_mul_two_pow]
  by_cases h : 6 ≤ i
  · have e : (4032 : Nat).testBit i = decide (i < 12) := by
      rcases Nat.lt_or_ge i 12 with h' | h'
      · have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [decide_eq_false (Nat.not_lt.mpr h')]
        apply Nat.testBit_lt_two_pow
        calc 4032 < 2 ^ 12 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h'
    rw [e, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp only [h, decide_true, Bool.true_and]
    rw [show i - 6 + 6 = i by omega]
    by_cases h2 : i < 12
    · simp [h2, show i - 6 < 6 by omega]
    · simp [h2, show ¬ i - 6 < 6 by omega]
  · have e : (4032 : Nat).testBit i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [e, h]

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

theorem awc_m1 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551614#64 true).fst = x - 1#64 := by
  unfold AddWithCarry64; simp; bv_omega
theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).fst = x - y := by
  unfold AddWithCarry64; simp; bv_omega
theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  unfold AddWithCarry32; simp; bv_omega
theorem se32 (n : Nat) (h : n < 2^31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega
theorem mul_small (a : Nat) (U : BitVec 16) (h : a * U.toNat < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 a * BitVec.setWidth 32 U) = BitVec.ofNat 64 (a * U.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := U.isLt
  simp [BitVec.toNat_mul]
  generalize a * U.toNat = x at *; omega
theorem add_small (p : Nat) (U : BitVec 16) (h : U.toNat + p < 2^32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 U + BitVec.ofNat 32 p) = BitVec.ofNat 64 (U.toNat + p) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]; omega

theorem awc_m16 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551599#64 true).fst = x - 16#64 := by
  unfold AddWithCarry64; simp; bv_omega
theorem ofNat_sub1 (n : Nat) (h1 : 1 ≤ n) (h2 : n < 2^64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
theorem se16 (W : BitVec 16) : BitVec.signExtend 64 (BitVec.setWidth 32 W) = BitVec.setWidth 64 W := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp
  · rw [BitVec.msb_eq_decide]; simp; have := W.isLt; omega

end Q812C

end
end

section
section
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

/-- The footprint length of a group. -/
def fpLen (g : GroupDesc) : Nat := if 0 < g.mapPages then g.mapPages * 4096 else g.nestedBytes

/-- `a` lies in the footprint of `g`. -/
def InFp (g : GroupDesc) (a : BitVec 64) : Prop := InRange g.groupAddr (fpLen g) a

/-- The interior (offset in units, length) a slot status names. -/
def slotInt : SlotStatus → Option (Nat × Nat)
  | .userAlloc _ r o => some (o, r)
  | .nestedGroup _ r o => some (o, r)
  | .free _ => none

/-- `a` lies in the interior `[slot k + 16 o, + r)` of `g`. -/
def InSlotInt (g : GroupDesc) (k o r : Nat) (a : BitVec 64) : Prop :=
  g.groupAddr.toNat + (16 + k * g.stride + 16 * o) ≤ a.toNat ∧
    a.toNat < g.groupAddr.toNat + (16 + k * g.stride + 16 * o) + r

/-- `c` is a nested group in a slot of `p`. -/
def IsChild (st : MallocngState) (p c : GroupDesc) : Prop :=
  p ∈ st.groups ∧ c ∈ st.groups ∧ c.mapPages = 0 ∧ c.nestingDepth = p.nestingDepth + 1 ∧
  ∃ idx, ∃ h : idx < p.slots.length, ∃ off,
    p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
    16 * off + c.nestedBytes + 4 ≤ p.stride ∧
    c.groupAddr = p.slotAddr idx + BitVec.ofNat 64 (16 * off)

inductive Anc (st : MallocngState) : GroupDesc → GroupDesc → Prop
  | child {p c : GroupDesc} : IsChild st p c → Anc st p c
  | step {p c h : GroupDesc} : IsChild st p c → Anc st c h → Anc st p h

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

/-- Numeric facts of a well-formed group. -/
structure GFacts (g : GroupDesc) : Prop where
  stride : 16 ≤ g.stride
  len : g.slots.length = g.lastIdx + 1
  fp : 12 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  top : 0 < g.mapPages → 16 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  bound : g.groupAddr.toNat + fpLen g ≤ 2 ^ 48
  slot : ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    16 * o + r + 4 ≤ g.stride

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

/-- `y` (an offset in `g`) lies in no slot interior of `g`. -/
def NIX (g : GroupDesc) (y : Nat) : Prop :=
  ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    ¬ (16 + k * g.stride + 16 * o ≤ y ∧ y < 16 + k * g.stride + 16 * o + r)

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

/-- Permissions and VM metadata agree. -/
def PV (m m' : Memory) : Prop := ∀ a, m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a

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

/-- `y` lies in slot `idx`'s region `[12 + idx S, 12 + (idx + 1) S)` outside its interior. -/
def SR (g : GroupDesc) (idx : Nat) (sl : SlotStatus) (y : Nat) : Prop :=
  12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride ∧
    ∀ o r, slotInt sl = some (o, r) →
      ¬ (16 + idx * g.stride + 16 * o ≤ y ∧ y < 16 + idx * g.stride + 16 * o + r)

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
end

section
section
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

theorem bytesAt_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (j : Nat) : BytesAt m (a + BitVec.ofNat 64 j) (bs.drop j) := by
  intro i hi
  rw [add_ofNat_add]
  simp only [List.length_drop] at hi
  have := h (j + i) (by omega)
  rw [List.getElem_drop]; exact this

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

/-- Read-only data as `m` holds it. -/
def RoData (m : Memory) : Prop :=
  ∀ i, i < 0x1000 → (∃ q, m.perm (0x1000000#64 + BitVec.ofNat 64 i) = some q ∧ q.r = true) ∧
    m.metaReadable (0x1000000#64 + BitVec.ofNat 64 i) = true ∧
    m.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i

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

theorem units_big : ∀ sc, sc < 48 → 28 ≤ sc → 292 ≤ sizeClassUnits sc := by
  decide

theorem units_27 : sizeClassUnits 27 = 255 := by decide

/-! ## Facts of a group -/

theorem si_trim {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
      (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h28⟩ := hsi
  exact h28.2.2.1

theorem si_ma {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h18, _⟩ := hsi
  exact h18

theorem stride_mod (g : GroupDesc) : g.stride % 16 = 0 := by
  unfold GroupDesc.stride groupStride sizeClassStride UNIT
  split
  · split
    · omega
    · omega
  · omega

/-- The inputs of the leaf and the facts it needs, for a user block of `g`. -/
structure AZF (m : Memory) (st : MallocngState) (g : GroupDesc) (idx req off : Nat) : Prop where
  az : AZ m (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) g.metaAddr
    (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) st.secret
    (ibHdrByte idx ((g.stride - 4) - (16 * off + req)))
    (BitVec.ofNat 16 (idx * (g.stride / 16) + off))
    ((packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 8 8 ++
      (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 8)
    ((packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 8)
    g.availMask g.freedMask (BitVec.ofNat 16 (sizeClassUnits g.sc))
  pTo : (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat =
    g.groupAddr.toNat + (16 + idx * g.stride + 16 * off)
  fl : (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).toNat =
    g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096

theorem hdr_at {m : Memory} {g : GroupDesc} {idx aid req off : Nat}
    (h : SlotRep m g (.userAlloc aid req off) idx) :
    BytesAt m (g.slotAddr idx + BitVec.ofNat 64 (16 * off) - 4#64)
      (0#8 :: ibHdrByte idx ((g.stride - 4) - (16 * off + req)) ::
        leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16) + off))) := by
  have hp := h.1
  unfold SlotPrefixRep at hp
  split at hp
  · rename_i h0
    subst h0
    rw [show g.slotAddr idx + BitVec.ofNat 64 (16 * 0) = g.slotAddr idx by simp]
    exact hp
  · exact hp.2

theorem a_fc (P : BitVec 64) : P + 0xfffffffffffffffc#64 = P - 4#64 := by bv_omega
theorem a_fd (P : BitVec 64) : P + 0xfffffffffffffffd#64 = P - 4#64 + BitVec.ofNat 64 1 := by bv_omega
theorem a_fe (P : BitVec 64) : P + 0xfffffffffffffffe#64 = P - 4#64 + BitVec.ofNat 64 2 := by bv_omega

theorem azf_of {s : State} {st : MallocngState} (hsi : StateInv st) (hrep : MRep s st)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hidx : idx < g.slots.length)
    {aid req off : Nat} (hs : g.slots[idx] = .userAlloc aid req off) : AZF s.mem st g idx req off := by
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, ⟨ma, hma, k, hk, hM⟩, _, hG16, hli32, _, hfr, h9, h10, _, h12, _, _, h15, _, h17,
    _⟩ := hwf
  obtain ⟨gPrev, gNext, gMem, gAv, gFm, gFl, gGrp, _, _, _, gSlots, _⟩ := hrep.2.2.2.1 g hg
  have hsr := gSlots idx hidx
  rw [hs] at hsr
  have hH := hdr_at hsr
  have hmaR := hrep.2.1 ma hma
  have hmaI := si_ma hsi ma hma
  have hctx := hrep.1.1
  have hsm := stride_mod g
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi hg hidx off (by omega)
  -- the offset in units
  have hq : g.stride = 16 * (g.stride / 16) := by omega
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have hW : idx * (g.stride / 16) + off < 65536 := by
    rcases h15 with h15 | h15
    · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
        rw [hq, Nat.mul_left_comm]; simp
      have := Nat.mul_le_mul_right g.stride (show g.lastIdx + 1 ≤ g.lastIdx + 1 from Nat.le_refl _)
      omega
    · have : idx = 0 := by omega
      subst this; simp; omega
  have hWn : (BitVec.ofNat 16 (idx * (g.stride / 16) + off)).toNat = idx * (g.stride / 16) + off := by
    simp; omega
  have hGa : g.slotAddr idx + BitVec.ofNat 64 (16 * off) +
      (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * (BitVec.ofNat 16 (idx * (g.stride / 16) + off)).toNat))
      = g.groupAddr := by
    rw [hWn]
    apply BitVec.eq_of_toNat_eq
    have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    have hb := F.bound
    have hf := F.fp
    have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, hP]
    simp only [BitVec.toNat_ofNat]
    generalize idx * (g.stride / 16) = t at *
    omega
  -- the `meta_area` page
  have hMb : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_page, hM, toNat_add_ofNat _ _ (by unfold PURE_USER_VA_LIMIT at hmaI; unfold META_AREA_NSLOTS at hmaI; omega)]
    unfold META_AREA_NSLOTS at hmaI
    omega
  obtain ⟨rG, cG⟩ := u64_read gGrp
  obtain ⟨rM, cM⟩ := u64_read gMem
  obtain ⟨rAV, cAV⟩ := u32_read gAv
  obtain ⟨rFM, cFM⟩ := u32_read gFm
  obtain ⟨rF, cF⟩ := u64_read gFl
  obtain ⟨rF16, cF16, rF8, cF8⟩ := u64_low gFl
  obtain ⟨rK, cK⟩ := u64_read hctx
  obtain ⟨rK2, cK2⟩ := u64_read hmaR.2.1
  obtain ⟨r4, c4⟩ := u8_read hH
  obtain ⟨r3, c3⟩ := u8_read (bytesAt_drop hH 1)
  obtain ⟨r2, c2⟩ := u16_read (bytesAt_drop hH 2)
  have eK : (0x1011000#64 + 0x218#64 : BitVec 64) = mallocCtxAddr := by decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hP, ?_⟩
  · rw [a_fc]; exact r4
  · rw [a_fd]; exact r3
  · rw [a_fe]; exact r2
  · rw [hGa]; exact rG
  · rw [hGa]; exact rM
  · exact rF8
  · exact rAV
  · exact rFM
  · rw [eK]; exact rK
  · rw [hMb, BitVec.add_zero]; exact rK2
  · exact rF16
  · exact rF
  · rw [a_fc]; exact c4
  · rw [a_fd]; exact c3
  · rw [a_fe]; exact c2
  · rw [hGa]; exact cG
  · exact cM
  · exact cF8
  · exact cAV
  · exact cFM
  · rw [eK]; exact cK
  · rw [hMb, BitVec.add_zero]; exact cK2
  · exact cF16
  · exact cF
  · rw [hfr]
    apply toNat_pack
    by_cases h0 : 0 < g.mapPages
    · have := F.bound; unfold fpLen at this; simp only [h0, if_true] at this; omega
    · omega

/-! ## The leaf's numeric hypotheses and its result -/

def zF (g : GroupDesc) : BitVec 64 := packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
def zHb (g : GroupDesc) (idx req off : Nat) : BitVec 8 := ibHdrByte idx ((g.stride - 4) - (16 * off + req))
def zW (g : GroupDesc) (idx off : Nat) : BitVec 16 := BitVec.ofNat 16 (idx * (g.stride / 16) + off)
def zF16 (g : GroupDesc) : BitVec 16 := (zF g).extractLsb' 8 8 ++ (zF g).extractLsb' 0 8
def zF8 (g : GroupDesc) : BitVec 8 := (zF g).extractLsb' 0 8
def zU (g : GroupDesc) : BitVec 16 := BitVec.ofNat 16 (sizeClassUnits g.sc)

theorem hb_mod (idx r : Nat) : (ibHdrByte idx r).toNat % 32 = idx % 32 := by
  unfold ibHdrByte
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem f16_toNat (F : BitVec 64) : (F.extractLsb' 8 8 ++ F.extractLsb' 0 8).toNat = F.toNat % 65536 := by
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  omega

/-- The leaf's hypotheses for a user block of `g` (beyond `AZ` and the table reads). -/
structure AZN (g : GroupDesc) (idx req off : Nat) (P : BitVec 64) : Prop where
  hP : P &&& 0xf#64 = 0#64
  hli : (zHb g idx req off).toNat % 32 ≤ (zF8 g).toNat % 32
  hav : g.availMask.getLsbD ((zHb g idx req off).toNat % 32) = false
  hfm : g.freedMask.getLsbD ((zHb g idx req off).toNat % 32) = false
  hF8 : (zF8 g).toNat = (zF g).toNat % 256
  hF16 : (zF16 g).toNat = (zF g).toNat % 65536
  hsc : (zF16 g).toNat / 64 % 64 ≤ 47 ∨ (zF16 g).toNat / 64 % 64 = 63
  hA63 : (zF16 g).toNat / 64 % 64 = 63 → 0 < (zF g).toNat / 4096 ∧
    (zW g idx off).toNat + 1 ≤ (zF g).toNat / 4096 * 256
  hB : (zF16 g).toNat / 64 % 64 ≤ 47 →
    1 ≤ (zU g).toNat ∧ (zU g).toNat ≤ 8191 ∧
    ((zHb g idx req off).toNat % 32) * (zU g).toNat ≤ (zW g idx off).toNat ∧
    (zW g idx off).toNat < ((zHb g idx req off).toNat % 32) * (zU g).toNat + (zU g).toNat ∧
    (0 < (zF g).toNat / 4096 → (zW g idx off).toNat + 1 ≤ (zF g).toNat / 4096 * 256)
  sc : (zF16 g).toNat / 64 % 64 = g.sc
  res : azRes (zF16 g) (zF8 g) (zF g) (zU g) = 1#64 → g.sc = MMAP_SC ∨ TrimmedGroup g

theorem azn_of {s : State} {st : MallocngState} (hsi : StateInv st) (hrep : MRep s st)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hidx : idx < g.slots.length)
    {aid req off : Nat} (hs : g.slots[idx] = .userAlloc aid req off) :
    AZN g idx req off (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) := by
  have A := azf_of hsi hrep hg hidx hs
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, _, _, hG16, hli32, _, hfr, h9, h10, _, h12, _, _, h15, _, h17, _⟩ := hwf
  have hsm := stride_mod g
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hoff255 : off ≤ 255 := hsl.2.2.1
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have hfl : (zF g).toNat = g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096 := A.fl
  have hhb : (zHb g idx req off).toNat % 32 = idx := by
    unfold zHb; rw [hb_mod]; omega
  have hF16 : (zF16 g).toNat = (zF g).toNat % 65536 := f16_toNat _
  have hF8 : (zF8 g).toNat = (zF g).toNat % 256 := by
    unfold zF8; simp [BitVec.extractLsb'_toNat]
  have hscv : g.sc % 64 = g.sc := by rcases h9 with h | h <;> unfold MMAP_SC at * <;> omega
  have hsc : (zF16 g).toNat / 64 % 64 = g.sc := by rw [hF16, hfl]; omega
  have hmp : (zF g).toNat / 4096 = g.mapPages := by rw [hfl]; omega
  have hli8 : (zF8 g).toNat % 32 = g.lastIdx := by rw [hF8, hfl]; omega
  have hU : (zU g).toNat = sizeClassUnits g.sc := by
    unfold zU; simp; rcases h9 with h | h
    · have := (units_le _ h).2; omega
    · unfold MMAP_SC at h; rw [h]; decide
  have hq : g.stride = 16 * (g.stride / 16) := by omega
  have hWn : (zW g idx off).toNat = idx * (g.stride / 16) + off := by
    unfold zW; simp
    rcases h15 with h15 | h15
    · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
        rw [hq, Nat.mul_left_comm]; simp
      omega
    · have : idx = 0 := by omega
      subst this; simp; omega
  -- `W + 1 ≤ mapPages * 256` for a group with its own mapping
  have hWmp : 0 < g.mapPages → (zW g idx off).toNat + 1 ≤ g.mapPages * 256 := by
    intro h0
    have h12' := (h12 h0).2.2.2.1
    have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
    have := Nat.mul_le_mul_right g.stride (show idx + 1 ≤ g.lastIdx + 1 by omega)
    have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    rw [hWn]
    rw [Nat.add_mul, Nat.one_mul] at this
    generalize idx * (g.stride / 16) = t at *
    omega
  refine ⟨?_, ?_, ?_, ?_, hF8, hF16, ?_, ?_, ?_, hsc, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, A.pTo]
    simp only [BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    omega
  · rw [hhb, hli8]; exact hidxl
  · rw [hhb]
    have := hsl.1
    simp only [Bool.or_eq_false_iff, BitVec.getLsbD_or] at this
    exact this.1.1
  · rw [hhb]
    have := hsl.1
    simp only [Bool.or_eq_false_iff, BitVec.getLsbD_or] at this
    exact this.1.2
  · rw [hsc]; rcases h9 with h | h
    · left; omega
    · right; unfold MMAP_SC at h; exact h
  · intro h63
    rw [hsc] at h63
    have := h10 h63
    rw [hmp]
    exact ⟨this.2.1, hWmp this.2.1⟩
  · intro h47
    rw [hsc] at h47
    rw [hU, hhb, hWn, hmp]
    have hu := units_le _ (show g.sc < 48 by omega)
    refine ⟨hu.1, hu.2, ?_, ?_, fun h0 => by rw [← hWn]; exact hWmp h0⟩
    · by_cases hc : g.lastIdx = 0 ∧ 0 < g.mapPages
      · have : idx = 0 := by omega
        subst this; simp
      · have hst : g.stride = sizeClassUnits g.sc * 16 := by
          unfold GroupDesc.stride groupStride sizeClassStride UNIT
          rw [if_pos (show g.sc < 48 by omega), if_neg (by simpa using hc)]
        rw [hst, Nat.mul_div_cancel _ (by decide)]; omega
    · by_cases hc : g.lastIdx = 0 ∧ 0 < g.mapPages
      · have hst : g.stride = g.mapPages * 4096 - 16 := by
          unfold GroupDesc.stride groupStride
          rw [if_pos (show g.sc < 48 by omega), if_pos (by simp [hc.1, hc.2])]
        have hi0 : idx = 0 := by omega
        subst hi0
        simp only [Nat.zero_mul, Nat.zero_add]
        rcases si_trim hsi g hg (by omega) hc.1 hc.2 with h28 | ⟨h27, h1⟩
        · have := units_big _ (by omega) h28; omega
        · rw [h27, units_27]; rw [hst, h1] at hoff; omega
      · have hst : g.stride = sizeClassUnits g.sc * 16 := by
          unfold GroupDesc.stride groupStride sizeClassStride UNIT
          rw [if_pos (show g.sc < 48 by omega), if_neg (by simpa using hc)]
        rw [hst] at hoff
        rw [hst, Nat.mul_div_cancel _ (by decide)]; omega
  · intro hr
    unfold azRes at hr
    split at hr
    · rename_i hc
      rw [hsc, hli8, hmp, hU] at hc
      rcases hc with hc | ⟨h47, hl0, hm0, hlt⟩
      · left; exact hc
      · right
        refine ⟨by omega, hl0, hm0, ?_⟩
        unfold sizeClassStride UNIT; omega
    · cases hr

/-! ## The leaf's reads in two memories that agree on them -/

theorem canRead_congr {m m' : Memory} (hp : ∀ a, m'.perm a = m.perm a)
    (hv : ∀ a, m'.vmMeta a = m.vmMeta a) : ∀ n a, m'.canRead a n = m.canRead a n := by
  have k1 : ∀ n a, m'.allPerm (·.r) a n = m.allPerm (·.r) a n := by
    intro n; induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; unfold Mem.allPerm; rw [hp a, ih]
  have k2 : ∀ n a, m'.allMetaReadable a n = m.allMetaReadable a n := by
    intro n; induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; unfold Mem.allMetaReadable; rw [metaReadable_eq (hv a), ih]
  intro n a
  unfold Mem.canRead; rw [k1, k2]

theorem rd64_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 8 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem rd32_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 4 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem rd16_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 2 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read16 x = m.read16 x := by
  unfold Mem.read16
  rw [h 0 (by decide), h 1 (by decide)]

theorem rd8_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 1 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read8 x = m.read8 x := by
  have := h 0 (by decide); simpa using this

/-- The bytes the leaf reads (the table aside). -/
def RS (P W M : BitVec 64) (a : BitVec 64) : Prop :=
  (∃ i, i < 4 ∧ a = P - 4#64 + BitVec.ofNat 64 i) ∨
  (∃ i, i < 8 ∧ a = P + (0xfffffffffffffff0#64 - W) + BitVec.ofNat 64 i) ∨
  (∃ i, i < 24 ∧ a = M + 0x10#64 + BitVec.ofNat 64 i) ∨
  (∃ i, i < 8 ∧ a = 0x1011218#64 + BitVec.ofNat 64 i) ∨
  (∃ i, i < 8 ∧ a = (M &&& 0xfffffffffffff000#64) + BitVec.ofNat 64 i)

theorem AZ.transfer {m m' : Memory} {P M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16}
    {F8 : BitVec 8} {AV FM : BitVec 32} {U : BitVec 16} (h : AZ m P M F K hb W F16 F8 AV FM U)
    (hp : ∀ a, m'.perm a = m.perm a) (hv : ∀ a, m'.vmMeta a = m.vmMeta a)
    (hr : ∀ a, RS P (BitVec.ofNat 64 (16 * W.toNat)) M a → m'.read8 a = m.read8 a) :
    AZ m' P M F K hb W F16 F8 AV FM U := by
  have cr := canRead_congr hp hv
  have hP : ∀ i, i < 4 → ∀ x, x = P - 4#64 + BitVec.ofNat 64 i → m'.read8 x = m.read8 x :=
    fun i hi x hx => hr x (Or.inl ⟨i, hi, hx⟩)
  have hG : ∀ i, i < 8 → m'.read8 (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)) +
      BitVec.ofNat 64 i) = m.read8 (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)) +
      BitVec.ofNat 64 i) :=
    fun i hi => hr _ (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have hM : ∀ j, ∀ i, j + i < 24 → m'.read8 (M + BitVec.ofNat 64 (0x10 + j) + BitVec.ofNat 64 i) =
      m.read8 (M + BitVec.ofNat 64 (0x10 + j) + BitVec.ofNat 64 i) := by
    intro j i hi
    have e : M + BitVec.ofNat 64 (0x10 + j) + BitVec.ofNat 64 i = M + 0x10#64 + BitVec.ofNat 64 (j + i) := by
      rw [add_ofNat_add, add_ofNat_add]; rw [Nat.add_assoc]
    rw [e]; exact hr _ (Or.inr (Or.inr (Or.inl ⟨j + i, hi, rfl⟩)))
  have hK : ∀ i, i < 8 → m'.read8 (0x1011000#64 + 0x218#64 + BitVec.ofNat 64 i) =
      m.read8 (0x1011000#64 + 0x218#64 + BitVec.ofNat 64 i) :=
    fun i hi => hr _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
  have hK2 : ∀ i, i < 8 → m'.read8 ((M &&& 0xfffffffffffff000#64) + 0#64 + BitVec.ofNat 64 i) =
      m.read8 ((M &&& 0xfffffffffffff000#64) + 0#64 + BitVec.ofNat 64 i) := by
    intro i hi; rw [BitVec.add_zero]
    exact hr _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))))
  have e10 : M + 0x10#64 = M + BitVec.ofNat 64 (0x10 + 0) := rfl
  have e18 : M + 0x18#64 = M + BitVec.ofNat 64 (0x10 + 8) := rfl
  have e1c : M + 0x1c#64 = M + BitVec.ofNat 64 (0x10 + 12) := rfl
  have e20 : M + 0x20#64 = M + BitVec.ofNat 64 (0x10 + 16) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 0 (by decide) _ (by rw [a_fc]; simp)]; exact h.r4
  · rw [hP 1 (by decide) _ (a_fd P)]; exact h.r3
  · rw [rd16_congr (fun i hi => hP (2 + i) (by omega) _ (by rw [a_fe, add_ofNat_add]))]; exact h.r2
  · rw [rd64_congr hG]; exact h.rG
  · rw [e10, rd64_congr (fun i hi => hM 0 i (by omega))]; rw [← e10]; exact h.rM16
  · rw [e20, rd8_congr (fun i hi => hM 16 i (by omega))]; rw [← e20]; exact h.rF8
  · rw [e18, rd32_congr (fun i hi => hM 8 i (by omega))]; rw [← e18]; exact h.rAV
  · rw [e1c, rd32_congr (fun i hi => hM 12 i (by omega))]; rw [← e1c]; exact h.rFM
  · rw [rd64_congr hK]; exact h.rK1
  · rw [rd64_congr hK2]; exact h.rK2
  · rw [e20, rd16_congr (fun i hi => hM 16 i (by omega))]; rw [← e20]; exact h.rF16
  · rw [e20, rd64_congr (fun i hi => hM 16 i (by omega))]; rw [← e20]; exact h.rF
  all_goals rw [cr]
  · exact h.c4
  · exact h.c3
  · exact h.c2
  · exact h.cG
  · exact h.cM16
  · exact h.cF8
  · exact h.cAV
  · exact h.cFM
  · exact h.cK1
  · exact h.cK2
  · exact h.cF16
  · exact h.cF

/-! ## The leaf's reads are the allocator's or the image's -/

theorem ga_eq {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {idx : Nat} (hidx : idx < g.slots.length) {aid req off : Nat}
    (hs : g.slots[idx] = .userAlloc aid req off) :
    g.slotAddr idx + BitVec.ofNat 64 (16 * off) +
      (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * (zW g idx off).toNat)) = g.groupAddr := by
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, _⟩ := hwf
  have hsm := stride_mod g
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi hg hidx off (by omega)
  have hq : g.stride = 16 * (g.stride / 16) := by omega
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
    rw [hq, Nat.mul_left_comm]; simp
  have hWn : (zW g idx off).toNat = idx * (g.stride / 16) + off := by
    unfold zW; simp
    rcases h15 with h15 | h15
    · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      omega
    · have : idx = 0 := by omega
      subst this; simp; have := hsl.2.2.1; omega
  rw [hWn]
  apply BitVec.eq_of_toNat_eq
  have hb := F.bound
  have hf := F.fp
  have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
  rw [BitVec.toNat_add, BitVec.toNat_sub, hP]
  simp only [BitVec.toNat_ofNat]
  generalize idx * (g.stride / 16) = t at *
  omega

theorem rs_pub {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hidx : idx < g.slots.length)
    {aid req off : Nat} (hs : g.slots[idx] = .userAlloc aid req off) :
    ∀ a, RS (g.slotAddr idx + BitVec.ofNat 64 (16 * off))
      (BitVec.ofNat 64 (16 * (zW g idx off).toNat)) g.metaAddr a →
      (¬ InLive L a ∧ ¬ env.others a) ∨ InImage a := by
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, ⟨ma, hmaM, k, hk, hM⟩, _⟩ := hwf
  have hmaI := si_ma hsi ma hmaM
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi hg hidx off (by omega)
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have hga := ga_eq hsi hg hidx hs
  have hoth : ∀ a, InMRegion st rs a → ¬ env.others a := fun a h => (hsep.1 a h).2.2.1
  -- a byte of the group's footprint outside every slot interior
  have hfp : ∀ y, y < fpLen g → NIX g y → ¬ InLive L (g.groupAddr + BitVec.ofNat 64 y) ∧
      ¬ env.others (g.groupAddr + BitVec.ofNat 64 y) := by
    intro y hy hn
    have := frame_noLive hsi hsep habs hg hy hn
    exact ⟨this.1, hoth _ (Or.inl this.2)⟩
  have hma : ∀ j, j < 40 → InMetaArea st (g.metaAddr + BitVec.ofNat 64 j) := by
    intro j hj
    refine ⟨ma, hmaM, ?_⟩
    unfold PURE_USER_VA_LIMIT META_AREA_NSLOTS at hmaI
    unfold InRange
    rw [hM, add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  have hmeta : ∀ j, j < 40 → ¬ InLive L (g.metaAddr + BitVec.ofNat 64 j) ∧
      ¬ env.others (g.metaAddr + BitVec.ofNat 64 j) := fun j hj =>
    ⟨meta_noLive hsi hsep habs (hma j hj), hoth _ (Or.inr (Or.inl (hma j hj)))⟩
  intro a ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · -- the slot header
    left
    have e : g.slotAddr idx + BitVec.ofNat 64 (16 * off) - 4#64 + BitVec.ofNat 64 i =
        g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + 16 * off - 4 + i) := by
      apply BitVec.eq_of_toNat_eq
      have := F.bound; have := F.fp
      have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      rw [toNat_add_ofNat g.groupAddr _ (by omega), BitVec.toNat_add, BitVec.toNat_sub, hP]
      simp only [BitVec.toNat_ofNat]
      omega
    rw [e]
    refine hfp _ ?_ ?_
    · have := F.fp; have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      omega
    · intro k' hk' o r hsk hin
      have hb := F.slot k' hk' o r hsk
      rcases Nat.lt_trichotomy k' idx with hlt | heq | hgt
      · have := mul_succ_le (S := g.stride) hlt; omega
      · subst heq
        rw [hs] at hsk
        simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hsk
        omega
      · have := mul_succ_le (S := g.stride) hgt; omega
  · -- the group's `meta` pointer
    left
    rw [hga]
    exact hfp i (by have := F.fp; omega) (nix_lt12 (by omega))
  · -- the `meta`
    left
    rw [add_ofNat_add]
    exact hmeta (0x10 + i) (by omega)
  · -- the context's secret
    right
    unfold InImage InRange
    simp [BitVec.toNat_add]; omega
  · -- the `meta_area` check word
    left
    have hMb : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_page, hM, toNat_add_ofNat _ _ (by unfold PURE_USER_VA_LIMIT at hmaI; unfold META_AREA_NSLOTS at hmaI; omega)]
      unfold META_AREA_NSLOTS at hmaI
      omega
    rw [hMb]
    have hin : InMetaArea st (ma.base + BitVec.ofNat 64 i) := by
      refine ⟨ma, hmaM, ?_⟩
      unfold PURE_USER_VA_LIMIT at hmaI
      unfold InRange
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    exact ⟨meta_noLive hsi hsep habs hin, hoth _ (Or.inr (Or.inl hin))⟩

end Q812C

end
end

section
section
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

theorem awc32_res (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry32, if_true]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth, BitVec.toNat_sub]
  omega

theorem awc32_z (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  have h := awc32_res x y
  simp only [AddWithCarry32, if_true] at h ⊢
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

/-- For operands below `2^31`, `n == v` (GE) is `y ≤ x`. -/
theorem awc32_ge (x y : BitVec 32) (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) :
    ((AddWithCarry32 x (~~~y) true).2.n == (AddWithCarry32 x (~~~y) true).2.v) = decide (y.toNat ≤ x.toNat) := by
  have hmx : x.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  have hmy : (~~~y).msb = true := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_not]; simp; omega
  have e1 : (x.signExtend 33).toNat = x.toNat := by
    rw [BitVec.toNat_signExtend, hmx, BitVec.toNat_setWidth]; simp; omega
  have e2 : ((~~~y).signExtend 33).toNat = 2 ^ 33 - 1 - y.toNat := by
    rw [BitVec.toNat_signExtend, hmy, BitVec.toNat_setWidth, BitVec.toNat_not]; simp; omega
  simp only [AddWithCarry32, if_true, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_add, e1, e2, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth]
  by_cases h : y.toNat ≤ x.toNat
  · have a1 : (1 + (2 ^ 33 - 1 - y.toNat + x.toNat) % 2 ^ 33) % 2 ^ 33 = x.toNat - y.toNat := by omega
    have a2 : (1 + (2 ^ 32 - 1 - y.toNat + x.toNat) % 2 ^ 33) % 2 ^ 33 % 2 ^ 32 = x.toNat - y.toNat := by omega
    simp only [a1, h, decide_true]
    have : ¬ (2 ^ (33 - 1) ≤ x.toNat - y.toNat) := by omega
    have : ¬ (2 ^ (32 - 1) ≤ x.toNat - y.toNat) := by omega
    simp [*]
  · have a1 : (1 + (2 ^ 33 - 1 - y.toNat + x.toNat) % 2 ^ 33) % 2 ^ 33 = 2 ^ 33 + x.toNat - y.toNat := by omega
    have a2 : (1 + (2 ^ 32 - 1 - y.toNat + x.toNat) % 2 ^ 33) % 2 ^ 33 % 2 ^ 32 = 2 ^ 32 + x.toNat - y.toNat := by omega
    simp only [a1, h, decide_false]
    have : (2 ^ (33 - 1) ≤ 2 ^ 33 + x.toNat - y.toNat) := by omega
    have : (2 ^ (32 - 1) ≤ 2 ^ 32 + x.toNat - y.toNat) := by omega
    simp [*]


theorem x_cmp64 (u : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) u
      = { u with pstate := (AddWithCarry64 (u.regs.read n) (~~~(u.regs.read m)) true).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm]

theorem x_cmp32 (u : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) u
      = { u with pstate := (AddWithCarry32 ((u.regs.read n).setWidth 32) (~~~((u.regs.read m).setWidth 32)) true).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift32, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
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

/-- `cmp x, y; b.ls`: taken iff `x ≤ y`. -/
theorem c_ls64 (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have h := c_hi64 x y
  simp only [ConditionHolds] at h ⊢
  rw [h]; by_cases e : x.toNat ≤ y.toNat <;> simp [e] <;> omega

/-- Signed `b.gt` on operands below `2^31`: taken iff `y < x`. -/
theorem c_gt32 (x y : BitVec 32) (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) :
    ConditionHolds .GT (AddWithCarry32 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  have h := awc32_ge x y hx hy
  have hz := awc32_z x y
  simp only [ConditionHolds, h, hz, toNat_eq_iff]
  by_cases e : y.toNat < x.toNat
  · simp [e, Nat.le_of_lt e, Nat.ne_of_gt e]
  · simp [e]; omega

/-- Signed `b.le` on operands below `2^31`: taken iff `x ≤ y`. -/
theorem c_le32 (x y : BitVec 32) (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) :
    ConditionHolds .LE (AddWithCarry32 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have h := c_gt32 x y hx hy
  simp only [ConditionHolds] at h ⊢
  rw [h]; by_cases e : x.toNat ≤ y.toNat <;> simp [e] <;> omega

end Q812Re

end
end

section
section
/-! Sorried local copies of the q812 nested statements until published. -/

open ChachaPolyCt


end
end

section
section
/-!
# q812 `realloc`: stepping tools

One instruction of `__libc_realloc` (`0x100cd24`–`0x100d114`), the same in both runs, inside a
`realloc` call entered at `s`. `RV E u X v dom ps`: the state `u` reached from the base state `E`
by register-only steps: at `X`, the registers of `dom` (all `≤ x26`) holding `v`, the other
registers, memory and the rest as at `E`, and the flags `ps` (when known). Unlike `Q812C.RV`, the
callee-saved registers `x19`–`x26` may be written (realloc saved them).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (LC upd rd_wr TR cst)

structure RV (E u : State) (X : BitVec 64) (v : BitVec 5 → BitVec 64) (dom : List (BitVec 5))
    (ps : Option PState) : Prop where
  pc : u.pc = X
  mem : u.mem = E.mem
  rv : ∀ j ∈ dom, u.regs.read j = v j
  nd : ∀ j, j ∉ dom → u.regs.read j = E.regs.read j
  dl : ∀ j ∈ dom, j.toNat ≤ 26
  sp : u.sp = E.sp
  vregs : u.vregs = E.vregs
  status : u.status = E.status
  tp : u.tpidrEl0 = E.tpidrEl0
  fpsr : u.fpsr = E.fpsr
  dit : u.dit = E.dit
  excl : u.exclFails = E.exclFails
  os : u.os = E.os
  fl : ∀ p, ps = some p → u.pstate = p

theorem RV.good {E u : State} {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Option PState} (h : RV E u X v dom ps) (hc : Q772.Code E.mem)
    (hr : E.status = .Running) (hd : E.dit = true) :
    Q772.Code u.mem ∧ u.status = .Running ∧ u.dit = true :=
  ⟨by rw [h.mem]; exact hc, by rw [h.status]; exact hr, by rw [h.dit]; exact hd⟩

theorem lcgood {s E S : Bool → State} (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64}
    {dom : List (BitVec 5)} {ps : Bool → Option PState} (h : ∀ b, RV (E b) (S b) X v dom (ps b)) :
    Q772.Good S := fun b => (h b).good (c.code b) (c.run b) (c.dit b)

theorem lcspS {s E S : Bool → State} (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64}
    {dom : List (BitVec 5)} {ps : Bool → Option PState} (h : ∀ b, RV (E b) (S b) X v dom (ps b)) :
    ∀ b, (S b).sp.toNat ≤ (s b).sp.toNat := fun b => by rw [(h b).sp]; exact c.sp b

theorem RV.rd {E u : State} {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Option PState} (h : RV E u X v dom ps) (j : BitVec 5) (hj : j ∈ dom) :
    u.regs.read j = v j := h.rv j hj

theorem RV.flg {E u : State} {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {p : PState} (h : RV E u X v dom (some p)) : u.pstate = p := h.fl p rfl

theorem RV.weak {E u : State} {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Option PState} (h : RV E u X v dom ps) : RV E u X v dom none :=
  { h with fl := fun _ hp => by cases hp }

theorem RV.self (u : State) (X : BitVec 64) (hpc : u.pc = X) (v : BitVec 5 → BitVec 64)
    (dom : List (BitVec 5)) (hv : ∀ j ∈ dom, u.regs.read j = v j) (hdl : ∀ j ∈ dom, j.toNat ≤ 26) :
    RV u u X v dom none :=
  ⟨hpc, rfl, hv, fun _ _ => rfl, hdl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hp => by cases hp⟩

/-- A register write `d` with `x` (and new pc, flags) on top of an `RV` state. -/
theorem RV.wr {E u : State} {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Option PState} (H : RV E u X v dom ps) (d : BitVec 5) (x X' : BitVec 64)
    (ps' : Option PState) (pst : PState) (hps : ∀ p, ps' = some p → pst = p)
    (hd : d.toNat ≤ 26) :
    RV E { u with regs := u.regs.write d x, pc := X', pstate := pst } X' (upd v d x) (d :: dom) ps' := by
  refine ⟨rfl, H.mem, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, H.sp, H.vregs, H.status,
    H.tp, H.fpsr, H.dit, H.excl, H.os, fun p hp => hps p hp⟩
  · show (u.regs.write d x).read j = upd v d x j
    rw [rd_wr]; unfold upd
    split
    · rfl
    · rcases List.mem_cons.1 hj with h' | h'
      · contradiction
      · exact H.rv j h'
  · show (u.regs.write d x).read j = _
    rw [rd_wr, if_neg (fun h => hj (by rw [h]; exact List.mem_cons_self ..))]
    exact H.nd j (fun h => hj (List.mem_cons_of_mem _ h))
  · rcases List.mem_cons.1 hj with rfl | h'
    · exact hd
    · exact H.dl j h'

/-- A register-only, flag-free, effect-free instruction writing `d ≤ 26` with `x`. -/
theorem stW {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (X' : BitVec 64) (i : Instr) (d : BitVec 5) (x : BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := (S b).regs.write d x, pc := X' })
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) X' (upd v d x) (d :: dom) (ps b)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (hd : d.toNat ≤ 26 := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine cst X o i [] _ hdec (lcgood c hS) (fun b => (hS b).pc) c.ra (lcspS c hS) hx
    (fun b => Q812W2.e_nil _ _ _ ((lcgood c hS b).2.2) hcov (hbase _ _)) Q772.clean_nil
    (h _ (fun b => ?_)) ha ho h4 hpv hi
  exact (hS b).wr d x X' (ps b) (S b).pstate (fun p hp => (hS b).fl p hp) hd

/-- A register-only, effect-free instruction writing `d ≤ 26` with `x` and the flags `p`. -/
theorem stWF {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (X' : BitVec 64) (i : Instr) (d : BitVec 5) (x : BitVec 64) (p : PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) =
      { S b with regs := (S b).regs.write d x, pstate := p, pc := X' })
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) X' (upd v d x) (d :: dom) (some p)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (hd : d.toNat ≤ 26 := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine cst X o i [] _ hdec (lcgood c hS) (fun b => (hS b).pc) c.ra (lcspS c hS) hx
    (fun b => Q812W2.e_nil _ _ _ ((lcgood c hS b).2.2) hcov (hbase _ _)) Q772.clean_nil
    (h _ (fun b => ?_)) ha ho h4 hpv hi
  exact (hS b).wr d x X' (some p) p (fun p' hp => by cases hp; rfl) hd

/-- A compare (flags `p` only). -/
theorem stF {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (X' : BitVec 64) (i : Instr) (p : PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pstate := p, pc := X' })
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) X' v dom (some p)) → TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine cst X o i [] _ hdec (lcgood c hS) (fun b => (hS b).pc) c.ra (lcspS c hS) hx
    (fun b => Q812W2.e_nil _ _ _ ((lcgood c hS b).2.2) hcov (hbase _ _)) Q772.clean_nil
    (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.mem, H.rv, H.nd, H.dl, H.sp, H.vregs, H.status, H.tp, H.fpsr, H.dit, H.excl,
    H.os, fun p' hp => by cases hp; rfl⟩

/-- A branch to `Y` (registers and flags unchanged). -/
theorem stB {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (i : Instr) (Y : BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pc := Y })
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) Y v dom (ps b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine cst X o i [] _ hdec (lcgood c hS) (fun b => (hS b).pc) c.ra (lcspS c hS) hx
    (fun b => Q812W2.e_nil _ _ _ ((lcgood c hS b).2.2) hcov (hbase _ _)) Q772.clean_nil
    (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.mem, H.rv, H.nd, H.dl, H.sp, H.vregs, H.status, H.tp, H.fpsr, H.dit, H.excl,
    H.os, H.fl⟩

/-- A load of `sz` bytes at `ea` into `d ≤ 26`, writing `x`. -/
theorem stL {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (X' : BitVec 64) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea x : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr w sz false (.gpr d) addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (E b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, Q772.ldVal w ((E b).mem.readSized sz false ea) = x)
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) X' (upd v d x) (d :: dom) (ps b)) →
      TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true)
    (hX' : X + 4#64 = X' := by decide)
    (hd : d.toNat ≤ 26 := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hd' : (d == 31#5) = false := by
    have : d ≠ 31#5 := by rintro rfl; simp at hd
    simpa using this
  have hrS : ∀ b, (S b).mem.canRead ea sz.bytes = true := fun b => by rw [(hS b).mem]; exact hr b
  refine cst X o _ [.memRead ea sz.bytes]
    (fun b => { S b with regs := (S b).regs.write d x, pc := X' }) hdec (lcgood c hS)
    (fun b => (hS b).pc) c.ra (lcspS c hS)
    (fun b => ?_) (fun b => ?_) (Q772.clean_read _ _) (h _ (fun b => ?_)) ha ho h4 hpv (by simp)
  · rw [Q772.exec_ldr (S b) w sz d addr ea x hd' (hal _) (hea b) (hrS b)
      (by rw [(hS b).mem]; exact hv b), (hS b).pc, hX']
  · exact Q772.eff_ldr _ _ w sz _ addr ea ((lcgood c hS b).2.2) (hal _) (by rw [hea b]) (hrS b)
  · exact (hS b).wr d x X' (ps b) (S b).pstate (fun p hp => (hS b).fl p hp) hd

/-- A conditional branch, taken. -/
theorem stBt {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {p : PState} (hS : ∀ b, RV (E b) (S b) X v dom (some p))
    (o : Nat) (cond : CondCode) (off : BitVec 64) (Y : BitVec 64)
    (hdec : decode (Q772.word o) = some (.bCond cond off))
    (hc : ConditionHolds cond p = true)
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) Y v dom (some p)) → TR k s T Q)
    (hY : X + off = Y := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q :=
  stB c hS o (.bCond cond off) Y hdec
    (fun b => by
      simp only [execInstPure, (hS b).flg, hc, if_true, CpuState.setPC, (hS b).pc, hY])
    h ha ho h4 hpv (by simp)

/-- A conditional branch, not taken. -/
theorem stBn {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {p : PState} (hS : ∀ b, RV (E b) (S b) X v dom (some p))
    (o : Nat) (cond : CondCode) (off : BitVec 64) (Y : BitVec 64)
    (hdec : decode (Q772.word o) = some (.bCond cond off))
    (hc : ConditionHolds cond p = false)
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) Y v dom (some p)) → TR k s T Q)
    (hY : X + 4#64 = Y := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q :=
  stB c hS o (.bCond cond off) Y hdec
    (fun b => by
      simp only [execInstPure, (hS b).flg, hc, Bool.false_eq_true, if_false,
        CpuState.advancePC, (hS b).pc, hY])
    h ha ho h4 hpv (by simp)

/-- Restrict an `RV` to fewer registers (dropping the flags). -/
theorem RV.restrict {E u : State} {X : BitVec 64} {v v' : BitVec 5 → BitVec 64}
    {dom : List (BitVec 5)} {ps : Option PState} (h : RV E u X v dom ps) (dom' : List (BitVec 5))
    (hd : ∀ j ∈ dom', j ∈ dom ∧ v j = v' j) (hk : ∀ j ∈ dom, j ∉ dom' → u.regs.read j = E.regs.read j) :
    RV E u X v' dom' none :=
  ⟨h.pc, h.mem, fun j hj => by rw [h.rv j (hd j hj).1, (hd j hj).2],
    fun j hj => by
      by_cases hj' : j ∈ dom
      · exact hk j hj' hj
      · exact h.nd j hj',
    fun j hj => h.dl j (hd j hj).1, h.sp, h.vregs, h.status, h.tp, h.fpsr, h.dit, h.excl, h.os,
    fun _ hp => by cases hp⟩

/-! ## Low equivalence of two `RV` runs -/

theorem lowEq_rv {S : Secrets} {E u : Bool → State} {X : BitVec 64}
    {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hl : Arm64Ct.LowEq S (E false) (E true)) (hr : ∀ b, RV (E b) (u b) X v dom (ps b))
    (hflag : S.flags) : Arm64Ct.LowEq S (u false) (u true) := by
  obtain ⟨hr0, hv0, hh0, -, hp0, hm0, hb0, hsp0, -, htp0, hfp0, hd0, he0, hs0, ho0⟩ := hl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun hf => absurd hflag hf,
    fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hd : i ∈ dom
    · rw [(hr false).rv i hd, (hr true).rv i hd]
    · rw [(hr false).nd i hd, (hr true).nd i hd]; exact hr0 i hi
  · rw [(hr false).vregs, (hr true).vregs]; exact hv0 i hi
  · rw [(hr false).vregs, (hr true).vregs]; exact hh0 i hi
  · rw [(hr false).mem, (hr true).mem]; exact hp0 a
  · rw [(hr false).mem, (hr true).mem]; exact hm0 a
  · rw [(hr false).mem, (hr true).mem]; exact hb0 a ha
  · rw [(hr false).sp, (hr true).sp]; exact hsp0
  · rw [(hr false).pc, (hr true).pc]
  · rw [(hr false).tp, (hr true).tp]; exact htp0
  · rw [(hr false).fpsr, (hr true).fpsr]; exact hfp0
  · rw [(hr false).dit, (hr true).dit]; exact hd0
  · rw [(hr false).excl, (hr true).excl]; exact he0
  · rw [(hr false).status, (hr true).status]; exact hs0
  · rw [(hr false).os, (hr true).os]; exact ho0

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the prologue (`0x100cd20`–`0x100cd5c`)

`b __libc_realloc`, then `stp x29, x30, [sp, #-0x50]!; mov x29, sp; stp x21, x22; mov x21, x1;
cbz x0; stp x19, x20; mov x19, x0; mov x0, #0x7fffffffffffeffe; cmp x1, x0; b.hi; stp x23, x24;
ands x1, x19, #15; stp x25, x26; b.ne`, for a nonzero 16-byte aligned `x0` and `x1 ≤ 2^63 - 4098`.
The frame base is a variable `B` (`= Q812W2.Bp s`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (LC upd rd_wr TR cst)

/-! ## The saved registers -/

def Mr1 (s : State) (B : BitVec 64) : Memory :=
  (s.mem.write64 B (s.regs.read 29)).write64 (B + 8#64) (s.regs.read 30)
def Mr2 (s : State) (B : BitVec 64) : Memory :=
  ((Mr1 s B).write64 (B + 0x20#64) (s.regs.read 21)).write64 (B + 0x28#64) (s.regs.read 22)
def Mr3 (s : State) (B : BitVec 64) : Memory :=
  ((Mr2 s B).write64 (B + 0x10#64) (s.regs.read 19)).write64 (B + 0x18#64) (s.regs.read 20)
def Mr4 (s : State) (B : BitVec 64) : Memory :=
  ((Mr3 s B).write64 (B + 0x30#64) (s.regs.read 23)).write64 (B + 0x38#64) (s.regs.read 24)
def Mr5 (s : State) (B : BitVec 64) : Memory :=
  ((Mr4 s B).write64 (B + 0x40#64) (s.regs.read 25)).write64 (B + 0x48#64) (s.regs.read 26)

theorem bset {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) (x : BitVec 64)
    (o : Nat) (hx : x.toNat = (Q812W2.Bp s).toNat + o) (ho : o + 8 ≤ 0x50) :
    Q772.InSet (stackBelow lo s.sp) x 8 :=
  Q812W2.set_of hS x o 8 (by have := Q812W2.bp_toNat hS; omega) ho

theorem bo {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) {B : BitVec 64}
    (hB : Q812W2.Bp s = B) (o : Nat) (ho : o ≤ 0x50) :
    (B + BitVec.ofNat 64 o).toNat = B.toNat + o := by
  rw [← hB]; exact Q812W2.bpo hS o ho

theorem wrote_Mr {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) {B : BitVec 64}
    (hB : Q812W2.Bp s = B) :
    Q772.Wrote (stackBelow lo s.sp) s.mem (Mr1 s B) ∧
    Q772.Wrote (stackBelow lo s.sp) s.mem (Mr2 s B) ∧
    Q772.Wrote (stackBelow lo s.sp) s.mem (Mr3 s B) ∧
    Q772.Wrote (stackBelow lo s.sp) s.mem (Mr4 s B) ∧
    Q772.Wrote (stackBelow lo s.sp) s.mem (Mr5 s B) := by
  have hb := Q812W2.bp_toNat hS
  rw [hB] at hb
  have st : ∀ o, o + 8 ≤ 0x50 → Q772.InSet (stackBelow lo s.sp) (B + BitVec.ofNat 64 o) 8 :=
    fun o ho => bset hS _ o (by rw [bo hS hB o (by omega), hB]) ho
  have st0 : Q772.InSet (stackBelow lo s.sp) B 8 := bset hS _ 0 (by rw [hB]; rfl) (by omega)
  have w1 : Q772.Wrote (stackBelow lo s.sp) s.mem (Mr1 s B) :=
    Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ st0 (Q812W2.rw_of hS st0)) _ _
      (st 8 (by omega)) (Q812W2.rw_of hS (st 8 (by omega)))
  have nx : ∀ {m : Memory} (w : Q772.Wrote (stackBelow lo s.sp) s.mem m) (o : Nat) (v1 v2 : BitVec 64),
      o + 16 ≤ 0x50 → Q772.Wrote (stackBelow lo s.sp) s.mem
        ((m.write64 (B + BitVec.ofNat 64 o) v1).write64 (B + BitVec.ofNat 64 (o + 8)) v2) :=
    fun w o v1 v2 ho => Q812W2.wrote_w64' (Q812W2.wrote_w64' w _ _ (st o (by omega))
      (Q812W2.rw_of hS (st o (by omega)))) _ _ (st (o + 8) (by omega))
      (Q812W2.rw_of hS (st (o + 8) (by omega)))
  have w2 : Q772.Wrote (stackBelow lo s.sp) s.mem (Mr2 s B) := nx w1 0x20 _ _ (by omega)
  have w3 : Q772.Wrote (stackBelow lo s.sp) s.mem (Mr3 s B) := nx w2 0x10 _ _ (by omega)
  have w4 : Q772.Wrote (stackBelow lo s.sp) s.mem (Mr4 s B) := nx w3 0x30 _ _ (by omega)
  have w5 : Q772.Wrote (stackBelow lo s.sp) s.mem (Mr5 s B) := nx w4 0x40 _ _ (by omega)
  exact ⟨w1, w2, w3, w4, w5⟩

theorem rdA (m : Memory) (a x v : BitVec 64)
    (h : x.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ x.toNat) (hx : x.toNat + 8 ≤ 2 ^ 64)
    (ha : a.toNat + 8 ≤ 2 ^ 64) : (m.write64 a v).read64 x = m.read64 x :=
  Q772.read64_write64_apart _ _ _ _ (Q812W2.apartT h hx ha)

/-- The ten saved doublewords read back. -/
theorem mr_reads {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) {B : BitVec 64}
    (hB : Q812W2.Bp s = B) :
    (Mr5 s B).read64 B = s.regs.read 29 ∧
    (Mr5 s B).read64 (B + 8#64) = s.regs.read 30 ∧
    (Mr5 s B).read64 (B + 0x10#64) = s.regs.read 19 ∧
    (Mr5 s B).read64 (B + 0x18#64) = s.regs.read 20 ∧
    (Mr5 s B).read64 (B + 0x20#64) = s.regs.read 21 ∧
    (Mr5 s B).read64 (B + 0x28#64) = s.regs.read 22 ∧
    (Mr5 s B).read64 (B + 0x30#64) = s.regs.read 23 ∧
    (Mr5 s B).read64 (B + 0x38#64) = s.regs.read 24 ∧
    (Mr5 s B).read64 (B + 0x40#64) = s.regs.read 25 ∧
    (Mr5 s B).read64 (B + 0x48#64) = s.regs.read 26 := by
  have hb := Q812W2.bp_toNat hS
  rw [hB] at hb
  have h2 := hS.2.1
  have l8 := bo hS hB 8 (by omega)
  have l10 := bo hS hB 0x10 (by omega)
  have l18 := bo hS hB 0x18 (by omega)
  have l20 := bo hS hB 0x20 (by omega)
  have l28 := bo hS hB 0x28 (by omega)
  have l30 := bo hS hB 0x30 (by omega)
  have l38 := bo hS hB 0x38 (by omega)
  have l40 := bo hS hB 0x40 (by omega)
  have l48 := bo hS hB 0x48 (by omega)
  have hBl : B.toNat + 0x50 ≤ 2 ^ 64 := by omega
  have k2 : ∀ (m : Memory) (c1 c2 : Nat) (v : BitVec 64), c1 ≤ 72 → c2 ≤ 72 →
      (c1 + 8 ≤ c2 ∨ c2 + 8 ≤ c1) → (m.write64 (B + BitVec.ofNat 64 c2) v).read64 (B + BitVec.ofNat 64 c1)
        = m.read64 (B + BitVec.ofNat 64 c1) := fun m c1 c2 v h1 h2 hc =>
    rdA m _ _ v (by rw [Q772.toNat_add_of B c1 (by omega), Q772.toNat_add_of B c2 (by omega)]; omega)
      (by rw [Q772.toNat_add_of B c1 (by omega)]; omega) (by rw [Q772.toNat_add_of B c2 (by omega)]; omega)
  have k0 : ∀ (m : Memory) (c2 : Nat) (v : BitVec 64), 8 ≤ c2 → c2 ≤ 72 →
      (m.write64 (B + BitVec.ofNat 64 c2) v).read64 B = m.read64 B := fun m c2 v h1 h2 =>
    rdA m _ _ v (by rw [Q772.toNat_add_of B c2 (by omega)]; omega) (by omega)
      (by rw [Q772.toNat_add_of B c2 (by omega)]; omega)
  have k1 : ∀ (m : Memory) (c1 : Nat) (v : BitVec 64), 8 ≤ c1 → c1 ≤ 72 →
      (m.write64 B v).read64 (B + BitVec.ofNat 64 c1) = m.read64 (B + BitVec.ofNat 64 c1) :=
    fun m c1 v h1 h2 =>
    rdA m _ _ v (by rw [Q772.toNat_add_of B c1 (by omega)]; omega)
      (by rw [Q772.toNat_add_of B c1 (by omega)]; omega) (by omega)
  unfold Mr5 Mr4 Mr3 Mr2 Mr1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k0 _ 0x48 _ (by omega) (by omega), k0 _ 0x40 _ (by omega) (by omega),
      k0 _ 0x38 _ (by omega) (by omega), k0 _ 0x30 _ (by omega) (by omega),
      k0 _ 0x18 _ (by omega) (by omega), k0 _ 0x10 _ (by omega) (by omega),
      k0 _ 0x28 _ (by omega) (by omega), k0 _ 0x20 _ (by omega) (by omega),
      k0 _ 8 _ (by omega) (by omega), Q772.read64_write64_same]
  all_goals first
    | rw [Q772.read64_write64_same]
    | skip
  all_goals repeat (first
    | rw [Q772.read64_write64_same]
    | rw [k2 _ _ _ _ (by omega) (by omega) (by omega)]
    | rw [k1 _ _ _ (by omega) (by omega)])

/-! ## Instructions -/

theorem x_cbzN (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr r) off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.advancePC]

theorem x_movn (u : State) :
    execInstPure (.moveWide .W64 .MOVN (.gpr 0#5) 0x1001#16 0) u
      = { u with regs := u.regs.write 0 0xffffffffffffeffe#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem x_movk (u : State) (h0 : u.regs.read 0 = 0xffffffffffffeffe#64) :
    execInstPure (.moveWide .W64 .MOVK (.gpr 0#5) 0x7fff#16 48) u
      = { u with regs := u.regs.write 0 0x7fffffffffffeffe#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    CpuState.readReg, CpuState.readReg64]
  rw [show u.regs.read 0#5 = _ from h0]; rfl

theorem x_ands15 (u : State) :
    execInstPure (.logicalImm .W64 .ANDS (.gpr 1#5) (.gpr 19#5) 0xf#64) u
      = { u with regs := u.regs.write 1 (u.regs.read 19 &&& 0xf#64), pstate := Q812C.flog (u.regs.read 19 &&& 0xf#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, Q812C.flog]

theorem x_bcN (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = false) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + 4#64 } := by
  simp only [execInstPure, h, Bool.false_eq_true, if_false, CpuState.advancePC]

/-! ## The prologue's states -/

def Ra2 (s : State) (B : BitVec 64) : RegFile := s.regs.write 29 B
def Ra4 (s : State) (B : BitVec 64) : RegFile := (Ra2 s B).write 21 (s.regs.read 1)
def Ra7 (s : State) (B : BitVec 64) : RegFile := (Ra4 s B).write 19 (s.regs.read 0)
def Ra8 (s : State) (B : BitVec 64) : RegFile := (Ra7 s B).write 0 0xffffffffffffeffe#64
def Ra9 (s : State) (B : BitVec 64) : RegFile := (Ra8 s B).write 0 0x7fffffffffffeffe#64
def Ra13 (s : State) (B : BitVec 64) : RegFile := (Ra9 s B).write 1 0#64

/-- The flags of `cmp x1, #0x7fffffffffffeffe`. -/
def fK (s : State) : PState := (AddWithCarry64 (s.regs.read 1) (~~~0x7fffffffffffeffe#64) true).2

def r1 (s : State) : State := { s with pc := 0x100cd24#64 }
def r2 (s : State) (B : BitVec 64) : State := { s with mem := Mr1 s B, sp := B, pc := 0x100cd28#64 }
def r3 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra2 s B, mem := Mr1 s B, sp := B, pc := 0x100cd2c#64 }
def r4 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra2 s B, mem := Mr2 s B, sp := B, pc := 0x100cd30#64 }
def r5 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra4 s B, mem := Mr2 s B, sp := B, pc := 0x100cd34#64 }
def r6 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra4 s B, mem := Mr2 s B, sp := B, pc := 0x100cd38#64 }
def r7 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra4 s B, mem := Mr3 s B, sp := B, pc := 0x100cd3c#64 }
def r8 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra7 s B, mem := Mr3 s B, sp := B, pc := 0x100cd40#64 }
def r9 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra8 s B, mem := Mr3 s B, sp := B, pc := 0x100cd44#64 }
def r10 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra9 s B, mem := Mr3 s B, sp := B, pc := 0x100cd48#64 }
def r11 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra9 s B, mem := Mr3 s B, sp := B, pstate := fK s, pc := 0x100cd4c#64 }
def r12 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra9 s B, mem := Mr3 s B, sp := B, pstate := fK s, pc := 0x100cd50#64 }
def r13 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra9 s B, mem := Mr4 s B, sp := B, pstate := fK s, pc := 0x100cd54#64 }
def r14 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra13 s B, mem := Mr4 s B, sp := B, pstate := Q812C.flog 0#64, pc := 0x100cd58#64 }
def r15 (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra13 s B, mem := Mr5 s B, sp := B, pstate := Q812C.flog 0#64, pc := 0x100cd5c#64 }
/-- The state after the prologue (at `0x100cd60`). -/
def rE (s : State) (B : BitVec 64) : State :=
  { s with regs := Ra13 s B, mem := Mr5 s B, sp := B, pstate := Q812C.flog 0#64, pc := 0x100cd60#64 }

theorem ra13_read (s : State) (B : BitVec 64) (i : BitVec 5) :
    (Ra13 s B).read i =
      if i = 1#5 then 0#64 else if i = 0#5 then 0x7fffffffffffeffe#64
      else if i = 19#5 then s.regs.read 0 else if i = 21#5 then s.regs.read 1
      else if i = 29#5 then B else s.regs.read i := by
  simp only [Ra13, Ra9, Ra8, Ra7, Ra4, Ra2, rd_wr]
  by_cases h1 : i = 1#5
  · simp [h1]
  by_cases h0 : i = 0#5
  · simp [h0]
  by_cases h19 : i = 19#5
  · simp [h19]
  by_cases h21 : i = 21#5
  · simp [h21]
  simp [h1, h0, h19, h21]

/-- What the prologue uses of an entry state. -/
structure PH (lo : BitVec 64) (s : State) : Prop where
  st : StackOk lo heapStackNeed s
  al : s.sp.toNat % 16 = 0
  dit : s.dit = true
  run : s.status = .Running
  code : Q772.Code s.mem
  pc : s.pc = 0x100cd20#64
  x0 : s.regs.read 0 ≠ 0#64
  a15 : s.regs.read 0 &&& 0xf#64 = 0#64
  x1 : (s.regs.read 1).toNat ≤ 0x7fffffffffffeffe
  ra : (s.regs.read 30).toNat < 0x100b238

theorem good_of {S : Bool → State} {M : Bool → Memory} (hm : ∀ b, (S b).mem = M b)
    (hc : ∀ b, Q772.Code (M b)) (hr : ∀ b, (S b).status = .Running) (hd : ∀ b, (S b).dit = true) :
    Q772.Good S := fun b => ⟨by rw [hm b]; exact hc b, hr b, hd b⟩

theorem prologue {k : State → State} {lo : BitVec 64} {s : Bool → State}
    {Q : (Bool → State) → Prop} (h : ∀ b, PH lo (s b)) {B : BitVec 64}
    (hB : ∀ b, Q812W2.Bp (s b) = B)
    (H : TR k s (fun b => rE (s b) B) Q) : TR k s s Q := by
  have hb := fun b => Q812W2.bp_toNat (h b).st
  have hle : ∀ b, B.toNat ≤ (s b).sp.toNat := fun b => by have := hb b; rw [hB b] at this; omega
  have hal : ∀ b, B.toNat % 16 = 0 := fun b => by
    have := hb b; have := (h b).al; rw [hB b] at *; omega
  have hra := fun b => (h b).ra
  have hW := fun b => wrote_Mr (h b).st (hB b)
  have hIsRw : ∀ b a, stackBelow lo (s b).sp a → IsRw (s b).mem a :=
    fun b a h' => ((h b).st.2.2 a h').1
  have hc1 : ∀ b, Q772.Code (Mr1 (s b) B) := fun b => Q812W2.code_wrote (h b).code (hW b).1 (hIsRw b)
  have hc2 : ∀ b, Q772.Code (Mr2 (s b) B) := fun b => Q812W2.code_wrote (h b).code (hW b).2.1 (hIsRw b)
  have hc3 : ∀ b, Q772.Code (Mr3 (s b) B) :=
    fun b => Q812W2.code_wrote (h b).code (hW b).2.2.1 (hIsRw b)
  have hc4 : ∀ b, Q772.Code (Mr4 (s b) B) :=
    fun b => Q812W2.code_wrote (h b).code (hW b).2.2.2.1 (hIsRw b)
  have hc5 : ∀ b, Q772.Code (Mr5 (s b) B) :=
    fun b => Q812W2.code_wrote (h b).code (hW b).2.2.2.2 (hIsRw b)
  have st : ∀ b o, o + 8 ≤ 0x50 → Q772.InSet (stackBelow lo (s b).sp) (B + BitVec.ofNat 64 o) 8 :=
    fun b o ho => bset (h b).st _ o (by rw [bo (h b).st (hB b) o (by omega), hB b]) ho
  have st0 : ∀ b, Q772.InSet (stackBelow lo (s b).sp) B 8 :=
    fun b => bset (h b).st _ 0 (by rw [hB b]; rfl) (by omega)
  have rw0 : ∀ b, Q772.RwN (s b).mem B 8 := fun b => Q812W2.rw_of (h b).st (st0 b)
  have rwo : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (s b).mem (B + BitVec.ofNat 64 o) 8 :=
    fun b o ho => Q812W2.rw_of (h b).st (st b o ho)
  have e0 : ∀ b, (s b).sp + 0xffffffffffffffb0#64 = B := hB
  have a8 : ∀ (x : BitVec 64) (o : Nat), x + BitVec.ofNat 64 o + 8#64 = x + BitVec.ofNat 64 (o + 8) :=
    fun x o => by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega
  -- b __libc_realloc
  refine cst 0x100cd20#64 0xbd20 (.b 4#64) [] (fun b => r1 (s b)) rfl
    (fun b => ⟨(h b).code, (h b).run, (h b).dit⟩) (fun b => (h b).pc) hra (fun _ => Nat.le_refl _)
    (fun b => by rw [Q812W2.x_b, (h b).pc]; rfl) (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl)
    Q772.clean_nil ?_
  -- stp x29, x30, [sp, #-0x50]!
  refine cst 0x100cd24#64 0xbd24
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffb0#64))
    [.memWrite B 8, .memWrite (B + 8#64) 8] (fun b => r2 (s b) B) rfl
    (fun b => ⟨(h b).code, (h b).run, (h b).dit⟩) (fun _ => rfl) hra (fun _ => Nat.le_refl _)
    (fun b => by
      have e1 : (r1 (s b)).sp + 0xffffffffffffffb0#64 = B := e0 b
      have m1 : (r1 (s b)).mem = (s b).mem := rfl
      rw [Q812W2.x_stpPre (r1 (s b)) _ (Q812W2.spAl _ (h b).al) (by rw [e1, m1]; exact rw0 b)
        (by rw [e1, m1]; exact rwo b 8 (by omega)), e1, m1]
      unfold r1 r2 Mr1; rfl)
    (fun b => by
      have e1 : (r1 (s b)).sp + 0xffffffffffffffb0#64 = B := e0 b
      have m1 : (r1 (s b)).mem = (s b).mem := rfl
      rw [Q812W2.e_stpPre (r1 (s b)) (r2 (s b) B) _ (h b).dit (Q812W2.spAl _ (h b).al)
        (by rw [e1, m1]; exact rw0 b) (by rw [e1, m1]; exact rwo b 8 (by omega)), e1])
    (Q772.clean_write2 _ _ _ _) ?_
  -- mov x29, sp
  refine cst 0x100cd28#64 0xbd28 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) []
    (fun b => r3 (s b) B) rfl
    (good_of (S := fun b => r2 (s b) B) (fun _ => rfl) hc1 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle (fun b => by rw [Q812W2.x_movsp]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- stp x21, x22, [sp, #0x20]
  have rw20 : ∀ b, Q772.RwN (Mr1 (s b) B) (B + 0x20#64) 8 := fun b =>
    (hW b).1.rwN (rwo b 0x20 (by omega))
  have rw28 : ∀ b, Q772.RwN (Mr1 (s b) B) (B + 0x20#64 + 8#64) 8 := fun b => by
    rw [a8]; exact (hW b).1.rwN (rwo b 0x28 (by omega))
  refine cst 0x100cd2c#64 0xbd2c (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64))
    [.memWrite (B + 0x20#64) 8, .memWrite (B + 0x20#64 + 8#64) 8] (fun b => r4 (s b) B) rfl
    (good_of (S := fun b => r3 (s b) B) (fun _ => rfl) hc1 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by
      rw [Q812W2.x_stp (r3 (s b) B) 21#5 22#5 0x20#64 (Q812W2.spAl _ (hal b)) (rw20 b) (rw28 b) rfl rfl]
      unfold r3 r4 Mr2
      simp only [Ra2, rd_wr]
      rw [a8]; rfl)
    (fun b => Q812W2.e_stp (r3 (s b) B) (r4 (s b) B) 21#5 22#5 0x20#64 (h b).dit
      (Q812W2.spAl _ (hal b)) (rw20 b) (rw28 b))
    (Q772.clean_write2 _ _ _ _) ?_
  -- mov x21, x1
  refine cst 0x100cd30#64 0xbd30 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 1#5) .LSL 0) []
    (fun b => r5 (s b) B) rfl
    (good_of (S := fun b => r4 (s b) B) (fun _ => rfl) hc2 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by rw [Q812W2.x_movx _ 21#5 1#5 rfl rfl]; unfold r4 r5 Ra4; simp only [Ra2, rd_wr]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- cbz x0 (not taken)
  refine cst 0x100cd34#64 0xbd34 (.cbz .W64 false (.gpr 0#5) 0x4c#64) []
    (fun b => r6 (s b) B) rfl
    (good_of (S := fun b => r5 (s b) B) (fun _ => rfl) hc2 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by
      rw [x_cbzN _ 0#5 _ rfl (by show (Ra4 (s b) B).read 0 ≠ _; simp only [Ra4, Ra2, rd_wr]; exact (h b).x0)]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- stp x19, x20, [sp, #0x10]
  have rw10 : ∀ b, Q772.RwN (Mr2 (s b) B) (B + 0x10#64) 8 := fun b =>
    (hW b).2.1.rwN (rwo b 0x10 (by omega))
  have rw18 : ∀ b, Q772.RwN (Mr2 (s b) B) (B + 0x10#64 + 8#64) 8 := fun b => by
    rw [a8]; exact (hW b).2.1.rwN (rwo b 0x18 (by omega))
  refine cst 0x100cd38#64 0xbd38 (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64))
    [.memWrite (B + 0x10#64) 8, .memWrite (B + 0x10#64 + 8#64) 8] (fun b => r7 (s b) B) rfl
    (good_of (S := fun b => r6 (s b) B) (fun _ => rfl) hc2 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by
      rw [Q812W2.x_stp (r6 (s b) B) 19#5 20#5 0x10#64 (Q812W2.spAl _ (hal b)) (rw10 b) (rw18 b) rfl rfl]
      unfold r6 r7 Mr3
      simp only [Ra4, Ra2, rd_wr]
      rw [a8]; rfl)
    (fun b => Q812W2.e_stp (r6 (s b) B) (r7 (s b) B) 19#5 20#5 0x10#64 (h b).dit
      (Q812W2.spAl _ (hal b)) (rw10 b) (rw18 b))
    (Q772.clean_write2 _ _ _ _) ?_
  -- mov x19, x0
  refine cst 0x100cd3c#64 0xbd3c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) []
    (fun b => r8 (s b) B) rfl
    (good_of (S := fun b => r7 (s b) B) (fun _ => rfl) hc3 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by rw [Q812W2.x_movx _ 19#5 0#5 rfl rfl]; unfold r7 r8 Ra7; simp only [Ra4, Ra2, rd_wr]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- movn x0, #0x1001
  refine cst 0x100cd40#64 0xbd40 (.moveWide .W64 .MOVN (.gpr 0#5) 0x1001#16 0) []
    (fun b => r9 (s b) B) rfl
    (good_of (S := fun b => r8 (s b) B) (fun _ => rfl) hc3 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by rw [x_movn]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- movk x0, #0x7fff, lsl #48
  refine cst 0x100cd44#64 0xbd44 (.moveWide .W64 .MOVK (.gpr 0#5) 0x7fff#16 48) []
    (fun b => r10 (s b) B) rfl
    (good_of (S := fun b => r9 (s b) B) (fun _ => rfl) hc3 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by rw [x_movk _ (by show (Ra8 (s b) B).read 0 = _; simp only [Ra8, rd_wr]; rfl)]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- cmp x1, x0
  refine cst 0x100cd48#64 0xbd48 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0) []
    (fun b => r11 (s b) B) rfl
    (good_of (S := fun b => r10 (s b) B) (fun _ => rfl) hc3 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by
      rw [x_cmp64 _ 1#5 0#5 rfl rfl]
      unfold r10 r11 fK; simp only [Ra9, Ra8, Ra7, Ra4, Ra2, rd_wr]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- b.hi (not taken)
  refine cst 0x100cd4c#64 0xbd4c (.bCond .HI 0x290#64) [] (fun b => r12 (s b) B) rfl
    (good_of (S := fun b => r11 (s b) B) (fun _ => rfl) hc3 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by
      rw [x_bcN _ _ _ (by
        show ConditionHolds .HI (fK (s b)) = false
        unfold fK; rw [c_hi64]; simp; have := (h b).x1; omega)]
      rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- stp x23, x24, [sp, #0x30]
  have rw30 : ∀ b, Q772.RwN (Mr3 (s b) B) (B + 0x30#64) 8 := fun b =>
    (hW b).2.2.1.rwN (rwo b 0x30 (by omega))
  have rw38 : ∀ b, Q772.RwN (Mr3 (s b) B) (B + 0x30#64 + 8#64) 8 := fun b => by
    rw [a8]; exact (hW b).2.2.1.rwN (rwo b 0x38 (by omega))
  refine cst 0x100cd50#64 0xbd50 (.stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64))
    [.memWrite (B + 0x30#64) 8, .memWrite (B + 0x30#64 + 8#64) 8] (fun b => r13 (s b) B) rfl
    (good_of (S := fun b => r12 (s b) B) (fun _ => rfl) hc3 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by
      rw [Q812W2.x_stp (r12 (s b) B) 23#5 24#5 0x30#64 (Q812W2.spAl _ (hal b)) (rw30 b) (rw38 b) rfl rfl]
      unfold r12 r13 Mr4
      simp only [Ra9, Ra8, Ra7, Ra4, Ra2, rd_wr]
      rw [a8]; rfl)
    (fun b => Q812W2.e_stp (r12 (s b) B) (r13 (s b) B) 23#5 24#5 0x30#64 (h b).dit
      (Q812W2.spAl _ (hal b)) (rw30 b) (rw38 b))
    (Q772.clean_write2 _ _ _ _) ?_
  -- ands x1, x19, #15
  refine cst 0x100cd54#64 0xbd54 (.logicalImm .W64 .ANDS (.gpr 1#5) (.gpr 19#5) 0xf#64) []
    (fun b => r14 (s b) B) rfl
    (good_of (S := fun b => r13 (s b) B) (fun _ => rfl) hc4 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by
      rw [x_ands15]
      have e : (r13 (s b) B).regs.read 19 &&& 0xf#64 = 0#64 := by
        show (Ra9 (s b) B).read 19 &&& 0xf#64 = 0#64
        simp only [Ra9, Ra8, Ra7, rd_wr]; exact (h b).a15
      rw [e]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- stp x25, x26, [sp, #0x40]
  have rw40 : ∀ b, Q772.RwN (Mr4 (s b) B) (B + 0x40#64) 8 := fun b =>
    (hW b).2.2.2.1.rwN (rwo b 0x40 (by omega))
  have rw48 : ∀ b, Q772.RwN (Mr4 (s b) B) (B + 0x40#64 + 8#64) 8 := fun b => by
    rw [a8]; exact (hW b).2.2.2.1.rwN (rwo b 0x48 (by omega))
  refine cst 0x100cd58#64 0xbd58 (.stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64))
    [.memWrite (B + 0x40#64) 8, .memWrite (B + 0x40#64 + 8#64) 8] (fun b => r15 (s b) B) rfl
    (good_of (S := fun b => r14 (s b) B) (fun _ => rfl) hc4 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by
      rw [Q812W2.x_stp (r14 (s b) B) 25#5 26#5 0x40#64 (Q812W2.spAl _ (hal b)) (rw40 b) (rw48 b) rfl rfl]
      unfold r14 r15 Mr5
      simp only [Ra13, Ra9, Ra8, Ra7, Ra4, Ra2, rd_wr]
      rw [a8]; rfl)
    (fun b => Q812W2.e_stp (r14 (s b) B) (r15 (s b) B) 25#5 26#5 0x40#64 (h b).dit
      (Q812W2.spAl _ (hal b)) (rw40 b) (rw48 b))
    (Q772.clean_write2 _ _ _ _) ?_
  -- b.ne (not taken)
  refine cst 0x100cd5c#64 0xbd5c (.bCond .NE 0x64#64) [] (fun b => rE (s b) B) rfl
    (good_of (S := fun b => r15 (s b) B) (fun _ => rfl) hc5 (fun b => (h b).run) (fun b => (h b).dit))
    (fun _ => rfl) hra hle
    (fun b => by rw [x_bcN _ _ _ (by show ConditionHolds .NE (Q812C.flog 0#64) = false; rfl)]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil H

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the frame, the entry facts, the state after the prologue

`RI env p s u ex fr`: the state `u` runs inside `realloc`'s frame (entered at `s`, base
`Q812W2.Bp s = s.sp - 0x50`): the ten saved registers (`x29 x30 x19`–`x26`) at the frame, `x27`,
`x28` kept, `x29` the frame base, memory changed only in the call's footprint (with the extra bytes
`ex`), permissions of `others` and of the live blocks (except `fr`) kept, the environment kept.
`EB`: `realloc`'s entry facts in one run (`HeapReallocOk`'s precondition, `RPre`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (LC upd rd_wr TR cst)

/-! ## `HeapReallocOk`'s pre- and postcondition -/

/-- `realloc`'s precondition (`HeapReallocOk`). -/
def RPre (env : HeapEnv) (p : HeapArgs) (s : State) : Prop :=
  HeapCallPre MInv_v2 env p s ∧
  (∃ e, blockAt p.L p.idx = some e ∧ s.regs.read 0 = e.1 ∧
    ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a) ∧
  ¬ p.sec.regs 1 ∧ s.regs.read 1 = BitVec.ofNat 64 p.req ∧ 1 ≤ p.req ∧ p.req ≤ p.R ∧
  mallocPhysCost p.req ≤ p.b ∧ mapCountCost p.req + 4 ≤ p.n ∧ mapByteCost p.req ≤ p.t

/-- The secrets inside `realloc` (and at its return): `heapSecOut`. -/
abbrev Sx (p : HeapArgs) (s : State) : Secrets := heapSecOut p s

/-! ## Facts about the environment (as in `Q812C`) -/

theorem envKept_trans {a b c : State} (h1 : EnvKept a b) (h2 : EnvKept b c) : EnvKept a c :=
  ⟨h2.1.trans h1.1, fun x hx => ⟨(h2.2.1 x hx).1.trans (h1.2.1 x hx).1,
    (h2.2.1 x hx).2.trans (h1.2.1 x hx).2⟩, fun x hx => (h2.2.2 x hx).trans (h1.2.2 x hx)⟩

theorem wimg {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  unfold InWritableImage InRange at h; unfold InImage InRange
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  have e3 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e4 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  rw [e3, e4] at h; rw [e2]; omega

theorem envOk_kept {a b : State} (h : EnvOk a) (k : EnvKept a b) : EnvOk b :=
  ⟨k.1.trans h.1, fun x hx => Q772.isRw_congr ⟨(k.2.1 x (wimg hx)).1, (k.2.1 x (wimg hx)).2⟩
    (h.2.1 x hx), fun x hx => (k.2.2 x (Or.inr (Or.inr (Or.inl hx)))).trans (h.2.2 x hx)⟩

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  unfold InErrno InRange at h; unfold InImage InRange
  have e1 : errnoAddr.toNat = 0x10110ac := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

theorem rlt {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State}
    (h : MInv_v2 env L R b n t s) : R < 2 ^ 48 := by
  obtain ⟨st, rs, -, -, -, -, -, -, -, -, hacct, -⟩ := h
  obtain ⟨Bh, Nh, Th, I0, T0, ivs, -, -, -, -, -, -, -, hva, -⟩ := hacct
  unfold HeapVaFits VaFits maxMapBytes at hva
  have hp : R + 20 ≤ Arm64.pageAlignUp (R + 20) := by
    simp only [Arm64.pageAlignUp, Arm64.PAGE_SIZE]; omega
  have hM0 := Nat.le_max_left (Arm64.pageAlignUp (R + 20) + 2 ^ 16)
    (2 ^ 12 * (Nh + vaReserveCount + 2) + 2 ^ 21)
  generalize max (Arm64.pageAlignUp (R + 20) + 2 ^ 16) (2 ^ 12 * (Nh + vaReserveCount + 2) + 2 ^ 21)
    = M at hva hM0
  have hM : R + 20 ≤ M := by omega
  have : M ≤ (I0 + (Nh + vaReserveCount) + 1) * M := Nat.le_mul_of_pos_left M (by omega)
  omega

/-! ## Entry facts -/

theorem reallocSites_eq : returnSites reallocAddr = [0x1001b14#64, 0x10039e8#64] := by
  decide +kernel

theorem reallocSites_lt : ∀ r ∈ returnSites reallocAddr, r.toNat < 0x100b238 := by
  rw [reallocSites_eq]; intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide

/-- `realloc`'s entry facts in one run. -/
structure EB (env : HeapEnv) (p : HeapArgs) (s : State) : Prop where
  pc : s.pc = reallocAddr
  run : s.status = .Running
  ld : ImageLoaded s
  eok : EnvOk s
  dit : s.dit = true
  al : s.sp.toNat % 16 = 0
  ra : s.regs.read 30 ∈ returnSites reallocAddr
  pre : RPre env p s

theorem EB.st {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) :
    StackOk p.stackLo heapStackNeed s := h.pre.1.2.2.2.2.1

theorem EB.oth {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) :
    ∀ a, stackBelow p.stackLo s.sp a → env.others a := h.pre.1.2.2.2.2.2

theorem EB.mi {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) :
    MInv_v2 env p.L p.R p.b p.n p.t s := h.pre.1.1

/-- Both runs' entry facts. -/
structure C8 (env : HeapEnv) (p : HeapArgs) (s : Bool → State) : Prop where
  eb : ∀ b, EB env p (s b)
  l0 : Arm64Ct.LowEq p.sec (s false) (s true)

theorem C8.spe {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s) :
    ∀ b, (s b).sp = (s false).sp := by
  intro b; cases b
  · rfl
  · exact hc.l0.2.2.2.2.2.2.2.1.symm

/-- The block being reallocated. -/
theorem C8.blk {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s) :
    ∃ e, blockAt p.L p.idx = some e ∧ (∀ b, (s b).regs.read 0 = e.1) ∧
      ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a := by
  obtain ⟨e, he, h0, hs⟩ := (hc.eb false).pre.2.1
  refine ⟨e, he, fun b => ?_, hs⟩
  obtain ⟨e', he', h0', -⟩ := (hc.eb b).pre.2.1
  rw [he] at he'; cases he'; exact h0'

/-! ## The block in the pure state -/

/-- The slot of a live block `e` in a pure state `st` represented in memory. -/
structure Slot (st : MallocngState) (e : BitVec 64 × Nat) (g : GroupDesc) (idx aid off : Nat) :
    Prop where
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  hs : g.slots[idx]'hidx = .userAlloc aid e.2 off
  hp : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = e.1

theorem slot_of {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State} {i : Nat}
    {e : BitVec 64 × Nat} (h : MInv_v2 env L R b n t s) (he : blockAt L i = some e) :
    ∃ st rs, StateInv st ∧ MRep s st ∧ MSep env st rs ∧ MAbs st L ∧
      ∃ g idx aid off, Slot st e g idx aid off := by
  obtain ⟨st, rs, hsi, -, -, hrep, hsep, habs, -⟩ := h
  have hmem : e ∈ L := List.mem_of_getElem? he
  obtain ⟨g, hg, idx, hidx, aid, req, off, hs, he'⟩ :=
    mem_userBlocks ((List.Perm.mem_iff habs).1 hmem)
  refine ⟨st, rs, hsi, hrep, hsep, habs, g, idx, aid, off, ⟨hg, hidx, ?_, ?_⟩⟩
  · rw [hs, he']
  · rw [he']

/-- A live block lies at or above `2^16 + 4` (its header is in a mapped group). -/
theorem blk_ge {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State} {i : Nat}
    {e : BitVec 64 × Nat} (h : MInv_v2 env L R b n t s) (he : blockAt L i = some e) :
    2 ^ 16 + 4 ≤ e.1.toNat ∧ e.1.toNat % 16 = 0 := by
  obtain ⟨st, rs, hsi, hrep, hsep, habs, g, idx, aid, off, S⟩ := slot_of h he
  have N := Q812C.azn_of hsi hrep S.hg S.hidx S.hs
  rw [S.hp] at N
  have hwf := si_wf hsi g S.hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx S.hidx
  rw [S.hs] at hsl
  have hoff : 16 * off + e.2 + 4 ≤ g.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi S.hg S.hidx off (by omega)
  rw [S.hp] at hP
  have hidxl : idx ≤ g.lastIdx := by have := F.len; have := S.hidx; omega
  have hy : (16 + idx * g.stride + 16 * off - 4) < fpLen g := by
    have := F.fp; have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
    omega
  have hn : NIX g (16 + idx * g.stride + 16 * off - 4) := by
    intro k' hk' o r hsk hin
    have hb := F.slot k' hk' o r hsk
    rcases Nat.lt_trichotomy k' idx with hlt | heq | hgt
    · have := mul_succ_le (S := g.stride) hlt; omega
    · subst heq
      rw [S.hs] at hsk
      simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hsk
      omega
    · have := mul_succ_le (S := g.stride) hgt; omega
  have ht := (frame_noLive hsi hsep habs S.hg hy hn).2
  have h16 := (hsep.1 _ (Or.inl ht)).1
  have hb := F.bound
  rw [toNat_add_ofNat _ _ (by have := F.fp; omega)] at h16
  refine ⟨by omega, ?_⟩
  have := N.hP
  have e15 := congrArg BitVec.toNat this
  rw [BitVec.toNat_and] at e15
  simp only [BitVec.toNat_ofNat] at e15
  rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod] at e15
  simpa using e15

/-- The prologue's hypotheses from the entry facts. -/
theorem EB.ph {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) {e : BitVec 64 × Nat}
    (he : blockAt p.L p.idx = some e) (h0 : s.regs.read 0 = e.1) : PH p.stackLo s where
  st := h.st
  al := h.al
  dit := h.dit
  run := h.run
  code := Q772.code_of_loaded h.ld
  pc := h.pc
  x0 := by
    rw [h0]; intro hz
    have := (blk_ge h.mi he).1
    rw [hz] at this; simp at this
  a15 := by
    rw [h0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    simp only [BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using (blk_ge h.mi he).2
  x1 := by
    obtain ⟨-, hx1, -, hR, -⟩ := h.pre.2.2
    rw [hx1]
    have := rlt h.mi
    simp only [BitVec.toNat_ofNat]
    omega
  ra := reallocSites_lt _ h.ra

/-! ## The frame -/

open Q812W2 (Bp)

structure RI (env : HeapEnv) (p : HeapArgs) (s u : State) (ex fr : BitVec 64 → Prop) : Prop where
  run : u.status = .Running
  dit : u.dit = true
  ld : ImageLoaded u
  eok : EnvOk u
  ek : EnvKept s u
  sp : u.sp = Bp s
  m29 : u.mem.read64 (Bp s) = s.regs.read 29
  m30 : u.mem.read64 (Bp s + 8#64) = s.regs.read 30
  m19 : u.mem.read64 (Bp s + 0x10#64) = s.regs.read 19
  m20 : u.mem.read64 (Bp s + 0x18#64) = s.regs.read 20
  m21 : u.mem.read64 (Bp s + 0x20#64) = s.regs.read 21
  m22 : u.mem.read64 (Bp s + 0x28#64) = s.regs.read 22
  m23 : u.mem.read64 (Bp s + 0x30#64) = s.regs.read 23
  m24 : u.mem.read64 (Bp s + 0x38#64) = s.regs.read 24
  m25 : u.mem.read64 (Bp s + 0x40#64) = s.regs.read 25
  m26 : u.mem.read64 (Bp s + 0x48#64) = s.regs.read 26
  rcs : ∀ i : BitVec 5, 27 ≤ i.toNat → i.toNat ≤ 28 → u.regs.read i = s.regs.read i
  r29 : u.regs.read 29 = Bp s
  vl : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (u.vregs.read i).extractLsb' 0 64 = (s.vregs.read i).extractLsb' 0 64
  mf : MemFrame (HeapCallFp env p.L p.stackLo s ex) s u
  pk : PermKept (fun a => env.others a ∨ (InLive p.L a ∧ ¬ fr a)) s u
  os : u.os.brkStart = s.os.brkStart ∧ u.os.fs = s.os.fs ∧ u.os.trace = s.os.trace ∧
    u.os.sigActions = s.os.sigActions ∧ u.os.sigAltStack = s.os.sigAltStack ∧
    u.os.sigMask = s.os.sigMask ∧ u.os.sigPending = s.os.sigPending

theorem imageLoaded_mem {u u' : State} (h : u'.mem = u.mem) (hl : ImageLoaded u) :
    ImageLoaded u' := by
  unfold ImageLoaded at *; rw [h]; exact hl

theorem envOk_mem {u u' : State} (hm : u'.mem = u.mem) (ht : u'.tpidrEl0 = u.tpidrEl0)
    (h : EnvOk u) : EnvOk u' := by
  unfold EnvOk at *; rw [hm, ht]; exact h

theorem envKept_mem {s u u' : State} (hm : u'.mem = u.mem) (ht : u'.tpidrEl0 = u.tpidrEl0)
    (h : EnvKept s u) : EnvKept s u' := by
  unfold EnvKept at *; rw [hm, ht]; exact h

/-- Same memory, stack pointer, status, DIT, thread pointer, vector registers, OS state and
registers `x27`–`x29`. -/
theorem RI.same {env : HeapEnv} {p : HeapArgs} {s u u' : State} {ex fr : BitVec 64 → Prop}
    (h : RI env p s u ex fr)
    (hm : u'.mem = u.mem) (hsp : u'.sp = u.sp) (hst : u'.status = u.status) (hd : u'.dit = u.dit)
    (ht : u'.tpidrEl0 = u.tpidrEl0) (hv : u'.vregs = u.vregs) (ho : u'.os = u.os)
    (hr : ∀ i : BitVec 5, 27 ≤ i.toNat → i.toNat ≤ 29 → u'.regs.read i = u.regs.read i) :
    RI env p s u' ex fr := by
  refine ⟨by rw [hst]; exact h.run, by rw [hd]; exact h.dit, imageLoaded_mem hm h.ld,
    envOk_mem hm ht h.eok, envKept_mem hm ht h.ek, by rw [hsp]; exact h.sp,
    by rw [hm]; exact h.m29, by rw [hm]; exact h.m30, by rw [hm]; exact h.m19,
    by rw [hm]; exact h.m20, by rw [hm]; exact h.m21, by rw [hm]; exact h.m22,
    by rw [hm]; exact h.m23, by rw [hm]; exact h.m24, by rw [hm]; exact h.m25,
    by rw [hm]; exact h.m26,
    fun i h1 h2 => by rw [hr i h1 (by omega)]; exact h.rcs i h1 h2,
    by rw [hr 29 (by decide) (by decide)]; exact h.r29,
    fun i h1 h2 => by rw [hv]; exact h.vl i h1 h2, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rw [hm]; exact h.mf a ha
  · rw [hm]; exact h.pk a ha
  · rw [ho]; exact h.os

theorem RI.rv {env : HeapEnv} {p : HeapArgs} {s E u : State} {ex fr : BitVec 64 → Prop}
    (h : RI env p s E ex fr) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Option PState} (hr : RV E u X v dom ps) : RI env p s u ex fr :=
  h.same hr.mem hr.sp hr.status hr.dit hr.tp hr.vregs hr.os (fun i h1 _ => hr.nd i (fun hi => by
    have := hr.dl i hi; omega))

/-! ## After the prologue -/

theorem lowEq_E {p : HeapArgs} {s : Bool → State} {B : BitVec 64}
    (hl : Arm64Ct.LowEq p.sec (s false) (s true)) (h0 : ¬ p.sec.regs 0) (h1 : ¬ p.sec.regs 1)
    (hW : ∀ b, Q772.Wrote (stackBelow p.stackLo (s b).sp) (s b).mem (Mr5 (s b) B))
    (hspe : ∀ b, (s b).sp = (s false).sp) :
    Arm64Ct.LowEq (Sx p (s false)) (rE (s false) B) (rE (s true) B) := by
  obtain ⟨hr0, hv0, hh0, hf0, hp0, hm0, hb0, hsp0, -, htp0, hfp0, hd0, he0, hs0, ho0⟩ := hl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun hf => absurd trivial hf,
    fun a => ?_, fun a => ?_, fun a ha => ?_, rfl, rfl, htp0, hfp0, hd0, he0, hs0, ho0⟩
  · show (Ra13 (s false) B).read i = (Ra13 (s true) B).read i
    rw [ra13_read, ra13_read]
    split
    · rfl
    split
    · rfl
    split
    · exact hr0 0 h0
    split
    · exact hr0 1 h1
    split
    · rfl
    exact hr0 i (fun h => hi (Or.inl h))
  · exact hv0 i (fun h => hi (Or.inl h))
  · exact absurd trivial hi
  · show (Mr5 (s false) B).perm a = (Mr5 (s true) B).perm a
    rw [(hW false).perm, (hW true).perm]; exact hp0 a
  · show (Mr5 (s false) B).vmMeta a = (Mr5 (s true) B).vmMeta a
    rw [(hW false).vm, (hW true).vm]; exact hm0 a
  · show (Mr5 (s false) B).read8 a = (Mr5 (s true) B).read8 a
    have ha' : ¬ (p.sec.mem a ∨ stackBelow p.stackLo (s false).sp a) := ha
    rw [(hW false).rd a (fun h => ha' (Or.inr h)),
      (hW true).rd a (fun h => ha' (Or.inr (by rw [← hspe true]; exact h)))]
    exact hb0 a (fun h => ha' (Or.inl h))

theorem ri_E {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) {B : BitVec 64}
    (hB : Bp s = B) : RI env p s (rE s B) (fun _ => False) (fun _ => False) := by
  have hS := h.st
  have hW := (wrote_Mr hS hB).2.2.2.2
  have rd := mr_reads hS hB
  have hni : ∀ a, stackBelow p.stackLo s.sp a → ¬ InImage a := fun a ha => (hS.2.2 a ha).2
  have hek : EnvKept s (rE s B) :=
    ⟨rfl, fun a _ => ⟨hW.perm a, hW.vm a⟩,
      fun a ha => hW.rd a (fun hb => hni a hb (Q812W2.img_frozen ha))⟩
  subst hB
  refine ⟨h.run, h.dit, Q812W2.imageLoaded_of (s' := rE s (Bp s)) h.ld hW (fun x hx => hS.2.2 x hx),
    envOk_kept h.eok hek, hek, rfl, rd.1, rd.2.1, rd.2.2.1, rd.2.2.2.1, rd.2.2.2.2.1,
    rd.2.2.2.2.2.1, rd.2.2.2.2.2.2.1, rd.2.2.2.2.2.2.2.1, rd.2.2.2.2.2.2.2.2.1,
    rd.2.2.2.2.2.2.2.2.2, fun i h1 h2 => ?_, ?_, fun _ _ _ => rfl, fun a ha => ?_, fun a _ => ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · show (Ra13 s (Bp s)).read i = _
    rw [ra13_read, if_neg (by rintro rfl; simp at h1), if_neg (by rintro rfl; simp at h1),
      if_neg (by rintro rfl; simp at h1), if_neg (by rintro rfl; simp at h1),
      if_neg (by rintro rfl; simp at h2)]
  · show (Ra13 s (Bp s)).read 29 = _; rw [ra13_read]; rfl
  · refine ⟨hW.perm a, hW.vm a, hW.rd a (fun hb => ha (Or.inr (Or.inr (Or.inl hb))))⟩
  · exact ⟨hW.perm a, hW.vm a⟩

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: leaving the frame

`RF env p s E e ptr`: a base state `E` inside `realloc`'s frame with `HeapReallocOk`'s conclusion
about the returned block `ptr` (the old block `e` released). `ld2`: `ldp x23, x24, [sp, #0x30];
ldp x25, x26, [sp, #0x40]`. `exitTail`: `mov x0, x20; ldp x19, x20; ldp x21, x22;
ldp x29, x30, [sp], #0x50; ret` at `0x100cfb8`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

/-- A frame doubleword is read-write in a state inside the frame. -/
theorem RI.frw {env : HeapEnv} {p : HeapArgs} {s u : State} {ex fr : BitVec 64 → Prop}
    (h : RI env p s u ex fr) (hS : StackOk p.stackLo heapStackNeed s)
    (hoth : ∀ a, stackBelow p.stackLo s.sp a → env.others a)
    (x : BitVec 64) (o : Nat) (hx : x.toNat = (Bp s).toNat + o) (ho : o + 8 ≤ 0x50) :
    Q772.RwN u.mem x 8 := fun i hi => by
  have hb := bset hS x o hx ho i hi
  exact Q772.isRw_congr (h.pk _ (Or.inl (hoth _ hb))) (hS.2.2 _ hb).1

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem a8' (x : BitVec 64) (o : Nat) : x + BitVec.ofNat 64 o + 8#64 = x + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega

/-- The state before the tail: at `X`, memory, stack pointer and the rest as at the base `E`,
`x20 = ptr`, `x23`–`x26` restored, `x27`–`x29` as at `E`. -/
structure ZS (s E Z : State) (X ptr : BitVec 64) : Prop where
  pc : Z.pc = X
  mem : Z.mem = E.mem
  sp : Z.sp = E.sp
  status : Z.status = E.status
  dit : Z.dit = E.dit
  tp : Z.tpidrEl0 = E.tpidrEl0
  vregs : Z.vregs = E.vregs
  fpsr : Z.fpsr = E.fpsr
  excl : Z.exclFails = E.exclFails
  os : Z.os = E.os
  r20 : Z.regs.read 20 = ptr
  rcs : ∀ i : BitVec 5, 23 ≤ i.toNat → i.toNat ≤ 26 → Z.regs.read i = s.regs.read i
  rhi : ∀ i : BitVec 5, 27 ≤ i.toNat → i.toNat ≤ 29 → Z.regs.read i = E.regs.read i

/-- `u`'s registers with `x0 := ptr` and `x19 x20 x21 x22 x29 x30` reloaded from `s`. -/
def Rx (u s : State) (ptr : BitVec 64) : RegFile :=
  ((((((u.regs.write 0 ptr).write 19 (s.regs.read 19)).write 20 (s.regs.read 20)).write 21
    (s.regs.read 21)).write 22 (s.regs.read 22)).write 29 (s.regs.read 29)).write 30 (s.regs.read 30)

theorem rx_read (u s : State) (ptr : BitVec 64) (i : BitVec 5) :
    (Rx u s ptr).read i =
      if i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 29#5 ∨ i = 30#5 then s.regs.read i
      else if i = 0#5 then ptr else u.regs.read i := by
  simp only [Rx, rd_wr]
  by_cases h30 : i = 30#5
  · subst h30; simp
  by_cases h29 : i = 29#5
  · subst h29; simp
  by_cases h22 : i = 22#5
  · subst h22; simp
  by_cases h21 : i = 21#5
  · subst h21; simp
  by_cases h20 : i = 20#5
  · subst h20; simp
  by_cases h19 : i = 19#5
  · subst h19; simp
  simp [h30, h29, h22, h21, h20, h19]

theorem lowEq_upd {S : Secrets} {u₁ u₂ : State} (hl : Arm64Ct.LowEq S u₁ u₂) (r₁ r₂ : RegFile)
    (hr : ∀ i, ¬ S.regs i → r₁.read i = r₂.read i) (sp pc : BitVec 64) :
    Arm64Ct.LowEq S { u₁ with regs := r₁, sp := sp, pc := pc } { u₂ with regs := r₂, sp := sp, pc := pc } := by
  obtain ⟨-, a1, a2, a3, a4, a5, a6, -, -, a9⟩ := hl
  exact ⟨hr, a1, a2, a3, a4, a5, a6, rfl, rfl, a9⟩

/-- The states of `exitTail`. -/
def eT1 (s Z : Bool → State) (ptr : BitVec 64) : Bool → State := fun b =>
  { Z b with regs := (Z b).regs.write 0 ptr, pc := 0x100cfbc#64 }
def eT2 (s Z : Bool → State) (ptr : BitVec 64) : Bool → State := fun b => { Z b with
  regs := (((Z b).regs.write 0 ptr).write 19 ((s b).regs.read 19)).write 20 ((s b).regs.read 20),
  pc := 0x100cfc0#64 }
def eT3 (s Z : Bool → State) (ptr : BitVec 64) : Bool → State := fun b => { Z b with
  regs := (((((Z b).regs.write 0 ptr).write 19 ((s b).regs.read 19)).write 20
    ((s b).regs.read 20)).write 21 ((s b).regs.read 21)).write 22 ((s b).regs.read 22),
  pc := 0x100cfc4#64 }
def eT4 (s Z : Bool → State) (ptr : BitVec 64) : Bool → State := fun b =>
  { Z b with regs := Rx (Z b) (s b) ptr, sp := (s b).sp, pc := 0x100cfc8#64 }
def eT5 (s Z : Bool → State) (ptr : BitVec 64) : Bool → State := fun b =>
  { Z b with regs := Rx (Z b) (s b) ptr, sp := (s b).sp, pc := (s b).regs.read 30 }

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: nested calls inside the frame, and the `__libc_malloc_impl` call

`RI.after`: the frame facts survive a call that returns by AAPCS64 and writes only its footprint
(below the frame). `callImpl`: `bl __libc_malloc_impl` at `0x100cf88` with `x0 = req`, by
`ChachaPolyCt.minv_mallocImplZOk_nested`; at the return `0x100cf8c` the new block is fresh and
`MInv_v2` holds with it appended.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

theorem memcpy_site : (0x100cfa8#64 : BitVec 64) ∈ returnSites memcpyAddr := by decide +kernel

theorem ncs' {u : State} {pcv r : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (h30 : u.regs.read 30 = r) (hne : pcv ≠ r) : ¬ Arm64Ct.CallStop u u := by
  rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
  · rw [hpc, h30] at h1; exact hne h1
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1

theorem x_bl (u : State) (off : BitVec 64) :
    execInstPure (.bl off) u = { u with regs := u.regs.write 30 (u.pc + 4#64), pc := u.pc + off } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.setPC]

theorem lowEq_wr {S : Secrets} {u₁ u₂ : State} (hl : Arm64Ct.LowEq S u₁ u₂) (d : BitVec 5)
    (x X' : BitVec 64) :
    Arm64Ct.LowEq S { u₁ with regs := u₁.regs.write d x, pc := X' }
      { u₂ with regs := u₂.regs.write d x, pc := X' } := by
  obtain ⟨hr0, rest⟩ := hl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, a9⟩ := rest
  refine ⟨fun i hi => ?_, a1, a2, a3, a4, a5, a6, a7, rfl, a9⟩
  show (u₁.regs.write d x).read i = (u₂.regs.write d x).read i
  rw [rd_wr, rd_wr]
  split
  · rfl
  · exact hr0 i hi

/-- Both runs inside the frame give the common facts `LC`. -/
theorem RI.lc {env : HeapEnv} {p : HeapArgs} {s E : Bool → State} {ex fr : BitVec 64 → Prop}
    (hc : C8 env p s) (h : ∀ b, RI env p (s b) (E b) ex fr) : LC s E :=
  ⟨fun b => Q772.code_of_loaded (h b).ld, fun b => (h b).run, fun b => (h b).dit,
    fun b => reallocSites_lt _ (hc.eb b).ra,
    fun b => by rw [(h b).sp]; have := Q812W2.bp_toNat (hc.eb b).st; omega⟩

/-- A frame doubleword is unchanged by a call that writes nothing at or above `Bp s`. -/
theorem fb8 {lo : BitVec 64} {s T U : State} (hS : StackOk lo heapStackNeed s)
    (hU : ∀ a, stackBelow lo s.sp a → (Bp s).toNat ≤ a.toNat → U.mem.read8 a = T.mem.read8 a)
    (x : BitVec 64) (o : Nat) (hx : x.toNat = (Bp s).toNat + o) (ho : o + 8 ≤ 0x50) :
    U.mem.read64 x = T.mem.read64 x := by
  have hb := Q812W2.bp_toNat hS
  have h2 := hS.2.1
  refine Q812C.rd64_congr fun i hi => hU _ (bset hS x o hx ho i hi) ?_
  rw [Q772.toNat_add_of x i (by omega)]; omega

/-- The frame facts across a call with footprint `F` (inside `realloc`'s, below the frame). -/
theorem RI.after {env : HeapEnv} {p : HeapArgs} {s T U : State}
    {ex fr ex2 fr2 F A : BitVec 64 → Prop}
    (h : RI env p s T ex fr) (hS0 : StackOk p.stackLo heapStackNeed s)
    (habi : AbiReturn T U) (hmf : MemFrame F T U) (hpk : PermKept A T U)
    (hF : ∀ a, F a → HeapCallFp env p.L p.stackLo s ex2 a)
    (hFf : ∀ a, F a → stackBelow p.stackLo s.sp a → a.toNat < (Bp s).toNat)
    (hex : ∀ a, ex a → ex2 a) (hfr : ∀ a, fr a → fr2 a)
    (hA : ∀ a, env.others a ∨ (InLive p.L a ∧ ¬ fr2 a) → A a)
    (hld : ImageLoaded U) (hk : EnvKept T U) (hd : U.dit = T.dit)
    (hos : U.os.brkStart = T.os.brkStart ∧ U.os.fs = T.os.fs ∧ U.os.trace = T.os.trace ∧
      U.os.sigActions = T.os.sigActions ∧ U.os.sigAltStack = T.os.sigAltStack ∧
      U.os.sigMask = T.os.sigMask ∧ U.os.sigPending = T.os.sigPending) :
    RI env p s U ex2 fr2 := by
  obtain ⟨hst, -, hsp, hcs, hv⟩ := habi
  have hU : ∀ a, stackBelow p.stackLo s.sp a → (Bp s).toNat ≤ a.toNat →
      U.mem.read8 a = T.mem.read8 a :=
    fun a h1 h2 => (hmf a (fun hf => by have := hFf a hf h1; omega)).2.2
  have hb := Q812W2.bp_toNat hS0
  have h2 := hS0.2.1
  have f := fun x o hx ho => fb8 (T := T) (U := U) hS0 hU x o hx ho
  have eo := fun o ho => Q812W2.bpo hS0 o ho
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hos
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := h.os
  refine ⟨hst, by rw [hd]; exact h.dit, hld, envOk_kept h.eok hk, envKept_trans h.ek hk,
    by rw [hsp]; exact h.sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i h1 h2 => ?_, ?_,
    fun i h1 h2 => ?_, fun a ha => ?_, fun a ha => ?_,
    ⟨o1.trans q1, o2.trans q2, o3.trans q3, o4.trans q4, o5.trans q5, o6.trans q6, o7.trans q7⟩⟩
  · rw [f _ 0 (Nat.add_zero _).symm (by omega)]; exact h.m29
  · rw [f (Bp s + 8#64) 8 (eo 8 (by omega)) (by omega)]; exact h.m30
  · rw [f (Bp s + 0x10#64) 0x10 (eo 0x10 (by omega)) (by omega)]; exact h.m19
  · rw [f (Bp s + 0x18#64) 0x18 (eo 0x18 (by omega)) (by omega)]; exact h.m20
  · rw [f (Bp s + 0x20#64) 0x20 (eo 0x20 (by omega)) (by omega)]; exact h.m21
  · rw [f (Bp s + 0x28#64) 0x28 (eo 0x28 (by omega)) (by omega)]; exact h.m22
  · rw [f (Bp s + 0x30#64) 0x30 (eo 0x30 (by omega)) (by omega)]; exact h.m23
  · rw [f (Bp s + 0x38#64) 0x38 (eo 0x38 (by omega)) (by omega)]; exact h.m24
  · rw [f (Bp s + 0x40#64) 0x40 (eo 0x40 (by omega)) (by omega)]; exact h.m25
  · rw [f (Bp s + 0x48#64) 0x48 (eo 0x48 (by omega)) (by omega)]; exact h.m26
  · rw [hcs i (by omega) (by omega)]; exact h.rcs i h1 h2
  · rw [hcs 29 (by decide) (by decide)]; exact h.r29
  · rw [hv i h1 h2]; exact h.vl i h1 h2
  · have ha1 : ¬ HeapCallFp env p.L p.stackLo s ex a := fun hh => ha (by
      rcases hh with h' | h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hex a h')))))
    obtain ⟨p1, v1, r1⟩ := h.mf a ha1
    obtain ⟨p2, v2, r2⟩ := hmf a (fun hf => ha (hF a hf))
    exact ⟨p2.trans p1, v2.trans v1, r2.trans r1⟩
  · have ha1 : env.others a ∨ (InLive p.L a ∧ ¬ fr a) := by
      rcases ha with h' | ⟨h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h1, fun h3 => h2 (hfr a h3)⟩
    obtain ⟨p1, v1⟩ := h.pk a ha1
    obtain ⟨p2, v2⟩ := hpk a (hA a ha)
    exact ⟨p2.trans p1, v2.trans v1⟩

/-- The footprint of an allocator call entered at `T` (with `T.sp = Bp s`) lies in `realloc`'s
footprint, below the frame. -/
theorem fp_in {env : HeapEnv} {L : Live} {lo : BitVec 64} {s T : State} {ex : BitVec 64 → Prop}
    (hS0 : StackOk lo heapStackNeed s) (hT : T.sp = Bp s) {a : BitVec 64}
    (h : HeapCallFp env L lo T ex a) : HeapCallFp env L lo s ex a := by
  have hb := Q812W2.bp_toNat hS0
  rcases h with h' | h' | h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · refine Or.inr (Or.inr (Or.inl ?_))
    unfold stackBelow at *; rw [hT] at h'; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h')))

theorem fp_below {env : HeapEnv} {L : Live} {lo : BitVec 64} {s T : State} {ex : BitVec 64 → Prop}
    (hS0 : StackOk lo heapStackNeed s) (hoth : ∀ a, stackBelow lo s.sp a → env.others a)
    (hT : T.sp = Bp s) (hex : ∀ a, ex a → ¬ env.others a) {a : BitVec 64}
    (h : HeapCallFp env L lo T ex a) (hs : stackBelow lo s.sp a) : a.toNat < (Bp s).toNat := by
  rcases h with ⟨-, ho, -⟩ | h' | h' | h' | h'
  · exact absurd (hoth a hs) ho
  · exact absurd (heapStatic_image h') (hS0.2.2 a hs).2
  · unfold stackBelow at h'; rw [hT] at h'; exact h'.2
  · exact absurd (errno_image h') (hS0.2.2 a hs).2
  · exact absurd (hoth a hs) (hex a h')

/-- The parameter of a nested allocator call: `realloc`'s, with the secrets inside `realloc`. -/
def pN (p : HeapArgs) (s : State) : HeapArgs := { p with sec := Sx p s }

/-- The common part of a nested allocator call's precondition. -/
theorem nestPre {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s) {T : State}
    {L : Live} {R b n t : Nat} (bb : Bool) (hri : RI env p (s bb) T (fun _ => False) (fun _ => False))
    (hmi : MInv_v2 env L R b n t T)
    (hcov : ∀ a, p.sec.mem a → InLive L a ∨ env.others a) :
    MInv_v2 env L R b n t T ∧
      (∀ a, (Sx p (s false)).mem a → InLive L a ∨ env.others a) ∧ ¬ (Sx p (s false)).regs 0 ∧
      ¬ (Sx p (s false)).regs 30 ∧
      StackOk p.stackLo (heapStackNeed - 256) T ∧ ∀ a, stackBelow p.stackLo T.sp a → env.others a := by
  have hS0 := (hc.eb bb).st
  have hoth := (hc.eb bb).oth
  have hb := Q812W2.bp_toNat hS0
  have hspe := hc.spe bb
  have hsub : ∀ a, stackBelow p.stackLo T.sp a → stackBelow p.stackLo (s bb).sp a := fun a h => by
    unfold stackBelow at *; rw [hri.sp] at h; omega
  refine ⟨hmi, fun a ha => ?_, ?_, ?_, ⟨?_, ?_, fun a ha => ?_⟩, fun a ha => hoth a (hsub a ha)⟩
  · rcases ha with ha | ha
    · exact hcov a ha
    · exact Or.inr (hoth a (by rw [hspe]; exact ha))
  · rintro (h | ⟨-, h⟩)
    · exact (hc.eb false).pre.1.2.2.1 h
    · exact h rfl
  · rintro (h | ⟨h, -⟩)
    · exact (hc.eb false).pre.1.2.2.2.1 h
    · exact absurd h (by decide)
  · rw [hri.sp]; have := hS0.1; unfold heapStackNeed at *; omega
  · rw [hri.sp]; have := hS0.2.1; omega
  · have ha' := hsub a ha
    exact ⟨Q772.isRw_congr (hri.pk a (Or.inl (hoth a ha'))) (hS0.2.2 a ha').1, (hS0.2.2 a ha').2⟩

/-- `heapSecOut` of a nested call entered below the frame is within the secrets inside `realloc`. -/
theorem lowEq_nest {p : HeapArgs} {s T : State} {u₁ u₂ : State}
    (hsub : ∀ a, stackBelow p.stackLo T.sp a → stackBelow p.stackLo s.sp a)
    (hl : Arm64Ct.LowEq (heapSecOut (pN p s) T) u₁ u₂) : Arm64Ct.LowEq (Sx p s) u₁ u₂ := by
  refine Arm64Ct.lowEq_mono hl ⟨fun i h => ?_, fun i h => ?_, fun _ h => h, id, fun a h => ?_⟩
  · rcases h with h | h
    · exact h
    · exact Or.inr h
  · rcases h with h | h
    · exact h
    · exact Or.inr h
  · rcases h with h | h
    · exact h
    · exact Or.inr (hsub a h)

/-- No state of a nested call entered with `sp = Bp s` stops `realloc`'s run. -/
theorem nest_stop {lo : BitVec 64} {s T : State} (hS0 : StackOk lo heapStackNeed s)
    (hT : T.sp = Bp s) : Arm64Ct.OuterStop InMain (Arm64Ct.NStop InMain s) T.sp := by
  intro u hu hr
  have := Q812W2.bp_toNat hS0
  rw [hT]
  rcases hu with ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · right; rw [h1]; omega
  · rw [hr] at h1; cases h1
  · rw [hr] at h1; cases h1
  · right; omega
  · left; exact h

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the `memcpy` call at `0x100cfa4`

`callCpy`: `bl memcpy` with `x0 = ptr` (the new block), `x1 = e.1` (the old block),
`x2 = min e.2 req`, by `ChachaPolyCt.memOk`. At the return `0x100cfa8` the first `min e.2 req`
bytes of the new block are those of the old block at `realloc`'s entry, the frame facts and
`MInv_v2` (with the new block appended) hold.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

theorem hlive {env : HeapEnv} {L : Live} {R b n t : Nat} {u : State}
    (h : MInv_v2 env L R b n t u) : HeapLive env L u := by
  obtain ⟨st, rs, -, -, -, -, -, -, hl, -⟩ := h
  exact hl

theorem blk_mem {L : Live} {i : Nat} {e : BitVec 64 × Nat} (he : blockAt L i = some e) : e ∈ L :=
  List.mem_of_getElem? he

/-- A byte of a live block lies in no footprint of `realloc` without extra bytes. -/
theorem live_nfp {env : HeapEnv} {L : Live} {lo : BitVec 64} {s u : State} {a : BitVec 64}
    (hl : HeapLive env L u) (ha : InLive L a) (hS0 : StackOk lo heapStackNeed s)
    (hoth : ∀ a, stackBelow lo s.sp a → env.others a) :
    ¬ HeapCallFp env L lo s (fun _ => False) a := by
  obtain ⟨e, he, hr⟩ := ha
  obtain ⟨-, ho, hi⟩ := (hl.2 e he).2 a hr
  rintro (⟨h1, -⟩ | h' | h' | h' | h')
  · exact h1 ⟨e, he, hr⟩
  · exact hi (heapStatic_image h')
  · exact ho (hoth a h')
  · exact hi (errno_image h')
  · exact h'

theorem old_at {env : HeapEnv} {L : Live} {u : State} {e : BitVec 64 × Nat}
    (hl : HeapLive env L u) (he : e ∈ L) {j : Nat} (hj : j < e.2) :
    (e.1 + BitVec.ofNat 64 j).toNat = e.1.toNat + j ∧ InRange e.1 e.2 (e.1 + BitVec.ofNat 64 j) := by
  have hb := (hl.2 e he).1
  have h1 : (e.1 + BitVec.ofNat 64 j).toNat = e.1.toNat + j := Q772.toNat_add_of _ _ (by omega)
  refine ⟨h1, ?_, ?_⟩ <;> rw [h1] <;> omega

theorem rb_get {m m' : Memory} {a a' : BitVec 64} {n : Nat}
    (h : readBytes m a n = readBytes m' a' n) (j : Nat) (hj : j < n) :
    m.read8 (a + BitVec.ofNat 64 j) = m'.read8 (a' + BitVec.ofNat 64 j) := by
  have e := congrArg (fun l => l[j]?) h
  simpa [readBytes, List.getElem?_map, List.getElem?_range hj] using e

/-! ## `memcpy`'s parameter -/

/-- The secrets at the `memcpy` call: `heapSecOut` with `x0`–`x2` public. -/
def secC (p : HeapArgs) (s : State) : Secrets :=
  { Sx p s with regs := fun i => (Sx p s).regs i ∧ 3 ≤ i.toNat }

def cpA (p : HeapArgs) (s : State) (dst src : BitVec 64) (n : Nat) : PlainArgs CopyArgs :=
  { sec := secC p s, stackLo := p.stackLo, arg := { dst := dst, src := src, n := n } }

theorem cpyPre {env : HeapEnv} {p : HeapArgs} {s T : State} {L : Live} {dst src : BitVec 64}
    {n : Nat} (h30s : ¬ p.sec.regs 30) (hok : EnvOk T) (hd : T.dit = true)
    (hal : T.sp.toNat % 16 = 0) (h30 : T.regs.read 30 ∈ returnSites memcpyAddr)
    (hx0 : T.regs.read 0 = dst) (hx1 : T.regs.read 1 = src)
    (hx2 : T.regs.read 2 = BitVec.ofNat 64 n)
    (hdst : ∀ a, InRange dst n a → IsRw T.mem a ∧ ¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a)
    (hsrc : ∀ a, InRange src n a → IsRw T.mem a ∧ InLive L a ∧ ¬ env.others a)
    (hbd : dst.toNat + n ≤ 2 ^ 48) (hbs : src.toNat + n ≤ 2 ^ 48)
    (hst : StackOk p.stackLo 256 T) (hoth : ∀ a, stackBelow p.stackLo T.sp a → env.others a) :
    EnvOk T ∧ T.dit = true ∧ T.sp.toNat % 16 = 0 ∧ T.regs.read 30 ∈ returnSites memcpyAddr ∧
      (PlainPre (cpA p s dst src n).sec (cpA p s dst src n).stackLo (copyShape (cpA p s dst src n)) T ∧
        BufDisjoint ((cpA p s dst src n).arg.dst, (cpA p s dst src n).arg.n)
          ((cpA p s dst src n).arg.src, (cpA p s dst src n).arg.n)) := by
  refine ⟨hok, hd, hal, h30, ⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [copyShape]; omega)⟩,
    by simp [copyShape], by simp [copyShape], by simp [copyShape], fun i hi h => ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hst⟩, ?_⟩
  · have h3 : i < 3 := by simpa [copyShape] using hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simpa [copyShape, cpA] using hx0
    · simpa [copyShape, cpA] using hx1
    · simpa [copyShape, cpA, len64] using hx2
  · have : i.toNat < 3 := by simpa [copyShape] using hi
    exact absurd h.2 (by omega)
  · rintro ⟨h | ⟨h1, -⟩, -⟩
    · exact h30s h
    · exact absurd h1 (by decide)
  · intro x hx; simp [copyShape, cpA] at hx
    rcases hx with rfl | rfl
    · exact ⟨by show n < 2 ^ 64; omega, by show src.toNat + n ≤ 2 ^ 64; omega⟩
    · exact ⟨by show n < 2 ^ 64; omega, by show dst.toNat + n ≤ 2 ^ 64; omega⟩
  · intro x hx a ha; simp [copyShape, cpA] at hx; subst hx
    exact ⟨⟨Perm.rw, (hsrc a ha).1.1, rfl⟩, (hsrc a ha).1.2⟩
  · intro x hx a ha; simp [copyShape, cpA] at hx; subst hx; exact (hdst a ha).1
  · intro x hx a ha hs; simp [copyShape, cpA] at hx
    rcases hx with rfl | rfl
    · exact (hsrc a ha).2.2 (hoth a hs)
    · exact (hdst a ha).2.2.1 (hoth a hs)
  · intro x hx a ha hf; simp [copyShape, cpA] at hx; subst hx
    exact (hdst a ha).2.2.2 (Q812W2.img_frozen hf)
  · intro a ha hb
    exact (hdst a ha).2.1 (hsrc a hb).2.1

theorem lowEq_c {p : HeapArgs} {s : State} {u₁ u₂ : State} (hl : Arm64Ct.LowEq (Sx p s) u₁ u₂)
    (h0s : ¬ p.sec.regs 0) (h1 : u₁.regs.read 1 = u₂.regs.read 1)
    (h2 : u₁.regs.read 2 = u₂.regs.read 2) :
    Arm64Ct.LowEq (secC p s) u₁ u₂ := by
  obtain ⟨hr, rest⟩ := hl
  refine ⟨fun i hi => ?_, rest⟩
  by_cases hs : (Sx p s).regs i
  · have h3 : i.toNat < 3 := Nat.lt_of_not_le (fun h3 => hi ⟨hs, h3⟩)
    by_cases e0 : i = 0#5
    · subst e0
      rcases hs with h | ⟨-, h⟩
      · exact absurd h h0s
      · exact absurd rfl h
    by_cases e1 : i = 1#5
    · subst e1; exact h1
    have e2 : i = 2#5 := by
      apply BitVec.eq_of_toNat_eq
      have : i.toNat ≠ 0 := fun h => e0 (BitVec.eq_of_toNat_eq h)
      have : i.toNat ≠ 1 := fun h => e1 (BitVec.eq_of_toNat_eq h)
      show i.toNat = 2; omega
    subst e2; exact h2
  · exact hr i hs

theorem lowEq_cpy {p : HeapArgs} {s T : State} {dst src : BitVec 64} {n : Nat} {u₁ u₂ : State}
    (hsp : ∀ a, stackBelow p.stackLo T.sp a → stackBelow p.stackLo s.sp a)
    (hpub : ∀ a, InBuf (dst, n) a → ¬ (Sx p s).mem (src + (a - dst)))
    (hl : Arm64Ct.LowEq (copySecOut (cpA p s dst src n) T) u₁ u₂) :
    Arm64Ct.LowEq (Sx p s) u₁ u₂ := by
  refine Arm64Ct.lowEq_mono hl ⟨fun i h => ?_, fun i h => ?_, fun _ h => h, id, fun a h => ?_⟩
  · rcases h with ⟨h, -⟩ | h
    · exact h
    · exact Or.inr h
  · rcases h with h | h
    · exact h
    · exact Or.inr h
  · rcases h with ⟨h, -⟩ | h | ⟨h1, h2⟩
    · exact h
    · exact Or.inr (hsp a h)
    · exact absurd h2 (hpub a h1)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the `free` call at `0x100cfac` and the way out

`callFree`: `bl __libc_free` with `x0 = e.1` (the old block, at its index in `L ++ [new]`), by
`ChachaPolyCt.minv_libcFreeOk_nested`; at the return `0x100cfb0` the state is an `RF` base:
`HeapReallocOk`'s conclusion for the new block. `ld2Exit`: `ldp x23, x24; ldp x25, x26` and the
tail (`exitTail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

theorem inLive_app {L : Live} {x : BitVec 64 × Nat} {a : BitVec 64} (h : InLive L a) :
    InLive (L ++ [x]) a := by
  obtain ⟨f, hf, hr⟩ := h
  exact ⟨f, List.mem_append_left _ hf, hr⟩

theorem idx_lt {L : Live} {i : Nat} {e : BitVec 64 × Nat} (he : blockAt L i = some e) :
    i < L.length := by
  unfold blockAt at he; exact (List.getElem?_eq_some_iff.mp he).1

theorem blockAt_app {L : Live} {i : Nat} {e x : BitVec 64 × Nat} (he : blockAt L i = some e) :
    blockAt (L ++ [x]) i = some e := by
  unfold blockAt at *; rw [List.getElem?_append_left (idx_lt he)]; exact he

/-- The parameter of the nested `free` call. -/
def pF (p : HeapArgs) (s : State) (ptr : BitVec 64) : HeapArgs :=
  { p with sec := Sx p s, L := p.L ++ [(ptr, p.req)], b := p.b - mallocPhysCost p.req, n := p.n - mapCountCost p.req, t := p.t - mapByteCost p.req }

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the move path from `0x100cf84`

`ld2Exit`: `ldp x23, x24, [sp, #0x30]; ldp x25, x26, [sp, #0x40]` at `0x100cfb0` and the tail.
`movePath`: from `0x100cf84` (`x19 = e.1`, `x21 = req`, `x23 = e.1 + e.2`) through
`__libc_malloc_impl`, `memcpy` and `__libc_free` to `realloc`'s return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

theorem lowEq_rp {S : Secrets} {u₁ u₂ : State} (hl : Arm64Ct.LowEq S u₁ u₂) (r₁ r₂ : RegFile)
    (hr : ∀ i, ¬ S.regs i → r₁.read i = r₂.read i) (pc : BitVec 64) :
    Arm64Ct.LowEq S { u₁ with regs := r₁, pc := pc } { u₂ with regs := r₂, pc := pc } := by
  obtain ⟨-, rest⟩ := hl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, a9⟩ := rest
  exact ⟨hr, a1, a2, a3, a4, a5, a6, a7, rfl, a9⟩

def dZ1 (s E : Bool → State) : Bool → State := fun b => { E b with
  regs := ((E b).regs.write 23 ((s b).regs.read 23)).write 24 ((s b).regs.read 24),
  pc := 0x100cfb4#64 }

def dZ2 (s E : Bool → State) : Bool → State := fun b => { E b with
  regs := ((((E b).regs.write 23 ((s b).regs.read 23)).write 24 ((s b).regs.read 24)).write 25
    ((s b).regs.read 25)).write 26 ((s b).regs.read 26),
  pc := 0x100cfb8#64 }

theorem x_subr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n - u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm,
    Q812C.awc_sub]

theorem x_csel (u : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) u
      = { u with regs := u.regs.write d (if ConditionHolds c u.pstate then u.regs.read n
          else u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm]

theorem csel_min (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if ConditionHolds .LS (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).2
      then BitVec.ofNat 64 x else BitVec.ofNat 64 y) = BitVec.ofNat 64 (min x y) := by
  rw [c_ls64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases h : x ≤ y
  · rw [decide_eq_true h, if_pos rfl, Nat.min_eq_left h]
  · rw [decide_eq_false h, if_neg (by simp), Nat.min_eq_right (by omega)]

end Q812Re

end
end

section
section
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

open Q812C (LC upd rd_wr TR cst AZ fsub64 fsub32 flog)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The group base `p - 16 - 16 * offset`. -/
def gBase (P : BitVec 64) (W : BitVec 16) : BitVec 64 :=
  P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))

/-- The decoded registers at `0x100ce40`. -/
def vC (P n M : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) :
    BitVec 5 → BitVec 64 := fun j =>
  if j = 0#5 then gBase P W else if j = 2#5 then BitVec.setWidth 64 hb
  else if j = 3#5 then BitVec.setWidth 64 W else if j = 4#5 then BitVec.ofNat 64 (hb.toNat % 32)
  else if j = 5#5 then BitVec.setWidth 64 F8 else if j = 6#5 then BitVec.ofNat 64 (F16.toNat / 64 % 64)
  else if j = 7#5 then BitVec.setWidth 64 F16 else if j = 19#5 then P else if j = 21#5 then n
  else M

def dC : List (BitVec 5) := [0#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 19#5, 21#5, 22#5]

/-- Every register `realloc`'s decode writes. -/
def dD : List (BitVec 5) :=
  [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5]

theorem and_fc0 (F16 : BitVec 16) (h : F16.toNat / 64 % 64 = 63) :
    BitVec.setWidth 64 F16 &&& 4032#64 = 4032#64 := by
  apply BitVec.eq_of_toNat_eq
  have := F16.isLt
  simp [BitVec.toNat_and]
  rw [Q812C.and4032, Nat.mod_eq_of_lt (show F16.toNat < 18446744073709551616 by omega), h]

/-- `get_meta` and the size-class checks, `0x100cd60`–`0x100ce40`. -/
theorem dec1 {k : State → State} {s E : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {P n M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8}
    {AV FM : BitVec 32} {U : BitVec 16}
    (hE : ∀ b, RV (E b) (E b) 0x100cd60#64 (upd (fun _ => P) 21#5 n) [19#5, 21#5] none)
    (hA : ∀ b, AZ (E b).mem P M F K hb W F16 F8 AV FM U)
    (hli : hb.toNat % 32 ≤ F8.toNat % 32)
    (hav : AV.getLsbD (hb.toNat % 32) = false) (hfm : FM.getLsbD (hb.toNat % 32) = false)
    (hsc : F16.toNat / 64 % 64 ≤ 47 ∨ F16.toNat / 64 % 64 = 63)
    (hB : F16.toNat / 64 % 64 ≤ 47 →
      (∀ b, (E b).mem.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) = U ∧
        (E b).mem.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) 2 = true) ∧
      1 ≤ U.toNat ∧ U.toNat ≤ 8191 ∧ (hb.toNat % 32) * U.toNat ≤ W.toNat ∧
      W.toNat < (hb.toNat % 32) * U.toNat + U.toNat)
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom : List (BitVec 5)),
      (∀ b, RV (E b) (T b) 0x100ce40#64 w dom none) → (∀ j ∈ dC, j ∈ dom) →
      (∀ j ∈ dC, w j = vC P n M hb W F16 F8 j) → (∀ j ∈ dom, j ∈ dD) → TR k s T Q) :
    TR k s E Q := by
  refine stL c hE 0xbd60 0x100cd64#64 .W32 .B8 0#5 (.UnscaledOffset (.gpr 19#5) 0xfffffffffffffffc#64) _ _ rfl
    (fun b => by simp [(hE b).rd]) (fun b => (hA b).c4) (fun b => by simp [(hA b).r4]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stL c hT 0xbd64 0x100cd68#64 .W32 .B8 2#5 (.UnscaledOffset (.gpr 19#5) 0xfffffffffffffffd#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).c3) (fun b => by simp [(hA b).r3]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stL c hT 0xbd68 0x100cd6c#64 .W32 .H16 3#5 (.UnscaledOffset (.gpr 19#5) 0xfffffffffffffffe#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).c2) (fun b => by simp [(hA b).r2]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xbd6c 0x100cd70#64 (.logicalImm .W32 .AND (.gpr 4#5) (.gpr 2#5) 0x0000001f0000001f#64) 4#5
    (BitVec.ofNat 64 (hb.toNat % 32)) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rw [Q812C.v1]) (fun T hT => ?_)
  refine stB c hT 0xbd70 (.cbz .W32 false (.gpr 0#5) 0x30#64) 0x100cda0#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stW c hT 0xbda0 0x100cda4#64 (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 3#5) 28 27) 0#5
    (BitVec.ofNat 64 (16 * W.toNat)) rfl
    (fun b => by simp (config := {decide := true}) [(hT b).rd, (hT b).pc]; rw [Q812C.v2]) (fun T hT => ?_)
  refine stW c hT 0xbda4 0x100cda8#64 (.moveWide .W64 .MOVN (.gpr 1#5) 0xf#16 0) 1#5 _ rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rfl) (fun T hT => ?_)
  refine stW c hT 0xbda8 0x100cdac#64 (.addSubExt .W64 .SUB (.gpr 0#5) (.gpr 1#5) (.gpr 0#5) .SXTW 0) 0#5
    (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rw [Q812C.v3]) (fun T hT => ?_)
  refine stW c hT 0xbdac 0x100cdb0#64 (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 19#5) (.gpr 0#5) .LSL 0) 1#5
    (gBase P W) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, Q812W2.addWC_add, gBase]) (fun T hT => ?_)
  refine stL c hT 0xbdb0 0x100cdb4#64 .W64 .X64 22#5 (.RegOffset (.gpr 19#5) (.gpr 0#5) .UXTX 0) _ M rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cG) (fun b => by simp [(hA b).rG]) (fun T hT => ?_) (fun _ => rfl)
  refine stL c hT 0xbdb4 0x100cdb8#64 .W64 .X64 0#5 (.Offset (.gpr 22#5) 0x10#64) _ (gBase P W) rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cM16) (fun b => by simp [(hA b).rM16, gBase]) (fun T hT => ?_) (fun _ => rfl)
  refine stF c hT 0xbdb8 0x100cdbc#64 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0)
    (fsub64 (gBase P W) (gBase P W)) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, fsub64]) (fun T hT => ?_)
  refine stB c hT 0xbdbc (.bCond .EQ 0x10#64) 0x100cdcc#64 rfl
    (fun b => by simp [(hT b).flg, (hT b).pc, Q812C.fsub64_z]) (fun T hT => ?_)
  refine stL c hT 0xbdcc 0x100cdd0#64 .W32 .B8 5#5 (.Offset (.gpr 22#5) 0x20#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cF8) (fun b => by simp [(hA b).rF8]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xbdd0 0x100cdd4#64 (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 5#5) 0x0000001f0000001f#64) 1#5
    (BitVec.ofNat 64 (F8.toNat % 32)) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rw [Q812C.v1]) (fun T hT => ?_)
  refine stF c hT 0xbdd4 0x100cdd8#64 (.addSubShift .W32 .SUBS .xzr (.gpr 4#5) (.gpr 1#5) .LSL 0)
    (fsub32 (BitVec.ofNat 64 (hb.toNat % 32)) (BitVec.ofNat 64 (F8.toNat % 32))) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, fsub32]) (fun T hT => ?_)
  have bi : (BitVec.ofNat 64 (hb.toNat % 32)).toNat < 2 ^ 31 := by simp; omega
  have bl : (BitVec.ofNat 64 (F8.toNat % 32)).toNat < 2 ^ 31 := by simp; omega
  refine stBn c hT 0xbdd8 .GT 0xffffffffffffffe8#64 0x100cddc#64 rfl
    (by rw [Q812C.c_gt32 _ _ bi bl]; simp; omega) (fun T hT => ?_)
  refine stL c hT 0xbddc 0x100cde0#64 .W32 .W32 1#5 (.Offset (.gpr 22#5) 0x18#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cAV) (fun b => by simp [(hA b).rAV]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xbde0 0x100cde4#64 (.dataProc2 .W32 .LSRV (.gpr 1#5) (.gpr 1#5) (.gpr 4#5)) 1#5 _ rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rfl) (fun T hT => ?_)
  have hi32 : hb.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  refine stB c hT 0xbde4 (.tbz .W32 true (.gpr 1#5) 0 0xffffffffffffffdc#64) 0x100cde8#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, Q812C.lsb_shr _ _ hi32, hav]) (fun T hT => ?_)
  refine stL c hT 0xbde8 0x100cdec#64 .W32 .W32 1#5 (.Offset (.gpr 22#5) 0x1c#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cFM) (fun b => by simp [(hA b).rFM]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xbdec 0x100cdf0#64 (.dataProc2 .W32 .LSRV (.gpr 1#5) (.gpr 1#5) (.gpr 4#5)) 1#5 _ rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rfl) (fun T hT => ?_)
  refine stB c hT 0xbdf0 (.tbz .W32 true (.gpr 1#5) 0 0xffffffffffffffd0#64) 0x100cdf4#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, Q812C.lsb_shr _ _ hi32, hfm]) (fun T hT => ?_)
  refine stW c hT 0xbdf4 0x100cdf8#64 (.logicalImm .W64 .AND (.gpr 1#5) (.gpr 22#5) 0xfffffffffffff000#64) 1#5
    (M &&& 0xfffffffffffff000#64) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stW c hT 0xbdf8 0x100cdfc#64 (.adr true (.gpr 6#5) 0x5000#64) 6#5 0x1011000#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stL c hT 0xbdfc 0x100ce00#64 .W64 .X64 6#5 (.Offset (.gpr 6#5) 0x218#64) _ K rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cK1) (fun b => by simp only [Q772.ldVal, Mem.readSized]; exact (hA b).rK1) (fun T hT => ?_) (fun _ => rfl)
  refine stL c hT 0xbe00 0x100ce04#64 .W64 .X64 1#5 (.Offset (.gpr 1#5) 0#64) _ K rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cK2) (fun b => by simp only [Q772.ldVal, Mem.readSized]; exact (hA b).rK2) (fun T hT => ?_) (fun _ => rfl)
  refine stF c hT 0xbe04 0x100ce08#64 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 6#5) .LSL 0)
    (fsub64 K K) rfl (fun b => by simp [(hT b).rd, (hT b).pc, fsub64]) (fun T hT => ?_)
  refine stBn c hT 0xbe08 .NE 0xffffffffffffffb8#64 0x100ce0c#64 rfl
    (by rw [Q812C.c_ne64]; simp) (fun T hT => ?_)
  refine stL c hT 0xbe0c 0x100ce10#64 .W32 .H16 7#5 (.Offset (.gpr 22#5) 0x20#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cF16) (fun b => by simp [(hA b).rF16]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xbe10 0x100ce14#64 (.bitfield .W64 .UBFM (.gpr 6#5) (.gpr 7#5) 6 11) 6#5
    (BitVec.ofNat 64 (F16.toNat / 64 % 64)) rfl
    (fun b => by simp (config := {decide := true}) [(hT b).rd, (hT b).pc]; rw [Q812C.v_sc]) (fun T hT => ?_)
  refine stF c hT 0xbe14 0x100ce18#64 (.addSubImm .W32 .SUBS .xzr (.gpr 6#5) 0x2f#12 false)
    (fsub32 (BitVec.ofNat 64 (F16.toNat / 64 % 64)) 47#64) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, fsub32]) (fun T hT => ?_)
  have bsc : (BitVec.ofNat 64 (F16.toNat / 64 % 64)).toNat < 2 ^ 31 := by simp; omega
  have b47 : (47#64 : BitVec 64).toNat < 2 ^ 31 := by decide
  rcases hsc with hsc | hsc
  · obtain ⟨hU, hU1, hU2, hW1, hW2⟩ := hB hsc
    refine stBn c hT 0xbe18 .HI 0x1b4#64 0x100ce1c#64 rfl
      (by rw [Q812C.c_hi32 _ _ bsc b47]; simp; omega) (fun T hT => ?_)
    have hi31 : hb.toNat % 32 ≤ 31 := by omega
    refine stB c hT 0xbe1c .nop 0x100ce20#64 rfl (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
    refine stW c hT 0xbe20 0x100ce24#64 (.adr false (.gpr 1#5) 0xffffffffffff36b8#64) 1#5 0x10004d8#64 rfl
      (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
    refine stL c hT 0xbe24 0x100ce28#64 .W32 .H16 1#5 (.RegOffset (.gpr 1#5) (.gpr 6#5) .SXTW 1)
      (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) _ rfl
      (fun b => by
        simp [(hT b).rd, upd]; rw [Q812C.se32 _ (by omega)]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (hU b).2)
      (fun b => by simp [(hU b).1]; rfl) (fun T hT => ?_) (fun _ => rfl)
    refine stW c hT 0xbe28 0x100ce2c#64 (.dataProc3 .W32 .MADD (.gpr 8#5) (.gpr 4#5) (.gpr 1#5) .xzr) 8#5
      (BitVec.ofNat 64 (hb.toNat % 32 * U.toNat)) rfl
      (fun b => by
        simp [(hT b).rd, (hT b).pc, upd]
        rw [Q812C.mul_small _ _ (by have := Nat.mul_le_mul hi31 hU2; omega)]) (fun T hT => ?_)
    refine stF c hT 0xbe2c 0x100ce30#64 (.addSubShift .W32 .SUBS .xzr (.gpr 3#5) (.gpr 8#5) .LSL 0)
      (fsub32 (BitVec.setWidth 64 W) (BitVec.ofNat 64 (hb.toNat % 32 * U.toNat))) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, fsub32, upd]) (fun T hT => ?_)
    have bW : (BitVec.setWidth 64 W).toNat < 2 ^ 31 := by simp; have := W.isLt; omega
    have bI : (BitVec.ofNat 64 (hb.toNat % 32 * U.toNat)).toNat < 2 ^ 31 := by
      simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have bI2 : (BitVec.ofNat 64 (U.toNat + hb.toNat % 32 * U.toNat)).toNat < 2 ^ 31 := by
      simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine stBn c hT 0xbe30 .LT 0xffffffffffffff90#64 0x100ce34#64 rfl
      (by rw [Q812C.c_lt32 _ _ bW bI]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega) (fun T hT => ?_)
    refine stW c hT 0xbe34 0x100ce38#64 (.addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 8#5) .LSL 0) 1#5
      (BitVec.ofNat 64 (U.toNat + hb.toNat % 32 * U.toNat)) rfl
      (fun b => by
        simp [(hT b).rd, (hT b).pc, upd, Q812C.awc32_add]
        rw [Q812C.add_small _ _ (by have := Nat.mul_le_mul hi31 hU2; omega)]) (fun T hT => ?_)
    refine stF c hT 0xbe38 0x100ce3c#64 (.addSubShift .W32 .SUBS .xzr (.gpr 3#5) (.gpr 1#5) .LSL 0)
      (fsub32 (BitVec.setWidth 64 W) (BitVec.ofNat 64 (U.toNat + hb.toNat % 32 * U.toNat))) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, fsub32, upd]) (fun T hT => ?_)
    refine stBn c hT 0xbe3c .GE 0xffffffffffffff84#64 0x100ce40#64 rfl
      (by rw [Q812C.c_ge32 _ _ bW bI2]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega) (fun T hT => ?_)
    refine H T _ ([1#5, 8#5] ++ dC) (fun b => (hT b).restrict _ (fun j hj => ⟨by
        simp [dC] at hj ⊢; bv_omega, rfl⟩) (fun j hj hj' => by simp [dC] at hj hj'; bv_omega))
      (fun j hj => List.mem_append_right _ hj) (fun j hj => ?_)
      (fun j hj => by simp [dC, dD] at hj ⊢; bv_omega)
    simp only [dC, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [upd, vC]
  · refine stBt c hT 0xbe18 .HI 0x1b4#64 0x100cfcc#64 rfl
      (by rw [Q812C.c_hi32 _ _ bsc b47]; simp; omega) (fun T hT => ?_)
    refine stW c hT 0xbfcc 0x100cfd0#64 (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 7#5) 0x00000fc000000fc0#64) 1#5
      4032#64 rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, and_fc0 F16 hsc]) (fun T hT => ?_)
    refine stF c hT 0xbfd0 0x100cfd4#64 (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 0xfc0#12 false)
      (fsub32 4032#64 4032#64) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, fsub32]) (fun T hT => ?_)
    refine stBn c hT 0xbfd4 .NE 0xfffffffffffffdec#64 0x100cfd8#64 rfl
      (by rw [Q812C.c_ne32 _ _ (by decide) (by decide)]; simp) (fun T hT => ?_)
    refine stB c hT 0xbfd8 (.b 0xfffffffffffffe68#64) 0x100ce40#64 rfl
      (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
    refine H T _ ([1#5] ++ dC) (fun b => (hT b).restrict _ (fun j hj => ⟨by
        simp [dC] at hj ⊢; bv_omega, rfl⟩) (fun j hj hj' => by simp [dC] at hj hj'; bv_omega))
      (fun j hj => List.mem_append_right _ hj) (fun j hj => ?_)
      (fun j hj => by simp [dC, dD] at hj ⊢; bv_omega)
    simp only [dC, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [upd, vC]

/-- The slot stride: `maplen * 4096 - 16` for a mapped single-slot group, else the class size. -/
def strN (F : BitVec 64) (F8 : BitVec 8) (U : BitVec 16) : Nat :=
  if F.toNat / 4096 ≠ 0 ∧ F8.toNat % 32 = 0 then F.toNat / 4096 * 4096 - 16 else U.toNat * 16

def vA (P n M F : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (U : BitVec 16) :
    BitVec 5 → BitVec 64 := fun j =>
  if j = 1#5 then F else if j = 3#5 then BitVec.ofNat 64 (strN F F8 U) else vC P n M hb W F16 F8 j

def dA : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 19#5, 21#5, 22#5]

theorem memD {j : BitVec 5} (l : List (BitVec 5)) {dom : List (BitVec 5)}
    (hl : ∀ x ∈ l, x ∈ dD) (hs : ∀ j ∈ dom, j ∈ dD) (hj : j ∈ l ++ dom) : j ∈ dD := by
  rcases List.mem_append.1 hj with h | h
  · exact hl _ h
  · exact hs _ h

theorem restC {w : BitVec 5 → BitVec 64} {j : BitVec 5} (hj : j ∈ dC) (h3 : j ≠ 3#5)
    {w' : BitVec 5 → BitVec 64} (h : j ≠ 1#5 → j ≠ 3#5 → j ≠ 8#5 → j ≠ 20#5 → w' j = w j) :
    w' j = w j := by
  simp only [dC, List.mem_cons, List.mem_nil_iff, or_false] at hj
  apply h <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | exact h3

/-- The stride, `0x100ce40`–`0x100ce7c`. -/
theorem decA {k : State → State} {s E : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {P n M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8}
    {AV FM : BitVec 32} {U : BitVec 16} {T : Bool → State} {w : BitVec 5 → BitVec 64}
    {dom : List (BitVec 5)} (hT : ∀ b, RV (E b) (T b) 0x100ce40#64 w dom none)
    (hm : ∀ j ∈ dC, j ∈ dom) (hv : ∀ j ∈ dC, w j = vC P n M hb W F16 F8 j)
    (hs : ∀ j ∈ dom, j ∈ dD)
    (hA : ∀ b, AZ (E b).mem P M F K hb W F16 F8 AV FM U)
    (hmp : F.toNat / 4096 ≠ 0 → W.toNat + 1 ≤ F.toNat / 4096 * 256)
    (htab : ¬ (F.toNat / 4096 ≠ 0 ∧ F8.toNat % 32 = 0) →
      ∀ b, (E b).mem.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) = U ∧
        (E b).mem.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) 2 = true)
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom : List (BitVec 5)),
      (∀ b, RV (E b) (T b) 0x100ce7c#64 w dom none) → (∀ j ∈ dA, j ∈ dom) →
      (∀ j ∈ dA, w j = vA P n M F hb W F16 F8 U j) → (∀ j ∈ dom, j ∈ dD) → TR k s T Q) :
    TR k s T Q := by
  have m0 : 0#5 ∈ dom := hm _ (by simp [dC])
  have m2 : 2#5 ∈ dom := hm _ (by simp [dC])
  have m3 : 3#5 ∈ dom := hm _ (by simp [dC])
  have m4 : 4#5 ∈ dom := hm _ (by simp [dC])
  have m5 : 5#5 ∈ dom := hm _ (by simp [dC])
  have m6 : 6#5 ∈ dom := hm _ (by simp [dC])
  have m7 : 7#5 ∈ dom := hm _ (by simp [dC])
  have m19 : 19#5 ∈ dom := hm _ (by simp [dC])
  have m21 : 21#5 ∈ dom := hm _ (by simp [dC])
  have m22 : 22#5 ∈ dom := hm _ (by simp [dC])
  have w3 : w 3#5 = BitVec.setWidth 64 W := by rw [hv _ (by simp [dC])]; simp [vC]
  have w5 : w 5#5 = BitVec.setWidth 64 F8 := by rw [hv _ (by simp [dC])]; simp [vC]
  have w6 : w 6#5 = BitVec.ofNat 64 (F16.toNat / 64 % 64) := by rw [hv _ (by simp [dC])]; simp [vC]
  have w22 : w 22#5 = M := by rw [hv _ (by simp [dC])]; simp [vC]
  -- the final step: restrict
  have fin : ∀ (T' : Bool → State) (w' : BitVec 5 → BitVec 64) (dom' : List (BitVec 5)),
      (∀ b, RV (E b) (T' b) 0x100ce7c#64 w' dom' none) → (∀ j ∈ dom, j ∈ dom') →
      (∀ j ∈ dom', j ∈ dD) → w' 1#5 = F → w' 3#5 = BitVec.ofNat 64 (strN F F8 U) → 1#5 ∈ dom' →
      (∀ j ∈ dC, j ≠ 3#5 → w' j = w j) → TR k s T' Q := by
    intro T' w' dom' hT' hsub hs' h1 h3 hm1 hrest
    refine H T' w' dom' hT' (fun j hj => ?_) (fun j hj => ?_) hs'
    · simp only [dA, List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hm1 | exact hsub _ (hm _ (by simp [dC]))
    · simp only [dA, List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (rw [h1]; simp [vA])
        | (rw [h3]; simp [vA])
        | (rw [hrest _ (by simp [dC]) (by decide), hv _ (by simp [dC])]; simp [vA, vC])
  refine stL c hT 0xbe40 0x100ce44#64 .W64 .X64 1#5 (.Offset (.gpr 22#5) 0x20#64) _ F rfl
    (fun b => by simp [(hT b).rd, m22, w22]) (fun b => (hA b).cF) (fun b => by simp [(hA b).rF]) (fun T hT => ?_) (fun _ => rfl)
  refine stF c hT 0xbe44 0x100ce48#64 (.logicalImm .W64 .ANDS .xzr (.gpr 1#5) 0xfffffffffffff000#64)
    (flog (F &&& 0xfffffffffffff000#64)) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, flog]) (fun T hT => ?_)
  have hpg := Q812C.toNat_page F
  by_cases hm0 : F.toNat / 4096 = 0
  · have ht := htab (fun h => h.1 hm0)
    refine stBt c hT 0xbe48 .EQ 0x24#64 0x100ce6c#64 rfl
      (by rw [Q812C.c_eq_log]; simp only [decide_eq_true_eq]; apply BitVec.eq_of_toNat_eq; rw [hpg]; simp [hm0])
      (fun T hT => ?_)
    refine stB c hT 0xbe6c .nop 0x100ce70#64 rfl (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
    refine stW c hT 0xbe70 0x100ce74#64 (.adr false (.gpr 3#5) 0xffffffffffff3668#64) 3#5 0x10004d8#64 rfl
      (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
    refine stL c hT 0xbe74 0x100ce78#64 .W32 .H16 20#5 (.RegOffset (.gpr 3#5) (.gpr 6#5) .SXTW 1)
      (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) _ rfl
      (fun b => by
        simp [(hT b).rd, m6, w6]; rw [Q812C.se32 _ (by omega)]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (ht b).2)
      (fun b => by simp [(ht b).1]; rfl) (fun T hT => ?_) (fun _ => rfl)
    refine stW c hT 0xbe78 0x100ce7c#64 (.bitfield .W64 .UBFM (.gpr 3#5) (.gpr 20#5) 60 15) 3#5
      (BitVec.ofNat 64 (U.toNat * 16)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT b).rd, (hT b).pc]; congr 1
        have e : U.toNat &&& 65535 = U.toNat := by
          rw [show (65535 : Nat) = 2^16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_eq_of_lt U.isLt
        have e0 : U.toNat % 18446744073709551616 = U.toNat := Nat.mod_eq_of_lt (by have := U.isLt; omega)
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_and, Nat.shiftLeft_eq, e0, e])
      (fun T hT => ?_)
    refine fin T _ _ (fun b => (hT b).weak) (fun j hj => List.mem_append_right [3#5, 20#5, 3#5, 1#5] hj)
      (fun j hj => memD [3#5, 20#5, 3#5, 1#5] (by decide) hs hj) (by simp) (by simp [strN, hm0]) (by simp)
      (fun j hj h3 => restC hj h3 (fun a1 a2 a3 a4 => by simp [upd, a1, a2, a3, a4]))
  · refine stBn c hT 0xbe48 .EQ 0x24#64 0x100ce4c#64 rfl
      (by rw [Q812C.c_eq_log]; simp only [decide_eq_false_iff_not]; intro h0; rw [h0] at hpg; simp at hpg; omega)
      (fun T hT => ?_)
    have hW1 := hmp hm0
    refine stW c hT 0xbe4c 0x100ce50#64 (.logicalImm .W64 .AND (.gpr 20#5) (.gpr 1#5) 0xfffffffffffff000#64) 20#5
      (F &&& 0xfffffffffffff000#64) rfl (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
    refine stW c hT 0xbe50 0x100ce54#64 (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 4 63) 8#5
      (BitVec.ofNat 64 (F.toNat / 4096 * 256)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT b).rd, (hT b).pc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Q812C.and_page _ F.isLt]
        have := F.isLt; omega) (fun T hT => ?_)
    refine stW c hT 0xbe54 0x100ce58#64 (.addSubImm .W64 .SUB (.gpr 8#5) (.gpr 8#5) 0x001#12 false) 8#5
      (BitVec.ofNat 64 (F.toNat / 4096 * 256 - 1)) rfl
      (fun b => by
        simp [(hT b).rd, (hT b).pc, Q812C.awc_m1]
        rw [Q812C.ofNat_sub1 _ (by omega) (by have := F.isLt; omega)]) (fun T hT => ?_)
    refine stF c hT 0xbe58 0x100ce5c#64 (.addSubExt .W64 .SUBS .xzr (.gpr 8#5) (.gpr 3#5) .SXTW 0)
      (fsub64 (BitVec.ofNat 64 (F.toNat / 4096 * 256 - 1)) (BitVec.setWidth 64 W)) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, fsub64, Q812C.se16, m3, w3]) (fun T hT => ?_)
    refine stBn c hT 0xbe5c .CC 0xffffffffffffff64#64 0x100ce60#64 rfl
      (by
        rw [Q812C.c_cc64]; simp; have := W.isLt; have := F.isLt
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega) (fun T hT => ?_)
    refine stW c hT 0xbe60 0x100ce64#64 (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 20#5) 0x010#12 false) 3#5
      (BitVec.ofNat 64 (F.toNat / 4096 * 4096 - 16)) rfl
      (fun b => by
        simp [(hT b).rd, (hT b).pc, Q812C.awc_m16]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_and, Q812C.and_page _ F.isLt]; have := F.isLt; omega)
      (fun T hT => ?_)
    refine stF c hT 0xbe64 0x100ce68#64 (.logicalImm .W64 .ANDS .xzr (.gpr 5#5) 0x1f#64)
      (flog (BitVec.setWidth 64 F8 &&& 0x1f#64)) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, flog, m5, w5]) (fun T hT => ?_)
    by_cases h8 : F8.toNat % 32 = 0
    · refine stBt c hT 0xbe68 .EQ 0x14#64 0x100ce7c#64 rfl
        (by
          rw [Q812C.c_eq_log]; simp only [decide_eq_true_eq]
          have := Q812C.v1 F8; rw [show (0x1f#64 : BitVec 64) = 31#64 from rfl, this, h8])
        (fun T hT => ?_)
      refine fin T _ _ (fun b => (hT b).weak) (fun j hj => List.mem_append_right [3#5, 8#5, 8#5, 20#5, 1#5] hj)
        (fun j hj => memD [3#5, 8#5, 8#5, 20#5, 1#5] (by decide) hs hj) (by simp) (by simp [strN, hm0, h8]) (by simp)
        (fun j hj h3 => restC hj h3 (fun a1 a2 a3 a4 => by simp [upd, a1, a2, a3, a4]))
    · have ht := htab (fun h => h8 h.2)
      refine stBn c hT 0xbe68 .EQ 0x14#64 0x100ce6c#64 rfl
        (by
          rw [Q812C.c_eq_log]; simp only [decide_eq_false_iff_not]; intro h0
          have := Q812C.v1 F8; rw [show (0x1f#64 : BitVec 64) = 31#64 from rfl, this] at h0
          have := congrArg BitVec.toNat h0; simp at this; omega)
        (fun T hT => ?_)
      refine stB c hT 0xbe6c .nop 0x100ce70#64 rfl (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
      refine stW c hT 0xbe70 0x100ce74#64 (.adr false (.gpr 3#5) 0xffffffffffff3668#64) 3#5 0x10004d8#64 rfl
        (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
      refine stL c hT 0xbe74 0x100ce78#64 .W32 .H16 20#5 (.RegOffset (.gpr 3#5) (.gpr 6#5) .SXTW 1)
        (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) _ rfl
        (fun b => by
          simp [(hT b).rd, m6, w6]; rw [Q812C.se32 _ (by omega)]; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (ht b).2)
        (fun b => by simp [(ht b).1]; rfl) (fun T hT => ?_) (fun _ => rfl)
      refine stW c hT 0xbe78 0x100ce7c#64 (.bitfield .W64 .UBFM (.gpr 3#5) (.gpr 20#5) 60 15) 3#5
        (BitVec.ofNat 64 (U.toNat * 16)) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).rd, (hT b).pc]; congr 1
          have e : U.toNat &&& 65535 = U.toNat := by
            rw [show (65535 : Nat) = 2^16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_eq_of_lt U.isLt
          have e0 : U.toNat % 18446744073709551616 = U.toNat := Nat.mod_eq_of_lt (by have := U.isLt; omega)
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_shiftLeft, BitVec.toNat_and, Nat.shiftLeft_eq, e0, e])
        (fun T hT => ?_)
      refine fin T _ _ (fun b => (hT b).weak) (fun j hj => List.mem_append_right [3#5, 20#5, 3#5, 3#5, 8#5, 8#5, 20#5, 1#5] hj)
        (fun j hj => memD [3#5, 20#5, 3#5, 3#5, 8#5, 8#5, 20#5, 1#5] (by decide) hs hj) (by simp) (by simp [strN, h8]) (by simp)
        (fun j hj h3 => restC hj h3 (fun a1 a2 a3 a4 => by simp [upd, a1, a2, a3, a4]))

/-- The slot's start `base + idx * stride` (`base = group + 16`). -/
def sAddr (P : BitVec 64) (W : BitVec 16) (hb : BitVec 8) (F : BitVec 64) (F8 : BitVec 8)
    (U : BitVec 16) : BitVec 64 :=
  gBase P W + 16#64 + BitVec.ofNat 64 (hb.toNat % 32) * BitVec.ofNat 64 (strN F F8 U)

/-- The slot's end, `start + stride - 4`. -/
def eAddr (P : BitVec 64) (W : BitVec 16) (hb : BitVec 8) (F : BitVec 64) (F8 : BitVec 8)
    (U : BitVec 16) : BitVec 64 :=
  sAddr P W hb F F8 U + BitVec.ofNat 64 (strN F F8 U - 4)

/-- The reserved count: from the header (`hb >> 5 ≤ 4`) or the 32-bit word at `end - 4`. -/
def resN (hb : BitVec 8) (Rw : BitVec 32) : Nat :=
  if hb.toNat ≤ 0x9f then hb.toNat / 32 else Rw.toNat

def vB (P n M F : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (U : BitVec 16)
    (Rw : BitVec 32) : BitVec 5 → BitVec 64 := fun j =>
  if j = 2#5 then BitVec.ofNat 64 (resN hb Rw) else if j = 5#5 then eAddr P W hb F F8 U
  else if j = 8#5 then BitVec.ofNat 64 (strN F F8 U - 4)
  else if j = 9#5 then BitVec.ofNat 64 (hb.toNat / 32)
  else if j = 20#5 then sAddr P W hb F F8 U else vA P n M F hb W F16 F8 U j

def dB : List (BitVec 5) := [0#5, 1#5, 2#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 19#5, 20#5, 21#5, 22#5]

theorem awc_m4 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551611#64 true).fst = x - 4#64 := by
  unfold AddWithCarry64; simp; bv_omega

theorem ls_hi (p : PState) : ConditionHolds .LS p = !ConditionHolds .HI p := rfl

/-- The slot's bounds and the reserved count, `0x100ce7c`–`0x100cebc`. -/
theorem decB {k : State → State} {s E : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {P n M F : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8}
    {U : BitVec 16} {Rw : BitVec 32} {T : Bool → State} {w : BitVec 5 → BitVec 64}
    {dom : List (BitVec 5)} (hT : ∀ b, RV (E b) (T b) 0x100ce7c#64 w dom none)
    (hm : ∀ j ∈ dA, j ∈ dom) (hv : ∀ j ∈ dA, w j = vA P n M F hb W F16 F8 U j)
    (hs : ∀ j ∈ dom, j ∈ dD)
    (hstr : 4 ≤ strN F F8 U)
    (hR : 0x9f < hb.toNat → hb.toNat / 32 = 5 ∧
      (∀ b, (E b).mem.read32 (eAddr P W hb F F8 U + 0xfffffffffffffffc#64) = Rw ∧
        (E b).mem.canRead (eAddr P W hb F F8 U + 0xfffffffffffffffc#64) 4 = true) ∧ 4 < Rw.toNat ∧
      (∀ b, (E b).mem.read8 (eAddr P W hb F F8 U + 0xfffffffffffffffb#64) = 0#8 ∧
        (E b).mem.canRead (eAddr P W hb F F8 U + 0xfffffffffffffffb#64) 1 = true))
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom : List (BitVec 5)),
      (∀ b, RV (E b) (T b) 0x100cebc#64 w dom none) → (∀ j ∈ dB, j ∈ dom) →
      (∀ j ∈ dB, w j = vB P n M F hb W F16 F8 U Rw j) → (∀ j ∈ dom, j ∈ dD) → TR k s T Q) :
    TR k s T Q := by
  have m0 : 0#5 ∈ dom := hm _ (by simp [dA])
  have m2 : 2#5 ∈ dom := hm _ (by simp [dA])
  have m3 : 3#5 ∈ dom := hm _ (by simp [dA])
  have m4 : 4#5 ∈ dom := hm _ (by simp [dA])
  have w0 : w 0#5 = gBase P W := by rw [hv _ (by simp [dA])]; simp [vA, vC]
  have w2 : w 2#5 = BitVec.setWidth 64 hb := by rw [hv _ (by simp [dA])]; simp [vA, vC]
  have w3 : w 3#5 = BitVec.ofNat 64 (strN F F8 U) := by rw [hv _ (by simp [dA])]; simp [vA, vC]
  have w4 : w 4#5 = BitVec.ofNat 64 (hb.toNat % 32) := by rw [hv _ (by simp [dA])]; simp [vA, vC]
  have hbl := hb.isLt
  have fin : ∀ (T' : Bool → State) (w' : BitVec 5 → BitVec 64) (l : List (BitVec 5)),
      (∀ b, RV (E b) (T' b) 0x100cebc#64 w' (l ++ dom) none) → (∀ x ∈ l, x ∈ dD) →
      2#5 ∈ l → 5#5 ∈ l → 8#5 ∈ l → 9#5 ∈ l → 20#5 ∈ l →
      w' 2#5 = BitVec.ofNat 64 (resN hb Rw) → w' 5#5 = eAddr P W hb F F8 U →
      w' 8#5 = BitVec.ofNat 64 (strN F F8 U - 4) → w' 9#5 = BitVec.ofNat 64 (hb.toNat / 32) →
      w' 20#5 = sAddr P W hb F F8 U →
      (∀ j, j ≠ 2#5 → j ≠ 3#5 → j ≠ 5#5 → j ≠ 8#5 → j ≠ 9#5 → j ≠ 20#5 → w' j = w j) →
      TR k s T' Q := by
    intro T' w' l hT' hl l2 l5 l8 l9 l20 v2 v5 v8 v9 v20 hrest
    refine H T' w' _ hT' (fun j hj => ?_) (fun j hj => ?_) (fun j hj => memD l hl hs hj)
    · simp only [dB, List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact List.mem_append_left _ l2 | exact List.mem_append_left _ l5
        | exact List.mem_append_left _ l8 | exact List.mem_append_left _ l9
        | exact List.mem_append_left _ l20
        | exact List.mem_append_right _ (hm _ (by simp [dA]))
    · by_cases a2 : j = 2#5
      · subst a2; rw [v2]; simp [vB]
      by_cases a5 : j = 5#5
      · subst a5; rw [v5]; simp [vB]
      by_cases a8 : j = 8#5
      · subst a8; rw [v8]; simp [vB]
      by_cases a9 : j = 9#5
      · subst a9; rw [v9]; simp [vB]
      by_cases a20 : j = 20#5
      · subst a20; rw [v20]; simp [vB]
      have a3 : j ≠ 3#5 := by rintro rfl; simp [dB] at hj
      rw [hrest j a2 a3 a5 a8 a9 a20, hv j (by
        simp only [dB, List.mem_cons, List.mem_nil_iff, or_false] at hj
        simp only [dA, List.mem_cons, List.mem_nil_iff, or_false]
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp_all)]
      simp [vB, a2, a5, a8, a9, a20]
  refine stW c hT 0xbe7c 0x100ce80#64 (.addSubImm .W64 .ADD (.gpr 5#5) (.gpr 0#5) 0x010#12 false) 5#5
    (gBase P W + 16#64) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, m0, w0, Q812W2.addWC_add]) (fun T hT => ?_)
  refine stW c hT 0xbe80 0x100ce84#64 (.logicalImm .W64 .AND (.gpr 20#5) (.gpr 4#5) 0xff#64) 20#5
    (BitVec.ofNat 64 (hb.toNat % 32)) rfl
    (fun b => by
      simp [(hT b).rd, (hT b).pc, m4, w4]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_and]
      rw [show (255 : Nat) = 2^8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega) (fun T hT => ?_)
  refine stW c hT 0xbe84 0x100ce88#64 (.addSubImm .W64 .SUB (.gpr 8#5) (.gpr 3#5) 0x004#12 false) 8#5
    (BitVec.ofNat 64 (strN F F8 U - 4)) rfl
    (fun b => by
      simp [(hT b).rd, (hT b).pc, m3, w3, awc_m4]; congr 1; apply BitVec.eq_of_toNat_eq
      have : strN F F8 U < 2 ^ 64 := by
        unfold strN; split
        · have := F.isLt; omega
        · have := U.isLt; omega
      simp [BitVec.toNat_sub]; omega) (fun T hT => ?_)
  refine stF c hT 0xbe88 0x100ce8c#64 (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 0x09f#12 false)
    (fsub32 (BitVec.setWidth 64 hb) 159#64) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, fsub32, m2, w2]) (fun T hT => ?_)
  refine stWF c hT 0xbe8c 0x100ce90#64 (.bitfield .W32 .UBFM (.gpr 9#5) (.gpr 2#5) 5 31) 9#5
    (BitVec.ofNat 64 (hb.toNat / 32)) (fsub32 (BitVec.setWidth 64 hb) 159#64) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT b).rd, (hT b).pc, m2, w2, (hT b).flg]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega) (fun T hT => ?_)
  refine stWF c hT 0xbe90 0x100ce94#64 (.bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 5 7) 2#5
    (BitVec.ofNat 64 (hb.toNat / 32)) (fsub32 (BitVec.setWidth 64 hb) 159#64) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT b).rd, (hT b).pc, m2, w2, (hT b).flg]
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_and]
      rw [show (7 : Nat) = 2^3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega) (fun T hT => ?_)
  refine stW c hT 0xbe94 0x100ce98#64 (.dataProc3 .W64 .MADD (.gpr 20#5) (.gpr 20#5) (.gpr 3#5) (.gpr 5#5))
    20#5 (sAddr P W hb F F8 U) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, m3, w3, sAddr]) (fun T hT => ?_)
  refine stW c hT 0xbe98 0x100ce9c#64 (.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 20#5) (.gpr 8#5) .LSL 0)
    5#5 (eAddr P W hb F F8 U) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, Q812W2.addWC_add, eAddr]) (fun T hT => ?_)
  have bh : (BitVec.setWidth 64 hb).toNat < 2 ^ 31 := by simp; omega
  have b159 : (159#64 : BitVec 64).toNat < 2 ^ 31 := by decide
  by_cases hle : hb.toNat ≤ 0x9f
  · refine stBt c hT 0xbe9c .LS 0x20#64 0x100cebc#64 rfl
      (by rw [ls_hi, Q812C.c_hi32 _ _ bh b159]; simp; omega) (fun T hT => ?_)
    refine fin T _ [5#5, 20#5, 2#5, 9#5, 8#5, 20#5, 5#5] (fun b => (hT b).weak) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [resN, hle]) (by simp) (by simp) (by simp) (by simp)
      (fun j a2 a3 a5 a8 a9 a20 => by simp [upd, a2, a5, a8, a9, a20])
  · obtain ⟨h5, hRw, hR4, hR5⟩ := hR (by omega)
    refine stBn c hT 0xbe9c .LS 0x20#64 0x100cea0#64 rfl
      (by rw [ls_hi, Q812C.c_hi32 _ _ bh b159]; simp; omega) (fun T hT => ?_)
    refine stF c hT 0xbea0 0x100cea4#64 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x005#12 false)
      (fsub32 (BitVec.ofNat 64 (hb.toNat / 32)) 5#64) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, fsub32]) (fun T hT => ?_)
    refine stBn c hT 0xbea4 .NE 0xffffffffffffff1c#64 0x100cea8#64 rfl
      (by rw [Q812C.c_ne32 _ _ (by simp; omega) (by decide)]; simp; omega) (fun T hT => ?_)
    refine stL c hT 0xbea8 0x100ceac#64 .W32 .W32 2#5 (.UnscaledOffset (.gpr 5#5) 0xfffffffffffffffc#64)
      _ _ rfl (fun b => by simp [(hT b).rd]) (fun b => (hRw b).2)
      (fun b => by simp [(hRw b).1]; rfl) (fun T hT => ?_) (fun _ => rfl)
    refine stF c hT 0xbeac 0x100ceb0#64 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x004#12 false)
      (fsub64 (BitVec.setWidth 64 Rw) 4#64) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, fsub64]) (fun T hT => ?_)
    refine stBn c hT 0xbeb0 .LS 0xffffffffffffff10#64 0x100ceb4#64 rfl
      (by unfold fsub64; rw [c_ls64]; simp; omega) (fun T hT => ?_)
    refine stL c hT 0xbeb4 0x100ceb8#64 .W32 .B8 3#5 (.UnscaledOffset (.gpr 5#5) 0xfffffffffffffffb#64)
      _ _ rfl (fun b => by simp [(hT b).rd]) (fun b => (hR5 b).2)
      (fun b => by simp [(hR5 b).1]; rfl) (fun T hT => ?_) (fun _ => rfl)
    refine stB c hT 0xbeb8 (.cbz .W32 true (.gpr 3#5) 0xffffffffffffff08#64) 0x100cebc#64 rfl
      (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
    refine fin T _ [3#5, 2#5, 5#5, 20#5, 2#5, 9#5, 8#5, 20#5, 5#5] (fun b => (hT b).weak) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [resN, hle]) (by simp) (by simp) (by simp) (by simp)
      (fun j a2 a3 a5 a8 a9 a20 => by simp [upd, a2, a3, a5, a8, a9, a20])
/-- The decoded registers at `0x100ceec`. -/
def vD (P n M F : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (U : BitVec 16)
    (Rw : BitVec 32) : BitVec 5 → BitVec 64 := fun j =>
  if j = 2#5 then 131051#64 else if j = 3#5 then eAddr P W hb F F8 U - P
  else if j = 8#5 then BitVec.ofNat 64 (min (eAddr P W hb F F8 U - P).toNat 131051)
  else if j = 23#5 then eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw)
  else if j = 24#5 then 0#64 else vB P n M F hb W F16 F8 U Rw j

theorem x_csel64 (u : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) u
      = { u with regs := u.regs.write d (if ConditionHolds c u.pstate then u.regs.read n
          else u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm]

theorem csel_min' (x : BitVec 64) :
    (if decide (x.toNat ≤ (131051#64 : BitVec 64).toNat) = true then x else 131051#64) =
      BitVec.ofNat 64 (min x.toNat 131051) := by
  have := x.isLt
  by_cases h : x.toNat ≤ 131051
  · rw [if_pos (by simp; exact h)]; apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [if_neg (by simp; omega)]; apply BitVec.eq_of_toNat_eq; simp; omega

/-- The reserved-space checks and the copy bound, `0x100cebc`–`0x100ceec`. -/
theorem decC {k : State → State} {s E : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {P n M F : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8}
    {U : BitVec 16} {Rw : BitVec 32} {T : Bool → State} {w : BitVec 5 → BitVec 64}
    {dom : List (BitVec 5)} (hT : ∀ b, RV (E b) (T b) 0x100cebc#64 w dom none)
    (hm : ∀ j ∈ dB, j ∈ dom) (hv : ∀ j ∈ dB, w j = vB P n M F hb W F16 F8 U Rw j)
    (hs : ∀ j ∈ dom, j ∈ dD)
    (hres : resN hb Rw ≤ (eAddr P W hb F F8 U - P).toNat)
    (hz1 : ∀ b, (E b).mem.read8 (eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw)) = 0#8 ∧
      (E b).mem.canRead (eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw)) 1 = true)
    (hz2 : ∀ b, (E b).mem.read8 (eAddr P W hb F F8 U) = 0#8 ∧
      (E b).mem.canRead (eAddr P W hb F F8 U) 1 = true)
    (H : ∀ T : Bool → State, (∀ b, RV (E b) (T b) 0x100ceec#64 (vD P n M F hb W F16 F8 U Rw) dD none) →
      TR k s T Q) :
    TR k s T Q := by
  have m2 : 2#5 ∈ dom := hm _ (by simp [dB])
  have m5 : 5#5 ∈ dom := hm _ (by simp [dB])
  have m8 : 8#5 ∈ dom := hm _ (by simp [dB])
  have m19 : 19#5 ∈ dom := hm _ (by simp [dB])
  have m20 : 20#5 ∈ dom := hm _ (by simp [dB])
  have w2 : w 2#5 = BitVec.ofNat 64 (resN hb Rw) := by rw [hv _ (by simp [dB])]; simp [vB]
  have w5 : w 5#5 = eAddr P W hb F F8 U := by rw [hv _ (by simp [dB])]; simp [vB]
  have w8 : w 8#5 = BitVec.ofNat 64 (strN F F8 U - 4) := by rw [hv _ (by simp [dB])]; simp [vB]
  have w19 : w 19#5 = P := by rw [hv _ (by simp [dB])]; simp [vB, vA, vC]
  have w20 : w 20#5 = sAddr P W hb F F8 U := by rw [hv _ (by simp [dB])]; simp [vB]
  have hrl : resN hb Rw < 2 ^ 64 := by
    unfold resN; split
    · omega
    · have := Rw.isLt; omega
  refine stW c hT 0xbebc 0x100cec0#64 (.addSubShift .W64 .SUB (.gpr 3#5) (.gpr 5#5) (.gpr 19#5) .LSL 0)
    3#5 (eAddr P W hb F F8 U - P) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, m5, w5, m19, w19, Q812C.awc_sub]) (fun T hT => ?_)
  refine stF c hT 0xbec0 0x100cec4#64 (.addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 2#5) .LSL 0)
    (fsub64 (eAddr P W hb F F8 U - P) (BitVec.ofNat 64 (resN hb Rw))) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, fsub64, m2, w2]) (fun T hT => ?_)
  refine stBn c hT 0xbec4 .CC 0xfffffffffffffefc#64 0x100cec8#64 rfl
    (by rw [Q812C.c_cc64]; simp only [decide_eq_false_iff_not, Nat.not_lt]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrl]; exact hres) (fun T hT => ?_)
  refine stW c hT 0xbec8 0x100cecc#64 (.addSubShift .W64 .SUB (.gpr 23#5) (.gpr 5#5) (.gpr 2#5) .LSL 0)
    23#5 (eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw)) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, m5, w5, m2, w2, Q812C.awc_sub]) (fun T hT => ?_)
  refine stL c hT 0xbecc 0x100ced0#64 .W32 .B8 2#5 (.Offset (.gpr 23#5) 0#64)
    _ _ rfl (fun b => by simp [(hT b).rd]) (fun b => (hz1 b).2)
    (fun b => by simp [(hz1 b).1]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stB c hT 0xbed0 (.cbz .W32 true (.gpr 2#5) 0xfffffffffffffef0#64) 0x100ced4#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stL c hT 0xbed4 0x100ced8#64 .W32 .B8 24#5 (.RegOffset (.gpr 20#5) (.gpr 8#5) .UXTX 0)
    _ _ rfl (fun b => by simp [(hT b).rd, m20, w20, m8, w8, eAddr]) (fun b => (hz2 b).2)
    (fun b => by simp [(hz2 b).1]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stB c hT 0xbed8 (.cbz .W32 true (.gpr 24#5) 0xfffffffffffffee8#64) 0x100cedc#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stW c hT 0xbedc 0x100cee0#64 (.moveWide .W64 .MOVZ (.gpr 2#5) 0xffeb#16 0) 2#5 0xffeb#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stW c hT 0xbee0 0x100cee4#64 (.moveWide .W64 .MOVK (.gpr 2#5) 0x0001#16 16) 2#5 131051#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stF c hT 0xbee4 0x100cee8#64 (.addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 2#5) .LSL 0)
    (fsub64 (eAddr P W hb F F8 U - P) 131051#64) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, fsub64]) (fun T hT => ?_)
  refine stW c hT 0xbee8 0x100ceec#64 (.condSelect .W64 .CSEL (.gpr 8#5) (.gpr 3#5) (.gpr 2#5) .LS) 8#5
    (BitVec.ofNat 64 (min (eAddr P W hb F F8 U - P).toNat 131051)) rfl
    (fun b => by
      rw [x_csel64 _ _ _ _ _ rfl rfl rfl, (hT b).flg, (hT b).pc]
      unfold fsub64; rw [c_ls64, (hT b).rd 3#5 (by simp), (hT b).rd 2#5 (by simp)]
      simp only [upd, if_pos rfl, if_neg (show (2#5 : BitVec 5) ≠ 3#5 by decide)]
      erw [csel_min']
      have hf := (hT b).flg; unfold fsub64 at hf; rw [← hf]; rfl) (fun T hT => ?_)
  refine H T (fun b => (hT b).restrict dD (fun j hj => ?_) (fun j hj hj' => absurd
    (memD [8#5, 2#5, 2#5, 24#5, 2#5, 23#5, 3#5] (by decide) hs hj) hj'))
  by_cases a : j = 2#5 ∨ j = 3#5 ∨ j = 8#5 ∨ j = 23#5 ∨ j = 24#5
  · refine ⟨by rcases a with rfl | rfl | rfl | rfl | rfl <;> simp, ?_⟩
    rcases a with rfl | rfl | rfl | rfl | rfl
    · simp [vD]
    · simp [vD]
    · rw [show vD P n M F hb W F16 F8 U Rw 8#5 =
        BitVec.ofNat 64 (min (eAddr P W hb F F8 U - P).toNat 131051) from rfl]
      simp only [upd, if_pos rfl, if_true]
    · simp [vD]
    · simp [vD]
  · simp only [not_or] at a
    obtain ⟨a2, a3, a8, a23, a24⟩ := a
    have hjB : j ∈ dB := by
      simp only [dD, List.mem_cons, List.mem_nil_iff, or_false] at hj
      simp only [dB, List.mem_cons, List.mem_nil_iff, or_false]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all
    refine ⟨List.mem_append_right [8#5, 2#5, 2#5, 24#5, 2#5, 23#5, 3#5] (hm j hjB), ?_⟩
    simp only [upd, if_neg a2, if_neg a3, if_neg a8, if_neg a23, if_neg a24]
    rw [hv j hjB]; simp [vD, a2, a3, a8, a23, a24]

/-! ## The whole decode, and the dispatch at `0x100ceec` -/

/-- What the decode reads, as `mallocng` lays it out (both runs, same values). -/
structure DF (m : Memory) (P M F K : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8)
    (AV FM : BitVec 32) (U : BitVec 16) (Rw : BitVec 32) : Prop where
  az : AZ m P M F K hb W F16 F8 AV FM U
  tab : F16.toNat / 64 % 64 ≤ 47 ∨ ¬ (F.toNat / 4096 ≠ 0 ∧ F8.toNat % 32 = 0) →
    m.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) = U ∧
    m.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) 2 = true
  rw : 0x9f < hb.toNat →
    m.read32 (eAddr P W hb F F8 U + 0xfffffffffffffffc#64) = Rw ∧
    m.canRead (eAddr P W hb F F8 U + 0xfffffffffffffffc#64) 4 = true ∧
    m.read8 (eAddr P W hb F F8 U + 0xfffffffffffffffb#64) = 0#8 ∧
    m.canRead (eAddr P W hb F F8 U + 0xfffffffffffffffb#64) 1 = true
  z1 : m.read8 (eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw)) = 0#8 ∧
    m.canRead (eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw)) 1 = true
  z2 : m.read8 (eAddr P W hb F F8 U) = 0#8 ∧ m.canRead (eAddr P W hb F F8 U) 1 = true

/-- The arithmetic side conditions of the decode. -/
structure DN (P : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (AV FM : BitVec 32)
    (F : BitVec 64) (U : BitVec 16) (Rw : BitVec 32) : Prop where
  li : hb.toNat % 32 ≤ F8.toNat % 32
  av : AV.getLsbD (hb.toNat % 32) = false
  fm : FM.getLsbD (hb.toNat % 32) = false
  sc : F16.toNat / 64 % 64 ≤ 47 ∨ F16.toNat / 64 % 64 = 63
  cls : F16.toNat / 64 % 64 ≤ 47 →
    1 ≤ U.toNat ∧ U.toNat ≤ 8191 ∧ (hb.toNat % 32) * U.toNat ≤ W.toNat ∧
    W.toNat < (hb.toNat % 32) * U.toNat + U.toNat
  mp : F.toNat / 4096 ≠ 0 → W.toNat + 1 ≤ F.toNat / 4096 * 256
  str : 4 ≤ strN F F8 U
  r5 : 0x9f < hb.toNat → hb.toNat / 32 = 5 ∧ 4 < Rw.toNat
  res : resN hb Rw ≤ (eAddr P W hb F F8 U - P).toNat

/-- The decode `0x100cd60`–`0x100ceec`. -/
theorem decRun {k : State → State} {s E : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {P n M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8}
    {AV FM : BitVec 32} {U : BitVec 16} {Rw : BitVec 32}
    (hE : ∀ b, RV (E b) (E b) 0x100cd60#64 (upd (fun _ => P) 21#5 n) [19#5, 21#5] none)
    (hD : ∀ b, DF (E b).mem P M F K hb W F16 F8 AV FM U Rw)
    (hN : DN P hb W F16 F8 AV FM F U Rw)
    (H : ∀ T : Bool → State, (∀ b, RV (E b) (T b) 0x100ceec#64 (vD P n M F hb W F16 F8 U Rw) dD none) →
      TR k s T Q) :
    TR k s E Q :=
  dec1 c hE (fun b => (hD b).az) hN.li hN.av hN.fm hN.sc
    (fun h => ⟨fun b => (hD b).tab (Or.inl h), hN.cls h⟩)
    (fun T w dom hT hm hv hs => decA c hT hm hv hs (fun b => (hD b).az) hN.mp
      (fun h b => (hD b).tab (Or.inr h))
      (fun T w dom hT hm hv hs => decB c hT hm hv hs hN.str
        (fun h => ⟨(hN.r5 h).1, fun b => ⟨((hD b).rw h).1, ((hD b).rw h).2.1⟩, (hN.r5 h).2,
          fun b => ⟨((hD b).rw h).2.2.1, ((hD b).rw h).2.2.2⟩⟩)
        (fun T w dom hT hm hv hs => decC c hT hm hv hs hN.res (fun b => (hD b).z1)
          (fun b => (hD b).z2) H)))

theorem x_ccmp64 (u : State) (n m : BitVec 5) (c : CondCode) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.condCompareReg .W64 true (.gpr n) (.gpr m) 0#4 c) u
      = { u with pstate := (if ConditionHolds c u.pstate then (AddWithCarry64 (u.regs.read n) (~~~(u.regs.read m)) true).2 else PState.ofBits4 0#4), pc := u.pc + 4#64 } := by
  simp only [execInstPure, execCondCompare, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.setPState, CpuState.advancePC, hn, hm]
  split <;> simp_all

/-- The flags after `cmp w6, #47; ccmp x21, x2, #0, hi`. -/
def pCC (sc : Nat) (n : BitVec 64) : PState :=
  if sc ≤ 47 then PState.ofBits4 0#4 else (AddWithCarry64 n (~~~131051#64) true).2

/-- The dispatch at `0x100ceec`: in place (`0x100cef4`) when `n` fits the slot, else `mremap`
(`0x100d060`) for a large request on a size-class-63 block, else the move path (`0x100cf84`). -/
theorem dispatch {k : State → State} {s E : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {P n M F : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8}
    {U : BitVec 16} {Rw : BitVec 32} {T : Bool → State}
    (hT : ∀ b, RV (E b) (T b) 0x100ceec#64 (vD P n M F hb W F16 F8 U Rw) dD none)
    (hsc : F16.toNat / 64 % 64 ≤ 47 ∨ F16.toNat / 64 % 64 = 63)
    (Hin : ∀ (T : Bool → State) (p : PState),
      (∀ b, RV (E b) (T b) 0x100cef4#64 (vD P n M F hb W F16 F8 U Rw) dD (some p)) →
      n.toNat ≤ min (eAddr P W hb F F8 U - P).toNat 131051 → TR k s T Q)
    (Hmv : ∀ (T : Bool → State) (p : PState),
      (∀ b, RV (E b) (T b) 0x100cf84#64 (vD P n M F hb W F16 F8 U Rw) dD (some p)) → TR k s T Q)
    (Hmr : ∀ (T : Bool → State) (p : PState),
      (∀ b, RV (E b) (T b) 0x100d060#64 (upd (vD P n M F hb W F16 F8 U Rw) 7#5 4032#64) (7#5 :: dD)
        (some p)) →
      F16.toNat / 64 % 64 = 63 → 131051 < n.toNat →
      min (eAddr P W hb F F8 U - P).toNat 131051 < n.toNat → TR k s T Q) :
    TR k s T Q := by
  have r : ∀ j ∈ dD, ∀ b, (T b).regs.read j = vD P n M F hb W F16 F8 U Rw j :=
    fun j hj b => (hT b).rd j hj
  have v21 : vD P n M F hb W F16 F8 U Rw 21#5 = n := by simp [vD, vB, vA, vC]
  have v8 : vD P n M F hb W F16 F8 U Rw 8#5 =
      BitVec.ofNat 64 (min (eAddr P W hb F F8 U - P).toNat 131051) := rfl
  have v2 : vD P n M F hb W F16 F8 U Rw 2#5 = 131051#64 := rfl
  have v6 : vD P n M F hb W F16 F8 U Rw 6#5 = BitVec.ofNat 64 (F16.toNat / 64 % 64) := by
    simp [vD, vB, vA, vC]
  have v7 : vD P n M F hb W F16 F8 U Rw 7#5 = BitVec.setWidth 64 F16 := by simp [vD, vB, vA, vC]
  have hmin : min (eAddr P W hb F F8 U - P).toNat 131051 < 2 ^ 64 := by omega
  refine stF c hT 0xbeec 0x100cef0#64 (.addSubShift .W64 .SUBS .xzr (.gpr 21#5) (.gpr 8#5) .LSL 0)
    (AddWithCarry64 n (~~~(BitVec.ofNat 64 (min (eAddr P W hb F F8 U - P).toNat 131051))) true).2 rfl
    (fun b => by rw [x_cmp64 _ _ _ rfl rfl, r _ (by simp [dD]) b, r _ (by simp [dD]) b, v21, v8, (hT b).pc]; rfl)
    (fun T hT => ?_)
  by_cases hgt : min (eAddr P W hb F F8 U - P).toNat 131051 < n.toNat
  · refine stBt c hT 0xbef0 .HI 0x158#64 0x100d048#64
      rfl (by rw [c_hi64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin]; exact decide_eq_true hgt) (fun T hT => ?_)
    have bsc : (BitVec.ofNat 64 (F16.toNat / 64 % 64)).toNat < 2 ^ 31 := by simp; omega
    have b47 : (47#64 : BitVec 64).toNat < 2 ^ 31 := by decide
    refine stF c hT 0xc048 0x100d04c#64 (.addSubImm .W32 .SUBS .xzr (.gpr 6#5) 0x02f#12 false)
      (fsub32 (BitVec.ofNat 64 (F16.toNat / 64 % 64)) 47#64) rfl
      (fun b => by simp [(hT b).pc, fsub32]; rw [(hT b).rd 6#5 (by simp [dD]), v6]; simp) (fun T hT => ?_)
    refine stF c hT 0xc04c 0x100d050#64 (.condCompareReg .W64 true (.gpr 21#5) (.gpr 2#5) 0x0#4 .HI)
      (pCC (F16.toNat / 64 % 64) n) rfl
      (fun b => by
        rw [x_ccmp64 _ _ _ _ rfl rfl, (hT b).flg, Q812C.c_hi32 _ _ bsc b47, (hT b).rd 21#5 (by simp [dD]),
          (hT b).rd 2#5 (by simp [dD]), v21, v2, (hT b).pc]
        unfold pCC
        by_cases h : F16.toNat / 64 % 64 ≤ 47
        · rw [if_pos h, if_neg (by simp; omega)]; rfl
        · rw [if_neg h, if_pos (by simp; omega)]; rfl) (fun T hT => ?_)
    by_cases hmv : F16.toNat / 64 % 64 ≤ 47 ∨ n.toNat ≤ 131051
    · refine stBt c hT 0xc050 .LS 0xffffffffffffff34#64 0x100cf84#64 rfl ?_ (fun T hT => Hmv T _ hT)
      unfold pCC
      rcases hmv with h | h
      · rw [if_pos h]; rfl
      · by_cases h' : F16.toNat / 64 % 64 ≤ 47
        · rw [if_pos h']; rfl
        · rw [if_neg h', c_ls64]; simp; exact h
    · have h63 : F16.toNat / 64 % 64 = 63 := by omega
      have hbig : 131051 < n.toNat := by omega
      refine stBn c hT 0xc050 .LS 0xffffffffffffff34#64 0x100d054#64 rfl ?_ (fun T hT => ?_)
      · unfold pCC; rw [if_neg (by omega), c_ls64]; simp; omega
      refine stW c hT 0xc054 0x100d058#64 (.logicalImm .W32 .AND (.gpr 7#5) (.gpr 7#5) 0x00000fc000000fc0#64)
        7#5 4032#64 rfl
        (fun b => by simp [(hT b).pc]; rw [(hT b).rd 7#5 (by simp [dD]), v7]; simp [and_fc0 F16 h63]) (fun T hT => ?_)
      refine stF c hT 0xc058 0x100d05c#64 (.addSubImm .W32 .SUBS .xzr (.gpr 7#5) 0xfc0#12 false)
        (fsub32 4032#64 4032#64) rfl
        (fun b => by simp [(hT b).rd, (hT b).pc, fsub32]) (fun T hT => ?_)
      refine stBn c hT 0xc05c .NE 0xfffffffffffffd64#64 0x100d060#64 rfl
        (by rw [Q812C.c_ne32 _ _ (by decide) (by decide)]; simp) (fun T hT => ?_)
      exact Hmr T _ hT h63 hbig hgt
  · refine stBn c hT 0xbef0 .HI 0x158#64 0x100cef4#64 rfl
      (by rw [c_hi64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin]; exact decide_eq_false hgt) (fun T hT => ?_)
    exact Hin T _ hT (by omega)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: assembly

`realloc_treach`: the lockstep run of `__libc_realloc` on a live block, from the prologue
(`Q812Re.prologue`) through `afterPrologue` (the `get_meta` decode, the size checks and the three
paths) to `realloc`'s return. The move path is `movePath` (proved); `afterPrologue` is the open
part.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the decoded view of a live block (`decodeFacts'`)

From `MInv_v2` in both runs, the bytes the decode reads (the in-band header, the group `meta`, the
`meta_area` check word, the size-class table, the slot's reserved-space bytes and the byte at the
slot's end) as `mallocng` lays them out, with the same values in both runs.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812W2 (Bp)

/-! ## Bytes at a slot's end -/

theorem bytesAt_head {m : Memory} {a : BitVec 64} {x : BitVec 8} {l : List (BitVec 8)}
    (h : BytesAt m a (x :: l)) : BytesAt m a [x] := by
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  have : i = 0 := by omega
  subst this
  exact h 0 (by simp)

/-- Every slot status starts its 4-byte prefix with a zero byte. -/
theorem prefix0 {m : Memory} {g : GroupDesc} {sl : SlotStatus} {idx : Nat}
    (h : SlotRep m g sl idx) : BytesAt m (g.slotAddr idx - 4#64) [0#8] := by
  unfold SlotRep at h
  split at h
  · exact bytesAt_head h
  · exact h
  · have hp := h.1
    unfold SlotPrefixRep at hp
    split at hp
    · exact bytesAt_head hp
    · exact bytesAt_head hp.1
  · have hp := h.1
    unfold SlotPrefixRep at hp
    split at hp
    · exact bytesAt_head hp
    · exact bytesAt_head hp.1

theorem slotEnd_eq_next (g : GroupDesc) (idx : Nat) :
    g.slotAddr (idx + 1) - 4#64 = g.slotEndAddr idx := by
  unfold GroupDesc.slotAddr GroupDesc.slotEndAddr
  generalize (idx + 1) * g.stride = t
  bv_omega

/-- The byte at `pEnd` is zero when the slot has reserved space. -/
theorem suffix0 {m : Memory} {pEnd slotEnd : BitVec 64} {r : Nat} (h : SlotSuffixRep m pEnd slotEnd r)
    (hr : 0 < r) (he : slotEnd = pEnd + BitVec.ofNat 64 r) : BytesAt m pEnd [0#8] := by
  unfold SlotSuffixRep at h
  rw [if_neg (by omega)] at h
  split at h
  · exact h
  split at h
  · rename_i h5
    subst h5
    have e : slotEnd - 5#64 = pEnd := by rw [he]; bv_omega
    rw [e] at h
    exact bytesAt_head h
  · exact h.1

/-- The reserved-size word when the slot has at least 5 bytes of reserved space. -/
theorem suffix5 {m : Memory} {pEnd slotEnd : BitVec 64} {r : Nat} (h : SlotSuffixRep m pEnd slotEnd r)
    (hr : 5 ≤ r) : BytesAt m (slotEnd - 5#64) ([0#8] ++ leBytes32 (BitVec.ofNat 32 r)) := by
  unfold SlotSuffixRep at h
  rw [if_neg (by omega), if_neg (by omega)] at h
  split at h
  · rename_i h5; subst h5; exact h
  · exact h.2

/-- The byte at the end of every slot of every group is zero (the next slot's prefix, the end
canary, or the parent slot's reserved space or end). -/
theorem z2_of {st : MallocngState} (hsi : StateInv st) {m : Memory}
    (hgr : ∀ g ∈ st.groups, GroupRep m g) :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth = n → ∀ idx, idx < g.slots.length →
      BytesAt m (g.slotEndAddr idx) [0#8] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro g hg hn idx hidx
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have R := hgr g hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsl, hcan, hcan0⟩ := R
  by_cases hnx : idx + 1 < g.slots.length
  · rw [← slotEnd_eq_next]
    exact prefix0 (hsl (idx + 1) hnx)
  have hl : idx = g.lastIdx := by have := F.len; omega
  subst hl
  have eE : g.slotEndAddr g.lastIdx = g.groupAddr + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g.stride) := rfl
  by_cases hm : 0 < g.mapPages
  · rw [eE]; exact (hcan hm).1
  have hm0 : g.mapPages = 0 := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := hwf
  have h13 := h13 hm0
  by_cases hlt : 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes
  · rw [eE]; exact hcan0 hm0 hlt
  have heq : 12 + (g.lastIdx + 1) * g.stride = g.nestedBytes := by omega
  obtain ⟨p, hpc⟩ := parent_of hsi hg hm0
  obtain ⟨hp, -, -, hdep, pidx, hpidx, off, hps, hb, haddr⟩ := hpc
  have hsr := (hgr p hp).2.2.2.2.2.2.2.2.2.2.1 pidx hpidx
  rw [hps] at hsr
  have hsuf := hsr.2
  have hpEnd : g.slotEndAddr g.lastIdx = p.slotAddr pidx + BitVec.ofNat 64 (16 * off + g.nestedBytes) := by
    rw [eE, heq, haddr, add_ofNat_add]
  rw [hpEnd]
  have hse : p.slotEndAddr pidx = p.slotAddr pidx + BitVec.ofNat 64 (16 * off + g.nestedBytes) +
      BitVec.ofNat 64 ((p.stride - 4) - (16 * off + g.nestedBytes)) := by
    unfold GroupDesc.slotEndAddr GroupDesc.slotAddr
    rw [add_ofNat_add, add_ofNat_add, Nat.succ_mul]
    congr 2
    omega
  by_cases hr : 0 < (p.stride - 4) - (16 * off + g.nestedBytes)
  · exact suffix0 hsuf hr hse
  · rw [show (p.stride - 4) - (16 * off + g.nestedBytes) = 0 by omega, BitVec.add_zero] at hse
    rw [← hse]
    exact ih p.nestingDepth (by omega) p hp rfl pidx hpidx

/-! ## Numbers of a slot -/

theorem a_m4 (x : BitVec 64) : x + 0xfffffffffffffffc#64 = x - 5#64 + BitVec.ofNat 64 1 := by
  bv_omega

theorem a_m5 (x : BitVec 64) : x + 0xfffffffffffffffb#64 = x - 5#64 := by bv_omega

theorem add_sub_left' (a x : BitVec 64) : a + x - a = x := by bv_omega

theorem hb_toNat (idx r : Nat) (h : idx < 32) :
    (ibHdrByte idx r).toNat = idx + 32 * ibHdrTag5 r := by
  have ht : ibHdrTag5 r ≤ 5 := by
    unfold ibHdrTag5; split
    · omega
    · split <;> omega
  unfold ibHdrByte
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem tag_le4 {r : Nat} (h : r ≤ 4) : ibHdrTag5 r = r := by
  unfold ibHdrTag5; by_cases h0 : r = 0 <;> simp [h0, h]

theorem tag_ge5 {r : Nat} (h : 5 ≤ r) : ibHdrTag5 r = 5 := by
  unfold ibHdrTag5; simp [show r ≠ 0 by omega, show ¬ r ≤ 4 by omega]

/-- What the decode needs from one run, with the facts that pin the witnesses. -/
structure DR (env : HeapEnv) (L : Live) (m : Memory) (P : BitVec 64) (req : Nat) (M F K : BitVec 64)
    (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (AV FM : BitVec 32) (U : BitVec 16)
    (Rw : BitVec 32) : Prop where
  df : DF m P M F K hb W F16 F8 AV FM U Rw
  dn : DN P hb W F16 F8 AV FM F U Rw
  hend : eAddr P W hb F F8 U - BitVec.ofNat 64 (resN hb Rw) = P + BitVec.ofNat 64 req
  rwN : Rw.toNat = resN hb Rw
  uU : U = BitVec.ofNat 16 (sizeClassUnits (F16.toNat / 64 % 64))
  pub : ∀ a, Q812C.RS P (BitVec.ofNat 64 (16 * W.toNat)) M a →
    (¬ InLive L a ∧ ¬ env.others a) ∨ InImage a

theorem run1 {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State}
    (hmi : MInv_v2 env L R b n t s) (hld : ImageLoaded s) {i : Nat} {e : BitVec 64 × Nat}
    (he : blockAt L i = some e) :
    ∃ (M F K : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (AV FM : BitVec 32)
      (U : BitVec 16) (Rw : BitVec 32), DR env L s.mem e.1 e.2 M F K hb W F16 F8 AV FM U Rw := by
  obtain ⟨st, rs, hsi, hrep, hsep, habs, g, idx, aid, off, S⟩ := slot_of hmi he
  have hg := S.hg
  have hidx := S.hidx
  have hs := S.hs
  have A := Q812C.azf_of hsi hrep hg hidx hs
  have N := Q812C.azn_of hsi hrep hg hidx hs
  have hpub := Q812C.rs_pub hsi hsep habs hg hidx hs
  rw [S.hp] at N hpub
  have hAZ := A.az
  rw [S.hp] at hAZ
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, _, _, _, hli32, _, _, h9, h10, _, h12, _, _, h15, _, h17, _⟩ := hwf
  have hsm := Q812C.stride_mod g
  have hoff : 16 * off + e.2 + 4 ≤ g.stride := hsl.2.2.2.1
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have hP := slotAddr_toNat hsi hg hidx off (by omega)
  rw [S.hp] at hP
  have hfl : (Q812C.zF g).toNat = g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096 := A.fl
  have hscv : g.sc % 64 = g.sc := by rcases h9 with h | h <;> unfold MMAP_SC at * <;> omega
  have hmp : (Q812C.zF g).toNat / 4096 = g.mapPages := by rw [hfl]; omega
  have hF8 : (Q812C.zF8 g).toNat = (Q812C.zF g).toNat % 256 := N.hF8
  have hli8 : (Q812C.zF8 g).toNat % 32 = g.lastIdx := by rw [hF8, hfl]; omega
  have hsc : (Q812C.zF16 g).toNat / 64 % 64 = g.sc := N.sc
  have hU : (Q812C.zU g).toNat = sizeClassUnits g.sc := by
    unfold Q812C.zU; simp; rcases h9 with h | h
    · have := (Q812C.units_le _ h).2; omega
    · unfold MMAP_SC at h; rw [h]; decide
  -- the stride
  have hstr : strN (Q812C.zF g) (Q812C.zF8 g) (Q812C.zU g) = g.stride := by
    unfold strN; rw [hmp, hli8, hU]
    unfold GroupDesc.stride groupStride
    rcases h9 with h | h
    · rw [if_pos h]
      by_cases hc : g.mapPages ≠ 0 ∧ g.lastIdx = 0
      · rw [if_pos hc, if_pos (by simp; omega)]
      · rw [if_neg hc, if_neg (by simp; omega)]; unfold sizeClassStride UNIT; omega
    · have := h10 h
      unfold MMAP_SC at h
      rw [if_pos (by omega), if_neg (by omega)]
  -- the header byte
  obtain ⟨r, hr⟩ : ∃ r, r = (g.stride - 4) - (16 * off + e.2) := ⟨_, rfl⟩
  have hhb : (Q812C.zHb g idx e.2 off).toNat = idx + 32 * ibHdrTag5 r := by
    rw [hr]; exact hb_toNat _ _ (by omega)
  have hhb32 : (Q812C.zHb g idx e.2 off).toNat % 32 = idx := by rw [hhb]; omega
  have hr32 : r < 2 ^ 32 := by
    rcases h9 with h | h
    · obtain ⟨_, _, _, h28⟩ := hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have := h28 g hg h; omega
    · have := hsl.2.2.2.2.2 h
      have h10' := h10 h
      have hst : g.stride = g.mapPages * 4096 - 16 := by
        unfold GroupDesc.stride groupStride; unfold MMAP_SC at h; rw [if_neg (by omega)]
      omega
  have hres : resN (Q812C.zHb g idx e.2 off) (BitVec.ofNat 32 r) = r := by
    unfold resN
    by_cases h4 : r ≤ 4
    · rw [if_pos (by rw [hhb, tag_le4 h4]; omega), hhb, tag_le4 h4]; omega
    · rw [if_neg (by rw [hhb, tag_ge5 (by omega)]; omega)]; simp; omega
  -- the slot's addresses
  have hga := Q812C.ga_eq hsi hg hidx hs
  rw [S.hp] at hga
  have hsA : sAddr e.1 (Q812C.zW g idx off) (Q812C.zHb g idx e.2 off) (Q812C.zF g) (Q812C.zF8 g)
      (Q812C.zU g) = g.slotAddr idx := by
    unfold sAddr gBase
    rw [show (16 * (Q812C.zW g idx off).toNat) = 16 * (Q812C.zW g idx off).toNat from rfl, hga,
      hhb32, hstr, ← BitVec.ofNat_mul]
    unfold GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have heA : eAddr e.1 (Q812C.zW g idx off) (Q812C.zHb g idx e.2 off) (Q812C.zF g) (Q812C.zF8 g)
      (Q812C.zU g) = g.slotEndAddr idx := by
    unfold eAddr; rw [hsA, hstr]
    unfold GroupDesc.slotAddr GroupDesc.slotEndAddr
    rw [add_ofNat_add, Nat.succ_mul]
    congr 2; omega
  have hEnd : g.slotEndAddr idx = e.1 + BitVec.ofNat 64 e.2 + BitVec.ofNat 64 r := by
    rw [← S.hp, add_ofNat_add, add_ofNat_add]
    unfold GroupDesc.slotAddr GroupDesc.slotEndAddr
    rw [add_ofNat_add, Nat.succ_mul]
    congr 2; omega
  have hpE : e.1 + BitVec.ofNat 64 e.2 = g.slotAddr idx + BitVec.ofNat 64 (16 * off + e.2) := by
    rw [← S.hp, add_ofNat_add]
  have hend : g.slotEndAddr idx - BitVec.ofNat 64 r = e.1 + BitVec.ofNat 64 e.2 := by
    rw [hEnd, BitVec.add_sub_cancel]
  -- the slot's bytes
  have hgr := hrep.2.2.2.1
  have hsr := (hgr g hg).2.2.2.2.2.2.2.2.2.2.1 idx hidx
  rw [hs] at hsr
  have hsuf : SlotSuffixRep s.mem (e.1 + BitVec.ofNat 64 e.2) (g.slotEndAddr idx) r := by
    rw [hpE, hr]; exact hsr.2
  have hz2 := z2_of hsi hgr _ g hg rfl idx hidx
  have hz1 : BytesAt s.mem (e.1 + BitVec.ofNat 64 e.2) [0#8] := by
    by_cases h0 : r = 0
    · have : g.slotEndAddr idx = e.1 + BitVec.ofNat 64 e.2 := by
        rw [hEnd, h0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [← this]; exact hz2
    · exact suffix0 hsuf (by omega) hEnd
  refine ⟨g.metaAddr, Q812C.zF g, st.secret, Q812C.zHb g idx e.2 off, Q812C.zW g idx off,
    Q812C.zF16 g, Q812C.zF8 g, g.availMask, g.freedMask, Q812C.zU g, BitVec.ofNat 32 r,
    ⟨⟨hAZ, ?_, ?_, ?_, ?_⟩, ⟨N.hli, N.hav, N.hfm, N.hsc, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hpub⟩⟩
  · -- tab
    intro h
    have h48 : g.sc < 48 := by
      rcases h with h | h
      · omega
      · rcases h9 with h9 | h9
        · exact h9
        · exfalso; apply h; have := h10 h9; rw [hmp, hli8]; omega
    rw [hsc]
    exact Q812C.table_read (Q812C.roData_of_loaded hld) h48
  · -- rw
    intro h
    have h5 : 5 ≤ r := by
      by_cases h4 : r ≤ 4
      · rw [hhb, tag_le4 h4] at h; omega
      · omega
    have hb5 := suffix5 hsuf h5
    rw [heA]
    have e4 := a_m4 (g.slotEndAddr idx)
    have e5 := a_m5 (g.slotEndAddr idx)
    have hw := Q812C.u32_read (Q812C.bytesAt_drop hb5 1)
    have hz := Q812C.u8_read hb5
    rw [e4, e5]
    exact ⟨hw.1, hw.2, hz.1, hz.2⟩
  · -- z1
    rw [heA, hres, hend]
    exact Q812C.u8_read hz1
  · -- z2
    rw [heA]
    exact Q812C.u8_read hz2
  · -- cls
    intro h; have := N.hB h; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  · -- mp
    intro h
    rcases N.hsc with h' | h'
    · exact (N.hB h').2.2.2.2 (by omega)
    · exact (N.hA63 h').2
  · -- str
    rw [hstr]; omega
  · -- r5
    intro h
    have h5 : 5 ≤ r := by
      by_cases h4 : r ≤ 4
      · rw [hhb, tag_le4 h4] at h; omega
      · omega
    rw [hhb, tag_ge5 h5]
    refine ⟨by omega, ?_⟩
    simp; omega
  · -- res
    rw [hres, heA, hEnd]
    have hb48 := F.bound
    have hfp := F.fp
    have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
    have e' : e.1 + BitVec.ofNat 64 e.2 + BitVec.ofNat 64 r - e.1 = BitVec.ofNat 64 (e.2 + r) := by
      rw [add_ofNat_add]; exact add_sub_left' _ _
    rw [e', BitVec.toNat_ofNat]
    omega
  · -- hend
    rw [heA, hres, hend]
  · -- rwN
    rw [hres]; simp; omega
  · -- uU
    rw [hsc]; rfl

/-! ## Both runs -/

theorem AZ.uniq_all {m : Memory} {P M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16}
    {F8 : BitVec 8} {AV FM : BitVec 32} {U : BitVec 16}
    {M' F' K' : BitVec 64} {hb' : BitVec 8} {W' F16' : BitVec 16}
    {F8' : BitVec 8} {AV' FM' : BitVec 32} {U' : BitVec 16}
    (h : Q812C.AZ m P M F K hb W F16 F8 AV FM U) (h' : Q812C.AZ m P M' F' K' hb' W' F16' F8' AV' FM' U') :
    M = M' ∧ F = F' ∧ K = K' ∧ hb = hb' ∧ W = W' ∧ F16 = F16' ∧ F8 = F8' ∧ AV = AV' ∧ FM = FM' := by
  have eW : W = W' := h.r2.symm.trans h'.r2
  subst eW
  have eM : M = M' := h.rG.symm.trans h'.rG
  subst eM
  exact ⟨rfl, h.rF.symm.trans h'.rF, h.rK1.symm.trans h'.rK1, h.r3.symm.trans h'.r3, rfl,
    h.rF16.symm.trans h'.rF16, h.rF8.symm.trans h'.rF8, h.rAV.symm.trans h'.rAV,
    h.rFM.symm.trans h'.rFM⟩

/-- A byte that is the allocator's or the image's is not a secret of `realloc`'s call. -/
theorem nsecR {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s)
    {a : BitVec 64} (ha : (¬ InLive p.L a ∧ ¬ env.others a) ∨ InImage a) :
    ¬ (Sx p (s false)).mem a := by
  have hlive : HeapLive env p.L (s false) := by
    obtain ⟨_, _, _, _, _, _, _, _, hl, _⟩ := (hc.eb false).mi
    exact hl
  have hpre := (hc.eb false).pre.1
  rintro (h | h)
  · rcases hpre.2.1 a h with h' | h'
    · rcases ha with ⟨h1, -⟩ | h2
      · exact h1 h'
      · obtain ⟨e, he, hr⟩ := h'
        exact ((hlive.2 e he).2 a hr).2.2 h2
    · rcases ha with ⟨-, h1⟩ | h2
      · exact h1 h'
      · exact env.others_offImage a h' h2
  · have h' := (hc.eb false).oth a h
    rcases ha with ⟨-, h1⟩ | h2
    · exact h1 h'
    · exact env.others_offImage a h' h2

theorem resN_lt (hb : BitVec 8) (Rw : BitVec 32) : resN hb Rw < 2 ^ 32 := by
  unfold resN; split
  · have := hb.isLt; omega
  · exact Rw.isLt

theorem sub_inj (x u v : BitVec 64) (h : x - u = x - v) : u = v := by bv_omega

/-- `decodeFacts` (`ReallocK`), proved. -/
theorem decodeFacts' {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s)
    {B : BitVec 64} (hB : ∀ b, Bp (s b) = B)
    {e : BitVec 64 × Nat} (he : blockAt p.L p.idx = some e) (h0 : ∀ b, (s b).regs.read 0 = e.1)
    (hmi : ∀ b, MInv_v2 env p.L p.R p.b p.n p.t (rE (s b) B))
    (hl : Arm64Ct.LowEq (Sx p (s false)) (rE (s false) B) (rE (s true) B)) :
    ∃ (M F K : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8) (AV FM : BitVec 32)
      (U : BitVec 16) (Rw : BitVec 32),
      (∀ b, DF (rE (s b) B).mem e.1 M F K hb W F16 F8 AV FM U Rw) ∧
      DN e.1 hb W F16 F8 AV FM F U Rw ∧
      eAddr e.1 W hb F F8 U - BitVec.ofNat 64 (resN hb Rw) = e.1 + BitVec.ofNat 64 e.2 := by
  obtain ⟨M, F, K, hb, W, F16, F8, AV, FM, U, Rw, D⟩ :=
    run1 (hmi false) (ri_E (hc.eb false) (hB false)).ld he
  obtain ⟨M', F', K', hb', W', F16', F8', AV', FM', U', Rw', D'⟩ :=
    run1 (hmi true) (ri_E (hc.eb true) (hB true)).ld he
  have hAt := D.df.az.transfer (m' := (rE (s true) B).mem) (fun a => (hl.2.2.2.2.1 a).symm)
    (fun a => (hl.2.2.2.2.2.1 a).symm)
    (fun a ha => (hl.2.2.2.2.2.2.1 a (nsecR hc (D.pub a ha))).symm)
  obtain ⟨eM, eF, eK, ehb, eW, eF16, eF8, eAV, eFM⟩ := AZ.uniq_all hAt D'.df.az
  subst eM eF eK ehb eW eF16 eF8 eAV eFM
  have eU : U = U' := D.uU.trans D'.uU.symm
  subst eU
  have eR : resN hb Rw = resN hb Rw' := by
    have h1 := sub_inj _ _ _ (D.hend.trans D'.hend.symm)
    have h2 := congrArg BitVec.toNat h1
    have := resN_lt hb Rw
    have := resN_lt hb Rw'
    simp only [BitVec.toNat_ofNat] at h2
    omega
  have eRw : Rw = Rw' := BitVec.eq_of_toNat_eq (by rw [D.rwN, D'.rwN, eR])
  subst eRw
  refine ⟨M, F, K, hb, W, F16, F8, AV, FM, U, Rw, fun b => ?_, D.dn, D.hend⟩
  cases b
  · exact D.df
  · exact D'.df

end Q812Re

end
end

section
section
/-!
# q812 `realloc` in place: the pure state after `set_size` (`Q812Rq`)

One `userAlloc` slot of one group gets a new request size (`rqS`): every invariant of the pure
state that `MInv_v2` asks for (`StateInv`, `MExtraInv`, `NoEmptyTrimmed`, `MSep`) carries over when
the new size still fits the slot, and the user blocks change in that one entry (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-- Group `x` with slot `idx` set to `sl` when `x` is group `gid`. -/
def rqG (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc) : GroupDesc :=
  { x with slots := if x.groupId = gid then x.slots.set idx sl else x.slots }

/-- The pure state with slot `idx` of group `gid` set to `sl`. -/
def rqS (st : MallocngState) (gid idx : Nat) (sl : SlotStatus) : MallocngState :=
  { st with groups := st.groups.map (rqG gid idx sl) }

theorem rqG_ne {gid idx : Nat} {sl : SlotStatus} {x : GroupDesc} (h : x.groupId ≠ gid) :
    rqG gid idx sl x = x := by
  cases x; simp_all [rqG]

theorem rqG_len (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc) :
    (rqG gid idx sl x).slots.length = x.slots.length := by
  unfold rqG; split <;> simp

theorem rqG_get (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc) (j : Nat)
    (hj : j < (rqG gid idx sl x).slots.length) :
    (rqG gid idx sl x).slots[j] =
      if x.groupId = gid ∧ idx = j then sl else x.slots[j]'(by rw [rqG_len] at hj; exact hj) := by
  by_cases hx : x.groupId = gid
  · simp only [rqG, hx, if_true, List.getElem_set, true_and]
  · simp only [rqG, hx, if_false, false_and]

theorem mem_rq {st : MallocngState} {gid idx : Nat} {sl : SlotStatus} {y : GroupDesc}
    (hy : y ∈ (rqS st gid idx sl).groups) : ∃ x ∈ st.groups, rqG gid idx sl x = y :=
  List.mem_map.1 hy

theorem rq_mem {st : MallocngState} {gid idx : Nat} {sl : SlotStatus} {x : GroupDesc}
    (hx : x ∈ st.groups) : rqG gid idx sl x ∈ (rqS st gid idx sl).groups :=
  List.mem_map_of_mem hx

theorem map_rq {β : Type} {gid idx : Nat} {sl : SlotStatus} (φ : GroupDesc → β) (hφ : ∀ x, φ (rqG gid idx sl x) = φ x)
    (l : List GroupDesc) : (l.map (rqG gid idx sl)).map φ = l.map φ := by
  rw [List.map_map]; exact List.map_congr_left (fun x _ => hφ x)

/-- The `meta` address of group `i` (`0` if none). -/
def fmeta (st : MallocngState) (i : Nat) : BitVec 64 :=
  match st.groups.find? (fun x => x.groupId == i) with
  | some x => x.metaAddr
  | none => 0#64

theorem find_rq (st : MallocngState) (gid idx : Nat) (sl : SlotStatus) (i : Nat) :
    fmeta (rqS st gid idx sl) i = fmeta st i := by
  unfold fmeta
  show (match (st.groups.map (rqG gid idx sl)).find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == i) ∘ rqG gid idx sl) = (fun x => x.groupId == i) := rfl
  rw [this]
  cases st.groups.find? (fun x => x.groupId == i) <;> rfl

theorem activeHead_rq (st : MallocngState) (gid idx : Nat) (sl : SlotStatus) (sc : Nat) :
    activeHeadMeta (rqS st gid idx sl) sc = activeHeadMeta st sc := by
  unfold activeHeadMeta
  show (match ((st.activeRings.getD sc []).head?) with
    | none => 0#64
    | some gid' => match (rqS st gid idx sl).groups.find? (fun g : GroupDesc => g.groupId == gid') with
      | some g => g.metaAddr
      | none => 0#64) = _
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i => exact find_rq st gid idx sl i

/-- The update: slot `idx` of `g` (a `userAlloc` slot of a slotted class) gets request `req`. -/
structure UA (st : MallocngState) (g : GroupDesc) (idx aid r0 off req : Nat) : Prop where
  hsi : StateInv st
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  hs : g.slots[idx] = .userAlloc aid r0 off
  hfit : 16 * off + req + 4 ≤ g.stride
  hreq : req < MMAP_THRESHOLD
  hsc : g.sc < 48

theorem UA.eq {st : MallocngState} {g : GroupDesc} {idx aid r0 off req : Nat}
    (U : UA st g idx aid r0 off req) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId = g.groupId) : x = g :=
  nodup_map_inj (si_ids U.hsi) hx U.hg h

/-- The slots of an updated group: unchanged, or the new slot at `idx` of `g`. -/
theorem UA.get {st : MallocngState} {g : GroupDesc} {idx aid r0 off req : Nat}
    (U : UA st g idx aid r0 off req) {x : GroupDesc} (hx : x ∈ st.groups) (j : Nat)
    (hj : j < (rqG g.groupId idx (.userAlloc aid req off) x).slots.length) :
    ((rqG g.groupId idx (.userAlloc aid req off) x).slots[j] =
        x.slots[j]'(by rw [rqG_len] at hj; exact hj) ∧ ¬ (x = g ∧ j = idx)) ∨
      (x = g ∧ j = idx ∧ (rqG g.groupId idx (.userAlloc aid req off) x).slots[j] =
        .userAlloc aid req off) := by
  rw [rqG_get]
  by_cases h : x.groupId = g.groupId ∧ idx = j
  · right
    obtain ⟨h1, h2⟩ := h
    exact ⟨U.eq hx h1, h2.symm, by rw [if_pos ⟨h1, h2⟩]⟩
  · left
    refine ⟨by rw [if_neg h], fun ⟨h1, h2⟩ => h ⟨by rw [h1], h2.symm⟩⟩

/-! ## `StateInv` -/

/-- The slot clause of `GroupWf`. -/
def SC (st : MallocngState) (g : GroupDesc) (idx : Nat) (bitSet : Bool) (sl : SlotStatus) : Prop :=
  match sl with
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
        preq = cg.nestedBytes

theorem sc_of {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) (idx : Nat)
    (hidx : idx < g.slots.length) :
    SC st g idx (((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx))
      (g.slots[idx]'hidx) := by
  have := wf_slot hwf idx hidx
  unfold SC
  split <;> rename_i h <;> rw [h] at this <;> exact this

theorem sc_tr {st : MallocngState} {gid idx0 : Nat} {sl0 : SlotStatus} {x : GroupDesc} {j : Nat}
    {b : Bool} {sl : SlotStatus} (h : SC st x j b sl) :
    SC (rqS st gid idx0 sl0) (rqG gid idx0 sl0 x) j b sl := by
  unfold SC at h ⊢
  split at h
  · exact h
  · exact h
  · obtain ⟨a1, a2, a3, a4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := h
    exact ⟨a1, a2, a3, a4, rqG gid idx0 sl0 cg, rq_mem hcg, c1, c2, c3, c4, c5, c6, c7⟩

theorem gwf_rq {st : MallocngState} {g : GroupDesc} {idx aid r0 off req : Nat}
    (U : UA st g idx aid r0 off req) {x : GroupDesc} (hx : x ∈ st.groups) :
    GroupWf (rqS st g.groupId idx (.userAlloc aid req off))
      (rqG g.groupId idx (.userAlloc aid req off) x) := by
  have hwf := si_wf U.hsi x hx
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24⟩ := hwf
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16,
    by rw [rqG_len]; exact c17, c18, c19, c20, c21, c22, ?_, ?_⟩
  · intro h1 h2 g2 hg2 h3 h4
    obtain ⟨y, hy, rfl⟩ := mem_rq hg2
    exact c23 h1 h2 y hy h3 h4
  · intro j hj
    show SC _ _ j _ _
    rcases U.get hx j hj with ⟨e, hne⟩ | ⟨rfl, hji, e⟩
    · rw [e]
      exact sc_tr (sc_of (si_wf U.hsi x hx) j _)
    · subst hji
      rw [e]
      have h0 := sc_of (si_wf U.hsi _ hx) _ U.hidx
      rw [U.hs] at h0
      obtain ⟨a1, a2, a3, -, -, -⟩ := h0
      have hr := U.hreq
      have hs := U.hsc
      refine ⟨a1, a2, a3, U.hfit, fun h => by unfold MMAP_THRESHOLD at hr h; omega,
        fun h => by simp only [rqG] at h; unfold MMAP_SC at h; omega⟩

theorem filterMap_set_same {α β : Type} (φ : α → Option β) :
    ∀ (l : List α) (i : Nat) (a : α) (hi : i < l.length), φ (l[i]) = φ a →
      (l.set i a).filterMap φ = l.filterMap φ
  | [], _, _, hi, _ => by simp at hi
  | x :: l, 0, a, hi, h => by
    simp only [List.set_cons_zero, List.filterMap_cons]
    simp only [List.getElem_cons_zero] at h
    rw [h]
  | x :: l, i + 1, a, hi, h => by
    simp only [List.set_cons_succ, List.filterMap_cons]
    rw [filterMap_set_same φ l i a (by simp at hi; omega) h]

theorem uids_rq {st : MallocngState} {g : GroupDesc} {idx aid r0 off req : Nat}
    (U : UA st g idx aid r0 off req) {x : GroupDesc} (hx : x ∈ st.groups) :
    userAllocIds (rqG g.groupId idx (.userAlloc aid req off) x) = userAllocIds x := by
  by_cases h : x.groupId = g.groupId
  · have := U.eq hx h
    subst this
    unfold userAllocIds
    simp only [rqG, if_true]
    refine filterMap_set_same _ _ _ _ U.hidx ?_
    rw [U.hs]
  · rw [rqG_ne h]

theorem flatMap_map_congr {α β : Type} (f : α → α) (φ : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, φ (f x) = φ x) → (l.map f).flatMap φ = l.flatMap φ
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.flatMap_cons]
    rw [h x (by simp), flatMap_map_congr f φ l (fun y hy => h y (by simp [hy]))]

theorem stateInv_rq {st : MallocngState} {g : GroupDesc} {idx aid r0 off req : Nat}
    (U : UA st g idx aid r0 off req) : StateInv (rqS st g.groupId idx (.userAlloc aid req off)) := by
  have hsi := U.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  have hid : ((rqS st g.groupId idx (.userAlloc aid req off)).groups.map GroupDesc.groupId) =
      st.groups.map GroupDesc.groupId := map_rq _ (fun _ => rfl) _
  have hma : ((rqS st g.groupId idx (.userAlloc aid req off)).groups.map GroupDesc.metaAddr) =
      st.groups.map GroupDesc.metaAddr := map_rq _ (fun _ => rfl) _
  refine ⟨c1, c2, c3, c4, c5, c6, ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    by rw [hid]; exact c21, by rw [hma]; exact c22, by rw [hma]; exact c23, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := c7 h0
    exact ⟨d1, d2, d3, d4, d5, by show st.groups.map _ = []; rw [d6]; rfl, d7⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_rq hy
    exact gwf_rq U hx
  · intro y hy pid pidx hps
    obtain ⟨x, hx, rfl⟩ := mem_rq hy
    obtain ⟨pg, hpg, hpid, hpi, preq, poff, hpsl⟩ := c25 x hx pid pidx hps
    refine ⟨_, rq_mem hpg, hpid, by rw [rqG_len]; exact hpi, preq, poff, ?_⟩
    rcases U.get hpg pidx (by rw [rqG_len]; exact hpi) with ⟨e, -⟩ | ⟨rfl, rfl, -⟩
    · rw [e]; exact hpsl
    · rw [U.hs] at hpsl; cases hpsl
  · intro sc hsc
    obtain ⟨d1, d2, d3, d4⟩ := c26 sc hsc
    refine ⟨d1, fun i hi => ?_, fun i hi y hy hyi => ?_, fun i hi y hy hyi => ?_⟩
    · obtain ⟨x, hx, h1, h2⟩ := d2 i hi
      exact ⟨_, rq_mem hx, h1, h2⟩
    · obtain ⟨x, hx, rfl⟩ := mem_rq hy
      exact d3 i hi x hx hyi
    · obtain ⟨x, hx, rfl⟩ := mem_rq hy
      have := d4 i hi x hx hyi
      have hl : ((st.activeRings[sc]'hsc).map (fmeta (rqS st g.groupId idx (.userAlloc aid req off)))) =
          ((st.activeRings[sc]'hsc).map (fmeta st)) :=
        List.map_congr_left (fun i _ => find_rq st _ _ _ i)
      show (rqG _ _ _ x).prevMeta =
          ringPrev ((st.activeRings[sc]'hsc).map (fmeta (rqS st g.groupId idx (.userAlloc aid req off)))) i ∧
        (rqG _ _ _ x).nextMeta =
          ringNext ((st.activeRings[sc]'hsc).map (fmeta (rqS st g.groupId idx (.userAlloc aid req off)))) i
      rw [hl]
      exact this
  · obtain ⟨d1, d2⟩ := c27
    refine ⟨?_, fun y hy h => ?_⟩
    · show ((st.groups.map _).flatMap userAllocIds).Nodup
      rw [flatMap_map_congr _ _ _ (fun x hx => uids_rq U hx)]
      exact d1
    · obtain ⟨x, hx, rfl⟩ := mem_rq hy
      exact d2 x hx h
  · obtain ⟨d1, d2, d3, d4⟩ := c28
    refine ⟨d1, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;>
      obtain ⟨x, hx, rfl⟩ := mem_rq hy
    · exact d2 x hx
    · exact d3 x hx
    · exact d4 x hx

/-! ## `MExtraInv`, `NoEmptyTrimmed`, `MSep`, accounting -/

theorem empty_rq {gid idx aid req off : Nat} {x : GroupDesc}
    (h : GroupEmpty (rqG gid idx (.userAlloc aid req off) x)) : GroupEmpty x := by
  by_cases hx : x.groupId = gid
  · by_cases hi : idx < x.slots.length
    · exfalso
      have hm : SlotStatus.userAlloc aid req off ∈ (rqG gid idx (.userAlloc aid req off) x).slots := by
        simp only [rqG, hx, if_true]
        exact List.mem_iff_getElem.2 ⟨idx, by simpa using hi, by simp⟩
      obtain ⟨_, h1⟩ := h _ hm
      cases h1
    · have e : (rqG gid idx (.userAlloc aid req off) x).slots = x.slots := by
        simp only [rqG, hx, if_true]; rw [List.set_eq_take_append_cons_drop, if_neg hi]
      intro sl hsl; exact h sl (by rw [e]; exact hsl)
  · rwa [rqG_ne hx] at h

theorem mextra_rq {st : MallocngState} {gid idx aid req off : Nat} (h : MExtraInv st) :
    MExtraInv (rqS st gid idx (.userAlloc aid req off)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy he => ?_, fun y1 hy1 y2 hy2 he1 he2 hsc => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_rq hy; exact h1 x hx (empty_rq he)
  · obtain ⟨x1, hx1, rfl⟩ := mem_rq hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_rq hy2
    exact h2 x1 hx1 x2 hx2 (empty_rq he1) (empty_rq he2) hsc
  · obtain ⟨x, hx, rfl⟩ := mem_rq hy; exact h3 x hx

theorem net_rq {st : MallocngState} {gid idx aid req off : Nat} (h : NoEmptyTrimmed st) :
    NoEmptyTrimmed (rqS st gid idx (.userAlloc aid req off)) := by
  intro y hy ht he
  obtain ⟨x, hx, rfl⟩ := mem_rq hy
  exact h x hx ht (empty_rq he)

theorem top_rq {st : MallocngState} {gid idx : Nat} {sl : SlotStatus} {a : BitVec 64} :
    InTopGroup (rqS st gid idx sl) a ↔ InTopGroup st a := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := mem_rq hy
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨_, rq_mem hx, h1, h2⟩

theorem reg_rq {st : MallocngState} {gid idx : Nat} {sl : SlotStatus} {rs : List (BitVec 64 × Nat)}
    {a : BitVec 64} : InMRegion (rqS st gid idx sl) rs a ↔ InMRegion st rs a := by
  unfold InMRegion; rw [top_rq]; exact Iff.rfl

theorem msep_rq {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {gid idx : Nat}
    {sl : SlotStatus} (h : MSep env st rs) : MSep env (rqS st gid idx sl) rs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a ha => h1 a (reg_rq.1 ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
    fun a ha => h3 a (top_rq.1 ha), h4, h5, h6, h7, h8⟩
  obtain ⟨x1, hx1, rfl⟩ := mem_rq hy1
  obtain ⟨x2, hx2, rfl⟩ := mem_rq hy2
  exact h2 x1 hx1 x2 hx2 p1 p2 hid a r1

theorem mPhys_rq (st : MallocngState) (gid idx : Nat) (sl : SlotStatus) :
    mPhys (rqS st gid idx sl) = mPhys st := by
  unfold mPhys
  show 4096 * st.metaAreas.length + ((st.groups.map (rqG gid idx sl)).map GroupDesc.physBytes).sum = _
  rw [map_rq _ (fun _ => rfl)]

/-! ## The user blocks -/

/-- The user blocks of one group. -/
def UB (g : GroupDesc) : List (BitVec 64 × Nat) :=
  (g.slots.zipIdx).filterMap fun x =>
    match x.1 with
    | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
    | _ => none

theorem ub_eq (st : MallocngState) : userBlocks st = st.groups.flatMap UB := rfl

theorem zipIdx_set {α : Type} (l : List α) (i k : Nat) (a : α) :
    (l.set i a).zipIdx k = (l.zipIdx k).set i (a, k + i) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_zipIdx, List.getElem_set]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem filterMap_set_split {α β : Type} (φ : α → Option β) {u v : β} {y : α} :
    ∀ (M : List α) (i : Nat) (hi : i < M.length), φ (M[i]) = some u → φ y = some v →
      ∃ A B, M.filterMap φ = A ++ u :: B ∧ (M.set i y).filterMap φ = A ++ v :: B
  | [], _, hi, _, _ => by simp at hi
  | x :: l, 0, hi, h, hy => by
    simp only [List.getElem_cons_zero] at h
    exact ⟨[], l.filterMap φ, by simp [h], by simp [hy]⟩
  | x :: l, i + 1, hi, h, hy => by
    simp only [List.getElem_cons_succ] at h
    obtain ⟨A, B, h1, h2⟩ := filterMap_set_split φ l i (by simp at hi; omega) h hy
    cases hx : φ x with
    | none => exact ⟨A, B, by simp [hx, h1], by simp [hx, h2]⟩
    | some w => exact ⟨w :: A, B, by simp [hx, h1],
        by simp [hx, h2]⟩

theorem ub_split {st : MallocngState} {g : GroupDesc} {idx aid r0 off req : Nat}
    (U : UA st g idx aid r0 off req) :
    ∃ A B, userBlocks st = A ++ (g.slotAddr idx + BitVec.ofNat 64 (16 * off), r0) :: B ∧
      userBlocks (rqS st g.groupId idx (.userAlloc aid req off)) =
        A ++ (g.slotAddr idx + BitVec.ofNat 64 (16 * off), req) :: B := by
  obtain ⟨G1, G2, hG⟩ := List.append_of_mem U.hg
  have hn := si_ids U.hsi
  rw [hG, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨-, ⟨hn2, -⟩, hn3⟩ := hn
  have k1 : ∀ x ∈ G1, UB (rqG g.groupId idx (.userAlloc aid req off) x) = UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId :=
      hn3 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self)
    rw [rqG_ne this]
  have k2 : ∀ x ∈ G2, UB (rqG g.groupId idx (.userAlloc aid req off) x) = UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId := fun e => hn2 (e ▸ List.mem_map_of_mem hx)
    rw [rqG_ne this]
  -- the group itself
  have hz : idx < (g.slots.zipIdx).length := by simp [U.hidx]
  have hzi : (g.slots.zipIdx)[idx] = (g.slots[idx]'U.hidx, idx) := by
    simp [List.getElem_zipIdx]
  obtain ⟨A, B, h1, h2⟩ := filterMap_set_split
    (fun x : SlotStatus × Nat =>
      match x.1 with
      | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
      | _ => none) (y := (.userAlloc aid req off, idx)) (g.slots.zipIdx) idx hz
    (by rw [hzi, U.hs]) rfl
  have hg' : UB (rqG g.groupId idx (.userAlloc aid req off) g) =
      ((g.slots.zipIdx).set idx (.userAlloc aid req off, idx)).filterMap
        (fun x : SlotStatus × Nat =>
          match x.1 with
          | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
          | _ => none) := by
    rw [← show (g.slots.set idx (.userAlloc aid req off)).zipIdx =
        (g.slots.zipIdx).set idx (.userAlloc aid req off, idx) by rw [zipIdx_set]; simp]
    unfold UB; simp only [rqG, if_true]; rfl
  refine ⟨G1.flatMap UB ++ A, B ++ G2.flatMap UB, ?_, ?_⟩
  · rw [ub_eq, hG, List.flatMap_append, List.flatMap_cons]
    show _ ++ (List.filterMap _ _ ++ _) = _
    rw [h1]; simp
  · rw [ub_eq]
    show List.flatMap UB (st.groups.map _) = _
    rw [hG, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
      flatMap_map_congr _ _ _ k1, flatMap_map_congr _ _ _ k2, hg', h2]
    simp

theorem perm_replace {α : Type} {L A B : List α} {e e' : α} {i : Nat}
    (hL : L.Perm (A ++ e :: B)) (he : L[i]? = some e) :
    (L.eraseIdx i ++ [e']).Perm (A ++ e' :: B) := by
  obtain ⟨hi, hge⟩ := List.getElem?_eq_some_iff.1 he
  have hL' : L = L.take i ++ e :: L.drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i L]
    rw [List.drop_eq_getElem_cons hi, hge]
  rw [List.eraseIdx_eq_take_drop_succ]
  rw [hL'] at hL
  have h1 : (L.take i ++ L.drop (i + 1)).Perm (A ++ B) :=
    List.Perm.cons_inv (List.perm_middle.symm.trans (hL.trans List.perm_middle))
  exact ((h1.append_right [e']).trans (List.perm_append_singleton _ _)).trans List.perm_middle.symm

theorem mabs_rq {st : MallocngState} {g : GroupDesc} {idx aid r0 off req : Nat}
    (U : UA st g idx aid r0 off req) {L : Live} (habs : MAbs st L) {i : Nat}
    (he : L[i]? = some (g.slotAddr idx + BitVec.ofNat 64 (16 * off), r0)) :
    MAbs (rqS st g.groupId idx (.userAlloc aid req off))
      (L.eraseIdx i ++ [(g.slotAddr idx + BitVec.ofNat 64 (16 * off), req)]) := by
  obtain ⟨A, B, h1, h2⟩ := ub_split U
  unfold MAbs at *
  rw [h2]
  rw [h1] at habs
  exact perm_replace habs he

end Q812Rq

end
end

section
section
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
open Q812C (LC upd rd_wr TR cst fsub64 fsub32)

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

def bfK (u : Nat) : Nat := (debruijn32Bytes.getD (sizeClassDebruijnIdx (BitVec.ofNat 32 u)) 0#8).toNat
def bfB (u : Nat) : Nat := (bfK u - 1) * 4
def bfC (u : Nat) : Nat := if sizeClassUnits (bfB u + 1) < u then bfB u + 2 else bfB u
def bfCls (u : Nat) : Nat := if u ≤ sizeClassUnits (bfC u) then bfC u else bfC u + 1

def bfOk (u : Nat) : Bool := decide (1 ≤ bfK u ∧ bfB u + 3 < 48 ∧ bfCls u ≤ 47)

theorem bf_all : (List.range 8192).all (fun u => decide (u < 11) || bfOk u) = true := by
  decide +kernel

theorem bf_ok (u : Nat) (h1 : 11 ≤ u) (h2 : u ≤ 8191) :
    1 ≤ bfK u ∧ bfB u + 3 < 48 ∧ bfCls u ≤ 47 := by
  have := List.all_eq_true.1 bf_all u (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · omega
  · simpa [bfOk] using h

theorem deb_tab : ∀ i, i < 32 → scriptElfAt (0x580 + i) = debruijn32Bytes.getD i 0#8 := by
  decide +kernel

theorem deb_read {m : Memory} (h : Q812C.RoData m) {i : Nat} (hi : i < 32) :
    m.read8 (0x1000580#64 + BitVec.ofNat 64 i) = debruijn32Bytes.getD i 0#8 ∧
    m.canRead (0x1000580#64 + BitVec.ofNat 64 i) 1 = true := by
  have e : 0x1000580#64 + BitVec.ofNat 64 i = 0x1000000#64 + BitVec.ofNat 64 (0x580 + i) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [e]
  refine ⟨by rw [(h _ (by omega)).2.2, deb_tab i hi], Q812C.canRead_of 1 _ (fun j hj => ?_)⟩
  have : j = 0 := by omega
  subst this
  simp only [BitVec.add_zero]
  exact ⟨(h _ (by omega)).1, (h _ (by omega)).2.1⟩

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

/-- The registers kept from the decode. -/
def kD : List (BitVec 5) := [3#5, 4#5, 5#5, 6#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5]

theorem sw64 (u : Nat) (h : u < 2 ^ 32) : BitVec.ofNat 64 u = BitVec.setWidth 64 (BitVec.ofNat 32 u) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sx_small (c : Nat) (h : c < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 c) = BitVec.ofNat 64 c := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · simp [BitVec.msb_eq_decide]; omega

theorem units_le : ∀ i, i < 48 → sizeClassUnits i ≤ 8191 := by decide

theorem kD_upd {v : BitVec 5 → BitVec 64} {d : BitVec 5} (x : BitVec 64) (hd : d ∉ kD) :
    ∀ j ∈ kD, upd v d x j = v j := by
  intro j hj
  have : j ≠ d := fun h => hd (h ▸ hj)
  simp [upd, this]

def clsOf (u c0 : Nat) : Nat := if u ≤ sizeClassUnits c0 then c0 else c0 + 1

/-- The `csinc` at `0x100cf78`. -/
theorem clsCsinc {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {u c0 : Nat}
    (hT : ∀ b, RV (E b) (T b) 0x100cf78#64 v dom
      (some (fsub64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 (sizeClassUnits c0)))))
    (hc0 : c0 < 48) (hu : u ≤ 8191)
    (h2 : 2#5 ∈ dom ∧ v 2#5 = BitVec.ofNat 64 (c0 + 1))
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom' : List (BitVec 5)),
      (∀ b, RV (E b) (T b) 0x100cf7c#64 w dom' none) →
      (∀ j ∈ kD, j ∈ dom → j ∈ dom' ∧ w j = v j) → 2#5 ∈ dom' →
      w 2#5 = BitVec.ofNat 64 (clsOf u c0 + 1) → TR k s T Q) :
    TR k s T Q := by
  have hU := units_le c0 hc0
  refine stW c hT 0xbf78 0x100cf7c#64 (.condSelect .W32 .CSINC (.gpr 2#5) (.gpr 2#5) (.gpr 2#5) .LS)
    2#5 (BitVec.ofNat 64 (clsOf u c0 + 1)) rfl (fun b => by
      rw [t_csinc32 _ 2#5 2#5 .LS (BitVec.ofNat 32 (c0 + 1)) (by rw [(hT b).rd 2#5 h2.1, h2.2]; exact sw64 _ (by omega)) rfl rfl,
        (hT b).pc]
      have e1 : (BitVec.ofNat 64 u).toNat = u := by simp; omega
      have e2 : (BitVec.ofNat 64 (sizeClassUnits c0)).toNat = sizeClassUnits c0 := by simp; omega
      rw [show ConditionHolds .LS (T b).pstate = decide (u ≤ sizeClassUnits c0) by
        rw [(hT b).flg]; unfold fsub64; rw [c_ls64, e1, e2]]
      unfold clsOf
      by_cases hh : u ≤ sizeClassUnits c0
      · simp only [hh, decide_true, if_true]; congr 2; apply BitVec.eq_of_toNat_eq; simp; omega
      · simp only [hh, decide_false, if_false]; congr 2; apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT => ?_)
  refine H T _ _ (fun b => (hT b).weak) (fun j hj hjd => ⟨List.mem_cons_of_mem _ hjd, ?_⟩)
    List.mem_cons_self (by simp [upd])
  exact kD_upd _ (by decide) j hj

/-- The compare at `0x100cf74` and the `csinc`. -/
theorem clsCmp {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hT : ∀ b, RV (E b) (T b) 0x100cf74#64 v dom (ps b)) {u c0 : Nat}
    (hc0 : c0 < 48) (hu : u ≤ 8191)
    (h0 : 0#5 ∈ dom ∧ v 0#5 = BitVec.ofNat 64 (sizeClassUnits c0)) (h1 : 1#5 ∈ dom ∧ v 1#5 = BitVec.ofNat 64 u)
    (h2 : 2#5 ∈ dom ∧ v 2#5 = BitVec.ofNat 64 (c0 + 1))
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom' : List (BitVec 5)),
      (∀ b, RV (E b) (T b) 0x100cf7c#64 w dom' none) →
      (∀ j ∈ kD, j ∈ dom → j ∈ dom' ∧ w j = v j) → 2#5 ∈ dom' →
      w 2#5 = BitVec.ofNat 64 (clsOf u c0 + 1) → TR k s T Q) :
    TR k s T Q := by
  refine stF c hT 0xbf74 0x100cf78#64 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0)
    (fsub64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 (sizeClassUnits c0))) rfl
    (fun b => by simp [(hT b).rd 1#5 h1.1, h1.2, (hT b).rd 0#5 h0.1, h0.2, (hT b).pc, fsub64]) (fun T hT => ?_)
  exact clsCsinc c hT hc0 hu h2 H

/-- From `0x100cf6c`: the final table lookup and `csinc`. -/
theorem clsTail {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hT : ∀ b, RV (E b) (T b) 0x100cf6c#64 v dom (ps b)) {u c0 : Nat}
    (hro : ∀ b, Q812C.RoData (E b).mem) (hc0 : c0 < 48) (hu : u ≤ 8191)
    (h0 : 0#5 ∈ dom ∧ v 0#5 = BitVec.ofNat 64 c0) (h1 : 1#5 ∈ dom ∧ v 1#5 = BitVec.ofNat 64 u)
    (h2 : 2#5 ∈ dom ∧ v 2#5 = BitVec.ofNat 64 (c0 + 1)) (h7 : 7#5 ∈ dom ∧ v 7#5 = 0x1000000#64)
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom' : List (BitVec 5)),
      (∀ b, RV (E b) (T b) 0x100cf7c#64 w dom' none) →
      (∀ j ∈ kD, j ∈ dom → j ∈ dom' ∧ w j = v j) → 2#5 ∈ dom' →
      w 2#5 = BitVec.ofNat 64 (clsOf u c0 + 1) → TR k s T Q) :
    TR k s T Q := by
  have hU := units_le c0 hc0
  refine stW c hT 0xbf6c 0x100cf70#64 (.addSubImm .W64 .ADD (.gpr 7#5) (.gpr 7#5) 0x4d8#12 false)
    7#5 0x10004d8#64 rfl (fun b => by simp [(hT b).rd 7#5 h7.1, h7.2, (hT b).pc, Q812W2.addWC_add]) (fun T hT => ?_)
  refine stL c hT 0xbf70 0x100cf74#64 .W32 .H16 0#5 (.RegOffset (.gpr 7#5) (.gpr 0#5) .SXTW 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * c0)) (BitVec.ofNat 64 (sizeClassUnits c0)) rfl
    (fun b => by
      simp [(hT b).rd 0#5 (by simp [h0.1]), (hT b).rd 7#5 (by simp), upd, h0.2, sx_small c0 (by omega)]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (Q812C.table_read (hro b) hc0).2)
    (fun b => by
      simp [(Q812C.table_read (hro b) hc0).1]; apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT => ?_) (fun _ => rfl)
  refine clsCmp c hT hc0 hu ⟨List.mem_cons_self, by simp [upd]⟩
    ⟨by simp [h1.1], by simp [upd, h1.2]⟩ ⟨by simp [h2.1], by simp [upd, h2.2]⟩
    (fun T w dom' hT hk h2' hw => H T w dom' hT (fun j hj hjd => ?_) h2' hw)
  obtain ⟨m, e⟩ := hk j hj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hjd))
  refine ⟨m, ?_⟩
  rw [e, kD_upd _ (by decide) j hj, kD_upd _ (by decide) j hj]

/-- The size-class computation from `0x100cf08` to the table load at `0x100cf48`. -/
theorem clsA {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hT : ∀ b, RV (E b) (T b) 0x100cf08#64 v dom (ps b)) {u : Nat} (hq : 11 ≤ u) (hq2 : u ≤ 8191)
    (h1 : 1#5 ∈ dom ∧ v 1#5 = BitVec.ofNat 64 (u - 1))
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom' : List (BitVec 5)),
      (∀ b, RV (E b) (T b) 0x100cf48#64 w dom' (ps b)) →
      (∀ j ∈ kD, j ∈ dom → j ∈ dom' ∧ w j = v j) →
      (0#5 ∈ dom' ∧ w 0#5 = BitVec.ofNat 64 (sizeClassDebruijnIdx (BitVec.ofNat 32 u))) →
      (1#5 ∈ dom' ∧ w 1#5 = BitVec.ofNat 64 u) → (2#5 ∈ dom' ∧ w 2#5 = 0x1000580#64) →
      (7#5 ∈ dom' ∧ w 7#5 = 0x1000000#64) → (8#5 ∈ dom' ∧ w 8#5 = 0x10004d8#64) → TR k s T Q) :
    TR k s T Q := by
  refine stW c hT 0xbf08 0x100cf0c#64 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) 0x001#12 false)
    1#5 (BitVec.ofNat 64 u) rfl (fun b => by
      simp [(hT b).rd 1#5 h1.1, h1.2, (hT b).pc, Q812W2.addWC_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega) (fun T hT => ?_)
  refine stW c hT 0xbf0c 0x100cf10#64 (.moveWide .W32 .MOVZ (.gpr 9#5) 0xe629#16 0)
    9#5 0xe629#64 rfl (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stW c hT 0xbf10 0x100cf14#64 (.moveWide .W32 .MOVK (.gpr 9#5) 0x076b#16 16)
    9#5 0x076be629#64 rfl (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stW c hT 0xbf14 0x100cf18#64 (.adr true (.gpr 2#5) 0xffffffffffff4000#64)
    2#5 0x1000000#64 rfl (fun b => by
      rw [Q772.exec_adrp _ _ _ 0x100cf14#64 0x1000000#64 rfl (hT b).pc (by decide), (hT b).pc]; rfl) (fun T hT => ?_)
  have x1 : BitVec.ofNat 64 u = BitVec.setWidth 64 (BitVec.ofNat 32 u) := sw64 u (by omega)
  refine stW c hT 0xbf18 0x100cf1c#64 (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 1#5) 2 31)
    0#5 (BitVec.setWidth 64 (BitVec.ofNat 32 u >>> 2)) rfl (fun b => by
      rw [t_ubfmLsr32 _ 0#5 1#5 2 (BitVec.ofNat 32 u) (by rw [(hT b).rd 1#5 (by simp)]; simp [upd, x1]) (by omega) rfl rfl,
        (hT b).pc]; rfl) (fun T hT => ?_)
  refine stW c hT 0xbf1c 0x100cf20#64 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 0x580#12 false)
    2#5 0x1000580#64 rfl (fun b => by simp [(hT b).rd 2#5 (by simp), upd, (hT b).pc, Q812W2.addWC_add]) (fun T hT => ?_)
  refine stW c hT 0xbf20 0x100cf24#64 (.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSR 1)
    0#5 (BitVec.setWidth 64 ((BitVec.ofNat 32 u >>> 2) ||| (BitVec.ofNat 32 u >>> 1))) rfl (fun b => by
      rw [t_orrLsr _ 0#5 0#5 1#5 1 (BitVec.ofNat 32 u >>> 2) (BitVec.ofNat 32 u) (by rw [(hT b).rd 0#5 (by simp)]; simp [upd])
        (by rw [(hT b).rd 1#5 (by simp)]; simp [upd, x1]) (by omega) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  refine stW c hT 0xbf24 0x100cf28#64 (.adr true (.gpr 7#5) 0xffffffffffff4000#64)
    7#5 0x1000000#64 rfl (fun b => by
      rw [Q772.exec_adrp _ _ _ 0x100cf24#64 0x1000000#64 rfl (hT b).pc (by decide), (hT b).pc]; rfl) (fun T hT => ?_)
  refine stW c hT 0xbf28 0x100cf2c#64 (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 7#5) 0x4d8#12 false)
    8#5 0x10004d8#64 rfl (fun b => by simp [(hT b).rd 7#5 (by simp), upd, (hT b).pc, Q812W2.addWC_add]) (fun T hT => ?_)
  generalize ha0 : (BitVec.ofNat 32 u >>> 2) ||| (BitVec.ofNat 32 u >>> 1) = a0 at hT
  refine stW c hT 0xbf2c 0x100cf30#64 (.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 0#5) (.gpr 0#5) .LSR 2)
    0#5 (BitVec.setWidth 64 (a0 ||| a0 >>> 2)) rfl (fun b => by
      rw [t_orrLsr _ 0#5 0#5 0#5 2 a0 a0 (by rw [(hT b).rd 0#5 (by simp)]; simp [upd])
        (by rw [(hT b).rd 0#5 (by simp)]; simp [upd]) (by omega) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  generalize ha1 : a0 ||| a0 >>> 2 = a1 at hT
  refine stW c hT 0xbf30 0x100cf34#64 (.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 0#5) (.gpr 0#5) .LSR 4)
    0#5 (BitVec.setWidth 64 (a1 ||| a1 >>> 4)) rfl (fun b => by
      rw [t_orrLsr _ 0#5 0#5 0#5 4 a1 a1 (by rw [(hT b).rd 0#5 (by simp)]; simp [upd])
        (by rw [(hT b).rd 0#5 (by simp)]; simp [upd]) (by omega) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  generalize ha2 : a1 ||| a1 >>> 4 = a2 at hT
  refine stW c hT 0xbf34 0x100cf38#64 (.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 0#5) (.gpr 0#5) .LSR 8)
    0#5 (BitVec.setWidth 64 (a2 ||| a2 >>> 8)) rfl (fun b => by
      rw [t_orrLsr _ 0#5 0#5 0#5 8 a2 a2 (by rw [(hT b).rd 0#5 (by simp)]; simp [upd])
        (by rw [(hT b).rd 0#5 (by simp)]; simp [upd]) (by omega) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  have hsm3 : a2 ||| a2 >>> 8 = sizeClassBitSmear (BitVec.ofNat 32 u) := by
    rw [← ha2, ← ha1, ← ha0]; rfl
  rw [hsm3] at hT
  generalize ha3 : sizeClassBitSmear (BitVec.ofNat 32 u) = a3 at hT
  refine stW c hT 0xbf38 0x100cf3c#64 (.addSubImm .W32 .ADD (.gpr 10#5) (.gpr 0#5) 0x001#12 false)
    10#5 (BitVec.setWidth 64 (a3 + 1#32)) rfl (fun b => by
      rw [t_add32 _ 10#5 0#5 _ a3 (by rw [(hT b).rd 0#5 (by simp)]; simp [upd]) rfl rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  refine stW c hT 0xbf3c 0x100cf40#64 (.logicalShift .W32 .BIC (.gpr 0#5) (.gpr 10#5) (.gpr 0#5) .LSL 0)
    0#5 (BitVec.setWidth 64 ((a3 + 1#32) &&& ~~~a3)) rfl (fun b => by
      rw [t_bic32 _ 0#5 10#5 0#5 (a3 + 1#32) a3 (by rw [(hT b).rd 10#5 (by simp)]; simp [upd])
        (by rw [(hT b).rd 0#5 (by simp)]; simp [upd]) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  have hp2 : (a3 + 1#32) &&& ~~~a3 = sizeClassBitSmearP2 (BitVec.ofNat 32 u) := by
    rw [← ha3]; rfl
  rw [hp2] at hT
  refine stW c hT 0xbf40 0x100cf44#64 (.dataProc3 .W32 .MADD (.gpr 0#5) (.gpr 0#5) (.gpr 9#5) .xzr)
    0#5 (BitVec.setWidth 64 (sizeClassBitSmearP2 (BitVec.ofNat 32 u) * 0x076be629#32)) rfl (fun b => by
      rw [t_madd32 _ 0#5 0#5 9#5 (sizeClassBitSmearP2 (BitVec.ofNat 32 u)) 0x076be629#32 (by rw [(hT b).rd 0#5 (by simp)]; simp [upd])
        (by rw [(hT b).rd 9#5 (by simp)]; simp [upd]) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  refine stW c hT 0xbf44 0x100cf48#64 (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 0#5) 27 31)
    0#5 (BitVec.ofNat 64 (sizeClassDebruijnIdx (BitVec.ofNat 32 u))) rfl (fun b => by
      rw [t_ubfmLsr32 _ 0#5 0#5 27 (sizeClassBitSmearP2 (BitVec.ofNat 32 u) * 0x076be629#32)
        (by rw [(hT b).rd 0#5 (by simp)]; simp [upd]) (by omega) rfl rfl, (hT b).pc,
        dbIdx_eq]; rfl) (fun T hT => ?_)
  refine H T _ _ hT (fun j hj hjd => ⟨by simp [hjd], ?_⟩) ⟨by simp, by simp [upd]⟩ ⟨by simp, by simp [upd]⟩
    ⟨by simp, by simp [upd]⟩ ⟨by simp, by simp [upd]⟩ ⟨by simp, by simp [upd]⟩
  simp only [kD, List.mem_cons, List.mem_nil_iff, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [upd]

/-- From the table load at `0x100cf48` to `0x100cf7c`. -/
theorem clsB {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hT : ∀ b, RV (E b) (T b) 0x100cf48#64 v dom (ps b)) {u : Nat} (hq : 11 ≤ u) (hq2 : u ≤ 8191)
    (hro : ∀ b, Q812C.RoData (E b).mem)
    (h0 : 0#5 ∈ dom ∧ v 0#5 = BitVec.ofNat 64 (sizeClassDebruijnIdx (BitVec.ofNat 32 u)))
    (h1 : 1#5 ∈ dom ∧ v 1#5 = BitVec.ofNat 64 u) (h2 : 2#5 ∈ dom ∧ v 2#5 = 0x1000580#64)
    (h7 : 7#5 ∈ dom ∧ v 7#5 = 0x1000000#64) (h8 : 8#5 ∈ dom ∧ v 8#5 = 0x10004d8#64)
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom' : List (BitVec 5)),
      (∀ b, RV (E b) (T b) 0x100cf7c#64 w dom' none) →
      (∀ j ∈ kD, j ∈ dom → j ∈ dom' ∧ w j = v j) → 2#5 ∈ dom' →
      w 2#5 = BitVec.ofNat 64 (bfCls u + 1) → TR k s T Q) :
    TR k s T Q := by
  obtain ⟨bk, bb, bc⟩ := bf_ok u hq hq2
  have hi32 := dbIdx_lt (BitVec.ofNat 32 u)
  generalize hI : sizeClassDebruijnIdx (BitVec.ofNat 32 u) = I at hi32 h0
  have hK : bfK u = (debruijn32Bytes.getD I 0#8).toNat := by rw [bfK, hI]
  generalize hKK : bfK u = K at hK bk bb bc
  have hK31 : K < 32 := by rw [hK]; exact deb_lt I hi32
  refine stL c hT 0xbf48 0x100cf4c#64 .W32 .B8 0#5 (.RegOffset (.gpr 2#5) (.gpr 0#5) .UXTW 0)
    (0x1000580#64 + BitVec.ofNat 64 I) (BitVec.ofNat 64 K) rfl
    (fun b => by simp [(hT b).rd 0#5 h0.1, (hT b).rd 2#5 h2.1, h0.2, h2.2]; apply BitVec.eq_of_toNat_eq; simp; omega) (fun b => (deb_read (hro b) hi32).2)
    (fun b => by simp [(deb_read (hro b) hi32).1]; apply BitVec.eq_of_toNat_eq; simp [hK]) (fun T hT => ?_) (fun _ => rfl)
  have hB : bfB u = (K - 1) * 4 := by rw [bfB, hKK]
  rw [hB] at bb
  refine stW c hT 0xbf4c 0x100cf50#64 (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false)
    0#5 (BitVec.ofNat 64 (K - 1)) rfl (fun b => by
      rw [t_sub32n _ 0#5 0#5 _ K 1 (by rw [(hT b).rd 0#5 (by simp)]; simp [upd]) (by omega) (by omega) rfl rfl rfl,
        (hT b).pc]; rfl) (fun T hT => ?_)
  refine stW c hT 0xbf50 0x100cf54#64 (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 0#5) 30 29)
    0#5 (BitVec.ofNat 64 ((K - 1) * 4)) rfl (fun b => by
      rw [t_lsl2n _ 0#5 0#5 (K - 1) (by rw [(hT b).rd 0#5 (by simp)]; simp [upd]) (by omega) rfl rfl,
        (hT b).pc]; rfl) (fun T hT => ?_)
  refine stW c hT 0xbf54 0x100cf58#64 (.addSubImm .W32 .ADD (.gpr 2#5) (.gpr 0#5) 0x001#12 false)
    2#5 (BitVec.ofNat 64 ((K - 1) * 4 + 1)) rfl (fun b => by
      rw [t_add32n _ 2#5 0#5 _ ((K - 1) * 4) 1 (by rw [(hT b).rd 0#5 (by simp)]; simp [upd]) (by omega) rfl rfl rfl,
        (hT b).pc]; rfl) (fun T hT => ?_)
  have hU1 := units_le ((K - 1) * 4 + 1) (by omega)
  refine stL c hT 0xbf58 0x100cf5c#64 .W32 .H16 8#5 (.RegOffset (.gpr 8#5) (.gpr 2#5) .SXTW 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * ((K - 1) * 4 + 1))) (BitVec.ofNat 64 (sizeClassUnits ((K - 1) * 4 + 1))) rfl
    (fun b => by
      simp [(hT b).rd 2#5 (by simp), (hT b).rd 8#5 (by simp [h8.1]), upd, h8.2, sx_small _ (show (K - 1) * 4 + 1 < 2 ^ 31 by omega)]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (Q812C.table_read (hro b) (show (K - 1) * 4 + 1 < 48 by omega)).2)
    (fun b => by
      simp [(Q812C.table_read (hro b) (show (K - 1) * 4 + 1 < 48 by omega)).1]
      apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT => ?_) (fun _ => rfl)
  refine stF c hT 0xbf5c 0x100cf60#64 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 8#5) .LSL 0)
    (fsub64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 (sizeClassUnits ((K - 1) * 4 + 1)))) rfl
    (fun b => by simp [(hT b).rd 1#5 (by simp [h1.1]), (hT b).rd 8#5 (by simp), upd, h1.2, (hT b).pc, fsub64]) (fun T hT => ?_)
  have e1 : (BitVec.ofNat 64 u).toNat = u := by simp; omega
  have e2 : (BitVec.ofNat 64 (sizeClassUnits ((K - 1) * 4 + 1))).toNat = sizeClassUnits ((K - 1) * 4 + 1) := by
    simp; omega
  have hCls : bfCls u + 1 = (if u ≤ sizeClassUnits (bfC u) then bfC u else bfC u + 1) + 1 := by
    rw [bfCls]
  by_cases hle : u ≤ sizeClassUnits ((K - 1) * 4 + 1)
  · have hC : bfC u = (K - 1) * 4 := by rw [bfC, hB, if_neg (by omega)]
    refine stBt c hT 0xbf60 .LS 0xc#64 0x100cf6c#64 rfl ?_ (fun T hT => ?_)
    · unfold fsub64; rw [c_ls64, e1, e2]; simpa using hle
    refine clsTail c hT hro (u := u) (c0 := (K - 1) * 4) (by omega) (by omega) ⟨by simp, by simp [upd]⟩
      ⟨by simp [h1.1], by simp [upd, h1.2]⟩ ⟨by simp, by simp [upd]⟩ ⟨by simp [h7.1], by simp [upd, h7.2]⟩ (fun T w dom' hT hk h2 hw2 => ?_)
    refine H T w dom' hT (fun j hj hjd => ?_) h2 (by rw [hw2, hCls, hC]; unfold clsOf; rfl)
    obtain ⟨m, e⟩ := hk j hj (by simp [hjd])
    exact ⟨m, by rw [e]; simp only [kD, List.mem_cons, List.mem_nil_iff, or_false] at hj
                 rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [upd]⟩
  · have hC : bfC u = (K - 1) * 4 + 2 := by rw [bfC, hB, if_pos (by omega)]
    refine stBn c hT 0xbf60 .LS 0xc#64 0x100cf64#64 rfl ?_ (fun T hT => ?_)
    · unfold fsub64; rw [c_ls64, e1, e2]; simpa using hle
    refine stW c hT 0xbf64 0x100cf68#64 (.addSubImm .W32 .ADD (.gpr 2#5) (.gpr 0#5) 0x003#12 false)
      2#5 (BitVec.ofNat 64 ((K - 1) * 4 + 3)) rfl (fun b => by
        rw [t_add32n _ 2#5 0#5 _ ((K - 1) * 4) 3 (by rw [(hT b).rd 0#5 (by simp)]; simp [upd]) (by omega) rfl rfl rfl,
          (hT b).pc]; rfl) (fun T hT => ?_)
    refine stW c hT 0xbf68 0x100cf6c#64 (.addSubImm .W32 .ADD (.gpr 0#5) (.gpr 0#5) 0x002#12 false)
      0#5 (BitVec.ofNat 64 ((K - 1) * 4 + 2)) rfl (fun b => by
        rw [t_add32n _ 0#5 0#5 _ ((K - 1) * 4) 2 (by rw [(hT b).rd 0#5 (by simp)]; simp [upd]) (by omega) rfl rfl rfl,
          (hT b).pc]; rfl) (fun T hT => ?_)
    refine clsTail c hT hro (u := u) (c0 := (K - 1) * 4 + 2) (by omega) (by omega) ⟨by simp, by simp [upd]⟩
      ⟨by simp [h1.1], by simp [upd, h1.2]⟩ ⟨by simp, by simp [upd]⟩ ⟨by simp [h7.1], by simp [upd, h7.2]⟩ (fun T w dom' hT hk h2 hw2 => ?_)
    refine H T w dom' hT (fun j hj hjd => ?_) h2 (by rw [hw2, hCls, hC]; unfold clsOf; rfl)
    obtain ⟨m, e⟩ := hk j hj (by simp [hjd])
    exact ⟨m, by rw [e]; simp only [kD, List.mem_cons, List.mem_nil_iff, or_false] at hj
                 rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [upd]⟩
/-- `size_to_class(n) + 1` at `0x100cf7c`, for a request at most `131051`. -/
theorem clsRun {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {P M F : BitVec 64} {N : Nat} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8}
    {U : BitVec 16} {Rw : BitVec 32} {pf : PState}
    (hT : ∀ b, RV (E b) (T b) 0x100cef4#64 (vD P (BitVec.ofNat 64 N) M F hb W F16 F8 U Rw) dD (some pf))
    (hn : N ≤ 131051) (hro : ∀ b, Q812C.RoData (E b).mem)
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom : List (BitVec 5)) (C : Nat),
      (∀ b, RV (E b) (T b) 0x100cf7c#64 w dom none) → C ≤ 47 →
      (∀ j ∈ kD, j ∈ dom ∧ w j = vD P (BitVec.ofNat 64 N) M F hb W F16 F8 U Rw j) →
      2#5 ∈ dom → w 2#5 = BitVec.ofNat 64 (C + 1) → TR k s T Q) : TR k s T Q := by
  have v21 : vD P (BitVec.ofNat 64 N) M F hb W F16 F8 U Rw 21#5 = BitVec.ofNat 64 N := by simp [vD, vB, vA, vC]
  refine stW c hT 0xbef4 0x100cef8#64 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 21#5) 0x003#12 false)
    1#5 (BitVec.ofNat 64 (N + 3)) rfl (fun b => by
      simp [(hT b).rd 21#5 (by simp [dD]), v21, (hT b).pc, Q812W2.addWC_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega) (fun T hT => ?_)
  refine stF c hT 0xbef8 0x100cefc#64 (.addSubImm .W64 .SUBS .xzr (.gpr 1#5) 0x09f#12 false)
    (fsub64 (BitVec.ofNat 64 (N + 3)) 0x9f#64) rfl (fun b => by simp [(hT b).rd, (hT b).pc, fsub64]) (fun T hT => ?_)
  refine stW c hT 0xbefc 0x100cf00#64 (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 1#5) 4 63)
    1#5 (BitVec.ofNat 64 ((N + 3) / 16)) rfl (fun b => by
      simp (config := {decide := true}) [(hT b).rd, (hT b).pc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow] <;> omega) (fun T hT => ?_)
  refine stW c hT 0xbf00 0x100cf04#64 (.addSubImm .W32 .ADD (.gpr 2#5) (.gpr 1#5) 0x001#12 false)
    2#5 (BitVec.ofNat 64 ((N + 3) / 16 + 1)) rfl (fun b => by
      simp [(hT b).rd, (hT b).pc, awc32_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega) (fun T hT => ?_)
  by_cases hsm : N + 3 ≤ 0x9f
  · refine stBt c hT 0xbf04 .LS 0x78#64 0x100cf7c#64 rfl ?_ (fun T hT => ?_)
    · unfold fsub64; rw [c_ls64]; simp; omega
    refine H T _ _ ((N + 3) / 16) (fun b => (hT b).weak) (by omega) (fun j hj => ?_) (by simp) (by simp)
    simp only [kD, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dD]
  refine stBn c hT 0xbf04 .LS 0x78#64 0x100cf08#64 rfl ?_ (fun T hT => ?_)
  · unfold fsub64; rw [c_ls64]; simp; omega
  have hq : 11 ≤ (N + 3) / 16 + 1 := by omega
  have hq2 : (N + 3) / 16 + 1 ≤ 8191 := by omega
  obtain ⟨_, _, bc⟩ := bf_ok _ hq hq2
  refine clsA c hT hq hq2 ⟨by simp, by simp [upd]⟩ (fun T w dom' hT hk h0 h1 h2 h7 h8 => ?_)
  refine clsB c hT hq hq2 hro h0 h1 h2 h7 h8 (fun T w' dom'' hT hk' h2' hw => ?_)
  refine H T w' dom'' _ hT bc (fun j hj => ?_) h2' hw
  have hj' : j ∈ 2#5 :: 1#5 :: 1#5 :: dD := by
    simp only [kD, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dD]
  obtain ⟨m1, e1⟩ := hk j hj hj'
  obtain ⟨m2, e2⟩ := hk' j hj m1
  refine ⟨m2, ?_⟩
  rw [e2, e1]
  simp only [kD, List.mem_cons, List.mem_nil_iff, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [upd]


/-! ## `set_size` instruction semantics -/

theorem t_subs32r (u : State) (d n m : BitVec 5) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (hy : u.regs.read m = BitVec.ofNat 64 c)
    (hca : c ≤ a) (ha : a < 2 ^ 32)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .SUBS (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a - c)),
               pstate := fsub32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c), pc := u.pc + 4#64 } := by
  have e : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a) - BitVec.setWidth 32 (BitVec.ofNat 64 c)) =
      BitVec.ofNat 64 (a - c) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState,
    hd, hn, hm, hx, hy, awc32_res, fsub32]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem t_neg32 (u : State) (d m : BitVec 5) (c : Nat)
    (hy : u.regs.read m = BitVec.ofNat 64 c) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (0#32 - BitVec.ofNat 32 c)), pc := u.pc + 4#64 } := by
  have e : BitVec.setWidth 32 (BitVec.ofNat 64 c) = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    hd, hm, hy, awc32_res, e]

theorem t_cmp32i (u : State) (n : BitVec 5) (imm : BitVec 12) (a : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) u =
      { u with pstate := fsub32 (BitVec.ofNat 64 a) (BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState,
    hn, hx, fsub32]

theorem t_and255 (u : State) (d n : BitVec 5) (x : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) 0x000000ff000000ff#64) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (x % 256)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hx]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]
  rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem t_addLsl5 (u : State) (d n m : BitVec 5) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (hy : u.regs.read m = BitVec.ofNat 64 c)
    (h : a + 32 * c < 2 ^ 32)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 5) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a + 32 * c)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    hd, hn, hm, hx, hy, awc32_add]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem t_sub32w (u : State) (d n : BitVec 5) (imm : BitVec 12) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) (hc : imm.toNat = c)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 ((a + 2 ^ 32 - c) % 2 ^ 32)), pc := u.pc + 4#64 } := by
  have e : BitVec.ofNat 64 a = BitVec.setWidth 64 (BitVec.ofNat 32 a) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [t_sub32 u d n imm (BitVec.ofNat 32 a) (by rw [hx, e]) hd hn]
  have hi := imm.isLt
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 a - BitVec.setWidth 32 imm) =
      BitVec.ofNat 64 ((a + 2 ^ 32 - c) % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq; simp [hc, BitVec.toNat_sub]; omega
  rw [e2]

theorem sx_neg (r : Nat) (h0 : 0 < r) (h : r < 2 ^ 31) :
    BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 r) = 0#64 - BitVec.ofNat 64 r := by
  simp only [BitVec.zero_sub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hm : (-BitVec.ofNat 32 r).msb = true := by
    rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_neg]; omega
  simp [hm, BitVec.toNat_neg]
  omega

theorem addr_neg (eA : BitVec 64) (r : Nat) : eA + (0#64 - BitVec.ofNat 64 r) = eA - BitVec.ofNat 64 r := by
  rw [BitVec.zero_sub, ← BitVec.sub_eq_add_neg]
/-- The base state with a store applied. -/
def wE (E : Bool → State) (sz : MemWidth) (ea x : BitVec 64) : Bool → State :=
  fun b => { E b with mem := (E b).mem.writeSized sz ea x }

theorem LC.w {s E : Bool → State} (c : LC s E) {sz : MemWidth} {ea x : BitVec 64}
    (hcode : ∀ b, Q772.Code ((E b).mem.writeSized sz ea x)) : LC s (wE E sz ea x) :=
  ⟨hcode, c.run, c.dit, c.ra, c.sp⟩

/-- A store of `sz` bytes of `x` at `ea` (no writeback); the base state takes the write. -/
theorem stS {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (X' : BitVec 64) (sz : MemWidth) (rt : Reg) (addr : AddrMode) (ea x : BitVec 64)
    (hdec : decode (Q772.word o) = some (.str sz rt addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, Q772.RwN (E b).mem ea sz.bytes)
    (hx : ∀ b, (S b).readReg64 rt = x)
    (h : ∀ T : Bool → State, (∀ b, RV (wE E sz ea x b) (T b) X' v dom (ps b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have cw : ∀ b, (S b).mem.canWrite ea sz.bytes = true := fun b => by
    rw [(hS b).mem]; exact Q772.canWrite_rw (hw b)
  refine cst X o _ [.memWrite ea sz.bytes]
    (fun b => { S b with mem := (S b).mem.writeSized sz ea x, pc := X' }) hdec (lcgood c hS)
    (fun b => (hS b).pc) c.ra (lcspS c hS)
    (fun b => ?_) (fun b => ?_) (Q772.clean_write _ _) (h _ (fun b => ?_)) ha ho h4 hpv (by simp)
  · simp only [execInstPure, execStr, hal, hea b, cw b, Bool.not_true, Bool.false_eq_true, if_false, hx b,
      CpuState.setMem, CpuState.advancePC, (hS b).pc, hX']
  · have d : (S b).dit = true := (lcgood c hS b).2.2
    simp only [instEffects, d, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal, hea b, cw b, Bool.not_true, Bool.false_eq_true, if_false]
  · have H := hS b
    exact ⟨rfl, by show (S b).mem.writeSized sz ea x = (E b).mem.writeSized sz ea x; rw [H.mem],
      H.rv, H.nd, H.dl, H.sp, H.vregs, H.status, H.tp, H.fpsr, H.dit, H.excl, H.os, H.fl⟩

theorem x_b (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.setPC]

theorem eb_b (u u' : State) (off : BitVec 64) : instEffectsBase u u' (.b off) = [] := by
  simp [instEffectsBase]

theorem m3 (P : BitVec 64) : P + 0xfffffffffffffffd#64 = P - 3#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

theorem m4 (P : BitVec 64) : P + 0xfffffffffffffffc#64 = P - 4#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

theorem m5 (P : BitVec 64) : P + 0xfffffffffffffffb#64 = P - 5#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

/-- `strb w4, [x19, #-3]; mov x20, x19` at `0x100d020`. -/
theorem ssTail {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hT : ∀ b, RV (E b) (T b) 0x100d020#64 v dom (ps b)) {P : BitVec 64} {hv : Nat}
    (h4 : 4#5 ∈ dom ∧ v 4#5 = BitVec.ofNat 64 hv) (h19 : 19#5 ∈ dom ∧ v 19#5 = P)
    (hw : ∀ b, IsRw (E b).mem (P - 3#64))
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom' : List (BitVec 5)),
      (∀ b, RV (wE E .B8 (P - 3#64) (BitVec.ofNat 64 hv) b) (T b) 0x100d028#64 w dom' (ps b)) →
      20#5 ∈ dom' → w 20#5 = P → TR k s T Q) :
    TR k s T Q := by
  have hc : ∀ b, Q772.Code ((E b).mem.writeSized .B8 (P - 3#64) (BitVec.ofNat 64 hv)) := fun b =>
    Q772.code_write8 _ (c.code b) (hw b)
  refine stS c hT 0xc020 0x100d024#64 .B8 (.gpr 4#5) (.UnscaledOffset (.gpr 19#5) 0xfffffffffffffffd#64)
    (P - 3#64) (BitVec.ofNat 64 hv) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (hT b).rd 19#5 h19.1, h19.2, m3])
    (fun b => fun i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this; simpa using hw b)
    (fun b => by simp [CpuState.readReg64, (hT b).rd 4#5 h4.1, h4.2]) (fun T hT => ?_) (fun _ => rfl)
  have c' := LC.w c hc
  refine stW c' hT 0xc024 0x100d028#64 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 19#5) .LSL 0)
    20#5 P rfl (fun b => by simp [execLogicalShift, (hT b).rd 19#5 h19.1, h19.2, (hT b).pc]) (fun T hT => ?_)
  exact H T _ _ hT List.mem_cons_self (by simp [upd])

/-- `reserved ≥ 5`: `strb wzr, [x5, #-5]; str w21, [x5, #-4]` and the header tag `5` at `0x100d008`. -/
theorem ssBig {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hT : ∀ b, RV (E b) (T b) 0x100d008#64 v dom (ps b)) {P eA : BitVec 64} {r : Nat} {hb : BitVec 8}
    (h5 : 5#5 ∈ dom ∧ v 5#5 = eA) (h21 : 21#5 ∈ dom ∧ v 21#5 = BitVec.ofNat 64 r)
    (h19 : 19#5 ∈ dom ∧ v 19#5 = P)
    (hw5 : ∀ b, IsRw (E b).mem (eA - 5#64)) (hw4 : ∀ b, Q772.RwN (E b).mem (eA - 4#64) 4)
    (hhdr : ∀ b, (wE (wE E .B8 (eA - 5#64) 0#64) .W32 (eA - 4#64) (BitVec.ofNat 64 r) b).mem.read8 (P - 3#64) = hb ∧
      (wE (wE E .B8 (eA - 5#64) 0#64) .W32 (eA - 4#64) (BitVec.ofNat 64 r) b).mem.canRead (P - 3#64) 1 = true)
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom' : List (BitVec 5)),
      (∀ b, RV (wE (wE E .B8 (eA - 5#64) 0#64) .W32 (eA - 4#64) (BitVec.ofNat 64 r) b) (T b) 0x100d020#64
        w dom' (ps b)) →
      (19#5 ∈ dom' ∧ w 19#5 = P) → (4#5 ∈ dom' ∧ w 4#5 = BitVec.ofNat 64 (hb.toNat % 32 + 160)) →
      TR k s T Q) :
    TR k s T Q := by
  have hc1 : ∀ b, Q772.Code ((E b).mem.writeSized .B8 (eA - 5#64) 0#64) := fun b =>
    Q772.code_write8 _ (c.code b) (hw5 b)
  refine stS c hT 0xc008 0x100d00c#64 .B8 .xzr (.UnscaledOffset (.gpr 5#5) 0xfffffffffffffffb#64)
    (eA - 5#64) 0#64 rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (hT b).rd 5#5 h5.1, h5.2, m5])
    (fun b => fun i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this; simpa using hw5 b)
    (fun b => by simp [CpuState.readReg64]) (fun T hT => ?_) (fun _ => rfl)
  have c1 := LC.w c hc1
  have hw4' : ∀ b, Q772.RwN (wE E .B8 (eA - 5#64) 0#64 b).mem (eA - 4#64) 4 := fun b =>
    Q772.rwN_write8 _ _ (hw4 b)
  have hc2 : ∀ b, Q772.Code ((wE E .B8 (eA - 5#64) 0#64 b).mem.writeSized .W32 (eA - 4#64)
      (BitVec.ofNat 64 r)) := fun b => Q772.code_write32 _ (c1.code b) (hw4' b)
  refine stS c1 hT 0xc00c 0x100d010#64 .W32 (.gpr 21#5) (.UnscaledOffset (.gpr 5#5) 0xfffffffffffffffc#64)
    (eA - 4#64) (BitVec.ofNat 64 r) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (hT b).rd 5#5 h5.1, h5.2, m4])
    (fun b => hw4' b)
    (fun b => by simp [CpuState.readReg64, (hT b).rd 21#5 h21.1, h21.2]) (fun T hT => ?_) (fun _ => rfl)
  have c2 := LC.w c1 hc2
  refine stL c2 hT 0xc010 0x100d014#64 .W32 .B8 21#5 (.UnscaledOffset (.gpr 19#5) 0xfffffffffffffffd#64)
    (P - 3#64) (BitVec.setWidth 64 hb) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (hT b).rd 19#5 h19.1, h19.2, m3])
    (fun b => (hhdr b).2) (fun b => by simp [(hhdr b).1]) (fun T hT => ?_) (fun _ => rfl)
  refine stW c2 hT 0xc014 0x100d018#64 (.logicalImm .W32 .AND (.gpr 21#5) (.gpr 21#5) 0x0000001f0000001f#64)
    21#5 (BitVec.ofNat 64 (hb.toNat % 32)) rfl
    (fun b => by simp [(hT b).rd 21#5 (by simp), upd, (hT b).pc]; rw [Q812C.v1]) (fun T hT => ?_)
  refine stW c2 hT 0xc018 0x100d01c#64 (.addSubImm .W32 .SUB (.gpr 21#5) (.gpr 21#5) 0x060#12 false)
    21#5 (BitVec.ofNat 64 ((hb.toNat % 32 + 2 ^ 32 - 96) % 2 ^ 32)) rfl
    (fun b => by
      rw [t_sub32w _ 21#5 21#5 _ (hb.toNat % 32) 96 (by rw [(hT b).rd 21#5 (by simp)]; simp [upd]) (by omega)
        rfl rfl rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  have e : (hb.toNat % 32 + 2 ^ 32 - 96) % 2 ^ 32 % 256 = hb.toNat % 32 + 160 := by omega
  refine stW c2 hT 0xc01c 0x100d020#64 (.logicalImm .W32 .AND (.gpr 4#5) (.gpr 21#5) 0x000000ff000000ff#64)
    4#5 (BitVec.ofNat 64 (hb.toNat % 32 + 160)) rfl
    (fun b => by
      rw [t_and255 _ 4#5 21#5 ((hb.toNat % 32 + 2 ^ 32 - 96) % 2 ^ 32) (by rw [(hT b).rd 21#5 (by simp)]; simp [upd]) rfl rfl, e, (hT b).pc]; rfl)
    (fun T hT => ?_)
  exact H T _ _ hT ⟨by simp [h19.1], by simp [upd, h19.2]⟩ ⟨List.mem_cons_self, by simp [upd]⟩

/-- `1 ≤ reserved ≤ 4`: the header tag `reserved` at `0x100d034`. -/
theorem ssSmall {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hT : ∀ b, RV (E b) (T b) 0x100d034#64 v dom (ps b)) {P : BitVec 64} {r : Nat} {hb : BitVec 8}
    (hr : r ≤ 4) (h21 : 21#5 ∈ dom ∧ v 21#5 = BitVec.ofNat 64 r) (h19 : 19#5 ∈ dom ∧ v 19#5 = P)
    (hhdr : ∀ b, (E b).mem.read8 (P - 3#64) = hb ∧ (E b).mem.canRead (P - 3#64) 1 = true)
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom' : List (BitVec 5)),
      (∀ b, RV (E b) (T b) 0x100d020#64 w dom' (ps b)) →
      (19#5 ∈ dom' ∧ w 19#5 = P) → (4#5 ∈ dom' ∧ w 4#5 = BitVec.ofNat 64 (hb.toNat % 32 + 32 * r)) →
      TR k s T Q) :
    TR k s T Q := by
  refine stL c hT 0xc034 0x100d038#64 .W32 .B8 0#5 (.UnscaledOffset (.gpr 19#5) 0xfffffffffffffffd#64)
    (P - 3#64) (BitVec.setWidth 64 hb) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (hT b).rd 19#5 h19.1, h19.2, m3])
    (fun b => (hhdr b).2) (fun b => by simp [(hhdr b).1]) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xc038 0x100d03c#64 (.logicalImm .W32 .AND (.gpr 0#5) (.gpr 0#5) 0x0000001f0000001f#64)
    0#5 (BitVec.ofNat 64 (hb.toNat % 32)) rfl
    (fun b => by simp [(hT b).rd 0#5 (by simp), upd, (hT b).pc]; rw [Q812C.v1]) (fun T hT => ?_)
  refine stW c hT 0xc03c 0x100d040#64 (.addSubShift .W32 .ADD (.gpr 21#5) (.gpr 0#5) (.gpr 21#5) .LSL 5)
    21#5 (BitVec.ofNat 64 (hb.toNat % 32 + 32 * r)) rfl
    (fun b => by
      rw [t_addLsl5 _ 21#5 0#5 21#5 (hb.toNat % 32) r (by rw [(hT b).rd 0#5 (by simp)]; simp [upd])
        (by rw [(hT b).rd 21#5 (by simp [h21.1])]; simp [upd, h21.2]) (by omega) rfl rfl rfl, (hT b).pc]; rfl)
    (fun T hT => ?_)
  have e : (hb.toNat % 32 + 32 * r) % 256 = hb.toNat % 32 + 32 * r := by omega
  refine stW c hT 0xc040 0x100d044#64 (.logicalImm .W32 .AND (.gpr 4#5) (.gpr 21#5) 0x000000ff000000ff#64)
    4#5 (BitVec.ofNat 64 (hb.toNat % 32 + 32 * r)) rfl
    (fun b => by
      rw [t_and255 _ 4#5 21#5 (hb.toNat % 32 + 32 * r) (by rw [(hT b).rd 21#5 (by simp)]; simp [upd]) rfl rfl, e, (hT b).pc]; rfl)
    (fun T hT => ?_)
  refine stB c hT 0xc044 (.b 0xffffffffffffffdc#64) 0x100d020#64 rfl
    (fun b => by rw [x_b, (hT b).pc, show (0x100d044#64 : BitVec 64) + 0xffffffffffffffdc#64 = 0x100d020#64 by decide])
    (fun T hT => ?_)
  exact H T _ _ hT ⟨by simp [h19.1], by simp [upd, h19.2]⟩ ⟨List.mem_cons_self, by simp [upd]⟩

theorem ne_P3 {P eA : BitVec 64} {A k : Nat} (hP : 3 ≤ P.toNat) (hPA : P.toNat + A < 2 ^ 64)
    (heA : eA = P + BitVec.ofNat 64 A) (hk : k ≤ A) : P - 3#64 ≠ eA - BitVec.ofNat 64 k := by
  intro h
  have := congrArg BitVec.toNat h
  subst heA
  simp [BitVec.toNat_sub, BitVec.toNat_add] at this
  omega

theorem w32_addr (a : BitVec 64) (i : Nat) (hi : i < 4) :
    a - 4#64 + BitVec.ofNat 64 i = a - BitVec.ofNat 64 (4 - i) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

theorem rd8_w8 {m : Memory} {a x : BitVec 64} {v : BitVec 8} (h : x ≠ a) :
    (m.write8 a v).read8 x = m.read8 x := by
  rw [Q772.read8_write8, if_neg h]

theorem cr_w8 {m : Memory} {a : BitVec 64} {v : BitVec 8} (ha : IsRw m a) (x : BitVec 64) (n : Nat) :
    (m.write8 a v).canRead x n = m.canRead x n :=
  Q812C.canRead_congr (fun y => Q772.perm_write8 m a y v) (fun y => Q772.vmMeta_write8 m a y v ha) n x

theorem rd8_w32 {m : Memory} {a x : BitVec 64} {v : BitVec 32}
    (h : ∀ i, i < 4 → x ≠ a + BitVec.ofNat 64 i) : (m.write32 a v).read8 x = m.read8 x := by
  unfold Mem.write32
  simp only
  rw [rd8_w8 (h 3 (by omega)), rd8_w8 (h 2 (by omega)), rd8_w8 (h 1 (by omega)), rd8_w8 (h 0 (by omega))]

theorem cr_w32 {m : Memory} {a : BitVec 64} {v : BitVec 32} (ha : Q772.RwN m a 4) (x : BitVec 64)
    (n : Nat) : (m.write32 a v).canRead x n = m.canRead x n :=
  have w := Q772.Wrote.w32 (A := fun _ => True) v (fun _ _ => trivial) ha
  Q812C.canRead_congr w.perm w.vm n x

/-- The memory after `set_size(p, end, n)` with `reserved = A - N`. -/
def ssMem (m : Memory) (P eA : BitVec 64) (N A : Nat) (hb : BitVec 8) : Memory :=
  let r := A - N
  let m1 := if r = 0 then m else m.write8 (eA - BitVec.ofNat 64 r) 0#8
  let m2 := if r ≤ 4 then m1 else (m1.write8 (eA - 5#64) 0#8).write32 (eA - 4#64) (BitVec.ofNat 32 r)
  m2.write8 (P - 3#64) (BitVec.ofNat 8 (hb.toNat % 32 + 32 * ibHdrTag5 r))

def ssE (E : Bool → State) (P eA : BitVec 64) (N A : Nat) (hb : BitVec 8) : Bool → State :=
  fun b => { E b with mem := ssMem (E b).mem P eA N A hb }

theorem tr8_0 : (0#64).truncate 8 = 0#8 := rfl

theorem tr8 (x : Nat) : (BitVec.ofNat 64 x).truncate 8 = BitVec.ofNat 8 x := by
  apply BitVec.eq_of_toNat_eq; simp <;> omega

theorem tr32 (x : Nat) : (BitVec.ofNat 64 x).truncate 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp <;> omega

/-- `set_size` at `0x100cff0` and `mov x20, x19`, to `0x100d028`. -/
theorem ssRun {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hT : ∀ b, RV (E b) (T b) 0x100cff0#64 v dom (ps b)) {P eA : BitVec 64} {N A : Nat} {hb : BitVec 8}
    (h3 : 3#5 ∈ dom ∧ v 3#5 = BitVec.ofNat 64 A) (h21 : 21#5 ∈ dom ∧ v 21#5 = BitVec.ofNat 64 N)
    (h5 : 5#5 ∈ dom ∧ v 5#5 = eA) (h19 : 19#5 ∈ dom ∧ v 19#5 = P)
    (h4 : 4#5 ∈ dom ∧ v 4#5 = BitVec.ofNat 64 (hb.toNat % 32))
    (hNA : N ≤ A) (hA : A < 2 ^ 31) (hP : 3 ≤ P.toNat) (hPA : P.toNat + A < 2 ^ 64)
    (heA : eA = P + BitVec.ofNat 64 A)
    (hhdr : ∀ b, (E b).mem.read8 (P - 3#64) = hb ∧ (E b).mem.canRead (P - 3#64) 1 = true)
    (hw3 : ∀ b, IsRw (E b).mem (P - 3#64))
    (hwn : ∀ b, N < A → IsRw (E b).mem (eA - BitVec.ofNat 64 (A - N)))
    (hw5 : ∀ b, N + 5 ≤ A → ∀ i, i < 5 → IsRw (E b).mem (eA - 5#64 + BitVec.ofNat 64 i))
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom' : List (BitVec 5))
      (ps' : Bool → Option PState),
      (∀ b, RV (ssE E P eA N A hb b) (T b) 0x100d028#64 w dom' (ps' b)) →
      20#5 ∈ dom' → w 20#5 = P → TR k s T Q) :
    TR k s T Q := by
  refine stWF c hT 0xbff0 0x100cff4#64 (.addSubShift .W32 .SUBS (.gpr 21#5) (.gpr 3#5) (.gpr 21#5) .LSL 0)
    21#5 (BitVec.ofNat 64 (A - N)) (fsub32 (BitVec.ofNat 64 A) (BitVec.ofNat 64 N)) rfl
    (fun b => by
      rw [t_subs32r _ 21#5 3#5 21#5 A N (by rw [(hT b).rd 3#5 h3.1, h3.2]) (by rw [(hT b).rd 21#5 h21.1, h21.2])
        hNA (by omega) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  have hz := Q812C.fsub32_z (BitVec.ofNat 64 A) (BitVec.ofNat 64 N) (by simp; omega) (by simp; omega)
  have eA' : (BitVec.ofNat 64 A).toNat = A := by simp; omega
  have eN' : (BitVec.ofNat 64 N).toNat = N := by simp; omega
  by_cases h0 : N = A
  · refine stBt c hT 0xbff4 .EQ 0x2c#64 0x100d020#64 rfl ?_ (fun T hT => ?_)
    · show (fsub32 _ _).z = true
      rw [hz, eA', eN']; simp [h0]
    refine ssTail c hT (hv := hb.toNat % 32) ⟨by simp [h4.1], by simp [upd, h4.2]⟩
      ⟨by simp [h19.1], by simp [upd, h19.2]⟩ hw3 (fun T w dom' hT h20 hw20 => H T w dom' (fun _ => some (fsub32 (BitVec.ofNat 64 A) (BitVec.ofNat 64 N))) (fun b => ?_) h20 hw20)
    have e : wE E .B8 (P - 3#64) (BitVec.ofNat 64 (hb.toNat % 32)) b = ssE E P eA N A hb b := by
      simp only [wE, ssE, ssMem, h0, Nat.sub_self, if_true, Mem.writeSized, tr8]
      rfl
    rw [← e]; exact hT b
  have hlt : N < A := by omega
  refine stBn c hT 0xbff4 .EQ 0x2c#64 0x100cff8#64 rfl ?_ (fun T hT => ?_)
  · show (fsub32 _ _).z = false
    rw [hz, eA', eN']; simp; omega
  generalize hr : A - N = r at *
  have hr0 : 0 < r := by omega
  refine stW c hT 0xbff8 0x100cffc#64 (.addSubShift .W32 .SUB (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0)
    0#5 (BitVec.setWidth 64 (0#32 - BitVec.ofNat 32 r)) rfl
    (fun b => by
      rw [t_neg32 _ 0#5 21#5 r (by rw [(hT b).rd 21#5 (by simp)]; simp [upd]) rfl rfl, (hT b).pc]; rfl)
    (fun T hT => ?_)
  refine stF c hT 0xbffc 0x100d000#64 (.addSubImm .W32 .SUBS .xzr (.gpr 21#5) 0x004#12 false)
    (fsub32 (BitVec.ofNat 64 r) (BitVec.setWidth 64 0x004#12)) rfl
    (fun b => by
      rw [t_cmp32i _ 21#5 _ r (by rw [(hT b).rd 21#5 (by simp)]; simp [upd]) rfl, (hT b).pc]; rfl)
    (fun T hT => ?_)
  have hc1 : ∀ b, Q772.Code ((E b).mem.writeSized .B8 (eA - BitVec.ofNat 64 r) 0#64) := fun b =>
    Q772.code_write8 _ (c.code b) (hwn b hlt)
  refine stS c hT 0xc000 0x100d004#64 .B8 .xzr (.RegOffset (.gpr 5#5) (.gpr 0#5) .SXTW 0)
    (eA - BitVec.ofNat 64 r) 0#64 rfl
    (fun b => by
      simp [evalAddrMode, extendVal, CpuState.readReg64, (hT b).rd 5#5 (by simp [h5.1]),
        (hT b).rd 0#5 (by simp), upd, h5.2]
      rw [show BitVec.signExtend 64 (-BitVec.ofNat 32 r) = 0#64 - BitVec.ofNat 64 r by
        rw [← BitVec.zero_sub]; exact sx_neg r hr0 (by omega), addr_neg])
    (fun b => fun i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this; simpa using hwn b hlt)
    (fun b => by simp [CpuState.readReg64]) (fun T hT => ?_) (fun _ => rfl)
  have c1 := LC.w c hc1
  have hne : ∀ k, k ≤ A → P - 3#64 ≠ eA - BitVec.ofNat 64 k := fun k hk => ne_P3 hP hPA heA hk
  have hw3' : ∀ b, IsRw (wE E .B8 (eA - BitVec.ofNat 64 r) 0#64 b).mem (P - 3#64) := fun b =>
    Q772.isRw_write8 _ _ _ _ (hw3 b)
  have hle : ConditionHolds .LE (fsub32 (BitVec.ofNat 64 r) (BitVec.setWidth 64 0x004#12)) =
      decide (r ≤ 4) := by
    unfold fsub32; rw [c_le32 _ _ (by simp; omega) (by simp)]; simp; omega
  by_cases hs : r ≤ 4
  · refine stBt c1 hT 0xc004 .LE 0x30#64 0x100d034#64 rfl (by rw [hle]; simpa using hs) (fun T hT => ?_)
    refine ssSmall c1 hT (r := r) (hb := hb) hs ⟨by simp [h21.1], by simp [upd]⟩ ⟨by simp [h19.1], by simp [upd, h19.2]⟩
      (fun b => ⟨by
          show ((E b).mem.write8 _ ((0#64).truncate 8)).read8 _ = _
          rw [rd8_w8 (hne r (by omega))]; exact (hhdr b).1, by
          show ((E b).mem.write8 _ ((0#64).truncate 8)).canRead _ _ = _
          rw [cr_w8 (hwn b hlt)]; exact (hhdr b).2⟩)
      (fun T w dom' hT h19' h4' => ssTail c1 hT h4' h19' hw3' (fun T w dom' hT h20 hw20 =>
        H T w dom' (fun _ => some (fsub32 (BitVec.ofNat 64 r) (BitVec.setWidth 64 0x004#12))) (fun b => ?_) h20 hw20))
    have e : wE (wE E .B8 (eA - BitVec.ofNat 64 r) 0#64) .B8 (P - 3#64)
        (BitVec.ofNat 64 (hb.toNat % 32 + 32 * r)) b = ssE E P eA N A hb b := by
      have ht : ibHdrTag5 r = r := by unfold ibHdrTag5; simp [show r ≠ 0 by omega, hs]
      simp only [wE, ssE, ssMem, hr, Mem.writeSized, tr8, tr8_0, if_neg (show ¬ r = 0 by omega), if_pos hs, ht]
    rw [← e]; exact hT b
  have h5r : N + 5 ≤ A := by omega
  refine stBn c1 hT 0xc004 .LE 0x30#64 0x100d008#64 rfl (by rw [hle]; simpa using hs) (fun T hT => ?_)
  have hwA : ∀ b, IsRw (wE E .B8 (eA - BitVec.ofNat 64 r) 0#64 b).mem (eA - 5#64) := fun b =>
    Q772.isRw_write8 _ _ _ _ (by simpa using hw5 b h5r 0 (by omega))
  have hwB : ∀ b, Q772.RwN (wE E .B8 (eA - BitVec.ofNat 64 r) 0#64 b).mem (eA - 4#64) 4 := fun b i hi =>
    Q772.isRw_write8 _ _ _ _ (by
      have := hw5 b h5r (i + 1) (by omega)
      rwa [show eA - 5#64 + BitVec.ofNat 64 (i + 1) = eA - 4#64 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega] at this)
  have hne4 : ∀ i, i < 4 → P - 3#64 ≠ eA - 4#64 + BitVec.ofNat 64 i := fun i hi => by
    rw [w32_addr _ i hi]; exact hne (4 - i) (by omega)
  have hrw2 : ∀ b, Q772.RwN ((wE E .B8 (eA - BitVec.ofNat 64 r) 0#64 b).mem.write8 (eA - 5#64) 0#8)
      (eA - 4#64) 4 := fun b => Q772.rwN_write8 _ _ (hwB b)
  refine ssBig c1 hT (P := P) (hb := hb) (r := r) ⟨by simp [h5.1], by simp [upd, h5.2]⟩ ⟨by simp [h21.1], by simp [upd]⟩
    ⟨by simp [h19.1], by simp [upd, h19.2]⟩ hwA hwB
    (fun b => ⟨by
        show ((((E b).mem.write8 _ 0#8).write8 _ 0#8).write32 _ _).read8 _ = _
        rw [rd8_w32 hne4, rd8_w8 (hne 5 (by omega)), rd8_w8 (hne r (by omega))]; exact (hhdr b).1, by
        show ((((E b).mem.write8 (eA - BitVec.ofNat 64 r) 0#8).write8 (eA - 5#64) 0#8).write32 _ _).canRead _ _ = _
        rw [cr_w32 (m := ((E b).mem.write8 (eA - BitVec.ofNat 64 r) 0#8).write8 (eA - 5#64) 0#8) (hrw2 b),
          cr_w8 (m := (E b).mem.write8 (eA - BitVec.ofNat 64 r) 0#8) (hwA b), cr_w8 (hwn b hlt)]
        exact (hhdr b).2⟩)
    (fun T w dom' hT h19' h4' => ?_)
  have hc2 : ∀ b, Q772.Code ((wE E .B8 (eA - BitVec.ofNat 64 r) 0#64 b).mem.writeSized .B8 (eA - 5#64) 0#64) :=
    fun b => Q772.code_write8 _ (c1.code b) (hwA b)
  have c2 := LC.w c1 hc2
  have hc3 : ∀ b, Q772.Code ((wE (wE E .B8 (eA - BitVec.ofNat 64 r) 0#64) .B8 (eA - 5#64) 0#64 b).mem.writeSized
      .W32 (eA - 4#64) (BitVec.ofNat 64 r)) := fun b => Q772.code_write32 _ (c2.code b) (hrw2 b)
  have c3 := LC.w c2 hc3
  have hw3'' : ∀ b, IsRw (wE (wE (wE E .B8 (eA - BitVec.ofNat 64 r) 0#64) .B8 (eA - 5#64) 0#64) .W32 (eA - 4#64)
      (BitVec.ofNat 64 r) b).mem (P - 3#64) := fun b =>
    (Q772.Wrote.w32 (A := fun _ => True) _ (fun _ _ => trivial) (hrw2 b)).isRw
      (Q772.isRw_write8 _ _ _ _ (hw3' b))
  refine ssTail c3 hT h4' h19' hw3'' (fun T w dom' hT h20 hw20 =>
    H T w dom' (fun _ => some (fsub32 (BitVec.ofNat 64 r) (BitVec.setWidth 64 0x004#12))) (fun b => ?_) h20 hw20)
  have e : wE (wE (wE (wE E .B8 (eA - BitVec.ofNat 64 r) 0#64) .B8 (eA - 5#64) 0#64) .W32 (eA - 4#64)
      (BitVec.ofNat 64 r)) .B8 (P - 3#64) (BitVec.ofNat 64 (hb.toNat % 32 + 160)) b = ssE E P eA N A hb b := by
    have ht : ibHdrTag5 r = 5 := by unfold ibHdrTag5; simp [show r ≠ 0 by omega, hs]
    simp only [wE, ssE, ssMem, hr, Mem.writeSized, tr8, tr32, if_neg (show ¬ r = 0 by omega), if_neg hs, ht]
  rw [← e]; exact hT b

open Q812W2 (Bp)

/-! ## The representation facts across `set_size`'s stores -/

theorem RI.wrote {env : HeapEnv} {p : HeapArgs} {s u u' : State} {ex fr ex' fr' A : BitVec 64 → Prop}
    (h : RI env p s u ex fr) (hS0 : StackOk p.stackLo heapStackNeed s)
    (hoth : ∀ a, stackBelow p.stackLo s.sp a → env.others a)
    (w : Q772.Wrote A u.mem u'.mem)
    (hA : ∀ a, A a → IsRw u.mem a ∧ ¬ InImage a ∧ ¬ env.others a ∧ (¬ InLive p.L a ∨ ex' a))
    (hex : ∀ a, ex a → ex' a) (hfr : ∀ a, fr a → fr' a)
    (hsp : u'.sp = u.sp) (hst : u'.status = u.status) (hd : u'.dit = u.dit)
    (ht : u'.tpidrEl0 = u.tpidrEl0) (hv : u'.vregs = u.vregs) (ho : u'.os = u.os)
    (hr : ∀ i : BitVec 5, 27 ≤ i.toNat → i.toNat ≤ 29 → u'.regs.read i = u.regs.read i) :
    RI env p s u' ex' fr' := by
  have hk : EnvKept u u' := ⟨ht, fun a _ => ⟨w.perm a, w.vm a⟩,
    fun a ha => w.rd a (fun hA' => (hA a hA').2.1 (Q812W2.img_frozen ha))⟩
  have hU : ∀ a, stackBelow p.stackLo s.sp a → (Bp s).toNat ≤ a.toNat →
      u'.mem.read8 a = u.mem.read8 a :=
    fun a h1 _ => w.rd a (fun hA' => (hA a hA').2.2.1 (hoth a h1))
  have hb := Q812W2.bp_toNat hS0
  have h2 := hS0.2.1
  have f := fun x o hx ho => fb8 (T := u) (U := u') hS0 hU x o hx ho
  have eo := fun o ho => Q812W2.bpo hS0 o ho
  refine ⟨by rw [hst]; exact h.run, by rw [hd]; exact h.dit,
    Q812W2.imageLoaded_of (s := u) (s' := u') h.ld w (fun x hx => ⟨(hA x hx).1, (hA x hx).2.1⟩),
    envOk_kept h.eok hk, envKept_trans h.ek hk,
    by rw [hsp]; exact h.sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i h1 h2 => ?_, ?_,
    fun i h1 h2 => ?_, fun a ha => ?_, fun a ha => ?_, by rw [ho]; exact h.os⟩
  · rw [f _ 0 (Nat.add_zero _).symm (by omega)]; exact h.m29
  · rw [f (Bp s + 8#64) 8 (eo 8 (by omega)) (by omega)]; exact h.m30
  · rw [f (Bp s + 0x10#64) 0x10 (eo 0x10 (by omega)) (by omega)]; exact h.m19
  · rw [f (Bp s + 0x18#64) 0x18 (eo 0x18 (by omega)) (by omega)]; exact h.m20
  · rw [f (Bp s + 0x20#64) 0x20 (eo 0x20 (by omega)) (by omega)]; exact h.m21
  · rw [f (Bp s + 0x28#64) 0x28 (eo 0x28 (by omega)) (by omega)]; exact h.m22
  · rw [f (Bp s + 0x30#64) 0x30 (eo 0x30 (by omega)) (by omega)]; exact h.m23
  · rw [f (Bp s + 0x38#64) 0x38 (eo 0x38 (by omega)) (by omega)]; exact h.m24
  · rw [f (Bp s + 0x40#64) 0x40 (eo 0x40 (by omega)) (by omega)]; exact h.m25
  · rw [f (Bp s + 0x48#64) 0x48 (eo 0x48 (by omega)) (by omega)]; exact h.m26
  · rw [hr i h1 (by omega)]; exact h.rcs i h1 h2
  · rw [hr 29 (by decide) (by decide)]; exact h.r29
  · rw [hv]; exact h.vl i h1 h2
  · have ha1 : ¬ HeapCallFp env p.L p.stackLo s ex a := fun hh => ha (by
      rcases hh with h' | h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hex a h')))))
    have hnA : ¬ A a := fun hA' => ha (by
      obtain ⟨-, hi, ho', hl⟩ := hA a hA'
      rcases hl with hl | hl
      · exact Or.inl ⟨hl, ho', hi⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr hl))))
    obtain ⟨p1, v1, r1⟩ := h.mf a ha1
    exact ⟨(w.perm a).trans p1, (w.vm a).trans v1, (w.rd a hnA).trans r1⟩
  · have ha1 : env.others a ∨ (InLive p.L a ∧ ¬ fr a) := by
      rcases ha with h' | ⟨h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h1, fun h3 => h2 (hfr a h3)⟩
    obtain ⟨p1, v1⟩ := h.pk a ha1
    exact ⟨(w.perm a).trans p1, (w.vm a).trans v1⟩

/-- Two runs' bases with the same byte written at the same read-write address stay low-equivalent. -/
theorem lowEq_w8 {S : Secrets} {u₁ u₂ : State} (hl : Arm64Ct.LowEq S u₁ u₂) (a : BitVec 64) (x : BitVec 8)
    (h1 : IsRw u₁.mem a) (h2 : IsRw u₂.mem a) :
    Arm64Ct.LowEq S { u₁ with mem := u₁.mem.write8 a x } { u₂ with mem := u₂.mem.write8 a x } := by
  obtain ⟨hr0, hv0, hh0, hf0, hp0, hm0, hb0, rest⟩ := hl
  refine ⟨hr0, hv0, hh0, hf0, fun y => ?_, fun y => ?_, fun y hy => ?_, rest⟩
  · show (u₁.mem.write8 a x).perm y = (u₂.mem.write8 a x).perm y
    rw [Q772.perm_write8, Q772.perm_write8]; exact hp0 y
  · show (u₁.mem.write8 a x).vmMeta y = (u₂.mem.write8 a x).vmMeta y
    rw [Q772.vmMeta_write8 _ _ _ _ h1, Q772.vmMeta_write8 _ _ _ _ h2]; exact hm0 y
  · show (u₁.mem.write8 a x).read8 y = (u₂.mem.write8 a x).read8 y
    rw [Q772.read8_write8, Q772.read8_write8]
    split
    · rfl
    · exact hb0 y hy

theorem lowEq_w32 {S : Secrets} {u₁ u₂ : State} (hl : Arm64Ct.LowEq S u₁ u₂) (a : BitVec 64) (x : BitVec 32)
    (h1 : Q772.RwN u₁.mem a 4) (h2 : Q772.RwN u₂.mem a 4) :
    Arm64Ct.LowEq S { u₁ with mem := u₁.mem.write32 a x } { u₂ with mem := u₂.mem.write32 a x } := by
  unfold Mem.write32
  simp only
  have g : ∀ {m : Memory} (h : Q772.RwN m a 4) (i : Nat) (hi : i < 4) (l : List (BitVec 64 × BitVec 8)),
      IsRw (l.foldl (fun m p => m.write8 p.1 p.2) m) (a + BitVec.ofNat 64 i) := by
    intro m h i hi l
    induction l generalizing m with
    | nil => exact h i hi
    | cons p l ih => exact ih (Q772.rwN_write8 _ _ h)
  have l0 := lowEq_w8 hl (a + 0#64) (x.extractLsb' 0 8) (h1 0 (by omega)) (h2 0 (by omega))
  have l1 := lowEq_w8 l0 (a + 1#64) (x.extractLsb' 8 8) (g h1 1 (by omega) [(a + 0#64, x.extractLsb' 0 8)])
    (g h2 1 (by omega) [(a + 0#64, x.extractLsb' 0 8)])
  have l2 := lowEq_w8 l1 (a + 2#64) (x.extractLsb' 16 8)
    (g h1 2 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8)])
    (g h2 2 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8)])
  exact lowEq_w8 l2 (a + 3#64) (x.extractLsb' 24 8)
    (g h1 3 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8), (a + 2#64, x.extractLsb' 16 8)])
    (g h2 3 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8), (a + 2#64, x.extractLsb' 16 8)])




def nZ1 (s E : Bool → State) : Bool → State := fun b => { E b with
  regs := ((E b).regs.write 23 ((s b).regs.read 23)).write 24 ((s b).regs.read 24),
  pc := 0x100d02c#64 }

def nZ2 (s E : Bool → State) : Bool → State := fun b => { E b with
  regs := ((((E b).regs.write 23 ((s b).regs.read 23)).write 24 ((s b).regs.read 24)).write 25
    ((s b).regs.read 25)).write 26 ((s b).regs.read 26),
  pc := 0x100d030#64 }



/-- The bytes `set_size` may write. -/
def ssW (P eA : BitVec 64) (N A : Nat) (a : BitVec 64) : Prop :=
  a = P - 3#64 ∨ (N < A ∧ a = eA - BitVec.ofNat 64 (A - N)) ∨
    (N + 5 ≤ A ∧ ∃ i, i < 5 ∧ a = eA - 5#64 + BitVec.ofNat 64 i)

theorem a54 (eA : BitVec 64) (i : Nat) : eA - 5#64 + BitVec.ofNat 64 (i + 1) = eA - 4#64 + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

/-- The write facts `set_size` needs of a base memory. -/
structure SSRw (m : Memory) (P eA : BitVec 64) (N A : Nat) : Prop where
  w3 : IsRw m (P - 3#64)
  wn : N < A → IsRw m (eA - BitVec.ofNat 64 (A - N))
  w5 : N + 5 ≤ A → ∀ i, i < 5 → IsRw m (eA - 5#64 + BitVec.ofNat 64 i)

theorem SSRw.w4 {m : Memory} {P eA : BitVec 64} {N A : Nat} (h : SSRw m P eA N A) (h5 : N + 5 ≤ A) :
    Q772.RwN m (eA - 4#64) 4 := fun i hi => by
  have := h.w5 h5 (i + 1) (by omega); rwa [a54] at this

theorem ss_wrote {m : Memory} {P eA : BitVec 64} {N A : Nat} (hb : BitVec 8) (h : SSRw m P eA N A) :
    Q772.Wrote (ssW P eA N A) m (ssMem m P eA N A hb) := by
  unfold ssMem
  simp only
  have w1 : Q772.Wrote (ssW P eA N A) m
      (if A - N = 0 then m else m.write8 (eA - BitVec.ofNat 64 (A - N)) 0#8) := by
    split
    · exact Q772.Wrote.refl _ _
    · exact Q772.Wrote.w8 _ (Or.inr (Or.inl ⟨by omega, rfl⟩)) (h.wn (by omega))
  have w2 : Q772.Wrote (ssW P eA N A) m
      (if A - N ≤ 4 then (if A - N = 0 then m else m.write8 (eA - BitVec.ofNat 64 (A - N)) 0#8)
       else ((if A - N = 0 then m else m.write8 (eA - BitVec.ofNat 64 (A - N)) 0#8).write8 (eA - 5#64) 0#8).write32
         (eA - 4#64) (BitVec.ofNat 32 (A - N))) := by
    split
    · exact w1
    · rename_i hs
      have h5 : N + 5 ≤ A := by omega
      have wa : Q772.Wrote (ssW P eA N A) m
          ((if A - N = 0 then m else m.write8 (eA - BitVec.ofNat 64 (A - N)) 0#8).write8 (eA - 5#64) 0#8) :=
        w1.trans (Q772.Wrote.w8 _ (Or.inr (Or.inr ⟨h5, 0, by omega, by simp⟩))
          (w1.isRw (by simpa using h.w5 h5 0 (by omega))))
      exact wa.trans (Q772.Wrote.w32 _ (fun i hi => Or.inr (Or.inr ⟨h5, i + 1, by omega, (a54 eA i).symm⟩))
        (wa.rwN (h.w4 h5)))
  exact w2.trans (Q772.Wrote.w8 _ (Or.inl rfl) (w2.isRw h.w3))

theorem lowEq_ss {S : Secrets} {u₁ u₂ : State} (hl : Arm64Ct.LowEq S u₁ u₂) {P eA : BitVec 64}
    {N A : Nat} (hb : BitVec 8) (h1 : SSRw u₁.mem P eA N A) (h2 : SSRw u₂.mem P eA N A) :
    Arm64Ct.LowEq S { u₁ with mem := ssMem u₁.mem P eA N A hb } { u₂ with mem := ssMem u₂.mem P eA N A hb } := by
  have W1 := ss_wrote hb h1
  have W2 := ss_wrote hb h2
  unfold ssMem at W1 W2 ⊢
  simp only at W1 W2 ⊢
  by_cases h0 : A - N = 0
  · simp only [h0, if_true, Nat.zero_le] at W1 W2 ⊢
    exact lowEq_w8 hl _ _ h1.w3 h2.w3
  · by_cases hs : A - N ≤ 4
    · simp only [h0, hs, if_true, if_false] at W1 W2 ⊢
      have l1 := lowEq_w8 hl _ 0#8 (h1.wn (by omega)) (h2.wn (by omega))
      exact lowEq_w8 l1 (P - 3#64) _ (Q772.isRw_write8 _ _ _ _ h1.w3) (Q772.isRw_write8 _ _ _ _ h2.w3)
    · simp only [h0, hs, if_false] at W1 W2 ⊢
      have h5 : N + 5 ≤ A := by omega
      have l1 := lowEq_w8 hl _ 0#8 (h1.wn (by omega)) (h2.wn (by omega))
      have l2 := lowEq_w8 l1 (eA - 5#64) 0#8 (Q772.isRw_write8 _ _ _ _ (by simpa using h1.w5 h5 0 (by omega)))
        (Q772.isRw_write8 _ _ _ _ (by simpa using h2.w5 h5 0 (by omega)))
      have l3 := lowEq_w32 l2 (eA - 4#64) (BitVec.ofNat 32 (A - N))
        (Q772.rwN_write8 _ _ (Q772.rwN_write8 _ _ (h1.w4 h5))) (Q772.rwN_write8 _ _ (Q772.rwN_write8 _ _ (h2.w4 h5)))
      have r1 : ∀ {m : Memory} (h : SSRw m P eA N A), IsRw
          (((m.write8 (eA - BitVec.ofNat 64 (A - N)) 0#8).write8 (eA - 5#64) 0#8).write32 (eA - 4#64)
            (BitVec.ofNat 32 (A - N))) (P - 3#64) := fun h =>
        (Q772.Wrote.w32 (A := fun _ => True) _ (fun _ _ => trivial)
          (Q772.rwN_write8 _ _ (Q772.rwN_write8 _ _ (h.w4 h5)))).isRw
          (Q772.isRw_write8 _ _ _ _ (Q772.isRw_write8 _ _ _ _ h.w3))
      exact lowEq_w8 l3 (P - 3#64) _ (r1 h1) (r1 h2)



/-! ## The in-place path -/


theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by simp)

theorem ssW_not {P eA : BitVec 64} {N A j : Nat} (hP : 3 ≤ P.toNat) (hPA : P.toNat + A < 2 ^ 64)
    (hNA : N ≤ A) (heA : eA = P + BitVec.ofNat 64 A) (hj : j < N) :
    ¬ ssW P eA N A (P + BitVec.ofNat 64 j) := by
  subst heA
  have hP' := P.isLt
  rintro (h | ⟨_, h⟩ | ⟨h5, i, hi, h⟩) <;> have := congrArg BitVec.toNat h <;>
    simp [BitVec.toNat_add, BitVec.toNat_sub] at this <;> omega

end Q812Re

end
end

section
section
/-!
# q812 `realloc` in place: the slot's region and `set_size`'s bytes (`Q812Rq`)

The bytes of slot `idx` of a group `g` (`InReg`, offsets `[12 + idx S, 12 + (idx + 1) S)`) lie in a
top group's mapping, off every other group's bookkeeping bytes and off every live block but the
slot's own one. `set_size` writes only such bytes (`ssW_y`); the reads of its memory (`ssMem`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2
open Q812Re (ssMem ssW SSRw ss_wrote)

set_option linter.unusedVariables false

namespace Q812Rq

/-- `a` is a byte of slot `idx`'s region `[12 + idx S, 12 + (idx + 1) S)` of `g`. -/
def InReg (g : GroupDesc) (idx : Nat) (a : BitVec 64) : Prop :=
  ∃ y, 12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride ∧
    a = g.groupAddr + BitVec.ofNat 64 y

/-- A `userAlloc` slot of a group of a well-formed, separated state. -/
structure GX (env : HeapEnv) (st : MallocngState) (rs : List (BitVec 64 × Nat)) (L : Live)
    (g : GroupDesc) (idx aid r0 off : Nat) : Prop where
  hsi : StateInv st
  hsep : MSep env st rs
  habs : MAbs st L
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  hs : g.slots[idx] = .userAlloc aid r0 off

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

theorem GX.F (X : GX env st rs L g idx aid r0 off) : GFacts g := gfacts (si_wf X.hsi g X.hg)

theorem GX.hor (X : GX env st rs L g idx aid r0 off) : 16 * off + r0 + 4 ≤ g.stride :=
  X.F.slot idx X.hidx off r0 (by rw [X.hs]; rfl)

theorem GX.reg_lt (X : GX env st rs L g idx aid r0 off) :
    12 + idx * g.stride + g.stride ≤ fpLen g := by
  have F := X.F
  have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp
  omega

theorem GX.toNat (X : GX env st rs L g idx aid r0 off) {y : Nat} (hy : y < fpLen g) :
    (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
  toNat_add_ofNat _ _ (by have := X.F.bound; omega)

theorem GX.inj (X : GX env st rs L g idx aid r0 off) {y y' : Nat} (hy : y < fpLen g)
    (hy' : y' < fpLen g) (h : g.groupAddr + BitVec.ofNat 64 y = g.groupAddr + BitVec.ofNat 64 y') :
    y = y' := by
  have := congrArg BitVec.toNat h
  rw [X.toNat hy, X.toNat hy'] at this
  omega

theorem GX.pTo (X : GX env st rs L g idx aid r0 off) :
    (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat =
      g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) :=
  slotAddr_toNat X.hsi X.hg X.hidx off (by have := X.hor; omega)

theorem GX.fp (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a) :
    InFp g a := by
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have := X.reg_lt
  unfold InFp InRange; rw [X.toNat (by omega)]; omega

theorem GX.top (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a) :
    InTopGroup st a :=
  fp_top X.hsi _ g X.hg (Nat.lt_succ_self _) (X.fp ha)

theorem GX.sep (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a) :
    ¬ env.others a ∧ ¬ InImage a := by
  have := X.hsep.1 a (Or.inl (X.top ha))
  exact ⟨this.2.2.1, this.2.2.2⟩

theorem GX.noMeta (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a) :
    ¬ InMetaArea st a := by
  intro hm
  have h3 := X.hsep.2.2.1 a (X.top ha)
  rcases X.hsep.2.2.2.2.2.1 a hm with h | h
  · exact h3.1 h
  · exact h3.2 h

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

theorem GX.rw (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) {a : BitVec 64}
    (ha : InReg g idx a) : IsRw s.mem a :=
  rw_top hrep (X.top ha)

/-- A byte of the slot's region is in the slot's live block or in no live block. -/
theorem GX.live (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a) :
    InRange (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) r0 a ∨ ¬ InLive L a := by
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have F := X.F
  have hP := X.pTo
  have hl := X.reg_lt
  have t1 := X.toNat (y := y) (by omega)
  by_cases hin : 16 + idx * g.stride + 16 * off ≤ y ∧ y < 16 + idx * g.stride + 16 * off + r0
  · left; unfold InRange; rw [hP, t1]; omega
  · right
    have hsr : SR g idx (g.slots[idx]'X.hidx) y := ⟨h1, h2, fun o r hsl => by
      rw [X.hs] at hsl
      simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hsl
      obtain ⟨rfl, rfl⟩ := hsl; exact hin⟩
    obtain ⟨hy, hn⟩ := SR_nix F X.hidx hsr
    exact (frame_noLive X.hsi X.hsep X.habs X.hg hy hn).1

/-- A byte of the slot's region is no bookkeeping byte (`NIX`) of another group. -/
theorem GX.other (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a)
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
    · subst hki; rw [X.hs] at hsk; cases hsk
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
theorem GX.self (X : GX env st rs L g idx aid r0 off) {a : BitVec 64} (ha : InReg g idx a)
    {y2 : Nat} (hy2 : y2 < fpLen g)
    (hout : y2 < 12 + idx * g.stride ∨ 12 + idx * g.stride + g.stride ≤ y2) :
    a ≠ g.groupAddr + BitVec.ofNat 64 y2 := by
  intro he
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have := X.reg_lt
  have := X.inj (by omega) hy2 he
  omega

end

/-! ## `set_size`'s memory -/

theorem w32_rd (m : Memory) (a : BitVec 64) (v : BitVec 32) (k : Nat) (hk : k < 4) :
    (m.write32 a v).read8 (a + BitVec.ofNat 64 k) = (leBytes32 v)[k]'(by simp [leBytes32]; omega) := by
  unfold Mem.write32
  simp only
  rcases k with _ | _ | _ | _ | k
  · simp [Q772.read8_write8, leBytes32]
  · simp [Q772.read8_write8, leBytes32]
  · simp [Q772.read8_write8, leBytes32]
  · simp [Q772.read8_write8, leBytes32]
  · omega

section
variable {P : BitVec 64} {A req : Nat}

theorem ne1 (hP : 3 ≤ P.toNat) (hPA : P.toNat + A < 2 ^ 64) (h : req ≤ A) :
    P + BitVec.ofNat 64 req ≠ P - 3#64 := by bv_omega

theorem ne2 {i : Nat} (hP : 3 ≤ P.toNat) (hPA : P.toNat + A < 2 ^ 64) (h : req + 5 ≤ A) (hi : i < 4) :
    P + BitVec.ofNat 64 req ≠ P + BitVec.ofNat 64 A - 4#64 + BitVec.ofNat 64 i := by bv_omega

theorem eqz (hPA : P.toNat + A < 2 ^ 64) (h : req ≤ A) :
    P + BitVec.ofNat 64 req = P + BitVec.ofNat 64 A - BitVec.ofNat 64 (A - req) := by bv_omega

theorem ne5 (hP : 3 ≤ P.toNat) (hPA : P.toNat + A < 2 ^ 64) (h : req + 5 ≤ A) :
    P + BitVec.ofNat 64 A - 5#64 ≠ P - 3#64 := by bv_omega

theorem ne54 {i : Nat} (hPA : P.toNat + A < 2 ^ 64) (h : req + 5 ≤ A) (hi : i < 4) :
    P + BitVec.ofNat 64 A - 5#64 ≠ P + BitVec.ofNat 64 A - 4#64 + BitVec.ofNat 64 i := by bv_omega

theorem ne4 {k : Nat} (hP : 3 ≤ P.toNat) (hPA : P.toNat + A < 2 ^ 64) (h : req + 5 ≤ A) (hk : k < 4) :
    P + BitVec.ofNat 64 A - 4#64 + BitVec.ofNat 64 k ≠ P - 3#64 := by bv_omega

theorem rd_hdr (m : Memory) (hb : BitVec 8) :
    (ssMem m P (P + BitVec.ofNat 64 A) req A hb).read8 (P - 3#64) =
      BitVec.ofNat 8 (hb.toNat % 32 + 32 * ibHdrTag5 (A - req)) := by
  unfold ssMem; simp only
  rw [Q772.read8_write8, if_pos rfl]

theorem rd_z (m : Memory) (hb : BitVec 8) (hP : 3 ≤ P.toNat) (hPA : P.toNat + A < 2 ^ 64)
    (h : req < A) :
    (ssMem m P (P + BitVec.ofNat 64 A) req A hb).read8 (P + BitVec.ofNat 64 req) = 0#8 := by
  unfold ssMem; simp only
  rw [Q772.read8_write8, if_neg (ne1 hP hPA (by omega)), if_neg (show A - req ≠ 0 by omega)]
  by_cases h4 : A - req ≤ 4
  · rw [if_pos h4, Q772.read8_write8, if_pos (eqz hPA (by omega))]
  · rw [if_neg h4, Q812Re.rd8_w32 (fun i hi => ne2 hP hPA (by omega) hi), Q772.read8_write8]
    split
    · rfl
    · rw [Q772.read8_write8, if_pos (eqz hPA (by omega))]

theorem rd_5 (m : Memory) (hb : BitVec 8) (hP : 3 ≤ P.toNat) (hPA : P.toNat + A < 2 ^ 64)
    (h : req + 5 ≤ A) :
    (ssMem m P (P + BitVec.ofNat 64 A) req A hb).read8 (P + BitVec.ofNat 64 A - 5#64) = 0#8 := by
  unfold ssMem; simp only
  rw [Q772.read8_write8, if_neg (ne5 hP hPA h), if_neg (show ¬ A - req ≤ 4 by omega),
    Q812Re.rd8_w32 (fun i hi => ne54 hPA h hi), Q772.read8_write8, if_pos rfl]

theorem rd_4 (m : Memory) (hb : BitVec 8) (hP : 3 ≤ P.toNat) (hPA : P.toNat + A < 2 ^ 64)
    (h : req + 5 ≤ A) {k : Nat} (hk : k < 4) :
    (ssMem m P (P + BitVec.ofNat 64 A) req A hb).read8 (P + BitVec.ofNat 64 A - 4#64 + BitVec.ofNat 64 k) =
      (leBytes32 (BitVec.ofNat 32 (A - req)))[k]'(by simp [leBytes32]; omega) := by
  unfold ssMem; simp only
  rw [Q772.read8_write8, if_neg (ne4 hP hPA h hk), if_neg (show ¬ A - req ≤ 4 by omega), w32_rd _ _ _ _ hk]

end

/-- The offsets `set_size` writes, in the slot's region. -/
def Wr (S idx off req A y : Nat) : Prop :=
  y = 13 + idx * S + 16 * off ∨ (req < A ∧ y = 16 + idx * S + 16 * off + req) ∨
    (req + 5 ≤ A ∧ 7 + idx * S + S ≤ y ∧ y < 12 + idx * S + S)

theorem bsub (G : BitVec 64) {x d y : Nat} (h : x = y + d) :
    G + BitVec.ofNat 64 x - BitVec.ofNat 64 d = G + BitVec.ofNat 64 y := by
  subst h; rw [← add_ofNat_add, BitVec.add_sub_cancel]

theorem sEnd (g : GroupDesc) (idx : Nat) :
    g.slotEndAddr idx = g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride + g.stride) := by
  unfold GroupDesc.slotEndAddr; rw [Nat.succ_mul, Nat.add_assoc]

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

theorem GX.eA (X : GX env st rs L g idx aid r0 off) :
    g.slotEndAddr idx = g.slotAddr idx + BitVec.ofNat 64 (16 * off) +
      BitVec.ofNat 64 (g.stride - 4 - 16 * off) := by
  have := X.hor
  rw [sEnd, sa_off, add_ofNat_add]
  congr 2; omega

theorem GX.wr_reg (X : GX env st rs L g idx aid r0 off) {req y : Nat}
    (hw : Wr g.stride idx off req (g.stride - 4 - 16 * off) y) :
    12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride := by
  have := X.hor
  have := X.F.stride
  rcases hw with h | ⟨h1, h⟩ | ⟨h1, h2, h3⟩ <;> omega

theorem GX.ssW_y (X : GX env st rs L g idx aid r0 off) {req : Nat} {a : BitVec 64}
    (h : ssW (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off) a) :
    ∃ y, Wr g.stride idx off req (g.stride - 4 - 16 * off) y ∧ a = g.groupAddr + BitVec.ofNat 64 y := by
  have := X.hor
  have := X.F.stride
  rcases h with rfl | ⟨hl, rfl⟩ | ⟨h5, i, hi, rfl⟩
  · refine ⟨_, Or.inl rfl, ?_⟩
    rw [sa_off]; exact bsub _ (by omega)
  · refine ⟨_, Or.inr (Or.inl ⟨hl, rfl⟩), ?_⟩
    rw [sEnd]; exact bsub _ (by omega)
  · refine ⟨7 + idx * g.stride + g.stride + i, Or.inr (Or.inr ⟨h5, by omega, by omega⟩), ?_⟩
    rw [sEnd, bsub _ (y := 7 + idx * g.stride + g.stride) (by omega), add_ofNat_add]

theorem GX.ssW_reg (X : GX env st rs L g idx aid r0 off) {req : Nat} {a : BitVec 64}
    (h : ssW (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off) a) : InReg g idx a := by
  obtain ⟨y, hw, rfl⟩ := X.ssW_y h
  exact ⟨y, (X.wr_reg hw).1, (X.wr_reg hw).2, rfl⟩

theorem GX.ssRw (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) (req : Nat) :
    SSRw s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off) :=
  ⟨X.rw hrep (X.ssW_reg (req := req) (Or.inl rfl)), fun hl => X.rw hrep (X.ssW_reg (Or.inr (Or.inl ⟨hl, rfl⟩))),
    fun h5 i hi => X.rw hrep (X.ssW_reg (Or.inr (Or.inr ⟨h5, i, hi, rfl⟩)))⟩

/-- A byte of `g` at an offset `set_size` does not write is unchanged. -/
theorem GX.unch (X : GX env st rs L g idx aid r0 off) {m : Memory} {req : Nat} {hb : BitVec 8}
    (hss : SSRw m (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off)) {y : Nat} (hy : y < fpLen g)
    (hw : ∀ y', Wr g.stride idx off req (g.stride - 4 - 16 * off) y' → y' ≠ y) :
    (ssMem m (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off) hb).read8 (g.groupAddr + BitVec.ofNat 64 y) =
      m.read8 (g.groupAddr + BitVec.ofNat 64 y) := by
  refine (ss_wrote hb hss).rd _ (fun h => ?_)
  obtain ⟨y', hw', he⟩ := X.ssW_y h
  have := X.wr_reg hw'
  have := X.reg_lt
  exact hw y' hw' (X.inj (by omega) hy he.symm)

/-- A byte off the slot's region is unchanged. -/
theorem GX.unchR (X : GX env st rs L g idx aid r0 off) {m : Memory} {req : Nat} {hb : BitVec 8}
    (hss : SSRw m (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off)) {a : BitVec 64} (ha : ¬ InReg g idx a) :
    (ssMem m (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off) hb).read8 a = m.read8 a :=
  (ss_wrote hb hss).rd _ (fun h => ha (X.ssW_reg h))

end

/-! ## The new slot in memory -/

theorem ss_pv {m : Memory} {P eA : BitVec 64} {req A : Nat} (hb : BitVec 8) (hss : SSRw m P eA req A) :
    PV m (ssMem m P eA req A hb) :=
  fun a => ⟨(ss_wrote hb hss).perm a, (ss_wrote hb hss).vm a⟩

theorem a_z0 (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

theorem a_z1 (P : BitVec 64) : P - 4#64 + BitVec.ofNat 64 1 = P - 3#64 := by bv_omega

theorem ihb_len (a b c : Nat) : (ibHeaderBytes a b c).length = 4 := rfl

theorem hdr_eq {idx : Nat} (h : idx < 32) (r0 r : Nat) :
    BitVec.ofNat 8 ((ibHdrByte idx r0).toNat % 32 + 32 * ibHdrTag5 r) = ibHdrByte idx r := by
  have ht : ibHdrTag5 r ≤ 5 := by
    unfold ibHdrTag5; split
    · omega
    · split <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [Q812Re.hb_toNat _ _ h, Q812Re.hb_toNat _ _ h, BitVec.toNat_ofNat]
  omega

/-- The new reserved-space suffix. -/
theorem suf_new {m : Memory} {P : BitVec 64} {A req : Nat} (hb : BitVec 8) (hP : 3 ≤ P.toNat)
    (hPA : P.toNat + A < 2 ^ 64) (hr : req ≤ A) (hss : SSRw m P (P + BitVec.ofNat 64 A) req A) :
    SlotSuffixRep (ssMem m P (P + BitVec.ofNat 64 A) req A hb) (P + BitVec.ofNat 64 req)
      (P + BitVec.ofNat 64 A) (A - req) := by
  have W := ss_wrote hb hss
  have z : BytesAt (ssMem m P (P + BitVec.ofNat 64 A) req A hb) (P + BitVec.ofNat 64 req) [0#8] ∨
      A = req := by
    by_cases hl : req < A
    · left
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this
      rw [a_z0]
      have hw := hss.wn hl
      rw [← eqz hPA hr] at hw
      exact ⟨W.isRw hw, rd_z m hb hP hPA hl⟩
    · right; omega
  have f : req + 5 ≤ A → BytesAt (ssMem m P (P + BitVec.ofNat 64 A) req A hb)
      (P + BitVec.ofNat 64 A - 5#64) ([0#8] ++ leBytes32 (BitVec.ofNat 32 (A - req))) := by
    intro h5 i hi
    simp only [List.length_append, List.length_cons, List.length_nil, len_leBytes32] at hi
    refine ⟨W.isRw (hss.w5 h5 i (by omega)), ?_⟩
    rcases i with _ | j
    · rw [a_z0]; exact rd_5 m hb hP hPA h5
    · rw [Q812Re.a54]
      rw [rd_4 m hb hP hPA h5 (k := j) (by omega)]
      simp
  unfold SlotSuffixRep
  split
  · trivial
  · rename_i h0
    split
    · rename_i h4
      rcases z with z | z
      · exact z
      · omega
    · split
      · rename_i h5
        have := f (by omega)
        rw [h5] at this
        exact this
      · refine ⟨?_, f (by omega)⟩
        rcases z with z | z
        · exact z
        · omega

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

theorem GX.hP3 (X : GX env st rs L g idx aid r0 off) :
    3 ≤ (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat := by
  rw [X.pTo]; omega

theorem GX.hPA (X : GX env st rs L g idx aid r0 off) :
    (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat + (g.stride - 4 - 16 * off) ≤ 2 ^ 48 := by
  rw [X.pTo]
  have := X.reg_lt
  have := X.F.bound
  have := X.hor
  omega

theorem GX.idx32 (X : GX env st rs L g idx aid r0 off) : idx < 32 := by
  have := X.F.len
  have := X.hidx
  obtain ⟨_, _, _, _, _, h, _⟩ := si_wf X.hsi g X.hg
  omega

/-- Unchanged bytes of `g` at offsets `set_size` does not write. -/
theorem GX.bytesU (X : GX env st rs L g idx aid r0 off) {m : Memory} {req : Nat} {hb : BitVec 8}
    (hss : SSRw m (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off)) {x : Nat} {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, x + i < fpLen g ∧
      ∀ y', Wr g.stride idx off req (g.stride - 4 - 16 * off) y' → y' ≠ x + i)
    (hb0 : BytesAt m (g.groupAddr + BitVec.ofNat 64 x) bs) :
    BytesAt (ssMem m (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off) hb) (g.groupAddr + BitVec.ofNat 64 x) bs :=
  bytesAt_off (ss_pv hb hss) _
    (Q := fun y => y < fpLen g ∧ ∀ y', Wr g.stride idx off req (g.stride - 4 - 16 * off) y' → y' ≠ y)
    (fun y hy => X.unch hss hy.1 hy.2) x h hb0

/-- The new slot. -/
theorem GX.slotNew (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) {req : Nat}
    (hreq : 16 * off + req + 4 ≤ g.stride) (hb : BitVec 8)
    (hhb : hb = ibHdrByte idx ((g.stride - 4) - (16 * off + r0))) :
    SlotRep (ssMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off) hb) g (.userAlloc aid req off) idx := by
  have hold := (hrep.2.2.2.1 g X.hg).2.2.2.2.2.2.2.2.2.2.1 idx X.hidx
  rw [X.hs] at hold
  have hss := X.ssRw hrep req
  have W := ss_wrote hb hss
  have F := X.F
  have hor := X.hor
  have hS := F.stride
  have hP3 := X.hP3
  have hPA := X.hPA
  have hi32 := X.idx32
  have hh := Q812C.hdr_at hold
  -- the header at `p - 4`
  have pfx : BytesAt (ssMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off) hb) (g.slotAddr idx + BitVec.ofNat 64 (16 * off) - 4#64)
      (ibHeaderBytes idx ((g.stride - 4) - (16 * off + req)) (idx * (g.stride / 16) + off)) := by
    intro i hi
    rw [ihb_len] at hi
    by_cases h1 : i = 1
    · subst h1
      rw [a_z1]
      refine ⟨W.isRw hss.w3, ?_⟩
      have e := rd_hdr (P := g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (A := g.stride - 4 - 16 * off)
        (req := req) s.mem hb
      rw [← X.eA] at e
      rw [e, hhb, hdr_eq hi32, show g.stride - 4 - 16 * off - req = (g.stride - 4) - (16 * off + req) by omega]
      rfl
    · have hq := hh i (by simp only [List.length_cons, len_leBytes16]; omega)
      refine ⟨W.isRw hq.1, ?_⟩
      rw [sa_off_sub4, add_ofNat_add] at hq ⊢
      rw [X.unch hss (by have := X.reg_lt; omega) (fun y' hw => by
        rcases hw with h | ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega), hq.2]
      rcases i with _ | _ | _ | _ | i
      · rfl
      · omega
      · rfl
      · rfl
      · omega
  dsimp only [SlotRep]
  refine ⟨?_, ?_⟩
  · unfold SlotPrefixRep
    split
    · rename_i h0
      subst h0
      simpa using pfx
    · refine ⟨?_, pfx⟩
      dsimp only [SlotRep] at hold
      unfold SlotPrefixRep at hold
      have ho := hold.1
      rw [if_neg (by assumption)] at ho
      have ho1 := ho.1
      rw [sa_sub4] at ho1 ⊢
      exact X.bytesU hss (fun i hi => ⟨by have := X.reg_lt; simp [len_leBytes16] at hi; omega, fun y' hw => by
        simp [len_leBytes16] at hi; rcases hw with h | ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega⟩) ho1
  · have e1 : g.slotAddr idx + BitVec.ofNat 64 (16 * off + req) =
        g.slotAddr idx + BitVec.ofNat 64 (16 * off) + BitVec.ofNat 64 req := by rw [add_ofNat_add]
    have e2 : (g.stride - 4) - (16 * off + req) = (g.stride - 4 - 16 * off) - req := by omega
    rw [e1, e2, X.eA]
    have hss' := hss
    rw [X.eA] at hss'
    exact suf_new hb hP3 (by omega) (by omega) hss'


theorem metaIn {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat}
    (hy : y < 40) : InMetaArea st (x.metaAddr + BitVec.ofNat 64 y) := by
  obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := si_wf hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  rw [hmeq, add_ofNat_add]
  exact inMeta_of hsi hma (by omega)

/-- The group of the new slot. -/
theorem GX.grpNew (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) {req : Nat}
    (hreq : 16 * off + req + 4 ≤ g.stride) (hb : BitVec 8)
    (hhb : hb = ibHdrByte idx ((g.stride - 4) - (16 * off + r0))) :
    GroupRep (ssMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
      (g.stride - 4 - 16 * off) hb) (rqG g.groupId idx (.userAlloc aid req off) g) := by
  have hss := X.ssRw hrep req
  have hp := ss_pv hb hss
  have F := X.F
  have hS := F.stride
  have hl := X.reg_lt
  have hfp := F.fp
  have hlen := F.len
  have hidx := X.hidx
  have hold := hrep.2.2.2.1 g X.hg
  have e : rqG g.groupId idx (.userAlloc aid req off) g =
      { g with slots := g.slots.set idx (.userAlloc aid req off) } := by simp [rqG]
  rw [e]
  have hb' : ∀ y, (y < fpLen g ∧ (y < 12 + idx * g.stride ∨ 12 + idx * g.stride + g.stride ≤ y)) →
      (ssMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
        (g.stride - 4 - 16 * off) hb).read8 (g.groupAddr + BitVec.ofNat 64 y) =
      s.mem.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => X.unchR hss (fun hr => X.self hr hy.1 hy.2 rfl)
  have hm : ∀ y, y < 40 →
      (ssMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
        (g.stride - 4 - 16 * off) hb).read8 (g.metaAddr + BitVec.ofNat 64 y) =
      s.mem.read8 (g.metaAddr + BitVec.ofNat 64 y) :=
    fun y hy => X.unchR hss (fun hr => X.noMeta hr (metaIn X.hsi X.hg hy))
  have hend : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride :=
    mul_succ_le (show idx < g.lastIdx + 1 by omega)
  have hst : ({ g with slots := g.slots.set idx (.userAlloc aid req off) } : GroupDesc).stride =
      g.stride := rfl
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
      exact X.slotNew hrep hreq hb hhb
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

end

theorem ctx_rq {m : Memory} {st : MallocngState} {gid idx : Nat} {sl : SlotStatus}
    (h : CtxRep m st) : CtxRep m (rqS st gid idx sl) := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    fun sc hsc => by rw [activeHead_rq]; exact c12 sc hsc, c13, c14, c15, c16, c17, c18, c19, c20⟩

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

/-- `MRep` after `set_size`, for the updated state. -/
theorem GX.mrep (X : GX env st rs L g idx aid r0 off) {s : State} (hrep : MRep s st) {req : Nat}
    (hreq : 16 * off + req + 4 ≤ g.stride) (hb : BitVec 8)
    (hhb : hb = ibHdrByte idx ((g.stride - 4) - (16 * off + r0))) :
    MRep { s with mem := (ssMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx)
      req (g.stride - 4 - 16 * off) hb) } (rqS st g.groupId idx (.userAlloc aid req off)) := by
  have hss := X.ssRw hrep req
  have hp := ss_pv hb hss
  have hrep0 := hrep
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep0
  have hstat : ∀ a, HeapStatic a →
      (ssMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
        (g.stride - 4 - 16 * off) hb).read8 a = s.mem.read8 a :=
    fun a ha => X.unchR hss (fun hr => (X.sep hr).2 (heapStatic_image ha))
  have hmeta : ∀ a, InMetaArea st a →
      (ssMem s.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) req
        (g.stride - 4 - 16 * off) hb).read8 a = s.mem.read8 a :=
    fun a ha => X.unchR hss (fun hr => X.noMeta hr ha)
  refine ⟨ctx_rq (ctxRep_tr hp hstat hctx), fun ma hma => metaAreaRep_tr hp X.hsi hmeta hma (hmas ma hma),
    fun i hi => freeMetaRep_tr hp X.hsi hmeta (List.getElem_mem hi) (hfree i hi), fun y hy => ?_,
    fun i hi => by rw [(hp _).1]; exact hav i hi, hb1, hb2⟩
  obtain ⟨x, hx, rfl⟩ := mem_rq hy
  by_cases hxg : x.groupId = g.groupId
  · have := nodup_map_inj (si_ids X.hsi) hx X.hg hxg
    subst this
    exact X.grpNew hrep hreq hb hhb
  · rw [rqG_ne hxg]
    have hne : x ≠ g := fun h => hxg (h ▸ rfl)
    exact groupRep_tr hp (gfacts (si_wf X.hsi x hx))
      (fun y hy hn => X.unchR hss (fun hr => X.other hr hx hne hy hn rfl))
      (fun y hy => X.unchR hss (fun hr => X.noMeta hr (metaIn X.hsi hx hy))) (hgroups x hx)

end

end Q812Rq

end
end

section
section
/-!
# q812 `realloc` in place: the allocator facts (`ipFacts'`, q812 brief C)

`ipFacts` (`ReallocN`) with one more hypothesis, `Q812C.RoData E.mem` (the image's read-only data,
as `ImageLoaded` gives it, and as `inPlace'` already has it as `hro`): without it the size-class
table entry `U` that `DF.tab` reads is unconstrained and `eAddr` need not be the slot's end. With
it, the decoded values are the slot's (`AZ.uniq_all`, `table_read`), and after `set_size` the pure
state with that slot's request changed (`Q812Rq.rqS`) represents memory: `MInv_v2` for the list
with `e` replaced by `(e.1, req)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Re

open Q812Rq

theorem pw_erase {L : Live} {i : Nat} {e f : BitVec 64 × Nat}
    (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    (he : L[i]? = some e) (hf : f ∈ L.eraseIdx i) {a : BitVec 64} (ha : InRange e.1 e.2 a) :
    ¬ InRange f.1 f.2 a := by
  obtain ⟨hi, hge⟩ := List.getElem?_eq_some_iff.1 he
  have hL : L = L.take i ++ e :: L.drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i L]
    rw [List.drop_eq_getElem_cons hi, hge]
  rw [List.eraseIdx_eq_take_drop_succ] at hf
  rw [hL, List.pairwise_append, List.pairwise_cons] at hp
  obtain ⟨-, ⟨h1, -⟩, h3⟩ := hp
  rcases List.mem_append.1 hf with hf | hf
  · exact fun hfa => h3 f hf e List.mem_cons_self a hfa ha
  · exact h1 f hf a ha

theorem sum_erase {L : Live} {i : Nat} {e : BitVec 64 × Nat} (c : Nat → Nat) (he : L[i]? = some e) :
    (L.map fun x => c x.2).sum = ((L.eraseIdx i).map fun x => c x.2).sum + c e.2 := by
  obtain ⟨hi, hge⟩ := List.getElem?_eq_some_iff.1 he
  have hL : L = L.take i ++ e :: L.drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i L]
    rw [List.drop_eq_getElem_cons hi, hge]
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => lhs; rw [hL]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem _root_.Q812Rq.GX.inRange {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    {g : GroupDesc} {idx aid r0 off : Nat} (X : GX env st rs L g idx aid r0 off) {req : Nat}
    (hreq : 16 * off + req + 4 ≤ g.stride) {a : BitVec 64}
    (ha : InRange (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) req a) : InReg g idx a := by
  unfold InRange at ha
  rw [X.pTo] at ha
  have := X.reg_lt
  refine ⟨a.toNat - g.groupAddr.toNat, by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [X.toNat (by omega)]
  omega

theorem image_l3 : InImage (libcAddr + 3#64) := by
  have := libc_image (libc_in 0 3 (by omega))
  simpa using this

end Q812Re

end
end

section
section
/-! `inPlace2`: `inPlace'` with the proved rebuild `ipFacts'`. -/

open Arm64 ChachaPolyCt Mng Q812Fr2
set_option maxRecDepth 1000000
namespace Q812Re
open Q812C (LC upd rd_wr TR cst fsub64 fsub32)
open Q812W2 (Bp)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: assembly with the proved decode (`decodeFacts'`) and in-place path (`inPlace'`)
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

end Q812Re

end
end

section
section
/-!
# q812: generic facts about `MInv_v3` and `MExtra3`

Transfers between `MInv_v3`/`MInvZ_v3` and `MInv_v2`/`MInvZ_v2`, and preservation of `MExtra3`
under memory changes that keep permissions and VM metadata, and under pure-state changes that keep
every group's mapping (`groupAddr`, `mapPages`) and the `meta` bookkeeping.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X3

/-! ## Unpacking and packing -/

theorem to_v2 {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State}
    (h : MInv_v3 env L R b n t s) : MInv_v2 env L R b n t s := by
  obtain ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  exact ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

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

/-- `MExtra3` depends on memory only through permissions and `isAnon`. -/
theorem mextra3_mem {env : HeapEnv} {s s' : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs)
    (hp : ∀ a, s'.mem.perm a = s.mem.perm a) (ha : ∀ a, s'.mem.isAnon a = s.mem.isAnon a) :
    MExtra3 env s' st rs := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  refine ⟨fun g hg hm i hi => ?_, fun a h => ?_, x3, fun a h => ?_, x5⟩
  · rw [ha]; exact x1 g hg hm i hi
  · rw [hp]; exact x2 a h
  · rw [hp]; exact x4 a h

/-- `MExtra3` under a memory change keeping permissions and VM metadata. -/
theorem mextra3_pv {env : HeapEnv} {s s' : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) :
    MExtra3 env s' st rs :=
  mextra3_mem hx (fun a => (hpv a).1) (fun a => isAnon_congr (hpv a).2)

/-- `MExtra3` under `HeapFrame` (same pure state). -/
theorem mextra3_frame {env : HeapEnv} {L : Live} {s s' : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs) (hF : HeapFrame env L s s') :
    MExtra3 env s' st rs :=
  mextra3_pv hx hF.1

/-! ## `MExtra3` under pure-state changes -/

/-- The part of a group `MExtra3` sees: its mapping. -/
def gkey (g : GroupDesc) : BitVec 64 × Nat := (g.groupAddr, g.mapPages)

/-- `MExtra3` for a new pure state whose groups have the same mappings (in the same order) and whose
`meta` bookkeeping and break area are unchanged; e.g. only a slot's request changed. -/
theorem mextra3_pure {env : HeapEnv} {s : State} {st st' : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs)
    (hg : st'.groups.map gkey = st.groups.map gkey)
    (hma : st'.metaAreas.length = st.metaAreas.length)
    (hfr : st'.freeMetaRing.length = st.freeMetaRing.length)
    (hac : st'.availMetaCount = st.availMetaCount)
    (haa : st'.availMetaAreas = st.availMetaAreas)
    (hab : st'.availMetaAreaBrk = st.availMetaAreaBrk)
    (hbs : st'.brkStart = st.brkStart) (hbc : st'.brkCur = st.brkCur) :
    MExtra3 env s st' rs := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  refine ⟨fun g hg' hm i hi => ?_, x2, ?_, fun a h => x4 a ?_, ?_⟩
  · have hk : gkey g ∈ st.groups.map gkey := by rw [← hg]; exact List.mem_map_of_mem hg'
    obtain ⟨g0, hg0, he⟩ := List.mem_map.1 hk
    simp only [gkey, Prod.mk.injEq] at he
    rw [← he.1]
    rw [← he.2] at hm hi
    exact x1 g0 hg0 hm i hi
  · unfold AvailInReserve at x3 ⊢
    rw [haa, hab]; exact x3
  · unfold InBrkArea at h ⊢
    rw [hbs, hbc] at h; exact h
  · unfold MetaAccounted at x5 ⊢
    have hl : st'.groups.length = st.groups.length := by
      rw [← List.length_map (f := gkey), hg, List.length_map]
    rw [hma, hl, hfr, hac]; exact x5

end Q812X3

end
end

section
section
/-!
# q812: generic facts about `MInv_v4` and `AvailNotLazy`

Transfers between `MInv_v4`/`MInvZ_v4` and `MInv_v3`/`MInvZ_v3`, and preservation of `AvailNotLazy`
under memory changes that keep VM metadata (or only clear `lazyFree`), under `HeapFrame`, and under
pure-state changes that keep `availMetaAreas` and `availMetaAreaBrk`.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X4

/-! ## Unpacking and packing -/

theorem to_v3 {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State}
    (h : MInv_v4 env L R b n t s) : MInv_v3 env L R b n t s := by
  obtain ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := h
  exact ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem z_to_v4 {env : HeapEnv} {L : Live} {R b n t : Nat} {p : BitVec 64} {req : Nat} {s : State}
    (h : MInvZ_v4 env L R b n t p req s) : MInv_v4 env L R b n t s := by
  obtain ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := h
  exact ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-! ## `isLazyFree` is a function of `vmMeta` -/

theorem isLazyFree_eq (m : Memory) (a : BitVec 64) :
    m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := by
  unfold Mem.isLazyFree Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isLazyFree_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  rw [isLazyFree_eq, isLazyFree_eq, h]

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

/-- `AvailNotLazy` under a memory change keeping VM metadata. -/
theorem availNotLazy_vm {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hv : ∀ a, s'.mem.vmMeta a = s.mem.vmMeta a) : AvailNotLazy s' st :=
  availNotLazy_mem hy (fun a => isLazyFree_congr (hv a))

/-- `AvailNotLazy` under a memory change keeping permissions and VM metadata. -/
theorem availNotLazy_pv {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) :
    AvailNotLazy s' st :=
  availNotLazy_vm hy (fun a => (hpv a).2)

/-- `AvailNotLazy` under `HeapFrame` (same pure state). -/
theorem availNotLazy_frame {env : HeapEnv} {L : Live} {s s' : State} {st : MallocngState}
    (hy : AvailNotLazy s st) (hF : HeapFrame env L s s') : AvailNotLazy s' st :=
  availNotLazy_pv hy hF.1

/-! ## `AvailNotLazy` under pure-state changes -/

/-- `AvailNotLazy` for a new pure state with the same uncarved `meta_area` pages. -/
theorem availNotLazy_pure {s : State} {st st' : MallocngState} (hy : AvailNotLazy s st)
    (haa : st'.availMetaAreas = st.availMetaAreas)
    (hab : st'.availMetaAreaBrk = st.availMetaAreaBrk) : AvailNotLazy s st' := by
  intro i hi
  rw [hab]; rw [haa] at hi; exact hy i hi

end Q812X4

end
end

section
section
/-! q812: `MInv_v4` under `HeapFrame` (`ChachaPolyCt.minv_frame_v4`): `Frame2`'s proof for the
`MInv_v2` conjuncts, with `MExtra3` and `AvailNotLazy` kept since permissions and VM metadata are. -/

open ChachaPolyCt Arm64 Mng

open Q812Fr2 in
theorem ChachaPolyCt.minv_frame_v4_dev :
    ∀ env L R b n t s s', MInv_v4 env L R b n t s → HeapFrame env L s s' →
      MInv_v4 env L R b n t s' := by
  intro env L R b n t s s' hI hF
  obtain ⟨st, rs, hsi, hext, hnet, hrep, hsep, habs, hlive, hstart, hacct, hl3, hl48, hx3, hy⟩ := hI
  have hx3' := Q812X3.mextra3_frame hx3 hF
  have hy' := Q812X4.availNotLazy_frame hy hF
  obtain ⟨hpv, hbytes, hbrk, hbrkS, hphys, _⟩ := hF
  have hp : PV s.mem s'.mem := hpv
  -- bytes of the allocator's regions, off the live blocks
  have hreg : ∀ a, InMRegion st rs a → ¬ InLive L a → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hl
    obtain ⟨_, _, ho, hi⟩ := hsep.1 a ha
    exact hbytes a hl ho (Or.inl hi)
  -- static bytes of the image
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
  refine ⟨st, rs, hsi, hext, hnet, ?_, hsep, habs, ?_, ?_, ?_, ?_, ?_, hx3', hy'⟩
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
  · -- MAcct
    obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hacct
    refine ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, by rw [hphys]; exact a4, a5, a6, fun a ha hs => ?_,
      a8, a9⟩
    rw [(hpv a).1] at hs; exact a7 a ha hs
  · -- `need_locks`
    have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · -- `page_size`
    rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48

end
end

section
section


end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the pre- and postcondition, the entry facts

The third-edition copies (namespace `Q812Re.V4`) of `ReallocC`'s `RPre`, `RPost`, `QR`, `EB`,
`C8`, with `MInv_v4` in place of `MInv_v2`, and the wrappers of the `MInv_v2` facts the realloc
proofs use (through `(Q812X3.to_v2 ∘ Q812X4.to_v3)`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V4

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

/-- `realloc`'s precondition (`HeapReallocOk` over `MInv_v4`). -/
def RPre (env : HeapEnv) (p : HeapArgs) (s : State) : Prop :=
  HeapCallPre MInv_v4 env p s ∧
  (∃ e, blockAt p.L p.idx = some e ∧ s.regs.read 0 = e.1 ∧
    ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a) ∧
  ¬ p.sec.regs 1 ∧ s.regs.read 1 = BitVec.ofNat 64 p.req ∧ 1 ≤ p.req ∧ p.req ≤ p.R ∧
  mallocPhysCost p.req ≤ p.b ∧ mapCountCost p.req + 4 ≤ p.n ∧ mapByteCost p.req ≤ p.t

/-- `realloc`'s postcondition (`HeapReallocOk` over `MInv_v4`). -/
def RPost (env : HeapEnv) (p : HeapArgs) (s₀ s : State) : Prop :=
  ∃ e, blockAt p.L p.idx = some e ∧
  HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
  let ptr := s.regs.read 0
  let L' := p.L.eraseIdx p.idx
  FreshBlock env.others L' s.mem ptr p.req ∧
  (∀ j < min e.2 p.req,
    s.mem.read8 (ptr + BitVec.ofNat 64 j) = s₀.mem.read8 (e.1 + BitVec.ofNat 64 j)) ∧
  MInv_v4 env (L' ++ [(ptr, p.req)]) p.R
    (p.b - mallocPhysCost p.req + freePhysRefund e.2)
    (p.n - mapCountCost p.req + mapCountCost e.2) (p.t - mapByteCost p.req + mapByteCost e.2) s

/-- The conclusion of the lockstep run of `realloc` entered at `s`. -/
def QR (env : HeapEnv) (p : HeapArgs) (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
  ∃ _ : Unit, Arm64Ct.LowEq (heapSecOut p (s false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ RPost env p (s b) (S' b)

/-- `realloc`'s entry facts in one run. -/
structure EB (env : HeapEnv) (p : HeapArgs) (s : State) : Prop where
  pc : s.pc = reallocAddr
  run : s.status = .Running
  ld : ImageLoaded s
  eok : EnvOk s
  dit : s.dit = true
  al : s.sp.toNat % 16 = 0
  ra : s.regs.read 30 ∈ returnSites reallocAddr
  pre : RPre env p s

theorem EB.to2 {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) : Q812Re.EB env p s :=
  ⟨h.pc, h.run, h.ld, h.eok, h.dit, h.al, h.ra,
    ⟨⟨(Q812X3.to_v2 ∘ Q812X4.to_v3) h.pre.1.1, h.pre.1.2⟩, h.pre.2⟩⟩

theorem EB.st {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) :
    StackOk p.stackLo heapStackNeed s := h.pre.1.2.2.2.2.1

theorem EB.oth {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) :
    ∀ a, stackBelow p.stackLo s.sp a → env.others a := h.pre.1.2.2.2.2.2

theorem EB.mi {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) :
    MInv_v4 env p.L p.R p.b p.n p.t s := h.pre.1.1

/-- Both runs' entry facts. -/
structure C8 (env : HeapEnv) (p : HeapArgs) (s : Bool → State) : Prop where
  eb : ∀ b, EB env p (s b)
  l0 : Arm64Ct.LowEq p.sec (s false) (s true)

theorem C8.to2 {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s) :
    Q812Re.C8 env p s := ⟨fun b => (hc.eb b).to2, hc.l0⟩

theorem C8.spe {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s) :
    ∀ b, (s b).sp = (s false).sp := hc.to2.spe

theorem C8.blk {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s) :
    ∃ e, blockAt p.L p.idx = some e ∧ (∀ b, (s b).regs.read 0 = e.1) ∧
      ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a := hc.to2.blk

/-! ## Wrappers of the `MInv_v2` facts -/

theorem rlt {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State}
    (h : MInv_v4 env L R b n t s) : R < 2 ^ 48 := Q812Re.rlt ((Q812X3.to_v2 ∘ Q812X4.to_v3) h)

theorem EB.ph {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) {e : BitVec 64 × Nat}
    (he : blockAt p.L p.idx = some e) (h0 : s.regs.read 0 = e.1) : PH p.stackLo s :=
  Q812Re.EB.ph h.to2 he h0

theorem ri_E {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) {B : BitVec 64}
    (hB : Bp s = B) : RI env p s (rE s B) (fun _ => False) (fun _ => False) :=
  Q812Re.ri_E h.to2 hB

theorem hlive {env : HeapEnv} {L : Live} {R b n t : Nat} {u : State}
    (h : MInv_v4 env L R b n t u) : HeapLive env L u := Q812Re.hlive ((Q812X3.to_v2 ∘ Q812X4.to_v3) h)

theorem RI.lc {env : HeapEnv} {p : HeapArgs} {s E : Bool → State} {ex fr : BitVec 64 → Prop}
    (hc : C8 env p s) (h : ∀ b, RI env p (s b) (E b) ex fr) : LC s E :=
  Q812Re.RI.lc hc.to2 h

theorem minv_of_z {env : HeapEnv} {L : Live} {R b n t : Nat} {p : BitVec 64} {req : Nat}
    {s : State} (h : MInvZ_v4 env L R b n t p req s) : MInv_v4 env L R b n t s :=
  Q812X4.z_to_v4 h

theorem minv_same {env : HeapEnv} {L : Live} {R b n t : Nat} {E u : State}
    (h : MInv_v4 env L R b n t E) (hm : u.mem = E.mem) (hos : u.os = E.os)
    (htp : u.tpidrEl0 = E.tpidrEl0) : MInv_v4 env L R b n t u :=
  minv_frame_v4_dev _ _ _ _ _ _ _ _ h ⟨fun a => by rw [hm]; exact ⟨rfl, rfl⟩,
    fun a _ _ _ => by rw [hm], by show u.os.brk = _; rw [hos],
    by show u.os.brkStart = _; rw [hos], by show u.os.physMemAvail = _; rw [hos]; rfl, htp⟩

/-- `MInv_v4` after the prologue (it wrote only realloc's frame, in `others`). -/
theorem minv_rE {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) {B : BitVec 64}
    (hB : Bp s = B) : MInv_v4 env p.L p.R p.b p.n p.t (rE s B) := by
  have hW := (wrote_Mr h.st hB).2.2.2.2
  exact minv_frame_v4_dev env p.L p.R p.b p.n p.t s _ h.mi
    ⟨fun a => ⟨hW.perm a, hW.vm a⟩, fun a _ hno _ => hW.rd a (fun hb => hno (h.oth a hb)),
      rfl, rfl, rfl, rfl⟩

/-- The common part of a nested allocator call's precondition. -/
theorem nestPre {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s) {T : State}
    {L : Live} {R b n t : Nat} (bb : Bool) (hri : RI env p (s bb) T (fun _ => False) (fun _ => False))
    (hmi : MInv_v4 env L R b n t T)
    (hcov : ∀ a, p.sec.mem a → InLive L a ∨ env.others a) :
    MInv_v4 env L R b n t T ∧
      (∀ a, (Sx p (s false)).mem a → InLive L a ∨ env.others a) ∧ ¬ (Sx p (s false)).regs 0 ∧
      ¬ (Sx p (s false)).regs 30 ∧
      StackOk p.stackLo (heapStackNeed - 256) T ∧ ∀ a, stackBelow p.stackLo T.sp a → env.others a :=
  ⟨hmi, (Q812Re.nestPre hc.to2 bb hri ((Q812X3.to_v2 ∘ Q812X4.to_v3) hmi) hcov).2⟩

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: leaving the frame

Copies of `ReallocF.exitTail`, `ReallocJ.ld2Exit` and `ReallocN.ld2ExitN` with `RF` and `QR` over
`MInv_v4` (`minv_frame_v4_dev` in place of `minv_frame_v2`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V4

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

/-- A base state inside the frame with `HeapReallocOk`'s conclusion for the block `ptr`. -/
structure RF (env : HeapEnv) (p : HeapArgs) (s E : State) (e : BitVec 64 × Nat) (ptr : BitVec 64) :
    Prop where
  ri : RI env p s E (InRange e.1 e.2) (InRange e.1 e.2)
  he : blockAt p.L p.idx = some e
  fb : FreshBlock env.others (p.L.eraseIdx p.idx) E.mem ptr p.req
  cp : ∀ j < min e.2 p.req,
    E.mem.read8 (ptr + BitVec.ofNat 64 j) = s.mem.read8 (e.1 + BitVec.ofNat 64 j)
  mi : MInv_v4 env (p.L.eraseIdx p.idx ++ [(ptr, p.req)]) p.R
    (p.b - mallocPhysCost p.req + freePhysRefund e.2)
    (p.n - mapCountCost p.req + mapCountCost e.2) (p.t - mapByteCost p.req + mapByteCost e.2) E

/-- `mov x0, x20; ldp x19, x20, [sp, #0x10]; ldp x21, x22, [sp, #0x20];
ldp x29, x30, [sp], #0x50; ret` at `0x100cfb8`. -/
theorem exitTail {k : State → State} {env : HeapEnv} {p : HeapArgs} {s E Z : Bool → State}
    {e : BitVec 64 × Nat} {ptr : BitVec 64} (hc : C8 env p s)
    (hF : ∀ b, RF env p (s b) (E b) e ptr) (hZ : ∀ b, ZS (s b) (E b) (Z b) 0x100cfb8#64 ptr)
    (hl : Arm64Ct.LowEq (Sx p (s false)) (Z false) (Z true)) :
    TR k s Z (QR env p s) := by
  have hS0 := fun b => (hc.eb b).st
  have hoth := fun b => (hc.eb b).oth
  have hspe := hc.spe
  have hBe : ∀ b, Bp (s b) = Bp (s false) := fun b => by unfold Bp; rw [hspe b]
  have hri := fun b => (hF b).ri
  have sp1 : ∀ b, (Z b).sp = Bp (s b) := fun b => (hZ b).sp.trans (hri b).sp
  have hbt := fun b => Q812W2.bp_toNat (hS0 b)
  have hal : ∀ b, (Z b).spAligned = true := fun b =>
    Q812W2.spAl _ (by rw [sp1 b]; have := hbt b; have := (hc.eb b).al; omega)
  have hm : ∀ b, (Z b).mem = (E b).mem := fun b => (hZ b).mem
  have hb2 := fun b => (hS0 b).2.1
  have rw' : ∀ b (x : BitVec 64) (o : Nat), x.toNat = (Bp (s b)).toNat + o → o + 8 ≤ 0x50 →
      Q772.RwN (Z b).mem x 8 := fun b x o hx ho => by
    rw [hm b]; exact (hri b).frw (hS0 b) (hoth b) x o hx ho
  have eo : ∀ b (o : Nat), o ≤ 0x50 → (Bp (s b) + BitVec.ofNat 64 o).toNat = (Bp (s b)).toNat + o :=
    fun b o ho => Q812W2.bpo (hS0 b) o ho
  have hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238 := fun b => reallocSites_lt _ (hc.eb b).ra
  have hcode : ∀ b, Q772.Code (Z b).mem := fun b => by rw [hm b]; exact Q772.code_of_loaded (hri b).ld
  have hrun : ∀ b, (Z b).status = .Running := fun b => by rw [(hZ b).status]; exact (hri b).run
  have hdit : ∀ b, (Z b).dit = true := fun b => by rw [(hZ b).dit]; exact (hri b).dit
  have hle : ∀ b, (Z b).sp.toNat ≤ (s b).sp.toNat := fun b => by rw [sp1 b]; have := hbt b; omega
  let T1 := eT1 s Z ptr
  let T2 := eT2 s Z ptr
  let T3 := eT3 s Z ptr
  let T4 := eT4 s Z ptr
  let T5 := eT5 s Z ptr
  have gZ : Q772.Good Z := fun b => ⟨hcode b, hrun b, hdit b⟩
  -- mov x0, x20
  refine cst 0x100cfb8#64 0xbfb8 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) [] T1 rfl
    gZ (fun b => (hZ b).pc) hra hle
    (fun b => by
      have h : (Z b).regs.read 20#5 = ptr := (hZ b).r20
      rw [Q812W2.x_movx _ 0#5 20#5 rfl rfl, h, (hZ b).pc]; rfl) (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl)
    Q772.clean_nil ?_
  have rwo : ∀ b (o : Nat), o + 8 ≤ 0x50 → Q772.RwN (Z b).mem ((Z b).sp + BitVec.ofNat 64 o) 8 :=
    fun b o ho => by rw [sp1 b]; exact rw' b _ o (eo b o (by omega)) ho
  have rd : ∀ b (o : Nat), (Z b).mem.read64 ((Z b).sp + BitVec.ofNat 64 o) = (E b).mem.read64 (Bp (s b) + BitVec.ofNat 64 o) :=
    fun b o => by rw [sp1 b, hm b]
  have gT : ∀ T : Bool → State, (∀ b, (T b).mem = (Z b).mem) → (∀ b, (T b).status = (Z b).status) →
      (∀ b, (T b).dit = (Z b).dit) → Q772.Good T := fun T h1 h2 h3 b =>
    ⟨by rw [h1 b]; exact hcode b, by rw [h2 b]; exact hrun b, by rw [h3 b]; exact hdit b⟩
  -- ldp x19, x20, [sp, #0x10]
  refine cst 0x100cfbc#64 0xbfbc (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64))
    [.memRead (Bp (s false) + 0x10#64) 8, .memRead (Bp (s false) + 0x10#64 + 8#64) 8] T2 rfl
    (gT T1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) hra hle
    (fun b => by
      rw [Q812W2.x_ldp' (T1 b) 19#5 20#5 0x10#64 ((s b).regs.read 19) ((s b).regs.read 20) (hal b)
        (rwo b 0x10 (by omega)) (by rw [a8']; exact rwo b 0x18 (by omega)) rfl rfl
        (by show (Z b).mem.read64 ((Z b).sp + BitVec.ofNat 64 0x10) = _; rw [rd]; exact (hri b).m19)
        (by show (Z b).mem.read64 ((Z b).sp + BitVec.ofNat 64 0x10 + 8#64) = _; rw [a8', rd]; exact (hri b).m20)]; rfl)
    (fun b => by
      rw [Q812W2.e_ldp (T1 b) (T2 b) 19#5 20#5 0x10#64 (hdit b) (hal b)
        (rwo b 0x10 (by omega)) (by rw [a8']; exact rwo b 0x18 (by omega))]
      show [Effect.memRead ((Z b).sp + 0x10#64) 8, Effect.memRead ((Z b).sp + 0x10#64 + 8#64) 8] = _
      rw [sp1 b, hBe b])
    (Q772.clean_read2 _ _ _ _) ?_
  -- ldp x21, x22, [sp, #0x20]
  refine cst 0x100cfc0#64 0xbfc0 (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64))
    [.memRead (Bp (s false) + 0x20#64) 8, .memRead (Bp (s false) + 0x20#64 + 8#64) 8] T3 rfl
    (gT T2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) hra hle
    (fun b => by
      rw [Q812W2.x_ldp' (T2 b) 21#5 22#5 0x20#64 ((s b).regs.read 21) ((s b).regs.read 22) (hal b)
        (rwo b 0x20 (by omega)) (by rw [a8']; exact rwo b 0x28 (by omega)) rfl rfl
        (by show (Z b).mem.read64 ((Z b).sp + BitVec.ofNat 64 0x20) = _; rw [rd]; exact (hri b).m21)
        (by show (Z b).mem.read64 ((Z b).sp + BitVec.ofNat 64 0x20 + 8#64) = _; rw [a8', rd]; exact (hri b).m22)]; rfl)
    (fun b => by
      rw [Q812W2.e_ldp (T2 b) (T3 b) 21#5 22#5 0x20#64 (hdit b) (hal b)
        (rwo b 0x20 (by omega)) (by rw [a8']; exact rwo b 0x28 (by omega))]
      show [Effect.memRead ((Z b).sp + 0x20#64) 8, Effect.memRead ((Z b).sp + 0x20#64 + 8#64) 8] = _
      rw [sp1 b, hBe b])
    (Q772.clean_read2 _ _ _ _) ?_
  -- ldp x29, x30, [sp], #0x50
  have rz0 : ∀ b, Q772.RwN (Z b).mem (Z b).sp 8 := fun b => by
    rw [sp1 b]; exact rw' b _ 0 (Nat.add_zero _).symm (by omega)
  have rz8 : ∀ b, Q772.RwN (Z b).mem ((Z b).sp + 8#64) 8 := fun b => rwo b 8 (by omega)
  refine cst 0x100cfc4#64 0xbfc4 (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x50#64))
    [.memRead (Bp (s false)) 8, .memRead (Bp (s false) + 8#64) 8] T4 rfl
    (gT T3 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) hra hle
    (fun b => by
      rw [Q812W2.x_ldpPost' (T3 b) 0x50#64 ((s b).regs.read 29) ((s b).regs.read 30) (hal b)
        (rz0 b) (rz8 b)
        (by show (Z b).mem.read64 (Z b).sp = _; rw [sp1 b, hm b]; exact (hri b).m29)
        (by show (Z b).mem.read64 ((Z b).sp + 8#64) = _; rw [sp1 b, hm b]; exact (hri b).m30)]
      have h : (T3 b).sp + 0x50#64 = (s b).sp := by
        show (Z b).sp + 0x50#64 = _; rw [sp1 b, Q812W2.bp_add]
      rw [h]; rfl)
    (fun b => by
      rw [Q812W2.e_ldpPost (T3 b) (T4 b) 0x50#64 (hdit b) (hal b) (rz0 b) (rz8 b)]
      show [Effect.memRead (Z b).sp 8, Effect.memRead ((Z b).sp + 8#64) 8] = _
      rw [sp1 b, hBe b])
    (Q772.clean_read2 _ _ _ _) ?_
  -- ret
  have h30 : ∀ b, (Rx (Z b) (s b) ptr).read 30 = (s b).regs.read 30 := fun b => by
    rw [rx_read, if_pos (by decide)]
  refine cst 0x100cfc8#64 0xbfc8 (.ret (.gpr 30#5)) [] T5 rfl
    (gT T4 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) hra
    (fun b => by show (s b).sp.toNat ≤ (s b).sp.toNat; exact Nat.le_refl _)
    (fun b => by rw [x_ret]; show { T4 b with pc := (Rx (Z b) (s b) ptr).read 30 } = _; rw [h30 b]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- the return
  have hx30 : (s false).regs.read 30 = (s true).regs.read 30 := hc.l0.1 30 (hc.eb false).pre.1.2.2.2.1
  have hfE : ∀ b, (E b).dit = true := fun b => (hri b).dit
  refine Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨hrun b, rfl, rfl⟩))
    ⟨fun b => Or.inl ⟨hrun b, rfl, rfl⟩,
    imageLoaded_mem (hm false) (hri false).ld, imageLoaded_mem (hm true) (hri true).ld, (), ?_,
    fun b => ?_⟩
  · -- low equivalence
    have := lowEq_upd hl (Rx (Z false) (s false) ptr) (Rx (Z true) (s true) ptr) (fun i hi => ?_)
      (s false).sp ((s false).regs.read 30)
    · have e1 : (T5 true) = { Z true with regs := Rx (Z true) (s true) ptr, sp := (s false).sp, pc := (s false).regs.read 30 } := by
        simp only [T5, eT5]; rw [hspe true, ← hx30]
      rw [e1]; exact this
    · rw [rx_read, rx_read]
      split
      · exact hc.l0.1 i (fun h => hi (Or.inl h))
      split
      · rfl
      · exact hl.1 i hi
  · refine ⟨envKept_mem (hm b) (hZ b).tp (hri b).ek, ?_, e, (hF b).he, ⟨⟨hrun b, rfl, rfl, ?_, ?_⟩,
      ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · show (Z b).dit = _; rw [hdit b, (hc.eb b).dit]
    · intro i h1 h2
      show (Rx (Z b) (s b) ptr).read i = _
      rw [rx_read]
      split
      · rfl
      · rename_i hn
        rw [if_neg (by rintro rfl; simp at h1)]
        by_cases h23 : i.toNat ≤ 26
        · have : 23 ≤ i.toNat := by
            have n19 : i.toNat ≠ 19 := fun h => hn (Or.inl (by apply BitVec.eq_of_toNat_eq; simp [h]))
            have n20 : i.toNat ≠ 20 := fun h => hn (Or.inr (Or.inl (by apply BitVec.eq_of_toNat_eq; simp [h])))
            have n21 : i.toNat ≠ 21 := fun h => hn (Or.inr (Or.inr (Or.inl (by apply BitVec.eq_of_toNat_eq; simp [h]))))
            have n22 : i.toNat ≠ 22 := fun h => hn (Or.inr (Or.inr (Or.inr (Or.inl (by apply BitVec.eq_of_toNat_eq; simp [h])))))
            omega
          exact (hZ b).rcs i this h23
        · have n29 : i.toNat ≠ 29 := fun h =>
            hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by apply BitVec.eq_of_toNat_eq; simp [h]))))))
          rw [(hZ b).rhi i (by omega) (by omega)]
          exact (hri b).rcs i (by omega) (by omega)
    · intro i h1 h2
      show ((Z b).vregs.read i).extractLsb' 0 64 = _
      rw [(hZ b).vregs]; exact (hri b).vl i h1 h2
    · intro a ha
      show _ ∧ _ ∧ (Z b).mem.read8 a = _
      have h : (T5 b).mem = (E b).mem := (hZ b).mem
      rw [hm b, h]; exact (hri b).mf a ha
    · intro a ha
      show (Z b).mem.perm a = _ ∧ (Z b).mem.vmMeta a = _
      rw [hm b]; exact (hri b).pk a ha
    · show (Z b).os.brkStart = _ ∧ (Z b).os.fs = _ ∧ (Z b).os.trace = _ ∧ (Z b).os.sigActions = _ ∧
        (Z b).os.sigAltStack = _ ∧ (Z b).os.sigMask = _ ∧ (Z b).os.sigPending = _
      rw [(hZ b).os]; exact (hri b).os
    · have r0 : (Rx (Z b) (s b) ptr).read 0 = ptr := by rw [rx_read]; rfl
      show FreshBlock env.others _ (Z b).mem ((Rx (Z b) (s b) ptr).read 0) p.req
      rw [r0, hm b]; exact (hF b).fb
    · have r0 : (Rx (Z b) (s b) ptr).read 0 = ptr := by rw [rx_read]; rfl
      intro j hj
      show (Z b).mem.read8 ((Rx (Z b) (s b) ptr).read 0 + _) = _
      rw [r0, hm b]; exact (hF b).cp j hj
    · have r0 : (Rx (Z b) (s b) ptr).read 0 = ptr := by rw [rx_read]; rfl
      show MInv_v4 env (_ ++ [((Rx (Z b) (s b) ptr).read 0, p.req)]) _ _ _ _ _
      rw [r0]
      exact minv_frame_v4_dev _ _ _ _ _ _ _ _ (hF b).mi ⟨fun a => by
          show (Z b).mem.perm a = _ ∧ (Z b).mem.vmMeta a = _; rw [hm b]; exact ⟨rfl, rfl⟩,
        fun a _ _ _ => by show (Z b).mem.read8 a = _; rw [hm b],
        by show (Z b).os.brk = _; rw [(hZ b).os], by show (Z b).os.brkStart = _; rw [(hZ b).os],
        by show (Z b).os.physMemAvail = _; rw [(hZ b).os]; rfl, (hZ b).tp⟩

/-- `ldp x23, x24, [sp, #0x30]; ldp x25, x26, [sp, #0x40]` at `0x100cfb0`, then the tail. -/
theorem ld2Exit {k : State → State} {env : HeapEnv} {p : HeapArgs} {s E : Bool → State}
    {e : BitVec 64 × Nat} {ptr : BitVec 64} (hc : C8 env p s)
    (hF : ∀ b, RF env p (s b) (E b) e ptr) (hpc : ∀ b, (E b).pc = 0x100cfb0#64)
    (h20 : ∀ b, (E b).regs.read 20 = ptr)
    (hl : Arm64Ct.LowEq (Sx p (s false)) (E false) (E true)) :
    TR k s E (QR env p s) := by
  have hS0 := fun b => (hc.eb b).st
  have hoth := fun b => (hc.eb b).oth
  have hBe : ∀ b, Bp (s b) = Bp (s false) := fun b => by unfold Bp; rw [hc.spe b]
  have hri := fun b => (hF b).ri
  have sp1 : ∀ b, (E b).sp = Bp (s b) := fun b => (hri b).sp
  have hbt := fun b => Q812W2.bp_toNat (hS0 b)
  have hal : ∀ b, (E b).spAligned = true := fun b =>
    Q812W2.spAl _ (by rw [sp1 b]; have := hbt b; have := (hc.eb b).al; omega)
  have hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238 := fun b => reallocSites_lt _ (hc.eb b).ra
  have hcode : ∀ b, Q772.Code (E b).mem := fun b => Q772.code_of_loaded (hri b).ld
  have hle : ∀ b, (E b).sp.toNat ≤ (s b).sp.toNat := fun b => by rw [sp1 b]; have := hbt b; omega
  have eo := fun b (o : Nat) (ho : o ≤ 0x50) => Q812W2.bpo (hS0 b) o ho
  have rwo : ∀ b (o : Nat), o + 8 ≤ 0x50 → Q772.RwN (E b).mem ((E b).sp + BitVec.ofNat 64 o) 8 :=
    fun b o ho => by rw [sp1 b]; exact (hri b).frw (hS0 b) (hoth b) _ o (eo b o (by omega)) ho
  have gE : Q772.Good E := fun b => ⟨hcode b, (hri b).run, (hri b).dit⟩
  have hdit : ∀ b, (E b).dit = true := fun b => (hri b).dit
  refine cst 0x100cfb0#64 0xbfb0 (.ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64))
    [.memRead (Bp (s false) + 0x30#64) 8, .memRead (Bp (s false) + 0x30#64 + 8#64) 8] (dZ1 s E) rfl
    gE hpc hra hle
    (fun b => by
      rw [Q812W2.x_ldp' (E b) 23#5 24#5 0x30#64 ((s b).regs.read 23) ((s b).regs.read 24) (hal b)
        (rwo b 0x30 (by omega)) (by rw [a8']; exact rwo b 0x38 (by omega)) rfl rfl
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x30) = _; rw [sp1 b]; exact (hri b).m23)
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x30 + 8#64) = _
            rw [a8', sp1 b]; exact (hri b).m24), hpc b]; rfl)
    (fun b => by
      rw [Q812W2.e_ldp (E b) (dZ1 s E b) 23#5 24#5 0x30#64 (hdit b) (hal b)
        (rwo b 0x30 (by omega)) (by rw [a8']; exact rwo b 0x38 (by omega))]
      show [Effect.memRead ((E b).sp + 0x30#64) 8, Effect.memRead ((E b).sp + 0x30#64 + 8#64) 8] = _
      rw [sp1 b, hBe b])
    (Q772.clean_read2 _ _ _ _) ?_
  have rwo1 : ∀ b (o : Nat), o + 8 ≤ 0x50 →
      Q772.RwN (dZ1 s E b).mem ((dZ1 s E b).sp + BitVec.ofNat 64 o) 8 := rwo
  have hal1 : ∀ b, (dZ1 s E b).spAligned = true := hal
  refine cst 0x100cfb4#64 0xbfb4 (.ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64))
    [.memRead (Bp (s false) + 0x40#64) 8, .memRead (Bp (s false) + 0x40#64 + 8#64) 8] (dZ2 s E) rfl
    gE (fun _ => rfl) hra hle
    (fun b => by
      rw [Q812W2.x_ldp' (dZ1 s E b) 25#5 26#5 0x40#64 ((s b).regs.read 25) ((s b).regs.read 26) (hal1 b)
        (rwo1 b 0x40 (by omega)) (by rw [a8']; exact rwo1 b 0x48 (by omega)) rfl rfl
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x40) = _; rw [sp1 b]; exact (hri b).m25)
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x40 + 8#64) = _
            rw [a8', sp1 b]; exact (hri b).m26)]; rfl)
    (fun b => by
      rw [Q812W2.e_ldp (dZ1 s E b) (dZ2 s E b) 25#5 26#5 0x40#64 (hdit b) (hal1 b)
        (rwo1 b 0x40 (by omega)) (by rw [a8']; exact rwo1 b 0x48 (by omega))]
      show [Effect.memRead ((E b).sp + 0x40#64) 8, Effect.memRead ((E b).sp + 0x40#64 + 8#64) 8] = _
      rw [sp1 b, hBe b])
    (Q772.clean_read2 _ _ _ _) ?_
  refine exitTail hc hF (fun b => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩) ?_
  · show ((((((E b).regs.write 23 _).write 24 _).write 25 _).write 26 _)).read 20 = ptr
    simp only [rd_wr]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    exact h20 b
  · intro i h1 h2
    show ((((((E b).regs.write 23 _).write 24 _).write 25 _).write 26 _)).read i = _
    simp only [rd_wr]
    have : i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 := by
      have : i.toNat = 23 ∨ i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    rcases this with rfl | rfl | rfl | rfl <;> simp
  · intro i h1 h2
    show ((((((E b).regs.write 23 _).write 24 _).write 25 _).write 26 _)).read i = _
    simp only [rd_wr]
    rw [if_neg (by rintro rfl; simp at h1), if_neg (by rintro rfl; simp at h1),
      if_neg (by rintro rfl; simp at h1), if_neg (by rintro rfl; simp at h1)]
  · refine lowEq_rp hl _ _ (fun i hi => ?_) _
    simp only [rd_wr]
    repeat' split
    all_goals first
      | (subst_vars; exact hc.l0.1 _ (fun h => hi (Or.inl h)))
      | exact hl.1 _ hi

/-- `ldp x23, x24, [sp, #0x30]; ldp x25, x26, [sp, #0x40]; b 0x100cfb8` at `0x100d028`, then the tail. -/
theorem ld2ExitN {k : State → State} {env : HeapEnv} {p : HeapArgs} {s E : Bool → State}
    {e : BitVec 64 × Nat} {ptr : BitVec 64} (hc : C8 env p s)
    (hF : ∀ b, RF env p (s b) (E b) e ptr) (hpc : ∀ b, (E b).pc = 0x100d028#64)
    (h20 : ∀ b, (E b).regs.read 20 = ptr)
    (hl : Arm64Ct.LowEq (Sx p (s false)) (E false) (E true)) :
    TR k s E (QR env p s) := by
  have hS0 := fun b => (hc.eb b).st
  have hoth := fun b => (hc.eb b).oth
  have hBe : ∀ b, Bp (s b) = Bp (s false) := fun b => by unfold Bp; rw [hc.spe b]
  have hri := fun b => (hF b).ri
  have sp1 : ∀ b, (E b).sp = Bp (s b) := fun b => (hri b).sp
  have hbt := fun b => Q812W2.bp_toNat (hS0 b)
  have hal : ∀ b, (E b).spAligned = true := fun b =>
    Q812W2.spAl _ (by rw [sp1 b]; have := hbt b; have := (hc.eb b).al; omega)
  have hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238 := fun b => reallocSites_lt _ (hc.eb b).ra
  have hcode : ∀ b, Q772.Code (E b).mem := fun b => Q772.code_of_loaded (hri b).ld
  have hle : ∀ b, (E b).sp.toNat ≤ (s b).sp.toNat := fun b => by rw [sp1 b]; have := hbt b; omega
  have eo := fun b (o : Nat) (ho : o ≤ 0x50) => Q812W2.bpo (hS0 b) o ho
  have rwo : ∀ b (o : Nat), o + 8 ≤ 0x50 → Q772.RwN (E b).mem ((E b).sp + BitVec.ofNat 64 o) 8 :=
    fun b o ho => by rw [sp1 b]; exact (hri b).frw (hS0 b) (hoth b) _ o (eo b o (by omega)) ho
  have gE : Q772.Good E := fun b => ⟨hcode b, (hri b).run, (hri b).dit⟩
  have hdit : ∀ b, (E b).dit = true := fun b => (hri b).dit
  refine cst 0x100d028#64 0xc028 (.ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64))
    [.memRead (Bp (s false) + 0x30#64) 8, .memRead (Bp (s false) + 0x30#64 + 8#64) 8] (nZ1 s E) rfl
    gE hpc hra hle
    (fun b => by
      rw [Q812W2.x_ldp' (E b) 23#5 24#5 0x30#64 ((s b).regs.read 23) ((s b).regs.read 24) (hal b)
        (rwo b 0x30 (by omega)) (by rw [a8']; exact rwo b 0x38 (by omega)) rfl rfl
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x30) = _; rw [sp1 b]; exact (hri b).m23)
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x30 + 8#64) = _
            rw [a8', sp1 b]; exact (hri b).m24), hpc b]; rfl)
    (fun b => by
      rw [Q812W2.e_ldp (E b) (nZ1 s E b) 23#5 24#5 0x30#64 (hdit b) (hal b)
        (rwo b 0x30 (by omega)) (by rw [a8']; exact rwo b 0x38 (by omega))]
      show [Effect.memRead ((E b).sp + 0x30#64) 8, Effect.memRead ((E b).sp + 0x30#64 + 8#64) 8] = _
      rw [sp1 b, hBe b])
    (Q772.clean_read2 _ _ _ _) ?_
  have rwo1 : ∀ b (o : Nat), o + 8 ≤ 0x50 →
      Q772.RwN (nZ1 s E b).mem ((nZ1 s E b).sp + BitVec.ofNat 64 o) 8 := rwo
  have hal1 : ∀ b, (nZ1 s E b).spAligned = true := hal
  refine cst 0x100d02c#64 0xc02c (.ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64))
    [.memRead (Bp (s false) + 0x40#64) 8, .memRead (Bp (s false) + 0x40#64 + 8#64) 8] (nZ2 s E) rfl
    gE (fun _ => rfl) hra hle
    (fun b => by
      rw [Q812W2.x_ldp' (nZ1 s E b) 25#5 26#5 0x40#64 ((s b).regs.read 25) ((s b).regs.read 26) (hal1 b)
        (rwo1 b 0x40 (by omega)) (by rw [a8']; exact rwo1 b 0x48 (by omega)) rfl rfl
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x40) = _; rw [sp1 b]; exact (hri b).m25)
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x40 + 8#64) = _
            rw [a8', sp1 b]; exact (hri b).m26)]; rfl)
    (fun b => by
      rw [Q812W2.e_ldp (nZ1 s E b) (nZ2 s E b) 25#5 26#5 0x40#64 (hdit b) (hal1 b)
        (rwo1 b 0x40 (by omega)) (by rw [a8']; exact rwo1 b 0x48 (by omega))]
      show [Effect.memRead ((E b).sp + 0x40#64) 8, Effect.memRead ((E b).sp + 0x40#64 + 8#64) 8] = _
      rw [sp1 b, hBe b])
    (Q772.clean_read2 _ _ _ _) ?_
  refine cst 0x100d030#64 0xc030 (.b 0xffffffffffffff88#64) []
    (fun b => { nZ2 s E b with pc := 0x100cfb8#64 }) rfl (fun b => gE b) (fun _ => rfl) hra hle
    (fun b => by rw [x_b, show (nZ2 s E b).pc + 0xffffffffffffff88#64 = 0x100cfb8#64 from
      (show (0x100d030#64 : BitVec 64) + 0xffffffffffffff88#64 = 0x100cfb8#64 by decide)])
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl (eb_b _ _ _)) Q772.clean_nil ?_
  refine exitTail hc hF (fun b => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩) ?_
  · show ((((((E b).regs.write 23 _).write 24 _).write 25 _).write 26 _)).read 20 = ptr
    simp only [rd_wr]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    exact h20 b
  · intro i h1 h2
    show ((((((E b).regs.write 23 _).write 24 _).write 25 _).write 26 _)).read i = _
    simp only [rd_wr]
    have : i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 := by
      have : i.toNat = 23 ∨ i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    rcases this with rfl | rfl | rfl | rfl <;> simp
  · intro i h1 h2
    show ((((((E b).regs.write 23 _).write 24 _).write 25 _).write 26 _)).read i = _
    simp only [rd_wr]
    rw [if_neg (by rintro rfl; simp at h1), if_neg (by rintro rfl; simp at h1),
      if_neg (by rintro rfl; simp at h1), if_neg (by rintro rfl; simp at h1)]
  · refine lowEq_rp hl _ _ (fun i hi => ?_) _
    simp only [nZ2, rd_wr]
    repeat' split
    all_goals first
      | (subst_vars; exact hc.l0.1 _ (fun h => hi (Or.inl h)))
      | exact hl.1 _ hi

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: leaving the frame from the `mremap` path (`0x100d0ec`)
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V4

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

def mZ1 (s E : Bool → State) : Bool → State := fun b => { E b with
  regs := ((E b).regs.write 23 ((s b).regs.read 23)).write 24 ((s b).regs.read 24),
  pc := 0x100d0f0#64 }

def mZ2 (s E : Bool → State) : Bool → State := fun b => { E b with
  regs := ((((E b).regs.write 23 ((s b).regs.read 23)).write 24 ((s b).regs.read 24)).write 25
    ((s b).regs.read 25)).write 26 ((s b).regs.read 26),
  pc := 0x100d0f4#64 }

/-- `ldp x23, x24, [sp, #0x30]; ldp x25, x26, [sp, #0x40]; b 0x100cfb8` at `0x100d0ec`, then the tail. -/
theorem ld2ExitM {k : State → State} {env : HeapEnv} {p : HeapArgs} {s E : Bool → State}
    {e : BitVec 64 × Nat} {ptr : BitVec 64} (hc : C8 env p s)
    (hF : ∀ b, RF env p (s b) (E b) e ptr) (hpc : ∀ b, (E b).pc = 0x100d0ec#64)
    (h20 : ∀ b, (E b).regs.read 20 = ptr)
    (hl : Arm64Ct.LowEq (Sx p (s false)) (E false) (E true)) :
    TR k s E (QR env p s) := by
  have hS0 := fun b => (hc.eb b).st
  have hoth := fun b => (hc.eb b).oth
  have hBe : ∀ b, Bp (s b) = Bp (s false) := fun b => by unfold Bp; rw [hc.spe b]
  have hri := fun b => (hF b).ri
  have sp1 : ∀ b, (E b).sp = Bp (s b) := fun b => (hri b).sp
  have hbt := fun b => Q812W2.bp_toNat (hS0 b)
  have hal : ∀ b, (E b).spAligned = true := fun b =>
    Q812W2.spAl _ (by rw [sp1 b]; have := hbt b; have := (hc.eb b).al; omega)
  have hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238 := fun b => reallocSites_lt _ (hc.eb b).ra
  have hcode : ∀ b, Q772.Code (E b).mem := fun b => Q772.code_of_loaded (hri b).ld
  have hle : ∀ b, (E b).sp.toNat ≤ (s b).sp.toNat := fun b => by rw [sp1 b]; have := hbt b; omega
  have eo := fun b (o : Nat) (ho : o ≤ 0x50) => Q812W2.bpo (hS0 b) o ho
  have rwo : ∀ b (o : Nat), o + 8 ≤ 0x50 → Q772.RwN (E b).mem ((E b).sp + BitVec.ofNat 64 o) 8 :=
    fun b o ho => by rw [sp1 b]; exact (hri b).frw (hS0 b) (hoth b) _ o (eo b o (by omega)) ho
  have gE : Q772.Good E := fun b => ⟨hcode b, (hri b).run, (hri b).dit⟩
  have hdit : ∀ b, (E b).dit = true := fun b => (hri b).dit
  refine cst 0x100d0ec#64 0xc0ec (.ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64))
    [.memRead (Bp (s false) + 0x30#64) 8, .memRead (Bp (s false) + 0x30#64 + 8#64) 8] (mZ1 s E) rfl
    gE hpc hra hle
    (fun b => by
      rw [Q812W2.x_ldp' (E b) 23#5 24#5 0x30#64 ((s b).regs.read 23) ((s b).regs.read 24) (hal b)
        (rwo b 0x30 (by omega)) (by rw [a8']; exact rwo b 0x38 (by omega)) rfl rfl
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x30) = _; rw [sp1 b]; exact (hri b).m23)
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x30 + 8#64) = _
            rw [a8', sp1 b]; exact (hri b).m24), hpc b]; rfl)
    (fun b => by
      rw [Q812W2.e_ldp (E b) (mZ1 s E b) 23#5 24#5 0x30#64 (hdit b) (hal b)
        (rwo b 0x30 (by omega)) (by rw [a8']; exact rwo b 0x38 (by omega))]
      show [Effect.memRead ((E b).sp + 0x30#64) 8, Effect.memRead ((E b).sp + 0x30#64 + 8#64) 8] = _
      rw [sp1 b, hBe b])
    (Q772.clean_read2 _ _ _ _) ?_
  have rwo1 : ∀ b (o : Nat), o + 8 ≤ 0x50 →
      Q772.RwN (mZ1 s E b).mem ((mZ1 s E b).sp + BitVec.ofNat 64 o) 8 := rwo
  have hal1 : ∀ b, (mZ1 s E b).spAligned = true := hal
  refine cst 0x100d0f0#64 0xc0f0 (.ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64))
    [.memRead (Bp (s false) + 0x40#64) 8, .memRead (Bp (s false) + 0x40#64 + 8#64) 8] (mZ2 s E) rfl
    gE (fun _ => rfl) hra hle
    (fun b => by
      rw [Q812W2.x_ldp' (mZ1 s E b) 25#5 26#5 0x40#64 ((s b).regs.read 25) ((s b).regs.read 26) (hal1 b)
        (rwo1 b 0x40 (by omega)) (by rw [a8']; exact rwo1 b 0x48 (by omega)) rfl rfl
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x40) = _; rw [sp1 b]; exact (hri b).m25)
        (by show (E b).mem.read64 ((E b).sp + BitVec.ofNat 64 0x40 + 8#64) = _
            rw [a8', sp1 b]; exact (hri b).m26)]; rfl)
    (fun b => by
      rw [Q812W2.e_ldp (mZ1 s E b) (mZ2 s E b) 25#5 26#5 0x40#64 (hdit b) (hal1 b)
        (rwo1 b 0x40 (by omega)) (by rw [a8']; exact rwo1 b 0x48 (by omega))]
      show [Effect.memRead ((E b).sp + 0x40#64) 8, Effect.memRead ((E b).sp + 0x40#64 + 8#64) 8] = _
      rw [sp1 b, hBe b])
    (Q772.clean_read2 _ _ _ _) ?_
  refine cst 0x100d0f4#64 0xc0f4 (.b 0xfffffffffffffec4#64) []
    (fun b => { mZ2 s E b with pc := 0x100cfb8#64 }) rfl (fun b => gE b) (fun _ => rfl) hra hle
    (fun b => by rw [x_b, show (mZ2 s E b).pc + 0xfffffffffffffec4#64 = 0x100cfb8#64 from
      (show (0x100d0f4#64 : BitVec 64) + 0xfffffffffffffec4#64 = 0x100cfb8#64 by decide)])
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl (eb_b _ _ _)) Q772.clean_nil ?_
  refine exitTail hc hF (fun b => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩) ?_
  · show ((((((E b).regs.write 23 _).write 24 _).write 25 _).write 26 _)).read 20 = ptr
    simp only [rd_wr]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    exact h20 b
  · intro i h1 h2
    show ((((((E b).regs.write 23 _).write 24 _).write 25 _).write 26 _)).read i = _
    simp only [rd_wr]
    have : i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 := by
      have : i.toNat = 23 ∨ i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    rcases this with rfl | rfl | rfl | rfl <;> simp
  · intro i h1 h2
    show ((((((E b).regs.write 23 _).write 24 _).write 25 _).write 26 _)).read i = _
    simp only [rd_wr]
    rw [if_neg (by rintro rfl; simp at h1), if_neg (by rintro rfl; simp at h1),
      if_neg (by rintro rfl; simp at h1), if_neg (by rintro rfl; simp at h1)]
  · refine lowEq_rp hl _ _ (fun i hi => ?_) _
    simp only [mZ2, rd_wr]
    repeat' split
    all_goals first
      | (subst_vars; exact hc.l0.1 _ (fun h => hi (Or.inl h)))
      | exact hl.1 _ hi

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the nested calls and the move path

Copies of `ReallocG.callImpl`, `ReallocH.callCpy`, `ReallocI.callFree` and `ReallocJ.movePath`
over `MInv_v4`, the nested allocator calls through `minv_mallocImplZOk_nested_v4` and
`minv_libcFreeOk_nested_v4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V4

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

/-- `bl __libc_malloc_impl` at `0x100cf88` with `x0 = req`. -/
theorem callImpl {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s E S : Bool → State} {Q : (Bool → State) → Prop} (hc : C8 env p s)
    (hE : ∀ b, RI env p (s b) (E b) (fun _ => False) (fun _ => False))
    (hmi : ∀ b, MInv_v4 env p.L p.R p.b p.n p.t (E b))
    (hl : Arm64Ct.LowEq (Sx p (s false)) (E false) (E true))
    {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hS : ∀ b, RV (E b) (S b) 0x100cf88#64 v dom (ps b)) (h0 : 0#5 ∈ dom)
    (hv0 : v 0#5 = BitVec.ofNat 64 p.req)
    (H : ∀ (U : Bool → State) (ptr : BitVec 64),
      (∀ b, RI env p (s b) (U b) (fun _ => False) (fun _ => False)) →
      (∀ b, (U b).pc = 0x100cf8c#64) → (∀ b, (U b).regs.read 0 = ptr) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (S b).regs.read i) →
      (∀ b, FreshBlock env.others p.L (U b).mem ptr p.req) →
      (∀ b, MInv_v4 env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
        (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) (U b)) →
      Arm64Ct.LowEq (Sx p (s false)) (U false) (U true) → TR k s U Q) :
    TR k s S Q := by
  have c : LC s E := RI.lc hc hE
  have hg := lcgood c hS
  refine cst 0x100cf88#64 0xbf88 (.bl 0xfffffffffffff7d4#64) []
    (fun b => { S b with regs := (S b).regs.write 30 0x100cf8c#64, pc := 0x100c75c#64 }) rfl hg
    (fun b => (hS b).pc) c.ra (lcspS c hS) (fun b => by rw [x_bl, (hS b).pc]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hg b).2.2 rfl rfl) Q772.clean_nil ?_
  have hS0 := fun b => (hc.eb b).st
  have hoth := fun b => (hc.eb b).oth
  have hbt := fun b => Q812W2.bp_toNat (hS0 b)
  have hriS : ∀ b, RI env p (s b) (S b) (fun _ => False) (fun _ => False) := fun b => (hE b).rv (hS b)
  have hriT : ∀ b, RI env p (s b)
      ({ S b with regs := (S b).regs.write 30 0x100cf8c#64, pc := 0x100c75c#64 } : State)
      (fun _ => False) (fun _ => False) := fun b =>
    (hriS b).same rfl rfl rfl rfl rfl rfl rfl (fun i h1 h2 => by
      show ((S b).regs.write 30 _).read i = _
      rw [rd_wr, if_neg (by rintro rfl; simp at h2)])
  have hTsp : ∀ b, (S b).sp = Bp (s b) := fun b => (hriT b).sp
  have hsub : ∀ b a, stackBelow p.stackLo (S b).sp a → stackBelow p.stackLo (s b).sp a :=
    fun b a h => by have := hbt b; unfold stackBelow at *; rw [hTsp b] at h; omega
  have hT0 : ∀ b, ((S b).regs.write 30 0x100cf8c#64).read 0 = BitVec.ofNat 64 p.req := fun b => by
    rw [rd_wr, if_neg (by decide), (hS b).rv 0 h0]; exact hv0
  have hl1 := lowEq_wr (lowEq_rv hl hS trivial) 30 0x100cf8c#64 0x100c75c#64
  have hcI := minv_mallocImplZOk_nested_v4 k hk env
  unfold Arm64Ct.CtCall at hcI
  refine Arm64Ct.treach_call hcI (pN p (s false)) (fun b => rfl) (fun b => (hriT b).run)
    (fun b => (hriT b).ld)
    (fun b => ncs' (pcv := 0x100c75c#64) (r := 0x100cf8c#64) (hriT b).run rfl (by show ((S b).regs.write 30 _).read 30 = _; rw [rd_wr, if_pos rfl])
      (by decide))
    (fun b => ⟨(hriT b).eok, (hriT b).dit,
      by show (S b).sp.toNat % 16 = 0; rw [hTsp b]; have := hbt b; have := (hc.eb b).al; omega,
      by
        show ((S b).regs.write 30 _).read 30 ∈ _; rw [rd_wr, if_pos rfl]
        exact List.mem_append_right _ (List.mem_singleton_self _),
      ?_⟩)
    hl1 (fun b => nest_stop (hS0 b) (hTsp b)) ?_
  · obtain ⟨-, -, -, -, h1, hR, hcb, hcn, hct⟩ := (hc.eb b).pre
    exact ⟨nestPre hc b (hriT b) (minv_same (hmi b) (hS b).mem (hS b).os (hS b).tp)
      (hc.eb b).pre.1.2.1, hT0 b, h1, hR, hcb, Nat.le_trans (Nat.le_add_right _ 4) hcn, hct⟩
  · intro w U hcs hilU hlowU hpost
    have hx0 : ∀ b, (U b).regs.read 0 = (U false).regs.read 0 := by
      intro b; cases b
      · rfl
      · refine (hlowU.1 0 ?_).symm
        rintro ((h | ⟨-, h⟩) | ⟨-, h⟩)
        · exact (hc.eb false).pre.1.2.2.1 h
        · exact h rfl
        · exact h rfl
    refine H U ((U false).regs.read 0) (fun b => ?_) (fun b => ?_) hx0 (fun b i h1 h2 => ?_)
      (fun b => ?_) (fun b => ?_) (lowEq_nest (hsub false) hlowU)
    · obtain ⟨hk1, hd1, ⟨habi, hmf, hpk, ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩, -, -⟩ := hpost b
      exact (hriT b).after (hS0 b) habi hmf hpk (fun a h => fp_in (hS0 b) (hTsp b) h)
        (fun a h hs => fp_below (hS0 b) (hoth b) (hTsp b) (fun _ (h : False) => h.elim) h hs)
        (fun _ h => h) (fun _ h => h) (fun a h => h) (hilU b) hk1 hd1
        ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩
    · obtain ⟨-, -, ⟨⟨-, hpc, -⟩, -⟩, -⟩ := hpost b
      rw [hpc]; show ((S b).regs.write 30 _).read 30 = _; rw [rd_wr, if_pos rfl]
    · obtain ⟨-, -, ⟨⟨-, -, -, hcs', -⟩, -⟩, -⟩ := hpost b
      rw [hcs' i h1 h2]; show ((S b).regs.write 30 _).read i = _
      rw [rd_wr, if_neg (by rintro rfl; simp at h2)]
    · obtain ⟨-, -, -, hfb, -⟩ := hpost b
      rw [← hx0 b]; exact hfb
    · obtain ⟨-, -, -, -, hmz⟩ := hpost b
      rw [← hx0 b]; exact minv_of_z hmz

/-- `bl memcpy` at `0x100cfa4` with `x0 = ptr`, `x1 = e.1`, `x2 = min e.2 req`. -/
theorem callCpy {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s E S : Bool → State} {Q : (Bool → State) → Prop} (hc : C8 env p s)
    (hE : ∀ b, RI env p (s b) (E b) (fun _ => False) (fun _ => False))
    {e : BitVec 64 × Nat} (he : blockAt p.L p.idx = some e) {ptr : BitVec 64}
    (hfb : ∀ b, FreshBlock env.others p.L (E b).mem ptr p.req) {R' b' n' t' : Nat}
    (hmi : ∀ b, MInv_v4 env (p.L ++ [(ptr, p.req)]) R' b' n' t' (E b))
    (hl : Arm64Ct.LowEq (Sx p (s false)) (E false) (E true))
    {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hS : ∀ b, RV (E b) (S b) 0x100cfa4#64 v dom (ps b)) (h0 : 0#5 ∈ dom) (h1 : 1#5 ∈ dom)
    (h2 : 2#5 ∈ dom) (hv0 : v 0#5 = ptr) (hv1 : v 1#5 = e.1)
    (hv2 : v 2#5 = BitVec.ofNat 64 (min e.2 p.req))
    (H : ∀ U : Bool → State,
      (∀ b, RI env p (s b) (U b) (fun _ => False) (fun _ => False)) →
      (∀ b, (U b).pc = 0x100cfa8#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (S b).regs.read i) →
      (∀ b, FreshBlock env.others p.L (U b).mem ptr p.req) →
      (∀ b, MInv_v4 env (p.L ++ [(ptr, p.req)]) R' b' n' t' (U b)) →
      (∀ b j, j < min e.2 p.req →
        (U b).mem.read8 (ptr + BitVec.ofNat 64 j) = (s b).mem.read8 (e.1 + BitVec.ofNat 64 j)) →
      Arm64Ct.LowEq (Sx p (s false)) (U false) (U true) → TR k s U Q) :
    TR k s S Q := by
  have c : LC s E := RI.lc hc hE
  have hg := lcgood c hS
  refine cst 0x100cfa4#64 0xbfa4 (.bl 0x6cc#64) []
    (fun b => { S b with regs := (S b).regs.write 30 0x100cfa8#64, pc := 0x100d670#64 }) rfl hg
    (fun b => (hS b).pc) c.ra (lcspS c hS) (fun b => by rw [x_bl, (hS b).pc]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hg b).2.2 rfl rfl) Q772.clean_nil ?_
  have hS0 := fun b => (hc.eb b).st
  have hoth := fun b => (hc.eb b).oth
  have hbt := fun b => Q812W2.bp_toNat (hS0 b)
  have hm : ∀ b, (S b).mem = (E b).mem := fun b => (hS b).mem
  have hriS : ∀ b, RI env p (s b) (S b) (fun _ => False) (fun _ => False) := fun b => (hE b).rv (hS b)
  have hriT : ∀ b, RI env p (s b)
      ({ S b with regs := (S b).regs.write 30 0x100cfa8#64, pc := 0x100d670#64 } : State)
      (fun _ => False) (fun _ => False) := fun b =>
    (hriS b).same rfl rfl rfl rfl rfl rfl rfl (fun i h1 h2 => by
      show ((S b).regs.write 30 _).read i = _
      rw [rd_wr, if_neg (by rintro rfl; simp at h2)])
  have hTsp : ∀ b, (S b).sp = Bp (s b) := fun b => (hriT b).sp
  have hsub : ∀ b a, stackBelow p.stackLo (S b).sp a → stackBelow p.stackLo (s b).sp a :=
    fun b a h => by have := hbt b; unfold stackBelow at *; rw [hTsp b] at h; omega
  have hr : ∀ b (j : BitVec 5), j ∈ dom → j ≠ 30 →
      ((S b).regs.write 30 0x100cfa8#64).read j = v j := fun b j hj hne => by
    rw [rd_wr, if_neg hne]; exact (hS b).rv j hj
  -- the blocks
  have hlv : ∀ b, HeapLive env (p.L ++ [(ptr, p.req)]) (E b) := fun b => hlive (hmi b)
  have hmemE : e ∈ p.L ++ [(ptr, p.req)] := List.mem_append_left _ (blk_mem he)
  have hbs : e.1.toNat + e.2 ≤ 2 ^ 48 := ((hlv false).2 e hmemE).1
  have hn1 : min e.2 p.req ≤ e.2 := Nat.min_le_left _ _
  have hn2 : min e.2 p.req ≤ p.req := Nat.min_le_right _ _
  have hdst : ∀ b a, InRange ptr (min e.2 p.req) a →
      IsRw (S b).mem a ∧ ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a := fun b a ha => by
    obtain ⟨-, -, -, -, h⟩ := hfb b
    rw [hm b]
    exact h a ⟨ha.1, by have := ha.2; omega⟩
  have hsrc : ∀ b a, InRange e.1 (min e.2 p.req) a →
      IsRw (S b).mem a ∧ InLive p.L a ∧ ¬ env.others a := fun b a ha => by
    have ha' : InRange e.1 e.2 a := ⟨ha.1, by have := ha.2; omega⟩
    obtain ⟨h1, h2, -⟩ := ((hlv b).2 e hmemE).2 a ha'
    rw [hm b]
    exact ⟨h1, ⟨e, blk_mem he, ha'⟩, h2⟩
  have hbd : ptr.toNat + min e.2 p.req ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, h, -⟩ := hfb false; omega
  have hl1 : Arm64Ct.LowEq (Sx p (s false)) (S false) (S true) := lowEq_rv hl hS trivial
  have hc' := (memOk k hk).memcpy
  unfold PlainCall ChachaPolyCt.CtCall Arm64Ct.CtCall at hc'
  refine Arm64Ct.treach_call hc' (cpA p (s false) ptr e.1 (min e.2 p.req)) (fun b => rfl)
    (fun b => (hriT b).run) (fun b => (hriT b).ld)
    (fun b => ncs' (pcv := 0x100d670#64) (r := 0x100cfa8#64) (hriT b).run rfl
      (by show ((S b).regs.write 30 _).read 30 = _; rw [rd_wr, if_pos rfl]) (by decide))
    (fun b => cpyPre (s := s false) (hc.eb b).pre.1.2.2.2.1 (hriT b).eok (hriT b).dit
      (by show (S b).sp.toNat % 16 = 0; rw [hTsp b]; have := hbt b; have := (hc.eb b).al; omega)
      (by show ((S b).regs.write 30 0x100cfa8#64).read 30 ∈ _; rw [rd_wr, if_pos rfl]; exact memcpy_site)
      (by rw [hr b 0 h0 (by decide)]; exact hv0) (by rw [hr b 1 h1 (by decide)]; exact hv1)
      (by rw [hr b 2 h2 (by decide)]; exact hv2) (hdst b) (hsrc b) hbd (by omega)
      ⟨by
        show p.stackLo.toNat + 256 ≤ (S b).sp.toNat
        rw [hTsp b]; have := (hS0 b).1; have := hbt b; unfold heapStackNeed at *; omega,
       by show (S b).sp.toNat ≤ 2 ^ 48; rw [hTsp b]; have := (hS0 b).2.1; have := hbt b; omega,
       fun a ha => by
        have ha' : stackBelow p.stackLo (s b).sp a := hsub b a ha
        exact ⟨Q772.isRw_congr ((hriS b).pk a (Or.inl (hoth b a ha'))) ((hS0 b).2.2 a ha').1,
          ((hS0 b).2.2 a ha').2⟩⟩
      (fun a ha => hoth b a (hsub b a ha)))
    (lowEq_c (lowEq_wr hl1 30 _ _) (hc.eb false).pre.1.2.2.1
      (by show ((S false).regs.write 30 _).read 1 = ((S true).regs.write 30 _).read 1
          rw [hr false 1 h1 (by decide), hr true 1 h1 (by decide)])
      (by show ((S false).regs.write 30 _).read 2 = ((S true).regs.write 30 _).read 2
          rw [hr false 2 h2 (by decide), hr true 2 h2 (by decide)]))
    (fun b => nest_stop (hS0 b) (hTsp b)) ?_
  intro w U hcs hilU hlowU hpost
  have hP := fun b => (hpost b).2.2.1
  -- the old block is public
  have hpub : ∀ a, InBuf (ptr, min e.2 p.req) a → ¬ (Sx p (s false)).mem (e.1 + (a - ptr)) := by
    intro a ha
    have a1 : ptr.toNat ≤ a.toNat := ha.1
    have a2 : a.toNat < ptr.toNat + min e.2 p.req := ha.2
    have hj : (a - ptr).toNat < min e.2 p.req := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact a1)]; omega
    have hx : InRange e.1 e.2 (e.1 + (a - ptr)) := by
      have : (e.1 + (a - ptr)).toNat = e.1.toNat + (a - ptr).toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      constructor <;> rw [this] <;> omega
    rintro (h | h)
    · obtain ⟨e', he', -, hs⟩ := (hc.eb false).pre.2.1
      rw [he] at he'; cases he'
      exact hs _ hx h
    · obtain ⟨-, ho, -⟩ := ((hlv false).2 e hmemE).2 _ hx
      exact ho (hoth false _ h)
  have hU : ∀ b, RI env p (s b) (U b) (fun _ => False) (fun _ => False) := fun b => by
    obtain ⟨habi, hmf, hpk, hos, -, -⟩ := hP b
    refine (hriT b).after (hS0 b) habi hmf hpk (F := fun a => PlainOut _ a ∨ stackBelow _ _ a)
      (fun a h => ?_) (fun a h hs => ?_) (fun _ h => h) (fun _ h => h) (fun _ _ => trivial)
      (hilU b) (hpost b).1 (hpost b).2.1 (by rw [hos]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · rcases h with ⟨x, hx, ha⟩ | h
      · simp [copyShape, cpA] at hx; subst hx
        obtain ⟨-, h2, h3, h4⟩ := hdst b a ha
        exact Or.inl ⟨h2, h3, h4⟩
      · exact Or.inr (Or.inr (Or.inl (hsub b a h)))
    · rcases h with ⟨x, hx, ha⟩ | h
      · simp [copyShape, cpA] at hx; subst hx
        exact absurd (hoth b a hs) (hdst b a ha).2.2.1
      · unfold stackBelow at h; rw [hTsp b] at h; exact h.2
  refine H U hU (fun b => ?_) (fun b i h1 h2 => ?_) (fun b => ?_) (fun b => ?_) (fun b j hj => ?_)
    (lowEq_cpy (fun a h => hsub false a h) hpub hlowU)
  · rw [(hP b).1.2.1]; show ((S b).regs.write 30 0x100cfa8#64).read 30 = _; rw [rd_wr]; rfl
  · rw [(hP b).1.2.2.2.1 i h1 h2]
    show ((S b).regs.write 30 0x100cfa8#64).read i = _
    rw [rd_wr, if_neg (by rintro rfl; simp at h2)]
  · obtain ⟨f1, f2, f3, f4, f5⟩ := hfb b
    refine ⟨f1, f2, f3, f4, fun a ha => ⟨?_, (f5 a ha).2⟩⟩
    exact Q772.isRw_congr ((hP b).2.2.1 a trivial) (by
      show IsRw (S b).mem a; rw [hm b]; exact (f5 a ha).1)
  · obtain ⟨-, hmf, hpk, hos, htp, -⟩ := hP b
    refine minv_frame_v4_dev _ _ _ _ _ _ (E b) (U b) (hmi b) ⟨fun a => ?_, fun a hl ho _ => ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [(hpk a trivial).1, (hpk a trivial).2]
      show (S b).mem.perm a = _ ∧ (S b).mem.vmMeta a = _
      rw [hm b]; exact ⟨rfl, rfl⟩
    · rw [(hmf a ?_).2.2]
      · show (S b).mem.read8 a = _; rw [hm b]
      rintro (⟨x, hx, ha⟩ | h)
      · simp [copyShape, cpA] at hx; subst hx
        exact hl ⟨(ptr, p.req), List.mem_append_right _ (List.mem_singleton_self _),
          ⟨ha.1, by have := ha.2; simp only at this ⊢; omega⟩⟩
      · exact ho (hoth b a (hsub b a h))
    · show (U b).os.brk = (E b).os.brk
      rw [hos]; show (S b).os.brk = _; rw [(hS b).os]
    · show (U b).os.brkStart = (E b).os.brkStart
      rw [hos]; show (S b).os.brkStart = _; rw [(hS b).os]
    · show (U b).os.physMemAvail = (E b).os.physMemAvail
      rw [hos]; show (S b).os.physMemAvail = _; rw [(hS b).os]
    · rw [htp]; exact (hS b).tp
  · have hjn : j < e.2 := by omega
    have e1 := rb_get (hpost b).2.2.2.2 j hj
    simp only [cpA] at e1
    rw [e1]
    show (S b).mem.read8 _ = _
    rw [hm b]
    obtain ⟨-, hx⟩ := old_at (hlv b) hmemE hjn
    have hnf := live_nfp (L := p.L) (a := e.1 + BitVec.ofNat 64 j) (hlive (hc.eb b).mi) ⟨e, blk_mem he, ?_⟩ (hS0 b) (hoth b)
    · exact ((hE b).mf _ hnf).2.2
    · obtain ⟨-, hx'⟩ := old_at (hlive (hc.eb b).mi) (blk_mem he) hjn
      exact hx'

/-- `bl __libc_free` at `0x100cfac` with `x0 = e.1`. -/
theorem callFree {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s E S : Bool → State} {Q : (Bool → State) → Prop} (hc : C8 env p s)
    (hE : ∀ b, RI env p (s b) (E b) (fun _ => False) (fun _ => False))
    {e : BitVec 64 × Nat} (he : blockAt p.L p.idx = some e) {ptr : BitVec 64}
    (hfb : ∀ b, FreshBlock env.others p.L (E b).mem ptr p.req)
    (hmi : ∀ b, MInv_v4 env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
      (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) (E b))
    (hcp : ∀ b j, j < min e.2 p.req →
      (E b).mem.read8 (ptr + BitVec.ofNat 64 j) = (s b).mem.read8 (e.1 + BitVec.ofNat 64 j))
    (hl : Arm64Ct.LowEq (Sx p (s false)) (E false) (E true))
    {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hS : ∀ b, RV (E b) (S b) 0x100cfac#64 v dom (ps b)) (h0 : 0#5 ∈ dom) (hv0 : v 0#5 = e.1)
    (H : ∀ U : Bool → State, (∀ b, RF env p (s b) (U b) e ptr) →
      (∀ b, (U b).pc = 0x100cfb0#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (S b).regs.read i) →
      Arm64Ct.LowEq (Sx p (s false)) (U false) (U true) → TR k s U Q) :
    TR k s S Q := by
  have c : LC s E := RI.lc hc hE
  have hg := lcgood c hS
  refine cst 0x100cfac#64 0xbfac (.bl 0xffffffffffffe824#64) []
    (fun b => { S b with regs := (S b).regs.write 30 0x100cfb0#64, pc := 0x100b7d0#64 }) rfl hg
    (fun b => (hS b).pc) c.ra (lcspS c hS) (fun b => by rw [x_bl, (hS b).pc]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hg b).2.2 rfl rfl) Q772.clean_nil ?_
  have hS0 := fun b => (hc.eb b).st
  have hoth := fun b => (hc.eb b).oth
  have hbt := fun b => Q812W2.bp_toNat (hS0 b)
  have hm : ∀ b, (S b).mem = (E b).mem := fun b => (hS b).mem
  have hriS : ∀ b, RI env p (s b) (S b) (fun _ => False) (fun _ => False) := fun b => (hE b).rv (hS b)
  have hriT : ∀ b, RI env p (s b)
      ({ S b with regs := (S b).regs.write 30 0x100cfb0#64, pc := 0x100b7d0#64 } : State)
      (fun _ => False) (fun _ => False) := fun b =>
    (hriS b).same rfl rfl rfl rfl rfl rfl rfl (fun i h1 h2 => by
      show ((S b).regs.write 30 _).read i = _
      rw [rd_wr, if_neg (by rintro rfl; simp at h2)])
  have hTsp : ∀ b, (S b).sp = Bp (s b) := fun b => (hriT b).sp
  have hsub : ∀ b a, stackBelow p.stackLo (S b).sp a → stackBelow p.stackLo (s b).sp a :=
    fun b a h => by have := hbt b; unfold stackBelow at *; rw [hTsp b] at h; omega
  have hT0 : ∀ b, ((S b).regs.write 30 0x100cfb0#64).read 0 = e.1 := fun b => by
    rw [rd_wr, if_neg (by decide), (hS b).rv 0 h0]; exact hv0
  have hlv : ∀ b, HeapLive env (p.L ++ [(ptr, p.req)]) (E b) := fun b => hlive (hmi b)
  have hmemE : e ∈ p.L ++ [(ptr, p.req)] := List.mem_append_left _ (blk_mem he)
  have heo : ∀ a, InRange e.1 e.2 a → ¬ env.others a := fun a ha =>
    (((hlv false).2 e hmemE).2 a ha).2.1
  have hl1 := lowEq_wr (lowEq_rv hl hS trivial) 30 0x100cfb0#64 0x100b7d0#64
  have hcF := minv_libcFreeOk_nested_v4 k hk env
  unfold Arm64Ct.CtCall at hcF
  refine Arm64Ct.treach_call hcF (pF p (s false) ptr) (fun b => rfl) (fun b => (hriT b).run)
    (fun b => (hriT b).ld)
    (fun b => ncs' (pcv := 0x100b7d0#64) (r := 0x100cfb0#64) (hriT b).run rfl
      (by show ((S b).regs.write 30 _).read 30 = _; rw [rd_wr, if_pos rfl]) (by decide))
    (fun b => ⟨(hriT b).eok, (hriT b).dit,
      by show (S b).sp.toNat % 16 = 0; rw [hTsp b]; have := hbt b; have := (hc.eb b).al; omega,
      by
        show ((S b).regs.write 30 _).read 30 ∈ _; rw [rd_wr, if_pos rfl]
        exact List.mem_append_right _ (List.mem_singleton_self _),
      ?_⟩)
    hl1 (fun b => nest_stop (hS0 b) (hTsp b)) ?_
  · refine ⟨nestPre hc b (hriT b) (minv_same (hmi b) (hS b).mem (hS b).os (hS b).tp)
      (fun a h => ((hc.eb b).pre.1.2.1 a h).imp_left inLive_app), e, blockAt_app he, hT0 b,
      fun a ha => ?_⟩
    rintro (h | h)
    · obtain ⟨e', he', -, hs⟩ := (hc.eb false).pre.2.1
      rw [he] at he'; cases he'
      exact hs a ha h
    · exact heo a ha (hoth false a h)
  · intro w U hcs hilU hlowU hpost
    refine H U (fun b => ?_) (fun b => ?_) (fun b i h1 h2 => ?_) (lowEq_nest (hsub false) hlowU)
    · obtain ⟨hk1, hd1, e', he', ⟨habi, hmf, hpk, ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩, hmiU⟩ := hpost b
      have hee : e' = e := by
        have := blockAt_app (x := (ptr, p.req)) he
        have he2 : blockAt (p.L ++ [(ptr, p.req)]) p.idx = some e' := he'
        rw [this] at he2
        cases he2; rfl
      subst hee
      have hfr := hfb b
      obtain ⟨f1, f2, f3, f4, f5⟩ := hfr
      -- a byte of the new block is in no footprint of the `free` call
      have hnew : ∀ a, InRange ptr p.req a →
          ¬ HeapCallFp env (p.L ++ [(ptr, p.req)]) p.stackLo
            ({ S b with regs := (S b).regs.write 30 0x100cfb0#64, pc := 0x100b7d0#64 } : State)
            (InRange e'.1 e'.2) a := by
        intro a ha
        obtain ⟨-, hnl, hno, hni⟩ := f5 a ha
        rintro (⟨h1, -⟩ | h' | h' | h' | h')
        · exact h1 ⟨(ptr, p.req), List.mem_append_right _ (List.mem_singleton_self _), ha⟩
        · exact hni (heapStatic_image h')
        · exact hno (hoth b a (hsub b a h'))
        · exact hni (errno_image h')
        · exact hnl ⟨e', blk_mem he, h'⟩
      refine ⟨(hriT b).after (hS0 b) habi hmf hpk (ex2 := InRange e'.1 e'.2)
          (fr2 := InRange e'.1 e'.2) (fun a h => ?_) (fun a h hs => ?_) (fun _ h => h.elim)
          (fun _ h => h.elim) (fun a h => ?_) (hilU b) hk1 hd1 ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩,
        he, ⟨f1, f2, f3, f4, fun a ha => ⟨?_, fun hl => ?_, (f5 a ha).2.2⟩⟩, fun j hj => ?_, ?_⟩
      · rcases h with ⟨h1, h2, h3⟩ | h'
        · exact Or.inl ⟨fun hl => h1 (inLive_app hl), h2, h3⟩
        · exact fp_in (L := p.L) (hS0 b) (hTsp b) (Or.inr h')
      · exact fp_below (L := p.L ++ [(ptr, p.req)]) (hS0 b) (hoth b) (hTsp b) heo h hs
      · rcases h with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨inLive_app h1, h2⟩
      · refine Q772.isRw_congr (hpk a (Or.inr ⟨⟨(ptr, p.req),
          List.mem_append_right _ (List.mem_singleton_self _), ha⟩, fun h => (f5 a ha).2.1
            ⟨e', blk_mem he, h⟩⟩)) ?_
        show IsRw (S b).mem a; rw [hm b]; exact (f5 a ha).1
      · obtain ⟨f, hf, hr⟩ := hl
        exact (f5 a ha).2.1 ⟨f, List.mem_of_mem_eraseIdx hf, hr⟩
      · have hj' : j < p.req := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
        have hx : InRange ptr p.req (ptr + BitVec.ofNat 64 j) := by
          have : (ptr + BitVec.ofNat 64 j).toNat = ptr.toNat + j := Q772.toNat_add_of _ _ (by omega)
          constructor <;> rw [this] <;> omega
        rw [(hmf _ (hnew _ hx)).2.2]
        show (S b).mem.read8 _ = _
        rw [hm b]; exact hcp b j hj
      · have e1 : (pF p (s false) ptr).L.eraseIdx (pF p (s false) ptr).idx =
            p.L.eraseIdx p.idx ++ [(ptr, p.req)] :=
          List.eraseIdx_append_of_lt_length (idx_lt he) _
        rw [e1] at hmiU
        exact hmiU
    · obtain ⟨-, -, -, -, ⟨⟨-, hpc, -⟩, -⟩, -⟩ := hpost b
      rw [hpc]; show ((S b).regs.write 30 _).read 30 = _; rw [rd_wr, if_pos rfl]
    · obtain ⟨-, -, -, -, ⟨⟨-, -, -, hcs', -⟩, -⟩, -⟩ := hpost b
      rw [hcs' i h1 h2]; show ((S b).regs.write 30 _).read i = _
      rw [rd_wr, if_neg (by rintro rfl; simp at h2)]

/-- The move path: `mov x0, x21` at `0x100cf84`, `__libc_malloc_impl`, `memcpy`, `__libc_free`,
the restores and the return. -/
theorem movePath {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s E S : Bool → State} (hc : C8 env p s)
    (hE : ∀ b, RI env p (s b) (E b) (fun _ => False) (fun _ => False))
    (hmi : ∀ b, MInv_v4 env p.L p.R p.b p.n p.t (E b))
    (hl : Arm64Ct.LowEq (Sx p (s false)) (E false) (E true))
    {e : BitVec 64 × Nat} (he : blockAt p.L p.idx = some e)
    {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hS : ∀ b, RV (E b) (S b) 0x100cf84#64 v dom (ps b))
    (h19 : 19#5 ∈ dom) (h21 : 21#5 ∈ dom) (h23 : 23#5 ∈ dom)
    (hv19 : v 19#5 = e.1) (hv21 : v 21#5 = BitVec.ofNat 64 p.req)
    (hv23 : v 23#5 = e.1 + BitVec.ofNat 64 e.2) :
    TR k s S (QR env p s) := by
  have c : LC s E := RI.lc hc hE
  have hR : p.req < 2 ^ 48 := Nat.lt_of_le_of_lt (hc.eb false).pre.2.2.2.2.2.1 (rlt (hmi false))
  have hb2 : e.1.toNat + e.2 ≤ 2 ^ 48 := ((hlive (hmi false)).2 e (blk_mem he)).1
  -- mov x0, x21
  refine stW c hS 0xbf84 0x100cf88#64 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0)
    0#5 (BitVec.ofNat 64 p.req) rfl
    (fun b => by rw [Q812W2.x_movx _ 0#5 21#5 rfl rfl, (hS b).rv 21#5 h21, hv21, (hS b).pc]; rfl)
    (fun S1 hS1 => ?_)
  have r19 : ∀ b, (S1 b).regs.read 19#5 = e.1 := fun b => by
    rw [(hS1 b).rv 19#5 (List.mem_cons_of_mem _ h19)]; simp only [upd]; rw [if_neg (by decide)]
    exact hv19
  have r21 : ∀ b, (S1 b).regs.read 21#5 = BitVec.ofNat 64 p.req := fun b => by
    rw [(hS1 b).rv 21#5 (List.mem_cons_of_mem _ h21)]; simp only [upd]; rw [if_neg (by decide)]
    exact hv21
  have r23 : ∀ b, (S1 b).regs.read 23#5 = e.1 + BitVec.ofNat 64 e.2 := fun b => by
    rw [(hS1 b).rv 23#5 (List.mem_cons_of_mem _ h23)]; simp only [upd]; rw [if_neg (by decide)]
    exact hv23
  -- bl __libc_malloc_impl
  refine callImpl hk hc hE hmi hl hS1 (List.mem_cons_self ..) (by simp [upd])
    (fun U ptr hU hpc hx0 hreg hfb hmiU hlU => ?_)
  have c1 : LC s U := RI.lc hc hU
  have hx0' : ∀ b, (U b).regs.read 0#5 = ptr := hx0
  have u19 : ∀ b, (U b).regs.read 19#5 = e.1 := fun b => by
    rw [hreg b 19#5 (by decide) (by decide)]; exact r19 b
  have u21 : ∀ b, (U b).regs.read 21#5 = BitVec.ofNat 64 p.req := fun b => by
    rw [hreg b 21#5 (by decide) (by decide)]; exact r21 b
  have u23 : ∀ b, (U b).regs.read 23#5 = e.1 + BitVec.ofNat 64 e.2 := fun b => by
    rw [hreg b 23#5 (by decide) (by decide)]; exact r23 b
  have hR0 : ∀ b, RV (U b) (U b) 0x100cf8c#64 (fun _ => ptr) [0#5] none := fun b =>
    RV.self (U b) _ (hpc b) _ _ (fun j hj => by simp at hj; subst hj; exact hx0' b)
      (fun j hj => by simp at hj; subst hj; decide)
  -- mov x20, x0
  refine stW c1 hR0 0xbf8c 0x100cf90#64 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0)
    20#5 ptr rfl
    (fun b => by rw [Q812W2.x_movx _ 20#5 0#5 rfl rfl, hx0' b, hpc b]; rfl) (fun R1 hR1 => ?_)
  -- cbz x0
  refine stB c1 hR1 0xbf90 (.cbz .W64 false (.gpr 0#5) 0x178#64) 0x100cf94#64 rfl
    (fun b => by
      rw [x_cbzN _ 0#5 _ rfl (by rw [(hR1 b).rv 0#5 (by simp)]; simp only [upd]; exact (hfb b).1),
        (hR1 b).pc]; rfl)
    (fun R2 hR2 => ?_)
  -- sub x2, x23, x19
  refine stW c1 hR2 0xbf94 0x100cf98#64 (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 23#5) (.gpr 19#5) .LSL 0)
    2#5 (BitVec.ofNat 64 e.2) rfl
    (fun b => by
      rw [x_subr _ _ _ _ rfl rfl rfl, (hR2 b).nd 23#5 (by decide), u23 b, (hR2 b).nd 19#5 (by decide),
        u19 b, (hR2 b).pc, show e.1 + BitVec.ofNat 64 e.2 - e.1 = BitVec.ofNat 64 e.2 by bv_omega]; rfl)
    (fun R3 hR3 => ?_)
  -- mov x1, x19
  refine stW c1 hR3 0xbf98 0x100cf9c#64 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 19#5) .LSL 0)
    1#5 e.1 rfl
    (fun b => by rw [Q812W2.x_movx _ 1#5 19#5 rfl rfl, (hR3 b).nd 19#5 (by decide), u19 b, (hR3 b).pc]; rfl)
    (fun R4 hR4 => ?_)
  -- cmp x2, x21
  refine stF c1 hR4 0xbf9c 0x100cfa0#64 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 21#5) .LSL 0)
    (AddWithCarry64 (BitVec.ofNat 64 e.2) (~~~(BitVec.ofNat 64 p.req)) true).2 rfl
    (fun b => by
      rw [x_cmp64 _ 2#5 21#5 rfl rfl, (hR4 b).rv 2#5 (by simp), (hR4 b).nd 21#5 (by decide), u21 b,
        (hR4 b).pc]
      rfl)
    (fun R5 hR5 => ?_)
  -- csel x2, x2, x21, ls
  refine stW c1 hR5 0xbfa0 0x100cfa4#64 (.condSelect .W64 .CSEL (.gpr 2#5) (.gpr 2#5) (.gpr 21#5) .LS)
    2#5 (BitVec.ofNat 64 (min e.2 p.req)) rfl
    (fun b => by
      have hf := (hR5 b).flg
      rw [x_csel _ _ _ _ _ rfl rfl rfl, show ConditionHolds CondCode.LS (R5 b).pstate =
          ConditionHolds CondCode.LS (AddWithCarry64 (BitVec.ofNat 64 e.2) (~~~(BitVec.ofNat 64 p.req)) true).2
          by rw [hf], (hR5 b).rv 2#5 (by simp), (hR5 b).nd 21#5 (by decide), u21 b, (hR5 b).pc]
      have : upd (upd (upd (fun _ => ptr) 20#5 ptr) 2#5 (BitVec.ofNat 64 e.2)) 1#5 e.1 2#5 =
          BitVec.ofNat 64 e.2 := by simp [upd]
      rw [this, csel_min _ _ (by omega) (by omega)]; rfl)
    (fun R6 hR6 => ?_)
  -- bl memcpy
  refine callCpy hk hc hU he hfb hmiU hlU hR6 (by simp) (by simp) (by simp) (by simp [upd])
    (by simp [upd]) (by simp [upd]) (fun U2 hU2 hpc2 hreg2 hfb2 hmi2 hcp2 hl2 => ?_)
  have c2 : LC s U2 := RI.lc hc hU2
  have w19 : ∀ b, (U2 b).regs.read 19#5 = e.1 := fun b => by
    rw [hreg2 b 19#5 (by decide) (by decide), (hR6 b).nd 19#5 (by decide), u19 b]
  have w20 : ∀ b, (U2 b).regs.read 20#5 = ptr := fun b => by
    rw [hreg2 b 20#5 (by decide) (by decide), (hR6 b).rv 20#5 (by simp)]; simp [upd]
  have hQ0 : ∀ b, RV (U2 b) (U2 b) 0x100cfa8#64 (fun _ => 0#64) [] none := fun b =>
    RV.self (U2 b) _ (hpc2 b) _ _ (fun j hj => by simp at hj) (fun j hj => by simp at hj)
  -- mov x0, x19
  refine stW c2 hQ0 0xbfa8 0x100cfac#64 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)
    0#5 e.1 rfl
    (fun b => by rw [Q812W2.x_movx _ 0#5 19#5 rfl rfl, w19 b, hpc2 b]; rfl) (fun Q1 hQ1 => ?_)
  -- bl __libc_free
  refine callFree hk hc hU2 he hfb2 hmi2 hcp2 hl2 hQ1 (by simp) (by simp [upd])
    (fun U3 hF3 hpc3 hreg3 hl3 => ld2Exit hc hF3 hpc3 (fun b => ?_) hl3)
  show (U3 b).regs.read 20#5 = ptr
  rw [hreg3 b 20#5 (by decide) (by decide), (hQ1 b).nd 20#5 (by decide), w20 b]

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the in-place path

Copies of `ReallocN.IPF`, `ReallocQ.ipFacts'` (with `MExtra3` for the pure state whose slot's
request changed: `set_size` writes bytes only, so permissions and VM metadata are kept, and the
groups' mappings and the `meta` bookkeeping are unchanged), `ReallocK.MoveK` and
`ReallocR.inPlace2`, over `MInv_v4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 1000000
set_option linter.unusedVariables false

namespace Q812Re.V4

open Q812C (LC upd rd_wr TR cst fsub64 fsub32)
open Q812W2 (Bp)
open Q812Rq

/-- What the in-place path needs of the allocator's representation at the base `E`: arithmetic
bounds, the bytes `set_size` writes are read-write, allocator-owned and off the other live
blocks, and after `set_size` the block `(e.1, req)` is fresh and `MInv_v4` holds for the list with
`e` replaced. -/
structure IPF (env : HeapEnv) (p : HeapArgs) (E : State) (e : BitVec 64 × Nat) (eA : BitVec 64)
    (A : Nat) (hb : BitVec 8) : Prop where
  hA : A < 2 ^ 31
  hP : 3 ≤ e.1.toNat
  hPA : e.1.toNat + A < 2 ^ 64
  rw : SSRw E.mem e.1 eA p.req A
  fp : ∀ a, ssW e.1 eA p.req A a → ¬ InImage a ∧ ¬ env.others a ∧ (¬ InLive p.L a ∨ InRange e.1 e.2 a)
  fb : FreshBlock env.others (p.L.eraseIdx p.idx) (ssMem E.mem e.1 eA p.req A hb) e.1 p.req
  mi : MInv_v4 env (p.L.eraseIdx p.idx ++ [(e.1, p.req)]) p.R
    (p.b - mallocPhysCost p.req + freePhysRefund e.2)
    (p.n - mapCountCost p.req + mapCountCost e.2) (p.t - mapByteCost p.req + mapByteCost e.2)
    { E with mem := ssMem E.mem e.1 eA p.req A hb }

/-- `ipFacts` (`ReallocN`), with the image's read-only data (`hro`). -/
theorem ipFacts' {env : HeapEnv} {p : HeapArgs} {E : State} {e : BitVec 64 × Nat}
    (hmi : MInv_v4 env p.L p.R p.b p.n p.t E) (he : blockAt p.L p.idx = some e)
    {M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8} {AV FM : BitVec 32}
    {U : BitVec 16} {Rw : BitVec 32}
    (hD : DF E.mem e.1 M F K hb W F16 F8 AV FM U Rw)
    (hN : DN e.1 hb W F16 F8 AV FM F U Rw)
    (hend : eAddr e.1 W hb F F8 U - BitVec.ofNat 64 (resN hb Rw) = e.1 + BitVec.ofNat 64 e.2)
    (hfit : p.req ≤ min (eAddr e.1 W hb F F8 U - e.1).toNat 131051)
    (hsc : F16.toNat / 64 % 64 ≤ 47)
    (hpre : 1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧ mapCountCost p.req + 4 ≤ p.n ∧
      mapByteCost p.req ≤ p.t)
    (hro : Q812C.RoData E.mem) :
    IPF env p E e (eAddr e.1 W hb F F8 U) (eAddr e.1 W hb F F8 U - e.1).toNat hb := by
  obtain ⟨st, rs, hsi, hext, hnet, hrep, hsep, habs, hlive, hstart, hacct, hl3, hl48, hx3, hy⟩ := hmi
  have hmem : e ∈ p.L := List.mem_of_getElem? he
  obtain ⟨g, hg, idx, hidx, aid, r0, off, hs, he'⟩ := mem_userBlocks ((List.Perm.mem_iff habs).1 hmem)
  subst he'
  have X : GX env st rs p.L g idx aid r0 off := ⟨hsi, hsep, habs, hg, hidx, hs⟩
  -- the decoded values are the slot's
  have Az := Q812C.azf_of hsi hrep hg hidx hs
  have N := Q812C.azn_of hsi hrep hg hidx hs
  obtain ⟨eM, eF, eK, ehb, eW, eF16, eF8, eAV, eFM⟩ := AZ.uniq_all hD.az Az.az
  have eF' : F = Q812C.zF g := eF
  have ehb' : hb = Q812C.zHb g idx r0 off := ehb
  have eW' : W = Q812C.zW g idx off := eW
  have eF16' : F16 = Q812C.zF16 g := eF16
  have eF8' : F8 = Q812C.zF8 g := eF8
  subst eF' ehb' eW' eF16' eF8'
  have hsc' : (Q812C.zF16 g).toNat / 64 % 64 = g.sc := N.sc
  have h48 : g.sc < 48 := by omega
  have eU : U = Q812C.zU g := by
    have t1 := (hD.tab (Or.inl hsc)).1
    rw [hsc'] at t1
    rw [← t1, (Q812C.table_read hro h48).1]; rfl
  subst eU
  have hwf := si_wf hsi g hg
  have Fg := gfacts hwf
  have hor := X.hor
  obtain ⟨_, _, _, _, hG16, hli32, _, _, h9, h10, _, h12, _, _, h15, _, h17, _⟩ := hwf
  have hsm := Q812C.stride_mod g
  have hidxl : idx ≤ g.lastIdx := by have := Fg.len; omega
  have hfl : (Q812C.zF g).toNat = g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096 := Az.fl
  have hmp : (Q812C.zF g).toNat / 4096 = g.mapPages := by rw [hfl]; omega
  have hF8 : (Q812C.zF8 g).toNat = (Q812C.zF g).toNat % 256 := N.hF8
  have hli8 : (Q812C.zF8 g).toNat % 32 = g.lastIdx := by rw [hF8, hfl]; omega
  have hU : (Q812C.zU g).toNat = sizeClassUnits g.sc := by
    unfold Q812C.zU; simp; have := (Q812C.units_le _ h48).2; omega
  have hstr : strN (Q812C.zF g) (Q812C.zF8 g) (Q812C.zU g) = g.stride := by
    unfold strN; rw [hmp, hli8, hU]
    unfold GroupDesc.stride groupStride
    rw [if_pos h48]
    by_cases hc : g.mapPages ≠ 0 ∧ g.lastIdx = 0
    · rw [if_pos hc, if_pos (by simp; omega)]
    · rw [if_neg hc, if_neg (by simp; omega)]; unfold sizeClassStride UNIT; omega
  have hhb32 : (Q812C.zHb g idx r0 off).toNat % 32 = idx := by
    have := hb_toNat idx ((g.stride - 4) - (16 * off + r0)) (by omega)
    unfold Q812C.zHb; rw [this]; omega
  have hga := Q812C.ga_eq hsi hg hidx hs
  have hsA : sAddr (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (Q812C.zW g idx off)
      (Q812C.zHb g idx r0 off) (Q812C.zF g) (Q812C.zF8 g) (Q812C.zU g) = g.slotAddr idx := by
    unfold sAddr gBase
    rw [hga, hhb32, hstr, ← BitVec.ofNat_mul]
    unfold GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have heA : eAddr (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (Q812C.zW g idx off)
      (Q812C.zHb g idx r0 off) (Q812C.zF g) (Q812C.zF8 g) (Q812C.zU g) = g.slotEndAddr idx := by
    unfold eAddr; rw [hsA, hstr]
    unfold GroupDesc.slotAddr GroupDesc.slotEndAddr
    rw [add_ofNat_add, Nat.succ_mul]
    congr 2; omega
  have hAe : (g.slotEndAddr idx - (g.slotAddr idx + BitVec.ofNat 64 (16 * off))).toNat =
      g.stride - 4 - 16 * off := by
    have hPA := X.hPA
    rw [X.eA, add_sub_left', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp only at hfit ⊢
  rw [heA, hAe] at hfit ⊢
  -- the arithmetic
  have hreq : 16 * off + p.req + 4 ≤ g.stride := by
    have := Nat.min_le_left (g.stride - 4 - 16 * off) 131051; omega
  have hreqT : p.req < MMAP_THRESHOLD := by
    have := Nat.min_le_right (g.stride - 4 - 16 * off) 131051; unfold MMAP_THRESHOLD; omega
  have hS31 : g.stride < 2 ^ 31 := by
    obtain ⟨_, _, _, h28⟩ := hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact h28 g hg h48
  have hP3 := X.hP3
  have hPA := X.hPA
  have hss := X.ssRw hrep p.req
  have W := ss_wrote (Q812C.zHb g idx r0 off) hss
  have hhb : Q812C.zHb g idx r0 off = ibHdrByte idx ((g.stride - 4) - (16 * off + r0)) := rfl
  -- the new block is fresh
  have hfb : FreshBlock env.others (p.L.eraseIdx p.idx)
      (ssMem E.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) (g.slotEndAddr idx) p.req
        (g.stride - 4 - 16 * off) (Q812C.zHb g idx r0 off))
      (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) p.req := by
    refine ⟨fun h => by rw [h] at hP3; simp at hP3, by omega, ?_, by omega, fun a ha => ?_⟩
    · rw [X.pTo]
      have hq : g.stride = 16 * (g.stride / 16) := by omega
      have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
        rw [hq, Nat.mul_left_comm]; simp
      omega
    · have hr := X.inRange hreq ha
      refine ⟨W.isRw (X.rw hrep hr), ?_, (X.sep hr).1, (X.sep hr).2⟩
      rintro ⟨f, hf, hfa⟩
      rcases X.live hr with hin | hnl
      · exact pw_erase hlive.1 he hf hin hfa
      · exact hnl ⟨f, List.mem_of_mem_eraseIdx hf, hfa⟩
  refine ⟨by omega, hP3, Nat.lt_of_le_of_lt hPA (by decide), hss, fun a ha => ?_, hfb, ?_⟩
  · have hr := X.ssW_reg ha
    exact ⟨(X.sep hr).2, (X.sep hr).1, (X.live hr).symm⟩
  -- `MInv_v4`
  have UA0 : UA st g idx aid r0 off p.req := ⟨hsi, hg, hidx, hs, hreq, hreqT, h48⟩
  refine ⟨rqS st g.groupId idx (.userAlloc aid p.req off), rs, stateInv_rq UA0, mextra_rq hext,
    net_rq hnet, X.mrep hrep hreq _ hhb, msep_rq hsep, mabs_rq UA0 habs he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- HeapLive
    refine ⟨List.pairwise_append.2 ⟨hlive.1.sublist (List.eraseIdx_sublist _ _),
      List.pairwise_singleton _ _, fun f hf f' hf' a hfa hfa' => ?_⟩, fun f hf => ?_⟩
    · rw [List.mem_singleton] at hf'
      subst hf'
      exact (hfb.2.2.2.2 a hfa').2.1 ⟨f, hf, hfa⟩
    · rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨h1, h2⟩ := hlive.2 f (List.mem_of_mem_eraseIdx hf)
        exact ⟨h1, fun a ha => ⟨W.isRw (h2 a ha).1, (h2 a ha).2⟩⟩
      · rw [List.mem_singleton] at hf
        subst hf
        exact ⟨hfb.2.2.2.1, fun a ha => ⟨(hfb.2.2.2.2 a ha).1, (hfb.2.2.2.2 a ha).2.2⟩⟩
  · -- MStart
    intro h0
    exfalso
    have := (hsi.2.2.2.2.2.2.1 h0).2.2.2.2.2.1
    rw [this] at hg
    cases hg
  · -- MAcct
    obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hacct
    have s1 := sum_erase mallocPhysCost he
    have s2 := sum_erase mapCountCost he
    have s3 := sum_erase mapByteCost he
    simp only at s1 s2 s3
    refine ⟨Bh, Nh, Th, I0, T0, ivs, ?_, ?_, ?_, ?_, a5, a6, fun a ha hp => ?_, a8, a9⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil]
      unfold freePhysRefund
      omega
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil]
      omega
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil]
      omega
    · rw [mPhys_rq]; exact a4
    · rw [W.perm] at hp
      rcases a7 a ha hp with h | h
      · exact Or.inl h
      · exact Or.inr (reg_rq.2 h)
  · -- `need_locks`
    show (ssMem _ _ _ _ _ _).read8 _ = _
    rw [X.unchR hss (fun hr => (X.sep hr).2 image_l3)]
    exact hl3
  · -- `page_size`
    show readLe (ssMem _ _ _ _ _ _) _ _ = _
    rw [readLe_congr 8 _ (fun j hj => X.unchR hss (fun hr => (X.sep hr).2
      (libc_image (libc_in j 48 (by omega)))))]
    exact hl48
  · -- MExtra3
    exact Q812X3.mextra3_pure (Q812X3.mextra3_pv hx3 (fun a => ⟨W.perm a, W.vm a⟩))
      (map_rq Q812X3.gkey (fun x => rfl) st.groups) rfl rfl rfl rfl rfl rfl rfl
  · -- AvailNotLazy
    exact Q812X4.availNotLazy_pure (Q812X4.availNotLazy_pv hy (fun a => ⟨W.perm a, W.vm a⟩)) rfl rfl

theorem ssW_fp {env : HeapEnv} {p : HeapArgs} {E : State} {e : BitVec 64 × Nat} {eA : BitVec 64}
    {A : Nat} {hb : BitVec 8} (h : IPF env p E e eA A hb) (a : BitVec 64) (ha : ssW e.1 eA p.req A a) :
    IsRw E.mem a ∧ ¬ InImage a ∧ ¬ env.others a ∧ (¬ InLive p.L a ∨ InRange e.1 e.2 a) := by
  refine ⟨?_, (h.fp a ha).1, (h.fp a ha).2.1, (h.fp a ha).2.2⟩
  rcases ha with rfl | ⟨hl, rfl⟩ | ⟨h5, i, hi, rfl⟩
  · exact h.rw.w3
  · exact h.rw.wn hl
  · exact h.rw.w5 h5 i hi

/-- The move-path continuation `afterPrologue` is given (`movePath`). -/
def MoveK (k : State → State) (env : HeapEnv) (p : HeapArgs) (s : Bool → State)
    (e : BitVec 64 × Nat) : Prop :=
  ∀ (E S : Bool → State) (v : BitVec 5 → BitVec 64) (dom : List (BitVec 5))
    (ps : Bool → Option PState),
    (∀ b, RI env p (s b) (E b) (fun _ => False) (fun _ => False)) →
    (∀ b, MInv_v4 env p.L p.R p.b p.n p.t (E b)) →
    Arm64Ct.LowEq (Sx p (s false)) (E false) (E true) →
    (∀ b, RV (E b) (S b) 0x100cf84#64 v dom (ps b)) →
    19#5 ∈ dom → 21#5 ∈ dom → 23#5 ∈ dom →
    v 19#5 = e.1 → v 21#5 = BitVec.ofNat 64 p.req → v 23#5 = e.1 + BitVec.ofNat 64 e.2 →
    TR k s S (QR env p s)

theorem inPlace2 {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s : Bool → State} (hc : C8 env p s) {B : BitVec 64} (hB : ∀ b, Bp (s b) = B)
    {e : BitVec 64 × Nat} (he : blockAt p.L p.idx = some e) (h0 : ∀ b, (s b).regs.read 0 = e.1)
    (hE : ∀ b, RI env p (s b) (rE (s b) B) (fun _ => False) (fun _ => False))
    (hmi : ∀ b, MInv_v4 env p.L p.R p.b p.n p.t (rE (s b) B))
    (hl : Arm64Ct.LowEq (Sx p (s false)) (rE (s false) B) (rE (s true) B))
    {M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8} {AV FM : BitVec 32}
    {U : BitVec 16} {Rw : BitVec 32}
    (hD : ∀ b, DF (rE (s b) B).mem e.1 M F K hb W F16 F8 AV FM U Rw)
    (hN : DN e.1 hb W F16 F8 AV FM F U Rw)
    (hend : eAddr e.1 W hb F F8 U - BitVec.ofNat 64 (resN hb Rw) = e.1 + BitVec.ofNat 64 e.2)
    {T : Bool → State} {pf : PState}
    (hT : ∀ b, RV (rE (s b) B) (T b) 0x100cef4#64
      (vD e.1 (BitVec.ofNat 64 p.req) M F hb W F16 F8 U Rw) dD (some pf))
    (hfit : (BitVec.ofNat 64 p.req).toNat ≤ min (eAddr e.1 W hb F F8 U - e.1).toNat 131051)
    (Hmove : MoveK k env p s e) :
    TR k s T (QR env p s) := by
  have c := RI.lc hc hE
  have hro : ∀ b, Q812C.RoData (rE (s b) B).mem := fun b => Q812C.roData_of_loaded (hE b).ld
  have hR : p.req < 2 ^ 48 := Nat.lt_of_le_of_lt (hc.eb false).pre.2.2.2.2.2.1 (rlt (hmi false))
  have hreq : (BitVec.ofNat 64 p.req).toNat = p.req := Nat.mod_eq_of_lt (by omega)
  rw [hreq] at hfit
  refine clsRun c hT (by omega) hro (fun T w dom C hT hC hkD h2m hw2 => ?_)
  have kd : ∀ j ∈ kD, j ∈ dom ∧ w j = vD e.1 (BitVec.ofNat 64 p.req) M F hb W F16 F8 U Rw j := hkD
  have v6 : w 6#5 = BitVec.ofNat 64 (F16.toNat / 64 % 64) := by
    rw [(kd 6#5 (by simp [kD])).2]; simp [vD, vB, vA, vC]
  refine stF c hT 0xbf7c 0x100cf80#64 (.addSubShift .W32 .SUBS .xzr (.gpr 6#5) (.gpr 2#5) .LSL 0)
    (fsub32 (BitVec.ofNat 64 (F16.toNat / 64 % 64)) (BitVec.ofNat 64 (C + 1))) rfl (fun b => by
      rw [x_cmp32 _ _ _ rfl rfl, (hT b).rv 6#5 (kd 6#5 (by simp [kD])).1, v6, (hT b).rv 2#5 h2m, hw2,
        (hT b).pc]
      rfl) (fun T hT => ?_)
  have hsc63 : F16.toNat / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hcond : ConditionHolds .LE (fsub32 (BitVec.ofNat 64 (F16.toNat / 64 % 64)) (BitVec.ofNat 64 (C + 1)))
      = decide (F16.toNat / 64 % 64 ≤ C + 1) := by
    rw [Q812C.c_le32 _ _ (by simp; omega) (by simp; omega)]
    simp [Nat.mod_eq_of_lt (show F16.toNat / 64 % 64 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show C + 1 < 2 ^ 64 by omega)]
  by_cases hle : F16.toNat / 64 % 64 ≤ C + 1
  · refine stBt c hT 0xbf80 .LE 0x70#64 0x100cff0#64 rfl (by rw [hcond]; simp [hle]) (fun T hT => ?_)
    have hsc : F16.toNat / 64 % 64 ≤ 47 := by rcases hN.sc with h | h <;> omega
    have IP := fun b => ipFacts' (hmi b) he (hD b) hN hend hfit hsc (hc.eb b).pre.2.2.2.2 (hro b)
    have hA := (IP false).hA
    have hP := (IP false).hP
    have hPA := (IP false).hPA
    have heA : eAddr e.1 W hb F F8 U = e.1 + BitVec.ofNat 64 (eAddr e.1 W hb F F8 U - e.1).toNat := by
      rw [ofNat_toNat64]; bv_omega
    refine ssRun c hT (P := e.1) (eA := eAddr e.1 W hb F F8 U) (N := p.req)
      (A := (eAddr e.1 W hb F F8 U - e.1).toNat) (hb := hb)
      ⟨(kd 3#5 (by simp [kD])).1, by rw [(kd 3#5 (by simp [kD])).2, ofNat_toNat64]; simp [vD]⟩
      ⟨(kd 21#5 (by simp [kD])).1, by rw [(kd 21#5 (by simp [kD])).2]; simp [vD, vB, vA, vC]⟩
      ⟨(kd 5#5 (by simp [kD])).1, by rw [(kd 5#5 (by simp [kD])).2]; simp [vD, vB]⟩
      ⟨(kd 19#5 (by simp [kD])).1, by rw [(kd 19#5 (by simp [kD])).2]; simp [vD, vB, vA, vC]⟩
      ⟨(kd 4#5 (by simp [kD])).1, by rw [(kd 4#5 (by simp [kD])).2]; simp [vD, vB, vA, vC]⟩
      (by omega) hA hP hPA heA
      (fun b => ⟨by rw [← m3]; exact (hD b).az.r3, by rw [← m3]; exact (hD b).az.c3⟩)
      (fun b => (IP b).rw.w3) (fun b => (IP b).rw.wn) (fun b => (IP b).rw.w5)
      (fun T' w' dom' ps' hT' h20m h20 => ?_)
    refine ld2ExitN hc (e := e) (ptr := e.1) (fun b => ?_) (fun b => (hT' b).pc)
      (fun b => ((hT' b).rv 20#5 h20m).trans h20)
      (lowEq_rv (lowEq_ss hl hb (IP false).rw (IP true).rw) hT' trivial)
    refine ⟨(RI.wrote (u' := ssE (fun b => rE (s b) B) e.1 (eAddr e.1 W hb F F8 U) p.req
        (eAddr e.1 W hb F F8 U - e.1).toNat hb b) (ex' := InRange e.1 e.2) (fr' := InRange e.1 e.2)
        (hE b) (hc.eb b).st (hc.eb b).oth (ss_wrote hb (IP b).rw) (fun a ha => ssW_fp (IP b) a ha)
        (fun _ h => h.elim) (fun _ h => h.elim) rfl rfl rfl rfl rfl rfl (fun _ _ _ => rfl)).rv (hT' b),
      he, by rw [(hT' b).mem]; exact (IP b).fb, fun j hj => ?_,
      minv_same (IP b).mi (hT' b).mem (hT' b).os (hT' b).tp⟩
    have hj1 : j < e.2 := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have hj2 : j < p.req := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
    rw [(hT' b).mem]
    show (ssMem (rE (s b) B).mem _ _ _ _ _).read8 _ = _
    rw [(ss_wrote hb (IP b).rw).rd _ (ssW_not hP hPA (by omega) heA hj2)]
    have hnf := live_nfp (L := p.L) (a := e.1 + BitVec.ofNat 64 j) (hlive (hc.eb b).mi)
      ⟨e, blk_mem he, (old_at (hlive (hc.eb b).mi) (blk_mem he) hj1).2⟩ (hc.eb b).st (hc.eb b).oth
    exact ((hE b).mf _ hnf).2.2
  · refine stBn c hT 0xbf80 .LE 0x70#64 0x100cf84#64 rfl (by rw [hcond]; simp [hle]) (fun T hT => ?_)
    exact Hmove (fun b => rE (s b) B) T w dom _ hE hmi hl hT
      (kd 19#5 (by simp [kD])).1 (kd 21#5 (by simp [kD])).1 (kd 23#5 (by simp [kD])).1
      (by rw [(kd 19#5 (by simp [kD])).2]; simp [vD, vB, vA, vC])
      (by rw [(kd 21#5 (by simp [kD])).2]; simp [vD, vB, vA, vC])
      (by rw [(kd 23#5 (by simp [kD])).2, ← hend]; simp [vD])

end Q812Re.V4

end
end

section
section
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

/-- The arguments `x0`–`x5` and number `x8` of two states agree. -/
def ArgEq (s₁ s₂ : State) : Prop :=
  ∀ i : BitVec 5, (i.toNat ≤ 5 ∨ i.toNat = 8) → s₁.regs.read i = s₂.regs.read i

/-- The effects of a register-only system call `nr` returning normally: one `svcObs`. -/
def svcArgs (s s' : State) (nr : BitVec 64) : List (BitVec 64) :=
  let a0 := s.regs.read 0
  let a1 := s.regs.read 1
  let a2 := s.regs.read 2
  let a3 := s.regs.read 3
  let a4 := s.regs.read 4
  let a5 := s.regs.read 5
  let ret := s'.regs.read 0
  if nr = 214#64 then [a0, ret]
  else if nr = 215#64 then [a0, a1, ret]
  else if nr = 216#64 then [a0, a1, a2, a3, a4, ret]
  else if nr = 222#64 then [a0, a1, a2, a3, a4, a5, ret]
  else [a0, a1, a2, ret]

/-- The register-only allocator system calls: `brk`, `munmap`, `mremap`, `mmap`, `madvise`. -/
def RegOnly (nr : BitVec 64) : Prop :=
  nr = 214#64 ∨ nr = 215#64 ∨ nr = 216#64 ∨ nr = 222#64 ∨ nr = 233#64

theorem eff_regOnly (s s' : State) (nr : BitVec 64) (hnr : s.regs.read 8 = nr) (ho : RegOnly nr)
    (hst : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs nr (svcArgs s s' nr)] := by
  have r8 : s.readReg64 Reg.x8 = nr := by rw [← hnr]; rfl
  unfold linuxSvcEffects svcArgs
  rw [r8, hst]
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> rfl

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

@[simp] theorem wrap_regs (s r : State) : (wrapSvcState s r).regs = r.regs := rfl
@[simp] theorem wrap_status (s r : State) : (wrapSvcState s r).status = r.status := rfl
@[simp] theorem wrap_pc (s r : State) : (wrapSvcState s r).pc = r.pc := rfl
@[simp] theorem wrap_sp (s r : State) : (wrapSvcState s r).sp = r.sp := rfl
@[simp] theorem wrap_pstate (s r : State) : (wrapSvcState s r).pstate = r.pstate := rfl
@[simp] theorem wrap_vregs (s r : State) : (wrapSvcState s r).vregs = r.vregs := rfl
@[simp] theorem wrap_dit (s r : State) : (wrapSvcState s r).dit = r.dit := rfl
@[simp] theorem wrap_tp (s r : State) : (wrapSvcState s r).tpidrEl0 = s.tpidrEl0 := rfl
@[simp] theorem wrap_os (s r : State) : (wrapSvcState s r).os = r.os := rfl

theorem wrap_cells (s r : State) (a : BitVec 64) :
    (wrapSvcState s r).mem.cells a = if (s.mem.perm a).frozen then s.mem.cells a else r.mem.cells a :=
  rfl

/-! ## One `svc #0` in both runs -/

/-- One `svc #0`, the same in both runs, with the kernel's results and the same clean effects. -/
theorem stSvc {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (eff : List Effect)
    (hdec : decode (Q772.word o) = some (.system false 0#16)) (hg : Q772.Good S)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s b).sp.toNat)
    (he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) = eff)
    (hc : Arm64Ct.Clean eff)
    (h : TR k s (fun b => wrapSvcState (S b) (k (S b))) Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ pcv.toNat ∧ ¬ InMain pcv := by unfold InMain; decide) :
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
    simp only [instEffects_svc, he b, hpc b]
  rw [← e]
  exact .step (Q812C.nns (hg b).2.1 (hpc b) (hra b) hpv.1 (hsp b) hpv.2) hstep (hr b)

/-- One register-only system call `nr` (`brk`, `munmap`, `mremap`, `mmap`, `madvise`) in both
runs, with the same arguments, the kernel returning normally in both with the same `x0`. -/
theorem stSvcRet {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (nr : BitVec 64) (hnro : RegOnly nr)
    (hdec : decode (Q772.word o) = some (.system false 0#16)) (hg : Q772.Good S)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s b).sp.toNat)
    (hnr : ∀ b, (S b).regs.read 8 = nr) (harg : ArgEq (S false) (S true))
    (hret : (k (S false)).regs.read 0 = (k (S true)).regs.read 0)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : TR k s (fun b => wrapSvcState (S b) (k (S b))) Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ pcv.toNat ∧ ¬ InMain pcv := by unfold InMain; decide) :
    TR k s S Q := by
  have he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) =
      [.svcObs nr (svcArgs (S false) (wrapSvcState (S false) (k (S false))) nr)] := by
    intro b
    rw [eff_regOnly _ _ nr (hnr b) hnro (by rw [wrap_status]; exact hrun b)]
    cases b
    · rfl
    · exact congrArg (fun l => [Effect.svcObs nr l])
        (svcArgs_eq (s₁' := wrapSvcState (S false) (k (S false)))
          (s₂' := wrapSvcState (S true) (k (S true))) nr harg hret).symm
  exact stSvc pcv o _ hdec hg hpc hra hsp he (clean_svcObs _ _) h ha ho h4 hpv

/-- A placing call (`mmap`, `mremap`) in both runs under a deterministic kernel `KernelOk k`,
the two runs agreeing on the call's `PlacementView`, the kernel returning normally. -/
theorem stPlace {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (hk : KernelOk k) (pcv : BitVec 64) (o : Nat) (nr : BitVec 64)
    (hnro : nr = 216#64 ∨ nr = 222#64)
    (hdec : decode (Q772.word o) = some (.system false 0#16)) (hg : Q772.Good S)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s b).sp.toNat)
    (hnr : ∀ b, (S b).regs.read 8 = nr) (hpv' : PlacementView (S false) (S true))
    (hrun : (k (S false)).status = .Running)
    (h : TR k s (fun b => wrapSvcState (S b) (k (S b))) Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ pcv.toNat ∧ ¬ InMain pcv := by unfold InMain; decide) :
    TR k s S Q := by
  have hat : Arm64Ct.AtPlacementCall (S false) := by
    unfold Arm64Ct.AtPlacementCall
    rw [hnr false]
    rcases hnro with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨hr0, hst⟩ := hk.2 _ _ hat hpv'
  refine stSvcRet pcv o nr ?_ hdec hg hpc hra hsp hnr hpv'.1 hr0 ?_ h ha ho h4 hpv
  · rcases hnro with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · intro b
    cases b
    · exact hrun
    · rw [← hst]; exact hrun

/-! ## `mremap` -/

/-- Under `KernelOk k`, the kernel's result at an `mremap` call (`x8 = 216`) is a transition of
`execMremapRel`. -/
theorem k_mremap {k : State → State} (hk : KernelOk k) (s : State) (h8 : s.regs.read 8 = 216#64) :
    execMremapRel s (k s) := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 216#64 from h8, show Syscall.standardTable.find? (·.1 == 216#64) =
    some (216#64, execMremapRel) from rfl] at hs
  exact hs

/-- A normal return of `mremap`: new memory `m` and budget `n`, `x0 := x`, pc + 4. -/
def MremapRet (s s' : State) : Prop :=
  ∃ (m : Memory) (n : Nat) (x : BitVec 64),
    s' = (((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC

theorem mret_adv (s : State) (x : BitVec 64) : MremapRet s ((s.writeReg64 Reg.x0 x).advancePC) :=
  ⟨s.mem, s.physMemAvail, x, rfl⟩

theorem mret_full (s : State) (m : Memory) (n : Nat) (x : BitVec 64) :
    MremapRet s ((((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, n, x, rfl⟩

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

/-- Every outcome of `mremap` in which the process keeps running is a normal return. -/
theorem mremap_ret {s s' : State} (h : execMremapRel s s') (hr : s'.status = .Running) :
    MremapRet s s' := by
  unfold execMremapRel at h
  simp only at h
  repeat' (first
    | (refine Or.elim (ite_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim (ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim h (fun h => ?_) (fun h => ?_))
    | (refine Exists.elim h (fun _ h => ?_))
    | (refine And.elim (fun _ h => ?_) h)
    | (subst h
       first
        | exact mret_adv _ _
        | exact mret_full _ _ _ _
        | exact absurd (status_setStatus _ _ hr) (by intro h; cases h)))

/-! ## Normal returns -/

/-- `t` is a normal return of a system call at `s`: pc + 4, the status kept, only `x0` of the
general registers written, `sp`, flags, vector registers, `DIT`, thread pointer, `FPSR` and the
store-exclusive schedule kept. -/
structure SvcRet (s t : State) : Prop where
  pc : t.pc = s.pc + 4#64
  status : t.status = s.status
  regs : ∀ i : BitVec 5, i ≠ 0#5 → t.regs.read i = s.regs.read i
  sp : t.sp = s.sp
  pstate : t.pstate = s.pstate
  vregs : t.vregs = s.vregs
  dit : t.dit = s.dit
  tp : t.tpidrEl0 = s.tpidrEl0
  fpsr : t.fpsr = s.fpsr
  excl : t.exclFails = s.exclFails

theorem svcRet_of_mremapRet {s r : State} (h : MremapRet s r) : SvcRet s (wrapSvcState s r) := by
  obtain ⟨m, n, x, rfl⟩ := h
  refine ⟨rfl, rfl, fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show (s.regs.write 0#5 x).read i = s.regs.read i
  rw [Q812C.rd_wr, if_neg hi]

/-- The `svc #0` of the `mremap` wrapper (`0x100d244`, `x8 = 216` set at `0x100d240`), in both
runs under a deterministic kernel `KernelOk k` with the two runs agreeing on the call's
`PlacementView`, the kernel's `mremap` returning normally in the first run (hence in both): the
next states are the kernel's results, normal returns of `execMremapRel` (at `0x100d248`, only
`x0`, memory and the budget changed), with the same `x0`. -/
theorem stMremap {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (hk : KernelOk k) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = 0x100d244#64)
    (hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s b).sp.toNat)
    (hnr : ∀ b, (S b).regs.read 8 = 216#64) (hpv' : PlacementView (S false) (S true))
    (hrun : (k (S false)).status = .Running)
    (h : ∀ T : Bool → State, (∀ b, T b = wrapSvcState (S b) (k (S b))) →
      (∀ b, MremapRet (S b) (k (S b))) → (∀ b, SvcRet (S b) (T b)) →
      (∀ b, (T b).pc = 0x100d248#64) → (T false).regs.read 0 = (T true).regs.read 0 →
      TR k s T Q) :
    TR k s S Q := by
  have hat : Arm64Ct.AtPlacementCall (S false) := Or.inr (hnr false)
  obtain ⟨hr0, hst⟩ := hk.2 _ _ hat hpv'
  have hrun' : ∀ b, (k (S b)).status = .Running := by
    intro b; cases b
    · exact hrun
    · rw [← hst]; exact hrun
  have hm : ∀ b, MremapRet (S b) (k (S b)) := fun b =>
    mremap_ret (k_mremap hk (S b) (hnr b)) (hrun' b)
  refine stPlace hk 0x100d244#64 0xc244 216#64 (Or.inl rfl) rfl hg hpc hra hsp hnr hpv' hrun
    (h _ (fun _ => rfl) hm (fun b => svcRet_of_mremapRet (hm b)) (fun b => ?_) hr0)
  rw [(svcRet_of_mremapRet (hm b)).pc, hpc b]
  rfl

end Q812Sv

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: tools for the `mremap` path

One instruction below the realloc frame (`cst2`, for the `mremap` wrapper, `__syscall_ret` and
`__errno_location`, whose pcs lie below `0x100b238`: these steps run with the stack pointer below
the call's entry stack pointer); the outcomes of a MAYMOVE `mremap` of a plain anonymous
read-write mapping (`mremap_out`); and the observables of `Mem.remapRw`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R4S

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


theorem allPerm_of {m : Memory} {p : Option Perm → Bool} :
    ∀ {n : Nat} {a : BitVec 64}, (∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = true) →
      m.allPerm p a n = true
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold Mem.allPerm
    rw [show p (m.perm a) = true by simpa using h 0 (by omega), Bool.true_and]
    refine allPerm_of (fun i hi => ?_)
    have := h (i + 1) (by omega)
    rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem allAnon_of {m : Memory} :
    ∀ {n : Nat} {a : BitVec 64}, (∀ i < n, m.isAnon (a + BitVec.ofNat 64 i) = true) →
      m.allAnon a n = true
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold Mem.allAnon
    rw [show m.isAnon a = true by simpa using h 0 (by omega), Bool.true_and]
    refine allAnon_of (fun i hi => ?_)
    have := h (i + 1) (by omega)
    rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem canMap_false {m : Memory} {a : BitVec 64} {n : Nat} (hn : 0 < n) (h : (m.perm a).isSome) :
    m.canMap a n = false := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold Mem.canMap Mem.allPerm
  simp [h]

theorem untag_lt {a : BitVec 64} (h : a.toNat < 2 ^ 48) : untaggedAddr a = a := by
  unfold untaggedAddr
  have h55 : a.getLsbD 55 = false := by
    rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (by omega)
  rw [h55]
  simp only [Bool.false_eq_true, if_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

/-- The outcomes of a MAYMOVE `mremap` whose old range is a plain anonymous read-write mapping and
whose new size fits the budget: an error return (`-ENOMEM`, `-EFAULT`) with nothing else changed,
or the move to a valid new base. -/
theorem mremap_out {s s' : State} (h : execMremapRel s s') {G L N : BitVec 64}
    (h0 : s.regs.read 0 = G) (h1 : s.regs.read 1 = L) (h2 : s.regs.read 2 = N)
    (h3 : s.regs.read 3 = 1#64)
    (hG : G.toNat % 4096 = 0) (hGt : G.toNat + L.toNat ≤ 2 ^ 48)
    (hN0 : 0 < N.toNat) (hNl : N.toNat ≤ 2 ^ 48) (hNa : N.toNat % 4096 = 0)
    (hL0 : 0 < L.toNat) (hLa : L.toNat % 4096 = 0)
    (hrw : ∀ i < L.toNat, s.mem.perm (G + BitVec.ofNat 64 i) = some .rw)
    (han : ∀ i < L.toNat, s.mem.isAnon (G + BitVec.ofNat 64 i) = true)
    (hph : N.toNat ≤ s.physMemAvail + L.toNat) :
    s' = (s.writeReg64 .x0 (-ENOMEM)).advancePC ∨ s' = (s.writeReg64 .x0 EFAULT_RET).advancePC ∨
    ∃ nb, ValidMmapAddr (s.mem.unmapNonFrozen G L.toNat) nb N.toNat ∧
      s' = (((s.setMem (s.mem.remapRw G L.toNat nb N.toNat)).setPhysMemAvail
        (s.physMemAvail + L.toNat - N.toNat)).writeReg64 .x0 nb).advancePC := by
  have r0 : s.readReg64 Reg.x0 = G := h0
  have r1 : s.readReg64 Reg.x1 = L := h1
  have r2 : s.readReg64 Reg.x2 = N := h2
  have r3 : s.readReg64 Reg.x3 = 1#64 := h3
  have hut : untaggedAddr G = G := untag_lt (by omega)
  have pa : ∀ x, x % 4096 = 0 → pageAlignUp x = x := fun x hx => by
    unfold pageAlignUp PAGE_SIZE; omega
  have aP : s.mem.allPerm (fun p => !p.frozen) G L.toNat = true :=
    allPerm_of (fun i hi => by rw [hrw i hi]; rfl)
  have aR : s.mem.allPerm (· == some Perm.rw) G L.toNat = true :=
    allPerm_of (fun i hi => by rw [hrw i hi]; rfl)
  have aA : s.mem.allAnon G L.toNat = true := allAnon_of han
  have cM : s.mem.canMap G L.toNat = false :=
    canMap_false hL0 (by have := hrw 0 hL0; simp at this; rw [this]; rfl)
  unfold execMremapRel at h
  simp only [r0, r1, r2, r3, hut, pa _ hLa, pa _ hNa, aP, aR, aA, cM] at h
  simp [MREMAP_MAYMOVE, PAGE_SIZE, hG, hN0, hNl, hL0, hph, USER_VA_LIMIT, hGt] at h
  have n0 : N.toNat ≠ 0 := by omega
  have l0 : L.toNat ≠ 0 := by omega
  have l1 : L.toNat ≤ 18446744073709547520 := by omega
  simp only [n0, l0, l1, if_false, false_or, decide_true, Bool.true_eq_false] at h
  rcases h with h | h | h | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h


/-! ## `remapRw`'s observables -/

section remap

variable (m : Memory) (G : BitVec 64) (L : Nat) (nb : BitVec 64) (N : Nat)

/-- In the new range, outside the frozen bytes. -/
theorem remap_cells_new {a : BitVec 64} (hf : (m.perm a).frozen = false) (hn : (a - nb).toNat < N) :
    (m.remapRw G L nb N).cells a =
      some (some (Perm.rw, if (a - nb).toNat < L then
          ({ lazyFree := m.isLazyFree (G + BitVec.ofNat 64 (a - nb).toNat),
             anon := m.isAnon (G + BitVec.ofNat 64 (a - nb).toNat) } : LinuxVmMeta) else {}),
        if (a - nb).toNat < L then m.read8 (G + BitVec.ofNat 64 (a - nb).toNat) else 0#8) := by
  unfold Mem.remapRw
  simp only [hf, hn, Bool.false_eq_true, if_false, if_true]

theorem remap_cells_old {a : BitVec 64} (hf : (m.perm a).frozen = false) (hn : ¬ (a - nb).toNat < N)
    (ho : (a - G).toNat < L) : (m.remapRw G L nb N).cells a = none := by
  unfold Mem.remapRw
  simp only [hf, hn, ho, Bool.false_eq_true, if_false, if_true]

theorem remap_cells_out {a : BitVec 64} (hn : ¬ (a - nb).toNat < N) (ho : ¬ (a - G).toNat < L) :
    (m.remapRw G L nb N).cells a = m.cells a := by
  unfold Mem.remapRw
  simp only [hn, ho, if_false]
  split <;> rfl

theorem remap_cells_frozen {a : BitVec 64} (hf : (m.perm a).frozen = true) :
    (m.remapRw G L nb N).cells a = m.cells a := by
  unfold Mem.remapRw
  simp only [hf, if_true]

end remap

theorem isLazyFree_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  unfold Mem.isLazyFree
  unfold Mem.vmMeta at h
  split <;> split <;> simp_all

/-- `remapRw` over memories with the same permissions and VM metadata, whose bytes agree outside
`X`, a set off the old range: the results have the same permissions and VM metadata, and the same
bytes outside `X`. -/
theorem remap_congr {m m' : Memory} {G : BitVec 64} {L : Nat} {nb : BitVec 64} {N : Nat}
    {X : BitVec 64 → Prop} (hp : ∀ a, m'.perm a = m.perm a) (hv : ∀ a, m'.vmMeta a = m.vmMeta a)
    (hr : ∀ a, ¬ X a → m'.read8 a = m.read8 a) (hX : ∀ a, X a → ¬ (a - G).toNat < L) :
    Q772.Wrote X (m.remapRw G L nb N) (m'.remapRw G L nb N) := by
  have hsrc : ∀ a, (a - nb).toNat < L → ¬ X (G + BitVec.ofNat 64 (a - nb).toNat) := by
    intro a ha hx
    apply hX _ hx
    rw [show G + BitVec.ofNat 64 (a - nb).toNat - G = BitVec.ofNat 64 (a - nb).toNat by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]]
    simp only [BitVec.toNat_ofNat]
    have := (a - nb).isLt
    rw [Nat.mod_eq_of_lt this]; exact ha
  have obs : ∀ a, (m'.remapRw G L nb N).cells a = (m.remapRw G L nb N).cells a ∨
      ((m'.remapRw G L nb N).cells a = m'.cells a ∧ (m.remapRw G L nb N).cells a = m.cells a) := by
    intro a
    by_cases hf : (m.perm a).frozen = true
    · exact Or.inr ⟨remap_cells_frozen _ _ _ _ _ (by rw [hp]; exact hf),
        remap_cells_frozen _ _ _ _ _ hf⟩
    have hf' : (m.perm a).frozen = false := by simpa using hf
    have hf'' : (m'.perm a).frozen = false := by rw [hp]; exact hf'
    by_cases hn : (a - nb).toNat < N
    · left
      rw [remap_cells_new _ _ _ _ _ hf'' hn, remap_cells_new _ _ _ _ _ hf' hn]
      by_cases hl : (a - nb).toNat < L
      · have hs := hsrc a hl
        simp only [hl, if_true, Q812X3.isAnon_congr (hv _), isLazyFree_congr (hv _), hr _ hs]
      · simp only [hl, if_false]
    by_cases ho : (a - G).toNat < L
    · left
      rw [remap_cells_old _ _ _ _ _ hf'' hn ho, remap_cells_old _ _ _ _ _ hf' hn ho]
    · exact Or.inr ⟨remap_cells_out _ _ _ _ _ hn ho, remap_cells_out _ _ _ _ _ hn ho⟩
  refine ⟨fun a => ?_, fun a => ?_, fun a ha => ?_⟩
  · have h0 := hp a
    unfold Mem.perm at h0 ⊢
    rcases obs a with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2]; exact h0
  · have h0 := hv a
    unfold Mem.vmMeta at h0 ⊢
    rcases obs a with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2]; exact h0
  · have h0 := hr a ha
    unfold Mem.read8 at h0 ⊢
    rcases obs a with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2]; exact h0

/-! ## Instructions of the wrapper, `__syscall_ret` and `__errno_location` -/


theorem x_orr19 (u : State) (h3 : u.regs.read 3#5 = 1#64) :
    execInstPure (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0) u
      = { u with regs := u.regs.write 19 1#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, shift32, h3]

theorem x_orrImm3 (u : State) :
    execInstPure (.logicalImm .W64 .ORR (.gpr 3#5) .xzr 0x7ffffffffffffffe#64) u
      = { u with regs := u.regs.write 3 0x7ffffffffffffffe#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem x_bcT (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = true) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, h, CpuState.setPC]

theorem x_bcN (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = false) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, h, CpuState.advancePC]

theorem x_tbnzN (u : State) (h : (u.regs.read 19#5).getLsbD 1 = false) (off : BitVec 64) :
    execInstPure (.tbz .W32 true (.gpr 19#5) 1 off) u = { u with pc := u.pc + 4#64 } := by
  have h' : ((u.regs.read 19#5).getLsbD 1 == true) = false := by rw [h]; rfl
  simp only [execInstPure, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
    Bool.false_eq_true, if_false, h']
  rfl

theorem x_sxtw3 (u : State) (h : u.regs.read 19#5 = 1#64) :
    execInstPure (.bitfield .W64 .SBFM (.gpr 3#5) (.gpr 19#5) 0 31) u
      = { u with regs := u.regs.write 3 1#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execBitfield, CpuState.readReg, CpuState.readReg64, h,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  congr 1

theorem x_cmn4096 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 4096#64 false).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]


theorem x_cmn1 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 false) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 1#64 false).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]


theorem x_ldr19 (u : State) (hal : u.spAligned = true) (hr : Q772.RwN u.mem (u.sp + 16#64) 8) :
    execInstPure (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64)) u
      = { u with regs := u.regs.write 19 (u.mem.read64 (u.sp + 16#64)), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp 16#64) = (u.sp + 16#64, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hal, e,
    MemWidth.bytes, Q772.canRead_rw hr, Mem.readSized, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC]


theorem x_mrs (u : State) :
    execInstPure (.sysReg true 24194#15 (.gpr 0#5)) u
      = { u with regs := u.regs.write 0 u.tpidrEl0, pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.advancePC]
  

theorem x_sub164 (u : State) :
    execInstPure (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 164#12 false) u
      = { u with regs := u.regs.write 0 (u.regs.read 0 - 164#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  congr 1
  exact Q812Re.awc64_res _ 164#64

theorem x_negw19 (u : State) :
    execInstPure (.addSubShift .W32 .SUB (.gpr 19#5) .xzr (.gpr 19#5) .LSL 0) u
      = { u with regs := u.regs.write 19 (BitVec.setWidth 64 (-BitVec.setWidth 32 (u.regs.read 19#5))), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift32, CpuState.readReg,
    CpuState.readReg32, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [Q812Re.awc32_res, BitVec.zero_sub]


theorem x_movn0 (u : State) :
    execInstPure (.moveWide .W64 .MOVN (.gpr 0#5) 0#16 0) u
      = { u with regs := u.regs.write 0 0xffffffffffffffff#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem x_strw (u : State) (hw : Q772.RwN u.mem (u.regs.read 1#5) 4) :
    execInstPure (.str .W32 (.gpr 19#5) (.Offset (.gpr 1#5) 0#64)) u
      = { u with mem := u.mem.write32 (u.regs.read 1#5) (BitVec.setWidth 32 (u.regs.read 19#5)), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset (.gpr 1#5) 0#64) = (u.regs.read 1, none) := by
    simp [evalAddrMode, CpuState.readReg64]
  simp [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, e,
    MemWidth.bytes, Q772.canWrite_rw hw, Mem.writeSized, CpuState.setMem, CpuState.advancePC,
    CpuState.readReg64]



theorem e_mrs (u u' : State) (h : u'.regs.read 0#5 = tpAddr) :
    instEffects u u' (.sysReg true 24194#15 (.gpr 0#5)) = [.nonDit [tpAddr]] := by
  simp [instEffects, isDitCovered, instEffectsBase, nonDitDataVals, CpuState.readReg64, h]

theorem e_ldr19 (u u' : State) (hd : u.dit = true) (hal : u.spAligned = true)
    (hr : Q772.RwN u.mem (u.sp + 16#64) 8) :
    instEffects u u' (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64)) = [.memRead (u.sp + 16#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp 16#64)).1 = u.sp + 16#64 := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp [instEffects, hd, isDitCovered, instEffectsBase, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, hal, e, MemWidth.bytes, Q772.canRead_rw hr]

theorem e_strw (u u' : State) (hd : u.dit = true) (hw : Q772.RwN u.mem (u.regs.read 1#5) 4) :
    instEffects u u' (.str .W32 (.gpr 19#5) (.Offset (.gpr 1#5) 0#64)) = [.memWrite (u.regs.read 1#5) 4] := by
  have e : (evalAddrMode u (.Offset (.gpr 1#5) 0#64)).1 = u.regs.read 1#5 := by
    simp [evalAddrMode, CpuState.readReg64]
  simp [instEffects, hd, isDitCovered, instEffectsBase, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, e, MemWidth.bytes, Q772.canWrite_rw hw]

/-! ## Memory helpers -/


theorem allPerm_at {m : Memory} {p : Option Perm → Bool} :
    ∀ {n : Nat} {a : BitVec 64}, m.allPerm p a n = true →
      ∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = true
  | 0, _, _, i, hi => absurd hi (by omega)
  | n + 1, a, h, i, hi => by
    unfold Mem.allPerm at h
    rw [Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := allPerm_at h.2 i (by omega)
      rwa [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem canMap_none {m : Memory} {nb a : BitVec 64} {N : Nat} (h : m.canMap nb N = true)
    (ha : (a - nb).toNat < N) : m.perm a = none := by
  have := allPerm_at h _ ha
  rw [show nb + BitVec.ofNat 64 (a - nb).toNat = a by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at this
  simpa using this

theorem unmapNF_cells {m : Memory} {G a : BitVec 64} {L : Nat} (ho : ¬ (a - G).toNat < L) :
    (m.unmapNonFrozen G L).cells a = m.cells a := by
  unfold Mem.unmapNonFrozen
  dsimp only
  rw [if_neg (by rw [Bool.and_eq_true, decide_eq_true_iff]; exact fun h => ho h.1)]

/-- A mapped byte off the old range is off the new range of a valid move. -/
theorem remap_keep {m : Memory} {G nb a : BitVec 64} {L N : Nat}
    (hv : ValidMmapAddr (m.unmapNonFrozen G L) nb N) (hm : (m.perm a).isSome)
    (ho : ¬ (a - G).toNat < L) : (m.remapRw G L nb N).cells a = m.cells a := by
  have hn : ¬ (a - nb).toNat < N := by
    intro hn
    have := canMap_none hv.2.2.2.2.2 hn
    unfold Mem.perm at this hm
    rw [unmapNF_cells ho] at this
    rw [this] at hm
    exact absurd hm (by decide)
  exact remap_cells_out _ _ _ _ _ hn ho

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

theorem wrap_mem_self {S r : State} (h : r.mem = S.mem) : (wrapSvcState S r).mem = S.mem := by
  show Mem.mk _ = S.mem
  cases hS : S.mem with
  | mk c =>
    congr 1
    funext a
    rw [h, hS]
    split <;> rfl

theorem wrap_mem_remap {S r : State} {G nb : BitVec 64} {L N : Nat}
    (h : r.mem = S.mem.remapRw G L nb N) : (wrapSvcState S r).mem = S.mem.remapRw G L nb N := by
  show Mem.mk _ = _
  rw [h]
  unfold Mem.remapRw
  congr 1
  funext a
  split <;> simp_all

theorem wrote_w8c {A : BitVec 64 → Prop} {m m' : Memory} (h : Q772.Wrote A m m') (a : BitVec 64)
    (v : BitVec 8) : Q772.Wrote A (m.write8 a v) (m'.write8 a v) := by
  have hp := h.perm a
  have hv := h.vm a
  have key : ∀ x, x = a → (m'.write8 a v).perm x = (m.write8 a v).perm x ∧
      (m'.write8 a v).vmMeta x = (m.write8 a v).vmMeta x := by
    rintro x rfl
    simp only [Mem.perm, Mem.vmMeta, Mem.write8, if_true] at hp hv ⊢
    rcases hm : m.cells x with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> rcases hm' : m'.cells x with _ | ⟨_ | ⟨p', w'⟩, b'⟩ <;>
      simp only [hm, hm', reduceCtorEq, Option.some.injEq] at hp hv ⊢
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨trivial, trivial⟩
      | (subst hp; subst hv; exact ⟨rfl, rfl⟩)
      | (cases hp)
      | (cases hv)
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · by_cases e : x = a
    · exact (key x e).1
    · rw [Q772.perm_write8, Q772.perm_write8]; exact h.perm x
  · by_cases e : x = a
    · exact (key x e).2
    · rw [Q772.vmMeta_write8_ne _ _ _ _ e, Q772.vmMeta_write8_ne _ _ _ _ e]; exact h.vm x
  · rw [Q772.read8_write8, Q772.read8_write8]
    split
    · rfl
    · exact h.rd x hx

theorem wrote_w32c {A : BitVec 64 → Prop} {m m' : Memory} (h : Q772.Wrote A m m') (a : BitVec 64)
    (v : BitVec 32) : Q772.Wrote A (m.write32 a v) (m'.write32 a v) := by
  unfold Mem.write32
  exact wrote_w8c (wrote_w8c (wrote_w8c (wrote_w8c h _ _) _ _) _ _) _ _


/-! ## More instruction forms -/

theorem x_mz (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d (imm.zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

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

end Q812R4S

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the `mremap` wrapper (`0x100d214`)

The wrapper `__mremap` (`__vm_wait` skipped: `MREMAP_FIXED` is not set), its `svc` (the kernel
`k`, `KernelOk`), `__syscall_ret` (`0x100b1fc`) with `__errno_location` (`0x100b0f0`) on an error
return, back to `0x100d104` in both runs: the run's registers `x19`–`x30` and stack pointer
restored, `x0` the result (`-1` after an error, the new base after a move), memory the kernel's
with the 0x90 stack bytes below the entry's stack pointer and, after an error, `errno` written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R4S

open Q812C (TR rd_wr)

/-! ## `__syscall_ret`'s and the wrapper's epilogue (`0x100b214`–`0x100d254`) -/

section tail

variable (t : State)

def t1 : State := { t with regs := t.regs.write 19 (t.mem.read64 (t.sp + 16#64)), pc := 0x100b218#64 }
def t2 : State := { t with
  regs := ((t1 t).regs.write 29 (t.mem.read64 t.sp)).write 30 (0x100d24c#64),
  sp := t.sp + 0x20#64, pc := 0x100b21c#64 }
def t3 : State := { t2 t with pc := 0x100d24c#64 }
def t4 : State := { t2 t with
  regs := (t2 t).regs.write 19 (t.mem.read64 (t.sp + 0x20#64 + 16#64)),
  pc := 0x100d250#64 }
def t5 : State := { t2 t with
  regs := ((t4 t).regs.write 29 (t.mem.read64 (t.sp + 0x20#64))).write 30 (0x100d104#64),
  sp := t.sp + 0x20#64 + 0x70#64, pc := 0x100d254#64 }
def t6 : State := { t5 t with pc := 0x100d104#64 }

end tail

theorem al_add (x : BitVec 64) (c : Nat) (h : x.toNat % 16 = 0) (hc : c % 16 = 0) :
    (x + BitVec.ofNat 64 c).toNat % 16 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem wtail {k : State → State} {s t : Bool → State} {Q : (Bool → State) → Prop}
    (hg : Q772.Good t) (hpc : ∀ b, (t b).pc = 0x100b214#64) {X : BitVec 64} (hX : ∀ b, (t b).sp = X)
    (hal : X.toNat % 16 = 0)
    (hs1 : ∀ b, X.toNat < (s b).sp.toNat) (hs2 : ∀ b, (X + 0x20#64).toNat < (s b).sp.toNat)
    (hs3 : ∀ b, (X + 0x20#64 + 0x70#64).toNat < (s b).sp.toNat)
    (r16 : ∀ b, Q772.RwN (t b).mem (X + 16#64) 8) (r0 : ∀ b, Q772.RwN (t b).mem X 8)
    (r8 : ∀ b, Q772.RwN (t b).mem (X + 8#64) 8)
    (r36 : ∀ b, Q772.RwN (t b).mem (X + 0x20#64 + 16#64) 8)
    (r32 : ∀ b, Q772.RwN (t b).mem (X + 0x20#64) 8)
    (r40 : ∀ b, Q772.RwN (t b).mem (X + 0x20#64 + 8#64) 8)
    (v8 : ∀ b, (t b).mem.read64 (X + 8#64) = 0x100d24c#64)
    (v40 : ∀ b, (t b).mem.read64 (X + 0x20#64 + 8#64) = 0x100d104#64)
    (h : TR k s (fun b => t6 (t b)) Q) :
    TR k s t Q := by
  have hal0 : ∀ b, (t b).spAligned = true := fun b => Q812W2.spAl _ (by rw [hX b]; exact hal)
  have hal2 : ∀ b, (t2 (t b)).spAligned = true := fun b => Q812W2.spAl _ (by
    show ((t b).sp + 0x20#64).toNat % 16 = 0
    rw [hX b]; exact al_add X 0x20 hal (by decide))
  have hdit : ∀ b, (t b).dit = true := fun b => (hg b).2.2
  refine cst2 0x100b214#64 0xa214 (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64))
    [.memRead (X + 16#64) 8] (fun b => t1 (t b)) rfl hg hpc (fun b => by rw [hX b]; exact hs1 b)
    (fun b => by rw [x_ldr19 _ (hal0 b) (by rw [hX b]; exact r16 b), hpc b]; rfl)
    (fun b => by rw [e_ldr19 _ _ (hdit b) (hal0 b) (by rw [hX b]; exact r16 b), hX b])
    (Q772.clean_read _ _) ?_
  refine cst2 0x100b218#64 0xa218 (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64))
    [.memRead X 8, .memRead (X + 8#64) 8] (fun b => t2 (t b)) rfl (fun b => hg b) (fun _ => rfl)
    (fun b => by show (t b).sp.toNat < _; rw [hX b]; exact hs1 b)
    (fun b => by
      rw [Q812W2.x_ldpPost' (t1 (t b)) 0x20#64 ((t b).mem.read64 (t b).sp) 0x100d24c#64 (hal0 b)
        (by show Q772.RwN (t b).mem (t b).sp 8; rw [hX b]; exact r0 b)
        (by show Q772.RwN (t b).mem ((t b).sp + 8#64) 8; rw [hX b]; exact r8 b) rfl
        (by show (t b).mem.read64 ((t b).sp + 8#64) = _; rw [hX b]; exact v8 b)]
      rfl)
    (fun b => by
      rw [Q812W2.e_ldpPost (t1 (t b)) _ 0x20#64 (hdit b) (hal0 b)
        (by show Q772.RwN (t b).mem (t b).sp 8; rw [hX b]; exact r0 b)
        (by show Q772.RwN (t b).mem ((t b).sp + 8#64) 8; rw [hX b]; exact r8 b)]
      show [Effect.memRead (t b).sp 8, Effect.memRead ((t b).sp + 8#64) 8] = _
      rw [hX b])
    (Q772.clean_read2 _ _ _ _) ?_
  refine cst2 0x100b21c#64 0xa21c (.ret (.gpr 30#5)) [] (fun b => t3 (t b)) rfl (fun b => hg b)
    (fun _ => rfl) (fun b => by show ((t b).sp + 0x20#64).toNat < _; rw [hX b]; exact hs2 b)
    (fun b => by rw [Q812Re.x_ret]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  refine cst2 0x100d24c#64 0xc24c (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64))
    [.memRead (X + 0x20#64 + 16#64) 8] (fun b => t4 (t b)) rfl (fun b => hg b) (fun _ => rfl)
    (fun b => by show ((t b).sp + 0x20#64).toNat < _; rw [hX b]; exact hs2 b)
    (fun b => by
      rw [x_ldr19 (t3 (t b)) (hal2 b) (by show Q772.RwN (t b).mem ((t b).sp + 0x20#64 + 16#64) 8; rw [hX b]; exact r36 b)]
      rfl)
    (fun b => by
      rw [e_ldr19 (t3 (t b)) _ (hdit b) (hal2 b) (by show Q772.RwN (t b).mem ((t b).sp + 0x20#64 + 16#64) 8; rw [hX b]; exact r36 b)]
      show [Effect.memRead ((t b).sp + 0x20#64 + 16#64) 8] = _
      rw [hX b])
    (Q772.clean_read _ _) ?_
  refine cst2 0x100d250#64 0xc250 (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x70#64))
    [.memRead (X + 0x20#64) 8, .memRead (X + 0x20#64 + 8#64) 8] (fun b => t5 (t b)) rfl
    (fun b => hg b) (fun _ => rfl)
    (fun b => by show ((t b).sp + 0x20#64).toNat < _; rw [hX b]; exact hs2 b)
    (fun b => by
      rw [Q812W2.x_ldpPost' (t4 (t b)) 0x70#64 ((t b).mem.read64 ((t b).sp + 0x20#64)) 0x100d104#64
        (hal2 b)
        (by show Q772.RwN (t b).mem ((t b).sp + 0x20#64) 8; rw [hX b]; exact r32 b)
        (by show Q772.RwN (t b).mem ((t b).sp + 0x20#64 + 8#64) 8; rw [hX b]; exact r40 b) rfl
        (by show (t b).mem.read64 ((t b).sp + 0x20#64 + 8#64) = _; rw [hX b]; exact v40 b)]
      rfl)
    (fun b => by
      rw [Q812W2.e_ldpPost (t4 (t b)) _ 0x70#64 (hdit b) (hal2 b)
        (by show Q772.RwN (t b).mem ((t b).sp + 0x20#64) 8; rw [hX b]; exact r32 b)
        (by show Q772.RwN (t b).mem ((t b).sp + 0x20#64 + 8#64) 8; rw [hX b]; exact r40 b)]
      show [Effect.memRead ((t b).sp + 0x20#64) 8, Effect.memRead ((t b).sp + 0x20#64 + 8#64) 8] = _
      rw [hX b])
    (Q772.clean_read2 _ _ _ _) ?_
  refine cst2 0x100d254#64 0xc254 (.ret (.gpr 30#5)) [] (fun b => t6 (t b)) rfl (fun b => hg b)
    (fun _ => rfl) (fun b => by show ((t b).sp + 0x20#64 + 0x70#64).toNat < _; rw [hX b]; exact hs3 b)
    (fun b => by rw [Q812Re.x_ret]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil h

/-! ## The wrapper's prologue (`0x100d214`–`0x100d240`) -/

/-- The wrapper's and `__syscall_ret`'s stack bytes: the 0x90 bytes below `B`. -/
def Stk (B a : BitVec 64) : Prop := B.toNat - 0x90 ≤ a.toNat ∧ a.toNat < B.toNat

theorem stkA {m : Memory} {B : BitVec 64} (hB : 0x90 ≤ B.toNat) (hstk : ∀ a, Stk B a → IsRw m a)
    (x : BitVec 64) (d n : Nat) (hx : x = B - BitVec.ofNat 64 d) (hd : n ≤ d) (hd2 : d ≤ 0x90) :
    Q772.RwN m x n := by
  intro i hi
  apply hstk
  subst hx
  unfold Stk
  have : (B - BitVec.ofNat 64 d + BitVec.ofNat 64 i).toNat = B.toNat - d + i := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := B.isLt
    rw [Nat.mod_eq_of_lt (show d < 2^64 by omega), Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    omega
  rw [this]; omega

theorem stkSet {B : BitVec 64} (hB : 0x90 ≤ B.toNat) (x : BitVec 64) (d n : Nat)
    (hx : x = B - BitVec.ofNat 64 d) (hd : n ≤ d) (hd2 : d ≤ 0x90) : Q772.InSet (Stk B) x n := by
  intro i hi
  subst hx
  unfold Stk
  have : (B - BitVec.ofNat 64 d + BitVec.ofNat 64 i).toNat = B.toNat - d + i := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := B.isLt
    rw [Nat.mod_eq_of_lt (show d < 2^64 by omega), Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    omega
  rw [this]; omega

section pro

variable (S : State) (F : BitVec 64)

def wm1 : Memory := (S.mem.write64 F (S.regs.read 29)).write64 (F + 8#64) (S.regs.read 30)
def wR2 : RegFile := S.regs.write 29 F
def wm2 : Memory := (wm1 S F).write64 (F + 16#64) ((wR2 S F).read 19#5)
def wR4 : RegFile := (wR2 S F).write 19 1#64
def wm3 : Memory := (wm2 S F).write64 (F + 104#64) ((wR4 S F).read 4#5)
def wR6 : RegFile := (wR4 S F).write 3 0x7ffffffffffffffe#64
def wps : PState := (AddWithCarry64 ((wR6 S F).read 2#5) (~~~((wR6 S F).read 3#5)) true).2
def wR9 : RegFile := (wR6 S F).write 4#5 ((0#16 : BitVec 16).zeroExtend 64)
def wR11 : RegFile := (wR9 S F).write 3 1#64
def wR12 : RegFile := (wR11 S F).write 8#5 ((216#16 : BitVec 16).zeroExtend 64)

def a1 : State := { S with mem := wm1 S F, sp := F, pc := 0x100d218#64 }
def a2 : State := { S with regs := wR2 S F, mem := wm1 S F, sp := F, pc := 0x100d21c#64 }
def a3 : State := { S with regs := wR2 S F, mem := wm2 S F, sp := F, pc := 0x100d220#64 }
def a4 : State := { S with regs := wR4 S F, mem := wm2 S F, sp := F, pc := 0x100d224#64 }
def a5 : State := { S with regs := wR4 S F, mem := wm3 S F, sp := F, pc := 0x100d228#64 }
def a6 : State := { S with regs := wR6 S F, mem := wm3 S F, sp := F, pc := 0x100d22c#64 }
def a7 : State := { a6 S F with pstate := wps S F, pc := 0x100d230#64 }
def a8 : State := { a6 S F with pstate := wps S F, pc := 0x100d234#64 }
def a9 : State := { a8 S F with regs := wR9 S F, pc := 0x100d238#64 }
def a10 : State := { a8 S F with regs := wR9 S F, pc := 0x100d23c#64 }
def a11 : State := { a8 S F with regs := wR11 S F, pc := 0x100d240#64 }
def a12 : State := { a8 S F with regs := wR12 S F, pc := 0x100d244#64 }

end pro

theorem wrapA {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = 0x100d214#64) {B : BitVec 64}
    (hspB : ∀ b, (S b).sp = B) (hB : 0x90 ≤ B.toNat) (hal : B.toNat % 16 = 0)
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hstk : ∀ b a, Stk B a → IsRw (S b).mem a)
    {Nv : BitVec 64} (h2 : ∀ b, (S b).regs.read 2#5 = Nv) (hNv : Nv.toNat ≤ 0x7ffffffffffffffe)
    (h3 : ∀ b, (S b).regs.read 3#5 = 1#64) {F : BitVec 64} (hFd : B + 0xffffffffffffff90#64 = F)
    (h : TR k s (fun b => a12 (S b) F) Q) : TR k s S Q := by
  have hF' : F = B - 0x70#64 := by rw [← hFd]; bv_omega
  have hsF : ∀ b, (S b).sp + 0xffffffffffffff90#64 = F := fun b => by rw [hspB b, hFd]
  have hdit : ∀ b, (S b).dit = true := fun b => (hg b).2.2
  have hrun : ∀ b, (S b).status = .Running := fun b => (hg b).2.1
  have hal0 : ∀ b, (S b).spAligned = true := fun b => Q812W2.spAl _ (by rw [hspB b]; exact hal)
  have halF : F.toNat % 16 = 0 := by
    rw [hF', BitVec.toNat_sub, BitVec.toNat_ofNat]; have := B.isLt; omega
  have rF : ∀ b (o : Nat), o + 8 ≤ 0x70 → Q772.RwN (S b).mem (F + BitVec.ofNat 64 o) 8 :=
    fun b o ho => stkA hB (hstk b) _ (0x70 - o) 8 (by rw [hF']; bv_omega) (by omega) (by omega)
  have rF0 : ∀ b, Q772.RwN (S b).mem F 8 :=
    fun b => stkA hB (hstk b) _ 0x70 8 hF' (by omega) (by omega)
  have hlt' : ∀ b, F.toNat < (s b).sp.toNat := fun b => by
    rw [hF', BitVec.toNat_sub, BitVec.toNat_ofNat]; have := hlt b; have := B.isLt; omega
  have c1 : ∀ b, Q772.Code (wm1 (S b) F) := fun b =>
    Q772.code_write64 _ (Q772.code_write64 _ (hg b).1 (rF0 b))
      (Q772.rwN_write64 _ _ (rF b 8 (by omega)))
  have r16 : ∀ b, Q772.RwN (wm1 (S b) F) (F + 16#64) 8 := fun b =>
    Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (rF b 16 (by omega)))
  have c2 : ∀ b, Q772.Code (wm2 (S b) F) := fun b => Q772.code_write64 _ (c1 b) (r16 b)
  have r104 : ∀ b, Q772.RwN (wm2 (S b) F) (F + 104#64) 8 := fun b => by
    unfold wm2 wm1
    exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
      (stkA hB (hstk b) _ 8 8 (by rw [hF']; bv_omega) (by omega) (by omega))))
  have c3 : ∀ b, Q772.Code (wm3 (S b) F) := fun b => Q772.code_write64 _ (c2 b) (r104 b)
  have g1 : Q772.Good (fun b => a1 (S b) F) := fun b => ⟨c1 b, hrun b, hdit b⟩
  have g3 : Q772.Good (fun b => a3 (S b) F) := fun b => ⟨c2 b, hrun b, hdit b⟩
  have g5 : Q772.Good (fun b => a5 (S b) F) := fun b => ⟨c3 b, hrun b, hdit b⟩
  have halA : ∀ b, (a2 (S b) F).spAligned = true := fun b => Q812W2.spAl _ halF
  -- stp x29, x30, [sp, #-0x70]!
  refine cst2 0x100d214#64 0xc214 (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffff90#64))
    [.memWrite F 8, .memWrite (F + 8#64) 8]
    (fun b => a1 (S b) F) rfl hg hpc (fun b => by rw [hspB b]; exact hlt b)
    (fun b => by
      rw [Q812W2.x_stpPre _ _ (hal0 b) (by rw [hsF b]; exact rF0 b) (by rw [hsF b]; exact rF b 8 (by omega)),
        hpc b, hsF b]
      rfl)
    (fun b => by
      rw [Q812W2.e_stpPre _ _ _ (hdit b) (hal0 b) (by rw [hsF b]; exact rF0 b)
        (by rw [hsF b]; exact rF b 8 (by omega)), hsF b])
    (Q772.clean_write2 _ _ _ _) ?_
  -- add x29, sp, #0
  refine cst2 0x100d218#64 0xc218 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) []
    (fun b => a2 (S b) F) rfl g1 (fun _ => rfl) (fun b => hlt' b)
    (fun b => by rw [Q812W2.x_movsp]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- str x19, [sp, #16]
  refine cst2 0x100d21c#64 0xc21c (.str .X64 (.gpr 19#5) (.Offset .sp 16#64))
    [.memWrite (F + 16#64) 8] (fun b => a3 (S b) F) rfl (fun b => g1 b) (fun _ => rfl)
    (fun b => hlt' b)
    (fun b => by rw [x_stsp (a2 (S b) F) 19#5 16#64 (halA b) (r16 b) rfl]; rfl)
    (fun b => e_stsp (a2 (S b) F) _ 19#5 16#64 (hdit b) (halA b) (r16 b))
    (Q772.clean_write _ _) ?_
  -- orr w19, wzr, w3
  refine cst2 0x100d220#64 0xc220 (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0) []
    (fun b => a4 (S b) F) rfl g3 (fun _ => rfl) (fun b => hlt' b)
    (fun b => by
      rw [x_orr19 _ (by show (wR2 (S b) F).read 3#5 = 1#64; unfold wR2; rw [rd_wr]; exact h3 b)]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- str x4, [sp, #104]
  refine cst2 0x100d224#64 0xc224 (.str .X64 (.gpr 4#5) (.Offset .sp 104#64))
    [.memWrite (F + 104#64) 8] (fun b => a5 (S b) F) rfl (fun b => g3 b) (fun _ => rfl)
    (fun b => hlt' b)
    (fun b => by rw [x_stsp (a4 (S b) F) 4#5 104#64 (halA b) (r104 b) rfl]; rfl)
    (fun b => e_stsp (a4 (S b) F) _ 4#5 104#64 (hdit b) (halA b) (r104 b))
    (Q772.clean_write _ _) ?_
  -- orr x3, xzr, #0x7ffffffffffffffe
  refine cst2 0x100d228#64 0xc228 (.logicalImm .W64 .ORR (.gpr 3#5) .xzr 0x7ffffffffffffffe#64) []
    (fun b => a6 (S b) F) rfl g5 (fun _ => rfl) (fun b => hlt' b)
    (fun b => by rw [x_orrImm3]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- cmp x2, x3
  refine cst2 0x100d22c#64 0xc22c (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 3#5) .LSL 0) []
    (fun b => a7 (S b) F) rfl (fun b => g5 b) (fun _ => rfl) (fun b => hlt' b)
    (fun b => by rw [Q812Re.x_cmp64 _ 2#5 3#5 rfl rfl]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- b.hi (not taken)
  refine cst2 0x100d230#64 0xc230 (.bCond .HI 40#64) [] (fun b => a8 (S b) F) rfl (fun b => g5 b)
    (fun _ => rfl) (fun b => hlt' b)
    (fun b => by
      rw [x_bcN _ _ _ (by
        show ConditionHolds .HI (wps (S b) F) = false
        unfold wps
        rw [Q812Re.c_hi64]
        have e2 : (wR6 (S b) F).read 2#5 = Nv := by
          unfold wR6 wR4 wR2; simp only [rd_wr]; exact h2 b
        have e3 : (wR6 (S b) F).read 3#5 = 0x7ffffffffffffffe#64 := by
          unfold wR6; rw [rd_wr, if_pos (by decide)]
        rw [e2, e3]; simp only [decide_eq_false_iff_not, Nat.not_lt]; exact hNv)]
      rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- movz x4, #0
  refine cst2 0x100d234#64 0xc234 (.moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0) [] (fun b => a9 (S b) F) rfl
    (fun b => g5 b) (fun _ => rfl) (fun b => hlt' b)
    (fun b => by rw [x_mz _ _ _ rfl]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  have e19 : ∀ b, (wR9 (S b) F).read 19#5 = 1#64 := fun b => by
    unfold wR9 wR6 wR4
    rw [rd_wr, if_neg (by decide), rd_wr, if_neg (by decide), rd_wr, if_pos (by decide)]
  -- tbnz w19, #1 (not taken)
  refine cst2 0x100d238#64 0xc238 (.tbz .W32 true (.gpr 19#5) 1 56#64) [] (fun b => a10 (S b) F) rfl
    (fun b => g5 b) (fun _ => rfl) (fun b => hlt' b)
    (fun b => by
      rw [x_tbnzN _ (by
        show ((wR9 (S b) F).read 19#5).getLsbD 1 = false
        rw [e19 b]; decide)]
      rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- sxtw x3, w19
  refine cst2 0x100d23c#64 0xc23c (.bitfield .W64 .SBFM (.gpr 3#5) (.gpr 19#5) 0 31) []
    (fun b => a11 (S b) F) rfl (fun b => g5 b) (fun _ => rfl) (fun b => hlt' b)
    (fun b => by rw [x_sxtw3 _ (e19 b)]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- movz x8, #216
  refine cst2 0x100d240#64 0xc240 (.moveWide .W64 .MOVZ (.gpr 8#5) 216#16 0) []
    (fun b => a12 (S b) F) rfl (fun b => g5 b) (fun _ => rfl) (fun b => hlt' b)
    (fun b => by rw [x_mz _ _ _ rfl]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil h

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

section post

variable (V : State) (X : BitVec 64)

def bR1 : RegFile := V.regs.write 30 0x100d24c#64
def b1 : State := { V with regs := bR1 V, pc := 0x100b1fc#64 }
def bm1 : Memory := (V.mem.write64 X ((bR1 V).read 29)).write64 (X + 8#64) ((bR1 V).read 30)
def b2 : State := { V with regs := bR1 V, mem := bm1 V X, sp := X, pc := 0x100b200#64 }
def bps : PState := (AddWithCarry64 ((bR1 V).read 0#5) 4096#64 false).2
def b3 : State := { b2 V X with pstate := bps V, pc := 0x100b204#64 }
def bR4 : RegFile := (bR1 V).write 29 X
def b4 : State := { b3 V X with regs := bR4 V X, pc := 0x100b208#64 }
def bm2 : Memory := (bm1 V X).write64 (X + 16#64) ((bR4 V X).read 19#5)
def b5 : State := { b4 V X with mem := bm2 V X, pc := 0x100b20c#64 }
def bR6 : RegFile := (bR4 V X).write 19#5 ((bR4 V X).read 0#5)
def b6 : State := { b5 V X with regs := bR6 V X, pc := 0x100b210#64 }
def b7 : State := { b6 V X with pc := 0x100b214#64 }
def c7 : State := { b6 V X with pc := 0x100b220#64 }
def cR8 : RegFile := (bR6 V X).write 30 0x100b224#64
def c8 : State := { b6 V X with regs := cR8 V X, pc := 0x100b0f0#64 }
def cR9 : RegFile := (cR8 V X).write 0 V.tpidrEl0
def c9 : State := { b6 V X with regs := cR9 V X, pc := 0x100b0f4#64 }
def cR10 : RegFile := (cR9 V X).write 0 ((cR9 V X).read 0#5 - 164#64)
def c10 : State := { b6 V X with regs := cR10 V X, pc := 0x100b0f8#64 }
def c11 : State := { b6 V X with regs := cR10 V X, pc := 0x100b224#64 }
def cR12 : RegFile := (cR10 V X).write 1 ((cR10 V X).read 0#5)
def c12 : State := { b6 V X with regs := cR12 V X, pc := 0x100b228#64 }
def cR13 : RegFile :=
  (cR12 V X).write 19 (BitVec.setWidth 64 (-BitVec.setWidth 32 ((cR12 V X).read 19#5)))
def c13 : State := { b6 V X with regs := cR13 V X, pc := 0x100b22c#64 }
def cR14 : RegFile := (cR13 V X).write 0 0xffffffffffffffff#64
def c14 : State := { b6 V X with regs := cR14 V X, pc := 0x100b230#64 }
def cm15 : Memory :=
  (bm2 V X).write32 ((cR14 V X).read 1#5) (BitVec.setWidth 32 ((cR14 V X).read 19#5))
def c15 : State := { b6 V X with regs := cR14 V X, mem := cm15 V X, pc := 0x100b234#64 }
def c16 : State := { b6 V X with regs := cR14 V X, mem := cm15 V X, pc := 0x100b214#64 }

end post

/-- `bl __syscall_ret` and its prologue, `0x100d248`–`0x100b20c`. -/
theorem wB0 {k : State → State} {s V : Bool → State} {Q : (Bool → State) → Prop}
    (hg : Q772.Good V) (hpc : ∀ b, (V b).pc = 0x100d248#64) {F X : BitVec 64}
    (hspV : ∀ b, (V b).sp = F) (hXd : F + 0xffffffffffffffe0#64 = X) (halF : F.toNat % 16 = 0)
    (hFl : ∀ b, F.toNat < (s b).sp.toNat) (hXl : ∀ b, X.toNat < (s b).sp.toNat)
    (r0 : ∀ b, Q772.RwN (V b).mem X 8) (r8 : ∀ b, Q772.RwN (V b).mem (X + 8#64) 8)
    (r16 : ∀ b, Q772.RwN (V b).mem (X + 16#64) 8)
    (h : TR k s (fun b => b6 (V b) X) Q) : TR k s V Q := by
  have hdit : ∀ b, (V b).dit = true := fun b => (hg b).2.2
  have hrun : ∀ b, (V b).status = .Running := fun b => (hg b).2.1
  have hsX : ∀ b, (V b).sp + 0xffffffffffffffe0#64 = X := fun b => by rw [hspV b, hXd]
  have hal1 : ∀ b, (b1 (V b)).spAligned = true := fun b => Q812W2.spAl _ (by
    show (V b).sp.toNat % 16 = 0; rw [hspV b]; exact halF)
  have halX : ∀ b, (b4 (V b) X).spAligned = true := fun b => Q812W2.spAl _ (by
    show X.toNat % 16 = 0
    rw [← hXd]; exact al_add F 0xffffffffffffffe0 halF (by decide))
  have c1 : ∀ b, Q772.Code (bm1 (V b) X) := fun b =>
    Q772.code_write64 _ (Q772.code_write64 _ (hg b).1 (r0 b)) (Q772.rwN_write64 _ _ (r8 b))
  have r16' : ∀ b, Q772.RwN (bm1 (V b) X) (X + 16#64) 8 := fun b =>
    Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (r16 b))
  have c2 : ∀ b, Q772.Code (bm2 (V b) X) := fun b => Q772.code_write64 _ (c1 b) (r16' b)
  have g0 : Q772.Good (fun b => b1 (V b)) := fun b => by
    refine ⟨?_, ?_, ?_⟩
    · exact (hg b).1
    · exact hrun b
    · exact hdit b
  have g1 : Q772.Good (fun b => b2 (V b) X) := fun b => by
    refine ⟨?_, ?_, ?_⟩
    · exact c1 b
    · exact hrun b
    · exact hdit b
  have g5 : Q772.Good (fun b => b5 (V b) X) := fun b => by
    refine ⟨?_, ?_, ?_⟩
    · exact c2 b
    · exact hrun b
    · exact hdit b
  have hs1 : ∀ b, (b1 (V b)).sp.toNat < (s b).sp.toNat := fun b => by
    have : (b1 (V b)).sp = F := hspV b
    rw [this]; exact hFl b
  have hsX1 : ∀ b, (b1 (V b)).sp + 0xffffffffffffffe0#64 = X := fun b => hsX b
  -- bl __syscall_ret
  refine cst2 (S := V) 0x100d248#64 0xc248 (.bl 0xffffffffffffdfb4#64) [] (fun b => b1 (V b)) rfl hg hpc
    (fun b => by rw [hspV b]; exact hFl b)
    (fun b => by rw [Q812Re.x_bl, hpc b]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- stp x29, x30, [sp, #-0x20]!
  refine cst2 (S := fun b => b1 (V b)) 0x100b1fc#64 0xa1fc
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffe0#64))
    [.memWrite X 8, .memWrite (X + 8#64) 8] (fun b => b2 (V b) X) rfl g0 (fun _ => rfl)
    (fun b => hs1 b)
    (fun b => by
      rw [Q812W2.x_stpPre _ _ (hal1 b) (by rw [hsX1 b]; exact r0 b) (by rw [hsX1 b]; exact r8 b),
        hsX1 b]
      rfl)
    (fun b => by
      rw [Q812W2.e_stpPre (b1 (V b)) _ _ (hdit b) (hal1 b) (by rw [hsX1 b]; exact r0 b)
        (by rw [hsX1 b]; exact r8 b), hsX1 b])
    (Q772.clean_write2 _ _ _ _) ?_
  -- cmn x0, #1, lsl #12
  refine cst2 (S := fun b => b2 (V b) X) 0x100b200#64 0xa200 (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) []
    (fun b => b3 (V b) X) rfl g1 (fun _ => rfl) (fun b => hXl b)
    (fun b => by rw [x_cmn4096]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- add x29, sp, #0
  refine cst2 (S := fun b => b3 (V b) X) 0x100b204#64 0xa204 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) []
    (fun b => b4 (V b) X) rfl (fun b => g1 b) (fun _ => rfl) (fun b => hXl b)
    (fun b => by rw [Q812W2.x_movsp]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- str x19, [sp, #16]
  refine cst2 (S := fun b => b4 (V b) X) 0x100b208#64 0xa208 (.str .X64 (.gpr 19#5) (.Offset .sp 16#64))
    [.memWrite (X + 16#64) 8] (fun b => b5 (V b) X) rfl (fun b => g1 b) (fun _ => rfl)
    (fun b => hXl b)
    (fun b => by rw [x_stsp (b4 (V b) X) 19#5 16#64 (halX b) (r16' b) rfl]; rfl)
    (fun b => e_stsp (b4 (V b) X) _ 19#5 16#64 (hdit b) (halX b) (r16' b))
    (Q772.clean_write _ _) ?_
  -- mov x19, x0
  refine cst2 (S := fun b => b5 (V b) X) 0x100b20c#64 0xa20c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) []
    (fun b => b6 (V b) X) rfl g5 (fun _ => rfl) (fun b => hXl b)
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil h

theorem apartE (x a d : BitVec 64) (hd : x - a = d) (h1 : 8 ≤ d.toNat) (h2 : d.toNat + 8 ≤ 2 ^ 64) :
    Q772.Apart x 8 a 8 := by
  intro i hi
  unfold Q772.Off
  have : x + BitVec.ofNat 64 i - a = d + BitVec.ofNat 64 i := by rw [← hd]; bv_omega
  rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  omega

/-- The success return: `b.hi` not taken at `0x100b210`, then the epilogues. -/
theorem wBS {k : State → State} {s V : Bool → State} {Q : (Bool → State) → Prop}
    (hg : Q772.Good V) {F X : BitVec 64}
    (hspV : ∀ b, (V b).sp = F) (hXd : F + 0xffffffffffffffe0#64 = X) (halF : F.toNat % 16 = 0)
    (hXl : ∀ b, X.toNat < (s b).sp.toNat) (hX2 : ∀ b, (X + 0x20#64).toNat < (s b).sp.toNat)
    (hX3 : ∀ b, (X + 0x20#64 + 0x70#64).toNat < (s b).sp.toNat)
    (r0 : ∀ b, Q772.RwN (V b).mem X 8) (r8 : ∀ b, Q772.RwN (V b).mem (X + 8#64) 8)
    (r16 : ∀ b, Q772.RwN (V b).mem (X + 16#64) 8)
    (r32 : ∀ b, Q772.RwN (V b).mem (X + 0x20#64) 8)
    (r40 : ∀ b, Q772.RwN (V b).mem (X + 0x20#64 + 8#64) 8)
    (r48 : ∀ b, Q772.RwN (V b).mem (X + 0x20#64 + 16#64) 8)
    (v40 : ∀ b, (V b).mem.read64 (X + 0x20#64 + 8#64) = 0x100d104#64)
    (hHI : ∀ b, ((V b).regs.read 0#5).toNat + 4096 < 2 ^ 64)
    (h : TR k s (fun b => t6 (b7 (V b) X)) Q) : TR k s (fun b => b6 (V b) X) Q := by
  have hdit : ∀ b, (V b).dit = true := fun b => (hg b).2.2
  have hrun : ∀ b, (V b).status = .Running := fun b => (hg b).2.1
  have halX : X.toNat % 16 = 0 := by rw [← hXd]; exact al_add F 0xffffffffffffffe0 halF (by decide)
  have c1 : ∀ b, Q772.Code (bm1 (V b) X) := fun b =>
    Q772.code_write64 _ (Q772.code_write64 _ (hg b).1 (r0 b)) (Q772.rwN_write64 _ _ (r8 b))
  have w2 : ∀ b (y : BitVec 64), Q772.RwN (V b).mem y 8 → Q772.RwN (bm2 (V b) X) y 8 := fun b y hy =>
    Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ hy))
  have c2 : ∀ b, Q772.Code (bm2 (V b) X) := fun b =>
    Q772.code_write64 _ (c1 b) (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (r16 b)))
  have g6 : Q772.Good (fun b => b6 (V b) X) := fun b => by
    refine ⟨?_, ?_, ?_⟩
    · exact c2 b
    · exact hrun b
    · exact hdit b
  have g7 : Q772.Good (fun b => b7 (V b) X) := fun b => by
    refine ⟨?_, ?_, ?_⟩
    · exact c2 b
    · exact hrun b
    · exact hdit b
  refine cst2 (S := fun b => b6 (V b) X) 0x100b210#64 0xa210 (.bCond .HI 16#64) []
    (fun b => b7 (V b) X) rfl g6 (fun _ => rfl) (fun b => hXl b)
    (fun b => by
      rw [x_bcN _ _ _ (by
        show ConditionHolds .HI (bps (V b)) = false
        unfold bps bR1
        rw [rd_wr, if_neg (by decide)]
        exact c_hi_cmnF _ (hHI b))]
      rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  refine wtail g7 (fun _ => rfl) (fun _ => rfl) halX hXl hX2 hX3 (fun b => w2 b _ (r16 b))
    (fun b => w2 b _ (r0 b)) (fun b => w2 b _ (r8 b)) (fun b => w2 b _ (r48 b))
    (fun b => w2 b _ (r32 b)) (fun b => w2 b _ (r40 b)) (fun b => ?_) (fun b => ?_) h
  · show (bm2 (V b) X).read64 (X + 8#64) = _
    unfold bm2 bm1
    rw [Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0xfffffffffffffff8#64 (by bv_omega) (by decide) (by decide)),
      Q772.read64_write64_same]
    unfold bR1; rw [rd_wr, if_pos (by decide)]
  · show (bm2 (V b) X).read64 (X + 0x20#64 + 8#64) = _
    unfold bm2 bm1
    rw [Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0x18#64 (by bv_omega) (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0x20#64 (by bv_omega) (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0x28#64 (by bv_omega) (by decide) (by decide))]
    exact v40 b

theorem errno_tp : tpAddr - 164#64 = errnoAddr := by decide

/-- The error return: `b.hi` taken at `0x100b210`, `__errno_location`, `errno = -x0`, `x0 = -1`,
then the epilogues. -/
theorem wBF {k : State → State} {s V : Bool → State} {Q : (Bool → State) → Prop}
    (hg : Q772.Good V) {F X : BitVec 64}
    (hspV : ∀ b, (V b).sp = F) (hXd : F + 0xffffffffffffffe0#64 = X) (halF : F.toNat % 16 = 0)
    (hXl : ∀ b, X.toNat < (s b).sp.toNat) (hX2 : ∀ b, (X + 0x20#64).toNat < (s b).sp.toNat)
    (hX3 : ∀ b, (X + 0x20#64 + 0x70#64).toNat < (s b).sp.toNat)
    (r0 : ∀ b, Q772.RwN (V b).mem X 8) (r8 : ∀ b, Q772.RwN (V b).mem (X + 8#64) 8)
    (r16 : ∀ b, Q772.RwN (V b).mem (X + 16#64) 8)
    (r32 : ∀ b, Q772.RwN (V b).mem (X + 0x20#64) 8)
    (r40 : ∀ b, Q772.RwN (V b).mem (X + 0x20#64 + 8#64) 8)
    (r48 : ∀ b, Q772.RwN (V b).mem (X + 0x20#64 + 16#64) 8)
    (rE : ∀ b, Q772.RwN (V b).mem errnoAddr 4)
    (hEX : ∀ y : BitVec 64, (y = X ∨ y = X + 8#64 ∨ y = X + 16#64 ∨ y = X + 0x20#64 ∨
      y = X + 0x20#64 + 8#64 ∨ y = X + 0x20#64 + 16#64) → Q772.Apart y 8 errnoAddr 4)
    (v40 : ∀ b, (V b).mem.read64 (X + 0x20#64 + 8#64) = 0x100d104#64)
    (htp : ∀ b, (V b).tpidrEl0 = tpAddr)
    {r : BitVec 64} (hr0 : ∀ b, (V b).regs.read 0#5 = r) (hr : r = -ENOMEM ∨ r = EFAULT_RET)
    (h : TR k s (fun b => t6 (c16 (V b) X)) Q) : TR k s (fun b => b6 (V b) X) Q := by
  have hdit : ∀ b, (V b).dit = true := fun b => (hg b).2.2
  have hrun : ∀ b, (V b).status = .Running := fun b => (hg b).2.1
  have halX : X.toNat % 16 = 0 := by rw [← hXd]; exact al_add F 0xffffffffffffffe0 halF (by decide)
  have c1 : ∀ b, Q772.Code (bm1 (V b) X) := fun b =>
    Q772.code_write64 _ (Q772.code_write64 _ (hg b).1 (r0 b)) (Q772.rwN_write64 _ _ (r8 b))
  have w2 : ∀ b (y : BitVec 64) (n : Nat), Q772.RwN (V b).mem y n → Q772.RwN (bm2 (V b) X) y n :=
    fun b y n hy => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ hy))
  have c2 : ∀ b, Q772.Code (bm2 (V b) X) := fun b =>
    Q772.code_write64 _ (c1 b) (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (r16 b)))
  have e1 : ∀ b, (cR14 (V b) X).read 1#5 = errnoAddr := fun b => by
    unfold cR14 cR13 cR12 cR10 cR9
    rw [rd_wr, if_neg (by decide), rd_wr, if_neg (by decide), rd_wr, if_pos (by decide), rd_wr,
      if_pos (by decide), rd_wr, if_pos (by decide), htp b, errno_tp]
  have cc15 : ∀ b, Q772.Code (cm15 (V b) X) := fun b => by
    unfold cm15; rw [e1 b]; exact Q772.code_write32 _ (c2 b) (w2 b _ _ (rE b))
  have w15 : ∀ b (y : BitVec 64), Q772.RwN (V b).mem y 8 → Q772.RwN (cm15 (V b) X) y 8 :=
    fun b y hy => Q772.rwN_write32 _ _ (w2 b _ _ hy)
  have gb : ∀ (T : Bool → State), (∀ b, (T b).mem = bm2 (V b) X) → (∀ b, (T b).status = (V b).status) →
      (∀ b, (T b).dit = (V b).dit) → Q772.Good T := fun T hm hs hd b => by
    refine ⟨?_, ?_, ?_⟩
    · rw [hm b]; exact c2 b
    · rw [hs b]; exact hrun b
    · rw [hd b]; exact hdit b
  have g6 : Q772.Good (fun b => b6 (V b) X) := gb _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have g7 : Q772.Good (fun b => c7 (V b) X) := gb _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have g8 : Q772.Good (fun b => c8 (V b) X) := gb _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have g9 : Q772.Good (fun b => c9 (V b) X) := gb _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have g10 : Q772.Good (fun b => c10 (V b) X) := gb _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have g11 : Q772.Good (fun b => c11 (V b) X) := gb _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have g12 : Q772.Good (fun b => c12 (V b) X) := gb _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have g13 : Q772.Good (fun b => c13 (V b) X) := gb _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have g14 : Q772.Good (fun b => c14 (V b) X) := gb _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have g15 : Q772.Good (fun b => c15 (V b) X) := fun b => by
    refine ⟨?_, ?_, ?_⟩
    · exact cc15 b
    · exact hrun b
    · exact hdit b
  have g16 : Q772.Good (fun b => c16 (V b) X) := fun b => by
    refine ⟨?_, ?_, ?_⟩
    · exact cc15 b
    · exact hrun b
    · exact hdit b
  -- b.hi (taken)
  refine cst2 (S := fun b => b6 (V b) X) 0x100b210#64 0xa210 (.bCond .HI 16#64) []
    (fun b => c7 (V b) X) rfl g6 (fun _ => rfl) (fun b => hXl b)
    (fun b => by
      rw [x_bcT _ _ _ (by
        show ConditionHolds .HI (bps (V b)) = true
        unfold bps bR1
        rw [rd_wr, if_neg (by decide), hr0 b]
        rcases hr with rfl | rfl <;> decide)]
      rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- bl __errno_location
  refine cst2 (S := fun b => c7 (V b) X) 0x100b220#64 0xa220 (.bl 0xfffffffffffffed0#64) []
    (fun b => c8 (V b) X) rfl g7 (fun _ => rfl) (fun b => hXl b)
    (fun b => by
      rw [Q812Re.x_bl]
      have h1 : (c7 (V b) X).pc + 4#64 = 0x100b224#64 := by show 0x100b220#64 + 4#64 = _; decide
      have h2 : (c7 (V b) X).pc + 0xfffffffffffffed0#64 = 0x100b0f0#64 := by
        show 0x100b220#64 + 0xfffffffffffffed0#64 = _; decide
      rw [h1, h2]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- mrs x0, tpidr_el0
  refine cst2 (S := fun b => c8 (V b) X) 0x100b0f0#64 0xa0f0 (.sysReg true 24194#15 (.gpr 0#5))
    [.nonDit [tpAddr]] (fun b => c9 (V b) X) rfl g8 (fun _ => rfl) (fun b => hXl b)
    (fun b => by rw [x_mrs]; rfl)
    (fun b => e_mrs _ _ (by
      show (cR9 (V b) X).read 0#5 = tpAddr
      unfold cR9; rw [rd_wr, if_pos (by decide)]; exact htp b))
    (Q772.clean_nonDit _) ?_
  -- sub x0, x0, #164
  refine cst2 (S := fun b => c9 (V b) X) 0x100b0f4#64 0xa0f4
    (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 164#12 false) []
    (fun b => c10 (V b) X) rfl g9 (fun _ => rfl) (fun b => hXl b)
    (fun b => by rw [x_sub164]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- ret
  refine cst2 (S := fun b => c10 (V b) X) 0x100b0f8#64 0xa0f8 (.ret (.gpr 30#5)) []
    (fun b => c11 (V b) X) rfl g10 (fun _ => rfl) (fun b => hXl b)
    (fun b => by
      rw [Q812Re.x_ret]
      have : (c10 (V b) X).regs.read 30 = 0x100b224#64 := by
        show (cR10 (V b) X).read 30#5 = _
        unfold cR10 cR9 cR8
        rw [rd_wr, if_neg (by decide), rd_wr, if_neg (by decide), rd_wr, if_pos (by decide)]
      rw [this]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- mov x1, x0
  refine cst2 (S := fun b => c11 (V b) X) 0x100b224#64 0xa224
    (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 0#5) .LSL 0) []
    (fun b => c12 (V b) X) rfl g11 (fun _ => rfl) (fun b => hXl b)
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- neg w19, w19
  refine cst2 (S := fun b => c12 (V b) X) 0x100b228#64 0xa228
    (.addSubShift .W32 .SUB (.gpr 19#5) .xzr (.gpr 19#5) .LSL 0) []
    (fun b => c13 (V b) X) rfl g12 (fun _ => rfl) (fun b => hXl b)
    (fun b => by rw [x_negw19]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- mov x0, #-1
  refine cst2 (S := fun b => c13 (V b) X) 0x100b22c#64 0xa22c (.moveWide .W64 .MOVN (.gpr 0#5) 0#16 0) []
    (fun b => c14 (V b) X) rfl g13 (fun _ => rfl) (fun b => hXl b)
    (fun b => by rw [x_movn0]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  -- str w19, [x1]
  have rw1 : ∀ b, Q772.RwN (c14 (V b) X).mem ((c14 (V b) X).regs.read 1#5) 4 := fun b => by
    show Q772.RwN (bm2 (V b) X) ((cR14 (V b) X).read 1#5) 4
    rw [e1 b]; exact w2 b _ _ (rE b)
  refine cst2 (S := fun b => c14 (V b) X) 0x100b230#64 0xa230
    (.str .W32 (.gpr 19#5) (.Offset (.gpr 1#5) 0#64)) [.memWrite errnoAddr 4]
    (fun b => c15 (V b) X) rfl g14 (fun _ => rfl) (fun b => hXl b)
    (fun b => by rw [x_strw _ (rw1 b)]; rfl)
    (fun b => by rw [e_strw (c14 (V b) X) _ (hdit b) (rw1 b)]; show [Effect.memWrite ((cR14 (V b) X).read 1#5) 4] = _; rw [e1 b])
    (Q772.clean_write _ _) ?_
  -- b 0x100b214
  refine cst2 (S := fun b => c15 (V b) X) 0x100b234#64 0xa234 (.b 0xffffffffffffffe0#64) []
    (fun b => c16 (V b) X) rfl g15 (fun _ => rfl) (fun b => hXl b)
    (fun b => by
      rw [Q812W2.x_b]
      have h2 : (c15 (V b) X).pc + 0xffffffffffffffe0#64 = 0x100b214#64 := by
        show 0x100b234#64 + 0xffffffffffffffe0#64 = _; decide
      rw [h2]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (hdit b) rfl rfl) Q772.clean_nil ?_
  have rdE : ∀ b (y : BitVec 64), Q772.Apart y 8 errnoAddr 4 →
      (cm15 (V b) X).read64 y = (bm2 (V b) X).read64 y := fun b y hy => by
    unfold cm15; rw [e1 b]; exact Q772.read64_write32_apart _ _ _ _ hy
  refine wtail g16 (fun _ => rfl) (fun _ => rfl) halX hXl hX2 hX3 (fun b => w15 b _ (r16 b))
    (fun b => w15 b _ (r0 b)) (fun b => w15 b _ (r8 b)) (fun b => w15 b _ (r48 b))
    (fun b => w15 b _ (r32 b)) (fun b => w15 b _ (r40 b)) (fun b => ?_) (fun b => ?_) h
  · show (cm15 (V b) X).read64 (X + 8#64) = _
    rw [rdE b _ (hEX _ (Or.inr (Or.inl rfl)))]
    unfold bm2 bm1
    rw [Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0xfffffffffffffff8#64 (by bv_omega) (by decide) (by decide)),
      Q772.read64_write64_same]
    unfold bR1; rw [rd_wr, if_pos (by decide)]
  · show (cm15 (V b) X).read64 (X + 0x20#64 + 8#64) = _
    rw [rdE b _ (hEX _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
    unfold bm2 bm1
    rw [Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0x18#64 (by bv_omega) (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0x20#64 (by bv_omega) (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0x28#64 (by bv_omega) (by decide) (by decide))]
    exact v40 b

end Q812R4S

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the whole `mremap` wrapper call in both runs

`wrapRun`: from the wrapper's entry `0x100d214` to `0x100d104` in both runs, through the kernel's
`mremap` (`KernelOk`): either an error return (`x0 = -1`, `errno` written) or the move to the
kernel's new base, the wrapper's and `__syscall_ret`'s stack bytes (the 0x90 bytes below `B`)
written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R4S

open Q812C (TR rd_wr)

theorem perm_unmapNF (m : Memory) (G a : BitVec 64) (L : Nat) :
    (m.unmapNonFrozen G L).perm a =
      if ((a - G).toNat < L && !(m.perm a).frozen) = true then none else m.perm a := by
  by_cases hc : ((a - G).toNat < L && !(m.perm a).frozen) = true
  · rw [if_pos hc]
    unfold Mem.unmapNonFrozen
    unfold Mem.perm
    dsimp only
    unfold Mem.perm at hc
    rw [if_pos hc]
  · rw [if_neg hc]
    unfold Mem.unmapNonFrozen
    unfold Mem.perm
    dsimp only
    unfold Mem.perm at hc
    rw [if_neg hc]

theorem allPerm_congr {m m' : Memory} (h : ∀ a, m'.perm a = m.perm a) (p : Option Perm → Bool) :
    ∀ (n : Nat) (a : BitVec 64), m'.allPerm p a n = m.allPerm p a n := by
  intro n
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; unfold Mem.allPerm; rw [h a, ih]

theorem vma_congr {m m' : Memory} (h : ∀ a, m'.perm a = m.perm a) {G nb : BitVec 64} {L N : Nat}
    (hv : ValidMmapAddr (m'.unmapNonFrozen G L) nb N) : ValidMmapAddr (m.unmapNonFrozen G L) nb N := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hv
  refine ⟨a1, a2, a3, a4, a5, ?_⟩
  unfold Mem.canMap at a6 ⊢
  rw [allPerm_congr (m := m.unmapNonFrozen G L) (m' := m'.unmapNonFrozen G L)
    (fun a => by rw [perm_unmapNF, perm_unmapNF, h a])] at a6
  exact a6

theorem isRw_remap {m : Memory} {G nb a : BitVec 64} {L N : Nat}
    (hv : ValidMmapAddr (m.unmapNonFrozen G L) nb N) (hr : IsRw m a) (ho : ¬ (a - G).toNat < L) :
    IsRw (m.remapRw G L nb N) a := by
  have hm : (m.perm a).isSome := by rw [hr.1]; rfl
  have e := remap_keep hv hm ho
  exact Q772.isRw_congr ⟨by unfold Mem.perm; rw [e], by unfold Mem.vmMeta; rw [e]⟩ hr

theorem rd8_remap {m : Memory} {G nb a : BitVec 64} {L N : Nat}
    (hv : ValidMmapAddr (m.unmapNonFrozen G L) nb N) (hr : IsRw m a) (ho : ¬ (a - G).toNat < L) :
    (m.remapRw G L nb N).read8 a = m.read8 a := by
  have hm : (m.perm a).isSome := by rw [hr.1]; rfl
  unfold Mem.read8; rw [remap_keep hv hm ho]

/-- The bytes `[B - 0x90, B)` are apart from `errno` when off the image. -/
theorem apart_errno {B y : BitVec 64} (hI : ∀ a, Stk B a → ¬ InImage a) (hy : Q772.InSet (Stk B) y 8) :
    Q772.Apart y 8 errnoAddr 4 :=
  Q772.apart_set (A := fun z => ¬ Stk B z) (fun i hi hs => hI _ hs (Q812Re.errno_image (by
    unfold InErrno InRange
    have : (errnoAddr + BitVec.ofNat 64 i).toNat = errnoAddr.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have e : errnoAddr.toNat = 0x10110ac := rfl
      rw [e, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]; omega
    omega))) (fun i hi h => h (hy i hi))

/-! ## The wrapper call -/

theorem wR12_lo (S : State) (F : BitVec 64) (i : BitVec 5) (h3 : i ≠ 3#5) (h4 : i ≠ 4#5)
    (h8 : i ≠ 8#5) (h19 : i ≠ 19#5) (h29 : i ≠ 29#5) : (wR12 S F).read i = S.regs.read i := by
  unfold wR12 wR11 wR9 wR6 wR4 wR2
  have h3' : ¬ i = 3 := h3
  have h19' : ¬ i = 19 := h19
  have h29' : ¬ i = 29 := h29
  simp only [rd_wr, h8, h3', h4, h19', h29', if_false]

theorem wR12_8 (S : State) (F : BitVec 64) : (wR12 S F).read 8#5 = 216#64 := by
  unfold wR12; rw [rd_wr, if_pos (by decide)]; rfl

theorem wR12_3 (S : State) (F : BitVec 64) : (wR12 S F).read 3#5 = 1#64 := by
  unfold wR12 wR11; rw [rd_wr, if_neg (by decide), rd_wr, if_pos (by decide)]

theorem wR12_4 (S : State) (F : BitVec 64) : (wR12 S F).read 4#5 = 0#64 := by
  unfold wR12 wR11 wR9; rw [rd_wr, if_neg (by decide), rd_wr, if_neg (by decide), rd_wr, if_pos (by decide)]; rfl

theorem rd0_adv (A : State) (v : BitVec 64) :
    ((A.writeReg64 Reg.x0 v).advancePC).regs.read 0#5 = v := rfl

theorem rd0_adv' (A : State) (m : Memory) (n : Nat) (v : BitVec 64) :
    ((((A.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 v).advancePC).regs.read 0#5 = v := rfl

/-- The registers `x19`–`x30`, `sp`, `pc`, status and the kept fields after the wrapper. -/
structure WO (S U : State) (B : BitVec 64) : Prop where
  pc : U.pc = 0x100d104#64
  status : U.status = .Running
  sp : U.sp = B
  rhi : ∀ i : BitVec 5, 19 ≤ i.toNat → U.regs.read i = S.regs.read i
  vregs : U.vregs = S.vregs
  dit : U.dit = S.dit
  tp : U.tpidrEl0 = S.tpidrEl0
  fpsr : U.fpsr = S.fpsr
  excl : U.exclFails = S.exclFails

theorem ne_of_toNat {i c : BitVec 5} (h : i.toNat ≠ c.toNat) : i ≠ c := fun e => h (by rw [e])

theorem errno_ne_one : ¬ ((-ENOMEM : BitVec 64).toNat < 2 ^ 48) ∧ ¬ (EFAULT_RET.toNat < 2 ^ 48) := by
  decide

theorem wm3_r16 (S : State) (X : BitVec 64) :
    (wm3 S (X + 0x20#64)).read64 (X + 0x20#64 + 16#64) = S.regs.read 19#5 := by
  unfold wm3 wm2
  rw [Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0xffffffffffffffa8#64 (by bv_omega) (by decide) (by decide)),
    Q772.read64_write64_same]
  unfold wR2; rw [rd_wr, if_neg (by decide)]

theorem wm3_r0 (S : State) (X : BitVec 64) :
    (wm3 S (X + 0x20#64)).read64 (X + 0x20#64) = S.regs.read 29#5 := by
  unfold wm3 wm2 wm1
  rw [Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0xffffffffffffff98#64 (by bv_omega) (by decide) (by decide)),
    Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0xfffffffffffffff0#64 (by bv_omega) (by decide) (by decide)),
    Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0xfffffffffffffff8#64 (by bv_omega) (by decide) (by decide)),
    Q772.read64_write64_same]
  rfl

theorem wm3_r8 (S : State) (X : BitVec 64) :
    (wm3 S (X + 0x20#64)).read64 (X + 0x20#64 + 8#64) = S.regs.read 30#5 := by
  unfold wm3 wm2 wm1
  rw [Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0xffffffffffffffa0#64 (by bv_omega) (by decide) (by decide)),
    Q772.read64_write64_apart _ _ _ _ (apartE _ _ 0xfffffffffffffff8#64 (by bv_omega) (by decide) (by decide)),
    Q772.read64_write64_same]
  rfl

/-- Reads of `bm2` above its three stores. -/
theorem bm2_hi (V : State) (X y : BitVec 64) (d : BitVec 64) (hd : y - X = d) (h1 : 24 ≤ d.toNat)
    (h2 : d.toNat + 8 ≤ 2 ^ 64) : (bm2 V X).read64 y = V.mem.read64 y := by
  unfold bm2 bm1
  rw [Q772.read64_write64_apart _ _ _ _ (apartE _ _ (d - 16#64) (by rw [← hd]; bv_omega) (by bv_omega) (by bv_omega)),
    Q772.read64_write64_apart _ _ _ _ (apartE _ _ (d - 8#64) (by rw [← hd]; bv_omega) (by bv_omega) (by bv_omega)),
    Q772.read64_write64_apart _ _ _ _ (apartE _ _ d hd (by omega) h2)]

theorem wo_t6 {S t : State} {X B : BitVec 64} (hsp : t.sp = X) (hB : X + 0x20#64 + 0x70#64 = B)
    (h19 : t.mem.read64 (X + 0x20#64 + 16#64) = S.regs.read 19#5)
    (h29 : t.mem.read64 (X + 0x20#64) = S.regs.read 29#5) (h30 : S.regs.read 30#5 = 0x100d104#64)
    (hr : ∀ i : BitVec 5, 20 ≤ i.toNat → i.toNat ≠ 29 → i.toNat ≠ 30 → t.regs.read i = S.regs.read i)
    (hst : t.status = .Running) (hv : t.vregs = S.vregs) (hd : t.dit = S.dit)
    (htp : t.tpidrEl0 = S.tpidrEl0) (hfp : t.fpsr = S.fpsr) (hex : t.exclFails = S.exclFails) :
    WO S (t6 t) B := by
  refine ⟨rfl, hst, ?_, fun i h1 => ?_, hv, hd, htp, hfp, hex⟩
  · show t.sp + 0x20#64 + 0x70#64 = B; rw [hsp, hB]
  · show (((((((t.regs.write 19 _).write 29 _).write 30 _).write 19 _).write 29 _).write 30 _)).read i = _
    rw [hsp] at *
    simp only [rd_wr]
    by_cases e30 : i = 30
    · rw [if_pos e30, ← h30, e30]; rfl
    rw [if_neg e30]
    by_cases e29 : i = 29
    · rw [if_pos e29, e29]; exact h29
    rw [if_neg e29]
    by_cases e19 : i = 19
    · rw [if_pos e19, e19]; exact h19
    rw [if_neg e19, if_neg e30, if_neg e29, if_neg e19]
    have : i.toNat ≠ 19 := fun h => e19 (BitVec.eq_of_toNat_eq h)
    have : i.toNat ≠ 29 := fun h => e29 (BitVec.eq_of_toNat_eq h)
    have : i.toNat ≠ 30 := fun h => e30 (BitVec.eq_of_toNat_eq h)
    exact hr i (by omega) (by omega) (by omega)

/-- The `mremap` wrapper called at `0x100d214` (return address `0x100d104`, `MREMAP_MAYMOVE`) in both
runs, to `0x100d104`. -/
theorem wrapRun {k : State → State} (hk : KernelOk k) {s S : Bool → State}
    {Q : (Bool → State) → Prop}
    (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = 0x100d214#64) {B : BitVec 64}
    (hspB : ∀ b, (S b).sp = B) (hB : 0x90 ≤ B.toNat) (hal : B.toNat % 16 = 0)
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238)
    (hstk : ∀ b a, Stk B a → IsRw (S b).mem a) (hstkI : ∀ a, Stk B a → ¬ InImage a)
    {G Lw Nv : BitVec 64} (h0 : ∀ b, (S b).regs.read 0#5 = G) (h1 : ∀ b, (S b).regs.read 1#5 = Lw)
    (h2 : ∀ b, (S b).regs.read 2#5 = Nv) (h3 : ∀ b, (S b).regs.read 3#5 = 1#64)
    (h30 : ∀ b, (S b).regs.read 30#5 = 0x100d104#64)
    (h5 : (S false).regs.read 5#5 = (S true).regs.read 5#5)
    (hpe : ∀ a, (S false).mem.perm a = (S true).mem.perm a)
    (hve : ∀ a, (S false).mem.vmMeta a = (S true).mem.vmMeta a)
    (hph : (S false).physMemAvail = (S true).physMemAvail)
    (hGa : G.toNat % 4096 = 0) (hGt : G.toNat + Lw.toNat ≤ 2 ^ 48)
    (hN0 : 0 < Nv.toNat) (hNl : Nv.toNat ≤ 2 ^ 48) (hNa : Nv.toNat % 4096 = 0)
    (hL0 : 0 < Lw.toNat) (hLa : Lw.toNat % 4096 = 0)
    (hrw : ∀ b, ∀ i < Lw.toNat, (S b).mem.perm (G + BitVec.ofNat 64 i) = some .rw)
    (han : ∀ b, ∀ i < Lw.toNat, (S b).mem.isAnon (G + BitVec.ofNat 64 i) = true)
    (hphb : ∀ b, Nv.toNat ≤ (S b).physMemAvail + Lw.toNat)
    (hstkG : ∀ a, Stk B a → ¬ (a - G).toNat < Lw.toNat)
    (htp : ∀ b, (S b).tpidrEl0 = tpAddr) (hEr : ∀ b, Q772.RwN (S b).mem errnoAddr 4)
    (H : ∀ U : Bool → State, (∀ b, WO (S b) (U b) B) →
      (U false).regs.read 0#5 = (U true).regs.read 0#5 →
      ((∃ w : BitVec 32, ∀ b, (U b).regs.read 0#5 = 0xffffffffffffffff#64 ∧ (U b).os = (S b).os ∧
          Q772.Wrote (Stk B) ((S b).mem.write32 errnoAddr w) (U b).mem) ∨
       (∀ b, ValidMmapAddr ((S b).mem.unmapNonFrozen G Lw.toNat) ((U b).regs.read 0#5) Nv.toNat ∧
          (U b).os = { (S b).os with physMemAvail := (S b).physMemAvail + Lw.toNat - Nv.toNat } ∧
          Q772.Wrote (Stk B) ((S b).mem.remapRw G Lw.toNat ((U b).regs.read 0#5) Nv.toNat)
            (U b).mem)) →
      TR k s U Q) :
    TR k s S Q := by
  obtain ⟨X, hX⟩ : ∃ X, B - 0x90#64 = X := ⟨_, rfl⟩
  have hXn : X.toNat = B.toNat - 0x90 := by
    rw [← hX, BitVec.toNat_sub]; have := B.isLt; simp; omega
  have hXF : B + 0xffffffffffffff90#64 = X + 0x20#64 := by rw [← hX]; bv_omega
  have hX20 : X + 0x20#64 + 0xffffffffffffffe0#64 = X := by bv_omega
  have hX90 : X + 0x20#64 + 0x70#64 = B := by rw [← hX]; bv_omega
  have hdit : ∀ b, (S b).dit = true := fun b => (hg b).2.2
  have hrun : ∀ b, (S b).status = .Running := fun b => (hg b).2.1
  -- the stack slots
  have sl : ∀ (o : Nat), o + 8 ≤ 0x90 → (X + BitVec.ofNat 64 o).toNat = B.toNat - 0x90 + o := by
    intro o ho; rw [BitVec.toNat_add, hXn, BitVec.toNat_ofNat]; have := B.isLt
    rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]; omega
  have stS : ∀ (y : BitVec 64) (o : Nat), y = X + BitVec.ofNat 64 o → o + 8 ≤ 0x90 →
      Q772.InSet (Stk B) y 8 :=
    fun y o hy ho => stkSet hB y (0x90 - o) 8 (by rw [hy, ← hX]; bv_omega) (by omega) (by omega)
  have stR : ∀ b (y : BitVec 64) (o : Nat), y = X + BitVec.ofNat 64 o → o + 8 ≤ 0x90 →
      Q772.RwN (S b).mem y 8 :=
    fun b y o hy ho => stkA hB (hstk b) y (0x90 - o) 8 (by rw [hy, ← hX]; bv_omega) (by omega) (by omega)
  have WA : ∀ b, Q772.Wrote (Stk B) (S b).mem (wm3 (S b) (X + 0x20#64)) := fun b => by
    unfold wm3 wm2 wm1
    refine Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.w64 _ (stS _ 0x20 rfl (by omega))
      (stR b _ 0x20 rfl (by omega))) _ _ (stS _ 0x28 (by bv_omega) (by omega))
      (stR b _ 0x28 (by bv_omega) (by omega))) _ _ (stS _ 0x30 (by bv_omega) (by omega))
      (stR b _ 0x30 (by bv_omega) (by omega))) _ _ (stS _ 0x88 (by bv_omega) (by omega))
      (stR b _ 0x88 (by bv_omega) (by omega))
  have cA : ∀ b, Q772.Code (wm3 (S b) (X + 0x20#64)) := fun b => by
    unfold wm3 wm2 wm1
    exact Q772.code_write64 _ (Q772.code_write64 _ (Q772.code_write64 _ (Q772.code_write64 _ (hg b).1
      (stR b _ 0x20 rfl (by omega))) (Q772.rwN_write64 _ _ (stR b _ 0x28 (by bv_omega) (by omega))))
      (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (stR b _ 0x30 (by bv_omega) (by omega)))))
      (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
        (stR b _ 0x88 (by bv_omega) (by omega)))))
  refine wrapA hg hpc hspB hB hal hlt hstk h2 (by omega) h3 hXF ?_
  have gA : Q772.Good (fun b => a12 (S b) (X + 0x20#64)) := fun b => ⟨cA b, hrun b, hdit b⟩
  have r0A : ∀ b, (a12 (S b) (X + 0x20#64)).regs.read 0#5 = G := fun b => by
    show (wR12 _ _).read 0#5 = _; rw [wR12_lo _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0 b
  have r1A : ∀ b, (a12 (S b) (X + 0x20#64)).regs.read 1#5 = Lw := fun b => by
    show (wR12 _ _).read 1#5 = _; rw [wR12_lo _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1 b
  have r2A : ∀ b, (a12 (S b) (X + 0x20#64)).regs.read 2#5 = Nv := fun b => by
    show (wR12 _ _).read 2#5 = _; rw [wR12_lo _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2 b
  have rwA : ∀ b, ∀ i < Lw.toNat, (a12 (S b) (X + 0x20#64)).mem.perm (G + BitVec.ofNat 64 i) = some .rw :=
    fun b i hi => ((WA b).perm _).trans (hrw b i hi)
  have anA : ∀ b, ∀ i < Lw.toNat, (a12 (S b) (X + 0x20#64)).mem.isAnon (G + BitVec.ofNat 64 i) = true :=
    fun b i hi => (Q812X3.isAnon_congr ((WA b).vm _)).trans (han b i hi)
  have O := fun b => mremap_out (Q812Sv.k_mremap hk (a12 (S b) (X + 0x20#64)) (wR12_8 _ _)) (r0A b) (r1A b)
    (r2A b) (wR12_3 _ _) hGa hGt hN0 hNl hNa hL0 hLa (rwA b) (anA b) (hphb b)
  have hrunK : (k (a12 (S false) (X + 0x20#64))).status = .Running := by
    rcases O false with h | h | ⟨nb, -, h⟩ <;> rw [h] <;> exact hrun false
  have hpv : PlacementView (a12 (S false) (X + 0x20#64)) (a12 (S true) (X + 0x20#64)) := by
    refine ⟨fun i hi => ?_, fun a => ?_, fun a => ?_, hph, (hrun false).trans (hrun true).symm⟩
    · show (wR12 _ _).read i = (wR12 _ _).read i
      have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 ∨ i = 8#5 := by
        have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 ∨
          i.toNat = 8 := by omega
        rcases this with h | h | h | h | h | h | h
        · exact Or.inl (BitVec.eq_of_toNat_eq h)
        · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
        · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))))))
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (r0A false).trans (r0A true).symm
      · exact (r1A false).trans (r1A true).symm
      · exact (r2A false).trans (r2A true).symm
      · rw [wR12_3, wR12_3]
      · rw [wR12_4, wR12_4]
      · rw [wR12_lo _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
          wR12_lo _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h5
      · rw [wR12_8, wR12_8]
    · show (wm3 _ _).perm a = (wm3 _ _).perm a
      rw [(WA false).perm, (WA true).perm]; exact hpe a
    · show (wm3 _ _).vmMeta a = (wm3 _ _).vmMeta a
      rw [(WA false).vm, (WA true).vm]; exact hve a
  refine Q812Sv.stMremap hk gA (fun _ => rfl) hra (fun b => by
      show (X + 0x20#64).toNat ≤ _; rw [sl 0x20 (by omega)]; have := hlt b; omega)
    (fun b => wR12_8 _ _) hpv hrunK (fun T hT hm hsr hpcT hx0 => ?_)
  have hTk : ∀ b, (T b).regs.read 0#5 = (k (a12 (S b) (X + 0x20#64))).regs.read 0#5 := fun b => by
    rw [hT b]; rfl
  obtain ⟨r, hr⟩ : ∃ r, (T false).regs.read 0#5 = r := ⟨_, rfl⟩
  have hTr : ∀ b, (T b).regs.read 0#5 = r := fun b => by
    cases b
    · exact hr
    · exact hx0.symm.trans hr
  have gT : Q772.Good T := fun b => by
    refine ⟨?_, ?_, ?_⟩
    · rw [hT b]; exact code_wrap (cA b)
    · rw [(hsr b).status]; exact hrun b
    · rw [(hsr b).dit]; exact hdit b
  have spT : ∀ b, (T b).sp = X + 0x20#64 := fun b => (hsr b).sp
  have halF : (X + 0x20#64).toNat % 16 = 0 := by
    rw [sl 0x20 (by omega)]; omega
  have hFl : ∀ b, (X + 0x20#64).toNat < (s b).sp.toNat := fun b => by
    rw [sl 0x20 (by omega)]; have := hlt b; omega
  have hXl : ∀ b, X.toNat < (s b).sp.toNat := fun b => by rw [hXn]; have := hlt b; omega
  have hX3 : ∀ b, (X + 0x20#64 + 0x70#64).toNat < (s b).sp.toNat := fun b => by rw [hX90]; exact hlt b
  have e8 : X + 0x20#64 + 8#64 = X + BitVec.ofNat 64 0x28 := by bv_omega
  have e16 : X + 0x20#64 + 16#64 = X + BitVec.ofNat 64 0x30 := by bv_omega
  have rT20 : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≠ 29 → i.toNat ≠ 30 → (T b).regs.read i = (S b).regs.read i :=
    fun b i h1 h2 h3 => by
      rw [(hsr b).regs i (ne_of_toNat (by simp; omega))]
      exact wR12_lo _ _ _ (ne_of_toNat (by simp; omega)) (ne_of_toNat (by simp; omega))
        (ne_of_toNat (by simp; omega)) (ne_of_toNat (by simp; omega)) (ne_of_toNat (by simp; omega))
  by_cases hre : r = -ENOMEM ∨ r = EFAULT_RET
  · -- the error return
    have hkF : ∀ b, k (a12 (S b) (X + 0x20#64)) = ((a12 (S b) (X + 0x20#64)).writeReg64 .x0 r).advancePC := by
      intro b
      have e := hTk b
      rw [hTr b] at e
      rcases O b with h | h | ⟨nb, hv, h⟩
      · rw [h, rd0_adv] at e; rw [h, e]
      · rw [h, rd0_adv] at e; rw [h, e]
      · rw [h, rd0_adv'] at e
        have := hv.2.2.2.2.1
        rw [e] at hre
        unfold USER_VA_LIMIT at this
        rcases hre with h' | h'
        · exact absurd (by rw [h'] at this; omega) errno_ne_one.1
        · exact absurd (by rw [h'] at this; omega) errno_ne_one.2
    have mT : ∀ b, (T b).mem = wm3 (S b) (X + 0x20#64) := fun b => by
      rw [hT b]; exact wrap_mem_self (by rw [hkF b]; rfl)
    have osT : ∀ b, (T b).os = (S b).os := fun b => by rw [hT b, hkF b]; rfl
    have rT : ∀ b (y : BitVec 64) (o : Nat), y = X + BitVec.ofNat 64 o → o + 8 ≤ 0x90 →
        Q772.RwN (T b).mem y 8 := fun b y o hy ho => by
      rw [mT b]; exact (WA b).rwN (stR b y o hy ho)
    have tpT : ∀ b, (T b).tpidrEl0 = tpAddr := fun b => by rw [(hsr b).tp]; exact htp b
    refine wB0 gT hpcT spT hX20 halF hFl hXl (fun b => rT b X 0 (by simp) (by omega))
      (fun b => rT b _ 8 rfl (by omega)) (fun b => rT b _ 16 rfl (by omega)) ?_
    refine wBF gT spT hX20 halF hXl (fun b => hFl b) hX3 (fun b => rT b X 0 (by simp) (by omega))
      (fun b => rT b _ 8 rfl (by omega)) (fun b => rT b _ 16 rfl (by omega))
      (fun b => rT b _ 0x20 rfl (by omega)) (fun b => rT b _ 0x28 e8 (by omega))
      (fun b => rT b _ 0x30 e16 (by omega)) (fun b => by rw [mT b]; exact (WA b).rwN (hEr b))
      (fun y hy => apart_errno hstkI (by
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · exact stS _ 0 (by simp) (by omega)
        · exact stS _ 8 rfl (by omega)
        · exact stS _ 16 rfl (by omega)
        · exact stS _ 0x20 rfl (by omega)
        · exact stS _ 0x28 e8 (by omega)
        · exact stS _ 0x30 e16 (by omega)))
      (fun b => by rw [mT b, wm3_r8]; exact h30 b) tpT hTr hre ?_
    have e1 : ∀ b, (cR14 (T b) X).read 1#5 = errnoAddr := fun b => by
      unfold cR14 cR13 cR12 cR10 cR9
      rw [rd_wr, if_neg (by decide), rd_wr, if_neg (by decide), rd_wr, if_pos (by decide), rd_wr,
        if_pos (by decide), rd_wr, if_pos (by decide), tpT b, errno_tp]
    have e19 : ∀ b, (cR14 (T b) X).read 19#5 =
        BitVec.setWidth 64 (-BitVec.setWidth 32 r) := fun b => by
      unfold cR14 cR13 cR12 cR10 cR9 cR8 bR6 bR4 bR1
      simp only [rd_wr]
      rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide),
        if_neg (by decide)]
      rw [hTr b]
    have WB : ∀ b, Q772.Wrote (Stk B) (S b).mem (bm2 (T b) X) := fun b => by
      unfold bm2 bm1
      rw [mT b]
      exact Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (WA b) _ _
        (stS _ 0 (by simp) (by omega)) (stR b _ 0 (by simp) (by omega))) _ _ (stS _ 8 rfl (by omega))
        (stR b _ 8 rfl (by omega))) _ _ (stS _ 16 rfl (by omega)) (stR b _ 16 rfl (by omega))
    have rdE : ∀ b (y : BitVec 64), Q772.InSet (Stk B) y 8 →
        (cm15 (T b) X).read64 y = (bm2 (T b) X).read64 y := fun b y hy => by
      unfold cm15; rw [e1 b]; exact Q772.read64_write32_apart _ _ _ _ (apart_errno hstkI hy)
    refine H (fun b => t6 (c16 (T b) X)) (fun b => wo_t6 (X := X) rfl hX90 ?_ ?_ (h30 b) (fun i h1 h2 h3 => ?_)
      ((hsr b).status.trans (hrun b)) (hsr b).vregs (hsr b).dit (hsr b).tp (hsr b).fpsr (hsr b).excl)
      ?_ (Or.inl ⟨BitVec.setWidth 32 (BitVec.setWidth 64 (-BitVec.setWidth 32 r)), fun b => ⟨?_, ?_, ?_⟩⟩)
    · show (cm15 (T b) X).read64 _ = _
      rw [rdE b _ (stS _ 0x30 e16 (by omega)), bm2_hi _ _ _ 0x30#64 (by bv_omega) (by decide) (by decide),
        mT b, wm3_r16]
    · show (cm15 (T b) X).read64 _ = _
      rw [rdE b _ (stS _ 0x20 rfl (by omega)), bm2_hi _ _ _ 0x20#64 (by bv_omega) (by decide) (by decide),
        mT b, wm3_r0]
    · show (cR14 (T b) X).read i = _
      unfold cR14 cR13 cR12 cR10 cR9 cR8 bR6 bR4 bR1
      simp only [rd_wr]
      rw [if_neg (ne_of_toNat (by simp; omega)), if_neg (ne_of_toNat (by simp; omega)),
        if_neg (ne_of_toNat (by simp; omega)), if_neg (ne_of_toNat (by simp; omega)),
        if_neg (ne_of_toNat (by simp; omega)), if_neg (ne_of_toNat (by simp; omega)),
        if_neg (ne_of_toNat (by simp; omega)), if_neg (ne_of_toNat (by simp; omega)),
        if_neg (ne_of_toNat (by simp; omega))]
      exact rT20 b i h1 h2 h3
    · show (cR14 (T false) X).read 0#5 = (cR14 (T true) X).read 0#5
      unfold cR14; rw [rd_wr, rd_wr, if_pos (by decide), if_pos (by decide)]
    · show (cR14 (T b) X).read 0#5 = _
      unfold cR14; rw [rd_wr, if_pos (by decide)]
    · exact osT b
    · show Q772.Wrote (Stk B) _ (cm15 (T b) X)
      unfold cm15; rw [e1 b, e19 b]
      exact wrote_w32c (WB b) _ _
  · -- the move
    have hkS : ∀ b, ValidMmapAddr ((a12 (S b) (X + 0x20#64)).mem.unmapNonFrozen G Lw.toNat) r Nv.toNat ∧
        k (a12 (S b) (X + 0x20#64)) = ((((a12 (S b) (X + 0x20#64)).setMem
          ((a12 (S b) (X + 0x20#64)).mem.remapRw G Lw.toNat r Nv.toNat)).setPhysMemAvail
          ((a12 (S b) (X + 0x20#64)).physMemAvail + Lw.toNat - Nv.toNat)).writeReg64 .x0 r).advancePC := by
      intro b
      have e := hTk b
      rw [hTr b] at e
      rcases O b with h | h | ⟨nb, hv, h⟩
      · rw [h, rd0_adv] at e; exact absurd (Or.inl e) hre
      · rw [h, rd0_adv] at e; exact absurd (Or.inr e) hre
      · rw [h, rd0_adv'] at e; subst e; exact ⟨hv, h⟩
    have mT : ∀ b, (T b).mem = (wm3 (S b) (X + 0x20#64)).remapRw G Lw.toNat r Nv.toNat := fun b => by
      rw [hT b]; exact wrap_mem_remap (by rw [(hkS b).2]; rfl)
    have vS : ∀ b, ValidMmapAddr ((S b).mem.unmapNonFrozen G Lw.toNat) r Nv.toNat := fun b =>
      vma_congr (fun a => (WA b).perm a) (hkS b).1
    have stG : ∀ (y : BitVec 64) (o : Nat), y = X + BitVec.ofNat 64 o → o + 8 ≤ 0x90 → ∀ i, i < 8 →
        Stk B (y + BitVec.ofNat 64 i) := fun y o hy ho i hi => stS y o hy ho i hi
    have rT : ∀ b (y : BitVec 64) (o : Nat), y = X + BitVec.ofNat 64 o → o + 8 ≤ 0x90 →
        Q772.RwN (T b).mem y 8 := fun b y o hy ho i hi => by
      rw [mT b]
      exact isRw_remap (hkS b).1 ((WA b).isRw (hstk b _ (stG y o hy ho i hi))) (hstkG _ (stG y o hy ho i hi))
    have rdT : ∀ b (y : BitVec 64) (o : Nat), y = X + BitVec.ofNat 64 o → o + 8 ≤ 0x90 →
        (T b).mem.read64 y = (wm3 (S b) (X + 0x20#64)).read64 y := fun b y o hy ho => by
      rw [mT b]
      exact Q772.read64_congr (P := fun a => Stk B a)
        (fun a ha => rd8_remap (hkS b).1 ((WA b).isRw (hstk b _ ha)) (hstkG _ ha)) y (stG y o hy ho)
    have hHI : ∀ b, ((T b).regs.read 0#5).toNat + 4096 < 2 ^ 64 := fun b => by
      rw [hTr b]; have := (vS b).2.2.2.2.1; unfold USER_VA_LIMIT at this; omega
    refine wB0 gT hpcT spT hX20 halF hFl hXl (fun b => rT b X 0 (by simp) (by omega))
      (fun b => rT b _ 8 rfl (by omega)) (fun b => rT b _ 16 rfl (by omega)) ?_
    refine wBS gT spT hX20 halF hXl (fun b => hFl b) hX3 (fun b => rT b X 0 (by simp) (by omega))
      (fun b => rT b _ 8 rfl (by omega)) (fun b => rT b _ 16 rfl (by omega))
      (fun b => rT b _ 0x20 rfl (by omega)) (fun b => rT b _ 0x28 e8 (by omega))
      (fun b => rT b _ 0x30 e16 (by omega))
      (fun b => by rw [rdT b _ 0x28 e8 (by omega), wm3_r8]; exact h30 b) hHI ?_
    have WB : ∀ b, Q772.Wrote (Stk B) ((S b).mem.remapRw G Lw.toNat r Nv.toNat) (bm2 (T b) X) := fun b => by
      have W0 : Q772.Wrote (Stk B) ((S b).mem.remapRw G Lw.toNat r Nv.toNat) (T b).mem := by
        rw [mT b]
        exact remap_congr (fun a => (WA b).perm a) (fun a => (WA b).vm a) (fun a ha => (WA b).rd a ha) hstkG
      have rS : ∀ (y : BitVec 64) (o : Nat), y = X + BitVec.ofNat 64 o → o + 8 ≤ 0x90 →
          Q772.RwN ((S b).mem.remapRw G Lw.toNat r Nv.toNat) y 8 := fun y o hy ho i hi =>
        isRw_remap (vS b) (hstk b _ (stG y o hy ho i hi)) (hstkG _ (stG y o hy ho i hi))
      unfold bm2 bm1
      exact Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' W0 _ _
        (stS _ 0 (by simp) (by omega)) (rS _ 0 (by simp) (by omega))) _ _ (stS _ 8 rfl (by omega))
        (rS _ 8 rfl (by omega))) _ _ (stS _ 16 rfl (by omega)) (rS _ 16 rfl (by omega))
    have x0U : ∀ b, (t6 (b7 (T b) X)).regs.read 0#5 = r := fun b => by
      show (((((((bR6 (T b) X).write 19 _).write 29 _).write 30 _).write 19 _).write 29 _).write 30 _).read 0#5 = r
      unfold bR6 bR4 bR1
      simp only [rd_wr]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide)]
      exact hTr b
    refine H (fun b => t6 (b7 (T b) X)) (fun b => wo_t6 (X := X) rfl hX90 ?_ ?_ (h30 b) (fun i h1 h2 h3 => ?_)
      ((hsr b).status.trans (hrun b)) (hsr b).vregs (hsr b).dit (hsr b).tp (hsr b).fpsr (hsr b).excl)
      ((x0U false).trans (x0U true).symm) (Or.inr fun b => ⟨by rw [x0U b]; exact vS b, ?_, ?_⟩)
    · show (bm2 (T b) X).read64 _ = _
      rw [bm2_hi _ _ _ 0x30#64 (by bv_omega) (by decide) (by decide), rdT b _ 0x30 e16 (by omega), wm3_r16]
    · show (bm2 (T b) X).read64 _ = _
      rw [bm2_hi _ _ _ 0x20#64 (by bv_omega) (by decide) (by decide), rdT b _ 0x20 rfl (by omega), wm3_r0]
    · show (bR6 (T b) X).read i = _
      unfold bR6 bR4 bR1
      simp only [rd_wr]
      rw [if_neg (ne_of_toNat (by simp; omega)), if_neg (ne_of_toNat (by simp; omega)),
        if_neg (ne_of_toNat (by simp; omega))]
      exact rT20 b i h1 h2 h3
    · show (T b).os = _
      rw [hT b, (hkS b).2]; rfl
    · rw [x0U b]; exact WB b

end Q812R4S

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the `mremap` path's representation facts

The values the `mremap` path (`0x100d060`, size class 63, `n > 131051` and beyond the mapping's
room) computes from the decoded group (`ReallocL`: `P` the block, `M` the meta, `F` its 64-bit
word at `M + 0x20`, `W` the header's group offset, `hb` the header byte):

* `mBs` = `P - start` (`base`), `mX` = `n + 4115 + base`, `mNd` = `mX & -4096` (`needed`),
  `mLw` = `F & -4096` (`maplen * 4096`), `mF2` = `F` with `maplen := needed / 4096`;
* after the move to `nw` (or no move, `nw` the group's base, when `maplen * 4096 = needed`), with
  `m1` the memory then: `mM3` the memory after `g->mem = nw; g->maplen = …; *end = 0`, where
  `p' = nw + 16 + base`, `end = nw + 16 + (needed - 20)`, and `set_size(p', end, n)` gives
  `ssMem (mM3 …) p' end n (needed - 20 - base) hb`.

`MRF`: the facts the stepping needs before the call (the old mapping, the new size, the physical
budget) and, for either outcome, after it (the new memory's bytes, the block fresh, the copy, the
footprint, `MInv_v4` for the list with `e` replaced by `(p', n)`).

The facts are proved in `Realloc4Y` (`mrFacts'`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V4

def mBs (P : BitVec 64) (W : BitVec 16) (hb : BitVec 8) (F : BitVec 64) (F8 : BitVec 8) (U : BitVec 16) :
    BitVec 64 := P - sAddr P W hb F F8 U

def mX (n bs : BitVec 64) : BitVec 64 := n + 4115#64 + bs

def mNd (x : BitVec 64) : BitVec 64 := x &&& 0xfffffffffffff000#64

def mLw (F : BitVec 64) : BitVec 64 := F &&& 0xfffffffffffff000#64

def mF2 (F x : BitVec 64) : BitVec 64 := F &&& 4095#64 ||| (x >>> 12 &&& 4503599627370495#64) <<< 12

/-- `g->mem = nw; g->maplen = needed / 4096; *end = 0` on `m1`. -/
def mM3 (m1 : Memory) (M F nw x : BitVec 64) : Memory :=
  ((m1.write64 (M + 0x10#64) nw).write64 (M + 0x20#64) (mF2 F x)).write8
    (nw + 16#64 + (mNd x - 20#64)) 0#8

/-- The memory after `set_size`. -/
def mFin (m1 : Memory) (M F nw x bs : BitVec 64) (n : Nat) (hb : BitVec 8) : Memory :=
  ssMem (mM3 m1 M F nw x) (nw + 16#64 + bs) (nw + 16#64 + (mNd x - 20#64)) n (mNd x - 20#64 - bs).toNat hb

/-- `E` with memory `m` and physical budget `ph`. -/
def mSt (E : State) (m : Memory) (ph : Nat) : State :=
  { E with
    mem := m
    os := { E.os with physMemAvail := ph } }

/-- The memory at `0x100d080` after the `mremap` path's call (or its skip), in run `E`. -/
def MCase (E : State) (G Lw Nd nw : BitVec 64) (m1 : Memory) (ph : Nat) : Prop :=
  (Lw = Nd ∧ nw = G ∧ m1 = E.mem ∧ ph = E.physMemAvail) ∨
  (Lw ≠ Nd ∧ ValidMmapAddr (E.mem.unmapNonFrozen G Lw.toNat) nw Nd.toNat ∧
    m1 = E.mem.remapRw G Lw.toNat nw Nd.toNat ∧ ph = E.physMemAvail + Lw.toNat - Nd.toNat)

/-- The facts after the call, for the new base `nw` and memory `m1`, that survive writes to
`others` (the wrapper's stack bytes). -/
structure MRQ (env : HeapEnv) (p : HeapArgs) (E : State) (e : BitVec 64 × Nat) (M F : BitVec 64)
    (hb : BitVec 8) (bs x nw : BitVec 64) (m1 : Memory) (ph : Nat) : Prop where
  r20 : m1.read64 (M + 0x20#64) = F ∧ m1.canRead (M + 0x20#64) 8 = true
  w10 : Q772.RwN m1 (M + 0x10#64) 8
  w20 : Q772.RwN m1 (M + 0x20#64) 8
  we : IsRw ((m1.write64 (M + 0x10#64) nw).write64 (M + 0x20#64) (mF2 F x))
    (nw + 16#64 + (mNd x - 20#64))
  ssw : SSRw (mM3 m1 M F nw x) (nw + 16#64 + bs) (nw + 16#64 + (mNd x - 20#64)) p.req
    (mNd x - 20#64 - bs).toNat
  hdr : (mM3 m1 M F nw x).read8 (nw + 16#64 + bs - 3#64) = hb ∧
    (mM3 m1 M F nw x).canRead (nw + 16#64 + bs - 3#64) 1 = true
  fb : FreshBlock env.others (p.L.eraseIdx p.idx)
    (mFin m1 M F nw x bs p.req hb) (nw + 16#64 + bs) p.req
  cp : ∀ j < min e.2 p.req,
    (mFin m1 M F nw x bs p.req hb).read8 (nw + 16#64 + bs + BitVec.ofNat 64 j) =
    E.mem.read8 (e.1 + BitVec.ofNat 64 j)
  mi : MInv_v4 env (p.L.eraseIdx p.idx ++ [(nw + 16#64 + bs, p.req)]) p.R
    (p.b - mallocPhysCost p.req + freePhysRefund e.2)
    (p.n - mapCountCost p.req + mapCountCost e.2) (p.t - mapByteCost p.req + mapByteCost e.2)
    (mSt E (mFin m1 M F nw x bs p.req hb) ph)
  /-- The meta's `maplen` word and the header byte are allocator-owned. -/
  ns20 : ∀ i < 8, ¬ env.others (M + 0x20#64 + BitVec.ofNat 64 i)
  nsh : ¬ env.others (nw + 16#64 + bs - 3#64)
  /-- The new block's arithmetic (`end - p' ≥ n`, the slack below `2^31`, `p'` above 3, no wrap). -/
  nNA : p.req ≤ (mNd x - 20#64 - bs).toNat
  nr : (mNd x - 20#64 - bs).toNat - p.req < 2 ^ 31
  nP : 3 ≤ (nw + 16#64 + bs).toNat
  nPA : (nw + 16#64 + bs).toNat + (mNd x - 20#64 - bs).toNat < 2 ^ 64

/-- `MRQ` and the footprint: every byte whose permission, VM metadata or value `mFin` changes from
`E`'s is off the image, off `others`, and off the live blocks other than `e`. -/
structure MRP (env : HeapEnv) (p : HeapArgs) (E : State) (e : BitVec 64 × Nat) (M F : BitVec 64)
    (hb : BitVec 8) (bs x nw : BitVec 64) (m1 : Memory) (ph : Nat) : Prop
    extends MRQ env p E e M F hb bs x nw m1 ph where
  fp : ∀ a, (mFin m1 M F nw x bs p.req hb).perm a ≠ E.mem.perm a ∨
    (mFin m1 M F nw x bs p.req hb).vmMeta a ≠ E.mem.vmMeta a ∨
    (mFin m1 M F nw x bs p.req hb).read8 a ≠ E.mem.read8 a →
    ¬ InImage a ∧ ¬ env.others a ∧ (¬ InLive p.L a ∨ InRange e.1 e.2 a)

/-- The `mremap` path's facts. -/
structure MRF (env : HeapEnv) (p : HeapArgs) (E : State) (e : BitVec 64 × Nat) (G M F : BitVec 64)
    (hb : BitVec 8) (bs : BitVec 64) : Prop where
  gA : G.toNat % 4096 = 0
  gT : G.toNat + (mLw F).toNat ≤ 2 ^ 48
  l0 : 0 < (mLw F).toNat
  bsl : bs.toNat + p.req + 4115 < 2 ^ 48
  rw : ∀ i < (mLw F).toNat, E.mem.perm (G + BitVec.ofNat 64 i) = some .rw
  an : ∀ i < (mLw F).toNat, E.mem.isAnon (G + BitVec.ofNat 64 i) = true
  own : ∀ a, (a - G).toNat < (mLw F).toNat →
    ¬ env.others a ∧ ¬ InImage a ∧ (¬ InLive p.L a ∨ InRange e.1 e.2 a)
  ph : (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat ≤ E.physMemAvail + (mLw F).toNat
  post : ∀ nw m1 ph, MCase E G (mLw F) (mNd (mX (BitVec.ofNat 64 p.req) bs)) nw m1 ph →
    MRP env p E e M F hb bs (mX (BitVec.ofNat 64 p.req) bs) nw m1 ph

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the `mremap` path's success tail (`0x100d080`–`0x100d0ec`)

After the call (or its skip) with `x0 = nw ≠ -1`: `g->mem = nw`, `g->maplen = needed / 4096`,
`*end = 0`, `set_size(p', end, n)`, to the epilogue `0x100d0ec` with `x20 = p'`. The base state
takes the stores: at the end it is the base with memory `mFin`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V4

open Q812C (LC upd rd_wr TR cst fsub64 fsub32)
open Q812Re (RV stW stF stWF stB stBt stBn stL stS wE LC.w tr8 tr32 tr8_0 m3 m4 m5 x_b t_neg32
  t_cmp32i sx_neg addr_neg rd8_w8 cr_w8 rd8_w32 cr_w32 w32_addr a54 ne_P3)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem t_add32 (u : State) (d n m : BitVec 5) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (hy : u.regs.read m = BitVec.ofNat 64 c)
    (h : a + c < 2 ^ 32)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a + c)), pc := u.pc + 4#64 } := by
  simp [execAddSubShift, hd, hn, hm, hx, hy, Q812Re.awc32_add]
  congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

theorem t_subs32b (u : State) (d n m : BitVec 5) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (hy : u.regs.read m = BitVec.ofNat 64 c)
    (hca : c ≤ a) (ha : a < 2 ^ 64) (hd' : a - c < 2 ^ 32)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .SUBS (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a - c)),
               pstate := fsub32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c), pc := u.pc + 4#64 } := by
  simp [execAddSubShift, hd, hn, hm, hx, hy, Q812Re.awc32_res, fsub32]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem fz32b (a c : Nat) (hca : c ≤ a) (ha : a < 2 ^ 64) (hd : a - c < 2 ^ 32) :
    (fsub32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c)).z = decide (a = c) := by
  have e := Q812Re.awc32_res ((BitVec.ofNat 64 a).setWidth 32) ((BitVec.ofNat 64 c).setWidth 32)
  have : (fsub32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c)).z =
      ((AddWithCarry32 ((BitVec.ofNat 64 a).setWidth 32) (~~~((BitVec.ofNat 64 c).setWidth 32)) true).1
        == 0#32) := rfl
  rw [this, e]
  by_cases h : a = c
  · subst h; simp
  · have : ¬ ((BitVec.ofNat 64 a).setWidth 32 - (BitVec.ofNat 64 c).setWidth 32 = 0#32) := by
      intro h'
      have := congrArg BitVec.toNat h'
      simp [BitVec.toNat_sub] at this
      omega
    rw [show ((BitVec.ofNat 64 a).setWidth 32 - (BitVec.ofNat 64 c).setWidth 32 == 0#32) = false from
      beq_eq_false_iff_ne.mpr this]
    simp [h]

theorem c_eq_cmn1 (x : BitVec 64) (h : x ≠ 0xffffffffffffffff#64) :
    ConditionHolds .EQ (AddWithCarry64 x 1#64 false).2 = false := by
  have e : (AddWithCarry64 x 1#64 false).2.z = ((AddWithCarry64 x 1#64 false).1 == 0#64) := rfl
  simp only [ConditionHolds, e, Q812W2.addWC_add]
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h'; apply h; bv_omega

theorem c_eq_cmn1T : ConditionHolds .EQ (AddWithCarry64 0xffffffffffffffff#64 1#64 false).2 = true := by
  decide

theorem t_ubfiz' (u : State) :
    execInstPure (.bitfield .W32 .UBFM (.gpr 24#5) (.gpr 21#5) 27 2) u =
      { u with
        regs := u.regs.write 24#5 (BitVec.setWidth 64 ((BitVec.setWidth 32 (u.regs.read 21#5) &&& 7#32) <<< 5))
        pc := u.pc + 4#64 } := by
  simp

theorem t_movz24 (u : State) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr 24#5) 160#16 0) u =
      { u with regs := u.regs.write 24#5 160#64, pc := u.pc + 4#64 } := by
  simp [execMoveWide]

/-- `ldurb w0, [x20, #-3]; and w0, w0, #0x1f; add w24, w24, w0; strb w24, [x20, #-3]` at
`0x100d0dc`. -/
theorem msTail {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hT : ∀ b, RV (E b) (T b) 0x100d0dc#64 v dom (ps b)) {P : BitVec 64} {t : Nat} {hb : BitVec 8}
    (ht : t ≤ 5) (h20 : 20#5 ∈ dom ∧ v 20#5 = P) (h24 : 24#5 ∈ dom ∧ v 24#5 = BitVec.ofNat 64 (32 * t))
    (hhdr : ∀ b, (E b).mem.read8 (P - 3#64) = hb ∧ (E b).mem.canRead (P - 3#64) 1 = true)
    (hw : ∀ b, IsRw (E b).mem (P - 3#64))
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom' : List (BitVec 5)),
      (∀ b, RV (wE E .B8 (P - 3#64) (BitVec.ofNat 64 (hb.toNat % 32 + 32 * t)) b) (T b) 0x100d0ec#64
        w dom' (ps b)) → 20#5 ∈ dom' → w 20#5 = P → TR k s T Q) :
    TR k s T Q := by
  refine stL c hT 0xc0dc 0x100d0e0#64 .W32 .B8 0#5 (.UnscaledOffset (.gpr 20#5) 0xfffffffffffffffd#64)
    (P - 3#64) (BitVec.setWidth 64 hb) rfl
    (fun b => by simp [(hT b).rd 20#5 h20.1, h20.2, m3])
    (fun b => (hhdr b).2) (fun b => by simp [(hhdr b).1]) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xc0e0 0x100d0e4#64 (.logicalImm .W32 .AND (.gpr 0#5) (.gpr 0#5) 0x0000001f0000001f#64)
    0#5 (BitVec.ofNat 64 (hb.toNat % 32)) rfl
    (fun b => by simp [(hT b).rd 0#5 (by simp), upd, (hT b).pc]; rw [Q812C.v1]) (fun T hT => ?_)
  refine stW c hT 0xc0e4 0x100d0e8#64 (.addSubShift .W32 .ADD (.gpr 24#5) (.gpr 24#5) (.gpr 0#5) .LSL 0)
    24#5 (BitVec.ofNat 64 (hb.toNat % 32 + 32 * t)) rfl
    (fun b => by
      rw [t_add32 _ 24#5 24#5 0#5 (32 * t) (hb.toNat % 32)
        (by rw [(hT b).rd 24#5 (by simp [h24.1])]; simp [upd, h24.2]) (by rw [(hT b).rd 0#5 (by simp)]; simp [upd])
        (by omega) rfl rfl rfl, (hT b).pc, Nat.add_comm]; rfl)
    (fun T hT => ?_)
  have hc : ∀ b, Q772.Code ((E b).mem.writeSized .B8 (P - 3#64) (BitVec.ofNat 64 (hb.toNat % 32 + 32 * t))) :=
    fun b => Q772.code_write8 _ (c.code b) (hw b)
  refine stS c hT 0xc0e8 0x100d0ec#64 .B8 (.gpr 24#5) (.UnscaledOffset (.gpr 20#5) 0xfffffffffffffffd#64)
    (P - 3#64) (BitVec.ofNat 64 (hb.toNat % 32 + 32 * t)) rfl
    (fun b => by simp [(hT b).rd 20#5 (by simp [h20.1]), upd, h20.2, m3])
    (fun b => fun i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this; simpa using hw b)
    (fun b => by simp [(hT b).rd 24#5 (by simp)]) (fun T hT => ?_) (fun _ => rfl)
  exact H T _ _ hT (by simp [h20.1]) (by simp [upd, h20.2])

theorem x_addi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n + BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [hd, hn, Q812W2.addWC_add]

theorem x_subi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n - BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [hd, hn, Q812C.awc_sub]

theorem x_subr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n - u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execAddSubShift, hd, hn, hm, Q812C.awc_sub]

theorem x_addr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n + u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execAddSubShift, hd, hn, hm, Q812W2.addWC_add]

theorem x_lsr12 (u : State) :
    execInstPure (.bitfield .W64 .UBFM (.gpr 25#5) (.gpr 25#5) 12 63) u =
      { u with regs := u.regs.write 25#5 (u.regs.read 25#5 >>> 12), pc := u.pc + 4#64 } := by
  simp
  rw [if_pos (by decide)]

theorem x_bfi (u : State) :
    execInstPure (.bitfield .W64 .BFM (.gpr 2#5) (.gpr 25#5) 52 51) u =
      { u with
        regs := u.regs.write 2#5 (u.regs.read 2#5 &&& 4095#64 ||| (u.regs.read 25#5 &&& 4503599627370495#64) <<< 12)
        pc := u.pc + 4#64 } := by
  simp
  rw [if_neg (by decide)]

theorem x_andm (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .AND (.gpr d) (.gpr n) 0xfffffffffffff000#64) u =
      { u with regs := u.regs.write d (u.regs.read n &&& 0xfffffffffffff000#64), pc := u.pc + 4#64 } := by
  simp [execLogicalImm, hd, hn]

/-- The base state with memory `mFin` (after the path's and `set_size`'s stores). -/
def mE (E : Bool → State) (M F nw x bs : BitVec 64) (N : Nat) (hb : BitVec 8) : Bool → State :=
  fun b => { E b with mem := mFin (E b).mem M F nw x bs N hb }

/-- The success tail of the `mremap` path, `0x100d080`–`0x100d0ec`, with `x0 = nw ≠ -1`. -/
theorem msRun {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {p0 : Bool → Option PState}
    (hT : ∀ b, RV (E b) (T b) 0x100d080#64 v dom (p0 b))
    {nw bs M F x : BitVec 64} {N : Nat} {hb : BitVec 8}
    (h0 : 0#5 ∈ dom ∧ v 0#5 = nw) (hnw : nw ≠ 0xffffffffffffffff#64)
    (h20 : 20#5 ∈ dom ∧ v 20#5 = bs) (h21 : 21#5 ∈ dom ∧ v 21#5 = BitVec.ofNat 64 N)
    (h22 : 22#5 ∈ dom ∧ v 22#5 = M) (h24 : 24#5 ∈ dom ∧ v 24#5 = 0#64)
    (h25 : 25#5 ∈ dom ∧ v 25#5 = x) (h26 : 26#5 ∈ dom ∧ v 26#5 = mNd x)
    (hNA : N ≤ (mNd x - 20#64 - bs).toNat) (hr : (mNd x - 20#64 - bs).toNat - N < 2 ^ 31)
    (hP : 3 ≤ (nw + 16#64 + bs).toNat)
    (hPA : (nw + 16#64 + bs).toNat + (mNd x - 20#64 - bs).toNat < 2 ^ 64)
    (r20 : ∀ b, (E b).mem.read64 (M + 0x20#64) = F ∧ (E b).mem.canRead (M + 0x20#64) 8 = true)
    (w10 : ∀ b, Q772.RwN (E b).mem (M + 0x10#64) 8) (w20 : ∀ b, Q772.RwN (E b).mem (M + 0x20#64) 8)
    (we : ∀ b, IsRw (((E b).mem.write64 (M + 0x10#64) nw).write64 (M + 0x20#64) (mF2 F x))
      (nw + 16#64 + (mNd x - 20#64)))
    (ssw : ∀ b, SSRw (mM3 (E b).mem M F nw x) (nw + 16#64 + bs) (nw + 16#64 + (mNd x - 20#64)) N
      (mNd x - 20#64 - bs).toNat)
    (hdr : ∀ b, (mM3 (E b).mem M F nw x).read8 (nw + 16#64 + bs - 3#64) = hb ∧
      (mM3 (E b).mem M F nw x).canRead (nw + 16#64 + bs - 3#64) 1 = true)
    (H : ∀ (T : Bool → State) (w : BitVec 5 → BitVec 64) (dom' : List (BitVec 5))
      (ps' : Bool → Option PState),
      (∀ b, RV (mE E M F nw x bs N hb b) (T b) 0x100d0ec#64 w dom' (ps' b)) →
      20#5 ∈ dom' → w 20#5 = nw + 16#64 + bs → TR k s T Q) :
    TR k s T Q := by
  -- cmn x0, #1; b.eq (not taken)
  refine stF c hT 0xc080 0x100d084#64 (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 false)
    (AddWithCarry64 nw 1#64 false).2 rfl
    (fun b => by rw [Q812R4S.x_cmn1, (hT b).rd 0#5 h0.1, h0.2, (hT b).pc]; rfl) (fun T hT => ?_)
  refine stBn c hT 0xc084 .EQ 0xffffffffffffff00#64 0x100d088#64 rfl (c_eq_cmn1 nw hnw) (fun T hT => ?_)
  -- ldr x2, [x22, #0x20]
  refine stL c hT 0xc088 0x100d08c#64 .W64 .X64 2#5 (.Offset (.gpr 22#5) 0x20#64) (M + 0x20#64) F rfl
    (fun b => by simp [(hT b).rd 22#5 h22.1, h22.2]) (fun b => (r20 b).2)
    (fun b => by simp [(r20 b).1]) (fun T hT => ?_) (fun _ => rfl)
  -- add x1, x0, #16
  refine stW c hT 0xc08c 0x100d090#64 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 0#5) 0x010#12 false)
    1#5 (nw + 16#64) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hT b).rd 0#5 (by simp [h0.1]), (hT b).pc]; simp [upd, h0.2])
    (fun T hT => ?_)
  -- sub x26, x26, #20
  refine stW c hT 0xc090 0x100d094#64 (.addSubImm .W64 .SUB (.gpr 26#5) (.gpr 26#5) 0x014#12 false)
    26#5 (mNd x - 20#64) rfl
    (fun b => by rw [x_subi _ _ _ _ rfl rfl, (hT b).rd 26#5 (by simp [h26.1]), (hT b).pc]; simp [upd, h26.2])
    (fun T hT => ?_)
  -- lsr x25, x25, #12
  refine stW c hT 0xc094 0x100d098#64 (.bitfield .W64 .UBFM (.gpr 25#5) (.gpr 25#5) 12 63)
    25#5 (x >>> 12) rfl
    (fun b => by rw [x_lsr12, (hT b).rd 25#5 (by simp [h25.1]), (hT b).pc]; simp [upd, h25.2])
    (fun T hT => ?_)
  -- str x0, [x22, #0x10]
  have hc1 : ∀ b, Q772.Code ((E b).mem.writeSized .X64 (M + 0x10#64) nw) := fun b =>
    Q772.code_write64 _ (c.code b) (w10 b)
  refine stS c hT 0xc098 0x100d09c#64 .X64 (.gpr 0#5) (.Offset (.gpr 22#5) 0x10#64) (M + 0x10#64) nw rfl
    (fun b => by simp [(hT b).rd 22#5 (by simp [h22.1]), upd, h22.2])
    (fun b => w10 b)
    (fun b => by simp [(hT b).rd 0#5 (by simp [h0.1]), upd, h0.2]) (fun T hT => ?_) (fun _ => rfl)
  have c1 := LC.w c hc1
  -- sub x0, x26, x20
  refine stW c1 hT 0xc09c 0x100d0a0#64 (.addSubShift .W64 .SUB (.gpr 0#5) (.gpr 26#5) (.gpr 20#5) .LSL 0)
    0#5 (mNd x - 20#64 - bs) rfl
    (fun b => by
      rw [x_subr _ _ _ _ rfl rfl rfl, (hT b).rd 26#5 (by simp), (hT b).rd 20#5 (by simp [h20.1]), (hT b).pc]
      simp [upd, h20.2])
    (fun T hT => ?_)
  -- bfi x2, x25, #12, #52
  refine stW c1 hT 0xc0a0 0x100d0a4#64 (.bitfield .W64 .BFM (.gpr 2#5) (.gpr 25#5) 52 51)
    2#5 (mF2 F x) rfl
    (fun b => by
      rw [x_bfi, (hT b).rd 2#5 (by simp), (hT b).rd 25#5 (by simp), (hT b).pc]
      simp [upd]; rfl)
    (fun T hT => ?_)
  -- str x2, [x22, #0x20]
  have hw20 : ∀ b, Q772.RwN (wE E .X64 (M + 0x10#64) nw b).mem (M + 0x20#64) 8 := fun b =>
    Q772.rwN_write64 _ _ (w20 b)
  have hc2 : ∀ b, Q772.Code ((wE E .X64 (M + 0x10#64) nw b).mem.writeSized .X64 (M + 0x20#64) (mF2 F x)) :=
    fun b => Q772.code_write64 _ (c1.code b) (hw20 b)
  refine stS c1 hT 0xc0a4 0x100d0a8#64 .X64 (.gpr 2#5) (.Offset (.gpr 22#5) 0x20#64) (M + 0x20#64)
    (mF2 F x) rfl
    (fun b => by simp [(hT b).rd 22#5 (by simp [h22.1]), upd, h22.2])
    (fun b => hw20 b)
    (fun b => by simp [(hT b).rd 2#5 (by simp), upd]) (fun T hT => ?_) (fun _ => rfl)
  have c2 := LC.w c1 hc2
  -- strb wzr, [x1, x26]
  have hwe : ∀ b, IsRw (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x) b).mem
      (nw + 16#64 + (mNd x - 20#64)) := fun b => we b
  have hc3 : ∀ b, Q772.Code ((wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x) b).mem.writeSized
      .B8 (nw + 16#64 + (mNd x - 20#64)) 0#64) := fun b => Q772.code_write8 _ (c2.code b) (hwe b)
  refine stS c2 hT 0xc0a8 0x100d0ac#64 .B8 .xzr (.RegOffset (.gpr 1#5) (.gpr 26#5) .UXTX 0)
    (nw + 16#64 + (mNd x - 20#64)) 0#64 rfl
    (fun b => by simp [(hT b).rd 1#5 (by simp), (hT b).rd 26#5 (by simp), upd])
    (fun b => fun i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this; simpa using hwe b)
    (fun b => by simp) (fun T hT => ?_) (fun _ => rfl)
  have c3 := LC.w c2 hc3
  -- the base is now `mM3`
  have eM3 : ∀ b, (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem = mM3 (E b).mem M F nw x := fun b => by
    simp only [wE, mM3, Mem.writeSized, tr8_0]
  generalize hA : (mNd x - 20#64 - bs).toNat = A at *
  have hA0 : mNd x - 20#64 - bs = BitVec.ofNat 64 A := by rw [← hA]; exact (Q812Re.ofNat_toNat64 _).symm
  have hA64 : A < 2 ^ 64 := by rw [← hA]; exact BitVec.isLt _
  -- subs w21, w0, w21
  refine stWF c3 hT 0xc0ac 0x100d0b0#64 (.addSubShift .W32 .SUBS (.gpr 21#5) (.gpr 0#5) (.gpr 21#5) .LSL 0)
    21#5 (BitVec.ofNat 64 (A - N)) (fsub32 (BitVec.ofNat 64 A) (BitVec.ofNat 64 N)) rfl
    (fun b => by
      rw [t_subs32b _ 21#5 0#5 21#5 A N (by rw [(hT b).rd 0#5 (by simp)]; simp [upd, hA0])
        (by rw [(hT b).rd 21#5 (by simp [h21.1])]; simp [upd, h21.2]) hNA hA64 (by omega) rfl rfl rfl, (hT b).pc]
      rfl) (fun T hT => ?_)
  -- add x20, x1, x20; add x26, x1, x26
  refine stW c3 hT 0xc0b0 0x100d0b4#64 (.addSubShift .W64 .ADD (.gpr 20#5) (.gpr 1#5) (.gpr 20#5) .LSL 0)
    20#5 (nw + 16#64 + bs) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, (hT b).rd 1#5 (by simp), (hT b).rd 20#5 (by simp [h20.1]), (hT b).pc]
      simp [upd, h20.2])
    (fun T hT => ?_)
  refine stW c3 hT 0xc0b4 0x100d0b8#64 (.addSubShift .W64 .ADD (.gpr 26#5) (.gpr 1#5) (.gpr 26#5) .LSL 0)
    26#5 (nw + 16#64 + (mNd x - 20#64)) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, (hT b).rd 1#5 (by simp), (hT b).rd 26#5 (by simp), (hT b).pc]
      simp [upd])
    (fun T hT => ?_)
  have heA : nw + 16#64 + (mNd x - 20#64) = nw + 16#64 + bs + BitVec.ofNat 64 A := by
    rw [← hA0]; bv_omega
  have hz := fz32b A N hNA hA64 (by omega)
  have hhdr3 : ∀ b, (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem.read8 (nw + 16#64 + bs - 3#64) = hb ∧
      (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem.canRead (nw + 16#64 + bs - 3#64) 1 = true := fun b => by
    rw [eM3 b]; exact hdr b
  have hw3 : ∀ b, IsRw (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem (nw + 16#64 + bs - 3#64) := fun b => by
    rw [eM3 b]; exact (ssw b).w3
  by_cases h0' : N = A
  · -- reserved = 0
    refine stBt c3 hT 0xc0b8 .EQ 0x24#64 0x100d0dc#64 rfl (by show (fsub32 _ _).z = true; rw [hz]; simp [h0'])
      (fun T hT => ?_)
    refine msTail c3 hT (t := 0) (by omega) (by simp) ⟨by simp [h24.1], by simp [upd, h24.2]⟩ hhdr3 hw3
      (fun T w dom' hT h20' hw20' => H T w dom' (fun _ => some (fsub32 (BitVec.ofNat 64 A) (BitVec.ofNat 64 N)))
        (fun b => ?_) h20' hw20')
    have e : wE (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
        (nw + 16#64 + (mNd x - 20#64)) 0#64) .B8 (nw + 16#64 + bs - 3#64)
        (BitVec.ofNat 64 (hb.toNat % 32 + 32 * 0)) b = mE E M F nw x bs N hb b := by
      have e1 := eM3 b
      simp only [wE] at e1 ⊢
      simp only [mE, mFin, ssMem, mM3, hA, h0', Nat.sub_self, if_true, Mem.writeSized, tr8, e1]
      simp [ibHdrTag5]
    rw [← e]; exact hT b
  -- reserved = r > 0
  have hlt : N < A := by omega
  generalize hrr : A - N = r at *
  have hr0 : 0 < r := by omega
  refine stBn c3 hT 0xc0b8 .EQ 0x24#64 0x100d0bc#64 rfl (by show (fsub32 _ _).z = false; rw [hz]; simp; omega)
    (fun T hT => ?_)
  refine stW c3 hT 0xc0bc 0x100d0c0#64 (.addSubShift .W32 .SUB (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0)
    0#5 (BitVec.setWidth 64 (0#32 - BitVec.ofNat 32 r)) rfl
    (fun b => by
      rw [t_neg32 _ 0#5 21#5 r (by rw [(hT b).rd 21#5 (by simp)]; simp [upd]) rfl rfl, (hT b).pc]; rfl)
    (fun T hT => ?_)
  refine stW c3 hT 0xc0c0 0x100d0c4#64 (.bitfield .W32 .UBFM (.gpr 24#5) (.gpr 21#5) 27 2)
    24#5 (BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 r) &&& 7#32) <<< 5)) rfl
    (fun b => by
      rw [t_ubfiz', (hT b).rd 21#5 (by simp), (hT b).pc]; simp only [upd]; rfl)
    (fun T hT => ?_)
  refine stF c3 hT 0xc0c4 0x100d0c8#64 (.addSubImm .W32 .SUBS .xzr (.gpr 21#5) 0x004#12 false)
    (fsub32 (BitVec.ofNat 64 r) (BitVec.setWidth 64 0x004#12)) rfl
    (fun b => by
      rw [t_cmp32i _ 21#5 _ r (by rw [(hT b).rd 21#5 (by simp)]; simp [upd]) rfl, (hT b).pc]; rfl)
    (fun T hT => ?_)
  have hwn : ∀ b, IsRw (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem (nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 r) :=
    fun b => by rw [eM3 b]; have := (ssw b).wn hlt; rw [hrr] at this; exact this
  have hc4 : ∀ b, Q772.Code ((wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem.writeSized .B8
      (nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 r) 0#64) := fun b =>
    Q772.code_write8 _ (c3.code b) (hwn b)
  refine stS c3 hT 0xc0c8 0x100d0cc#64 .B8 .xzr (.RegOffset (.gpr 26#5) (.gpr 0#5) .SXTW 0)
    (nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 r) 0#64 rfl
    (fun b => by
      simp [(hT b).rd 26#5 (by simp), (hT b).rd 0#5 (by simp), upd]
      rw [show BitVec.signExtend 64 (-BitVec.ofNat 32 r) = 0#64 - BitVec.ofNat 64 r by
        rw [← BitVec.zero_sub]; exact sx_neg r hr0 (by omega), addr_neg])
    (fun b => fun i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this; simpa using hwn b)
    (fun b => by simp) (fun T hT => ?_) (fun _ => rfl)
  have c4 := LC.w c3 hc4
  have hne : ∀ k, k ≤ A → nw + 16#64 + bs - 3#64 ≠ nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 k :=
    fun k hk => ne_P3 hP hPA heA hk
  have hle : ConditionHolds .LE (fsub32 (BitVec.ofNat 64 r) (BitVec.setWidth 64 0x004#12)) =
      decide (r ≤ 4) := by
    rw [Q812C.c_le32 _ _ (by simp; omega) (by simp)]; simp; omega
  by_cases hs : r ≤ 4
  · refine stBt c4 hT 0xc0cc .LE 0x10#64 0x100d0dc#64 rfl (by rw [hle]; simpa using hs) (fun T hT => ?_)
    refine msTail c4 hT (t := r) (by omega) (by simp) ⟨by simp [h24.1], by
        simp only [upd]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_and]
        rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl <;> rfl⟩
      (fun b => ⟨by
          show ((wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
            (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem.write8 _ ((0#64).truncate 8)).read8 _ = _
          rw [rd8_w8 (hne r (by omega))]; exact (hhdr3 b).1, by
          show ((wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
            (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem.write8 _ ((0#64).truncate 8)).canRead _ _ = _
          rw [cr_w8 (hwn b)]; exact (hhdr3 b).2⟩)
      (fun b => Q772.isRw_write8 _ _ _ _ (hw3 b))
      (fun T w dom' hT h20' hw20' => H T w dom'
        (fun _ => some (fsub32 (BitVec.ofNat 64 r) (BitVec.setWidth 64 0x004#12))) (fun b => ?_) h20' hw20')
    have e : wE (wE (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
        (nw + 16#64 + (mNd x - 20#64)) 0#64) .B8 (nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 r) 0#64)
        .B8 (nw + 16#64 + bs - 3#64) (BitVec.ofNat 64 (hb.toNat % 32 + 32 * r)) b = mE E M F nw x bs N hb b := by
      have ht : ibHdrTag5 r = r := by unfold ibHdrTag5; simp [show r ≠ 0 by omega, hs]
      have e1 := eM3 b
      simp only [wE] at e1 ⊢
      simp only [mE, mFin, ssMem, mM3, hA, hrr, Mem.writeSized, tr8, tr8_0, if_neg (show ¬ r = 0 by omega),
        if_pos hs, ht, e1]
    rw [← e]; exact hT b
  have h5r : N + 5 ≤ A := by omega
  refine stBn c4 hT 0xc0cc .LE 0x10#64 0x100d0d0#64 rfl (by rw [hle]; simpa using hs) (fun T hT => ?_)
  refine stW c4 hT 0xc0d0 0x100d0d4#64 (.moveWide .W32 .MOVZ (.gpr 24#5) 160#16 0) 24#5 160#64 rfl
    (fun b => by rw [t_movz24, (hT b).pc]; rfl) (fun T hT => ?_)
  have hwA : ∀ b, IsRw (wE (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64) .B8 (nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 r) 0#64 b).mem
      (nw + 16#64 + (mNd x - 20#64) - 5#64) := fun b =>
    Q772.isRw_write8 _ _ _ _ (by rw [eM3 b]; simpa using (ssw b).w5 h5r 0 (by omega))
  have hwB : ∀ b, Q772.RwN (wE (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64) .B8 (nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 r) 0#64 b).mem
      (nw + 16#64 + (mNd x - 20#64) - 4#64) 4 := fun b i hi =>
    Q772.isRw_write8 _ _ _ _ (by
      have := (ssw b).w5 h5r (i + 1) (by omega)
      rw [← eM3 b] at this
      rwa [a54] at this)
  have hc5 : ∀ b, Q772.Code ((wE (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64) .B8 (nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 r) 0#64 b).mem.writeSized
      .B8 (nw + 16#64 + (mNd x - 20#64) - 5#64) 0#64) := fun b => Q772.code_write8 _ (c4.code b) (hwA b)
  refine stS c4 hT 0xc0d4 0x100d0d8#64 .B8 .xzr (.UnscaledOffset (.gpr 26#5) 0xfffffffffffffffb#64)
    (nw + 16#64 + (mNd x - 20#64) - 5#64) 0#64 rfl
    (fun b => by simp [(hT b).rd 26#5 (by simp), upd, m5])
    (fun b => fun i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this; simpa using hwA b)
    (fun b => by simp) (fun T hT => ?_) (fun _ => rfl)
  have c5 := LC.w c4 hc5
  have hwB' : ∀ b, Q772.RwN (wE (wE (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64) .B8 (nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 r) 0#64) .B8
      (nw + 16#64 + (mNd x - 20#64) - 5#64) 0#64 b).mem (nw + 16#64 + (mNd x - 20#64) - 4#64) 4 := fun b =>
    Q772.rwN_write8 _ _ (hwB b)
  have hc6 : ∀ b, Q772.Code ((wE (wE (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64) .B8 (nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 r) 0#64) .B8
      (nw + 16#64 + (mNd x - 20#64) - 5#64) 0#64 b).mem.writeSized .W32 (nw + 16#64 + (mNd x - 20#64) - 4#64)
      (BitVec.ofNat 64 r)) := fun b => Q772.code_write32 _ (c5.code b) (hwB' b)
  refine stS c5 hT 0xc0d8 0x100d0dc#64 .W32 (.gpr 21#5) (.UnscaledOffset (.gpr 26#5) 0xfffffffffffffffc#64)
    (nw + 16#64 + (mNd x - 20#64) - 4#64) (BitVec.ofNat 64 r) rfl
    (fun b => by simp [(hT b).rd 26#5 (by simp), upd, m4])
    (fun b => hwB' b)
    (fun b => by simp [(hT b).rd 21#5 (by simp), upd]) (fun T hT => ?_) (fun _ => rfl)
  have c6 := LC.w c5 hc6
  have hne4 : ∀ i, i < 4 → nw + 16#64 + bs - 3#64 ≠ nw + 16#64 + (mNd x - 20#64) - 4#64 + BitVec.ofNat 64 i :=
    fun i hi => by rw [w32_addr _ i hi]; exact hne (4 - i) (by omega)
  refine msTail c6 hT (t := 5) (by omega) (by simp) ⟨by simp, by simp [upd]⟩
    (fun b => ⟨by
        show ((((wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
          (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem.write8 _ ((0#64).truncate 8)).write8 _ ((0#64).truncate 8)).write32 _
          ((BitVec.ofNat 64 r).truncate 32)).read8 _ = _
        rw [rd8_w32 hne4, rd8_w8 (hne 5 (by omega)), rd8_w8 (hne r (by omega))]; exact (hhdr3 b).1, by
        show ((((wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
          (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem.write8 _ ((0#64).truncate 8)).write8 _ ((0#64).truncate 8)).write32 _
          ((BitVec.ofNat 64 r).truncate 32)).canRead _ _ = _
        rw [cr_w32 (m := (((wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
            (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem.write8 _ ((0#64).truncate 8)).write8
            (nw + 16#64 + (mNd x - 20#64) - 5#64) ((0#64).truncate 8))) (hwB' b),
          cr_w8 (m := ((wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
            (nw + 16#64 + (mNd x - 20#64)) 0#64 b).mem.write8
            (nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 r) ((0#64).truncate 8))) (hwA b), cr_w8 (hwn b)]
        exact (hhdr3 b).2⟩)
    (fun b => (Q772.Wrote.w32 (A := fun _ => True) _ (fun _ _ => trivial) (hwB' b)).isRw
      (Q772.isRw_write8 _ _ _ _ (Q772.isRw_write8 _ _ _ _ (hw3 b))))
    (fun T w dom' hT h20' hw20' => H T w dom'
      (fun _ => some (fsub32 (BitVec.ofNat 64 r) (BitVec.setWidth 64 0x004#12))) (fun b => ?_) h20' hw20')
  have e : wE (wE (wE (wE (wE (wE (wE E .X64 (M + 0x10#64) nw) .X64 (M + 0x20#64) (mF2 F x)) .B8
      (nw + 16#64 + (mNd x - 20#64)) 0#64) .B8 (nw + 16#64 + (mNd x - 20#64) - BitVec.ofNat 64 r) 0#64) .B8
      (nw + 16#64 + (mNd x - 20#64) - 5#64) 0#64) .W32 (nw + 16#64 + (mNd x - 20#64) - 4#64) (BitVec.ofNat 64 r))
      .B8 (nw + 16#64 + bs - 3#64) (BitVec.ofNat 64 (hb.toNat % 32 + 32 * 5)) b = mE E M F nw x bs N hb b := by
    have ht : ibHdrTag5 r = 5 := by unfold ibHdrTag5; simp [show r ≠ 0 by omega, hs]
    have e1 := eM3 b
    simp only [wE] at e1 ⊢
    simp only [mE, mFin, ssMem, mM3, hA, hrr, Mem.writeSized, tr8, tr32, tr8_0, if_neg (show ¬ r = 0 by omega),
      if_neg hs, ht, e1]
  rw [← e]; exact hT b

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the `mremap` path's frame lemmas

* `RI.chg`: `realloc`'s frame facts across any change of memory whose changed bytes are the
  stack below the frame, `errno`, or allocator-owned bytes off the image (through `RI.after`);
* `imageLoaded_chg`, `code_remap`, `code_wrote`: the image across such changes;
* `wrote_w64c`, `wrote_ssc`, `wrote_mFin`: the same stores on two memories that differ only in
  `A`;
* `lowEq_mk`, `lowEq_w64`: low equivalence from its parts and across a doubleword store.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V4

open Q812C (LC upd rd_wr TR cst fsub64 fsub32)
open Q812W2 (Bp)

/-! ## Numeric facts about the image -/

theorem frozen_nerrno {a : BitVec 64} (h : FrozenStatic a) : ¬ InErrno a := by
  intro he
  have he' := he
  unfold InErrno InRange at he
  have e : errnoAddr.toNat = 0x10110ac := rfl
  rw [e] at he
  rcases h with h | h | h | ⟨-, h, -⟩
  · unfold InGot at h
    have : gotAddr.toNat = 0x100fe10 := rfl
    rw [this] at h; unfold gotLen at h; omega
  · unfold InRange at h
    have : libcAddr.toNat = 0x1010f78 := rfl
    rw [this] at h; omega
  · unfold InVmlock InRange at h
    have : vmlockAddr.toNat = 0x1011e20 := rfl
    rw [this] at h; omega
  · exact h he'

theorem errno_wi {a : BitVec 64} (h : InErrno a) : InWritableImage a := by
  unfold InErrno InRange at h; unfold InWritableImage InRange
  have e : errnoAddr.toNat = 0x10110ac := rfl
  rw [e] at h; right
  have : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  rw [this]; omega

theorem errno_nheap {a : BitVec 64} (h : InErrno a) : ¬ HeapStatic a := by
  unfold InErrno InRange at h
  have e : errnoAddr.toNat = 0x10110ac := rfl
  rw [e] at h
  unfold HeapStatic InRange
  have e1 : mallocCtxAddr.toNat = 0x1011218 := rfl
  have e2 : mallocLockAddr.toNat = 0x1011000 := rfl
  have e3 : mallocReplacedAddr.toNat = 0x1011004 := rfl
  rw [e1, e2, e3]; omega

theorem seg_img : ∀ r ∈ scriptImg.segments, r.perm.frozen = true → ∀ i, i < r.bytes.length →
    InImage (r.start + BitVec.ofNat 64 i) := by
  intro r hr hf i hi
  simp only [scriptImg, List.mem_cons, List.mem_nil_iff, or_false] at hr
  unfold InImage InRange
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [Q772.len_fileBytes] at hi
    rw [Q772.toNat_add_of _ _ (by simp; omega)]; simp; omega
  · simp only [Q772.len_fileBytes] at hi
    rw [Q772.toNat_add_of _ _ (by simp; omega)]; simp; omega
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)

/-- The image stays loaded when no image byte other than `errno` changes, and no image
permission or VM metadata. -/
theorem imageLoaded_chg {u u' : State} (h : ImageLoaded u)
    (hpv : ∀ a, InImage a → u'.mem.perm a = u.mem.perm a ∧ u'.mem.vmMeta a = u.mem.vmMeta a)
    (hrd : ∀ a, InImage a → ¬ InErrno a → u'.mem.read8 a = u.mem.read8 a)
    (her : ∀ a, InErrno a → IsRw u.mem a) : ImageLoaded u' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    have hI := seg_img r hr hfr i hi
    refine ⟨(hpv _ hI).1.trans a, Q812W2.mr_of (hpv _ hI).1 (hpv _ hI).2 b,
      (hrd _ hI fun he => ?_).trans c⟩
    have hp := (her _ he).1
    rw [a] at hp
    have e : r.perm = Perm.rw := (Option.some.inj hp)
    rw [e] at hfr
    exact absurd hfr (by decide)
  · obtain ⟨a, b, c⟩ := h.2 i hi
    have hg : InGot (gotAddr + BitVec.ofNat 64 i) := by
      have hi' : i < 0x68 := hi
      unfold InGot
      rw [Q772.toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
      exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩
    have hI := Q812W2.img_got hg
    exact ⟨(hpv _ hI).1.trans a, Q812W2.mr_of (hpv _ hI).1 (hpv _ hI).2 b,
      (hrd _ hI (frozen_nerrno (Or.inl hg))).trans c⟩

/-! ## The frame facts across a change of memory -/

/-- `RI` across a change of memory and registers whose changed permissions are allocator-owned
and off the image and whose changed bytes are the stack below the frame, `errno`, or
allocator-owned and off the image. -/
theorem RI.chg {env : HeapEnv} {p : HeapArgs} {s E U : State} {ex fr X : BitVec 64 → Prop}
    (h : RI env p s E ex fr) (hS0 : StackOk p.stackLo heapStackNeed s)
    (hoth : ∀ a, stackBelow p.stackLo s.sp a → env.others a)
    (hpv : ∀ a, ¬ (U.mem.perm a = E.mem.perm a ∧ U.mem.vmMeta a = E.mem.vmMeta a) →
      ¬ InImage a ∧ ¬ env.others a ∧ (¬ InLive p.L a ∨ X a))
    (hby : ∀ a, U.mem.read8 a ≠ E.mem.read8 a →
      (stackBelow p.stackLo s.sp a ∧ a.toNat < (Bp s).toNat) ∨ InErrno a ∨
      (¬ InImage a ∧ ¬ env.others a ∧ (¬ InLive p.L a ∨ X a)))
    (hex : ∀ a, ex a → X a) (hfr : ∀ a, fr a → X a)
    (hst : U.status = E.status) (hsp : U.sp = E.sp) (hd : U.dit = E.dit)
    (ht : U.tpidrEl0 = E.tpidrEl0) (hv : U.vregs = E.vregs)
    (hos : U.os.brkStart = E.os.brkStart ∧ U.os.fs = E.os.fs ∧ U.os.trace = E.os.trace ∧
      U.os.sigActions = E.os.sigActions ∧ U.os.sigAltStack = E.os.sigAltStack ∧
      U.os.sigMask = E.os.sigMask ∧ U.os.sigPending = E.os.sigPending)
    (hr : ∀ i : BitVec 5, 27 ≤ i.toNat → i.toNat ≤ 29 → U.regs.read i = E.regs.read i) :
    RI env p s U X X := by
  have hT : RI env p s ({ E with regs := U.regs.write 30 U.pc } : State) ex fr :=
    h.same rfl rfl rfl rfl rfl rfl rfl (fun i h1 h2 => by
      show (U.regs.write 30 U.pc).read i = _
      rw [rd_wr, if_neg (by rintro rfl; simp at h2)]; exact hr i h1 h2)
  have hS2 := hS0.2.2
  have hpvI : ∀ a, InImage a → U.mem.perm a = E.mem.perm a ∧ U.mem.vmMeta a = E.mem.vmMeta a :=
    fun a ha => Classical.byContradiction fun hn => (hpv a hn).1 ha
  have hrdI : ∀ a, InImage a → ¬ InErrno a → U.mem.read8 a = E.mem.read8 a := fun a ha he =>
    Classical.byContradiction fun hn => by
      rcases hby a hn with ⟨h1, -⟩ | h1 | h1
      · exact (hS2 a h1).2 ha
      · exact he h1
      · exact h1.1 ha
  have hld : ImageLoaded U :=
    imageLoaded_chg h.ld hpvI hrdI (fun a ha => h.eok.2.1 a (errno_wi ha))
  have hk : EnvKept ({ E with regs := U.regs.write 30 U.pc } : State) U :=
    ⟨ht, hpvI, fun a ha => hrdI a (Q812W2.img_frozen ha) (frozen_nerrno ha)⟩
  refine RI.after (F := fun a => ¬ (U.mem.perm a = E.mem.perm a ∧ U.mem.vmMeta a = E.mem.vmMeta a ∧
      U.mem.read8 a = E.mem.read8 a))
    (A := fun a => U.mem.perm a = E.mem.perm a ∧ U.mem.vmMeta a = E.mem.vmMeta a)
    hT hS0 ⟨by rw [hst]; exact h.run, ?_, hsp, fun i h1 h2 => ?_, fun i _ _ => by rw [hv]⟩
    (fun a ha => Classical.not_not.1 ha) (fun a ha => ha) (fun a ha => ?_) (fun a ha h2 => ?_)
    hex hfr (fun a ha => ?_) hld hk hd hos
  · show U.pc = (U.regs.write 30 U.pc).read 30
    rw [rd_wr, if_pos rfl]
  · show U.regs.read i = (U.regs.write 30 U.pc).read i
    rw [rd_wr, if_neg (by rintro rfl; simp at h2)]
  · by_cases hpa : U.mem.perm a = E.mem.perm a ∧ U.mem.vmMeta a = E.mem.vmMeta a
    · have hb : U.mem.read8 a ≠ E.mem.read8 a := fun hb => ha ⟨hpa.1, hpa.2, hb⟩
      rcases hby a hb with h1 | h1 | ⟨hi, ho, hl | hl⟩
      · exact Or.inr (Or.inr (Or.inl h1.1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inl ⟨hl, ho, hi⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr hl)))
    · obtain ⟨hi, ho, hl | hl⟩ := hpv a hpa
      · exact Or.inl ⟨hl, ho, hi⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr hl)))
  · by_cases hpa : U.mem.perm a = E.mem.perm a ∧ U.mem.vmMeta a = E.mem.vmMeta a
    · have hb : U.mem.read8 a ≠ E.mem.read8 a := fun hb => ha ⟨hpa.1, hpa.2, hb⟩
      rcases hby a hb with h1 | h1 | h1
      · exact h1.2
      · exact absurd (Q812Re.errno_image h1) (hS2 a h2).2
      · exact absurd (hoth a h2) h1.2.1
    · exact absurd (hoth a h2) (hpv a hpa).2.1
  · refine Classical.byContradiction fun hn => ?_
    obtain ⟨-, ho, hl⟩ := hpv a hn
    rcases ha with h1 | ⟨h1, h2⟩
    · exact ho h1
    · rcases hl with hl | hl
      · exact hl h1
      · exact h2 hl

/-! ## The code across the call -/

theorem code_remap {m : Memory} (h : Q772.Code m) (G : BitVec 64) (L : Nat) (nb : BitVec 64)
    (N : Nat) : Q772.Code (m.remapRw G L nb N) := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  have hf : (m.perm (0x1001000#64 + BitVec.ofNat 64 i)).frozen = true := by rw [h1]; rfl
  have hc := Q812R4S.remap_cells_frozen m G L nb N hf
  refine ⟨?_, ?_⟩
  · unfold Mem.perm at h1 ⊢; rw [hc]; exact h1
  · unfold Mem.read8 at h2 ⊢; rw [hc]; exact h2

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (h : Q772.Code m) (w : Q772.Wrote A m m')
    (hA : ∀ a, A a → ¬ InImage a) : Q772.Code m' := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  refine ⟨(w.perm _).trans h1, (w.rd _ fun ha => hA _ ha ?_).trans h2⟩
  unfold InImage InRange
  rw [Q772.toNat_add_of _ _ (by simp; omega)]; simp; omega

/-! ## The same stores on two memories -/

theorem wrote_w64c {A : BitVec 64 → Prop} {m m' : Memory} (h : Q772.Wrote A m m') (a : BitVec 64)
    (v : BitVec 64) : Q772.Wrote A (m.write64 a v) (m'.write64 a v) := by
  unfold Mem.write64
  exact Q812R4S.wrote_w8c (Q812R4S.wrote_w8c (Q812R4S.wrote_w8c (Q812R4S.wrote_w8c
    (Q812R4S.wrote_w8c (Q812R4S.wrote_w8c (Q812R4S.wrote_w8c (Q812R4S.wrote_w8c h _ _) _ _) _ _)
    _ _) _ _) _ _) _ _) _ _

theorem wrote_ssc {A : BitVec 64 → Prop} {m m' : Memory} (h : Q772.Wrote A m m') (P eA : BitVec 64)
    (N A' : Nat) (hb : BitVec 8) : Q772.Wrote A (ssMem m P eA N A' hb) (ssMem m' P eA N A' hb) := by
  unfold ssMem
  simp only
  have h1 : Q772.Wrote A (if A' - N = 0 then m else m.write8 (eA - BitVec.ofNat 64 (A' - N)) 0#8)
      (if A' - N = 0 then m' else m'.write8 (eA - BitVec.ofNat 64 (A' - N)) 0#8) := by
    split
    · exact h
    · exact Q812R4S.wrote_w8c h _ _
  refine Q812R4S.wrote_w8c ?_ _ _
  split
  · exact h1
  · exact Q812R4S.wrote_w32c (Q812R4S.wrote_w8c h1 _ _) _ _

theorem wrote_mM3 {A : BitVec 64 → Prop} {m m' : Memory} (h : Q772.Wrote A m m') (M F nw x : BitVec 64) :
    Q772.Wrote A (mM3 m M F nw x) (mM3 m' M F nw x) := by
  unfold mM3
  exact Q812R4S.wrote_w8c (wrote_w64c (wrote_w64c h _ _) _ _) _ _

theorem wrote_mFin {A : BitVec 64 → Prop} {m m' : Memory} (h : Q772.Wrote A m m')
    (M F nw x bs : BitVec 64) (N : Nat) (hb : BitVec 8) :
    Q772.Wrote A (mFin m M F nw x bs N hb) (mFin m' M F nw x bs N hb) := by
  unfold mFin
  exact wrote_ssc (wrote_mM3 h _ _ _ _) _ _ _ _ _

theorem ssRw_wrote {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') {P eA : BitVec 64}
    {N A' : Nat} (h : SSRw m P eA N A') : SSRw m' P eA N A' :=
  ⟨w.isRw h.w3, fun h' => w.isRw (h.wn h'), fun h' i hi => w.isRw (h.w5 h' i hi)⟩

/-- `MRQ` across writes to `others`. -/
theorem MRQ.wr {env : HeapEnv} {p : HeapArgs} {E : State} {e : BitVec 64 × Nat} {M F : BitVec 64}
    {hb : BitVec 8} {bs x nw : BitVec 64} {m1 m1' : Memory} {ph : Nat} {A : BitVec 64 → Prop}
    (h : MRQ env p E e M F hb bs x nw m1 ph) (w : Q772.Wrote A m1 m1')
    (hA : ∀ a, A a → env.others a) : MRQ env p E e M F hb bs x nw m1' ph := by
  have w3 := wrote_mM3 w M F nw x
  have wF := wrote_mFin w M F nw x bs p.req hb
  have cr := Q812C.canRead_congr w.perm w.vm
  have cr3 := Q812C.canRead_congr w3.perm w3.vm
  refine ⟨⟨?_, by rw [cr]; exact h.r20.2⟩, w.rwN h.w10, w.rwN h.w20,
    (wrote_w64c (wrote_w64c w _ _) _ _).isRw h.we, ssRw_wrote w3 h.ssw,
    ⟨by rw [w3.rd _ (fun ha => h.nsh (hA _ ha))]; exact h.hdr.1, by rw [cr3]; exact h.hdr.2⟩,
    ?_, fun j hj => ?_, ?_, h.ns20, h.nsh, h.nNA, h.nr, h.nP, h.nPA⟩
  · rw [Q812C.rd64_congr (fun i hi => w.rd _ (fun ha => h.ns20 i hi (hA _ ha)))]; exact h.r20.1
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h.fb
    exact ⟨a1, a2, a3, a4, fun a ha => ⟨wF.isRw (a5 a ha).1, (a5 a ha).2⟩⟩
  · have hj2 : j < p.req := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
    have hin : InRange (nw + 16#64 + bs) p.req (nw + 16#64 + bs + BitVec.ofNat 64 j) := by
      have := h.fb.2.2.2.1
      unfold InRange
      rw [Q772.toNat_add_of _ _ (by omega)]; omega
    rw [wF.rd _ (fun ha => (h.fb.2.2.2.2 _ hin).2.2.1 (hA _ ha))]
    exact h.cp j hj
  · have hF : HeapFrame env (p.L.eraseIdx p.idx ++ [(nw + 16#64 + bs, p.req)])
        (mSt E (mFin m1 M F nw x bs p.req hb) ph) (mSt E (mFin m1' M F nw x bs p.req hb) ph) := by
      refine ⟨fun a => ?_, fun a _ ho _ => ?_, by show E.os.brk = E.os.brk; rfl,
        by show E.os.brkStart = E.os.brkStart; rfl, by show ph = ph; rfl,
        by show E.tpidrEl0 = E.tpidrEl0; rfl⟩
      · exact ⟨wF.perm a, wF.vm a⟩
      · exact wF.rd a (fun ha => ho (hA a ha))
    exact minv_frame_v4_dev _ _ _ _ _ _ _ _ h.mi hF

/-! ## Low equivalence -/

theorem lowEq_mk {S : Secrets} {u₁ u₂ v₁ v₂ : State} (hl : Arm64Ct.LowEq S u₁ u₂)
    (hr : ∀ i, ¬ S.regs i → v₁.regs.read i = v₂.regs.read i)
    (hv₁ : v₁.vregs = u₁.vregs) (hv₂ : v₂.vregs = u₂.vregs) (hf : S.flags)
    (hp : ∀ a, v₁.mem.perm a = v₂.mem.perm a) (hm : ∀ a, v₁.mem.vmMeta a = v₂.mem.vmMeta a)
    (hb : ∀ a, ¬ S.mem a → v₁.mem.read8 a = v₂.mem.read8 a)
    (hsp : v₁.sp = v₂.sp) (hpc : v₁.pc = v₂.pc) (ht : v₁.tpidrEl0 = v₂.tpidrEl0)
    (hfp : v₁.fpsr = v₂.fpsr) (hd : v₁.dit = v₂.dit) (he : v₁.exclFails = v₂.exclFails)
    (hs : v₁.status = v₂.status) (ho : Arm64Ct.OsLowEq v₁.os v₂.os) :
    Arm64Ct.LowEq S v₁ v₂ := by
  obtain ⟨-, a1, a2, -⟩ := hl
  exact ⟨hr, fun i hi => by rw [hv₁, hv₂]; exact a1 i hi, fun i hi => by rw [hv₁, hv₂]; exact a2 i hi,
    fun h => absurd hf h, hp, hm, hb, hsp, hpc, ht, hfp, hd, he, hs, ho⟩

theorem lowEq_w64 {S : Secrets} {u₁ u₂ : State} (hl : Arm64Ct.LowEq S u₁ u₂) (a x : BitVec 64)
    (h1 : Q772.RwN u₁.mem a 8) (h2 : Q772.RwN u₂.mem a 8) :
    Arm64Ct.LowEq S { u₁ with mem := u₁.mem.write64 a x } { u₂ with mem := u₂.mem.write64 a x } := by
  unfold Mem.write64
  simp only
  have g : ∀ {m : Memory} (h : Q772.RwN m a 8) (i : Nat) (hi : i < 8) (l : List (BitVec 64 × BitVec 8)),
      IsRw (l.foldl (fun m p => m.write8 p.1 p.2) m) (a + BitVec.ofNat 64 i) := by
    intro m h i hi l
    induction l generalizing m with
    | nil => exact h i hi
    | cons p l ih => exact ih (Q772.rwN_write8 _ _ h)
  have l0 := lowEq_w8 hl (a + 0#64) (x.extractLsb' 0 8) (h1 0 (by omega)) (h2 0 (by omega))
  have l1 := lowEq_w8 l0 (a + 1#64) (x.extractLsb' 8 8) (g h1 1 (by omega) [(a + 0#64, x.extractLsb' 0 8)])
    (g h2 1 (by omega) [(a + 0#64, x.extractLsb' 0 8)])
  have l2 := lowEq_w8 l1 (a + 2#64) (x.extractLsb' 16 8)
    (g h1 2 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8)])
    (g h2 2 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8)])
  have l3 := lowEq_w8 l2 (a + 3#64) (x.extractLsb' 24 8)
    (g h1 3 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8)])
    (g h2 3 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8)])
  have l4 := lowEq_w8 l3 (a + 4#64) (x.extractLsb' 32 8)
    (g h1 4 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8), (a + 3#64, x.extractLsb' 24 8)])
    (g h2 4 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8), (a + 3#64, x.extractLsb' 24 8)])
  have l5 := lowEq_w8 l4 (a + 5#64) (x.extractLsb' 40 8)
    (g h1 5 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8), (a + 3#64, x.extractLsb' 24 8), (a + 4#64, x.extractLsb' 32 8)])
    (g h2 5 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8), (a + 3#64, x.extractLsb' 24 8), (a + 4#64, x.extractLsb' 32 8)])
  have l6 := lowEq_w8 l5 (a + 6#64) (x.extractLsb' 48 8)
    (g h1 6 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8), (a + 3#64, x.extractLsb' 24 8), (a + 4#64, x.extractLsb' 32 8),
      (a + 5#64, x.extractLsb' 40 8)])
    (g h2 6 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8), (a + 3#64, x.extractLsb' 24 8), (a + 4#64, x.extractLsb' 32 8),
      (a + 5#64, x.extractLsb' 40 8)])
  exact lowEq_w8 l6 (a + 7#64) (x.extractLsb' 56 8)
    (g h1 7 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8), (a + 3#64, x.extractLsb' 24 8), (a + 4#64, x.extractLsb' 32 8),
      (a + 5#64, x.extractLsb' 40 8), (a + 6#64, x.extractLsb' 48 8)])
    (g h2 7 (by omega) [(a + 0#64, x.extractLsb' 0 8), (a + 1#64, x.extractLsb' 8 8),
      (a + 2#64, x.extractLsb' 16 8), (a + 3#64, x.extractLsb' 24 8), (a + 4#64, x.extractLsb' 32 8),
      (a + 5#64, x.extractLsb' 40 8), (a + 6#64, x.extractLsb' 48 8)])

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the `mremap` path's success, `0x100d080` to the return

From a base `Eb` at `0x100d080` (after the call or its skip) whose memory carries `MRQ` and whose
changes from the prologue's base `rE` are the stack below the frame or allocator-owned bytes off
the image: `msRun` (`g->mem`, `g->maplen`, `*end`, `set_size`), `ld2ExitM` and the tail, with
`RF` for the block `p' = nw + 16 + base`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V4

open Q812C (LC upd rd_wr TR cst fsub64 fsub32)
open Q812W2 (Bp)

theorem mTail {k : State → State} {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
    (hc : C8 env p s) {B : BitVec 64} (hB : ∀ b, Bp (s b) = B)
    {e : BitVec 64 × Nat} (he : blockAt p.L p.idx = some e)
    (hE : ∀ b, RI env p (s b) (rE (s b) B) (fun _ => False) (fun _ => False))
    {Eb T : Bool → State} {M F nw bs x : BitVec 64} {hb : BitVec 8} {ph : Bool → Nat}
    (hQ : ∀ b, MRQ env p (rE (s b) B) e M F hb bs x nw (Eb b).mem (ph b))
    (hfpv : ∀ b a, ¬ ((mFin (Eb b).mem M F nw x bs p.req hb).perm a = (rE (s b) B).mem.perm a ∧
      (mFin (Eb b).mem M F nw x bs p.req hb).vmMeta a = (rE (s b) B).mem.vmMeta a) →
      ¬ InImage a ∧ ¬ env.others a ∧ (¬ InLive p.L a ∨ InRange e.1 e.2 a))
    (hfby : ∀ b a, (mFin (Eb b).mem M F nw x bs p.req hb).read8 a ≠ (rE (s b) B).mem.read8 a →
      (stackBelow p.stackLo (s b).sp a ∧ a.toNat < B.toNat) ∨
      (¬ InImage a ∧ ¬ env.others a ∧ (¬ InLive p.L a ∨ InRange e.1 e.2 a)))
    (hos : ∀ b, (Eb b).os = { (rE (s b) B).os with physMemAvail := ph b })
    (hst : ∀ b, (Eb b).status = (rE (s b) B).status) (hsp : ∀ b, (Eb b).sp = (rE (s b) B).sp)
    (hd : ∀ b, (Eb b).dit = (rE (s b) B).dit) (ht : ∀ b, (Eb b).tpidrEl0 = (rE (s b) B).tpidrEl0)
    (hv : ∀ b, (Eb b).vregs = (rE (s b) B).vregs)
    (hr : ∀ b (i : BitVec 5), 27 ≤ i.toNat → i.toNat ≤ 29 →
      (Eb b).regs.read i = (rE (s b) B).regs.read i)
    (hcode : ∀ b, Q772.Code (Eb b).mem)
    (hlE : Arm64Ct.LowEq (Sx p (s false)) (Eb false) (Eb true))
    {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {p0 : Bool → Option PState}
    (hT : ∀ b, RV (Eb b) (T b) 0x100d080#64 v dom (p0 b))
    (h0 : 0#5 ∈ dom ∧ v 0#5 = nw) (hnw : nw ≠ 0xffffffffffffffff#64)
    (h20 : 20#5 ∈ dom ∧ v 20#5 = bs) (h21 : 21#5 ∈ dom ∧ v 21#5 = BitVec.ofNat 64 p.req)
    (h22 : 22#5 ∈ dom ∧ v 22#5 = M) (h24 : 24#5 ∈ dom ∧ v 24#5 = 0#64)
    (h25 : 25#5 ∈ dom ∧ v 25#5 = x) (h26 : 26#5 ∈ dom ∧ v 26#5 = mNd x) :
    TR k s T (QR env p s) := by
  have hS0 := fun b => (hc.eb b).st
  have hoth := fun b => (hc.eb b).oth
  have c : LC s Eb := ⟨hcode, fun b => (hst b).trans (hE b).run, fun b => (hd b).trans (hE b).dit,
    fun b => reallocSites_lt _ (hc.eb b).ra,
    fun b => by rw [hsp b, (hE b).sp]; have := Q812W2.bp_toNat (hS0 b); omega⟩
  refine msRun c hT h0 hnw h20 h21 h22 h24 h25 h26 (hQ false).nNA (hQ false).nr (hQ false).nP
    (hQ false).nPA (fun b => (hQ b).r20) (fun b => (hQ b).w10) (fun b => (hQ b).w20)
    (fun b => (hQ b).we) (fun b => (hQ b).ssw) (fun b => (hQ b).hdr)
    (fun T' w dom' ps' hT' h20m h20' => ?_)
  -- low equivalence of the final bases
  have l1 := lowEq_w64 hlE (M + 0x10#64) nw (hQ false).w10 (hQ true).w10
  have l2 := lowEq_w64 l1 (M + 0x20#64) (mF2 F x) (Q772.rwN_write64 _ _ (hQ false).w20)
    (Q772.rwN_write64 _ _ (hQ true).w20)
  have l3 := lowEq_w8 l2 (nw + 16#64 + (mNd x - 20#64)) 0#8 (hQ false).we (hQ true).we
  have l4 := lowEq_ss l3 hb (hQ false).ssw (hQ true).ssw
  have hlF : Arm64Ct.LowEq (Sx p (s false)) (mE Eb M F nw x bs p.req hb false)
      (mE Eb M F nw x bs p.req hb true) := by
    unfold mE mFin mM3; exact l4
  -- the frame facts of the final bases
  have hri : ∀ b, RI env p (s b) (mE Eb M F nw x bs p.req hb b) (InRange e.1 e.2) (InRange e.1 e.2) :=
    fun b => RI.chg (hE b) (hS0 b) (hoth b) (hfpv b)
      (fun a ha => by
        rcases hfby b a ha with h1 | h1
        · exact Or.inl ⟨h1.1, by rw [hB b]; exact h1.2⟩
        · exact Or.inr (Or.inr h1))
      (fun _ h => h.elim) (fun _ h => h.elim) (hst b) (hsp b) (hd b) (ht b) (hv b)
      (by
        show (Eb b).os.brkStart = _ ∧ (Eb b).os.fs = _ ∧ (Eb b).os.trace = _ ∧ (Eb b).os.sigActions = _ ∧
          (Eb b).os.sigAltStack = _ ∧ (Eb b).os.sigMask = _ ∧ (Eb b).os.sigPending = _
        rw [hos b]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (hr b)
  refine ld2ExitM hc (e := e) (ptr := nw + 16#64 + bs) (fun b => ?_) (fun b => (hT' b).pc)
    (fun b => ((hT' b).rv 20#5 h20m).trans h20') (lowEq_rv hlF hT' trivial)
  have hm : (T' b).mem = mFin (Eb b).mem M F nw x bs p.req hb := (hT' b).mem
  refine ⟨(hri b).rv (hT' b), he, by rw [hm]; exact (hQ b).fb, fun j hj => ?_, ?_⟩
  · have hj1 : j < e.2 := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
    rw [hm, (hQ b).cp j hj]
    have hnf := live_nfp (L := p.L) (a := e.1 + BitVec.ofNat 64 j) (hlive (hc.eb b).mi)
      ⟨e, blk_mem he, (old_at (hlive (hc.eb b).mi) (blk_mem he) hj1).2⟩ (hc.eb b).st (hc.eb b).oth
    exact ((hE b).mf _ hnf).2.2
  · refine minv_same (hQ b).mi hm ?_ ((hT' b).tp.trans (ht b))
    rw [(hT' b).os]
    show (Eb b).os = _
    rw [hos b]; rfl

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the `mremap` path after the wrapper call

At `0x100d104`, after `mremap` (`wrapRun`), in both runs:

* `mFail`: the call failed (`x0 = -1`, `errno` written): `b 0x100d080`, `cmn x0, #1`, `b.eq`
  to the move path `0x100cf84` (`MoveK`), with `RI`, `MInv_v4` and low equivalence of the base
  after the call;
* `mMoved`: the mapping moved to `nw`: `b 0x100d080` and `mTail`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V4

open Q812C (LC upd rd_wr TR cst fsub64 fsub32)
open Q812W2 (Bp)

theorem errno_in (i : Nat) (hi : i < 4) : InErrno (errnoAddr + BitVec.ofNat 64 i) := by
  unfold InErrno InRange
  have e : errnoAddr.toNat = 0x10110ac := rfl
  rw [Q772.toNat_add_of _ _ (by rw [e]; omega), e]; omega

theorem stk_sb {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) {a : BitVec 64}
    (h : Q812R4S.Stk (Bp s) a) : stackBelow lo s.sp a ∧ a.toNat < (Bp s).toNat := by
  have := Q812W2.bp_toNat hS
  have h1 := hS.1
  unfold heapStackNeed at h1
  unfold Q812R4S.Stk at h
  unfold stackBelow
  omega

theorem pubRegs {p : HeapArgs} {s : State} {i : BitVec 5} (hi : ¬ (Sx p s).regs i) :
    i = 0#5 ∨ 19 ≤ i.toNat := by
  by_cases h0 : i = 0#5
  · exact Or.inl h0
  · right
    refine Classical.byContradiction fun h => hi (Or.inr ⟨by omega, h0⟩)

/-- The wrapper call failed: to the move path. -/
theorem mFail {k : State → State} {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
    (hc : C8 env p s) {B : BitVec 64} (hB : ∀ b, Bp (s b) = B)
    {e : BitVec 64 × Nat}
    (hE : ∀ b, RI env p (s b) (rE (s b) B) (fun _ => False) (fun _ => False))
    (hmi : ∀ b, MInv_v4 env p.L p.R p.b p.n p.t (rE (s b) B))
    {T U : Bool → State} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState}
    (hT : ∀ b, RV (rE (s b) B) (T b) 0x100d100#64 v dom (ps b))
    (hlT : Arm64Ct.LowEq (Sx p (s false)) (T false) (T true))
    (h19 : 19#5 ∈ dom ∧ v 19#5 = e.1) (h21 : 21#5 ∈ dom ∧ v 21#5 = BitVec.ofNat 64 p.req)
    (h23 : 23#5 ∈ dom ∧ v 23#5 = e.1 + BitVec.ofNat 64 e.2)
    (hWO : ∀ b, Q812R4S.WO ({ T b with regs := (T b).regs.write 30 0x100d104#64, pc := 0x100d214#64 })
      (U b) B)
    {w : BitVec 32}
    (hU : ∀ b, (U b).regs.read 0#5 = 0xffffffffffffffff#64 ∧ (U b).os = (T b).os ∧
      Q772.Wrote (Q812R4S.Stk B) ((T b).mem.write32 errnoAddr w) (U b).mem)
    (Hmove : MoveK k env p s e) :
    TR k s U (QR env p s) := by
  have hS0 := fun b => (hc.eb b).st
  have hoth := fun b => (hc.eb b).oth
  have hsb : ∀ b a, Q812R4S.Stk B a → stackBelow p.stackLo (s b).sp a ∧ a.toNat < (Bp (s b)).toNat :=
    fun b a h => stk_sb (hS0 b) (by rw [hB b]; exact h)
  have hEr : ∀ b, Q772.RwN (T b).mem errnoAddr 4 := fun b i hi => by
    rw [(hT b).mem]; exact (hE b).eok.2.1 _ (errno_wi (errno_in i hi))
  have WT : ∀ b, Q772.Wrote (fun a => Q812R4S.Stk B a ∨ InErrno a) (T b).mem (U b).mem := fun b =>
    ((Q772.Wrote.w32 w (fun i hi => errno_in i hi) (hEr b)).mono (fun a h => Or.inr h)).trans
      ((hU b).2.2.mono (fun a h => Or.inl h))
  have WU : ∀ b, Q772.Wrote (fun a => Q812R4S.Stk B a ∨ InErrno a) (rE (s b) B).mem (U b).mem :=
    fun b => by rw [← (hT b).mem]; exact WT b
  have hrU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≠ 30 → (U b).regs.read i = (T b).regs.read i :=
    fun b i h1 h2 => by
      rw [(hWO b).rhi i h1]
      show ((T b).regs.write 30 _).read i = _
      rw [rd_wr, if_neg (fun h => h2 (by rw [h]; rfl))]
  -- the frame facts after the call
  have hriU : ∀ b, RI env p (s b) (U b) (fun _ => False) (fun _ => False) := fun b =>
    RI.chg (hE b) (hS0 b) (hoth b) (fun a hn => absurd ⟨(WU b).perm a, (WU b).vm a⟩ hn)
      (fun a ha => by
        by_cases h1 : Q812R4S.Stk B a
        · exact Or.inl (hsb b a h1)
        by_cases h2 : InErrno a
        · exact Or.inr (Or.inl h2)
        · exact absurd ((WU b).rd a (by rintro (h | h) <;> contradiction)) ha)
      (fun _ h => h.elim) (fun _ h => h.elim)
      ((hWO b).status.trans (hE b).run.symm) ((hWO b).sp.trans ((hB b).symm.trans (hE b).sp.symm))
      ((hWO b).dit.trans (hT b).dit) ((hWO b).tp.trans (hT b).tp) ((hWO b).vregs.trans (hT b).vregs)
      (by
        show (U b).os.brkStart = _ ∧ (U b).os.fs = _ ∧ (U b).os.trace = _ ∧ (U b).os.sigActions = _ ∧
          (U b).os.sigAltStack = _ ∧ (U b).os.sigMask = _ ∧ (U b).os.sigPending = _
        rw [(hU b).2.1, (hT b).os]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun i h1 h2 => (hrU b i (by omega) (by omega)).trans
        ((hT b).nd i (fun hi => by have := (hT b).dl i hi; omega)))
  -- `MInv_v4` after the call
  have hmiU : ∀ b, MInv_v4 env p.L p.R p.b p.n p.t (U b) := fun b => by
    have hF : HeapFrame env p.L (rE (s b) B) (U b) := by
      refine ⟨fun a => ⟨(WU b).perm a, (WU b).vm a⟩, fun a _ ho hI => (WU b).rd a ?_, ?_, ?_, ?_,
        (hWO b).tp.trans (hT b).tp⟩
      · rintro (h | h)
        · exact ho (hoth b a (hsb b a h).1)
        · rcases hI with hI | hI | hI
          · exact hI (Q812Re.errno_image h)
          · exact errno_nheap h hI
          · exact frozen_nerrno hI h
      · show (U b).os.brk = _; rw [(hU b).2.1, (hT b).os]
      · show (U b).os.brkStart = _; rw [(hU b).2.1, (hT b).os]
      · show (U b).os.physMemAvail = _; rw [(hU b).2.1, (hT b).os]; rfl
    exact minv_frame_v4_dev _ _ _ _ _ _ _ _ (hmi b) hF
  -- low equivalence after the call
  have hlU : Arm64Ct.LowEq (Sx p (s false)) (U false) (U true) := by
    have l1 := lowEq_w32 hlT errnoAddr w (hEr false) (hEr true)
    have hlT' := hlT
    obtain ⟨r0, -, -, -, p0, m0, -, -, -, tp0, fp0, d0, e0, -, o0⟩ := hlT'
    obtain ⟨-, -, -, -, -, -, b1, -⟩ := l1
    refine lowEq_mk hlT (fun i hi => ?_) (hWO false).vregs (hWO true).vregs trivial
      (fun a => ?_) (fun a => ?_) (fun a ha => ?_) ((hWO false).sp.trans (hWO true).sp.symm)
      ((hWO false).pc.trans (hWO true).pc.symm) (by rw [(hWO false).tp, (hWO true).tp]; exact tp0)
      (by rw [(hWO false).fpsr, (hWO true).fpsr]; exact fp0)
      (by rw [(hWO false).dit, (hWO true).dit]; exact d0)
      (by rw [(hWO false).excl, (hWO true).excl]; exact e0)
      ((hWO false).status.trans (hWO true).status.symm)
      (by rw [(hU false).2.1, (hU true).2.1]; exact o0)
    · rcases pubRegs hi with rfl | h19
      · rw [(hU false).1, (hU true).1]
      · rw [(hWO false).rhi i h19, (hWO true).rhi i h19]
        show ((T false).regs.write 30 _).read i = ((T true).regs.write 30 _).read i
        rw [rd_wr, rd_wr]
        split
        · rfl
        · exact r0 i hi
    · rw [(WT false).perm, (WT true).perm]; exact p0 a
    · rw [(WT false).vm, (WT true).vm]; exact m0 a
    · have hs : ¬ Q812R4S.Stk B a := fun h => ha (Or.inr (hsb false a h).1)
      rw [(hU false).2.2.rd a hs, (hU true).2.2.rd a hs]
      exact b1 a ha
  -- `b 0x100d080`; `cmn x0, #1`; `b.eq 0x100cf84`
  have c : LC s U := RI.lc hc hriU
  have hU0 : ∀ b, RV (U b) (U b) 0x100d104#64
      (fun j => if j = 19#5 then e.1 else if j = 21#5 then BitVec.ofNat 64 p.req
        else e.1 + BitVec.ofNat 64 e.2) [19#5, 21#5, 23#5] none := fun b =>
    RV.self (U b) _ (hWO b).pc _ _ (fun j hj => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · rw [hrU b _ (by decide) (by decide), (hT b).rv _ h19.1, h19.2]; simp
      · rw [hrU b _ (by decide) (by decide), (hT b).rv _ h21.1, h21.2]; simp
      · rw [hrU b _ (by decide) (by decide), (hT b).rv _ h23.1, h23.2]; simp)
      (fun j hj => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> decide)
  refine Q812Re.stB c hU0 0xc104 (.b 0xffffffffffffff7c#64) 0x100d080#64 rfl
    (fun b => by
      rw [x_b, (hU0 b).pc,
        show (0x100d104#64 : BitVec 64) + 0xffffffffffffff7c#64 = 0x100d080#64 by decide])
    (fun T1 hT1 => ?_)
  refine Q812Re.stF c hT1 0xc080 0x100d084#64 (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 false)
    (AddWithCarry64 0xffffffffffffffff#64 1#64 false).2 rfl
    (fun b => by
      rw [Q812R4S.x_cmn1, (hT1 b).nd 0#5 (by decide), (hU b).1, (hT1 b).pc]; rfl)
    (fun T2 hT2 => ?_)
  refine Q812Re.stBt c hT2 0xc084 .EQ 0xffffffffffffff00#64 0x100cf84#64 rfl c_eq_cmn1T
    (fun T3 hT3 => ?_)
  exact Hmove U T3 _ [19#5, 21#5, 23#5] _ hriU hmiU hlU hT3 (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

/-- The mapping moved to `nw`: to `mTail`. -/
theorem mMoved {k : State → State} {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
    (hc : C8 env p s) {B : BitVec 64} (hB : ∀ b, Bp (s b) = B)
    {e : BitVec 64 × Nat} (he : blockAt p.L p.idx = some e)
    (hsec : ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a)
    (hE : ∀ b, RI env p (s b) (rE (s b) B) (fun _ => False) (fun _ => False))
    {G M F bs : BitVec 64} {hb : BitVec 8}
    (MR : ∀ b, MRF env p (rE (s b) B) e G M F hb bs)
    {T U : Bool → State} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState}
    (hT : ∀ b, RV (rE (s b) B) (T b) 0x100d100#64 v dom (ps b))
    (hlT : Arm64Ct.LowEq (Sx p (s false)) (T false) (T true))
    (h20 : 20#5 ∈ dom ∧ v 20#5 = bs) (h21 : 21#5 ∈ dom ∧ v 21#5 = BitVec.ofNat 64 p.req)
    (h22 : 22#5 ∈ dom ∧ v 22#5 = M) (h24 : 24#5 ∈ dom ∧ v 24#5 = 0#64)
    (h25 : 25#5 ∈ dom ∧ v 25#5 = mX (BitVec.ofNat 64 p.req) bs)
    (h26 : 26#5 ∈ dom ∧ v 26#5 = mNd (mX (BitVec.ofNat 64 p.req) bs))
    (hLN : mLw F ≠ mNd (mX (BitVec.ofNat 64 p.req) bs))
    (hWO : ∀ b, Q812R4S.WO ({ T b with regs := (T b).regs.write 30 0x100d104#64, pc := 0x100d214#64 })
      (U b) B)
    (hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5)
    (hU : ∀ b, ValidMmapAddr ((T b).mem.unmapNonFrozen G (mLw F).toNat) ((U b).regs.read 0#5)
          (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat ∧
        (U b).os = { (T b).os with physMemAvail := (T b).physMemAvail + (mLw F).toNat -
          (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat } ∧
        Q772.Wrote (Q812R4S.Stk B) ((T b).mem.remapRw G (mLw F).toNat ((U b).regs.read 0#5)
          (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat) (U b).mem) :
    TR k s U (QR env p s) := by
  have hS0 := fun b => (hc.eb b).st
  have hoth := fun b => (hc.eb b).oth
  have hsb : ∀ b a, Q812R4S.Stk B a → stackBelow p.stackLo (s b).sp a ∧ a.toNat < B.toNat :=
    fun b a h => by
      have := stk_sb (hS0 b) (by rw [hB b]; exact h)
      rw [hB b] at this; exact this
  obtain ⟨nw, hnw0⟩ : ∃ nw, (U false).regs.read 0#5 = nw := ⟨_, rfl⟩
  have hnwb : ∀ b, (U b).regs.read 0#5 = nw := fun b => by
    cases b
    · exact hnw0
    · exact hx0.symm.trans hnw0
  have MP : ∀ b, MRP env p (rE (s b) B) e M F hb bs (mX (BitVec.ofNat 64 p.req) bs) nw
      ((rE (s b) B).mem.remapRw G (mLw F).toNat nw (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat)
      ((rE (s b) B).physMemAvail + (mLw F).toNat - (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat) :=
    fun b => (MR b).post _ _ _ (Or.inr ⟨hLN, by rw [← hnwb b, ← (hT b).mem]; exact (hU b).1, rfl, rfl⟩)
  have WT : ∀ b, Q772.Wrote (Q812R4S.Stk B) ((T b).mem.remapRw G (mLw F).toNat nw
      (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat) (U b).mem := fun b => by
    have := (hU b).2.2; rwa [hnwb b] at this
  have WS : ∀ b, Q772.Wrote (Q812R4S.Stk B) ((rE (s b) B).mem.remapRw G (mLw F).toNat nw
      (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat) (U b).mem := fun b => by
    rw [← (hT b).mem]; exact WT b
  have hQ : ∀ b, MRQ env p (rE (s b) B) e M F hb bs (mX (BitVec.ofNat 64 p.req) bs) nw (U b).mem
      ((rE (s b) B).physMemAvail + (mLw F).toNat - (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat) :=
    fun b => (MP b).toMRQ.wr (WS b) (fun a h => hoth b a (hsb b a h).1)
  have hrU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≠ 30 → (U b).regs.read i = (T b).regs.read i :=
    fun b i h1 h2 => by
      rw [(hWO b).rhi i h1]
      show ((T b).regs.write 30 _).read i = _
      rw [rd_wr, if_neg (fun h => h2 (by rw [h]; rfl))]
  have hcode : ∀ b, Q772.Code (U b).mem := fun b =>
    code_wrote (code_remap (Q772.code_of_loaded (hE b).ld) _ _ _ _) (WS b)
      (fun a h => ((hS0 b).2.2 a (hsb b a h).1).2)
  have c : LC s U := ⟨hcode, fun b => (hWO b).status,
    fun b => (hWO b).dit.trans ((hT b).dit.trans (hE b).dit),
    fun b => reallocSites_lt _ (hc.eb b).ra,
    fun b => by rw [(hWO b).sp, ← hB b]; have := Q812W2.bp_toNat (hS0 b); omega⟩
  -- low equivalence after the call
  have hlU : Arm64Ct.LowEq (Sx p (s false)) (U false) (U true) := by
    have hlT' := hlT
    obtain ⟨r0, -, -, -, p0, m0, b0, -, -, tp0, fp0, d0, e0, -, o0⟩ := hlT'
    have RW : Q772.Wrote (fun a => (Sx p (s false)).mem a)
        ((T false).mem.remapRw G (mLw F).toNat nw (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat)
        ((T true).mem.remapRw G (mLw F).toNat nw (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat) :=
      Q812R4S.remap_congr (fun a => (p0 a).symm) (fun a => (m0 a).symm) (fun a ha => (b0 a ha).symm)
        (fun a ha ho => by
          obtain ⟨ho1, -, ho3⟩ := (MR false).own a ho
          rcases ha with ha | ha
          · rcases (hc.eb false).pre.1.2.1 a ha with hl | hl
            · rcases ho3 with h3 | h3
              · exact h3 hl
              · exact hsec a h3 ha
            · exact ho1 hl
          · exact ho1 (hoth false a ha))
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := o0
    refine lowEq_mk hlT (fun i hi => ?_) (hWO false).vregs (hWO true).vregs trivial
      (fun a => ?_) (fun a => ?_) (fun a ha => ?_) ((hWO false).sp.trans (hWO true).sp.symm)
      ((hWO false).pc.trans (hWO true).pc.symm) (by rw [(hWO false).tp, (hWO true).tp]; exact tp0)
      (by rw [(hWO false).fpsr, (hWO true).fpsr]; exact fp0)
      (by rw [(hWO false).dit, (hWO true).dit]; exact d0)
      (by rw [(hWO false).excl, (hWO true).excl]; exact e0)
      ((hWO false).status.trans (hWO true).status.symm) ?_
    · rcases pubRegs hi with rfl | h19
      · rw [hnwb false, hnwb true]
      · rw [(hWO false).rhi i h19, (hWO true).rhi i h19]
        show ((T false).regs.write 30 _).read i = ((T true).regs.write 30 _).read i
        rw [rd_wr, rd_wr]
        split
        · rfl
        · exact r0 i hi
    · rw [(WT false).perm, (WT true).perm]; exact (RW.perm a).symm
    · rw [(WT false).vm, (WT true).vm]; exact (RW.vm a).symm
    · have hs : ¬ Q812R4S.Stk B a := fun h => ha (Or.inr (hsb false a h).1)
      rw [(WT false).rd a hs, (WT true).rd a hs]
      exact (RW.rd a ha).symm
    · rw [(hU false).2.1, (hU true).2.1]
      refine ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, ?_⟩
      show (T false).os.physMemAvail + _ - _ = (T true).os.physMemAvail + _ - _
      rw [o11]
  -- `b 0x100d080`, then the tail
  have hU0 : ∀ b, RV (U b) (U b) 0x100d104#64 (upd v 0#5 nw)
      [0#5, 20#5, 21#5, 22#5, 24#5, 25#5, 26#5] none := fun b =>
    RV.self (U b) _ (hWO b).pc _ _ (fun j hj => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [upd, hnwb b]
      · rw [hrU b _ (by decide) (by decide), (hT b).rv _ h20.1]; simp [upd]
      · rw [hrU b _ (by decide) (by decide), (hT b).rv _ h21.1]; simp [upd]
      · rw [hrU b _ (by decide) (by decide), (hT b).rv _ h22.1]; simp [upd]
      · rw [hrU b _ (by decide) (by decide), (hT b).rv _ h24.1]; simp [upd]
      · rw [hrU b _ (by decide) (by decide), (hT b).rv _ h25.1]; simp [upd]
      · rw [hrU b _ (by decide) (by decide), (hT b).rv _ h26.1]; simp [upd])
      (fun j hj => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  refine Q812Re.stB c hU0 0xc104 (.b 0xffffffffffffff7c#64) 0x100d080#64 rfl
    (fun b => by
      rw [x_b, (hU0 b).pc,
        show (0x100d104#64 : BitVec 64) + 0xffffffffffffff7c#64 = 0x100d080#64 by decide])
    (fun T1 hT1 => ?_)
  have hnw : nw ≠ 0xffffffffffffffff#64 := by
    have hv := (hU false).1
    rw [hnwb false] at hv
    have h1 := hv.2.2.2.2.1
    unfold USER_VA_LIMIT at h1
    intro h
    rw [h] at h1
    have : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
    omega
  refine mTail hc hB he hE hQ (fun b a hn => ?_) (fun b a hn => ?_) (fun b => ?_)
    (fun b => (hWO b).status.trans (hE b).run.symm)
    (fun b => (hWO b).sp.trans ((hB b).symm.trans (hE b).sp.symm))
    (fun b => (hWO b).dit.trans (hT b).dit) (fun b => (hWO b).tp.trans (hT b).tp)
    (fun b => (hWO b).vregs.trans (hT b).vregs)
    (fun b i h1 h2 => (hrU b i (by omega) (by omega)).trans
      ((hT b).nd i (fun hi => by have := (hT b).dl i hi; omega)))
    hcode hlU hT1 ⟨by simp, by simp [upd]⟩ hnw ⟨by simp, by simp [upd, h20.2]⟩
    ⟨by simp, by simp [upd, h21.2]⟩ ⟨by simp, by simp [upd, h22.2]⟩ ⟨by simp, by simp [upd, h24.2]⟩
    ⟨by simp, by simp [upd, h25.2]⟩ ⟨by simp, by simp [upd, h26.2]⟩
  · have wF := wrote_mFin (WS b) M F nw (mX (BitVec.ofNat 64 p.req) bs) bs p.req hb
    refine (MP b).fp a ?_
    by_cases hp : (mFin ((rE (s b) B).mem.remapRw G (mLw F).toNat nw
        (mNd (mX (BitVec.ofNat 64 p.req) bs)).toNat) M F nw (mX (BitVec.ofNat 64 p.req) bs) bs
        p.req hb).perm a = (rE (s b) B).mem.perm a
    · exact Or.inr (Or.inl fun hv => hn ⟨by rw [wF.perm]; exact hp, by rw [wF.vm]; exact hv⟩)
    · exact Or.inl hp
  · have wF := wrote_mFin (WS b) M F nw (mX (BitVec.ofNat 64 p.req) bs) bs p.req hb
    by_cases hs : Q812R4S.Stk B a
    · exact Or.inl (hsb b a hs)
    · rw [wF.rd a hs] at hn
      exact Or.inr ((MP b).fp a (Or.inr (Or.inr hn)))
  · rw [(hU b).2.1]
    unfold CpuState.physMemAvail
    rw [(hT b).os]

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`, `mremap` path: the pure state after the move (`Q812My4`)

The size-class-63 group `gid` moves to `nw`, maps `np` pages and its single slot becomes `sl`
(`mvS`): `StateInv`, `MExtraInv`, `NoEmptyTrimmed` and `MetaAccounted` carry over, and the user
blocks change in that one entry (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812My4

/-- Group `x` moved to `nw` with `np` pages and slot list `[sl]` when `x` is group `gid`. -/
def mvG (gid : Nat) (nw : BitVec 64) (np : Nat) (sl : SlotStatus) (x : GroupDesc) : GroupDesc :=
  if x.groupId = gid then { x with groupAddr := nw, mapPages := np, slots := [sl] } else x

/-- The pure state with group `gid` moved. -/
def mvS (st : MallocngState) (gid : Nat) (nw : BitVec 64) (np : Nat) (sl : SlotStatus) :
    MallocngState :=
  { st with groups := st.groups.map (mvG gid nw np sl) }

section
variable {gid : Nat} {nw : BitVec 64} {np : Nat} {sl : SlotStatus}

theorem mvG_ne {x : GroupDesc} (h : x.groupId ≠ gid) : mvG gid nw np sl x = x := by
  unfold mvG; rw [if_neg h]

theorem mvG_eq {x : GroupDesc} (h : x.groupId = gid) :
    mvG gid nw np sl x = { x with groupAddr := nw, mapPages := np, slots := [sl] } := by
  unfold mvG; rw [if_pos h]

theorem mvG_id (x : GroupDesc) : (mvG gid nw np sl x).groupId = x.groupId := by
  unfold mvG; split <;> rfl
theorem mvG_meta (x : GroupDesc) : (mvG gid nw np sl x).metaAddr = x.metaAddr := by
  unfold mvG; split <;> rfl
theorem mvG_sc (x : GroupDesc) : (mvG gid nw np sl x).sc = x.sc := by
  unfold mvG; split <;> rfl
theorem mvG_li (x : GroupDesc) : (mvG gid nw np sl x).lastIdx = x.lastIdx := by
  unfold mvG; split <;> rfl
theorem mvG_ai (x : GroupDesc) : (mvG gid nw np sl x).activeIdx = x.activeIdx := by
  unfold mvG; split <;> rfl
theorem mvG_pm (x : GroupDesc) : (mvG gid nw np sl x).prevMeta = x.prevMeta := by
  unfold mvG; split <;> rfl
theorem mvG_nm (x : GroupDesc) : (mvG gid nw np sl x).nextMeta = x.nextMeta := by
  unfold mvG; split <;> rfl
theorem mvG_av (x : GroupDesc) : (mvG gid nw np sl x).availMask = x.availMask := by
  unfold mvG; split <;> rfl
theorem mvG_fm (x : GroupDesc) : (mvG gid nw np sl x).freedMask = x.freedMask := by
  unfold mvG; split <;> rfl
theorem mvG_ps (x : GroupDesc) : (mvG gid nw np sl x).parentSlot = x.parentSlot := by
  unfold mvG; split <;> rfl

theorem mem_mv {st : MallocngState} {y : GroupDesc} (hy : y ∈ (mvS st gid nw np sl).groups) :
    ∃ x ∈ st.groups, mvG gid nw np sl x = y :=
  List.mem_map.1 hy

theorem mv_mem {st : MallocngState} {x : GroupDesc} (hx : x ∈ st.groups) :
    mvG gid nw np sl x ∈ (mvS st gid nw np sl).groups :=
  List.mem_map_of_mem hx

theorem map_mv {β : Type} (φ : GroupDesc → β) (hφ : ∀ x, φ (mvG gid nw np sl x) = φ x)
    (l : List GroupDesc) : (l.map (mvG gid nw np sl)).map φ = l.map φ := by
  rw [List.map_map]; exact List.map_congr_left (fun x _ => hφ x)

theorem find_mv (st : MallocngState) (i : Nat) :
    Q812Rq.fmeta (mvS st gid nw np sl) i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups.map (mvG gid nw np sl)).find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == i) ∘ mvG gid nw np sl) = (fun x => x.groupId == i) := by
    funext x; simp [mvG_id]
  rw [this]
  cases st.groups.find? (fun x => x.groupId == i) <;> simp [mvG_meta]

theorem activeHead_mv (st : MallocngState) (sc : Nat) :
    activeHeadMeta (mvS st gid nw np sl) sc = activeHeadMeta st sc := by
  unfold activeHeadMeta
  show (match ((st.activeRings.getD sc []).head?) with
    | none => 0#64
    | some gid' => match (mvS st gid nw np sl).groups.find? (fun g : GroupDesc => g.groupId == gid') with
      | some g => g.metaAddr
      | none => 0#64) = _
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i => exact find_mv st i

end

/-- The move: `g` is a size-class-63 group whose single slot is the user block `(aid, r0, off)`,
moved to `nw` with `np` pages, its slot getting request `req`. -/
structure MV (st : MallocngState) (g : GroupDesc) (aid r0 off req : Nat) (nw : BitVec 64)
    (np : Nat) : Prop where
  hsi : StateInv st
  hg : g ∈ st.groups
  h63 : g.sc = 63
  hsl : g.slots = [.userAlloc aid r0 off]
  nw0 : 2 ^ 16 ≤ nw.toNat
  nwA : nw.toNat % 4096 = 0
  nwT : nw.toNat + np * 4096 ≤ 2 ^ 48
  np0 : 0 < np
  fit : 16 + 16 * off + req + 4 ≤ np * 4096
  slack : np * 4096 - (16 + 16 * off + req + 4) < 4096

section
variable {st : MallocngState} {g : GroupDesc} {aid r0 off req : Nat} {nw : BitVec 64} {np : Nat}

/-- The moved group. -/
abbrev MV.g' (_ : MV st g aid r0 off req nw np) : GroupDesc :=
  { g with groupAddr := nw, mapPages := np, slots := [.userAlloc aid req off] }

theorem MV.eq (U : MV st g aid r0 off req nw np) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId = g.groupId) : x = g :=
  nodup_map_inj (si_ids U.hsi) hx U.hg h

theorem MV.wf (U : MV st g aid r0 off req nw np) : GroupWf st g := si_wf U.hsi g U.hg

theorem MV.li (U : MV st g aid r0 off req nw np) : g.lastIdx = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := U.wf
  exact (h10 U.h63).1

theorem MV.mp (U : MV st g aid r0 off req nw np) : 0 < g.mapPages := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := U.wf
  exact (h10 U.h63).2.1

theorem MV.ps (U : MV st g aid r0 off req nw np) : g.parentSlot = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := U.wf
  exact (h10 U.h63).2.2

theorem MV.stride' (U : MV st g aid r0 off req nw np) : U.g'.stride = np * 4096 - 16 := by
  unfold GroupDesc.stride groupStride
  simp only [U.h63]; simp

theorem MV.gwf' (U : MV st g aid r0 off req nw np) :
    GroupWf (mvS st g.groupId nw np (.userAlloc aid req off)) U.g' := by
  have hwf := U.wf
  have hsl0 := wf_slot hwf 0 (by rw [U.hsl]; simp)
  simp only [U.hsl, List.getElem_cons_zero] at hsl0
  obtain ⟨a1, a2, a3, -, -, -⟩ := hsl0
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24⟩ := hwf
  have hli := U.li
  have hst := U.stride'
  have := U.nw0; have := U.nwA; have := U.nwT; have := U.np0; have := U.fit; have := U.slack
  refine ⟨c1, c2, c3, ?_, ?_, c6, c7, c8, c9, fun _ => ⟨hli, U.np0, U.ps⟩, ⟨fun _ => U.np0, fun _ => U.ps⟩, ?_,
    fun h => by simp at h; omega, fun h => by simp [U.h63] at h, Or.inr hli, c16, by simp [hli],
    c18, c19, c20, c21, c22, fun h => by simp [U.h63] at h, ?_⟩
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · show nw.toNat % 16 = 0; omega
  · intro _
    refine ⟨(c12 U.mp).1, by unfold PURE_MMAP_MIN_ADDR; omega, U.nwA, ?_, by
      unfold PURE_USER_VA_LIMIT; omega⟩
    show 16 + (g.lastIdx + 1) * U.g'.stride ≤ np * 4096
    rw [hst, hli]; omega
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    have : j = 0 := by omega
    subst this
    simp only [List.getElem_cons_zero]
    refine ⟨a1, a2, a3, by rw [hst]; omega, fun _ => U.h63, fun _ => by omega⟩

theorem MV.gwf (U : MV st g aid r0 off req nw np) {x : GroupDesc} (hx : x ∈ st.groups) :
    GroupWf (mvS st g.groupId nw np (.userAlloc aid req off))
      (mvG g.groupId nw np (.userAlloc aid req off) x) := by
  by_cases hxg : x.groupId = g.groupId
  · have := U.eq hx hxg
    subst this
    rw [mvG_eq rfl]
    exact U.gwf'
  rw [mvG_ne hxg]
  have hwf := si_wf U.hsi x hx
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24⟩ := hwf
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    c21, c22, ?_, ?_⟩
  · intro h1 h2 g2 hg2 h3 h4
    obtain ⟨y, hy, rfl⟩ := mem_mv hg2
    rw [mvG_sc] at h3; rw [mvG_ai, mvG_li] at h4
    rw [mvG_id]
    exact c23 h1 h2 y hy h3 h4
  · intro j hj
    have := c24 j hj
    revert this
    split
    · exact id
    · exact id
    · rename_i cgid preq off' _
      rintro ⟨a1, a2, a3, a4, cg, hcg, d1, d2, d3, d4, d5, d6, d7⟩
      have hcne : cg.groupId ≠ g.groupId := by
        intro e
        have := U.eq hcg e
        subst this
        have := U.mp; omega
      exact ⟨a1, a2, a3, a4, _, mv_mem hcg, by rw [mvG_ne hcne]; exact d1,
        by rw [mvG_ne hcne]; exact d2, by rw [mvG_ne hcne]; exact d3,
        by rw [mvG_ne hcne]; exact d4, by rw [mvG_ne hcne]; exact d5,
        by rw [mvG_ne hcne]; exact d6, by rw [mvG_ne hcne]; exact d7⟩

theorem MV.uids (U : MV st g aid r0 off req nw np) {x : GroupDesc} (hx : x ∈ st.groups) :
    userAllocIds (mvG g.groupId nw np (.userAlloc aid req off) x) = userAllocIds x := by
  by_cases h : x.groupId = g.groupId
  · have := U.eq hx h
    subst this
    rw [mvG_eq rfl]
    unfold userAllocIds
    rw [U.hsl]; rfl
  · rw [mvG_ne h]

theorem MV.stateInv (U : MV st g aid r0 off req nw np) :
    StateInv (mvS st g.groupId nw np (.userAlloc aid req off)) := by
  have hsi := U.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  have hid : ((mvS st g.groupId nw np (.userAlloc aid req off)).groups.map GroupDesc.groupId) =
      st.groups.map GroupDesc.groupId := map_mv _ mvG_id _
  have hma : ((mvS st g.groupId nw np (.userAlloc aid req off)).groups.map GroupDesc.metaAddr) =
      st.groups.map GroupDesc.metaAddr := map_mv _ mvG_meta _
  refine ⟨c1, c2, c3, c4, c5, c6, ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    by rw [hid]; exact c21, by rw [hma]; exact c22, by rw [hma]; exact c23, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := c7 h0
    exact ⟨d1, d2, d3, d4, d5, by show st.groups.map _ = []; rw [d6]; rfl, d7⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_mv hy
    exact U.gwf hx
  · intro y hy pid pidx hps
    obtain ⟨x, hx, rfl⟩ := mem_mv hy
    rw [mvG_ps] at hps
    obtain ⟨pg, hpg, hpid, hpi, preq, poff, hpsl⟩ := c25 x hx pid pidx hps
    have hpne : pg.groupId ≠ g.groupId := by
      intro e
      have := U.eq hpg e
      subst this
      simp only [U.hsl] at hpsl hpi
      have : pidx = 0 := by simp at hpi; omega
      subst this
      simp at hpsl
    refine ⟨_, mv_mem hpg, by rw [mvG_id]; exact hpid, ?_⟩
    rw [mvG_ne hpne, mvG_id]
    exact ⟨hpi, preq, poff, hpsl⟩
  · intro sc hsc
    obtain ⟨d1, d2, d3, d4⟩ := c26 sc hsc
    refine ⟨d1, fun i hi => ?_, fun i hi y hy hyi => ?_, fun i hi y hy hyi => ?_⟩
    · obtain ⟨x, hx, h1, h2⟩ := d2 i hi
      exact ⟨_, mv_mem hx, by rw [mvG_id]; exact h1, by rw [mvG_sc]; exact h2⟩
    · obtain ⟨x, hx, rfl⟩ := mem_mv hy
      rw [mvG_id] at hyi
      rw [mvG_av, mvG_fm]
      exact d3 i hi x hx hyi
    · obtain ⟨x, hx, rfl⟩ := mem_mv hy
      rw [mvG_id] at hyi
      have := d4 i hi x hx hyi
      have hl : ((st.activeRings[sc]'hsc).map
            (Q812Rq.fmeta (mvS st g.groupId nw np (.userAlloc aid req off)))) =
          ((st.activeRings[sc]'hsc).map (Q812Rq.fmeta st)) :=
        List.map_congr_left (fun i _ => find_mv st i)
      show (mvG _ _ _ _ x).prevMeta =
          ringPrev ((st.activeRings[sc]'hsc).map
            (Q812Rq.fmeta (mvS st g.groupId nw np (.userAlloc aid req off)))) i ∧
        (mvG _ _ _ _ x).nextMeta =
          ringNext ((st.activeRings[sc]'hsc).map
            (Q812Rq.fmeta (mvS st g.groupId nw np (.userAlloc aid req off)))) i
      rw [hl, mvG_pm, mvG_nm]
      exact this
  · obtain ⟨d1, d2⟩ := c27
    refine ⟨?_, fun y hy h => ?_⟩
    · show ((st.groups.map _).flatMap userAllocIds).Nodup
      rw [Q812Rq.flatMap_map_congr _ _ _ (fun x hx => U.uids hx)]
      exact d1
    · obtain ⟨x, hx, rfl⟩ := mem_mv hy
      rw [mvG_sc, mvG_id] at h
      rw [mvG_pm, mvG_nm, mvG_av, mvG_fm, mvG_sc]
      exact d2 x hx h
  · obtain ⟨d1, d2, d3, d4⟩ := c28
    refine ⟨d1, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;>
      obtain ⟨x, hx, rfl⟩ := mem_mv hy
    · rw [mvG_sc, mvG_ai, mvG_li]; exact d2 x hx
    · by_cases hxg : x.groupId = g.groupId
      · have := U.eq hx hxg; subst this
        intro h; rw [mvG_sc, U.h63] at h; omega
      · rw [mvG_ne hxg]; exact d3 x hx
    · by_cases hxg : x.groupId = g.groupId
      · have := U.eq hx hxg; subst this
        intro h; rw [mvG_sc, U.h63] at h; omega
      · rw [mvG_ne hxg]; exact d4 x hx

theorem MV.empty (U : MV st g aid r0 off req nw np) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : GroupEmpty (mvG g.groupId nw np (.userAlloc aid req off) x)) : GroupEmpty x := by
  by_cases hxg : x.groupId = g.groupId
  · exfalso
    rw [mvG_eq hxg] at h
    obtain ⟨_, h1⟩ := h _ (List.mem_singleton_self _)
    cases h1
  · rwa [mvG_ne hxg] at h

theorem MV.mextra (U : MV st g aid r0 off req nw np) (h : MExtraInv st) :
    MExtraInv (mvS st g.groupId nw np (.userAlloc aid req off)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy he => ?_, fun y1 hy1 y2 hy2 he1 he2 hsc => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_mv hy
    have := h1 x hx (U.empty hx he)
    by_cases hxg : x.groupId = g.groupId
    · have := U.eq hx hxg; subst this; rw [U.h63] at *; omega
    · rw [mvG_ne hxg]; exact this
  · obtain ⟨x1, hx1, rfl⟩ := mem_mv hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_mv hy2
    rw [mvG_id, mvG_id]
    rw [mvG_sc, mvG_sc] at hsc
    exact h2 x1 hx1 x2 hx2 (U.empty hx1 he1) (U.empty hx2 he2) hsc
  · obtain ⟨x, hx, rfl⟩ := mem_mv hy
    intro hs
    rw [mvG_sc] at hs
    by_cases hxg : x.groupId = g.groupId
    · have := U.eq hx hxg; subst this; rw [U.h63] at hs; omega
    · rw [mvG_ne hxg]; exact h3 x hx hs

theorem MV.net (U : MV st g aid r0 off req nw np) (h : NoEmptyTrimmed st) :
    NoEmptyTrimmed (mvS st g.groupId nw np (.userAlloc aid req off)) := by
  intro y hy ht he
  obtain ⟨x, hx, rfl⟩ := mem_mv hy
  by_cases hxg : x.groupId = g.groupId
  · have := U.eq hx hxg; subst this
    have := ht.1; rw [mvG_sc, U.h63] at this; omega
  · rw [mvG_ne hxg] at ht he
    exact h x hx ht he

theorem MV.metaAcc (U : MV st g aid r0 off req nw np) (h : MetaAccounted st) :
    MetaAccounted (mvS st g.groupId nw np (.userAlloc aid req off)) := by
  unfold MetaAccounted at *
  show _ = (st.groups.map _).length + _ + _
  rw [List.length_map]; exact h

/-! ## The user blocks -/

theorem MV.ub_split (U : MV st g aid r0 off req nw np) :
    ∃ A B, userBlocks st = A ++ (g.slotAddr 0 + BitVec.ofNat 64 (16 * off), r0) :: B ∧
      userBlocks (mvS st g.groupId nw np (.userAlloc aid req off)) =
        A ++ (U.g'.slotAddr 0 + BitVec.ofNat 64 (16 * off), req) :: B := by
  obtain ⟨G1, G2, hG⟩ := List.append_of_mem U.hg
  have hn := si_ids U.hsi
  rw [hG, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨-, ⟨hn2, -⟩, hn3⟩ := hn
  have k1 : ∀ x ∈ G1, Q812Rq.UB (mvG g.groupId nw np (.userAlloc aid req off) x) = Q812Rq.UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId :=
      hn3 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self)
    rw [mvG_ne this]
  have k2 : ∀ x ∈ G2, Q812Rq.UB (mvG g.groupId nw np (.userAlloc aid req off) x) = Q812Rq.UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId := fun e => hn2 (e ▸ List.mem_map_of_mem hx)
    rw [mvG_ne this]
  have u1 : Q812Rq.UB g = [(g.slotAddr 0 + BitVec.ofNat 64 (16 * off), r0)] := by
    unfold Q812Rq.UB; rw [U.hsl]; rfl
  have u2 : Q812Rq.UB (mvG g.groupId nw np (.userAlloc aid req off) g) =
      [(U.g'.slotAddr 0 + BitVec.ofNat 64 (16 * off), req)] := by
    rw [mvG_eq rfl]; unfold Q812Rq.UB; rfl
  refine ⟨G1.flatMap Q812Rq.UB, G2.flatMap Q812Rq.UB, ?_, ?_⟩
  · rw [Q812Rq.ub_eq, hG, List.flatMap_append, List.flatMap_cons, u1]; simp
  · rw [Q812Rq.ub_eq]
    show List.flatMap Q812Rq.UB (st.groups.map _) = _
    rw [hG, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
      Q812Rq.flatMap_map_congr _ _ _ k1, Q812Rq.flatMap_map_congr _ _ _ k2, u2]
    simp

theorem MV.mabs (U : MV st g aid r0 off req nw np) {L : Live} (habs : MAbs st L) {i : Nat}
    (he : L[i]? = some (g.slotAddr 0 + BitVec.ofNat 64 (16 * off), r0)) :
    MAbs (mvS st g.groupId nw np (.userAlloc aid req off))
      (L.eraseIdx i ++ [(U.g'.slotAddr 0 + BitVec.ofNat 64 (16 * off), req)]) := by
  obtain ⟨A, B, h1, h2⟩ := U.ub_split
  unfold MAbs at *
  rw [h2]
  rw [h1] at habs
  exact Q812Rq.perm_replace habs he

/-! ## Physical bytes -/

theorem MV.mPhys (U : MV st g aid r0 off req nw np) :
    mPhys (mvS st g.groupId nw np (.userAlloc aid req off)) + g.mapPages * 4096 =
      mPhys st + np * 4096 := by
  unfold ChachaPolyCt.mPhys
  show 4096 * st.metaAreas.length + ((st.groups.map _).map GroupDesc.physBytes).sum + _ = _
  obtain ⟨G1, G2, hG⟩ := List.append_of_mem U.hg
  have hn := si_ids U.hsi
  rw [hG, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨-, ⟨hn2, -⟩, hn3⟩ := hn
  have k1 : (G1.map (mvG g.groupId nw np (.userAlloc aid req off))) = G1 := by
    conv => rhs; rw [← List.map_id G1]
    refine List.map_congr_left (fun x hx => mvG_ne ?_)
    exact hn3 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self)
  have k2 : (G2.map (mvG g.groupId nw np (.userAlloc aid req off))) = G2 := by
    conv => rhs; rw [← List.map_id G2]
    refine List.map_congr_left (fun x hx => mvG_ne ?_)
    exact fun e => hn2 (e ▸ List.mem_map_of_mem hx)
  rw [hG, List.map_append, List.map_cons, k1, k2, mvG_eq rfl]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, GroupDesc.physBytes]
  omega

end

end Q812My4

end
end

section
section
/-!
# q812: the allocator's group mappings are paid for by the live blocks (`mPhys_le`)

V4-AUDIT §5: the group mappings weigh at most the live blocks' `mallocPhysCost` plus 48 retained
empty groups of at most 264 pages. Every non-empty group with its own mapping holds a user block
in its subtree (inside its mapping, so distinct groups give distinct blocks), whose cost covers
the mapping; the empty groups are slotted, mapped, and at most one per size class.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812My4

/-! ## Sums over lists -/

theorem sum_inj {α β : Type} [DecidableEq β] (P : α → Prop) [DecidablePred P] (f : α → β)
    (c : β → Nat) : ∀ (l : List α) (M : List β),
    l.Pairwise (fun x y => P x → P y → f x ≠ f y) → (∀ x ∈ l, P x → f x ∈ M) →
    (l.map fun x => if P x then c (f x) else 0).sum ≤ (M.map c).sum
  | [], M, _, _ => by simp
  | x :: l, M, hp, hm => by
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : P x
    · rw [if_pos hx]
      have hxm := hm x (List.mem_cons_self) hx
      have hperm := (List.perm_cons_erase hxm).map c
      rw [hperm.sum_nat]
      simp only [List.map_cons, List.sum_cons]
      have := sum_inj P f c l (M.erase (f x)) hp.2 (fun y hy hPy =>
        (List.mem_erase_of_ne (fun e => hp.1 y hy hx hPy e.symm)).2 (hm y (List.mem_cons_of_mem _ hy) hPy))
      omega
    · rw [if_neg hx]
      have := sum_inj P f c l M hp.2 (fun y hy hPy => hm y (List.mem_cons_of_mem _ hy) hPy)
      omega

theorem sum_le3 {α : Type} (w a b : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, w x ≤ a x + b x) →
    (l.map w).sum ≤ (l.map a).sum + (l.map b).sum
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self)
    have h2 := sum_le3 w a b l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sum_const_range (c : Nat) : ∀ n, ((List.range n).map fun _ => c).sum = n * c
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_const_range c n]
    simp [Nat.succ_mul]

/-! ## A user block in the subtree of a non-empty group -/

theorem not_empty {g : GroupDesc} (h : ¬ GroupEmpty g) :
    ∃ j, ∃ hj : j < g.slots.length, ∀ hd, g.slots[j] ≠ .free hd := by
  refine Classical.byContradiction fun hc => h fun sl hsl => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hsl
  refine Classical.byContradiction fun hn => hc ⟨j, hj, fun hd e => hn ⟨hd, e⟩⟩

theorem sub_blk {st : MallocngState} (hsi : StateInv st) (hx : MExtraInv st) :
    ∀ n, ∀ x ∈ st.groups, x.sc < n → ¬ GroupEmpty x →
      ∃ y ∈ st.groups, ∃ j, ∃ hj : j < y.slots.length, ∃ aid req off,
        y.slots[j] = .userAlloc aid req off ∧ (y = x ∨ Anc st x y) := by
  intro n
  induction n with
  | zero => intro x _ h; omega
  | succ n ih =>
    intro x hxg hlt hne
    obtain ⟨j, hj, hnf⟩ := not_empty hne
    have hw := wf_slot (si_wf hsi x hxg) j hj
    revert hnf hw
    cases hs : x.slots[j] with
    | free hd => intro hnf; exact absurd rfl (hnf hd)
    | userAlloc aid req off => intro _ _; exact ⟨x, hxg, j, hj, aid, req, off, hs, Or.inl rfl⟩
    | nestedGroup cid preq off =>
      intro _ hw
      obtain ⟨_, _, _, hb, cg, hcg, hid, hcsc, hmp, _, hdep, haddr, hpreq⟩ := hw
      have hch : IsChild st x cg := by
        subst hpreq; subst hid
        exact ⟨hxg, hcg, hmp, hdep, j, hj, off, hs, hb, haddr⟩
      have hcne : ¬ GroupEmpty cg := fun he => by have := (hx.1 cg hcg he).2; omega
      obtain ⟨y, hy, k, hk, aid, req, o, hsk, hyc⟩ := ih cg hcg (by omega) hcne
      refine ⟨y, hy, k, hk, aid, req, o, hsk, Or.inr ?_⟩
      rcases hyc with rfl | hyc
      · exact .child hch
      · exact .step hch hyc

theorem child_sc {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c) :
    c.sc < p.sc ∧ p.sc < 48 := by
  obtain ⟨hp, hcm, _, _, idx, hidx, off, hs, _, _⟩ := hc
  have hw := wf_slot (si_wf hsi p hp) idx hidx
  rw [hs] at hw
  obtain ⟨_, h48, _, _, cg, hcg, hid, hcsc, _⟩ := hw
  have : cg = c := nodup_map_inj (si_ids hsi) hcg hcm hid
  subst this
  exact ⟨hcsc, h48⟩

theorem anc_sc {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (h : Anc st p c) :
    c.sc < p.sc ∧ p.sc < 48 := by
  induction h with
  | child hc => exact child_sc hsi hc
  | step hc _ ih => have := child_sc hsi hc; omega

theorem mem_ub {st : MallocngState} {y : GroupDesc} (hy : y ∈ st.groups) {j : Nat}
    (hj : j < y.slots.length) {aid req off : Nat} (hs : y.slots[j] = .userAlloc aid req off) :
    (y.slotAddr j + BitVec.ofNat 64 (16 * off), req) ∈ userBlocks st := by
  unfold userBlocks
  rw [List.mem_flatMap]
  refine ⟨y, hy, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨(y.slots[j], j), ?_, ?_⟩
  · rw [List.mem_zipIdx_iff_getElem?]; simp [hj]
  · simp only [hs]

theorem slot_fp {st : MallocngState} (hsi : StateInv st) {y : GroupDesc} (hy : y ∈ st.groups)
    {j : Nat} (hj : j < y.slots.length) {aid req off : Nat}
    (hs : y.slots[j] = .userAlloc aid req off) :
    InFp y (y.slotAddr j + BitVec.ofNat 64 (16 * off)) := by
  have F := gfacts (si_wf hsi y hy)
  have hb := F.slot j hj off req (by rw [hs]; rfl)
  have hP := slotAddr_toNat hsi hy hj off (by omega)
  have := mul_succ_le (S := y.stride) (show j < y.lastIdx + 1 by have := F.len; omega)
  have := F.fp
  have := Q812C.stride_mod y
  unfold InFp InRange; rw [hP]; omega

theorem pa_ge (n : Nat) : n ≤ Arm64.pageAlignUp n := by
  simp only [Arm64.pageAlignUp, Arm64.PAGE_SIZE]; omega

/-- A busy group with its own mapping: a block in its mapping that pays for it. -/
theorem top_blk {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hx : MExtraInv st) (habs : MAbs st L) {x : GroupDesc}
    (hxg : x ∈ st.groups) (hne : ¬ GroupEmpty x) :
    ∃ e ∈ L, InFp x e.1 ∧ x.mapPages * 4096 ≤ mallocPhysCost e.2 := by
  obtain ⟨y, hy, j, hj, aid, req, off, hs, hyx⟩ := sub_blk hsi hx _ x hxg (Nat.lt_succ_self _) hne
  refine ⟨_, (List.Perm.mem_iff habs).2 (mem_ub hy hj hs), ?_, ?_⟩
  · have := slot_fp hsi hy hj hs
    rcases hyx with rfl | hyx
    · exact this
    · exact anc_fp hsi hyx this
  · have hw := wf_slot (si_wf hsi y hy) j hj
    rw [hs] at hw
    obtain ⟨_, _, hoff, hfit, hth, h63⟩ := hw
    have h9 : x.sc < 48 ∨ x.sc = MMAP_SC := (si_wf hsi x hxg).2.2.2.2.2.2.2.2.1
    unfold mallocPhysCost mmapThreshold
    simp only
    rcases h9 with h9 | h9
    · have h264 := hx.2.2 x hxg h9
      have hysc : y.sc < 48 := by
        rcases hyx with rfl | hyx
        · exact h9
        · have := anc_sc hsi hyx; omega
      have : req < 131052 := by
        refine Nat.lt_of_not_le fun h => ?_
        have := hth (by unfold MMAP_THRESHOLD; omega)
        unfold MMAP_SC at this; omega
      rw [if_pos this]; omega
    · rcases hyx with rfl | hyx
      · have := h63 h9
        have := pa_ge (req + 20)
        split <;> omega
      · have := anc_sc hsi hyx; unfold MMAP_SC at h9; omega

/-! ## The bound -/

open Classical in
/-- The group mappings weigh at most the live blocks' cost and 48 retained groups. -/
theorem mPhys_le {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hx : MExtraInv st) (hsep : MSep env st rs) (habs : MAbs st L) :
    (st.groups.map GroupDesc.physBytes).sum ≤
      (L.map fun e => mallocPhysCost e.2).sum + 48 * 1081344 := by
  let P : GroupDesc → Prop := fun x => x ∈ st.groups ∧ 0 < x.mapPages ∧ ¬ GroupEmpty x
  have hb : ∀ x, P x → ∃ e ∈ L, InFp x e.1 ∧ x.mapPages * 4096 ≤ mallocPhysCost e.2 :=
    fun x hP => top_blk (env := env) (rs := rs) hsi hx habs hP.1 hP.2.2
  let blk : GroupDesc → BitVec 64 × Nat := fun x =>
    if h : P x then Classical.choose (hb x h) else (0#64, 0)
  have hblk : ∀ x (h : P x), blk x ∈ L ∧ InFp x (blk x).1 ∧
      x.mapPages * 4096 ≤ mallocPhysCost (blk x).2 := by
    intro x h
    have := Classical.choose_spec (hb x h)
    simp only [blk, dif_pos h]
    exact ⟨this.1, this.2⟩
  let a : GroupDesc → Nat := fun x => if P x then mallocPhysCost (blk x).2 else 0
  let b : GroupDesc → Nat := fun x => if GroupEmpty x then 1081344 else 0
  have hpw : (st.groups.map GroupDesc.groupId).Nodup := si_ids hsi
  have hpw' : st.groups.Pairwise (fun x y => x.groupId ≠ y.groupId) :=
    List.Pairwise.of_map _ (fun _ _ h => h) hpw
  have step : ∀ x ∈ st.groups, x.physBytes ≤ a x + b x := by
    intro x hxg
    unfold GroupDesc.physBytes
    by_cases he : GroupEmpty x
    · have h1 := hx.1 x hxg he
      have := hx.2.2 x hxg h1.1
      simp only [b, if_pos he]; omega
    · by_cases hm : 0 < x.mapPages
      · have hP : P x := ⟨hxg, hm, he⟩
        have := (hblk x hP).2.2
        simp only [a, if_pos hP]; omega
      · omega
  have s1 := sum_le3 GroupDesc.physBytes a b st.groups step
  have s2 : (st.groups.map a).sum ≤ (L.map fun e => mallocPhysCost e.2).sum := by
    have := sum_inj P blk (fun e => mallocPhysCost e.2) st.groups L ?_ (fun x _ hP => (hblk x hP).1)
    · exact this
    · refine hpw'.imp_of_mem (fun {x y} hx' hy' hne hPx hPy he => ?_)
      have i1 := (hblk x hPx).2.1
      have i2 := (hblk y hPy).2.1
      rw [he] at i1
      exact hsep.2.1 x hPx.1 y hPy.1 hPx.2.1 hPy.2.1 hne _ ((fp_top_eq hPx.2.1).1 i1)
        ((fp_top_eq hPy.2.1).1 i2)
  have s3 : (st.groups.map b).sum ≤ 48 * 1081344 := by
    have := sum_inj GroupEmpty GroupDesc.sc (fun _ => 1081344) st.groups (List.range 48) ?_ ?_
    · rw [sum_const_range] at this; exact this
    · refine hpw'.imp_of_mem (fun {x y} hx' hy' hne he1 he2 hsc => ?_)
      exact hne (hx.2.1 x hx' y hy' he1 he2 hsc)
    · intro x hxg he
      exact List.mem_range.2 (hx.1 x hxg he).1
  omega

end Q812My4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`, `mremap` path: the decoded group and the facts before the call

From `MInv_v4` and the decode of a live block of size class 63 (`decode63`): the block is the
single slot of a group `g` with its own mapping (`SX`). Its mapping is page-aligned, read-write,
anonymous and allocator-owned (`own`), and the new mapping size fits the physical budget
(`phys_ok`, through `Q812My4.mPhys_le`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812Re.V4

/-- The decoded size-class-63 block: `MInv_v4`'s witness at `E` and the block's group. -/
structure SX (env : HeapEnv) (p : HeapArgs) (E : State) (st : MallocngState)
    (rs : List (BitVec 64 × Nat)) (g : GroupDesc) (aid r0 off : Nat) : Prop where
  hsi : StateInv st
  hext : MExtraInv st
  hnet : NoEmptyTrimmed st
  hrep : MRep E st
  hsep : MSep env st rs
  habs : MAbs st p.L
  hlive : HeapLive env p.L E
  hstart : MStart env p.L st E
  hacct : MAcct p.L p.R p.b p.n p.t st rs E
  hl3 : E.mem.read8 (libcAddr + 3#64) = 0#8
  hl48 : readLe E.mem (libcAddr + 48#64) 8 = 4096
  hx3 : MExtra3 env E st rs
  hy : AvailNotLazy E st
  hg : g ∈ st.groups
  h63 : g.sc = 63
  hsl : g.slots = [.userAlloc aid r0 off]
  he : blockAt p.L p.idx = some (g.slotAddr 0 + BitVec.ofNat 64 (16 * off), r0)

theorem slots_one {g : GroupDesc} (hl : g.slots.length = 1) {sl : SlotStatus}
    (h0 : g.slots[0]'(by omega) = sl) : g.slots = [sl] := by
  cases hs : g.slots with
  | nil => rw [hs] at hl; simp at hl
  | cons a t =>
    rw [hs] at hl
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst ht
    simp only [hs, List.getElem_cons_zero] at h0
    rw [h0]

/-- The decode of a size-class-63 block. -/
theorem decode63 {env : HeapEnv} {p : HeapArgs} {E : State} {e : BitVec 64 × Nat}
    (hmi : MInv_v4 env p.L p.R p.b p.n p.t E) (he : blockAt p.L p.idx = some e)
    {M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8} {AV FM : BitVec 32}
    {U : BitVec 16} {Rw : BitVec 32}
    (hD : DF E.mem e.1 M F K hb W F16 F8 AV FM U Rw) (h63 : F16.toNat / 64 % 64 = 63) :
    ∃ st rs g aid r0 off, SX env p E st rs g aid r0 off ∧
      e = (g.slotAddr 0 + BitVec.ofNat 64 (16 * off), r0) ∧ M = g.metaAddr ∧ F = Q812C.zF g ∧
      hb = Q812C.zHb g 0 r0 off ∧ W = Q812C.zW g 0 off ∧ F8 = Q812C.zF8 g := by
  obtain ⟨st, rs, hsi, hext, hnet, hrep, hsep, habs, hlive, hstart, hacct, hl3, hl48, hx3, hy⟩ := hmi
  have hmem : e ∈ p.L := List.mem_of_getElem? he
  obtain ⟨g, hg, idx, hidx, aid, r0, off, hs, he'⟩ := mem_userBlocks ((List.Perm.mem_iff habs).1 hmem)
  subst he'
  have Az := Q812C.azf_of hsi hrep hg hidx hs
  have N := Q812C.azn_of hsi hrep hg hidx hs
  obtain ⟨eM, eF, eK, ehb, eW, eF16, eF8, eAV, eFM⟩ := AZ.uniq_all hD.az Az.az
  have eF16' : F16 = Q812C.zF16 g := eF16
  subst eF16'
  have hsc : g.sc = 63 := by rw [← N.sc]; exact h63
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hli : g.lastIdx = 0 := (hwf.2.2.2.2.2.2.2.2.2.1 (by rw [hsc]; rfl)).1
  have hlen : g.slots.length = 1 := by rw [F.len, hli]
  have hi0 : idx = 0 := by omega
  subst hi0
  refine ⟨st, rs, g, aid, r0, off, ⟨hsi, hext, hnet, hrep, hsep, habs, hlive, hstart, hacct, hl3,
    hl48, hx3, hy, hg, hsc, slots_one hlen hs, he⟩, rfl, eM, eF, ehb, ?_, eF8⟩
  rw [eW]; rfl

section
variable {env : HeapEnv} {p : HeapArgs} {E : State} {st : MallocngState}
  {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {aid r0 off : Nat}

theorem SX.wf (X : SX env p E st rs g aid r0 off) : GroupWf st g := si_wf X.hsi g X.hg

theorem SX.li (X : SX env p E st rs g aid r0 off) : g.lastIdx = 0 :=
  (X.wf.2.2.2.2.2.2.2.2.2.1 (by rw [X.h63]; rfl)).1

theorem SX.mp (X : SX env p E st rs g aid r0 off) : 0 < g.mapPages :=
  (X.wf.2.2.2.2.2.2.2.2.2.1 (by rw [X.h63]; rfl)).2.1

theorem SX.top (X : SX env p E st rs g aid r0 off) :
    g.nestedBytes = 0 ∧ PURE_MMAP_MIN_ADDR ≤ g.groupAddr.toNat ∧ g.groupAddr.toNat % 4096 = 0 ∧
      16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 ∧
      g.groupAddr.toNat + g.mapPages * 4096 ≤ PURE_USER_VA_LIMIT :=
  X.wf.2.2.2.2.2.2.2.2.2.2.2.1 X.mp

theorem SX.stride (X : SX env p E st rs g aid r0 off) : g.stride = g.mapPages * 4096 - 16 := by
  unfold GroupDesc.stride groupStride
  simp only [X.h63]; simp

theorem SX.hidx (X : SX env p E st rs g aid r0 off) : 0 < g.slots.length := by
  rw [X.hsl]; simp

theorem SX.hs (X : SX env p E st rs g aid r0 off) :
    g.slots[0]'X.hidx = .userAlloc aid r0 off := by
  simp only [X.hsl, List.getElem_cons_zero]

/-- The slot clause of the block. -/
theorem SX.slot (X : SX env p E st rs g aid r0 off) :
    off ≤ 255 ∧ 16 * off + r0 + 4 ≤ g.stride ∧
      g.mapPages * 4096 - (16 + 16 * off + r0 + 4) < 4096 := by
  have h := wf_slot X.wf 0 X.hidx
  rw [X.hs] at h
  obtain ⟨_, _, h1, h2, _, h3⟩ := h
  exact ⟨h1, h2, h3 X.h63⟩

theorem SX.gx (X : SX env p E st rs g aid r0 off) : Q812Rq.GX env st rs p.L g 0 aid r0 off :=
  ⟨X.hsi, X.hsep, X.habs, X.hg, X.hidx, X.hs⟩

theorem SX.sa0 (X : SX env p E st rs g aid r0 off) : g.slotAddr 0 = g.groupAddr + 16#64 := by
  unfold GroupDesc.slotAddr; simp

theorem SX.pTo (X : SX env p E st rs g aid r0 off) :
    (g.slotAddr 0 + BitVec.ofNat 64 (16 * off)).toNat = g.groupAddr.toNat + 16 + 16 * off := by
  rw [X.gx.pTo]; simp only [Nat.zero_mul, Nat.add_zero]; omega

theorem SX.bound (X : SX env p E st rs g aid r0 off) :
    g.groupAddr.toNat + g.mapPages * 4096 ≤ 2 ^ 48 := by
  have := X.top.2.2.2.2; unfold PURE_USER_VA_LIMIT at this; exact this

/-- `(a - G) < L` is `a ∈ [G, G + L)` when the range does not wrap. -/
theorem sub_lt_iff {G a : BitVec 64} {L : Nat} (h : G.toNat + L ≤ 2 ^ 64) :
    (a - G).toNat < L ↔ InRange G L a := by
  unfold InRange
  rw [BitVec.toNat_sub]
  have := a.isLt; have := G.isLt
  constructor
  · intro h1
    by_cases hc : G.toNat ≤ a.toNat
    · omega
    · exfalso
      rw [show 2 ^ 64 - G.toNat + a.toNat = 2 ^ 64 - (G.toNat - a.toNat) by omega,
        Nat.mod_eq_of_lt (by omega)] at h1
      omega
  · intro ⟨h1, h2⟩
    rw [show 2 ^ 64 - G.toNat + a.toNat = 2 ^ 64 + (a.toNat - G.toNat) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

theorem anc_mp0 {p c : GroupDesc} (h : Anc st p c) : c.mapPages = 0 := by
  induction h with
  | child hc => exact hc.2.2.1
  | step _ _ ih => exact ih

/-- A byte of the group's mapping: allocator-owned, off the image, in no live block but `e`. -/
theorem SX.own (X : SX env p E st rs g aid r0 off) {a : BitVec 64}
    (ha : InRange g.groupAddr (g.mapPages * 4096) a) :
    ¬ env.others a ∧ ¬ InImage a ∧
      (¬ InLive p.L a ∨ InRange (g.slotAddr 0 + BitVec.ofNat 64 (16 * off)) r0 a) := by
  have htop : InTopGroup st a := ⟨g, X.hg, X.mp, ha⟩
  have h1 := X.hsep.1 a (Or.inl htop)
  refine ⟨h1.2.2.1, h1.2.2.2, ?_⟩
  by_cases hl : InLive p.L a
  · right
    obtain ⟨h, hh, j, hj, aid', req', off', hs', hb', hin⟩ := live_slot X.hsi X.habs hl
    have hfh := slotInt_fp X.hsi hh hj hb' hin
    have hfg : InFp g a := (fp_top_eq X.mp).2 ha
    rcases tri X.hsi X.hsep _ g h X.hg hh (Nat.lt_succ_self _) hfg hfh with e | e | e
    · subst e
      have hj0 : j = 0 := by have := X.hsl; rw [this] at hj; simp at hj; omega
      subst hj0
      rw [X.hs] at hs'
      cases hs'
      have := X.pTo
      unfold InSlotInt at hin; unfold InRange; omega
    · have := (Q812My4.anc_sc X.hsi e).2; rw [X.h63] at this; omega
    · have := anc_mp0 e; have := X.mp; omega
  · left; exact hl

/-! ## The physical budget -/

theorem pa_le (n : Nat) : Arm64.pageAlignUp n ≤ n + 4095 := by
  simp only [Arm64.pageAlignUp, Arm64.PAGE_SIZE]; omega

/-- The new mapping fits: `needed ≤ physMemAvail` (V4-AUDIT §5). -/
theorem SX.phys (X : SX env p E st rs g aid r0 off) {Nd : Nat}
    (hNd : Nd ≤ mallocPhysCost p.req) (hpre : mallocPhysCost p.req ≤ p.b) :
    Nd ≤ E.physMemAvail := by
  obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := X.hacct
  have hle := Q812My4.mPhys_le X.hsi X.hext X.hsep X.habs
  unfold ChachaPolyCt.mPhys at a4
  unfold heapInitReserve vaReserveBytes at a4
  generalize (p.L.map fun e => mallocPhysCost e.2).sum = S at a1 hle
  generalize (st.groups.map GroupDesc.physBytes).sum = T at a4 hle
  generalize st.metaAreas.length = A at a4 a9
  omega

end

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`, `mremap` path: local memory transfer and the remapped memory

* `Ag m m' a`: the byte `a` has the same permission, VM metadata and value in `m` and `m'`; the
  representation pieces (`GroupRep`, `CtxRep`, `MetaAreaRep`, `FreeMetaRep`) carry over when every
  byte they mention agrees (`groupRep_ag`, …), the local versions of `Frame2`'s `_tr` lemmas;
* `RM m m1 G Lw nw Nd`: `m1` is `m` with the read-write anonymous range `[G, G + Lw)` moved to
  `[nw, nw + Nd)` (the `mremap` outcome, or nothing when `nw = G`, `Nd = Lw`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812My4

/-- The byte `a` agrees in `m` and `m'`. -/
def Ag (m m' : Memory) (a : BitVec 64) : Prop :=
  m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a ∧ m'.read8 a = m.read8 a

theorem Ag.of_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) : Ag m m' a := by
  unfold Ag Mem.perm Mem.vmMeta Mem.read8; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem Ag.trans {m m' m'' : Memory} {a : BitVec 64} (h : Ag m m' a) (h' : Ag m' m'' a) :
    Ag m m'' a :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem Ag.isRw {m m' : Memory} {a : BitVec 64} (h : Ag m m' a) (hr : IsRw m a) : IsRw m' a :=
  Q772.isRw_congr ⟨h.1, h.2.1⟩ hr

theorem bytesAt_ag {m m' : Memory} {P : BitVec 64 → Prop} (hP : ∀ a, P a → Ag m m' a)
    {a : BitVec 64} {bs : List (BitVec 8)} (h : ∀ i < bs.length, P (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := by
  intro i hi
  obtain ⟨h1, h2⟩ := hb i hi
  have := hP _ (h i hi)
  exact ⟨this.isRw h1, by rw [this.2.2]; exact h2⟩

theorem bytesAt_agO {m m' : Memory} (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → Ag m m' (G + BitVec.ofNat 64 y)) (x : Nat) {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, Q (x + i)) (hb : BytesAt m (G + BitVec.ofNat 64 x) bs) :
    BytesAt m' (G + BitVec.ofNat 64 x) bs :=
  bytesAt_ag (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨x + i, h i hi, add_ofNat_add _ _ _⟩) hb

theorem bytesAt_agO0 {m m' : Memory} (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → Ag m m' (G + BitVec.ofNat 64 y)) {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, Q i) (hb : BytesAt m G bs) : BytesAt m' G bs :=
  bytesAt_ag (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨i, h i hi, rfl⟩) hb

/-! ## Groups -/

theorem slotRep_ag {m m' : Memory} {g : GroupDesc} (F : GFacts g) {idx : Nat}
    (hidx : idx < g.slots.length)
    (hb : ∀ y, 12 + idx * g.stride ≤ y → y < 12 + idx * g.stride + g.stride →
      Ag m m' (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotRep m g (g.slots[idx]) idx) : SlotRep m' g (g.slots[idx]) idx := by
  have hbnd := F.slot idx hidx
  have hS := F.stride
  have hb' : ∀ y, (12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride) →
      Ag m m' (g.groupAddr + BitVec.ofNat 64 y) := fun y hy => hb y hy.1 hy.2
  generalize g.slots[idx] = sl at h hbnd ⊢
  cases sl with
  | free hdr =>
    cases hdr with
    | none =>
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h
    | some p =>
      obtain ⟨b3, off16⟩ := p
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h
  | userAlloc aid req off =>
    have hor := hbnd off req rfl
    dsimp only [SlotRep] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · unfold SlotPrefixRep at h1 ⊢
      split
      · rename_i h0
        rw [if_pos h0, sa_sub4] at h1; rw [sa_sub4]
        exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [ibHeaderBytes, len_leBytes16] at hi; omega⟩) h1
      · rename_i h0
        rw [if_neg h0, sa_sub4, sa_off_sub4] at h1; rw [sa_sub4, sa_off_sub4]
        exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.1,
          bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [ibHeaderBytes, len_leBytes16] at hi; omega⟩) h1.2⟩
    · unfold SlotSuffixRep at h2 ⊢
      rw [sa_off, se_sub5] at *
      split
      · trivial
      · rename_i h0; rw [if_neg h0] at h2
        split
        · rename_i h1'; rw [if_pos h1'] at h2
          exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2
        · rename_i h1'; rw [if_neg h1'] at h2
          split
          · rename_i h2'; rw [if_pos h2'] at h2
            exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32] at hi; omega⟩) h2
          · rename_i h2'; rw [if_neg h2'] at h2
            exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2.1,
              bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32] at hi; omega⟩) h2.2⟩
  | nestedGroup cid preq off =>
    have hor := hbnd off preq rfl
    dsimp only [SlotRep] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · unfold SlotPrefixRep at h1 ⊢
      split
      · rename_i h0
        rw [if_pos h0, sa_sub4] at h1; rw [sa_sub4]
        exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1
      · rename_i h0
        rw [if_neg h0, sa_sub4, sa_off_sub4] at h1; rw [sa_sub4, sa_off_sub4]
        exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.1,
          bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.2⟩
    · unfold SlotSuffixRep at h2 ⊢
      rw [sa_off, se_sub5] at *
      split
      · trivial
      · rename_i h0; rw [if_neg h0] at h2
        split
        · rename_i h1'; rw [if_pos h1'] at h2
          exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2
        · rename_i h1'; rw [if_neg h1'] at h2
          split
          · rename_i h2'; rw [if_pos h2'] at h2
            exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32] at hi; omega⟩) h2
          · rename_i h2'; rw [if_neg h2'] at h2
            exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2.1,
              bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32] at hi; omega⟩) h2.2⟩

/-- A group whose footprint and `meta` agree. -/
theorem groupRep_ag {m m' : Memory} {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → Ag m m' (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 → Ag m m' (g.metaAddr + BitVec.ofNat 64 y))
    (h : GroupRep m g) : GroupRep m' g := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hfp := F.fp
  have hS := F.stride
  have hm' : ∀ y, y < 40 → Ag m m' (g.metaAddr + BitVec.ofNat 64 y) := hm
  have hb' : ∀ y, y < fpLen g → Ag m m' (g.groupAddr + BitVec.ofNat 64 y) := hb
  have a8 := hb 8 (by omega)
  simp only [BitVec.ofNat] at a8
  refine ⟨bytesAt_agO0 _ hm' (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_agO _ hm' 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_agO _ hm' 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    bytesAt_agO _ hm' 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4,
    bytesAt_agO _ hm' 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_agO _ hm' 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_agO0 _ hb' (fun i hi => by rw [len_leBytes64] at hi; omega) h7,
    (hb 8 (by omega)).isRw h8, by rw [(hb 8 (by omega)).2.2]; exact h9,
    ?_, fun idx hidx => slotRep_ag F hidx (fun y y1 y2 => hb y (by
      have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; omega)
      omega)) (h11 idx hidx), ?_, ?_⟩
  · intro i hi
    have := (hb (9 + i) (by omega))
    rw [← add_ofNat_add] at this
    exact this.isRw (h10 i hi)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    have ht := F.top hpos
    have hfl : fpLen g = g.mapPages * 4096 := by unfold fpLen; simp [hpos]
    refine ⟨bytesAt_agO _ hb' _ (fun i hi => by simp at hi; omega) e1, fun i hi => ?_⟩
    exact (hb i (by omega)).isRw (e2 i hi)
  · intro h0 hlt
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact bytesAt_agO _ hb' _ (fun i hi => by simp at hi; omega) (h13 h0 hlt)

theorem ctxRep_ag {m m' : Memory} {st : MallocngState}
    (hs : ∀ a, HeapStatic a → Ag m m' a) (h : CtxRep m st) : CtxRep m' st := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨bytesAt_ag hs ?_ c1, bytesAt_ag hs ?_ c2, bytesAt_ag hs ?_ c3,
    bytesAt_ag hs ?_ c4, bytesAt_ag hs ?_ c5, bytesAt_ag hs ?_ c6, bytesAt_ag hs ?_ c7,
    bytesAt_ag hs ?_ c8, bytesAt_ag hs ?_ c9, bytesAt_ag hs ?_ c10,
    bytesAt_ag hs ?_ c11, fun sc hsc => bytesAt_ag hs ?_ (c12 sc hsc),
    fun sc hsc => bytesAt_ag hs ?_ (c13 sc hsc), fun sc hsc => bytesAt_ag hs ?_ (c14 sc hsc),
    fun sc hsc => bytesAt_ag hs ?_ (c15 sc hsc), bytesAt_ag hs ?_ c16,
    bytesAt_ag hs ?_ c17, bytesAt_ag hs ?_ c18, bytesAt_ag hs ?_ c19,
    bytesAt_ag hs ?_ c20⟩
  all_goals
    intro i hi
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    bv_omega

theorem metaAreaRep_ag {m m' : Memory} {st : MallocngState} (hsi : StateInv st)
    {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas)
    (hpv : ∀ y, y < 4096 → (m'.perm (ma.base + BitVec.ofNat 64 y) = m.perm (ma.base + BitVec.ofNat 64 y) ∧
      m'.vmMeta (ma.base + BitVec.ofNat 64 y) = m.vmMeta (ma.base + BitVec.ofNat 64 y)))
    (hag : ∀ y, y < 24 → Ag m m' (ma.base + BitVec.ofNat 64 y))
    (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i hi => Q772.isRw_congr (hpv i hi) (h1 i hi),
    bytesAt_agO0 _ hag (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    fun hn => bytesAt_agO _ hag 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (h3 hn),
    bytesAt_agO _ hag 16 (fun i hi => by rw [len_leBytes32] at hi; omega) h4⟩

theorem freeMetaRep_ag {m m' : Memory} {ring : List (BitVec 64)} {i : Nat} {x : BitVec 64}
    (hag : ∀ y, y < 16 → Ag m m' (x + BitVec.ofNat 64 y))
    (h : FreeMetaRep m ring i x) : FreeMetaRep m' ring i x := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨bytesAt_agO0 _ hag (fun i hi => by rw [len_leBytes64] at hi; omega) h1, ?_⟩
  have h2' : BytesAt m (x + BitVec.ofNat 64 8) (leBytes64 (ringNext ring i)) := h2
  exact bytesAt_agO _ hag 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2'

/-! ## The moved range -/

/-- `m1` is `m` with the read-write range `[G, G + Lw)` moved to `[nw, nw + Nd)`. -/
structure RM (m m1 : Memory) (G : BitVec 64) (Lw : Nat) (nw : BitVec 64) (Nd : Nat) : Prop where
  out : ∀ a, ¬ (a - nw).toNat < Nd → ¬ (a - G).toNat < Lw → m1.cells a = m.cells a
  old : ∀ a, ¬ (a - nw).toNat < Nd → (a - G).toNat < Lw → m1.perm a = none
  newRw : ∀ a, (a - nw).toNat < Nd → IsRw m1 a
  newAn : ∀ a, (a - nw).toNat < Nd → m1.isAnon a = true
  newC : ∀ a, (a - nw).toNat < Nd → (a - nw).toNat < Lw →
    m1.read8 a = m.read8 (G + BitVec.ofNat 64 (a - nw).toNat)
  unm : ∀ a, (a - nw).toNat < Nd → ¬ (a - G).toNat < Lw → m.perm a = none

theorem sub_add_toNat (G a : BitVec 64) : G + BitVec.ofNat 64 (a - G).toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem rm_same {m : Memory} {G : BitVec 64} {Lw : Nat}
    (hrw : ∀ i < Lw, IsRw m (G + BitVec.ofNat 64 i))
    (han : ∀ i < Lw, m.isAnon (G + BitVec.ofNat 64 i) = true) : RM m m G Lw G Lw := by
  refine ⟨fun _ _ _ => rfl, fun a h1 h2 => absurd h2 h1, fun a ha => ?_, fun a ha => ?_,
    fun a _ _ => by rw [sub_add_toNat], fun a h1 h2 => absurd h1 h2⟩
  · simpa only [sub_add_toNat] using hrw _ ha
  · simpa only [sub_add_toNat] using han _ ha

theorem isLazyFree_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : m.isLazyFree a = false := by
  obtain ⟨hp, hr⟩ := h
  unfold Mem.perm at hp
  unfold Mem.metaReadable at hr
  unfold Mem.isLazyFree
  rcases hc : m.cells a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;> rw [hc] at hp hr <;> simp at hp
  simp only [VmMeta.readable, Bool.not_eq_true'] at hr
  exact hr

theorem rm_move {m : Memory} {G nw : BitVec 64} {Lw Nd : Nat}
    (hrw : ∀ i < Lw, IsRw m (G + BitVec.ofNat 64 i))
    (han : ∀ i < Lw, m.isAnon (G + BitVec.ofNat 64 i) = true)
    (hv : ValidMmapAddr (m.unmapNonFrozen G Lw) nw Nd) : RM m (m.remapRw G Lw nw Nd) G Lw nw Nd := by
  have rwOld : ∀ a, (a - G).toNat < Lw → IsRw m a := fun a ha => by
    have := hrw _ ha; rwa [sub_add_toNat] at this
  have unm : ∀ a, (a - nw).toNat < Nd → ¬ (a - G).toNat < Lw → m.perm a = none := by
    intro a hn ho
    have := Q812R4S.canMap_none hv.2.2.2.2.2 hn
    unfold Mem.perm at this ⊢
    rw [Q812R4S.unmapNF_cells ho] at this
    exact this
  have nfz : ∀ a, (a - nw).toNat < Nd → (m.perm a).frozen = false := by
    intro a hn
    by_cases ho : (a - G).toNat < Lw
    · rw [(rwOld a ho).1]; rfl
    · rw [unm a hn ho]
  have cnew := fun a hn => Q812R4S.remap_cells_new m G Lw nw Nd (nfz a hn) hn
  refine ⟨fun a h1 h2 => Q812R4S.remap_cells_out _ _ _ _ _ h1 h2, fun a h1 h2 => ?_,
    fun a hn => ?_, fun a hn => ?_, fun a hn hl => ?_, unm⟩
  · unfold Mem.perm
    rw [Q812R4S.remap_cells_old _ _ _ _ _ (by rw [(rwOld a h2).1]; rfl) h1 h2]
  · unfold IsRw Mem.perm Mem.metaReadable
    rw [cnew a hn]
    refine ⟨rfl, ?_⟩
    by_cases hl : (a - nw).toNat < Lw
    · rw [if_pos hl, isLazyFree_rw (hrw _ hl)]; rfl
    · rw [if_neg hl]; rfl
  · unfold Mem.isAnon
    rw [cnew a hn]
    by_cases hl : (a - nw).toNat < Lw
    · rw [if_pos hl]; exact han _ hl
    · rw [if_neg hl]
  · unfold Mem.read8
    rw [cnew a hn]
    rw [if_pos hl, if_pos hl]; rfl

section
variable {m m1 : Memory} {G nw : BitVec 64} {Lw Nd : Nat}

theorem RM.ag (R : RM m m1 G Lw nw Nd) {a : BitVec 64} (h1 : ¬ (a - nw).toNat < Nd)
    (h2 : ¬ (a - G).toNat < Lw) : Ag m m1 a := Ag.of_cells (R.out a h1 h2)

/-- A byte mapped in `m` off the old range is off the new range. -/
theorem RM.notNew (R : RM m m1 G Lw nw Nd) {a : BitVec 64} (hm : (m.perm a).isSome)
    (ho : ¬ (a - G).toNat < Lw) : ¬ (a - nw).toNat < Nd := by
  intro hn
  rw [R.unm a hn ho] at hm
  exact absurd hm (by decide)

end

end Q812My4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`, `mremap` path: the setting after the call

`PX`: the decoded group (`SX`), the memory `m1` after the call (`RM`: the group's mapping moved
to `[nw, nw + Nd)`), the new size `Nd = (n + 4115 + base) & -4096`, the budget. From it: the
new range is off the image (`img`), off `others` and the other live blocks; the stores of the
path (`g->mem`, `g->maplen`, `*end`, `set_size`) write the two `meta` words and bytes of the new
range only (`wrote`), so every other byte agrees with the call's base `E` (`agE`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812My4

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812Re.V4

/-- The setting after the `mremap` call (or its skip). -/
structure PX (env : HeapEnv) (p : HeapArgs) (E : State) (st : MallocngState)
    (rs : List (BitVec 64 × Nat)) (g : GroupDesc) (aid r0 off : Nat) (m1 : Memory) (nw : BitVec 64)
    (Nd ph : Nat) : Prop where
  X : SX env p E st rs g aid r0 off
  R : RM E.mem m1 g.groupAddr (g.mapPages * 4096) nw Nd
  nw0 : 2 ^ 16 ≤ nw.toNat
  nwA : nw.toNat % 4096 = 0
  nwT : nw.toNat + Nd ≤ 2 ^ 48
  hNd : Nd = (p.req + 4115 + 16 * off) / 4096 * 4096
  big : 131051 < p.req
  pre : 1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧ mapCountCost p.req + 4 ≤ p.n ∧
    mapByteCost p.req ≤ p.t
  hph : ph + Nd = E.physMemAvail + g.mapPages * 4096
  hro : Q812C.RoData E.mem

/-! ## Arithmetic -/

theorem SX.rlt {env : HeapEnv} {p : HeapArgs} {E : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {aid r0 off : Nat}
    (X : SX env p E st rs g aid r0 off) : p.R + 2 ^ 17 ≤ 2 ^ 48 := by
  obtain ⟨Bh, Nh, Th, I0, T0, ivs, -, -, -, -, -, -, -, hva, -⟩ := X.hacct
  unfold HeapVaFits VaFits maxMapBytes at hva
  have hp : p.R + 20 ≤ Arm64.pageAlignUp (p.R + 20) := by
    simp only [Arm64.pageAlignUp, Arm64.PAGE_SIZE]; omega
  have hM0 := Nat.le_max_left (Arm64.pageAlignUp (p.R + 20) + 2 ^ 16)
    (2 ^ 12 * (Nh + vaReserveCount + 2) + 2 ^ 21)
  generalize max (Arm64.pageAlignUp (p.R + 20) + 2 ^ 16) (2 ^ 12 * (Nh + vaReserveCount + 2) + 2 ^ 21)
    = M at hva hM0
  have : M ≤ (I0 + (Nh + vaReserveCount) + 1) * M := Nat.le_mul_of_pos_left M (by omega)
  omega

section
variable {env : HeapEnv} {p : HeapArgs} {E : State} {st : MallocngState}
  {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {aid r0 off : Nat} {m1 : Memory} {nw : BitVec 64}
  {Nd ph : Nat}

theorem PX.req48 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) : p.req + 2 ^ 17 ≤ 2 ^ 48 := by
  have := Q.X.rlt; have := Q.pre.2.1; omega

theorem PX.offle (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) : off ≤ 255 := Q.X.slot.1

/-- The new mapping's numbers. -/
theorem PX.nd (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    Nd % 4096 = 0 ∧ 16 + 16 * off + p.req + 4 ≤ Nd ∧ Nd - (16 + 16 * off + p.req + 4) < 4096 ∧
      0x13000 ≤ Nd := by
  have := Q.hNd; have := Q.big; have := Q.offle
  omega

theorem PX.lw (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    16 + 16 * off + r0 + 4 ≤ g.mapPages * 4096 ∧ 0 < g.mapPages := by
  have := Q.X.slot.2.1; have := Q.X.stride; have := Q.X.mp
  omega

theorem PX.nwT' (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) : nw.toNat + Nd ≤ 2 ^ 64 := by
  have := Q.nwT; omega

/-! ## Offsets in the new range -/

theorem nw_off (nw : BitVec 64) {y : Nat} (hy : y < 2 ^ 64) : ((nw + BitVec.ofNat 64 y) - nw).toNat = y := by
  rw [add_sub_left', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]

theorem nw_inj (nw : BitVec 64) {y y' : Nat} (hy : y < 2 ^ 64) (hy' : y' < 2 ^ 64)
    (h : nw + BitVec.ofNat 64 y = nw + BitVec.ofNat 64 y') : y = y' := by
  have := congrArg (fun a => (a - nw).toNat) h
  rwa [nw_off nw hy, nw_off nw hy'] at this

theorem PX.newOf (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {y : Nat} (hy : y < Nd) :
    ((nw + BitVec.ofNat 64 y) - nw).toNat < Nd := by
  rw [nw_off nw (by have := Q.nwT; omega)]; exact hy

/-- A byte of the new range at offset `y` agrees with the old mapping's byte `y`. -/
theorem PX.newC (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {y : Nat} (hy : y < Nd)
    (hl : y < g.mapPages * 4096) :
    m1.read8 (nw + BitVec.ofNat 64 y) = E.mem.read8 (g.groupAddr + BitVec.ofNat 64 y) := by
  have h := Q.R.newC _ (Q.newOf hy) (by rw [nw_off nw (by have := Q.nwT; omega)]; exact hl)
  rw [nw_off nw (by have := Q.nwT; omega)] at h
  exact h

theorem PX.inNew (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64} :
    (a - nw).toNat < Nd ↔ InRange nw Nd a := sub_lt_iff Q.nwT'

theorem PX.inOld (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64} :
    (a - g.groupAddr).toNat < g.mapPages * 4096 ↔ InRange g.groupAddr (g.mapPages * 4096) a :=
  sub_lt_iff (by have := Q.X.bound; omega)

/-! ## The new range is the allocator's -/

theorem img_lock {E : State} {st : MallocngState} (hrep : MRep E st) :
    (E.mem.perm mallocLockAddr).isSome := by
  have := (hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (by decide)).1
  rw [show mallocLockAddr + BitVec.ofNat 64 0 = mallocLockAddr by simp] at this
  rw [this.1]; rfl

theorem img_ro {m : Memory} (h : Q812C.RoData m) : (m.perm 0x1000000#64).isSome := by
  obtain ⟨⟨q, hq, -⟩, -⟩ := h 0 (by decide)
  have e : 0x1000000#64 + BitVec.ofNat 64 0 = 0x1000000#64 := by simp
  rw [e] at hq
  rw [hq]; rfl

theorem img_cases {nw a : BitVec 64} {Nd : Nat} (hA : nw.toNat % 4096 = 0) (hT : nw.toNat + Nd ≤ 2 ^ 48)
    (hN : 0x13000 ≤ Nd) (ha : InRange nw Nd a) (hi : InImage a) :
    InRange nw Nd 0x1000000#64 ∨ InRange nw Nd mallocLockAddr := by
  unfold InImage InRange at hi
  unfold InRange at ha ⊢
  simp only [mallocLockAddr] at *
  have e1 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  have e2 : (0x1011000#64 : BitVec 64).toNat = 0x1011000 := rfl
  rw [e1] at hi ⊢; rw [e2]
  omega

/-- No byte of the new range is in the image. -/
theorem PX.img (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (ha : (a - nw).toNat < Nd) : ¬ InImage a := by
  intro hi
  have hn := Q.nd
  have hrange := Q.inNew.1 ha
  have key : ∀ b, InImage b → (E.mem.perm b).isSome → ¬ InRange nw Nd b := by
    intro b hb hm hr
    have ho : ¬ (b - g.groupAddr).toNat < g.mapPages * 4096 := fun ho =>
      (Q.X.own (Q.inOld.1 ho)).2.1 hb
    exact Q.R.notNew hm ho (Q.inNew.2 hr)
  rcases img_cases Q.nwA Q.nwT hn.2.2.2 hrange hi with h | h
  · exact key _ (by unfold InImage InRange; decide) (img_ro Q.hro) h
  · exact key _ (by unfold InImage InRange mallocLockAddr; decide) (img_lock Q.X.hrep) h

/-- A byte of the new range off the old one was unmapped. -/
theorem PX.unm (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (ha : (a - nw).toNat < Nd) (ho : ¬ InRange g.groupAddr (g.mapPages * 4096) a) :
    E.mem.perm a = none :=
  Q.R.unm a ha (fun h => ho (Q.inOld.1 h))

/-- A byte of the new range is not `others`'. -/
theorem PX.noth (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (ha : (a - nw).toNat < Nd) : ¬ env.others a := by
  intro h
  by_cases ho : InRange g.groupAddr (g.mapPages * 4096) a
  · exact (Q.X.own ho).1 h
  · have := Q.X.hx3.2.1 a h
    rw [Q.unm ha ho] at this
    exact absurd this (by decide)

/-- A byte of the new range is in no live block but `e`. -/
theorem PX.nlive (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (ha : (a - nw).toNat < Nd) :
    ¬ InLive p.L a ∨ InRange (g.slotAddr 0 + BitVec.ofNat 64 (16 * off)) r0 a := by
  by_cases ho : InRange g.groupAddr (g.mapPages * 4096) a
  · exact (Q.X.own ho).2.2
  · left
    rintro ⟨f, hf, hfa⟩
    have := ((Q.X.hlive.2 f hf).2 a hfa).1.1
    rw [Q.unm ha ho] at this
    cases this

/-- … and in no live block of `L` without `e`. -/
theorem PX.nlive' (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (ha : (a - nw).toNat < Nd) : ¬ InLive (p.L.eraseIdx p.idx) a := by
  rintro ⟨f, hf, hfa⟩
  rcases Q.nlive ha with h | h
  · exact h ⟨f, List.mem_of_mem_eraseIdx hf, hfa⟩
  · exact pw_erase Q.X.hlive.1 Q.X.he hf h hfa

end

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`, `mremap` path: the stores after the call

`g->mem = nw` and `g->maplen = needed / 4096` (two `meta` words), `*end = 0` (offset `Nd - 4` of
the new range) and `set_size(p', end, n)` (offsets `13 + base` and `≥ 16 + base + n`): the final
memory `mFin` differs from `m1` only there (`PX.wrote`, `PX.keep`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812My4

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812Re.V4

/-! ## Generic facts -/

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

theorem bytesAt_wrote {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') {a : BitVec 64}
    {bs : List (BitVec 8)} (h : ∀ i < bs.length, ¬ A (a + BitVec.ofNat 64 i)) (hb : BytesAt m a bs) :
    BytesAt m' a bs := fun i hi =>
  ⟨w.isRw (hb i hi).1, by rw [w.rd _ (h i hi)]; exact (hb i hi).2⟩

theorem mF2_eq {F x : BitVec 64} {np : Nat} (hF : F.toNat % 4096 = 4064) (hx : x.toNat / 4096 = np)
    (hnp : np < 2 ^ 52) : mF2 F x = packMetaFlags 0 true 63 np := by
  apply BitVec.eq_of_toNat_eq
  rw [Q812C.toNat_pack _ _ _ hnp]
  unfold mF2
  rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_and,
    BitVec.toNat_ushiftRight]
  have e1 : F.toNat &&& (4095#64).toNat = 4064 := by
    rw [show (4095#64).toNat = 2 ^ 12 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have e2 : x.toNat >>> 12 &&& (4503599627370495#64).toNat = np := by
    rw [show (4503599627370495#64).toNat = 2 ^ 52 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [e1, e2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.or_comm, show np * 2 ^ 12 = 2 ^ 12 * np by rw [Nat.mul_comm],
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem mx_toNat' {req : Nat} {bs : BitVec 64} (h : bs.toNat + req + 4115 < 2 ^ 48) :
    (mX (BitVec.ofNat 64 req) bs).toNat = req + 4115 + bs.toNat := by
  unfold mX
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## Addresses -/

theorem a_P (nw : BitVec 64) (o : Nat) : nw + 16#64 + BitVec.ofNat 64 o = nw + BitVec.ofNat 64 (16 + o) :=
  add_ofNat_add nw 16 o

theorem a_eA (nw d b : BitVec 64) :
    nw + 16#64 + (d - 20#64) = nw + 16#64 + b + BitVec.ofNat 64 (d - 20#64 - b).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem a_end (nw d : BitVec 64) (h : 20 ≤ d.toNat) :
    nw + 16#64 + (d - 20#64) = nw + BitVec.ofNat 64 (d.toNat - 4) := by
  bv_omega

theorem a_P3 (nw : BitVec 64) (o : Nat) (ho : o < 2 ^ 60) :
    nw + BitVec.ofNat 64 (16 + o) - 3#64 = nw + BitVec.ofNat 64 (13 + o) := by
  bv_omega

theorem a_sz (nw : BitVec 64) (o A r : Nat) (hr : r < A) (ho : o + A < 2 ^ 60) :
    nw + BitVec.ofNat 64 (o + A) - BitVec.ofNat 64 (A - r) = nw + BitVec.ofNat 64 (o + r) := by
  bv_omega

theorem a_w5 (nw : BitVec 64) (o A i : Nat) (hA : 5 ≤ A) (ho : o + A < 2 ^ 60) (hi : i < 5) :
    nw + BitVec.ofNat 64 o + BitVec.ofNat 64 A - 5#64 + BitVec.ofNat 64 i =
      nw + BitVec.ofNat 64 (o + A - 5 + i) := by
  bv_omega

section
variable {env : HeapEnv} {p : HeapArgs} {E : State} {st : MallocngState}
  {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {aid r0 off : Nat} {m1 : Memory} {nw : BitVec 64}
  {Nd ph : Nat}

/-! ## The values of the path -/

/-- `base`. -/
abbrev bsv (off : Nat) : BitVec 64 := BitVec.ofNat 64 (16 * off)
/-- `n + 4115 + base`. -/
abbrev xv (req off : Nat) : BitVec 64 := mX (BitVec.ofNat 64 req) (bsv off)
/-- The new block. -/
abbrev Pn (nw : BitVec 64) (off : Nat) : BitVec 64 := nw + 16#64 + bsv off
/-- The reserved room `end - p'`. -/
abbrev An (Nd off : Nat) : Nat := Nd - 20 - 16 * off

theorem PX.bsN (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) : (bsv off).toNat = 16 * off := by
  have := Q.offle
  simp only [bsv, BitVec.toNat_ofNat]; omega

theorem PX.xN (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    (xv p.req off).toNat = p.req + 4115 + 16 * off := by
  have := Q.req48; have := Q.offle
  rw [mx_toNat' (by rw [Q.bsN]; omega), Q.bsN]

theorem PX.ndN (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) : (mNd (xv p.req off)).toNat = Nd := by
  unfold mNd; rw [Q812C.toNat_page, Q.xN, Q.hNd]

theorem PX.AN (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    (mNd (xv p.req off) - 20#64 - bsv off).toNat = An Nd off := by
  have hn := Q.nd
  have h1 := Q.ndN
  have h2 := Q.bsN
  rw [BitVec.toNat_sub, BitVec.toNat_sub, h1, h2]
  simp only [BitVec.toNat_ofNat]
  unfold An
  omega

theorem PX.PnE (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    Pn nw off = nw + BitVec.ofNat 64 (16 + 16 * off) := a_P _ _

theorem PX.endE (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    nw + 16#64 + (mNd (xv p.req off) - 20#64) = nw + BitVec.ofNat 64 (Nd - 4) := by
  have h := a_end nw (mNd (xv p.req off)) (by rw [Q.ndN]; have := Q.nd; omega)
  rw [Q.ndN] at h; exact h

/-- `mFin` as `set_size` on `mM3`, with `end = p' + A`. -/
theorem PX.finE (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) (M F : BitVec 64) (hb : BitVec 8) :
    mFin m1 M F nw (xv p.req off) (bsv off) p.req hb =
      ssMem (mM3 m1 M F nw (xv p.req off)) (Pn nw off) (Pn nw off + BitVec.ofNat 64 (An Nd off))
        p.req (An Nd off) hb := by
  unfold mFin
  rw [Q.AN, a_eA nw _ (bsv off), Q.AN]

/-! ## Where the stores go -/

/-- The two `meta` words the path writes. -/
def MW (M : BitVec 64) (a : BitVec 64) : Prop :=
  (∃ i < 8, a = M + 0x10#64 + BitVec.ofNat 64 i) ∨ (∃ i < 8, a = M + 0x20#64 + BitVec.ofNat 64 i)

/-- A byte of the new range. -/
def NR (nw : BitVec 64) (Nd : Nat) (a : BitVec 64) : Prop := (a - nw).toNat < Nd

theorem PX.nrOf (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {y : Nat} (hy : y < Nd) :
    NR nw Nd (nw + BitVec.ofNat 64 y) := Q.newOf hy

/-- `set_size`'s bytes, as offsets of the new range. -/
theorem PX.ssW_off (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h : ssW (Pn nw off) (Pn nw off + BitVec.ofNat 64 (An Nd off)) p.req (An Nd off) a) :
    ∃ y, (y = 13 + 16 * off ∨ (16 + 16 * off + p.req ≤ y ∧ y < Nd - 4)) ∧ a = nw + BitVec.ofNat 64 y := by
  have hn := Q.nd
  have ho := Q.offle
  have hA : An Nd off = Nd - 20 - 16 * off := rfl
  have hT := Q.nwT
  rw [Q.PnE] at h
  rcases h with rfl | ⟨hl, rfl⟩ | ⟨h5, i, hi, rfl⟩
  · exact ⟨13 + 16 * off, Or.inl rfl, a_P3 _ _ (by omega)⟩
  · refine ⟨16 + 16 * off + p.req, Or.inr ⟨by omega, by omega⟩, ?_⟩
    rw [add_ofNat_add]; exact a_sz _ _ _ _ hl (by omega)
  · refine ⟨16 + 16 * off + An Nd off - 5 + i, Or.inr ⟨by omega, by omega⟩, ?_⟩
    exact a_w5 _ _ _ _ (by omega) (by omega) hi

theorem PX.mwNot (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h : MW g.metaAddr a) : InMetaArea st a := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [show g.metaAddr + 0x10#64 + BitVec.ofNat 64 i = g.metaAddr + BitVec.ofNat 64 (16 + i) from
      add_ofNat_add _ 16 i]
    exact Q812Rq.metaIn Q.X.hsi Q.X.hg (by omega)
  · rw [show g.metaAddr + 0x20#64 + BitVec.ofNat 64 i = g.metaAddr + BitVec.ofNat 64 (32 + i) from
      add_ofNat_add _ 32 i]
    exact Q812Rq.metaIn Q.X.hsi Q.X.hg (by omega)

/-- A `meta`-area byte: mapped, off the old range, so off the new range. -/
theorem PX.meta_ok (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h : InMetaArea st a) :
    (E.mem.perm a).isSome ∧ ¬ (a - g.groupAddr).toNat < g.mapPages * 4096 ∧ ¬ NR nw Nd a := by
  obtain ⟨ma, hma, hr⟩ := h
  have hrw := (Q.X.hrep.2.1 ma hma).1
  have hm : (E.mem.perm a).isSome := by
    have e : ma.base + BitVec.ofNat 64 (a.toNat - ma.base.toNat) = a := by
      unfold InRange at hr; apply BitVec.eq_of_toNat_eq
      rw [Q772.toNat_add_of _ _ (by have := a.isLt; omega)]; omega
    have := hrw (a.toNat - ma.base.toNat) (by unfold InRange at hr; omega)
    rw [e] at this; rw [this.1]; rfl
  have ho : ¬ (a - g.groupAddr).toNat < g.mapPages * 4096 := by
    intro ho
    have htop : InTopGroup st a := ⟨g, Q.X.hg, Q.X.mp, Q.inOld.1 ho⟩
    have h3 := Q.X.hsep.2.2.1 a htop
    rcases Q.X.hsep.2.2.2.2.2.1 a ⟨ma, hma, hr⟩ with h | h
    · exact h3.1 h
    · exact h3.2 h
  exact ⟨hm, ho, Q.R.notNew hm ho⟩

/-- The intermediate memories. -/
abbrev mA (m1 : Memory) (M nw : BitVec 64) : Memory := m1.write64 (M + 0x10#64) nw
abbrev mB (m1 : Memory) (M F nw x : BitVec 64) : Memory := (mA m1 M nw).write64 (M + 0x20#64) (mF2 F x)

theorem PX.rw10 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    Q772.RwN m1 (g.metaAddr + 0x10#64) 8 ∧ Q772.RwN m1 (g.metaAddr + 0x20#64) 8 := by
  have G := Q.X.hrep.2.2.2.1 g Q.X.hg
  have h16 := G.2.2.1
  have h32 := G.2.2.2.2.2.1
  have k : ∀ v (c : Nat), c + 8 ≤ 40 → U64At E.mem (g.metaAddr + BitVec.ofNat 64 c) v →
      Q772.RwN m1 (g.metaAddr + BitVec.ofNat 64 c) 8 := by
    intro v c hc hu i hi
    have hin : InMetaArea st (g.metaAddr + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
      rw [add_ofNat_add]; exact Q812Rq.metaIn Q.X.hsi Q.X.hg (by omega)
    obtain ⟨hm, ho, hn⟩ := Q.meta_ok hin
    exact (Q.R.ag hn ho).isRw (hu i (by rw [len_leBytes64]; exact hi)).1
  exact ⟨k _ 16 (by omega) h16, k _ 32 (by omega) h32⟩

theorem PX.newRw (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {y : Nat} (hy : y < Nd) :
    IsRw m1 (nw + BitVec.ofNat 64 y) := Q.R.newRw _ (Q.newOf hy)

/-- The `meta` stores. -/
theorem PX.wA (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    Q772.Wrote (MW g.metaAddr) m1 (mB m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)) := by
  have w1 : Q772.Wrote (MW g.metaAddr) m1 (mA m1 g.metaAddr nw) :=
    Q772.Wrote.w64 _ (fun i hi => Or.inl ⟨i, hi, rfl⟩) Q.rw10.1
  exact w1.trans (Q772.Wrote.w64 _ (fun i hi => Or.inr ⟨i, hi, rfl⟩) (w1.rwN Q.rw10.2))

theorem PX.wEnd (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    Q772.Wrote (fun a => a = nw + BitVec.ofNat 64 (Nd - 4))
      (mB m1 g.metaAddr (Q812C.zF g) nw (xv p.req off))
      (mM3 m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)) := by
  unfold mM3
  rw [Q.endE]
  exact Q772.Wrote.w8 _ rfl (Q.wA.isRw (Q.newRw (by have := Q.nd; omega)))

theorem PX.ssRw (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    SSRw (mM3 m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)) (Pn nw off)
      (Pn nw off + BitVec.ofNat 64 (An Nd off)) p.req (An Nd off) := by
  have W' : Q772.Wrote (fun _ => True) m1 (mM3 m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)) :=
    (Q.wA.mono (fun _ _ => trivial)).trans (Q.wEnd.mono (fun _ _ => trivial))
  have hn := Q.nd
  have k : ∀ a, ssW (Pn nw off) (Pn nw off + BitVec.ofNat 64 (An Nd off)) p.req (An Nd off) a →
      IsRw (mM3 m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)) a := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Q.ssW_off ha
    exact W'.isRw (Q.newRw (by omega))
  exact ⟨k _ (Or.inl rfl), fun hl => k _ (Or.inr (Or.inl ⟨hl, rfl⟩)),
    fun h5 i hi => k _ (Or.inr (Or.inr ⟨h5, i, hi, rfl⟩))⟩

/-- The final memory. -/
abbrev m2 (m1 : Memory) (g : GroupDesc) (nw : BitVec 64) (req r0 off : Nat) : Memory :=
  mFin m1 g.metaAddr (Q812C.zF g) nw (xv req off) (bsv off) req (Q812C.zHb g 0 r0 off)

/-- The stores, in all. -/
theorem PX.wrote (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    Q772.Wrote (fun a => MW g.metaAddr a ∨ NR nw Nd a) m1 (m2 m1 g nw p.req r0 off) := by
  have hn := Q.nd
  have W3 : Q772.Wrote (fun a => MW g.metaAddr a ∨ NR nw Nd a) m1
      (mM3 m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)) :=
    (Q.wA.mono (fun a h => Or.inl h)).trans (Q.wEnd.mono (fun a h => by
      subst h; exact Or.inr (Q.nrOf (by omega))))
  rw [m2, Q.finE]
  refine W3.trans ((ss_wrote _ Q.ssRw).mono (fun a ha => Or.inr ?_))
  obtain ⟨y, hy, rfl⟩ := Q.ssW_off ha
  exact Q.nrOf (by omega)

/-- A byte of the new range the stores miss keeps `m1`'s value. -/
theorem PX.keep (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {y : Nat} (hy : y < Nd)
    (h1 : y ≠ Nd - 4) (h2 : y ≠ 13 + 16 * off) (h3 : y < 16 + 16 * off + p.req) :
    (m2 m1 g nw p.req r0 off).read8 (nw + BitVec.ofNat 64 y) = m1.read8 (nw + BitVec.ofNat 64 y) := by
  have hn := Q.nd
  have hT := Q.nwT
  rw [m2, Q.finE, (ss_wrote _ Q.ssRw).rd _ (fun h => ?_)]
  · rw [Q.wEnd.rd _ (fun h => h1 (nw_inj nw (by omega) (by omega) h))]
    refine Q.wA.rd _ (fun h => ?_)
    exact (Q.meta_ok (Q.mwNot h)).2.2 (Q.nrOf hy)
  · obtain ⟨y', hy', he⟩ := Q.ssW_off h
    have := nw_inj nw (by omega) (by omega) he
    omega

/-- A byte off the `meta` words and the new range keeps `m1`'s cell. -/
theorem PX.keep2 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h1 : ¬ MW g.metaAddr a) (h2 : ¬ NR nw Nd a) : Ag m1 (m2 m1 g nw p.req r0 off) a :=
  ⟨Q.wrote.perm a, Q.wrote.vm a, Q.wrote.rd a (fun h => h.elim h1 h2)⟩

/-- A byte off the `meta` words, the new range and the old range agrees with `E`. -/
theorem PX.agE (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h1 : ¬ MW g.metaAddr a) (h2 : ¬ NR nw Nd a)
    (h3 : ¬ (a - g.groupAddr).toNat < g.mapPages * 4096) : Ag E.mem (m2 m1 g nw p.req r0 off) a :=
  (Q.R.ag h2 h3).trans (Q.keep2 h1 h2)

/-- Permissions and VM metadata off both ranges agree with `E`. -/
theorem PX.pvE (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64} (h2 : ¬ NR nw Nd a)
    (h3 : ¬ (a - g.groupAddr).toNat < g.mapPages * 4096) :
    (m2 m1 g nw p.req r0 off).perm a = E.mem.perm a ∧
      (m2 m1 g nw p.req r0 off).vmMeta a = E.mem.vmMeta a := by
  have := Q.R.ag h2 h3
  exact ⟨(Q.wrote.perm a).trans this.1, (Q.wrote.vm a).trans this.2.1⟩

end

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`, `mremap` path: the bytes the rebuild keeps

Every byte of the old state's bookkeeping other than the moved group's mapping and its two
`meta` words agrees between `E.mem` and the final memory `m2`: the context (`agStatic`), the
`meta_area` headers (`agHdr`), the free `meta`s (`agFree`), the other groups' `meta`s and
footprints (`agMeta`, `agFp`), and the moved group's own other `meta` bytes (`agMetaG`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812My4

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812Re.V4

/-- Two page-aligned bases with offsets in the page: equal addresses have equal offsets. -/
theorem pg_eq {B B' : BitVec 64} {c c' : Nat} (hB : B.toNat % 4096 = 0) (hB' : B'.toNat % 4096 = 0)
    (hT : B.toNat + 4096 ≤ 2 ^ 48) (hT' : B'.toNat + 4096 ≤ 2 ^ 48) (hc : c < 4096) (hc' : c' < 4096)
    (h : B + BitVec.ofNat 64 c = B' + BitVec.ofNat 64 c') : c = c' := by
  have := congrArg BitVec.toNat h
  rw [Q772.toNat_add_of _ _ (by omega), Q772.toNat_add_of _ _ (by omega)] at this
  omega

/-- A group's `meta` is slot `k` of a `meta_area` page. -/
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

/-- `MW` by offsets. -/
theorem mw_form {M a : BitVec 64} (h : MW M a) :
    ∃ c, ((16 ≤ c ∧ c < 24) ∨ (32 ≤ c ∧ c < 40)) ∧ a = M + BitVec.ofNat 64 c := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨16 + i, Or.inl ⟨by omega, by omega⟩, add_ofNat_add _ 16 i⟩
  · exact ⟨32 + i, Or.inr ⟨by omega, by omega⟩, add_ofNat_add _ 32 i⟩

/-- Two `meta` slots of the pages: a shared byte means the same slot and offset. -/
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

section
variable {env : HeapEnv} {p : HeapArgs} {E : State} {st : MallocngState}
  {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {aid r0 off : Nat} {m1 : Memory} {nw : BitVec 64}
  {Nd ph : Nat}

/-- Bytes in a region of the old state, off the moved mapping and the image. -/
theorem PX.mwImg (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h : MW g.metaAddr a) : ¬ InImage a :=
  (Q.X.hsep.1 a (Or.inr (Or.inl (Q.mwNot h)))).2.2.2

theorem PX.agStatic (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h : HeapStatic a) : Ag E.mem (m2 m1 g nw p.req r0 off) a := by
  have hi := heapStatic_image h
  exact Q.agE (fun hm => Q.mwImg hm hi) (fun hn => Q.img hn hi)
    (fun ho => (Q.X.own (Q.inOld.1 ho)).2.1 hi)

/-- A `meta_area` byte outside the moved group's `meta` words. -/
theorem PX.agMA (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h : InMetaArea st a) (hm : ¬ MW g.metaAddr a) : Ag E.mem (m2 m1 g nw p.req r0 off) a := by
  obtain ⟨-, ho, hn⟩ := Q.meta_ok h
  exact Q.agE hm hn ho

theorem PX.pvMA (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h : InMetaArea st a) :
    (m2 m1 g nw p.req r0 off).perm a = E.mem.perm a ∧
      (m2 m1 g nw p.req r0 off).vmMeta a = E.mem.vmMeta a := by
  obtain ⟨-, ho, hn⟩ := Q.meta_ok h
  exact Q.pvE hn ho

/-- The headers of the `meta_area` pages. -/
theorem PX.agHdr (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 24) :
    Ag E.mem (m2 m1 g nw p.req r0 off) (ma.base + BitVec.ofNat 64 y) := by
  refine Q.agMA (inMeta_of Q.X.hsi hma (by omega)) (fun hm => ?_)
  obtain ⟨c, hc, he⟩ := mw_form hm
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm Q.X.hsi Q.X.hg
  have hc' := si_metaAreas Q.X.hsi ma hma
  unfold PURE_USER_VA_LIMIT at hc'
  rw [hM, add_ofNat_add] at he
  have := pg_eq hc'.2.1 hB hc'.2.2.2.1 hT (by omega) (by omega) he
  omega

/-- The free `meta`s. -/
theorem PX.agFree (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) {y : Nat} (hy : y < 16) :
    Ag E.mem (m2 m1 g nw p.req r0 off) (x + BitVec.ofNat 64 y) := by
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := freeForm Q.X.hsi hx
  have hin : InMetaArea st (B + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 y) := by
    obtain ⟨_, ma, hma, k', hk', he⟩ := si_freeMeta Q.X.hsi _ hx
    rw [he, add_ofNat_add]
    have hc := (si_metaAreas Q.X.hsi ma hma).2.2.2.2
    unfold META_AREA_NSLOTS at hc
    exact inMeta_of Q.X.hsi hma (by omega)
  refine Q.agMA hin (fun hm => ?_)
  obtain ⟨c, hc, he⟩ := mw_form hm
  obtain ⟨B', k', hB', hT', hk', hM⟩ := metaForm Q.X.hsi Q.X.hg
  rw [hM] at he
  have := (slot_eq hB hB' hT hT' hk hk' (by omega) (by omega) he).1
  omega

/-- The other groups' `meta`s. -/
theorem PX.agMeta (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {x : GroupDesc}
    (hx : x ∈ st.groups) (hne : x ≠ g) {y : Nat} (hy : y < 40) :
    Ag E.mem (m2 m1 g nw p.req r0 off) (x.metaAddr + BitVec.ofNat 64 y) := by
  refine Q.agMA (Q812Rq.metaIn Q.X.hsi hx hy) (fun hm => ?_)
  obtain ⟨c, hc, he⟩ := mw_form hm
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm Q.X.hsi hx
  obtain ⟨B', k', hB', hT', hk', hM'⟩ := metaForm Q.X.hsi Q.X.hg
  rw [hM, hM'] at he
  have e := (slot_eq hB hB' hT hT' hk hk' hy (by omega) he).2
  rw [← hM, ← hM'] at e
  have hnd : (st.groups.map GroupDesc.metaAddr).Nodup := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := Q.X.hsi
    exact h
  exact hne (nodup_map_inj hnd hx Q.X.hg e)

/-- The moved group's `meta` bytes other than the two words. -/
theorem PX.agMetaG (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {y : Nat} (hy : y < 40)
    (h1 : y < 16 ∨ (24 ≤ y ∧ y < 32)) :
    Ag E.mem (m2 m1 g nw p.req r0 off) (g.metaAddr + BitVec.ofNat 64 y) := by
  refine Q.agMA (Q812Rq.metaIn Q.X.hsi Q.X.hg hy) (fun hm => ?_)
  obtain ⟨c, hc, he⟩ := mw_form hm
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm Q.X.hsi Q.X.hg
  rw [hM, add_ofNat_add, add_ofNat_add] at he
  have := pg_eq hB hB hT hT (by omega) (by omega) he
  omega

/-- Footprint bytes of the other groups. -/
theorem PX.agFp (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {x : GroupDesc}
    (hx : x ∈ st.groups) (hne : x ≠ g) {y : Nat} (hy : y < fpLen x) :
    Ag E.mem (m2 m1 g nw p.req r0 off) (x.groupAddr + BitVec.ofNat 64 y) := by
  have Fx := gfacts (si_wf Q.X.hsi x hx)
  have hfx : InFp x (x.groupAddr + BitVec.ofNat 64 y) := by
    have := Fx.bound
    unfold InFp InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have htop := fp_top Q.X.hsi _ x hx (Nat.lt_succ_self _) hfx
  have ho : ¬ ((x.groupAddr + BitVec.ofNat 64 y) - g.groupAddr).toNat < g.mapPages * 4096 := by
    intro ho
    have hfg : InFp g _ := (fp_top_eq Q.X.mp).2 (Q.inOld.1 ho)
    rcases tri Q.X.hsi Q.X.hsep _ x g hx Q.X.hg (Nat.lt_succ_self _) hfx hfg with e | e | e
    · exact hne e
    · have := anc_mp0 e; have := Q.X.mp; omega
    · have := (anc_sc Q.X.hsi e).2; rw [Q.X.h63] at this; omega
  have hm : (E.mem.perm (x.groupAddr + BitVec.ofNat 64 y)).isSome := by
    rw [(Q812Rq.rw_top Q.X.hrep htop).1]; rfl
  refine Q.agE (fun hw => ?_) (Q.R.notNew hm ho) ho
  have h3 := Q.X.hsep.2.2.1 _ htop
  rcases Q.X.hsep.2.2.2.2.2.1 _ (Q.mwNot hw) with h | h
  · exact h3.1 h
  · exact h3.2 h

end

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`, `mremap` path: the moved group in the final memory

`gN`: the group at `nw` with `Nd / 4096` pages and the one slot `(aid, n, off)`. Its `meta` (the
two rewritten words, the others kept), its header and slot prefix (copied by the move; the header
byte rewritten by `set_size`), its slot suffix (`set_size`), its end canary (`*end = 0`) and its
mapping (read-write) are in `m2` (`PX.grpN`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812My4

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812Re.V4

/-- The moved group. -/
abbrev gN (g : GroupDesc) (nw : BitVec 64) (Nd aid req off : Nat) : GroupDesc :=
  { g with groupAddr := nw, mapPages := Nd / 4096, slots := [.userAlloc aid req off] }

theorem ne_1020 (M : BitVec 64) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    M + 0x10#64 + BitVec.ofNat 64 j ≠ M + 0x20#64 + BitVec.ofNat 64 i := by
  bv_omega

theorem a_s0 (G : BitVec 64) : G + BitVec.ofNat 64 0 = G := by simp

section
variable {env : HeapEnv} {p : HeapArgs} {E : State} {st : MallocngState}
  {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {aid r0 off : Nat} {m1 : Memory} {nw : BitVec 64}
  {Nd ph : Nat}

theorem PX.strN (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    (gN g nw Nd aid p.req off).stride = Nd - 16 := by
  have hn := Q.nd
  have h63 := Q.X.h63
  show groupStride g.sc g.lastIdx (Nd / 4096) = Nd - 16
  rw [h63]
  simp only [groupStride, show ¬ (63 < 48) by decide, if_false]
  omega

theorem PX.free (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) : g.freeable = true :=
  Q.X.wf.2.2.2.2.2.2.2.1

/-- The stores after `mB`: `*end` and `set_size`, in the new range. -/
theorem PX.wB2 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    Q772.Wrote (NR nw Nd) (mB m1 g.metaAddr (Q812C.zF g) nw (xv p.req off))
      (m2 m1 g nw p.req r0 off) := by
  have hn := Q.nd
  rw [m2, Q.finE]
  refine (Q.wEnd.mono (fun a h => by subst h; exact Q.nrOf (by omega))).trans
    ((ss_wrote _ Q.ssRw).mono (fun a ha => ?_))
  obtain ⟨y, hy, rfl⟩ := Q.ssW_off ha
  exact Q.nrOf (by omega)

theorem PX.mwNR (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {c : Nat} (hc : c < 40) :
    ¬ NR nw Nd (g.metaAddr + BitVec.ofNat 64 c) :=
  (Q.meta_ok (Q812Rq.metaIn Q.X.hsi Q.X.hg hc)).2.2

/-- `g->mem = nw`. -/
theorem PX.u16 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    U64At (m2 m1 g nw p.req r0 off) (g.metaAddr + 16#64) nw := by
  have h1 : U64At (mA m1 g.metaAddr nw) (g.metaAddr + 0x10#64) nw := u64_w64 Q.rw10.1
  have w2 : Q772.Wrote (fun a => ∃ i < 8, a = g.metaAddr + 0x20#64 + BitVec.ofNat 64 i)
      (mA m1 g.metaAddr nw) (mB m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)) :=
    Q772.Wrote.w64 _ (fun i hi => ⟨i, hi, rfl⟩)
      ((Q772.Wrote.w64 (A := fun _ => True) nw (fun _ _ => trivial) Q.rw10.1).rwN Q.rw10.2)
  have h2 : U64At (mB m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)) (g.metaAddr + 0x10#64) nw :=
    bytesAt_wrote w2 (fun j hj ⟨i, hi, e⟩ => ne_1020 _ hi (by rw [len_leBytes64] at hj; exact hj) e) h1
  refine bytesAt_wrote Q.wB2 (fun j hj => ?_) h2
  rw [len_leBytes64] at hj
  rw [add_ofNat_add]
  exact Q.mwNR (by omega)

theorem PX.zF4 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    (Q812C.zF g).toNat % 4096 = 4064 := by
  have hb := Q.X.bound
  unfold Q812C.zF
  rw [Q.free, Q.X.li, Q.X.h63, Q812C.toNat_pack _ _ _ (by omega)]
  omega

/-- `g->maplen = needed / 4096`. -/
theorem PX.u32 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    U64At (m2 m1 g nw p.req r0 off) (g.metaAddr + 32#64)
      (packMetaFlags g.lastIdx g.freeable g.sc (Nd / 4096)) := by
  have hn := Q.nd
  have hT := Q.nwT
  have hrw : Q772.RwN (mA m1 g.metaAddr nw) (g.metaAddr + 0x20#64) 8 :=
    (Q772.Wrote.w64 (A := fun _ => True) nw (fun _ _ => trivial) Q.rw10.1).rwN Q.rw10.2
  have h1 : U64At (mB m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)) (g.metaAddr + 0x20#64)
      (mF2 (Q812C.zF g) (xv p.req off)) := u64_w64 hrw
  have e : mF2 (Q812C.zF g) (xv p.req off) = packMetaFlags g.lastIdx g.freeable g.sc (Nd / 4096) := by
    rw [Q.free, Q.X.li, Q.X.h63]
    exact mF2_eq Q.zF4 (by rw [Q.xN, Q.hNd]; omega) (by omega)
  rw [e] at h1
  refine bytesAt_wrote Q.wB2 (fun j hj => ?_) h1
  rw [len_leBytes64] at hj
  rw [add_ofNat_add]
  exact Q.mwNR (by omega)

/-- The bytes the move copies and the stores keep: the header and the slot prefix. -/
theorem PX.cpy (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {y : Nat} (hy : y < 16 + 16 * off)
    (h13 : y ≠ 13 + 16 * off) :
    IsRw (m2 m1 g nw p.req r0 off) (nw + BitVec.ofNat 64 y) ∧
      (m2 m1 g nw p.req r0 off).read8 (nw + BitVec.ofNat 64 y) =
        E.mem.read8 (g.groupAddr + BitVec.ofNat 64 y) := by
  have hn := Q.nd
  have hl := Q.lw
  exact ⟨Q.wrote.isRw (Q.newRw (by omega)), by
    rw [Q.keep (by omega) (by omega) h13 (by omega), Q.newC (by omega) (by omega)]⟩

theorem PX.bcpy (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {x : Nat} {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, x + i < 16 + 16 * off ∧ x + i ≠ 13 + 16 * off)
    (hb : BytesAt E.mem (g.groupAddr + BitVec.ofNat 64 x) bs) :
    BytesAt (m2 m1 g nw p.req r0 off) (nw + BitVec.ofNat 64 x) bs := by
  intro i hi
  have hc := Q.cpy (h i hi).1 (h i hi).2
  have hb' := (hb i hi).2
  rw [add_ofNat_add] at hb' ⊢
  exact ⟨hc.1, hc.2.trans hb'⟩

theorem PX.bcpy0 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, i < 16 + 16 * off ∧ i ≠ 13 + 16 * off)
    (hb : BytesAt E.mem g.groupAddr bs) : BytesAt (m2 m1 g nw p.req r0 off) nw bs := by
  have := Q.bcpy (x := 0) (fun i hi => by rw [Nat.zero_add]; exact h i hi) (by rw [a_s0]; exact hb)
  rwa [a_s0] at this

/-- The end canary. -/
theorem PX.endZ (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    (m2 m1 g nw p.req r0 off).read8 (nw + BitVec.ofNat 64 (Nd - 4)) = 0#8 := by
  have hn := Q.nd
  have hT := Q.nwT
  rw [m2, Q.finE, (ss_wrote _ Q.ssRw).rd _ (fun h => ?_)]
  · unfold mM3
    rw [Q.endE, Q772.read8_write8, if_pos rfl]
  · obtain ⟨y', hy', he⟩ := Q.ssW_off h
    have := nw_inj nw (by omega) (by omega) he
    omega

theorem PX.P3 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    3 ≤ (Pn nw off).toNat ∧ (Pn nw off).toNat + An Nd off < 2 ^ 64 := by
  have hn := Q.nd
  have hT := Q.nwT
  have ho := Q.offle
  rw [Q.PnE, Q772.toNat_add_of _ _ (by omega)]
  unfold An
  omega

/-- The new header at `p' - 4`. -/
theorem PX.pfxN (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    BytesAt (m2 m1 g nw p.req r0 off)
      ((gN g nw Nd aid p.req off).slotAddr 0 + BitVec.ofNat 64 (16 * off) - 4#64)
      (ibHeaderBytes 0 (((gN g nw Nd aid p.req off).stride - 4) - (16 * off + p.req))
        (0 * ((gN g nw Nd aid p.req off).stride / 16) + off)) := by
  have hn := Q.nd
  have hT := Q.nwT
  have ho := Q.offle
  have hst := Q.strN
  have hold := (Q.X.hrep.2.2.2.1 g Q.X.hg).2.2.2.2.2.2.2.2.2.2.1 0 Q.X.hidx
  rw [Q.X.hs] at hold
  have hh := Q812C.hdr_at hold
  rw [sa_off_sub4] at hh ⊢
  simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hh ⊢
  intro i hi
  rw [Q812Rq.ihb_len] at hi
  rw [add_ofNat_add]
  by_cases h1 : i = 1
  · subst h1
    refine ⟨Q.wrote.isRw (Q.newRw (by omega)), ?_⟩
    have e : nw + BitVec.ofNat 64 (12 + 16 * off + 1) = Pn nw off - 3#64 := by
      rw [Q.PnE, a_P3 _ _ (by omega), show 12 + 16 * off + 1 = 13 + 16 * off by omega]
    rw [e, m2, Q.finE, Q812Rq.rd_hdr]
    unfold Q812C.zHb
    rw [Q812Rq.hdr_eq (by omega), hst]
    show _ = ibHdrByte 0 _
    congr 1
    unfold An
    omega
  · have hc := Q.cpy (y := 12 + 16 * off + i) (by omega) (by omega)
    have hq := (hh i (by simp only [List.length_cons, len_leBytes16]; omega)).2
    rw [add_ofNat_add] at hq
    refine ⟨hc.1, hc.2.trans (hq.trans ?_)⟩
    rcases i with _ | _ | _ | _ | i
    · rfl
    · omega
    · rfl
    · rfl
    · omega

/-- The new slot. -/
theorem PX.slotN (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    SlotRep (m2 m1 g nw p.req r0 off) (gN g nw Nd aid p.req off) (.userAlloc aid p.req off) 0 := by
  have hn := Q.nd
  have hT := Q.nwT
  have ho := Q.offle
  have hst := Q.strN
  have hold := (Q.X.hrep.2.2.2.1 g Q.X.hg).2.2.2.2.2.2.2.2.2.2.1 0 Q.X.hidx
  rw [Q.X.hs] at hold
  have pfx := Q.pfxN
  dsimp only [SlotRep] at hold ⊢
  refine ⟨?_, ?_⟩
  · unfold SlotPrefixRep
    split
    · rename_i h0
      subst h0
      simpa using pfx
    · refine ⟨?_, pfx⟩
      have ho1 := hold.1
      unfold SlotPrefixRep at ho1
      rw [if_neg (by assumption)] at ho1
      have ho2 := ho1.1
      rw [sa_sub4] at ho2 ⊢
      simp only [Nat.zero_mul, Nat.add_zero] at ho2 ⊢
      rename_i h0
      exact Q.bcpy (fun i hi => by
        simp only [List.length_append, List.length_cons, List.length_nil, len_leBytes16] at hi
        omega) ho2
  · have e1 : (gN g nw Nd aid p.req off).slotAddr 0 + BitVec.ofNat 64 (16 * off + p.req) =
        Pn nw off + BitVec.ofNat 64 p.req := by
      rw [sa_off, Q.PnE, add_ofNat_add]
      simp only [Nat.zero_mul, Nat.add_zero]
      rw [show 16 + (16 * off + p.req) = 16 + 16 * off + p.req by omega]
    have e2 : (gN g nw Nd aid p.req off).slotEndAddr 0 = Pn nw off + BitVec.ofNat 64 (An Nd off) := by
      unfold GroupDesc.slotEndAddr
      rw [Q.PnE, add_ofNat_add, hst]
      show nw + _ = _
      congr 2
      unfold An
      omega
    have e3 : ((gN g nw Nd aid p.req off).stride - 4) - (16 * off + p.req) = An Nd off - p.req := by
      rw [hst]; unfold An; omega
    rw [e1, e2, e3, m2, Q.finE]
    exact Q812Rq.suf_new _ Q.P3.1 Q.P3.2 (by unfold An; omega) Q.ssRw

/-- The moved group in the final memory. -/
theorem PX.grpN (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    GroupRep (m2 m1 g nw p.req r0 off) (gN g nw Nd aid p.req off) := by
  have hn := Q.nd
  have hT := Q.nwT
  have ho := Q.offle
  have hst := Q.strN
  have hli := Q.X.li
  have hold := Q.X.hrep.2.2.2.1 g Q.X.hg
  dsimp only [GroupRep] at hold ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hold
  have hQ : ∀ y, (y < 16 ∨ (24 ≤ y ∧ y < 32)) →
      Ag E.mem (m2 m1 g nw p.req r0 off) (g.metaAddr + BitVec.ofNat 64 y) :=
    fun y hy => Q.agMetaG (by omega) hy
  have c8 := Q.cpy (y := 8) (by omega) (by omega)
  have eE : 12 + (g.lastIdx + 1) * (gN g nw Nd aid p.req off).stride = Nd - 4 := by
    rw [hst, hli]; omega
  refine ⟨bytesAt_agO0 _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_agO _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    Q.u16,
    bytesAt_agO _ hQ 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4,
    bytesAt_agO _ hQ 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    Q.u32,
    Q.bcpy0 (fun i hi => by rw [len_leBytes64] at hi; omega) h7,
    c8.1, by rw [c8.2]; exact h9,
    fun i hi => by rw [add_ofNat_add]; exact (Q.cpy (by omega) (by omega)).1,
    fun idx hidx => ?_, fun _ => ⟨?_, fun i hi => Q.wrote.isRw (Q.newRw (by omega))⟩,
    fun h0 => absurd h0 (by omega)⟩
  · have : idx = 0 := by simp at hidx; omega
    subst this
    exact Q.slotN
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst this
    rw [a_s0, eE]
    exact ⟨Q.wrote.isRw (Q.newRw (by omega)), Q.endZ⟩

end

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`, `mremap` path: the rebuilt state's representation

The pure state `sN` (the group moved to `nw`, `Nd / 4096` pages, its slot `(aid, n, off)`) is
represented in the final memory (`PX.mrep`), its regions are separated (`PX.msep`) and the
`MExtra3` facts hold (`PX.mx3`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812My4

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812Re.V4

/-- The rebuilt pure state. -/
abbrev sN (st : MallocngState) (g : GroupDesc) (nw : BitVec 64) (Nd aid req off : Nat) :
    MallocngState :=
  mvS st g.groupId nw (Nd / 4096) (.userAlloc aid req off)

theorem ctx_mv {m : Memory} {st : MallocngState} {gid : Nat} {nw : BitVec 64} {np : Nat}
    {sl : SlotStatus} (h : CtxRep m st) : CtxRep m (mvS st gid nw np sl) := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    fun sc hsc => by rw [activeHead_mv]; exact c12 sc hsc, c13, c14, c15, c16, c17, c18, c19, c20⟩

section
variable {env : HeapEnv} {p : HeapArgs} {E : State} {st : MallocngState}
  {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {aid r0 off : Nat} {m1 : Memory} {nw : BitVec 64}
  {Nd ph : Nat}

theorem PX.nd4 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) : Nd / 4096 * 4096 = Nd := by
  have := Q.nd; omega

theorem PX.mv (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    MV st g aid r0 off p.req nw (Nd / 4096) := by
  have hn := Q.nd
  have hT := Q.nwT
  exact ⟨Q.X.hsi, Q.X.hg, Q.X.h63, Q.X.hsl, Q.nw0, Q.nwA, by omega, by omega, by omega, by omega⟩

/-- A byte of the image is kept. -/
theorem PX.agImg (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (hi : InImage a) : Ag E.mem (m2 m1 g nw p.req r0 off) a :=
  Q.agE (fun hm => Q.mwImg hm hi) (fun hn => Q.img hn hi)
    (fun ho => (Q.X.own (Q.inOld.1 ho)).2.1 hi)

/-- A byte of another top group's mapping: off the old and the new range, mapped. -/
theorem PX.offTop (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {x : GroupDesc}
    (hx : x ∈ st.groups) (hid : x.groupId ≠ g.groupId) (hp : 0 < x.mapPages) {a : BitVec 64}
    (ha : InRange x.groupAddr (x.mapPages * 4096) a) :
    ¬ (a - g.groupAddr).toNat < g.mapPages * 4096 ∧ ¬ NR nw Nd a ∧ (E.mem.perm a).isSome := by
  have ho : ¬ (a - g.groupAddr).toNat < g.mapPages * 4096 := fun ho =>
    Q.X.hsep.2.1 x hx g Q.X.hg hp Q.X.mp hid a ha (Q.inOld.1 ho)
  have hm : (E.mem.perm a).isSome := by
    rw [(Q812Rq.rw_top Q.X.hrep ⟨x, hx, hp, ha⟩).1]; rfl
  exact ⟨ho, Q.R.notNew hm ho, hm⟩

/-- A byte of a reservation or the break area: off the old and the new range, mapped. -/
theorem PX.offReg (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h : InReserve rs a ∨ InBrkArea st a) :
    ¬ (a - g.groupAddr).toNat < g.mapPages * 4096 ∧ ¬ NR nw Nd a ∧ (E.mem.perm a).isSome := by
  have ho : ¬ (a - g.groupAddr).toNat < g.mapPages * 4096 := fun ho => by
    have h3 := Q.X.hsep.2.2.1 a ⟨g, Q.X.hg, Q.X.mp, Q.inOld.1 ho⟩
    rcases h with h | h
    · exact h3.1 h
    · exact h3.2 h
  have hm := Q.X.hx3.2.2.2.1 a h
  exact ⟨ho, Q.R.notNew hm ho, hm⟩

/-- The top groups of `sN`. -/
theorem PX.topN (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {y : GroupDesc}
    (hy : y ∈ (sN st g nw Nd aid p.req off).groups) (hp : 0 < y.mapPages) {a : BitVec 64}
    (ha : InRange y.groupAddr (y.mapPages * 4096) a) :
    (y.groupId = g.groupId ∧ NR nw Nd a) ∨
      (y ∈ st.groups ∧ y.groupId ≠ g.groupId ∧ ¬ (a - g.groupAddr).toNat < g.mapPages * 4096 ∧
        ¬ NR nw Nd a ∧ (E.mem.perm a).isSome) := by
  obtain ⟨x, hx, rfl⟩ := mem_mv hy
  by_cases hid : x.groupId = g.groupId
  · left
    refine ⟨by rw [mvG_id]; exact hid, ?_⟩
    rw [mvG_eq hid] at ha
    unfold NR
    rw [Q.inNew, ← Q.nd4]
    exact ha
  · right
    rw [mvG_ne hid] at ha hp ⊢
    exact ⟨hx, hid, Q.offTop hx hid hp ha⟩

theorem PX.gN_mem (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    gN g nw Nd aid p.req off ∈ (sN st g nw Nd aid p.req off).groups := by
  have := mv_mem (gid := g.groupId) (nw := nw) (np := Nd / 4096) (sl := .userAlloc aid p.req off) Q.X.hg
  rwa [mvG_eq rfl] at this

theorem PX.inTopN (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h : NR nw Nd a) : InTopGroup (sN st g nw Nd aid p.req off) a := by
  have hn := Q.nd
  refine ⟨_, Q.gN_mem, show 0 < Nd / 4096 by omega, ?_⟩
  show InRange nw (Nd / 4096 * 4096) a
  rw [Q.nd4]; exact Q.inNew.1 h

theorem PX.inTopO (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (h : InTopGroup st a) (ho : ¬ (a - g.groupAddr).toNat < g.mapPages * 4096) :
    InTopGroup (sN st g nw Nd aid p.req off) a := by
  obtain ⟨x, hx, hp, hr⟩ := h
  have hid : x.groupId ≠ g.groupId := by
    intro e
    have := nodup_map_inj (si_ids Q.X.hsi) hx Q.X.hg e
    subst this
    exact ho (Q.inOld.2 hr)
  refine ⟨x, ?_, hp, hr⟩
  have := mv_mem (gid := g.groupId) (nw := nw) (np := Nd / 4096) (sl := .userAlloc aid p.req off) hx
  rwa [mvG_ne hid] at this

/-- The regions of `sN`. -/
theorem PX.msep (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    MSep env (sN st g nw Nd aid p.req off) rs := by
  have hsep := Q.X.hsep
  have hn := Q.nd
  have hT := Q.nwT
  have h0 := Q.nw0
  refine ⟨fun a ha => ?_, fun g1 hg1 g2 hg2 hp1 hp2 hid a ha1 ha2 => ?_, fun a ha => ?_,
    hsep.2.2.2.1, hsep.2.2.2.2.1, hsep.2.2.2.2.2.1, hsep.2.2.2.2.2.2.1, hsep.2.2.2.2.2.2.2⟩
  · rcases ha with ⟨y, hy, hp, hr⟩ | ha
    · rcases Q.topN hy hp hr with ⟨-, hnr⟩ | ⟨hy', -, -, -, -⟩
      · have hr' := Q.inNew.1 hnr
        unfold InRange at hr'
        exact ⟨by omega, by omega, Q.noth hnr, Q.img hnr⟩
      · exact hsep.1 a (Or.inl ⟨y, hy', hp, hr⟩)
    · exact hsep.1 a (Or.inr ha)
  · rcases Q.topN hg1 hp1 ha1 with ⟨i1, n1⟩ | ⟨x1, i1, o1, n1, m1'⟩ <;>
      rcases Q.topN hg2 hp2 ha2 with ⟨i2, n2⟩ | ⟨x2, i2, o2, n2, m2'⟩
    · exact hid (i1.trans i2.symm)
    · exact n2 n1
    · exact n1 n2
    · exact hsep.2.1 g1 x1 g2 x2 hp1 hp2 hid a ha1 ha2
  · obtain ⟨y, hy, hp, hr⟩ := ha
    rcases Q.topN hy hp hr with ⟨-, hnr⟩ | ⟨hy', -, -, -, -⟩
    · refine ⟨fun h => (Q.offReg (Or.inl h)).2.1 hnr, fun h => (Q.offReg (Or.inr h)).2.1 hnr⟩
    · exact hsep.2.2.1 a ⟨y, hy', hp, hr⟩

/-- The representation. -/
theorem PX.mrep (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    MRep (mSt E (m2 m1 g nw p.req r0 off) ph) (sN st g nw Nd aid p.req off) := by
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := Q.X.hrep
  refine ⟨ctx_mv (ctxRep_ag (fun a ha => Q.agStatic ha) hctx),
    fun ma hma => metaAreaRep_ag Q.X.hsi hma
      (fun y hy => Q.pvMA (inMeta_of Q.X.hsi hma hy)) (fun y hy => Q.agHdr hma hy) (hmas ma hma),
    fun i hi => freeMetaRep_ag (fun y hy => Q.agFree (List.getElem_mem hi) hy) (hfree i hi),
    fun y hy => ?_, fun i hi => ?_, hb1, hb2⟩
  · obtain ⟨x, hx, rfl⟩ := mem_mv hy
    by_cases hid : x.groupId = g.groupId
    · have := nodup_map_inj (si_ids Q.X.hsi) hx Q.X.hg hid
      subst this
      rw [mvG_eq rfl]
      exact Q.grpN
    · rw [mvG_ne hid]
      have hne : x ≠ g := fun h => hid (h ▸ rfl)
      exact groupRep_ag (gfacts (si_wf Q.X.hsi x hx)) (fun y hy => Q.agFp hx hne hy)
        (fun y hy => Q.agMeta hx hne hy) (hgroups x hx)
  · have hpos : 0 < st.availMetaAreas := by
      show 0 < st.availMetaAreas
      have : i < 4096 * st.availMetaAreas := hi
      omega
    obtain ⟨r, hr, h1, h2⟩ := Q.X.hx3.2.2.1 hpos
    have hb := (Q.X.hsi.2.2.2.2.2.2.2.2.1 hpos).2.2
    unfold PURE_USER_VA_LIMIT at hb
    have hi' : i < 4096 * st.availMetaAreas := hi
    have hres : InReserve rs (st.availMetaAreaBrk + BitVec.ofNat 64 i) := by
      refine ⟨r, List.mem_of_getLast? hr, ?_⟩
      unfold InRange
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    obtain ⟨ho, hn, -⟩ := Q.offReg (Or.inl hres)
    show (m2 m1 g nw p.req r0 off).perm (st.availMetaAreaBrk + BitVec.ofNat 64 i) = _
    rw [(Q.pvE hn ho).1]
    exact hav i hi

/-- `MExtra3`. -/
theorem PX.mx3 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    MExtra3 env (mSt E (m2 m1 g nw p.req r0 off) ph) (sN st g nw Nd aid p.req off) rs := by
  obtain ⟨han, hoth, hav, hreg, hacc⟩ := Q.X.hx3
  have hn := Q.nd
  refine ⟨fun y hy hp i hi => ?_, fun a ha => ?_, hav, fun a ha => ?_, Q.mv.metaAcc hacc⟩
  · show (m2 m1 g nw p.req r0 off).isAnon _ = true
    obtain ⟨x, hx, rfl⟩ := mem_mv hy
    by_cases hid : x.groupId = g.groupId
    · rw [mvG_eq hid] at hi ⊢
      have hi' : i < Nd := by rw [← Q.nd4]; exact hi
      rw [Q812X3.isAnon_congr (Q.wrote.vm _)]
      exact Q.R.newAn _ (Q.newOf hi')
    · rw [mvG_ne hid] at hi hp ⊢
      have hb := (gfacts (si_wf Q.X.hsi x hx)).bound
      unfold fpLen at hb
      rw [if_pos hp] at hb
      have hr : InRange x.groupAddr (x.mapPages * 4096) (x.groupAddr + BitVec.ofNat 64 i) := by
        unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
      obtain ⟨ho, hnr, -⟩ := Q.offTop hx hid hp hr
      rw [Q812X3.isAnon_congr (Q.pvE hnr ho).2]
      exact han x hx hp i hi
  · show ((m2 m1 g nw p.req r0 off).perm a).isSome
    have hm := hoth a ha
    have ho : ¬ (a - g.groupAddr).toNat < g.mapPages * 4096 := fun ho =>
      (Q.X.own (Q.inOld.1 ho)).1 ha
    rw [(Q.pvE (Q.R.notNew hm ho) ho).1]
    exact hm
  · show ((m2 m1 g nw p.req r0 off).perm a).isSome
    obtain ⟨ho, hnr, hm⟩ := Q.offReg ha
    rw [(Q.pvE hnr ho).1]
    exact hm


/-- `AvailNotLazy`: the uncarved `meta_area` bytes lie in the last reservation, off the old and the
new range, where the final memory keeps `E`'s VM metadata. -/
theorem PX.anl (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    AvailNotLazy (mSt E (m2 m1 g nw p.req r0 off) ph) (sN st g nw Nd aid p.req off) := by
  intro i hi
  have hi' : i < 4096 * st.availMetaAreas := hi
  have hpos : 0 < st.availMetaAreas := by omega
  obtain ⟨r, hr, h1, h2⟩ := Q.X.hx3.2.2.1 hpos
  have hb := (Q.X.hsi.2.2.2.2.2.2.2.2.1 hpos).2.2
  unfold PURE_USER_VA_LIMIT at hb
  have hres : InReserve rs (st.availMetaAreaBrk + BitVec.ofNat 64 i) := by
    refine ⟨r, List.mem_of_getLast? hr, ?_⟩
    unfold InRange
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨ho, hn, -⟩ := Q.offReg (Or.inl hres)
  show (m2 m1 g nw p.req r0 off).isLazyFree (st.availMetaAreaBrk + BitVec.ofNat 64 i) = false
  rw [Q812X4.isLazyFree_congr (Q.pvE hn ho).2]
  exact Q.X.hy i hi'

end

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`, `mremap` path: `MRP` from the setting after the call

For the setting `PX` (either outcome of the call): the facts `MRQ` and the footprint `fp`, with
`MInv_v4` for the list with `e` replaced by `(p', n)` in the state `mSt E m2 ph` (`PX.mrp`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812My4

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812Re.V4

section
variable {env : HeapEnv} {p : HeapArgs} {E : State} {st : MallocngState}
  {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {aid r0 off : Nat} {m1 : Memory} {nw : BitVec 64}
  {Nd ph : Nat}

/-- The block `e`. -/
abbrev eB (g : GroupDesc) (r0 off : Nat) : BitVec 64 × Nat :=
  (g.slotAddr 0 + BitVec.ofNat 64 (16 * off), r0)

theorem PX.P3' (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    Pn nw off - 3#64 = nw + BitVec.ofNat 64 (13 + 16 * off) := by
  have := Q.offle
  rw [Q.PnE, a_P3 _ _ (by omega)]

theorem PX.PnT (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    (Pn nw off).toNat = nw.toNat + 16 + 16 * off := by
  have hn := Q.nd
  have hT := Q.nwT
  rw [Q.PnE, Q772.toNat_add_of _ _ (by omega)]
  omega

theorem PX.mwNot' (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) {a : BitVec 64}
    (hn : NR nw Nd a) : ¬ MW g.metaAddr a := fun hm => (Q.meta_ok (Q.mwNot hm)).2.2 hn

theorem PX.r20 (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    m1.read64 (g.metaAddr + 0x20#64) = Q812C.zF g ∧ m1.canRead (g.metaAddr + 0x20#64) 8 = true := by
  have h6 := (Q.X.hrep.2.2.2.1 g Q.X.hg).2.2.2.2.2.1
  refine Q812C.u64_read (bytesAt_ag (P := fun a => Ag E.mem m1 a) (fun a h => h) (fun i hi => ?_) h6)
  rw [len_leBytes64] at hi
  have hin : InMetaArea st (g.metaAddr + 32#64 + BitVec.ofNat 64 i) := by
    rw [add_ofNat_add]; exact Q812Rq.metaIn Q.X.hsi Q.X.hg (by omega)
  obtain ⟨-, ho, hn⟩ := Q.meta_ok hin
  exact Q.R.ag hn ho

theorem PX.hdr (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    (mM3 m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)).read8 (Pn nw off - 3#64) =
        Q812C.zHb g 0 r0 off ∧
      (mM3 m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)).canRead (Pn nw off - 3#64) 1 = true := by
  have hn := Q.nd
  have hT := Q.nwT
  have hl := Q.lw
  have ho := Q.offle
  rw [Q.P3']
  have hy : NR nw Nd (nw + BitVec.ofNat 64 (13 + 16 * off)) := Q.nrOf (by omega)
  have hne : nw + BitVec.ofNat 64 (13 + 16 * off) ≠ nw + 16#64 + (mNd (xv p.req off) - 20#64) := by
    rw [Q.endE]; intro h; have := nw_inj nw (by omega) (by omega) h; omega
  refine ⟨?_, Q772.canRead_rw (fun i hi => ?_)⟩
  · unfold mM3
    rw [Q772.read8_write8, if_neg hne, Q.wA.rd _ (Q.mwNot' hy), Q.newC (by omega) (by omega)]
    have hold := (Q.X.hrep.2.2.2.1 g Q.X.hg).2.2.2.2.2.2.2.2.2.2.1 0 Q.X.hidx
    rw [Q.X.hs] at hold
    have hh := (Q812C.hdr_at hold 1 (by simp [len_leBytes16])).2
    rw [sa_off_sub4, add_ofNat_add] at hh
    simp only [Nat.zero_mul, Nat.add_zero] at hh
    rw [show 13 + 16 * off = 12 + 16 * off + 1 by omega, hh]
    rfl
  · have : i = 0 := by omega
    subst this
    rw [a_s0]
    have W' : Q772.Wrote (fun _ => True) m1 (mM3 m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)) :=
      (Q.wA.mono (fun _ _ => trivial)).trans (Q.wEnd.mono (fun _ _ => trivial))
    exact W'.isRw (Q.R.newRw _ hy)

theorem PX.ssw' (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    SSRw (mM3 m1 g.metaAddr (Q812C.zF g) nw (xv p.req off)) (nw + 16#64 + bsv off)
      (nw + 16#64 + (mNd (xv p.req off) - 20#64)) p.req (mNd (xv p.req off) - 20#64 - bsv off).toNat := by
  rw [a_eA nw _ (bsv off), Q.AN]
  exact Q.ssRw

theorem PX.we (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    IsRw ((m1.write64 (g.metaAddr + 0x10#64) nw).write64 (g.metaAddr + 0x20#64)
      (mF2 (Q812C.zF g) (xv p.req off))) (nw + 16#64 + (mNd (xv p.req off) - 20#64)) := by
  have hn := Q.nd
  rw [Q.endE]
  exact Q.wA.isRw (Q.newRw (by omega))

/-- The new block. -/
theorem PX.fb (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    FreshBlock env.others (p.L.eraseIdx p.idx) (m2 m1 g nw p.req r0 off) (Pn nw off) p.req := by
  have hn := Q.nd
  have hT := Q.nwT
  have hA := Q.nwA
  have hP := Q.PnT
  have hpre := Q.pre
  refine ⟨fun h => by rw [h] at hP; simp at hP; omega, by omega, by omega, by omega, fun a ha => ?_⟩
  have hnr : NR nw Nd a := by
    unfold NR; rw [Q.inNew]; unfold InRange at ha ⊢; omega
  exact ⟨Q.wrote.isRw (Q.R.newRw a hnr), Q.nlive' hnr, Q.noth hnr, Q.img hnr⟩

theorem PX.cp (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    ∀ j < min r0 p.req, (m2 m1 g nw p.req r0 off).read8 (Pn nw off + BitVec.ofNat 64 j) =
      E.mem.read8 ((eB g r0 off).1 + BitVec.ofNat 64 j) := by
  intro j hj
  have hn := Q.nd
  have hl := Q.lw
  have h1 := Nat.min_le_left r0 p.req
  have h2 := Nat.min_le_right r0 p.req
  rw [Q.PnE, add_ofNat_add, Q.keep (by omega) (by omega) (by omega) (by omega),
    Q.newC (by omega) (by omega)]
  show _ = E.mem.read8 (g.slotAddr 0 + BitVec.ofNat 64 (16 * off) + BitVec.ofNat 64 j)
  rw [sa_off, add_ofNat_add]
  simp only [Nat.zero_mul, Nat.add_zero]

/-- The footprint. -/
theorem PX.fp (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) (a : BitVec 64)
    (h : (m2 m1 g nw p.req r0 off).perm a ≠ E.mem.perm a ∨
      (m2 m1 g nw p.req r0 off).vmMeta a ≠ E.mem.vmMeta a ∨
      (m2 m1 g nw p.req r0 off).read8 a ≠ E.mem.read8 a) :
    ¬ InImage a ∧ ¬ env.others a ∧ (¬ InLive p.L a ∨ InRange (eB g r0 off).1 (eB g r0 off).2 a) := by
  by_cases hm : MW g.metaAddr a
  · have hin := Q.mwNot hm
    have := Q.X.hsep.1 a (Or.inr (Or.inl hin))
    exact ⟨this.2.2.2, this.2.2.1, Or.inl (meta_noLive Q.X.hsi Q.X.hsep Q.X.habs hin)⟩
  by_cases hn : NR nw Nd a
  · exact ⟨Q.img hn, Q.noth hn, Q.nlive hn⟩
  by_cases ho : (a - g.groupAddr).toNat < g.mapPages * 4096
  · have := Q.X.own (Q.inOld.1 ho)
    exact ⟨this.2.1, this.1, this.2.2⟩
  exfalso
  have ag := Q.agE hm hn ho
  rcases h with h | h | h
  · exact h ag.1
  · exact h ag.2.1
  · exact h ag.2.2

/-- `MInv_v4` after the path. -/
theorem PX.mi (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    MInv_v4 env (p.L.eraseIdx p.idx ++ [(Pn nw off, p.req)]) p.R
      (p.b - mallocPhysCost p.req + freePhysRefund r0)
      (p.n - mapCountCost p.req + mapCountCost r0) (p.t - mapByteCost p.req + mapByteCost r0)
      (mSt E (m2 m1 g nw p.req r0 off) ph) := by
  have X := Q.X
  have U := Q.mv
  have hn := Q.nd
  have hT := Q.nwT
  have fb := Q.fb
  have hP' : (gN g nw Nd aid p.req off).slotAddr 0 + BitVec.ofNat 64 (16 * off) = Pn nw off := by
    unfold GroupDesc.slotAddr
    simp only [Nat.zero_mul, Nat.add_zero]
  have habs := U.mabs X.habs X.he
  rw [show U.g' = gN g nw Nd aid p.req off from rfl, hP'] at habs
  refine ⟨sN st g nw Nd aid p.req off, rs, U.stateInv, U.mextra X.hext, U.net X.hnet, Q.mrep,
    Q.msep, habs, ?_, ?_, ?_, ?_, ?_, Q.mx3, Q.anl⟩
  · -- HeapLive
    refine ⟨List.pairwise_append.2 ⟨X.hlive.1.sublist (List.eraseIdx_sublist _ _),
      List.pairwise_singleton _ _, fun f hf f' hf' a hfa hfa' => ?_⟩, fun f hf => ?_⟩
    · rw [List.mem_singleton] at hf'
      subst hf'
      exact (fb.2.2.2.2 a hfa').2.1 ⟨f, hf, hfa⟩
    · rcases List.mem_append.1 hf with hf | hf
      · have hfL := List.mem_of_mem_eraseIdx hf
        obtain ⟨h1, h2⟩ := X.hlive.2 f hfL
        refine ⟨h1, fun a ha => ⟨?_, (h2 a ha).2⟩⟩
        have hlv : InLive p.L a := ⟨f, hfL, ha⟩
        have hm : ¬ MW g.metaAddr a := fun hm =>
          meta_noLive X.hsi X.hsep X.habs (Q.mwNot hm) hlv
        have ho : ¬ (a - g.groupAddr).toNat < g.mapPages * 4096 := by
          intro ho
          rcases (X.own (Q.inOld.1 ho)).2.2 with h | h
          · exact h hlv
          · exact pw_erase X.hlive.1 X.he hf h ha
        have hE : (E.mem.perm a).isSome := by rw [(h2 a ha).1.1]; rfl
        exact (Q.agE hm (Q.R.notNew hE ho) ho).isRw (h2 a ha).1
      · rw [List.mem_singleton] at hf
        subst hf
        exact ⟨fb.2.2.2.1, fun a ha => ⟨(fb.2.2.2.2 a ha).1, (fb.2.2.2.2 a ha).2.2⟩⟩
  · -- MStart
    intro h0
    exfalso
    have := (X.hsi.2.2.2.2.2.2.1 h0).2.2.2.2.2.1
    have hg := X.hg
    rw [this] at hg
    cases hg
  · -- MAcct
    obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := X.hacct
    have s1 := sum_erase mallocPhysCost X.he
    have s2 := sum_erase mapCountCost X.he
    have s3 := sum_erase mapByteCost X.he
    simp only at s1 s2 s3
    have hpre := Q.pre
    have hmp := U.mPhys
    have hph := Q.hph
    have hnd := Q.nd4
    refine ⟨Bh, Nh, Th, I0, T0, ivs, ?_, ?_, ?_, ?_, a5, a6, fun a ha hp => ?_, a8, a9⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil]
      unfold freePhysRefund
      omega
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil]
      omega
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil]
      omega
    · show Bh + heapInitReserve + vaReserveBytes Nh ≤
        ph + mPhys (mvS st g.groupId nw (Nd / 4096) (.userAlloc aid p.req off))
      rw [hnd] at hmp
      omega
    · have hp' : ((m2 m1 g nw p.req r0 off).perm a).isSome := hp
      by_cases hnr : NR nw Nd a
      · exact Or.inr (Or.inl (Q.inTopN hnr))
      by_cases ho : (a - g.groupAddr).toNat < g.mapPages * 4096
      · exfalso
        rw [Q.wrote.perm, Q.R.old a hnr ho] at hp'
        exact absurd hp' (by decide)
      rw [(Q.pvE hnr ho).1] at hp'
      rcases a7 a ha hp' with h | h
      · exact Or.inl h
      · right
        rcases h with h | h
        · exact Or.inl (Q.inTopO h ho)
        · exact Or.inr h
  · -- `need_locks`
    show (m2 m1 g nw p.req r0 off).read8 _ = _
    rw [(Q.agImg image_l3).2.2]
    exact X.hl3
  · -- `page_size`
    show readLe (m2 m1 g nw p.req r0 off) _ _ = _
    rw [readLe_congr 8 _ (fun j hj => (Q.agImg (libc_image (libc_in j 48 (by omega)))).2.2)]
    exact X.hl48

end

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the `mremap` path's facts (`mrFacts'`, q812 Brief I)

`mrFacts'` proves `Realloc3R.mrFacts` (sorried there) with exactly its hypotheses. The decoded
group is a size-class-63 group with its one slot holding `e` (`decode63`); its mapping is
page-aligned, read-write, anonymous and allocator-owned (`SX.own`); the new size fits the physical
budget (`SX.phys`); and for either outcome of the call (no move: `rm_same`; a move: `rm_move`) the
setting `PX` gives `MRP` (`PX.fp`, `PX.mi` and the rest, `Realloc3Y5`–`Realloc3Y10`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812My4

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812Re.V4

section
variable {env : HeapEnv} {p : HeapArgs} {E : State} {st : MallocngState}
  {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {aid r0 off : Nat} {m1 : Memory} {nw : BitVec 64}
  {Nd ph : Nat}

/-- `MRP` from the setting. -/
theorem PX.mrp (Q : PX env p E st rs g aid r0 off m1 nw Nd ph) :
    MRP env p E (eB g r0 off) g.metaAddr (Q812C.zF g) (Q812C.zHb g 0 r0 off) (bsv off)
      (xv p.req off) nw m1 ph := by
  have hn := Q.nd
  have hA := Q.AN
  have hP := Q.P3
  refine ⟨⟨Q.r20, Q.rw10.1, Q.rw10.2, Q.we, Q.ssw', Q.hdr, Q.fb, Q.cp, Q.mi, fun i hi => ?_, ?_,
    by rw [hA]; unfold An; omega, by rw [hA]; unfold An; omega, hP.1, by rw [hA]; exact hP.2⟩,
    Q.fp⟩
  · rw [add_ofNat_add]
    exact (Q.X.hsep.1 _ (Or.inr (Or.inl (Q812Rq.metaIn Q.X.hsi Q.X.hg (by omega))))).2.2.1
  · rw [Q.P3']
    exact Q.noth (Q.nrOf (by omega))

end

theorem mx_nd {req off : Nat} (h : req + 2 ^ 17 ≤ 2 ^ 48) (ho : off ≤ 255) :
    (mNd (xv req off)).toNat = (req + 4115 + 16 * off) / 4096 * 4096 := by
  unfold mNd
  rw [Q812C.toNat_page, mx_toNat' (by simp only [bsv, BitVec.toNat_ofNat]; omega)]
  simp only [bsv, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem mrFacts' {env : HeapEnv} {p : HeapArgs} {E : State} {e : BitVec 64 × Nat}
    (hmi : MInv_v4 env p.L p.R p.b p.n p.t E) (he : blockAt p.L p.idx = some e)
    {M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8} {AV FM : BitVec 32}
    {U : BitVec 16} {Rw : BitVec 32}
    (hD : DF E.mem e.1 M F K hb W F16 F8 AV FM U Rw)
    (hN : DN e.1 hb W F16 F8 AV FM F U Rw)
    (hend : eAddr e.1 W hb F F8 U - BitVec.ofNat 64 (resN hb Rw) = e.1 + BitVec.ofNat 64 e.2)
    (h63 : F16.toNat / 64 % 64 = 63) (hbig : 131051 < (BitVec.ofNat 64 p.req).toNat)
    (hgt : min (eAddr e.1 W hb F F8 U - e.1).toNat 131051 < (BitVec.ofNat 64 p.req).toNat)
    (hpre : 1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧ mapCountCost p.req + 4 ≤ p.n ∧
      mapByteCost p.req ≤ p.t)
    (hro : Q812C.RoData E.mem) :
    MRF env p E e (gBase e.1 W) M F hb (mBs e.1 W hb F F8 U) := by
  obtain ⟨st, rs, g, aid, r0, off, X, rfl, rfl, rfl, rfl, rfl, rfl⟩ := decode63 hmi he hD h63
  dsimp only at hbig ⊢
  have hR := X.rlt
  have hreq48 : p.req + 2 ^ 17 ≤ 2 ^ 48 := by omega
  have hreqN : (BitVec.ofNat 64 p.req).toNat = p.req := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hreqN] at hbig
  have ho := X.slot.1
  have hmp := X.mp
  have hbd := X.bound
  have htop := X.top
  unfold PURE_MMAP_MIN_ADDR PURE_USER_VA_LIMIT at htop
  -- the decoded values
  have hG : gBase (g.slotAddr 0 + BitVec.ofNat 64 (16 * off)) (Q812C.zW g 0 off) = g.groupAddr := by
    unfold gBase; exact Q812C.ga_eq X.hsi X.hg X.hidx X.hs
  have hbs : mBs (g.slotAddr 0 + BitVec.ofNat 64 (16 * off)) (Q812C.zW g 0 off) (Q812C.zHb g 0 r0 off)
      (Q812C.zF g) (Q812C.zF8 g) U = bsv off := by
    unfold mBs sAddr
    rw [hG, X.sa0]
    have h0 : BitVec.ofNat 64 ((Q812C.zHb g 0 r0 off).toNat % 32) = 0#64 := by
      unfold Q812C.zHb; rw [Q812C.hb_mod]
    rw [h0, BitVec.zero_mul, BitVec.add_zero, add_sub_left']
  have hF : (Q812C.zF g).toNat = 4064 + g.mapPages * 4096 := by
    unfold Q812C.zF
    rw [X.wf.2.2.2.2.2.2.2.1, X.li, X.h63, Q812C.toNat_pack _ _ _ (by omega)]
  have hLw : (mLw (Q812C.zF g)).toNat = g.mapPages * 4096 := by
    unfold mLw; rw [Q812C.toNat_page, hF]; omega
  rw [hbs, hG]
  show MRF env p E (eB g r0 off) g.groupAddr g.metaAddr (Q812C.zF g) (Q812C.zHb g 0 r0 off) (bsv off)
  have hNd := mx_nd hreq48 ho
  -- the physical budget
  have hph0 : (p.req + 4115 + 16 * off) / 4096 * 4096 ≤ E.physMemAvail := by
    refine X.phys ?_ hpre.2.2.1
    unfold mallocPhysCost mmapThreshold
    rw [if_neg (by omega)]
    have := pa_le (p.req + 20)
    have : p.req + 20 ≤ Arm64.pageAlignUp (p.req + 20) := by
      simp only [Arm64.pageAlignUp, Arm64.PAGE_SIZE]; omega
    omega
  have hrw : ∀ i < g.mapPages * 4096, IsRw E.mem (g.groupAddr + BitVec.ofNat 64 i) := fun i hi =>
    Q812Rq.rw_top X.hrep ⟨g, X.hg, hmp, by unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have han : ∀ i < g.mapPages * 4096, E.mem.isAnon (g.groupAddr + BitVec.ofNat 64 i) = true :=
    fun i hi => X.hx3.1 g X.hg hmp i hi
  refine ⟨htop.2.2.1, by rw [hLw]; omega, by rw [hLw]; omega,
    by simp only [bsv, BitVec.toNat_ofNat]; omega,
    fun i hi => (hrw i (by rw [hLw] at hi; exact hi)).1,
    fun i hi => han i (by rw [hLw] at hi; exact hi),
    fun a ha => ?_, by rw [hLw, hNd]; omega, fun nw m1 ph hc => ?_⟩
  · rw [hLw] at ha
    have := X.own ((sub_lt_iff (by omega)).1 ha)
    exact ⟨this.1, this.2.1, this.2.2⟩
  -- after the call
  have hc' : (m1 = E.mem ∧ nw = g.groupAddr ∧ ph = E.physMemAvail ∧
        (p.req + 4115 + 16 * off) / 4096 * 4096 = g.mapPages * 4096) ∨
      (ValidMmapAddr (E.mem.unmapNonFrozen g.groupAddr (g.mapPages * 4096)) nw
          ((p.req + 4115 + 16 * off) / 4096 * 4096) ∧
        m1 = E.mem.remapRw g.groupAddr (g.mapPages * 4096) nw ((p.req + 4115 + 16 * off) / 4096 * 4096) ∧
        ph = E.physMemAvail + g.mapPages * 4096 - (p.req + 4115 + 16 * off) / 4096 * 4096) := by
    rcases hc with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left
      refine ⟨h3, h2, h4, ?_⟩
      have := congrArg BitVec.toNat h1
      rw [hLw, hNd] at this
      exact this.symm
    · right
      rw [hLw, hNd] at h2 h3 h4
      exact ⟨h2, h3, h4⟩
  have hR' : ∃ R : RM E.mem m1 g.groupAddr (g.mapPages * 4096) nw
      ((p.req + 4115 + 16 * off) / 4096 * 4096), 2 ^ 16 ≤ nw.toNat ∧ nw.toNat % 4096 = 0 ∧
      nw.toNat + (p.req + 4115 + 16 * off) / 4096 * 4096 ≤ 2 ^ 48 ∧
      ph + (p.req + 4115 + 16 * off) / 4096 * 4096 = E.physMemAvail + g.mapPages * 4096 := by
    rcases hc' with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · subst h1 h2 h3
      rw [h4]
      exact ⟨rm_same hrw han, by omega, htop.2.2.1, by omega, rfl⟩
    · subst h2
      obtain ⟨v1, v2, v3, v4, v5, -⟩ := id h1
      unfold MMAP_MIN_ADDR at v3
      unfold PAGE_SIZE at v4
      unfold USER_VA_LIMIT at v5
      exact ⟨rm_move hrw han h1, v3, v4, v5, by omega⟩
  obtain ⟨R, n0, nA, nT, hph⟩ := hR'
  have Q : PX env p E st rs g aid r0 off m1 nw ((p.req + 4115 + 16 * off) / 4096 * 4096) ph :=
    ⟨X, R, n0, nA, nT, rfl, hbig, hpre, hph, hro⟩
  exact Q.mrp

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: the `mremap` path (`0x100d060`)

`sub x20, x19, x20` (`base`); `needed = (n + 4115 + base) & -4096`; `maplen * 4096 = F & -4096`;
equal: on to `0x100d080` with `nw` the group's base (`mTail`); else `mremap(base, maplen * 4096,
needed, MREMAP_MAYMOVE)` (`wrapRun`), then `mFail` (to the move path) or `mMoved`. The
representation facts are `mrFacts` (`Realloc3R`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 1000000
set_option linter.unusedVariables false

namespace Q812Re.V4

open Q812C (LC upd rd_wr TR cst fsub64 fsub32)
open Q812W2 (Bp)

attribute [local simp] execInstPure execMoveWide CpuState.writeReg CpuState.writeReg64
  CpuState.advancePC

theorem t_movz3 (u : State) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr 3#5) 1#16 0) u =
      { u with regs := u.regs.write 3#5 1#64, pc := u.pc + 4#64 } := by
  simp

theorem mx_toNat {req : Nat} {bs : BitVec 64} (h : bs.toNat + req + 4115 < 2 ^ 48) :
    (mX (BitVec.ofNat 64 req) bs).toNat = req + 4115 + bs.toNat := by
  unfold mX
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The `mremap` path from `0x100d060` (size class 63, `n > 131051` and beyond the slot's
room). -/
theorem mremapPath {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s : Bool → State} (hc : C8 env p s) {B : BitVec 64} (hB : ∀ b, Bp (s b) = B)
    {e : BitVec 64 × Nat} (he : blockAt p.L p.idx = some e) (h0 : ∀ b, (s b).regs.read 0 = e.1)
    (hE : ∀ b, RI env p (s b) (rE (s b) B) (fun _ => False) (fun _ => False))
    (hmi : ∀ b, MInv_v4 env p.L p.R p.b p.n p.t (rE (s b) B))
    (hl : Arm64Ct.LowEq (Sx p (s false)) (rE (s false) B) (rE (s true) B))
    {M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8} {AV FM : BitVec 32}
    {U : BitVec 16} {Rw : BitVec 32}
    (hD : ∀ b, DF (rE (s b) B).mem e.1 M F K hb W F16 F8 AV FM U Rw)
    (hN : DN e.1 hb W F16 F8 AV FM F U Rw)
    (hend : eAddr e.1 W hb F F8 U - BitVec.ofNat 64 (resN hb Rw) = e.1 + BitVec.ofNat 64 e.2)
    {T : Bool → State} {pf : PState}
    (hT : ∀ b, RV (rE (s b) B) (T b) 0x100d060#64
      (upd (vD e.1 (BitVec.ofNat 64 p.req) M F hb W F16 F8 U Rw) 7#5 4032#64) (7#5 :: dD) (some pf))
    (h63 : F16.toNat / 64 % 64 = 63) (hbig : 131051 < (BitVec.ofNat 64 p.req).toNat)
    (hgt : min (eAddr e.1 W hb F F8 U - e.1).toNat 131051 < (BitVec.ofNat 64 p.req).toNat)
    (Hmove : MoveK k env p s e) :
    TR k s T (QR env p s) := by
  have hS0 := fun b => (hc.eb b).st
  have hoth := fun b => (hc.eb b).oth
  have c := RI.lc hc hE
  have hro : ∀ b, Q812C.RoData (rE (s b) B).mem := fun b => Q812C.roData_of_loaded (hE b).ld
  have MR : ∀ b, MRF env p (rE (s b) B) e (gBase e.1 W) M F hb (mBs e.1 W hb F F8 U) := fun b =>
    mrFacts' (hmi b) he (hD b) hN hend h63 hbig hgt (hc.eb b).pre.2.2.2.2 (hro b)
  have hsec : ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a := by
    obtain ⟨e', he', -, hs⟩ := hc.blk
    rw [he] at he'
    cases he'
    exact hs
  have hl' := hl
  obtain ⟨-, -, -, -, hlp, hlv, -, -, -, -, -, -, -, -, hlo⟩ := hl'
  -- sub x20, x19, x20
  refine Q812Re.stW c hT 0xc060 0x100d064#64
    (.addSubShift .W64 .SUB (.gpr 20#5) (.gpr 19#5) (.gpr 20#5) .LSL 0) 20#5 (mBs e.1 W hb F F8 U) rfl
    (fun b => by
      rw [x_subr _ _ _ _ rfl rfl rfl, (hT b).rv 19#5 (by simp [dD]), (hT b).rv 20#5 (by simp [dD]),
        (hT b).pc]
      simp [upd, vD, vB, vA, vC, mBs])
    (fun T1 hT1 => ?_)
  -- movz x2, #4115
  refine Q812Re.stW c hT1 0xc064 0x100d068#64 (.moveWide .W64 .MOVZ (.gpr 2#5) 4115#16 0) 2#5 4115#64 rfl
    (fun b => by rw [Q812R4S.x_mz _ _ _ rfl, (hT1 b).pc]; rfl)
    (fun T2 hT2 => ?_)
  -- add x25, x21, x2
  refine Q812Re.stW c hT2 0xc068 0x100d06c#64
    (.addSubShift .W64 .ADD (.gpr 25#5) (.gpr 21#5) (.gpr 2#5) .LSL 0) 25#5
    (BitVec.ofNat 64 p.req + 4115#64) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, (hT2 b).rv 21#5 (by simp [dD]), (hT2 b).rv 2#5 (by simp),
        (hT2 b).pc]
      simp [upd, vD, vB, vA, vC])
    (fun T3 hT3 => ?_)
  -- and x1, x1, #-4096
  refine Q812Re.stW c hT3 0xc06c 0x100d070#64
    (.logicalImm .W64 .AND (.gpr 1#5) (.gpr 1#5) 0xfffffffffffff000#64) 1#5 (mLw F) rfl
    (fun b => by
      rw [x_andm _ _ _ rfl rfl, (hT3 b).rv 1#5 (by simp [dD]), (hT3 b).pc]
      simp [upd, vD, vB, vA, vC, mLw])
    (fun T4 hT4 => ?_)
  -- add x25, x25, x20
  refine Q812Re.stW c hT4 0xc070 0x100d074#64
    (.addSubShift .W64 .ADD (.gpr 25#5) (.gpr 25#5) (.gpr 20#5) .LSL 0) 25#5
    (mX (BitVec.ofNat 64 p.req) (mBs e.1 W hb F F8 U)) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, (hT4 b).rv 25#5 (by simp), (hT4 b).rv 20#5 (by simp),
        (hT4 b).pc]
      simp [upd, mX])
    (fun T5 hT5 => ?_)
  -- and x26, x25, #-4096
  refine Q812Re.stW c hT5 0xc074 0x100d078#64
    (.logicalImm .W64 .AND (.gpr 26#5) (.gpr 25#5) 0xfffffffffffff000#64) 26#5
    (mNd (mX (BitVec.ofNat 64 p.req) (mBs e.1 W hb F F8 U))) rfl
    (fun b => by
      rw [x_andm _ _ _ rfl rfl, (hT5 b).rv 25#5 (by simp), (hT5 b).pc]
      simp [upd, mNd])
    (fun T6 hT6 => ?_)
  -- cmp x1, x26
  refine Q812Re.stF c hT6 0xc078 0x100d07c#64 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 26#5) .LSL 0)
    (fsub64 (mLw F) (mNd (mX (BitVec.ofNat 64 p.req) (mBs e.1 W hb F F8 U)))) rfl
    (fun b => by
      rw [Q812Re.x_cmp64 _ 1#5 26#5 rfl rfl, (hT6 b).rv 1#5 (by simp), (hT6 b).rv 26#5 (by simp),
        (hT6 b).pc]
      simp [upd, fsub64])
    (fun T7 hT7 => ?_)
  -- the arithmetic
  have bsl := (MR false).bsl
  have hx := mx_toNat (req := p.req) bsl
  have hNd : (mNd (mX (BitVec.ofNat 64 p.req) (mBs e.1 W hb F F8 U))).toNat =
      (mX (BitVec.ofNat 64 p.req) (mBs e.1 W hb F F8 U)).toNat / 4096 * 4096 :=
    Q812C.toNat_page (mX (BitVec.ofNat 64 p.req) (mBs e.1 W hb F F8 U))
  have hLw : (mLw F).toNat = F.toNat / 4096 * 4096 := Q812C.toNat_page F
  have hG48 : (gBase e.1 W).toNat < 2 ^ 48 := by have := (MR false).gT; have := (MR false).l0; omega
  by_cases hLN : mLw F = mNd (mX (BitVec.ofNat 64 p.req) (mBs e.1 W hb F F8 U))
  · -- no move: on to `0x100d080`
    refine Q812Re.stBn c hT7 0xc07c .NE 0x7c#64 0x100d080#64 rfl
      (by rw [Q812C.c_ne64]; simp [hLN]) (fun T8 hT8 => ?_)
    have MP := fun b => (MR b).post (gBase e.1 W) (rE (s b) B).mem (rE (s b) B).physMemAvail
      (Or.inl ⟨hLN, rfl, rfl, rfl⟩)
    refine mTail hc hB he hE (fun b => (MP b).toMRQ) (fun b a hn => ?_)
      (fun b a hn => Or.inr ((MP b).fp a (Or.inr (Or.inr hn)))) (fun b => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
      (fun b => Q772.code_of_loaded (hE b).ld) hl hT8
      ⟨by simp [dD], by simp [upd, vD, vB, vA, vC]⟩ (fun h => by
        rw [h] at hG48; have : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl; omega)
      ⟨by simp, by simp [upd]⟩ ⟨by simp [dD], by simp [upd, vD, vB, vA, vC]⟩
      ⟨by simp [dD], by simp [upd, vD, vB, vA, vC]⟩ ⟨by simp [dD], by simp [upd, vD]⟩
      ⟨by simp, by simp [upd]⟩ ⟨by simp, by simp [upd]⟩
    refine (MP b).fp a ?_
    by_cases hp : (mFin (rE (s b) B).mem M F (gBase e.1 W) (mX (BitVec.ofNat 64 p.req)
        (mBs e.1 W hb F F8 U)) (mBs e.1 W hb F F8 U) p.req hb).perm a = (rE (s b) B).mem.perm a
    · exact Or.inr (Or.inl fun hv => hn ⟨hp, hv⟩)
    · exact Or.inl hp
  · -- the move: `mov x2, x26; mov w3, #1; bl mremap`
    refine Q812Re.stBt c hT7 0xc07c .NE 0x7c#64 0x100d0f8#64 rfl
      (by rw [Q812C.c_ne64]; simp [hLN]) (fun T8 hT8 => ?_)
    refine Q812Re.stW c hT8 0xc0f8 0x100d0fc#64
      (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 26#5) .LSL 0) 2#5
      (mNd (mX (BitVec.ofNat 64 p.req) (mBs e.1 W hb F F8 U))) rfl
      (fun b => by
        rw [Q812W2.x_movx _ 2#5 26#5 rfl rfl, (hT8 b).rv 26#5 (by simp), (hT8 b).pc]
        simp [upd])
      (fun T9 hT9 => ?_)
    refine Q812Re.stW c hT9 0xc0fc 0x100d100#64 (.moveWide .W32 .MOVZ (.gpr 3#5) 1#16 0) 3#5 1#64 rfl
      (fun b => by rw [t_movz3, (hT9 b).pc]; rfl)
      (fun T10 hT10 => ?_)
    have hlT := lowEq_rv hl hT10 trivial
    have hg := lcgood c hT10
    refine cst 0x100d100#64 0xc100 (.bl 0x114#64) []
      (fun b => { T10 b with regs := (T10 b).regs.write 30 0x100d104#64, pc := 0x100d214#64 }) rfl hg
      (fun b => (hT10 b).pc) c.ra (lcspS c hT10)
      (fun b => by
        rw [x_bl, (hT10 b).pc, show (0x100d100#64 : BitVec 64) + 4#64 = 0x100d104#64 by decide,
          show (0x100d100#64 : BitVec 64) + 0x114#64 = 0x100d214#64 by decide])
      (fun b => Q812W2.e_nil _ _ _ (hg b).2.2 rfl rfl) Q772.clean_nil ?_
    have rd : ∀ b (j : BitVec 5), j ≠ 30#5 →
        ({ T10 b with regs := (T10 b).regs.write 30 0x100d104#64, pc := 0x100d214#64 } : State).regs.read j =
          (T10 b).regs.read j := fun b j hj => by
      show ((T10 b).regs.write 30 _).read j = _
      rw [rd_wr, if_neg (show ¬ (j = 30) from hj)]
    have hbt := fun b => Q812W2.bp_toNat (hS0 b)
    have hst1 := fun b => (hS0 b).1
    unfold heapStackNeed at hst1
    have hsbB : ∀ b a, Q812R4S.Stk B a → stackBelow p.stackLo (s b).sp a := fun b a h =>
      (stk_sb (hS0 b) (by rw [hB b]; exact h)).1
    refine Q812R4S.wrapRun hk (fun b => hg b) (fun _ => rfl)
      (fun b => (hT10 b).sp.trans ((hE b).sp.trans (hB b)))
      (by rw [← hB false]; have := hbt false; have := hst1 false; omega)
      (by rw [← hB false]; have := hbt false; have := (hc.eb false).al; omega)
      (fun b => by rw [← hB b]; have := hbt b; omega) c.ra
      (fun b a h => by
        show IsRw (T10 b).mem a
        rw [(hT10 b).mem]
        exact Q772.isRw_congr ((hE b).pk a (Or.inl (hoth b a (hsbB b a h))))
          ((hS0 b).2.2 a (hsbB b a h)).1)
      (fun a h => ((hS0 false).2.2 a (hsbB false a h)).2)
      (G := gBase e.1 W) (Lw := mLw F) (Nv := mNd (mX (BitVec.ofNat 64 p.req) (mBs e.1 W hb F F8 U)))
      (fun b => by rw [rd b _ (by decide), (hT10 b).rv 0#5 (by simp [dD])]; simp [upd, vD, vB, vA, vC])
      (fun b => by rw [rd b _ (by decide), (hT10 b).rv 1#5 (by simp)]; simp [upd])
      (fun b => by rw [rd b _ (by decide), (hT10 b).rv 2#5 (by simp)]; simp [upd])
      (fun b => by rw [rd b _ (by decide), (hT10 b).rv 3#5 (by simp)]; simp [upd])
      (fun b => by show ((T10 b).regs.write 30 _).read 30#5 = _; simp [rd_wr])
      (by rw [rd false _ (by decide), rd true _ (by decide), (hT10 false).rv 5#5 (by simp [dD]),
        (hT10 true).rv 5#5 (by simp [dD])])
      (fun a => by
        show (T10 false).mem.perm a = (T10 true).mem.perm a
        rw [(hT10 false).mem, (hT10 true).mem]; exact hlp a)
      (fun a => by
        show (T10 false).mem.vmMeta a = (T10 true).mem.vmMeta a
        rw [(hT10 false).mem, (hT10 true).mem]; exact hlv a)
      (by
        show (T10 false).os.physMemAvail = (T10 true).os.physMemAvail
        rw [(hT10 false).os, (hT10 true).os]; exact hlo.2.2.2.2.2.2.2.2.2.2)
      (MR false).gA (MR false).gT (by rw [hNd, hx]; omega) (by rw [hNd, hx]; omega)
      (by rw [hNd]; omega) (MR false).l0 (by rw [hLw]; omega)
      (fun b i hi => by show (T10 b).mem.perm _ = _; rw [(hT10 b).mem]; exact (MR b).rw i hi)
      (fun b i hi => by show (T10 b).mem.isAnon _ = _; rw [(hT10 b).mem]; exact (MR b).an i hi)
      (fun b => by
        show _ ≤ (T10 b).os.physMemAvail + _
        rw [(hT10 b).os]; exact (MR b).ph)
      (fun a h ho => ((MR false).own a ho).1 (hoth false a (hsbB false a h)))
      (fun b => (hT10 b).tp.trans (hE b).eok.1)
      (fun b i hi => by
        show IsRw (T10 b).mem _
        rw [(hT10 b).mem]; exact (hE b).eok.2.1 _ (errno_wi (errno_in i hi)))
      (fun Uu hWO hx0 hcase => ?_)
    rcases hcase with ⟨w, hw⟩ | hmv
    · exact mFail hc hB hE hmi hT10 hlT ⟨by simp [dD], by simp [upd, vD, vB, vA, vC]⟩
        ⟨by simp [dD], by simp [upd, vD, vB, vA, vC]⟩ ⟨by simp [dD], by simp [upd, vD, ← hend]⟩
        hWO hw Hmove
    · exact mMoved hc hB he hsec hE MR hT10 hlT ⟨by simp, by simp [upd]⟩
        ⟨by simp [dD], by simp [upd, vD, vB, vA, vC]⟩ ⟨by simp [dD], by simp [upd, vD, vB, vA, vC]⟩
        ⟨by simp [dD], by simp [upd, vD]⟩ ⟨by simp, by simp [upd]⟩ ⟨by simp, by simp [upd]⟩
        hLN hWO hx0 hmv

end Q812Re.V4

end
end

section
section
/-!
# q812 `realloc` over `MInv_v4`: assembly

`ChachaPolyCt.minv_reallocOk_v4_dev`: `ReallocP`'s assembly (prologue, `get_meta` decode,
dispatch) with the in-place path (`inPlace2`), the move path (`movePath`) and the `mremap` path
(`mremapPath`) over `MInv_v4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V4

open Q812C (LC upd rd_wr TR cst)
open Q812W2 (Bp)

/-- The run of `realloc` from the end of its prologue (`0x100cd60`): the inlined `get_meta`
decode and the nominal-size checks (`decRun`), the dispatch (`dispatch`), then the in-place path
(`inPlace`), the `mremap` path (`mremapPath`) or the move path (`Hmove`). -/
theorem afterPrologue2 {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s : Bool → State} (hc : C8 env p s) {B : BitVec 64} (hB : ∀ b, Bp (s b) = B)
    {e : BitVec 64 × Nat} (he : blockAt p.L p.idx = some e) (h0 : ∀ b, (s b).regs.read 0 = e.1)
    (hE : ∀ b, RI env p (s b) (rE (s b) B) (fun _ => False) (fun _ => False))
    (hmi : ∀ b, MInv_v4 env p.L p.R p.b p.n p.t (rE (s b) B))
    (hl : Arm64Ct.LowEq (Sx p (s false)) (rE (s false) B) (rE (s true) B))
    (Hmove : MoveK k env p s e) :
    TR k s (fun b => rE (s b) B) (QR env p s) := by
  obtain ⟨M, F, K, hb, W, F16, F8, AV, FM, U, Rw, hD, hN, hend⟩ :=
    decodeFacts' hc.to2 hB he h0 (fun b => (Q812X3.to_v2 ∘ Q812X4.to_v3) (hmi b)) hl
  have c : LC s (fun b => rE (s b) B) := RI.lc hc hE
  have hE0 : ∀ b, RV (rE (s b) B) (rE (s b) B) 0x100cd60#64
      (upd (fun _ => e.1) 21#5 (BitVec.ofNat 64 p.req)) [19#5, 21#5] none := fun b =>
    RV.self _ _ rfl _ _ (fun j hj => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl
      · show (Ra13 (s b) B).read 19#5 = _
        rw [ra13_read]; simp only [upd]; rw [if_neg (by decide)]; simp; exact h0 b
      · show (Ra13 (s b) B).read 21#5 = _
        rw [ra13_read]; simp only [upd, if_pos]; simp; exact (hc.eb b).pre.2.2.2.1)
      (fun j hj => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
        rcases hj with rfl | rfl <;> decide)
  refine decRun c hE0 hD hN (fun T hT => dispatch c hT hN.sc
    (fun T pf hT hfit => inPlace2 hk hc hB he h0 hE hmi hl hD hN hend hT hfit Hmove)
    (fun T pf hT => Hmove _ T _ dD (fun _ => some pf) hE hmi hl hT (by simp [dD]) (by simp [dD])
      (by simp [dD]) (by simp [vD, vB, vA, vC]) (by simp [vD, vB, vA, vC]) ?_)
    (fun T pf hT h63 hbig hgt => mremapPath hk hc hB he h0 hE hmi hl hD hN hend hT h63 hbig hgt Hmove))
  rw [← hend]; rfl

/-- The lockstep run of `__libc_realloc` on a live block. -/
theorem realloc_treach2 (k : State → State) (hk : KernelOk k) (env : HeapEnv) :
    ∀ (p : HeapArgs) (s : Bool → State), (∀ b, (s b).pc = reallocAddr) →
      (∀ b, (s b).status = .Running) → (∀ b, ImageLoaded (s b)) →
      (∀ b, ¬ Arm64Ct.CallStop (s b) (s b)) →
      (∀ b, EnvOk (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
        (s b).regs.read 30 ∈ returnSites reallocAddr ∧ RPre env p (s b)) →
      Arm64Ct.LowEq p.sec (s false) (s true) →
      Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) s (fun S' =>
        (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
        ∃ _ : Unit, Arm64Ct.LowEq (heapSecOut p (s false)) (S' false) (S' true) ∧
          ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ RPost env p (s b) (S' b)) := by
  intro p s hpc hrun hld _ hpre hlow
  have hc : C8 env p s := ⟨fun b => ⟨hpc b, hrun b, hld b, (hpre b).1, (hpre b).2.1, (hpre b).2.2.1,
    (hpre b).2.2.2.1, (hpre b).2.2.2.2⟩, hlow⟩
  obtain ⟨e, he, h0, -⟩ := hc.blk
  have hB : ∀ b, Bp (s b) = Bp (s false) := fun b => by unfold Bp; rw [hc.spe b]
  show TR k s s (QR env p s)
  refine prologue (fun b => (hc.eb b).ph he (h0 b)) hB ?_
  have hW := fun b => (wrote_Mr (hc.eb b).st (hB b)).2.2.2.2
  refine afterPrologue2 hk hc hB he h0 (fun b => ri_E (hc.eb b) (hB b))
    (fun b => minv_rE (hc.eb b) (hB b))
    (lowEq_E hlow (hc.eb false).pre.1.2.2.1 (hc.eb false).pre.2.2.1 hW hc.spe) ?_
  intro E S v dom ps hE hmi hl hS h19 h21 h23 hv19 hv21 hv23
  exact movePath hk hc hE hmi hl he hS h19 h21 h23 hv19 hv21 hv23

theorem reallocOk (k : State → State) (hk : KernelOk k) :
    HeapReallocOk (kernelProgram k) MInv_v4 := by
  intro env
  unfold ChachaPolyCt.CtCall Arm64Ct.CtCall
  exact Arm64Ct.ctCallOut_of_treach k (realloc_treach2 k hk env)

end Q812Re.V4

theorem ChachaPolyCt.minv_reallocOk_v4_dev :
    ∀ k, KernelOk k → HeapReallocOk (kernelProgram k) MInv_v4 := Q812Re.V4.reallocOk

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → HeapReallocOk (kernelProgram k) MInv_v4 := by
  apply ChachaPolyCt.minv_reallocOk_v4_dev <;> assumption

end
