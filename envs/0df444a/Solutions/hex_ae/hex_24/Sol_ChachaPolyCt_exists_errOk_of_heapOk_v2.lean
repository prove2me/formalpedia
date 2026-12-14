-- Prove2me | solution 1 for ChachaPolyCt.exists_errOk_of_heapOk_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T02:50:00.913652+00:00
-- url     : https://prove2.me/submissions/185d5384-28ab-4af2-a7df-043bba77f640

import Theorems.hex_6c.hex_f5.Thm_ChachaPolyCt_pthreadOk
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_15.hex_15.Def_ChachaPolyCt_Pthread
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2

section
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793

theorem step_det (k : State → State) {s t u : State}
    (h1 : Step (kernelProgram k) s t) (h2 : Step (kernelProgram k) s u) : t = u := by
  cases h1 with
  | exec _ f1 n1 =>
    cases h2 with
    | exec _ f2 _ => rw [f1] at f2; cases f2; rfl
    | exec_svc _ f2 _ => rw [f1] at f2; cases f2; exact absurd rfl n1
    | halt_unmapped _ f2 => rw [f1] at f2; cases f2
  | exec_svc _ f1 v1 =>
    cases h2 with
    | exec _ f2 n2 => rw [f1] at f2; cases f2; exact absurd rfl n2
    | exec_svc _ _ v2 =>
      obtain ⟨r1, a1, e1⟩ := v1
      obtain ⟨r2, a2, e2⟩ := v2
      have a1' : r1 = k s := a1
      have a2' : r2 = k s := a2
      rw [e1, e2, a1', a2']
    | halt_unmapped _ f2 => rw [f1] at f2; cases f2
  | halt_unmapped _ f1 =>
    cases h2 with
    | exec _ f2 _ => rw [f1] at f2; cases f2
    | exec_svc _ f2 _ => rw [f1] at f2; cases f2
    | halt_unmapped _ _ => rfl

theorem runTo_det (k : State → State) {stop : State → Prop} {s t u : State} {a b : List Effect}
    (h1 : RunTo (kernelProgram k) stop s t a) (h2 : RunTo (kernelProgram k) stop s u b) :
    t = u ∧ a = b := by
  induction h1 generalizing u b with
  | here h =>
    cases h2 with
    | here _ => exact ⟨rfl, rfl⟩
    | step hc _ _ => exact absurd h hc
  | step hc hs _ ih =>
    cases h2 with
    | here h => exact absurd h hc
    | step _ hs' hr' =>
      cases step_det k hs hs'
      obtain ⟨e1, e2⟩ := ih hr'
      exact ⟨e1, by rw [e2]⟩

theorem step_running {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

theorem reaches_of_runTo (k : State → State) {stop : State → Prop} {s t : State} {a : List Effect}
    (h : RunTo (kernelProgram k) stop s t a) (tr : List Effect) :
    StepReachesTrace (kernelProgram k) (fun s _ => stop s) s tr := by
  induction h generalizing tr with
  | here h => exact .here h
  | step _ hs _ ih =>
    refine .step (step_running hs) ⟨_, hs⟩ (fun s' hs' => ?_)
    cases step_det k hs hs'
    exact ih _

theorem ctRun_of_runs (k : State → State) {entry : BitVec 64} {stop : State → State → Prop}
    {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ stop s₁ s₁ → ¬ stop s₂ s₂ → Pre p s₁ → Pre p s₂ → LowEq (secIn p) s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (stop s₁) s₁ s₁' tr₁ ∧
        RunTo (kernelProgram k) (stop s₂) s₂ s₂' tr₂ ∧ ctTraceEquiv tr₁ tr₂ ∧
        ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧ Post p w s₁ s₁' ∧ Post p w s₂ s₂') :
    CtRun (kernelProgram k) entry stop Pre secIn secOut Post := by
  intro p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, ht, i1, i2, rest⟩ := H p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨reaches_of_runTo k r1 [], ?_⟩
  intro t₁ t₂ a₁ a₂ q1 q2
  obtain ⟨e1, e2⟩ := runTo_det k r1 q1
  obtain ⟨e3, e4⟩ := runTo_det k r2 q2
  subst e1; subst e2; subst e3; subst e4
  exact ⟨ht, i1, i2, rest⟩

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

end Q793
end

section
/-! # q793: generic address arithmetic (split out of q771's `Inv.lean`) -/

open Arm64 ChachaPolyCt

namespace Q793

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

theorem inRange_add (x : BitVec 64) (n i : Nat) (h : x.toNat + n < 2 ^ 64) (hi : i < n) :
    InRange x n (x + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [toNat_add_of x i (by omega)]
  omega

/-- All `k` bytes from `x + o` are in the `n`-byte range at `x`. -/
theorem sub_range (x : BitVec 64) (n o k : Nat) (h : x.toNat + n < 2 ^ 64) (hk : o + k ≤ n) :
    ∀ i, i < k → InRange x n (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add x n (o + i) h (by omega)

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

end Q793
end

section
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q793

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

theorem bytes32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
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
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read32_write32_same (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  unfold Mem.read32 Mem.write32
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes32 v

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

theorem read32_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 4 a 8) :
    (m.write64 a v).read32 x = m.read32 x :=
  read32_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

theorem read64_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 8 a 4) :
    (m.write32 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off m a y v hy) x h

theorem read32_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 4 a 4) :
    (m.write32 a v).read32 x = m.read32 x :=
  read32_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off m a y v hy) x h

end Q793

namespace Q793

theorem rwN_sub {m : Memory} {x : BitVec 64} {n : Nat} (h : RwN m x n) (o k : Nat)
    (hk : o + k ≤ n) : RwN m (x + BitVec.ofNat 64 o) k := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

end Q793
end

section
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q793

def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

/-- The stop of `StaysNested`: the call's return, `sp` above the entry `sp`, or `pc` in `main`. -/
def NStop (t u : State) : Prop := CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- q782: the runs stop at `NStop` (so `StaysNested` follows), given that the current states have
`sp` at or below the entry `sp`, and end at the call's return. -/
def Reach (k : State → State) (s₀ S : Bool → State) (Q : (Bool → State) → Prop) : Prop :=
  (∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat) →
  ∃ (tr : Bool → List Effect) (S' : Bool → State), (∀ b, RunTo (kernelProgram k) (NStop (s₀ b)) (S b) (S' b) (tr b)) ∧
    (∀ b, CallStop (s₀ b) (S' b)) ∧ ctTraceEquiv (tr false) (tr true) ∧ Q S'

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem Reach.done (hs : ∀ b, CallStop (s₀ b) (S b)) (h : Q S) : Reach k s₀ S Q :=
  fun _ => ⟨fun _ => [], S, fun b => .here (Or.inl (hs b)), hs, ⟨[], rfl, rfl⟩, h⟩

/-- One may assume `sp` at or below the entry `sp` when proving `Reach`. -/
theorem Reach.assume (h : (∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat) → Reach k s₀ S Q) :
    Reach k s₀ S Q := fun hb => h hb hb

/-- A run to `NStop` that ends at the call's return is a run to `CallStop`. -/
theorem runTo_callStop_of_nstop {prog : Program} {t u v : State} {tr : List Effect}
    (h : RunTo prog (NStop t) u v tr) (hv : CallStop t v) : RunTo prog (CallStop t) u v tr := by
  induction h with
  | here _ => exact .here hv
  | step hc hs _ ih => exact .step (fun h => hc (Or.inl h)) hs (ih hv)

theorem ctTraceEquiv_prefix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (c ++ a) (c ++ b) := by
  obtain ⟨t, ht, -⟩ := ctTraceEquiv_of_clean hc
  obtain ⟨u, ha, hb⟩ := h
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ht ha, app _ _ _ _ ht hb⟩

theorem ctTraceEquiv_append {a b c d : List Effect} (h1 : ctTraceEquiv a b)
    (h2 : ctTraceEquiv c d) : ctTraceEquiv (a ++ c) (b ++ d) := by
  obtain ⟨t, ha, hb⟩ := h1
  obtain ⟨u, hc, hd⟩ := h2
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ha hc, app _ _ _ _ hb hd⟩

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat :=
      by intro b h; exact h) : Reach k s₀ S Q := by
  intro hsb
  obtain ⟨tr, S', hr, hcs, hcl, hq⟩ := h (fun b => hspf b (hsb b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_, hcs,
    ctTraceEquiv_prefix hcl' hcl, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    refine .step ?_ hstep (hr b)
    rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h1 | h1)
    · rw [hpc b] at h1; exact hra b h1
    · rw [(hg b).2.1] at h1; cases h1
    · rw [(hg b).2.1] at h1; cases h1
    · exact absurd (hsb b) (by omega)
    · rw [hpc b] at h1; exact hm h1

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

/-- A DIT-covered instruction without effects of its own. -/
theorem stepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat :=
      by intro b h; exact h) : Reach k s₀ S Q := by
  refine step pcv o i [] f hdec ha ho h4 hi hg hpc hra hx (fun b => ?_) clean_nil h hm hspf
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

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

theorem stepLdr (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (canRead_rw (hr b)) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (canRead_rw (hr b))

theorem stepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : Reach k s₀ (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write _ _) h hm
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

/-- `ldp x_d1, x_d2` of two doublewords, without write-back. -/
theorem stepLdp (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => { s with regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `stp` of two doublewords, without write-back. -/
theorem stepStp (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw1 : ∀ b, RwN (S b).mem ea 8) (hw2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b),
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h hm
  · simp only [execInstPure, execStp, hal b, hea b, MemWidth.bytes, canWrite_rw (hw1 b),
      canWrite_rw (hw2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSized, hv1 b, hv2 b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canWrite_rw (hw1 b), canWrite_rw (hw2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `stp x29, x30, [sp, #off]!`. -/
theorem stepStpPre (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 (.PreIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hw1 : ∀ b, RwN (S b).mem (sp + off) 8) (hw2 : ∀ b, RwN (S b).mem (sp + off + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hno : (sp + off).toNat ≤ sp.toNat)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite (sp + off) 8, .memWrite (sp + off + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h hm
    (fun b hb => by show (sp + off).toNat ≤ _; rw [hsp b] at hb; omega)
  · have e : evalAddrMode (S b) (.PreIndex .sp off) = (sp + off, some (.sp, sp + off)) := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, MemWidth.bytes, canWrite_rw (hw1 b),
      canWrite_rw (hw2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSized, hv1 b, hv2 b, CpuState.setMem, CpuState.advancePC, CpuState.writeReg64,
      hpc b]
  · have e : (evalAddrMode (S b) (.PreIndex .sp off)).1 = sp + off := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, pairMemWidth, MemWidth.bytes, canWrite_rw (hw1 b), canWrite_rw (hw2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `ldp x_d1, x_d2, [sp], #off`. -/
theorem stepLdpPost (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hr1 : ∀ b, RwN (S b).mem sp 8) (hr2 : ∀ b, RwN (S b).mem (sp + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 sp = v1 b) (hv2 : ∀ b, (S b).mem.read64 (sp + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hup : ∀ b, (sp + off).toNat ≤ (s₀ b).sp.toNat)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead sp 8, .memRead (sp + 8#64) 8]
    (fun b s => { s with
      regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), sp := sp + off,
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
    (fun b _ => hup b)
  · have e : evalAddrMode (S b) (.PostIndex .sp off) = (sp, some (.sp, sp + off)) := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b]
  · have e : (evalAddrMode (S b) (.PostIndex .sp off)).1 = sp := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

end Q793
end

section
/-!
# q771: composing an inner call, and the missing clause

`CtCall` gives a run of the callee to its own first return `CallStop t`. A caller entered at `s₀`
needs the same states to be no `CallStop s₀`. `CtCall` says nothing about the callee's intermediate
states, so this does not follow from `HeapOk_v2`. `Below prog t` is the clause that is missing: the
callee never raises `sp` above its entry value before it returns. With it, an inner call composes
(`call_compose`) whenever the caller has a non-empty frame.
-/

open Arm64 ChachaPolyCt

namespace Q793

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running hs)) hs (ih h2)

end Q793
end

section
/-!
# q782: both conjuncts of `CtCallOut` from runs to `NStop`

A call proof gives, for two admissible entry states, runs to `NStop` (the stop of `StaysNested`)
that end at the call's return. Then the `CtRun` conjunct holds (the runs are runs to `CallStop`),
and so does `StaysNested` (take both entry states equal; by determinism the run to `CallStop` is
that run).
-/

open Arm64 ChachaPolyCt

namespace Q793

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

/-- An inner call's run that stays nested (from `StaysNested`), then the caller's run from its
return: one run of the caller to `NStop`, the caller having a non-empty frame. -/
theorem nstop_compose {prog : Program} {s₀ t u v : State} {a b : List Effect}
    (h1 : RunTo prog (NStop t) t u a) (hframe : t.sp.toNat < s₀.sp.toNat)
    (h2 : RunTo prog (NStop s₀) u v b) : RunTo prog (NStop s₀) t v (a ++ b) := by
  refine runTo_compose h1 (fun w hw hr hs => ?_) h2
  unfold NStop at hs hw
  apply hw
  rcases hs with (⟨-, -, hsp⟩ | ⟨c, h⟩ | ⟨c, h⟩) | hlt | hm
  · exact Or.inr (Or.inl (by rw [hsp]; exact hframe))
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr hm)

theorem ctCallOut_of_nruns (k : State → State) {entry : BitVec 64} {P W : Type}
    {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ →
      (EnvOk s₁ ∧ s₁.dit = true ∧ s₁.sp.toNat % 16 = 0 ∧ s₁.regs.read 30 ∈ returnSites entry ∧
        Pre p s₁) →
      (EnvOk s₂ ∧ s₂.dit = true ∧ s₂.sp.toNat % 16 = 0 ∧ s₂.regs.read 30 ∈ returnSites entry ∧
        Pre p s₂) →
      LowEq (secIn p) s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (NStop s₁) s₁ s₁' tr₁ ∧
        RunTo (kernelProgram k) (NStop s₂) s₂ s₂' tr₂ ∧ CallStop s₁ s₁' ∧ CallStop s₂ s₂' ∧
        ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧
          (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post p w s₁ s₁') ∧
          (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post p w s₂ s₂')) :
    CtCallOut (kernelProgram k) entry Pre secIn secOut Post := by
  refine ⟨ctRun_of_runs k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, fun p s h1 h2 h3 h5 h7 => ?_⟩
  · obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, c1, c2, rest⟩ := H p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨s₁', s₂', tr₁, tr₂, runTo_callStop_of_nstop r1 c1, runTo_callStop_of_nstop r2 c2, rest⟩
  · obtain ⟨s', -, tr', -, r1, -, c1, -⟩ :=
      H p s s h1 h2 h3 h3 h5 h5 h7 h7 (lowEq_refl _ s)
    intro v tr hv
    obtain ⟨e1, e2⟩ := runTo_det k (runTo_callStop_of_nstop r1 c1) hv
    subst e1; subst e2
    exact r1

end Q793
end

section
/-!
# q771: `CRYPTO_get_thread_local(0)` after the first use, in lockstep
-/

open Arm64 ChachaPolyCt

namespace Q793

/-- The instruction addresses the queue's initialised paths execute. -/
def qcode (pc : BitVec 64) : Bool :=
  (0x1004d34 ≤ pc.toNat && pc.toNat < 0x1005014) ||
  (0x10066c4 ≤ pc.toNat && pc.toNat < 0x1006760) || pc.toNat == 0x100b318 ||
  (0x100b7d0 ≤ pc.toNat && pc.toNat < 0x100bb30) ||
  (0x100dc48 ≤ pc.toNat && pc.toNat < 0x100dc58) ||
  (0x100e630 ≤ pc.toNat && pc.toNat < 0x100e64c)

theorem qcode_not_main {pc : BitVec 64} (h : qcode pc = true) : ¬ InMain pc := by
  unfold qcode at h; unfold InMain
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

theorem ne_ra {ra pc : BitVec 64} (h : qcode ra = false) (hp : qcode pc = true) : pc ≠ ra := by
  intro e; rw [e, h] at hp; cases hp

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

theorem good_mem {S : Bool → State} (hg : Good S) (T : Bool → State)
    (h : ∀ b, Code (T b).mem) (hs : ∀ b, (T b).status = (S b).status)
    (hd : ∀ b, (T b).dit = (S b).dit) : Good T :=
  fun b => ⟨h b, (hs b).trans (hg b).2.1, (hd b).trans (hg b).2.2⟩

/-- All bytes of `[a, a + n)` are in `A`. -/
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

/-- Two ranges at constant offsets from a common base. -/
theorem apart_off (b c1 c2 : BitVec 64) (k n : Nat)
    (h : n ≤ (c1 - c2).toNat ∧ (c1 - c2).toNat + k ≤ 2 ^ 64) : Apart (b + c1) k (b + c2) n := by
  intro i hi
  unfold Off
  have e : b + c1 + BitVec.ofNat 64 i - (b + c2) = (c1 - c2) + BitVec.ofNat 64 i := by
    bv_omega
  rw [e, toNat_add_of _ _ (by omega)]
  omega

/-- What the call reads of the initialised queue. -/
structure Statics (m : Memory) (tp st tb : BitVec 64) : Prop where
  once : m.read32 0x1011020#64 = 2#32
  created : m.read32 0x1011024#64 = 1#32
  key : m.read32 0x1011028#64 = 0#32
  tsd : m.read64 (tp - 88#64) = muslTsdAddr
  tsd0 : m.read64 muslTsdAddr = tb
  tab0 : m.read64 tb = st
  tbne : tb ≠ 0#64
  rOnce : RwN m 0x1011020#64 4
  rCreated : RwN m 0x1011024#64 4
  rKey : RwN m 0x1011028#64 4
  rTsd : RwN m (tp - 88#64) 8
  rTsd0 : RwN m muslTsdAddr 8
  rTab : RwN m tb 8

/-- The stack bytes below `sp` are apart from everything the call reads. -/
structure StackApart (A : BitVec 64 → Prop) (tp tb : BitVec 64) : Prop where
  once : ∀ i, i < 4 → ¬ A (0x1011020#64 + BitVec.ofNat 64 i)
  created : ∀ i, i < 4 → ¬ A (0x1011024#64 + BitVec.ofNat 64 i)
  key : ∀ i, i < 4 → ¬ A (0x1011028#64 + BitVec.ofNat 64 i)
  tsd : ∀ i, i < 8 → ¬ A (tp - 88#64 + BitVec.ofNat 64 i)
  tsd0 : ∀ i, i < 8 → ¬ A (muslTsdAddr + BitVec.ofNat 64 i)
  tab0 : ∀ i, i < 8 → ¬ A (tb + BitVec.ofNat 64 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem getTL {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (sp tp st tb ret : BitVec 64) (v19 v29 : Bool → BitVec 64) (A : BitVec 64 → Prop)
    (hg : Good S) (hra : ∀ b, qcode ((s₀ b).regs.read 30) = false)
    (hpc : ∀ b, (S b).pc = 0x10066c4#64) (hsp : ∀ b, (S b).sp = sp)
    (hal : sp.toNat % 16 = 0) (hsp32 : 32 ≤ sp.toNat)
    (htp : ∀ b, (S b).tpidrEl0 = tp)
    (h0 : ∀ b, ((S b).regs.read 0#5).setWidth 32 = 0#32)
    (h19 : ∀ b, (S b).regs.read 19#5 = v19 b) (h29 : ∀ b, (S b).regs.read 29#5 = v29 b)
    (h30 : ∀ b, (S b).regs.read 30#5 = ret)
    (hst : ∀ b, Statics (S b).mem tp st tb) (hrw : ∀ b, RwN (S b).mem (sp - 32#64) 32)
    (hA : InSet A (sp - 32#64) 32) (hap : StackApart A tp tb)
    (h : ∀ (R : Bool → RegFile) (P : Bool → PState),
      (∀ b, (R b).read 0#5 = st) →
      (∀ b i, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 8#5 → (R b).read i = (S b).regs.read i) →
      Reach k s₀ (fun b => { S b with
        regs := R b, sp := sp, pstate := P b, pc := ret, tpidrEl0 := tp,
        mem := (((S b).mem.write64 (sp - 32#64) (v29 b)).write64 (sp - 24#64) ret).write64
          (sp - 16#64) (v19 b) }) Q) :
    Reach k s₀ S Q := by
  refine Reach.assume fun hsb => ?_
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (s₀ b).regs.read 30 :=
    fun pc hq b => ne_ra (hra b) hq
  have al : ∀ c : BitVec 64, c.toNat % 16 = 0 → ((sp + c) &&& 0xf#64 == 0#64) = true := by
    intro c hc
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_add]
    rw [show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_ofNat]
    omega
  have e32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by bv_omega
  have e24 : sp + 0xffffffffffffffe0#64 + 8#64 = sp - 24#64 := by bv_omega
  have e16 : sp + 0xffffffffffffffe0#64 + 16#64 = sp - 16#64 := by bv_omega
  have rw32 : ∀ b, RwN (S b).mem (sp - 32#64) 8 := fun b i hi => hrw b i (by omega)
  have rw24 : ∀ b, RwN (S b).mem (sp - 24#64) 8 := by
    intro b i hi
    have e : sp - 24#64 + BitVec.ofNat 64 i = sp - 32#64 + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [e]; exact hrw b _ (by omega)
  have rw16 : ∀ b, RwN (S b).mem (sp - 16#64) 8 := by
    intro b i hi
    have e : sp - 16#64 + BitVec.ofNat 64 i = sp - 32#64 + BitVec.ofNat 64 (16 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [e]; exact hrw b _ (by omega)
  -- stp x29, x30, [sp, #-32]!
  refine stepStpPre 0x10066c4#64 22212 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64 sp v29
    (fun _ => ret) rfl rfl (by decide) (by decide) hg hpc (hne _ (by decide)) hsp
    (fun b => ?_) (fun b => by rw [e32]; exact rw32 b) (fun b => by rw [e24]; exact rw24 b)
    h29 h30 ?_ (by bv_omega)
  · show ((S b).sp &&& 0xf#64 == 0#64) = true
    rw [hsp b]
    simpa using al 0#64 rfl
  have e24' : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  simp only [e32, e24']
  have hg1 : Good (fun b => { S b with
      mem := ((S b).mem.write64 (sp - 32#64) (v29 b)).write64 (sp - 24#64) ret,
      sp := sp - 32#64, pc := 0x10066c4#64 + 4#64 }) := by
    refine good_mem hg _ (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
    exact code_write64 _ (code_write64 _ (hg b).1 (rw32 b)) (rwN_write64 _ _ (rw24 b))
  -- str x19, [sp, #16]
  refine stepStr 0x10066c8#64 22216 .X64 (.gpr 19#5) (.Offset .sp 0x10#64) (sp - 16#64) v19
    rfl rfl (by decide) (by decide) hg1 (fun _ => rfl) (hne _ (by decide)) (fun b => ?_)
    (fun b => ?_) (fun b => rwN_write64 _ _ (rwN_write64 _ _ (rw16 b))) h19 ?_
  · show ((sp - 32#64) &&& 0xf#64 == 0#64) = true
    rw [← e32]
    exact al _ rfl
  · show (sp - 32#64 + 0x10#64, (none : Option (Reg × BitVec 64))) = _
    exact Prod.ext (by show sp - 32#64 + 0x10#64 = sp - 16#64; bv_omega) rfl
  have hg2 : Good (fun b => { S b with
      mem := (((S b).mem.write64 (sp - 32#64) (v29 b)).write64 (sp - 24#64) ret).write64
        (sp - 16#64) (v19 b),
      sp := sp - 32#64, pc := 0x10066c8#64 + 4#64 }) := by
    refine good_mem hg1 _ (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
    exact code_write64 _ (hg1 b).1 (rwN_write64 _ _ (rwN_write64 _ _ (rw16 b)))
  dsimp only [Mem.writeSized]
  -- the three stack slots, and reads through them
  have s32 : InSet A (sp - 32#64) 8 := fun i hi => hA i (by omega)
  have s24 : InSet A (sp - 24#64) 8 := by
    intro i hi
    have e : sp - 24#64 + BitVec.ofNat 64 i = sp - 32#64 + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [e]; exact hA _ (by omega)
  have s16 : InSet A (sp - 16#64) 8 := by
    intro i hi
    have e : sp - 16#64 + BitVec.ofNat 64 i = sp - 32#64 + BitVec.ofNat 64 (16 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [e]; exact hA _ (by omega)
  let M : Bool → Memory := fun b =>
    (((S b).mem.write64 (sp - 32#64) (v29 b)).write64 (sp - 24#64) ret).write64 (sp - 16#64) (v19 b)
  have k32 : ∀ b x, (∀ i, i < 4 → ¬ A (x + BitVec.ofNat 64 i)) →
      (M b).read32 x = (S b).mem.read32 x := by
    intro b x hx
    simp only [M]
    rw [read32_write64_apart _ _ _ _ (apart_set s16 hx), read32_write64_apart _ _ _ _ (apart_set s24 hx),
      read32_write64_apart _ _ _ _ (apart_set s32 hx)]
  have k64 : ∀ b x, (∀ i, i < 8 → ¬ A (x + BitVec.ofNat 64 i)) →
      (M b).read64 x = (S b).mem.read64 x := by
    intro b x hx
    simp only [M]
    rw [read64_write64_apart _ _ _ _ (apart_set s16 hx), read64_write64_apart _ _ _ _ (apart_set s24 hx),
      read64_write64_apart _ _ _ _ (apart_set s32 hx)]
  have rM : ∀ b x n, RwN (S b).mem x n → RwN (M b) x n := fun b x n hx =>
    rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ hx))
  -- mov w19, w0
  refine stepA 0x10066cc#64 22220 (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 19#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · have e : ((S b).regs.read 0#5).setWidth 32 = 0#32 := h0 b
    show _ = _
    simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32, e]
  dsimp only [BitVec.reduceAdd]
  -- nop; adr x0, once; nop; adr x1, thread_local_init
  refine stepA 0x10066d0#64 22224 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10066d4#64 22228 (.adr false (.gpr 0#5) 0xa94c#64)
    (fun _ s => { s with regs := s.regs.write 0#5 (s.pc + 0xa94c#64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10066d8#64 22232 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10066dc#64 22236 (.adr false (.gpr 1#5) 0x48#64)
    (fun _ s => { s with regs := s.regs.write 1#5 (s.pc + 0x48#64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- add x29, sp, #0
  refine stepA 0x10066e0#64 22240 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ s => { s with regs := s.regs.write 29#5 s.sp, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg64, evalAddSub,
      AddWithCarry64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
    try bv_omega
  dsimp only [BitVec.reduceAdd]
  -- bl pthread_once
  refine stepA 0x10066e4#64 22244 (.bl 0x7f4c#64)
    (fun _ s => { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + 0x7f4c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- ldr w2, [x0]
  refine stepLdr 0x100e630#64 54832 .W32 .W32 2#5 (.Offset (.gpr 0#5) 0#64) 0x1011020#64
    (fun _ => 2#64) rfl rfl (by decide) (by decide) rfl hg2 (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => rfl) (fun b => rM b _ 4 (hst b).rOnce) (fun b => ?_) ?_
  · show (((M b).read32 0x1011020#64).setWidth 64 |>.setWidth 32).setWidth 64 = 2#64
    rw [k32 b _ hap.once, (hst b).once]
    rfl
  dsimp only [BitVec.reduceAdd]
  -- cmp w2, #2
  refine stepA 0x100e634#64 54836 (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false)
    (fun _ s => { s with pstate := ⟨false, true, true, false⟩, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      evalAddSub, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState,
      RegFile.read, RegFile.write]
    decide
  dsimp only [BitVec.reduceAdd]
  -- b.eq
  refine stepA 0x100e638#64 54840 (.bCond .EQ 8#64) (fun _ s => { s with pc := s.pc + 8#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- dmb ish; mov w0, #0; ret
  refine stepA 0x100e640#64 54848 (.barrier 0xb#4 0x5#3) (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x100e644#64 54852 (.moveWide .W32 .MOVZ (.gpr 0#5) 0#16 0)
    (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x100e648#64 54856 (.ret (.gpr 30#5))
    (fun _ s => { s with pc := 0x10066e8#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
  dsimp only [BitVec.reduceAdd]
  -- cbnz w0 (not taken)
  refine stepA 0x10066e8#64 22248 (.cbz .W32 true (.gpr 0#5) 0x38#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- adrp x8; ldr w8, [x8, #0x24]; cbz w8 (not taken); adrp x8; ldr w0, [x8, #0x28]; bl tss_get
  refine stepA 0x10066ec#64 22252 (.adr true (.gpr 8#5) 0xb000#64)
    (fun _ s => { s with regs := s.regs.write 8#5 0x1011000#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · exact exec_adrp _ 8#5 _ 0x10066ec#64 _ rfl rfl (by decide)
  dsimp only [BitVec.reduceAdd]
  refine stepLdr 0x10066f0#64 22256 .W32 .W32 8#5 (.Offset (.gpr 8#5) 0x24#64) 0x1011024#64
    (fun _ => 1#64) rfl rfl (by decide) (by decide) rfl hg2 (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => rfl) (fun b => rM b _ 4 (hst b).rCreated) (fun b => ?_) ?_
  · show (((M b).read32 0x1011024#64).setWidth 64 |>.setWidth 32).setWidth 64 = 1#64
    rw [k32 b _ hap.created, (hst b).created]
    rfl
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10066f4#64 22260 (.cbz .W32 false (.gpr 8#5) 0x1c#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10066f8#64 22264 (.adr true (.gpr 8#5) 0xb000#64)
    (fun _ s => { s with regs := s.regs.write 8#5 0x1011000#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · exact exec_adrp _ 8#5 _ 0x10066f8#64 _ rfl rfl (by decide)
  dsimp only [BitVec.reduceAdd]
  refine stepLdr 0x10066fc#64 22268 .W32 .W32 0#5 (.Offset (.gpr 8#5) 0x28#64) 0x1011028#64
    (fun _ => 0#64) rfl rfl (by decide) (by decide) rfl hg2 (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => rfl) (fun b => rM b _ 4 (hst b).rKey) (fun b => ?_) ?_
  · show (((M b).read32 0x1011028#64).setWidth 64 |>.setWidth 32).setWidth 64 = 0#64
    rw [k32 b _ hap.key, (hst b).key]
    rfl
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1006700#64 22272 (.bl 0x7548#64)
    (fun _ s => { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + 0x7548#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- mrs x1, TPIDR_EL0
  refine step 0x100dc48#64 52296 (.sysReg true 0x5e82#15 (.gpr 1#5)) [.nonDit [tp]]
    (fun _ s => { s with regs := s.regs.write 1#5 s.tpidrEl0, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) hg2 (fun _ => rfl) (hne _ (by decide))
    (fun b => rfl) (fun b => ?_) (clean_nonDit _) ?_
  · have hd : (S b).dit = true := (hg b).2.2
    simp [instEffects, isDitCovered, instEffectsBase, nonDitDataVals, CpuState.readReg64,
      RegFile.read, RegFile.write, htp b]
  dsimp only [BitVec.reduceAdd]
  simp only [htp]
  -- ldur x1, [x1, #-88]
  refine stepLdr 0x100dc4c#64 52300 .W64 .X64 1#5 (.UnscaledOffset (.gpr 1#5) 0xffffffffffffffa8#64)
    (tp - 88#64) (fun _ => muslTsdAddr) rfl rfl (by decide) (by decide) rfl hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rM b _ 8 (hst b).rTsd)
    (fun b => ?_) ?_
  · exact Prod.ext (by show tp + 0xffffffffffffffa8#64 = tp - 88#64; bv_omega) rfl
  · show (M b).read64 (tp - 88#64) = muslTsdAddr
    rw [k64 b _ hap.tsd, (hst b).tsd]
  dsimp only [BitVec.reduceAdd]
  -- ldr x0, [x1, w0, uxtw #3]
  refine stepLdr 0x100dc50#64 52304 .W64 .X64 0#5 (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTW 3)
    muslTsdAddr (fun _ => tb) rfl rfl (by decide) (by decide) rfl hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => rfl) (fun b => rM b _ 8 (hst b).rTsd0)
    (fun b => ?_) ?_
  · show (M b).read64 muslTsdAddr = tb
    rw [k64 b _ hap.tsd0, (hst b).tsd0]
  dsimp only [BitVec.reduceAdd]
  -- ret
  refine stepA 0x100dc54#64 52308 (.ret (.gpr 30#5))
    (fun _ s => { s with pc := 0x1006704#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
  dsimp only [BitVec.reduceAdd]
  -- cbz x0 (not taken)
  refine stepA 0x1006704#64 22276 (.cbz .W64 false (.gpr 0#5) 0x10#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · have : (tb == 0#64) = false := beq_false_of_ne (hst b).tbne
    simp [execInstPure, CpuState.readReg, CpuState.readReg64, RegFile.read, RegFile.write, this,
      CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  -- ldr x0, [x0, w19, uxtw #3]
  refine stepLdr 0x1006708#64 22280 .W64 .X64 0#5 (.RegOffset (.gpr 0#5) (.gpr 19#5) .UXTW 3)
    tb (fun _ => st) rfl rfl (by decide) (by decide) rfl hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rM b _ 8 (hst b).rTab)
    (fun b => ?_) ?_
  · exact Prod.ext (by show tb + 0#64 = tb; exact BitVec.add_zero _) rfl
  · show (M b).read64 tb = st
    rw [k64 b _ hap.tab0, (hst b).tab0]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x100670c#64 22284 (.b 8#64) (fun _ s => { s with pc := s.pc + 8#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- ldr x19, [sp, #16]
  refine stepLdr 0x1006714#64 22292 .W64 .X64 19#5 (.Offset .sp 0x10#64) (sp - 16#64) v19
    rfl rfl (by decide) (by decide) rfl hg2 (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) (fun b => ?_) (fun b => rM b _ 8 (rw16 b)) (fun b => read64_write64_same _ _ _) ?_
  · show ((sp - 32#64) &&& 0xf#64 == 0#64) = true
    rw [← e32]
    exact al _ rfl
  · exact Prod.ext (by show sp - 32#64 + 0x10#64 = sp - 16#64; bv_omega) rfl
  dsimp only [BitVec.reduceAdd]
  -- ldp x29, x30, [sp], #32
  refine stepLdpPost 0x1006718#64 22296 29#5 30#5 0x20#64 (sp - 32#64) v29 (fun _ => ret)
    rfl rfl (by decide) (by decide) rfl rfl hg2 (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl)
    (fun b => ?_) (fun b => rM b _ 8 (rw32 b))
    (fun b => by
      have e : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
      rw [e]; exact rM b _ 8 (rw24 b))
    (fun b => ?_) (fun b => ?_) ?_
    (fun b => by rw [show sp - 32#64 + 0x20#64 = sp by bv_omega, ← hsp b]; exact hsb b)
  · show ((sp - 32#64) &&& 0xf#64 == 0#64) = true
    rw [← e32]
    exact al _ rfl
  · show (M b).read64 (sp - 32#64) = v29 b
    simp only [M]
    rw [read64_write64_apart _ _ _ _ (by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg (x := sp) (y := 16#64)]
        exact apart_off _ _ _ _ _ (by decide)),
      read64_write64_apart _ _ _ _ (by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg (x := sp) (y := 24#64)]
        exact apart_off _ _ _ _ _ (by decide)),
      read64_write64_same]
  · have e : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
    rw [e]
    show (M b).read64 (sp - 24#64) = ret
    simp only [M]
    rw [read64_write64_apart _ _ _ _ (by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg (x := sp) (y := 16#64)]
        exact apart_off _ _ _ _ _ (by decide)),
      read64_write64_same]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x100671c#64 22300 (.ret (.gpr 30#5))
    (fun _ s => { s with pc := ret })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
  dsimp only [BitVec.reduceAdd]
  have esp : sp - 32#64 + 0x20#64 = sp := by bv_omega
  simp only [esp]
  refine h _ (fun _ => ⟨false, true, true, false⟩) (fun b => ?r0) (fun b i i0 i1 i2 i8 => ?ri)
  case r0 =>
    exact (rfl : _ = st)
  case ri =>
    show _ = (S b).regs.read i
    simp only [rd_write, i0, i1, i2, i8, if_false]
    by_cases a30 : i = 30#5
    · rw [if_pos a30, a30, h30]
    rw [if_neg a30]
    by_cases a29 : i = 29#5
    · rw [if_pos a29, a29, h29]
    rw [if_neg a29]
    by_cases a19 : i = 19#5
    · rw [if_pos a19, a19, h19]
    simp only [if_neg a19, if_neg a29, if_neg a30]

end Q793
end

section
/-!
# q771: what a sequence of writes keeps, and the contract clauses that follow from it
-/

open Arm64 ChachaPolyCt

namespace Q793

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

/-- Two memories that agree at `x` still do after the same write in both. -/
theorem same_w8 {m1 m2 : Memory} {x : BitVec 64} (a : BitVec 64) (v : BitVec 8)
    (h : m1.read8 x = m2.read8 x) : (m1.write8 a v).read8 x = (m2.write8 a v).read8 x := by
  rw [read8_write8, read8_write8, h]

theorem same_w32 {m1 m2 : Memory} {x : BitVec 64} (a : BitVec 64) (v : BitVec 32)
    (h : m1.read8 x = m2.read8 x) : (m1.write32 a v).read8 x = (m2.write32 a v).read8 x := by
  unfold Mem.write32
  exact same_w8 _ _ (same_w8 _ _ (same_w8 _ _ (same_w8 _ _ h)))

theorem same_w64 {m1 m2 : Memory} {x : BitVec 64} (a : BitVec 64) (v : BitVec 64)
    (h : m1.read8 x = m2.read8 x) : (m1.write64 a v).read8 x = (m2.write64 a v).read8 x := by
  unfold Mem.write64
  exact same_w8 _ _ (same_w8 _ _ (same_w8 _ _ (same_w8 _ _ (same_w8 _ _ (same_w8 _ _
    (same_w8 _ _ (same_w8 _ _ h)))))))

/-- The image stays loaded: only writable bytes outside the GOT change. -/
theorem imageLoaded_wrote {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InGot x)
    (hf : ∀ r ∈ scriptImg.segments, r.perm.frozen = true → ∀ i, i < r.bytes.length →
      ¬ A (r.start + BitVec.ofNat 64 i)) : ImageLoaded s' := by
  have mr : ∀ x, s.mem.metaReadable x = true → s'.mem.metaReadable x = true := by
    intro x hx
    have hp := w.perm x
    have hv := w.vm x
    unfold Mem.metaReadable at hx ⊢
    unfold Mem.perm at hp
    unfold Mem.vmMeta at hv
    rcases h1 : s.mem.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
      rcases h2 : s'.mem.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
      rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
    simp only [] at hx
    rw [hv]; exact hx
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    exact ⟨(w.perm _).trans a, mr _ b, (w.rd _ (hf r hr hfr i hi)).trans c⟩
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, mr _ b, (w.rd _ fun ha => hA _ ha ?_).trans c⟩
    have hi' : i < 0x68 := hi
    unfold InGot
    rw [toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩

/-- Round 6: `EnvOk` passes along `EnvKept` (`vmlock` is `FrozenStatic`). -/
theorem envOk_of_kept {s u : State} (h : EnvOk s) (k : EnvKept s u) : EnvOk u := by
  refine ⟨k.1.trans h.1, fun a ha => isRw_congr (k.2.1 a ?_) (h.2.1 a ha), fun a ha => ?_⟩
  · simp only [InWritableImage, InImage, InRange, BitVec.toNat_ofNat] at *; omega
  · rw [k.2.2 a (Or.inr (Or.inr (Or.inl ha)))]; exact h.2.2 a ha

theorem vmlock_image {a : BitVec 64} (h : InVmlock a) : InImage a := by
  simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at h ⊢; omega

end Q793
end

section
/-!
# q771 (OPENSSL_free): lockstep execution as a *prefix* of the two runs

`Q793.Reach` ends at a stop state, with one trace for both runs. Before a tail call the two runs
only share a prefix, so here `Reach` is the same lockstep execution without the end condition.
The step lemmas are those of `Exec.lean`, over this `Reach`.
-/

open Arm64 ChachaPolyCt

namespace Q793.Ossl

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only and control-flow instructions -/

end Q793.Ossl
end

section
/-!
# q771 (OPENSSL_free): zero writes, the wiped range, and the store steps
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Ossl

/-! ## Writing zeros -/

/-! ## The wiped range -/

/-! ## States of the two runs -/

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
variable {R : Bool → RegFile} {V : Bool → VRegFile} {P : Bool → PState} {M : Bool → Memory}

/-! ## Register steps -/

/-! ## Zero stores -/

end Q793.Ossl
end

section
/-!
# q771 (OPENSSL_free): the instructions of musl `memset` over `St`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Ossl

variable {S : Bool → State} {R : Bool → RegFile} {V : Bool → VRegFile} {P : Bool → PState}
variable {M : Bool → Memory} {b : Bool} {pc : BitVec 64}

/-! ## The stores -/

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}
variable {p : BitVec 64} {N o' : Nat} {C D : Nat → Prop} {M0 : Bool → Memory}

end Q793.Ossl
end

section
/-!
# q771 (OPENSSL_free): address arithmetic and the two loops of musl `memset`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Ossl

/-! ## Addresses -/

/-! ## Registers -/

variable {S : Bool → State} {R : Bool → RegFile} {V : Bool → VRegFile} {P : Bool → PState}
variable {M : Bool → Memory} {b : Bool} {pc : BitVec 64}
variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## The `dc zva` loop -/

/-! ## The `stp` loop -/

end Q793.Ossl
end

section
/-!
# q771 (OPENSSL_free): musl `memset(p, 0, N)` with `8 ≤ N`, in lockstep
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Ossl

variable {S : Bool → State} {R : Bool → RegFile} {V : Bool → VRegFile} {P : Bool → PState}
variable {M : Bool → Memory} {b : Bool} {pc : BitVec 64}
variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

end Q793.Ossl
end

section
/-!
# q782: a call's own frame never meets musl's `libc` structure

`HeapCallPost` (session 12) keeps the bytes of `libc` (`[0x1010f78, 0x1010fe0)`). A call writes its
own frame, within 128 bytes below its entry `sp`. Its stack window `[lo, sp)` has at least 8192
bytes and no `Reserved` byte, in particular no byte of the GOT (`[0x100fe10, 0x100fe78)`, 4.3 KiB
below `libc`). A frame byte on `libc` would put `sp` within 128 bytes above `libc`, and the window
would then contain the GOT byte 0x100fe10.
-/

open Arm64 ChachaPolyCt

namespace Q793

end Q793
end

section
/-!
# q793: layout facts for the `OPENSSL_malloc`/`OPENSSL_free` port (session-13 bundles)

The GOT, the frozen segments, `FrozenStatic`, `HeapStatic` and `errno` lie in the image; a write
set off the image keeps `EnvKept`.
-/

open Arm64 ChachaPolyCt

namespace Q793.Ossl

theorem got_image {a : BitVec 64} (h : InGot a) : InImage a := by
  simp only [InGot, InImage, InRange, gotAddr, gotLen, BitVec.toNat_ofNat] at *; omega

theorem frozenStatic_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InVmlock, vmlockAddr, InThreadDesc, InErrno, InRange, InImage, gotAddr, gotLen,
    libcAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

theorem heapStatic_image' {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InRange, InImage, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem errno_image' {a : BitVec 64} (h : InErrno a) : InImage a := by
  simp only [InErrno, InRange, InImage, errnoAddr, BitVec.toNat_ofNat] at *; omega

theorem envKept_trans' {s₀ s₁ s₂ : State} (h₁ : EnvKept s₀ s₁) (h₂ : EnvKept s₁ s₂) :
    EnvKept s₀ s₂ :=
  ⟨by rw [h₂.1, h₁.1], fun a ha => ⟨by rw [(h₂.2.1 a ha).1, (h₁.2.1 a ha).1],
    by rw [(h₂.2.1 a ha).2, (h₁.2.1 a ha).2]⟩, fun a ha => by rw [h₂.2.2 a ha, h₁.2.2 a ha]⟩

/-- Writes off the image, with the thread pointer kept, keep the shared environment. -/
theorem envKept_of_wrote {A : BitVec 64 → Prop} {s s' : State} (w : Wrote A s.mem s'.mem)
    (hA : ∀ x, A x → ¬ InImage x) (htp : s'.tpidrEl0 = s.tpidrEl0) : EnvKept s s' :=
  ⟨htp, fun a _ => ⟨w.perm a, w.vm a⟩,
    fun a ha => w.rd a (fun h => hA a h (frozenStatic_image ha))⟩

end Q793.Ossl
end

section
/-!
# q771: `OPENSSL_free` — the `free_null` and `free` fields of `OsslOk` from `HeapOk_v2`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Ossl

theorem runTo_of_reaches {prog : Program} {stop : State → Prop} {s : State} {tr : List Effect}
    (h : StepReachesTrace prog (fun s _ => stop s) s tr) :
    ∃ t a, RunTo prog stop s t a := by
  induction h with
  | here h => exact ⟨_, _, .here h⟩
  | @step s _ _ hp _ ih =>
    by_cases c : stop s
    · exact ⟨_, _, .here c⟩
    obtain ⟨s', hs⟩ := hp
    obtain ⟨t, a, r⟩ := ih s' hs
    exact ⟨t, _, .step c hs r⟩

theorem lowEq_mono {S T : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂) (m : Secrets.Sub S T) :
    LowEq T s₁ s₂ := by
  obtain ⟨a, b, c, d, e, f, g, rest⟩ := h
  exact ⟨fun i hi => a i (fun x => hi (m.1 i x)), fun i hi => b i (fun x => hi (m.2.1 i x)),
    fun i hi => c i (fun x => hi (m.2.2.1 i x)), fun hi => d (fun x => hi (m.2.2.2.1 x)), e, f,
    fun x hx => g x (fun y => hx (m.2.2.2.2 x y)), rest⟩

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

variable {k : State → State} {Q : (Bool → State) → Prop}

/-! ## `OPENSSL_free(NULL)` -/

end Q793.Ossl
end

section
/-!
# q793: layout facts of the error queue's statics on the session-13 bundles

`ErrStatic` is now a fixed set of `.bss` bytes (the thread pointer is `tpAddr` at every call entry):
it lies in the image's writable segment, so it is read-write at every call entry (`EnvOk`), and it
is apart from the stack window and from every block (both off the image).
-/

open Arm64 ChachaPolyCt

namespace Q793

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

theorem errStatic_writable {a : BitVec 64} (h : ErrStatic a) : InWritableImage a := by
  simp only [ErrStatic, InRange, InWritableImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

theorem errStatic_rw {s : State} (he : EnvOk s) {a : BitVec 64} (h : ErrStatic a) : IsRw s.mem a :=
  he.2.1 a (errStatic_writable h)

theorem frozenStatic_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InVmlock, vmlockAddr, InThreadDesc, InErrno, InRange, InImage, gotAddr, gotLen,
    libcAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

theorem got_image {a : BitVec 64} (h : InGot a) : InImage a := by
  simp only [InGot, InImage, InRange, gotAddr, gotLen, BitVec.toNat_ofNat] at *; omega

theorem tsd_tp : tpAddr - 88#64 = tdTsdAddr := by decide

/-- The 4-byte words of BoringSSL's thread-local statics. -/
theorem es_bss (x : BitVec 64) (h1 : 0x1011020 ≤ x.toNat) (h2 : x.toNat + 4 ≤ 0x1011080) :
    ∀ i, i < 4 → ErrStatic (x + BitVec.ofNat 64 i) := by
  intro i hi
  refine Or.inl ?_
  unfold InRange bsslThreadLocalAddr
  rw [toNat_add_of x i (by omega), BitVec.toNat_ofNat]
  omega

theorem es_musl : ∀ i, i < 8 → ErrStatic (muslTsdAddr + BitVec.ofNat 64 i) := fun i hi =>
  Or.inr (Or.inl (inRange_add muslTsdAddr 0x840 i (by decide) (by omega)))

theorem es_tsd : ∀ i, i < 8 → ErrStatic (tdTsdAddr + BitVec.ofNat 64 i) := fun i hi =>
  Or.inr (Or.inr (Or.inl (inRange_add tdTsdAddr 8 i (by decide) hi)))

/-- The 128 bytes below `sp` are in a window of at least 128 bytes below it. -/
theorem fr_sub {lo sp : BitVec 64} (h : lo.toNat + 128 ≤ sp.toNat) {a : BitVec 64}
    (ha : stackBelow (sp - 128#64) sp a) : stackBelow lo sp a := by
  unfold stackBelow at *
  rw [BitVec.toNat_sub] at ha
  simp only [BitVec.toNat_ofNat] at ha
  omega

theorem fr_lo (sp : BitVec 64) (h : 128 ≤ sp.toNat) :
    (sp - 128#64).toNat + 128 ≤ sp.toNat := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem errStackApart_mono {A B : BitVec 64 → Prop} {tp tb : BitVec 64} (h : StackApart B tp tb)
    (s : ∀ x, A x → B x) : StackApart A tp tb :=
  ⟨fun i hi ha => h.once i hi (s _ ha), fun i hi ha => h.created i hi (s _ ha),
    fun i hi ha => h.key i hi (s _ ha), fun i hi ha => h.tsd i hi (s _ ha),
    fun i hi ha => h.tsd0 i hi (s _ ha), fun i hi ha => h.tab0 i hi (s _ ha)⟩

/-- A run that keeps the thread pointer and every permission and VM metadata, and writes only bytes
off the image, keeps the shared environment. -/
theorem envKept_of_wrote {A : BitVec 64 → Prop} {s s' : State} (w : Wrote A s.mem s'.mem)
    (hA : ∀ a, A a → ¬ InImage a) (htp : s'.tpidrEl0 = s.tpidrEl0) : EnvKept s s' :=
  ⟨htp, fun a _ => ⟨w.perm a, w.vm a⟩,
    fun a ha => w.rd a (fun h => hA a h (frozenStatic_image ha))⟩

end Q793
end

section
/-!
# q793: the error-queue representation `EInv`, with the `init`, `frame` and `bound` fields

Session-13 bundles: `ErrStatic` is fixed `.bss` bytes, read-write at every call entry by `EnvOk`;
`EInv` no longer mentions the thread pointer, `others` or permissions of the statics.
-/

open Arm64 ChachaPolyCt

namespace Q793

/-- Byte offset of entry `j` of the ring in `ERR_STATE`. -/
def slot (st : BitVec 64) (j : Nat) : BitVec 64 := st + BitVec.ofNat 64 (24 * j)

/-- The codes held by the ring `(top, bot)` of the `ERR_STATE` block at `st`, oldest first. -/
def ringQ (m : Memory) (st : BitVec 64) (top bot : Nat) : List (BitVec 32) :=
  (List.range ((top + 16 - bot) % 16)).map fun i => m.read32 (slot st ((bot + 1 + i) % 16) + 16#64)

/-- A block the queue owns: mapped read-write, outside the other code's memory and the image. -/
def Owned (env : HeapEnv) (m : Memory) (p : BitVec 64) (n : Nat) : Prop :=
  p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + n ≤ 2 ^ 48 ∧
  ∀ a, InRange p n a → IsRw m a ∧ ¬ env.others a ∧ ¬ InImage a

/-- The state after the queue's first use: `st` the `ERR_STATE` block, `tb` the pointer table. -/
structure Ready (env : HeapEnv) (s : State) (st : BitVec 64) (tb : BitVec 64) (top : Nat)
    (bot : Nat) : Prop where
  once : s.mem.read32 0x1011020#64 = 2#32
  created : s.mem.read32 0x1011024#64 = 1#32
  key : s.mem.read32 0x1011028#64 = 0#32
  tsd : s.mem.read64 tdTsdAddr = muslTsdAddr
  tsd0 : s.mem.read64 muslTsdAddr = tb
  tab0 : s.mem.read64 tb = st
  stOwn : Owned env s.mem st 400
  tbOwn : Owned env s.mem tb 40
  apart : ∀ a, InRange st 400 a → ¬ InRange tb 40 a
  topLt : top < 16
  botLt : bot < 16
  topW : s.mem.read32 (st + 0x180#64) = BitVec.ofNat 32 top
  botW : s.mem.read32 (st + 0x184#64) = BitVec.ofNat 32 bot
  data : ∀ j, j < 16 → s.mem.read64 (slot st j + 8#64) = 0#64
  toFree : s.mem.read64 (st + 0x188#64) = 0#64

/-- The queue's statics before the first use: zero except `tsd`, which is null or
`__pthread_tsd_main` (the two last clauses of `ErrInit`). -/
def ErrZero (s : State) : Prop :=
  (∀ a, ErrStatic a → ¬ InRange tdTsdAddr 8 a → s.mem.read8 a = 0#8) ∧
  (readLe s.mem tdTsdAddr 8 = 0 ∨ readLe s.mem tdTsdAddr 8 = muslTsdAddr.toNat)

/-- The representation. -/
def EInv (env : HeapEnv) (O : Live) (Q : List (BitVec 32)) (s : State) : Prop :=
  (O = [] ∧ Q = [] ∧ ErrZero s) ∨
    ∃ st tb top bot, O = [(st, 400), (tb, 40)] ∧ Ready env s st tb top bot ∧
      Q = ringQ s.mem st top bot

theorem einv_init (env : HeapEnv) (s : State) (h : ErrInit s) : EInv env [] [] s :=
  Or.inl ⟨rfl, rfl, h.2⟩

/-! ## `frame` and `bound` -/

theorem ringQ_congr {m m' : Memory} {st : BitVec 64} {top bot : Nat}
    (h : ∀ a, InRange st 400 a → m'.read8 a = m.read8 a) (hst : st.toNat + 400 < 2 ^ 64) :
    ringQ m' st top bot = ringQ m st top bot := by
  unfold ringQ slot
  refine List.map_congr_left fun i _ => ?_
  refine read32_congr h _ ?_
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc st,
    ← BitVec.ofNat_add]
  exact sub_range st 400 _ 4 hst (by omega)

theorem readLe_congr {m m' : Memory} {P : BitVec 64 → Prop}
    (hb : ∀ a, P a → m'.read8 a = m.read8 a) :
    ∀ n (x : BitVec 64), (∀ i, i < n → P (x + BitVec.ofNat 64 i)) →
      readLe m' x n = readLe m x n := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x hx
    unfold readLe
    rw [hb x (by simpa using hx 0 (by omega)), ih (x + 1#64)]
    intro i hi
    have := hx (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

/-- Bytes of the statics kept: `ErrZero` kept. -/
theorem errZero_congr {s s' : State} (hb : ∀ a, ErrStatic a → s'.mem.read8 a = s.mem.read8 a)
    (hi : ErrZero s) : ErrZero s' := by
  obtain ⟨hz, htsd⟩ := hi
  refine ⟨fun a h hn => by rw [hb a h]; exact hz a h hn, ?_⟩
  rw [readLe_congr hb 8 _ es_tsd]
  exact htsd

theorem einv_frame (env : HeapEnv) (O : Live) (Q : List (BitVec 32))
    (s s' : State) (h : EInv env O Q s) (hf : ErrFrame O s s') : EInv env O Q s' := by
  obtain ⟨hpb, -⟩ := hf
  have hp : ∀ a, (ErrStatic a ∨ InLive O a) → s'.mem.perm a = s.mem.perm a ∧
      s'.mem.vmMeta a = s.mem.vmMeta a := fun a h => ⟨(hpb a h).1, (hpb a h).2.1⟩
  have hb : ∀ a, (ErrStatic a ∨ InLive O a) → s'.mem.read8 a = s.mem.read8 a :=
    fun a h => (hpb a h).2.2
  have hst : ∀ a, ErrStatic a → s'.mem.read8 a = s.mem.read8 a := fun a h => hb a (Or.inl h)
  rcases h with ⟨hO, hQ, hi⟩ | ⟨st, tb, top, bot, hO, hr, hQ⟩
  · exact Or.inl ⟨hO, hQ, errZero_congr hst hi⟩
  have hsb : ∀ a, InRange st 400 a → s'.mem.read8 a = s.mem.read8 a := by
    intro a h
    exact hb a (Or.inr ⟨(st, 400), by rw [hO]; simp, h⟩)
  have htbb : ∀ a, InRange tb 40 a → s'.mem.read8 a = s.mem.read8 a := by
    intro a h
    exact hb a (Or.inr ⟨(tb, 40), by rw [hO]; simp, h⟩)
  have hst64 : st.toNat + 400 < 2 ^ 64 := by have := hr.stOwn.2.2.1; omega
  have htb64 : tb.toNat + 40 < 2 ^ 64 := by have := hr.tbOwn.2.2.1; omega
  have own : ∀ p n, (p, n) ∈ O → Owned env s.mem p n → Owned env s'.mem p n := fun p n hm h =>
    ⟨h.1, h.2.1, h.2.2.1, fun a ha => ⟨isRw_congr (hp a (Or.inr ⟨(p, n), hm, ha⟩))
      (h.2.2.2 a ha).1, (h.2.2.2 a ha).2⟩⟩
  refine Or.inr ⟨st, tb, top, bot, hO, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, own _ _ (by rw [hO]; simp) hr.stOwn,
      own _ _ (by rw [hO]; simp) hr.tbOwn, hr.apart, hr.topLt,
      hr.botLt, ?_, ?_, ?_, ?_⟩
    · rw [read32_congr hst _ (es_bss 0x1011020#64 (by decide) (by decide))]; exact hr.once
    · rw [read32_congr hst _ (es_bss 0x1011024#64 (by decide) (by decide))]; exact hr.created
    · rw [read32_congr hst _ (es_bss 0x1011028#64 (by decide) (by decide))]; exact hr.key
    · rw [read64_congr hst _ es_tsd]; exact hr.tsd
    · rw [read64_congr hst _ es_musl]; exact hr.tsd0
    · rw [read64_congr htbb tb]
      · exact hr.tab0
      · intro i hi; exact inRange_add tb 40 i htb64 (by omega)
    · rw [read32_congr hsb (st + BitVec.ofNat 64 0x180) (sub_range st 400 0x180 4 hst64 (by omega))]
      exact hr.topW
    · rw [read32_congr hsb (st + BitVec.ofNat 64 0x184) (sub_range st 400 0x184 4 hst64 (by omega))]
      exact hr.botW
    · intro j hj
      rw [read64_congr hsb]
      · exact hr.data j hj
      · unfold slot
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc st,
          ← BitVec.ofNat_add]
        exact sub_range st 400 _ 8 hst64 (by omega)
    · rw [read64_congr hsb (st + BitVec.ofNat 64 0x188) (sub_range st 400 0x188 8 hst64 (by omega))]
      exact hr.toFree
  · rw [ringQ_congr hsb hst64]; exact hQ

theorem einv_bound (env : HeapEnv) (O : Live) (Q : List (BitVec 32)) (s : State)
    (h : EInv env O Q s) : Q.length ≤ 15 ∧ O.length ≤ 2 := by
  rcases h with ⟨hO, hQ, -⟩ | ⟨st, tb, top, bot, hO, hr, hQ⟩
  · subst hO; subst hQ; simp
  · subst hO
    refine ⟨?_, by simp⟩
    rw [hQ]
    unfold ringQ
    rw [List.length_map, List.length_range]
    omega

end Q793
end

section
/-!
# q771: `ERR_get_error` after the first use (`p.O ≠ []`)

The whole conclusion of `ErrOk.get`'s `CtCallOut`, for entry states whose queue already owns its
blocks. No call into the allocator is used (`free(NULL)` is executed), only `HeapOk_v2.frame`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793

/-- 32-bit loads and the ring-index arithmetic, over all 16 indices. -/
theorem idx_next : ∀ bot, bot < 16 →
    (((((AddWithCarry32 ((((BitVec.ofNat 32 bot).setWidth 64).setWidth 32)) 1#32 false).1.setWidth 64).setWidth 32
      &&& 0xf#32).setWidth 64) = BitVec.ofNat 64 ((bot + 1) % 16)) := by decide

theorem cmp_z : ∀ bot, bot < 16 → ∀ top, top < 16 →
    (AddWithCarry32 (BitVec.ofNat 32 bot) (~~~(BitVec.ofNat 32 top)) true).2.z = decide (bot = top) := by
  decide

theorem head_tail_ring (m m' : Memory) (st : BitVec 64) (top bot : Nat) (ht : top < 16)
    (hb : bot < 16) (hne : bot ≠ top)
    (h : ∀ j, j < 16 → j ≠ (bot + 1) % 16 →
      m'.read32 (slot st j + 16#64) = m.read32 (slot st j + 16#64)) :
    (ringQ m st top bot).head? = some (m.read32 (slot st ((bot + 1) % 16) + 16#64)) ∧
    ringQ m' st top ((bot + 1) % 16) = (ringQ m st top bot).tail := by
  have e : (top + 16 - bot) % 16 = (top + 16 - (bot + 1) % 16) % 16 + 1 := by omega
  unfold ringQ
  rw [e, List.range_succ_eq_map, List.map_cons, List.head?_cons, List.tail_cons, List.map_map]
  refine ⟨rfl, List.map_congr_left fun i hi => ?_⟩
  rw [List.mem_range] at hi
  have e' : (bot + 1 + (i + 1)) % 16 = ((bot + 1) % 16 + 1 + i) % 16 := by omega
  show m'.read32 _ = m.read32 (slot st ((bot + 1 + (i + 1)) % 16) + 16#64)
  rw [e']
  exact h _ (by omega) (by omega)

theorem ring_empty (m : Memory) (st : BitVec 64) (top : Nat) (ht : top < 16) :
    ringQ m st top top = [] := by
  have e : (top + 16 - top) % 16 = 0 := by omega
  unfold ringQ
  rw [e]; rfl

/-- The bytes of the stack below `sp`. -/
theorem inSet_stack (lo sp x : BitVec 64) (c n : Nat) (e : x = sp - BitVec.ofNat 64 c)
    (hn : n ≤ c) (hc : c ≤ 128) (hlo : lo.toNat + 128 ≤ sp.toNat) :
    InSet (stackBelow lo sp) x n := by
  intro i hi
  subst e
  have h1 : (sp - BitVec.ofNat 64 c).toNat = sp.toNat - c := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := sp.isLt
    omega
  unfold stackBelow
  rw [toNat_add_of _ _ (by have := sp.isLt; omega), h1]
  omega

theorem read64_wrote {A : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m') {x : BitVec 64}
    (h : ∀ i, i < 8 → ¬ A (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x :=
  read64_congr (P := fun y => ¬ A y) w.rd x h

theorem read32_wrote {A : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m') {x : BitVec 64}
    (h : ∀ i, i < 4 → ¬ A (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x :=
  read32_congr (P := fun y => ¬ A y) w.rd x h

/-- The stack frames of `ERR_get_error` and of `CRYPTO_get_thread_local` below it. -/
def getFrame (m : Memory) (spa x29 ra x22 x21 x20 x19 v29 v19 : BitVec 64) : Memory :=
  ((((((((m.write64 spa x29).write64 (spa + 8#64) ra).write64 (spa + 16#64) x22).write64
    (spa + 16#64 + 8#64) x21).write64 (spa + 32#64) x20).write64 (spa + 32#64 + 8#64) x19).write64
    (spa - 32#64) v29).write64 (spa - 24#64) 0x1004d4c#64).write64 (spa - 16#64) v19

/-- A slot at a constant offset from `b`, read over a write at another. -/
theorem rd_off (m : Memory) (b c1 c2 v : BitVec 64)
    (h : 8 ≤ (c1 - c2).toNat ∧ (c1 - c2).toNat + 8 ≤ 2 ^ 64) :
    (m.write64 (b + c2) v).read64 (b + c1) = m.read64 (b + c1) :=
  read64_write64_apart _ _ _ _ (apart_off b c1 c2 8 8 h)

theorem getFrame_reads (m : Memory) (spa x29 ra x22 x21 x20 x19 v29 v19 : BitVec 64) :
    let M := getFrame m spa x29 ra x22 x21 x20 x19 v29 v19
    M.read64 (spa + 0#64) = x29 ∧ M.read64 (spa + 8#64) = ra ∧ M.read64 (spa + 16#64) = x22 ∧
    M.read64 (spa + 24#64) = x21 ∧ M.read64 (spa + 32#64) = x20 ∧ M.read64 (spa + 40#64) = x19 := by
  have e1 : spa - 32#64 = spa + (-32#64) := BitVec.sub_eq_add_neg _ _
  have e2 : spa - 24#64 = spa + (-24#64) := BitVec.sub_eq_add_neg _ _
  have e3 : spa - 16#64 = spa + (-16#64) := BitVec.sub_eq_add_neg _ _
  have e4 : spa + 16#64 + 8#64 = spa + 24#64 := by bv_omega
  have e5 : spa + 32#64 + 8#64 = spa + 40#64 := by bv_omega
  have e0 : spa = spa + 0#64 := (BitVec.add_zero spa).symm
  unfold getFrame
  rw [e1, e2, e3, e4, e5]
  generalize hb : spa = b at e0 ⊢
  intro M
  have hM : M = ((((((((m.write64 (b + 0#64) x29).write64 (b + 8#64) ra).write64 (b + 16#64)
      x22).write64 (b + 24#64) x21).write64 (b + 32#64) x20).write64 (b + 40#64) x19).write64
      (b + -32#64) v29).write64 (b + -24#64) 0x1004d4c#64).write64 (b + -16#64) v19 := by
    simp only [M, BitVec.add_zero]
  rw [hM]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [rd_off, read64_write64_same]

theorem getFrame_wrote {A : BitVec 64 → Prop} {m : Memory} {spa x29 ra x22 x21 x20 x19 v29 v19 : BitVec 64}
    (h1 : InSet A spa 48) (h2 : InSet A (spa - 32#64) 32)
    (r1 : RwN m spa 48) (r2 : RwN m (spa - 32#64) 32) :
    Wrote A m (getFrame m spa x29 ra x22 x21 x20 x19 v29 v19) := by
  have sub : ∀ (x : BitVec 64) (o n : Nat) (c : BitVec 64), c = x + BitVec.ofNat 64 o →
      o + 8 ≤ n → InSet A x n → RwN m x n → InSet A c 8 ∧ RwN m c 8 := by
    intro x o n c e h hA hr
    subst e
    exact ⟨fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA _ (by omega),
      fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hr _ (by omega)⟩
  have st : ∀ (m' : Memory) (c v : BitVec 64), Wrote A m m' → InSet A c 8 ∧ RwN m c 8 →
      Wrote A m (m'.write64 c v) := fun m' c v w h => w.trans (Wrote.w64 v h.1 (w.rwN h.2))
  have z : spa = spa + BitVec.ofNat 64 0 := (BitVec.add_zero spa).symm
  have z2 : spa - 32#64 = spa - 32#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  unfold getFrame
  refine st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _
    (st _ _ _ (Wrote.refl A m) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact sub spa 0 48 _ z (by omega) h1 r1
  · exact sub spa 8 48 _ rfl (by omega) h1 r1
  · exact sub spa 16 48 _ rfl (by omega) h1 r1
  · exact sub spa 24 48 _ (by bv_omega) (by omega) h1 r1
  · exact sub spa 32 48 _ rfl (by omega) h1 r1
  · exact sub spa 40 48 _ (by bv_omega) (by omega) h1 r1
  · exact sub (spa - 32#64) 0 32 _ z2 (by omega) h2 r2
  · exact sub (spa - 32#64) 8 32 _ (by bv_omega) (by omega) h2 r2
  · exact sub (spa - 32#64) 16 32 _ (by bv_omega) (by omega) h2 r2

end Q793
end

section
open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793

/-- What the run of `ERR_get_error` establishes about each of its two final states `T b`:
`W` is the writes to the `ERR_STATE` block (none when the queue is empty), `c` the code returned. -/
structure GetEnd (S : Bool → State) (A : BitVec 64 → Prop) (st : BitVec 64) (ret c : BitVec 64)
    (W : Memory → Memory) (T : Bool → State) : Prop where
  pc : ∀ b, (T b).pc = ret
  sp : ∀ b, (T b).sp = (S b).sp
  x0 : ∀ b, (T b).regs.read 0#5 = c
  keep : ∀ b (i : BitVec 5), i ≠ 0#5 → 18 < i.toNat → (T b).regs.read i = (S b).regs.read i
  mem : ∀ b, ∃ M4, Wrote A (S b).mem M4 ∧ (T b).mem = W M4
  rest : ∀ b, (T b).vregs = (S b).vregs ∧ (T b).status = (S b).status ∧
    (T b).tpidrEl0 = (S b).tpidrEl0 ∧ (T b).fpsr = (S b).fpsr ∧ (T b).dit = (S b).dit ∧
    (T b).exclFails = (S b).exclFails ∧ (T b).os = (S b).os

/-- The block writes of a non-empty `ERR_get_error`: zero entry `j`, store the new `bottom`. -/
def getW (st : BitVec 64) (j : Nat) (m : Memory) : Memory :=
  (((m.write64 (slot st j) 0#64).write64 (slot st j + 8#64) 0#64).write64 (slot st j + 16#64)
    0#64).write32 (st + 0x184#64) (BitVec.ofNat 32 j)

attribute [local irreducible] Mem.write64 Mem.write32 Mem.read64 Mem.read32 getFrame in
set_option maxHeartbeats 1000000 in
theorem get_exec {k : State → State} (S : Bool → State) (sp tp st tb lo : BitVec 64)
    (top bot : Nat) (code : BitVec 32)
    (hg : Good S) (hpc : ∀ b, (S b).pc = 0x1004d34#64) (hsp : ∀ b, (S b).sp = sp)
    (hal : sp.toNat % 16 = 0) (hlo : lo.toNat + 128 ≤ sp.toNat)
    (htp : ∀ b, (S b).tpidrEl0 = tp) (hra : ∀ b, (S b).regs.read 30#5 = 0x1002618#64)
    (hst : ∀ b, Statics (S b).mem tp st tb)
    (hstk : ∀ b a, stackBelow lo sp a → IsRw (S b).mem a)
    (hap : StackApart (stackBelow lo sp) tp tb) (hstne : st ≠ 0#64)
    (hbl : ∀ a, InRange st 400 a → ¬ stackBelow lo sp a)
    (hblrw : ∀ b a, InRange st 400 a → IsRw (S b).mem a) (hst64 : st.toNat + 400 < 2 ^ 64)
    (htop : top < 16) (hbot : bot < 16)
    (htopW : ∀ b, (S b).mem.read32 (st + 0x180#64) = BitVec.ofNat 32 top)
    (hbotW : ∀ b, (S b).mem.read32 (st + 0x184#64) = BitVec.ofNat 32 bot)
    (hdata : ∀ b, (S b).mem.read64 (slot st ((bot + 1) % 16) + 8#64) = 0#64)
    (hcode : bot ≠ top → ∀ b, (S b).mem.read32 (slot st ((bot + 1) % 16) + 16#64) = code)
    (Q : (Bool → State) → Prop)
    (hQ : ∀ T, (bot = top → GetEnd S (stackBelow lo sp) st 0x1002618#64 0#64 id T → Q T) ∧
      (bot ≠ top → GetEnd S (stackBelow lo sp) st 0x1002618#64 (code.setWidth 64)
        (getW st ((bot + 1) % 16)) T → Q T)) :
    Reach k S S Q := by
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (S b).regs.read 30 := by
    intro pc hq b
    exact ne_ra (by show qcode ((S b).regs.read 30#5) = false; rw [hra b]; decide) hq
  have al : ∀ c : BitVec 64, c.toNat % 16 = 0 → ((sp + c) &&& 0xf#64 == 0#64) = true := by
    intro c hc
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_add,
      show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_ofNat]
    omega
  obtain ⟨spa, hspa⟩ : ∃ spa, spa = sp - 48#64 := ⟨_, rfl⟩
  have espa : sp + 0xffffffffffffffd0#64 = spa := by rw [hspa]; bv_omega
  have alspa : (spa &&& 0xf#64 == 0#64) = true := by rw [← espa]; exact al _ rfl
  have hA48 : InSet (stackBelow lo sp) spa 48 :=
    inSet_stack lo sp _ 48 48 hspa (by omega) (by omega) hlo
  have hA32 : InSet (stackBelow lo sp) (spa - 32#64) 32 :=
    inSet_stack lo sp _ 80 32 (by rw [hspa]; bv_omega) (by omega) (by omega) hlo
  have r48 : ∀ b, RwN (S b).mem spa 48 := fun b i hi => hstk b _ (hA48 i hi)
  have r32 : ∀ b, RwN (S b).mem (spa - 32#64) 32 := fun b i hi => hstk b _ (hA32 i hi)
  have sl : ∀ (b : Bool) (c : Nat), c + 8 ≤ 48 → RwN (S b).mem (spa + BitVec.ofNat 64 c) 8 :=
    fun b c hc i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact r48 b _ (by omega)
  have sl0 : ∀ b, RwN (S b).mem spa 8 := fun b i hi => r48 b i (by omega)
  have sl8 : ∀ b, RwN (S b).mem (spa + 8#64) 8 := fun b => sl b 8 (by omega)
  have sl16 : ∀ b, RwN (S b).mem (spa + 16#64) 8 := fun b => sl b 16 (by omega)
  have sl24 : ∀ b, RwN (S b).mem (spa + 16#64 + 8#64) 8 := fun b => by
    rw [show spa + 16#64 + 8#64 = spa + 24#64 by bv_omega]; exact sl b 24 (by omega)
  have sl32 : ∀ b, RwN (S b).mem (spa + 32#64) 8 := fun b => sl b 32 (by omega)
  have sl40 : ∀ b, RwN (S b).mem (spa + 32#64 + 8#64) 8 := fun b => by
    rw [show spa + 32#64 + 8#64 = spa + 40#64 by bv_omega]; exact sl b 40 (by omega)
  -- stp x29, x30, [sp, #-48]!
  refine stepStpPre 0x1004d34#64 15668 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffd0#64 sp
    (fun b => (S b).regs.read 29#5) (fun _ => 0x1002618#64) rfl rfl (by decide) (by decide) hg hpc
    (hne _ (by decide)) hsp (fun b => ?_) (fun b => by rw [espa]; exact sl0 b)
    (fun b => by rw [espa]; exact sl8 b) (fun _ => rfl) hra ?_ (by bv_omega)
  · show ((S b).sp &&& 0xf#64 == 0#64) = true
    rw [hsp b]; simpa using al 0#64 rfl
  simp only [espa]
  have hg1 : Good (fun b => { S b with
      mem := ((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64) 0x1002618#64,
      sp := spa, pc := 0x1004d34#64 + 4#64 }) := by
    refine good_mem hg _ (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
    exact code_write64 _ (code_write64 _ (hg b).1 (sl0 b)) (rwN_write64 _ _ (sl8 b))
  dsimp only [BitVec.reduceAdd]
  -- mov w0, wzr
  refine stepA 0x1004d38#64 15672 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg1 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32]
  dsimp only [BitVec.reduceAdd]
  -- stp x22, x21, [sp, #16]
  refine stepStp 0x1004d3c#64 15676 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x10#64) (spa + 16#64)
    (fun b => (S b).regs.read 22#5) (fun b => (S b).regs.read 21#5) rfl rfl (by decide) (by decide)
    hg1 (fun _ => rfl) (hne _ (by decide)) (fun b => alspa) (fun b => rfl)
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (sl16 b)))
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (sl24 b))) (fun _ => rfl) (fun _ => rfl) ?_
  have hg2 : Good (fun b => { S b with
      regs := (S b).regs.write 0#5 0#64,
      mem := (((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
        0x1002618#64).write64 (spa + 16#64) ((S b).regs.read 22#5)).write64 (spa + 16#64 + 8#64)
        ((S b).regs.read 21#5)),
      sp := spa, pc := 0x1004d3c#64 + 4#64 }) := by
    refine good_mem hg1 _ (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
    exact code_write64 _ (code_write64 _ (hg1 b).1 (rwN_write64 _ _ (rwN_write64 _ _ (sl16 b))))
      (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (sl24 b))))
  dsimp only [BitVec.reduceAdd]
  -- mov x29, sp
  refine stepA 0x1004d40#64 15680 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ s => { s with regs := s.regs.write 29#5 spa, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg64, evalAddSub,
      AddWithCarry64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
    try bv_omega
  dsimp only [BitVec.reduceAdd]
  -- stp x20, x19, [sp, #32]
  refine stepStp 0x1004d44#64 15684 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x20#64) (spa + 32#64)
    (fun b => (S b).regs.read 20#5) (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide)
    hg2 (fun _ => rfl) (hne _ (by decide)) (fun b => alspa) (fun b => rfl)
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (sl32 b)))))
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (sl40 b)))))
    (fun _ => rfl) (fun _ => rfl) ?_
  have hg3 : Good (fun b => { S b with
      regs := ((S b).regs.write 0#5 0#64).write 29#5 spa,
      mem := (((((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
        0x1002618#64).write64 (spa + 16#64) ((S b).regs.read 22#5)).write64 (spa + 16#64 + 8#64)
        ((S b).regs.read 21#5)).write64 (spa + 32#64) ((S b).regs.read 20#5)).write64
        (spa + 32#64 + 8#64) ((S b).regs.read 19#5)),
      sp := spa, pc := 0x1004d44#64 + 4#64 }) := by
    refine good_mem hg2 _ (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
    exact code_write64 _ (code_write64 _ (hg2 b).1
        (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (sl32 b))))))
      (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _
        (rwN_write64 _ _ (sl40 b))))))
  dsimp only [BitVec.reduceAdd]
  -- bl CRYPTO_get_thread_local
  refine stepA 0x1004d48#64 15688 (.bl 0x197c#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004d4c#64, pc := 0x10066c4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg3 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- the frame so far, as a `Wrote`
  have wf : ∀ b, Wrote (stackBelow lo sp) (S b).mem
      (((((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
        0x1002618#64).write64 (spa + 16#64) ((S b).regs.read 22#5)).write64 (spa + 16#64 + 8#64)
        ((S b).regs.read 21#5)).write64 (spa + 32#64) ((S b).regs.read 20#5)).write64
        (spa + 32#64 + 8#64) ((S b).regs.read 19#5)) := by
    intro b
    have sub : ∀ (c : BitVec 64) (o : Nat), c = spa + BitVec.ofNat 64 o → o + 8 ≤ 48 →
        InSet (stackBelow lo sp) c 8 := by
      intro c o e h i hi
      rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA48 _ (by omega)
    have st : ∀ (m' : Memory) (c v : BitVec 64), Wrote (stackBelow lo sp) (S b).mem m' →
        InSet (stackBelow lo sp) c 8 → RwN (S b).mem c 8 →
        Wrote (stackBelow lo sp) (S b).mem (m'.write64 c v) :=
      fun m' c v w h r => w.trans (Wrote.w64 v h (w.rwN r))
    exact st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (Wrote.refl _ _)
      (sub _ 0 (BitVec.add_zero _).symm (by omega)) (sl0 b)) (sub _ 8 rfl (by omega)) (sl8 b))
      (sub _ 16 rfl (by omega)) (sl16 b)) (sub _ 24 (by bv_omega) (by omega)) (sl24 b))
      (sub _ 32 rfl (by omega)) (sl32 b)) (sub _ 40 (by bv_omega) (by omega)) (sl40 b)
  have hg4 : Good (fun b => { S b with
      regs := (((S b).regs.write 0#5 0#64).write 29#5 spa).write 30#5 0x1004d4c#64,
      mem := (((((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
        0x1002618#64).write64 (spa + 16#64) ((S b).regs.read 22#5)).write64 (spa + 16#64 + 8#64)
        ((S b).regs.read 21#5)).write64 (spa + 32#64) ((S b).regs.read 20#5)).write64
        (spa + 32#64 + 8#64) ((S b).regs.read 19#5)),
      sp := spa, pc := 0x10066c4#64 }) := fun b => hg3 b
  -- CRYPTO_get_thread_local
  have hstat : ∀ (m m' : Memory), Statics m tp st tb → Wrote (stackBelow lo sp) m m' →
      Statics m' tp st tb := by
    intro m m' h w
    exact ⟨(read32_wrote w hap.once).trans h.once, (read32_wrote w hap.created).trans h.created,
      (read32_wrote w hap.key).trans h.key, (read64_wrote w hap.tsd).trans h.tsd,
      (read64_wrote w hap.tsd0).trans h.tsd0, (read64_wrote w hap.tab0).trans h.tab0, h.tbne,
      w.rwN h.rOnce, w.rwN h.rCreated, w.rwN h.rKey, w.rwN h.rTsd, w.rwN h.rTsd0, w.rwN h.rTab⟩
  refine getTL spa tp st tb 0x1004d4c#64 (fun b => (S b).regs.read 19#5) (fun _ => spa)
    (stackBelow lo sp) hg4 (fun b => by show qcode ((S b).regs.read 30#5) = false; rw [hra b]; decide)
    (fun _ => rfl) (fun _ => rfl)
    (by rw [← espa]; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
    (by rw [hspa, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := sp.isLt; omega)
    htp (fun b => by simp [rd_write]) (fun b => by simp [rd_write])
    (fun b => by simp [rd_write]) (fun b => by simp [rd_write])
    (fun b => hstat _ _ (hst b) (wf b)) (fun b => (wf b).rwN (r32 b)) hA32 hap ?_
  intro R P hR0 hR
  -- the memory after the call: `getFrame`
  obtain ⟨M4, hM4⟩ : ∃ M4 : Bool → Memory, M4 = fun b => getFrame (S b).mem spa
      ((S b).regs.read 29#5) 0x1002618#64 ((S b).regs.read 22#5) ((S b).regs.read 21#5)
      ((S b).regs.read 20#5) ((S b).regs.read 19#5) spa ((S b).regs.read 19#5) := ⟨_, rfl⟩
  have w4 : ∀ b, Wrote (stackBelow lo sp) (S b).mem (M4 b) := by
    intro b
    rw [hM4]; exact getFrame_wrote hA48 hA32 (r48 b) (r32 b)
  have em : ∀ b, (((((((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
      0x1002618#64).write64 (spa + 16#64) ((S b).regs.read 22#5)).write64 (spa + 16#64 + 8#64)
      ((S b).regs.read 21#5)).write64 (spa + 32#64) ((S b).regs.read 20#5)).write64
      (spa + 32#64 + 8#64) ((S b).regs.read 19#5)).write64 (spa - 32#64) spa).write64
      (spa - 24#64) 0x1004d4c#64).write64 (spa - 16#64) ((S b).regs.read 19#5) = M4 b := by
    intro b; rw [hM4]; unfold getFrame; rfl
  simp only [em]
  have codeM : ∀ b, Code (M4 b) := by
    intro b
    rw [← em b]
    have c3 : Code (((((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
        0x1002618#64).write64 (spa + 16#64) ((S b).regs.read 22#5)).write64 (spa + 16#64 + 8#64)
        ((S b).regs.read 21#5)).write64 (spa + 32#64) ((S b).regs.read 20#5)).write64
        (spa + 32#64 + 8#64) ((S b).regs.read 19#5)) := (hg4 b).1
    have r := (wf b).rwN (r32 b)
    have e24 : spa - 24#64 = spa - 32#64 + BitVec.ofNat 64 8 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have e16 : spa - 16#64 = spa - 32#64 + BitVec.ofNat 64 16 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have h1 : RwN (((((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
        0x1002618#64).write64 (spa + 16#64) ((S b).regs.read 22#5)).write64 (spa + 16#64 + 8#64)
        ((S b).regs.read 21#5)).write64 (spa + 32#64) ((S b).regs.read 20#5)).write64
        (spa + 32#64 + 8#64) ((S b).regs.read 19#5)) (spa - 32#64) 8 :=
      fun i hi => r i (by omega)
    have h2 : RwN (((((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
        0x1002618#64).write64 (spa + 16#64) ((S b).regs.read 22#5)).write64 (spa + 16#64 + 8#64)
        ((S b).regs.read 21#5)).write64 (spa + 32#64) ((S b).regs.read 20#5)).write64
        (spa + 32#64 + 8#64) ((S b).regs.read 19#5)) (spa - 24#64) 8 := by
      rw [e24]; exact rwN_sub r 8 8 (by omega)
    have h3 : RwN (((((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
        0x1002618#64).write64 (spa + 16#64) ((S b).regs.read 22#5)).write64 (spa + 16#64 + 8#64)
        ((S b).regs.read 21#5)).write64 (spa + 32#64) ((S b).regs.read 20#5)).write64
        (spa + 32#64 + 8#64) ((S b).regs.read 19#5)) (spa - 16#64) 8 := by
      rw [e16]; exact rwN_sub r 16 8 (by omega)
    exact code_write64 _ (code_write64 _ (code_write64 _ c3 h1) (rwN_write64 _ _ h2))
      (rwN_write64 _ _ (rwN_write64 _ _ h3))
  have hg5 : Good (fun b => { S b with
      regs := R b, pstate := P b, sp := spa, tpidrEl0 := tp, pc := 0x1004d4c#64,
      mem := M4 b }) :=
    fun b => ⟨codeM b, (hg b).2.1, (hg b).2.2⟩
  -- callee-saved registers as the call left them
  have hR29 : ∀ b, (R b).read 29#5 = spa := fun b => by
    rw [hR b 29#5 (by decide) (by decide) (by decide) (by decide)]; simp [rd_write]
  -- the block, through the stack writes
  have blk : ∀ (o n : Nat), o + n ≤ 400 → InSet (InRange st 400) (st + BitVec.ofNat 64 o) n :=
    fun o n h => sub_range st 400 o n hst64 h
  have blkns : ∀ (o n : Nat), o + n ≤ 400 → ∀ i, i < n →
      ¬ stackBelow lo sp (st + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n h i hi => hbl _ (blk o n h i hi)
  have blkrw : ∀ b (o n : Nat), o + n ≤ 400 → RwN (M4 b) (st + BitVec.ofNat 64 o) n :=
    fun b o n h => (w4 b).rwN (fun i hi => hblrw b _ (blk o n h i hi))
  have topM : ∀ b, (M4 b).read32 (st + 0x180#64) = BitVec.ofNat 32 top := fun b =>
    (read32_wrote (w4 b) (blkns 0x180 4 (by omega))).trans (htopW b)
  have botM : ∀ b, (M4 b).read32 (st + 0x184#64) = BitVec.ofNat 32 bot := fun b =>
    (read32_wrote (w4 b) (blkns 0x184 4 (by omega))).trans (hbotW b)
  -- mov x19, x0
  refine stepA 0x1004d4c#64 15692 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 19#5 st, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      hR0 b]
  dsimp only [BitVec.reduceAdd]
  -- cbz x0 (not taken)
  refine stepA 0x1004d50#64 15696 (.cbz .W64 false (.gpr 0#5) 0x40#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, rd_write, hR0 b, beq_false_of_ne hstne,
      CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  -- ldr w8, [x19, #0x184]
  refine stepLdr 0x1004d54#64 15700 .W32 .W32 8#5 (.Offset (.gpr 19#5) 0x184#64) (st + 0x184#64)
    (fun _ => (BitVec.ofNat 32 bot).setWidth 64) rfl rfl (by decide) (by decide) rfl hg5
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => rfl)
    (fun b => blkrw b 0x184 4 (by omega)) (fun b => ?_) ?_
  · show ((((M4 b).read32 (st + 0x184#64)).setWidth 64).setWidth 32).setWidth 64 = _
    rw [botM b]; simp
  dsimp only [BitVec.reduceAdd]
  -- ldr w9, [x19, #0x180]
  refine stepLdr 0x1004d58#64 15704 .W32 .W32 9#5 (.Offset (.gpr 19#5) 0x180#64) (st + 0x180#64)
    (fun _ => (BitVec.ofNat 32 top).setWidth 64) rfl rfl (by decide) (by decide) rfl hg5
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => rfl)
    (fun b => blkrw b 0x180 4 (by omega)) (fun b => ?_) ?_
  · show ((((M4 b).read32 (st + 0x180#64)).setWidth 64).setWidth 32).setWidth 64 = _
    rw [topM b]; simp
  dsimp only [BitVec.reduceAdd]
  -- cmp w8, w9
  refine stepA 0x1004d5c#64 15708 (.addSubShift .W32 .SUBS .xzr (.gpr 8#5) (.gpr 9#5) .LSL 0)
    (fun _ s => { s with
      pstate := (AddWithCarry32 (BitVec.ofNat 32 bot) (~~~(BitVec.ofNat 32 top)) true).2,
      pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · have e32 : ∀ x : BitVec 32, (x.setWidth 64).setWidth 32 = x := fun x => by
      apply BitVec.eq_of_toNat_eq; simp
    simp [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      evalAddSub, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState,
      shiftVal, shift32, rd_write, e32]
  dsimp only [BitVec.reduceAdd]
  have restore : ∀ (b : Bool) (W : Memory → Memory), (∀ x, (∀ i, i < 8 → stackBelow lo sp
      (x + BitVec.ofNat 64 i)) → (W (M4 b)).read64 x = (M4 b).read64 x) →
      (W (M4 b)).read64 (spa + 0#64) = (S b).regs.read 29#5 ∧
      (W (M4 b)).read64 (spa + 8#64) = 0x1002618#64 ∧
      (W (M4 b)).read64 (spa + 16#64) = (S b).regs.read 22#5 ∧
      (W (M4 b)).read64 (spa + 24#64) = (S b).regs.read 21#5 ∧
      (W (M4 b)).read64 (spa + 32#64) = (S b).regs.read 20#5 ∧
      (W (M4 b)).read64 (spa + 40#64) = (S b).regs.read 19#5 := by
    intro b W hW
    have sub : ∀ o, o + 8 ≤ 48 → ∀ i, i < 8 →
        stackBelow lo sp (spa + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      intro o ho i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA48 _ (by omega)
    rw [hW _ (sub 0 (by omega)), hW _ (sub 8 (by omega)), hW _ (sub 16 (by omega)),
      hW _ (sub 24 (by omega)), hW _ (sub 32 (by omega)), hW _ (sub 40 (by omega)), hM4]
    exact getFrame_reads _ _ _ _ _ _ _ _ _ _
  by_cases hbt : bot = top
  · -- empty queue
    have hz : (AddWithCarry32 (BitVec.ofNat 32 bot) (~~~(BitVec.ofNat 32 top)) true).2.z = true := by
      rw [cmp_z bot hbot top htop]; exact decide_eq_true hbt
    refine stepA 0x1004d60#64 15712 (.bCond .EQ 0x5c#64) (fun _ s => { s with pc := 0x1004dbc#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · simp [execInstPure, ConditionHolds, hz, CpuState.setPC]
    dsimp only [BitVec.reduceAdd]
    refine stepA 0x1004dbc#64 15804 (.logicalShift .W32 .ORR (.gpr 20#5) .xzr .xzr .LSL 0)
      (fun _ s => { s with regs := s.regs.write 20#5 0#64, pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
        CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32]
    dsimp only [BitVec.reduceAdd]
    refine stepA 0x1004dc0#64 15808 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
      (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
        evalLogical, shiftVal, shift32, rd_write]
    dsimp only [BitVec.reduceAdd]
    have rs := fun b => restore b id (fun _ _ => rfl)
    refine stepLdp 0x1004dc4#64 15812 20#5 19#5 (.Offset .sp 0x20#64) (spa + 32#64)
      (fun b => (S b).regs.read 20#5) (fun b => (S b).regs.read 19#5) rfl rfl (by decide)
      (by decide) (by decide) (by decide) hg5 (fun _ => rfl) (hne _ (by decide))
      (fun b => alspa) (fun b => rfl) (fun b => (w4 b).rwN (sl32 b))
      (fun b => (w4 b).rwN (sl40 b)) (fun b => (rs b).2.2.2.2.1)
      (fun b => by rw [show spa + 32#64 + 8#64 = spa + 40#64 by bv_omega]; exact (rs b).2.2.2.2.2) ?_
    dsimp only [BitVec.reduceAdd]
    refine stepLdp 0x1004dc8#64 15816 22#5 21#5 (.Offset .sp 0x10#64) (spa + 16#64)
      (fun b => (S b).regs.read 22#5) (fun b => (S b).regs.read 21#5) rfl rfl (by decide)
      (by decide) (by decide) (by decide) hg5 (fun _ => rfl) (hne _ (by decide))
      (fun b => alspa) (fun b => rfl) (fun b => (w4 b).rwN (sl16 b))
      (fun b => (w4 b).rwN (sl24 b)) (fun b => (rs b).2.2.1)
      (fun b => by rw [show spa + 16#64 + 8#64 = spa + 24#64 by bv_omega]; exact (rs b).2.2.2.1) ?_
    dsimp only [BitVec.reduceAdd]
    refine stepLdpPost 0x1004dcc#64 15820 29#5 30#5 0x30#64 spa (fun b => (S b).regs.read 29#5)
      (fun _ => 0x1002618#64) rfl rfl (by decide) (by decide) rfl rfl hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun _ => rfl) (fun _ => alspa) (fun b => (w4 b).rwN (sl0 b))
      (fun b => (w4 b).rwN (sl8 b))
      (fun b => by have h := (rs b).1; rwa [BitVec.add_zero] at h) (fun b => (rs b).2.1) ?_
      (fun b => Nat.le_of_eq (by rw [hsp b, show spa + 0x30#64 = sp by rw [hspa]; bv_omega]))
    dsimp only [BitVec.reduceAdd]
    refine stepA 0x1004dd0#64 15824 (.ret (.gpr 30#5)) (fun _ s => { s with pc := 0x1002618#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
    dsimp only [BitVec.reduceAdd]
    have esp : spa + 48#64 = sp := by rw [hspa]; bv_omega
    simp only [esp]
    refine Reach.done (fun b => Or.inl ⟨(hg b).2.1, (hra b).symm, (hsp b).symm⟩)
      ((hQ _).1 hbt ?_)
    refine ⟨fun _ => rfl, fun b => (hsp b).symm, fun b => ?_, fun b i hi0 hi => ?_,
      fun b => ⟨M4 b, w4 b, rfl⟩, fun b => ⟨rfl, rfl, (htp b).symm, rfl, rfl, rfl, rfl⟩⟩
    · simp [rd_write]
    · have n1 : i ≠ 1#5 := fun e => by subst e; exact absurd hi (by decide)
      have n2 : i ≠ 2#5 := fun e => by subst e; exact absurd hi (by decide)
      have n8 : i ≠ 8#5 := fun e => by subst e; exact absurd hi (by decide)
      have n9 : i ≠ 9#5 := fun e => by subst e; exact absurd hi (by decide)
      show _ = (S b).regs.read i
      simp only [rd_write, if_neg hi0, if_neg n8, if_neg n9]
      by_cases a30 : i = 30#5
      · rw [if_pos a30, a30, hra]
      by_cases a29 : i = 29#5
      · rw [if_neg a30, if_pos a29, a29]
      by_cases a21 : i = 21#5
      · rw [if_neg a30, if_neg a29, if_pos a21, a21]
      by_cases a22 : i = 22#5
      · rw [if_neg a30, if_neg a29, if_neg a21, if_pos a22, a22]
      by_cases a19 : i = 19#5
      · rw [if_neg a30, if_neg a29, if_neg a21, if_neg a22, if_pos a19, a19]
      by_cases a20 : i = 20#5
      · rw [if_neg a30, if_neg a29, if_neg a21, if_neg a22, if_neg a19, if_pos a20, a20]
      simp only [if_neg a30, if_neg a29, if_neg a21, if_neg a22, if_neg a19, if_neg a20]
      rw [hR b i hi0 n1 n2 n8]
      simp only [rd_write, if_neg a30, if_neg a29, if_neg hi0]
  · -- non-empty queue
    have hz : (AddWithCarry32 (BitVec.ofNat 32 bot) (~~~(BitVec.ofNat 32 top)) true).2.z = false := by
      rw [cmp_z bot hbot top htop]; exact decide_eq_false hbt
    obtain ⟨j, hj⟩ : ∃ j, j = (bot + 1) % 16 := ⟨_, rfl⟩
    have hj16 : j < 16 := by omega
    refine stepA 0x1004d60#64 15712 (.bCond .EQ 0x5c#64) (fun _ s => { s with pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · simp [execInstPure, ConditionHolds, hz, CpuState.advancePC]
    dsimp only [BitVec.reduceAdd]
    -- add w8, w8, #1
    refine stepA 0x1004d64#64 15716 (.addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false)
      (fun _ s => { s with
        regs := s.regs.write 8#5 ((AddWithCarry32
          (((BitVec.ofNat 32 bot).setWidth 64).setWidth 32) 1#32 false).1.setWidth 64),
        pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
        evalAddSub, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, rd_write]
    dsimp only [BitVec.reduceAdd]
    -- and w21, w8, #0xf
    refine stepA 0x1004d68#64 15720 (.logicalImm .W32 .AND (.gpr 21#5) (.gpr 8#5)
        0x0000000f0000000f#64)
      (fun _ s => { s with regs := s.regs.write 21#5 (BitVec.ofNat 64 j), pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · have h := idx_next bot hbot
      rw [← hj] at h
      rw [← h]
      simp [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, evalLogical, CpuState.writeReg, CpuState.writeReg64,
        CpuState.advancePC, rd_write]
    dsimp only [BitVec.reduceAdd]
    refine stepA 0x1004d6c#64 15724 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x18#16 0)
      (fun _ s => { s with regs := s.regs.write 8#5 24#64, pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => rfl) ?_
    dsimp only [BitVec.reduceAdd]
    -- umaddl x22, w21, w8, x19
    have eslot : ∀ j, j < 16 → st + ((BitVec.ofNat 64 j).setWidth 32).setWidth 64 *
        (((24#64 : BitVec 64).setWidth 32).setWidth 64) = slot st j := by
      intro j hj
      have h : ∀ j, j < 16 → ((BitVec.ofNat 64 j).setWidth 32).setWidth 64 *
          (((24#64 : BitVec 64).setWidth 32).setWidth 64) = BitVec.ofNat 64 (24 * j) := by decide
      rw [h j hj]; rfl
    refine stepA 0x1004d70#64 15728 (.dataProc3 .W64 .UMADDL (.gpr 22#5) (.gpr 21#5) (.gpr 8#5)
        (.gpr 19#5))
      (fun _ s => { s with regs := s.regs.write 22#5 (slot st j), pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · rw [← eslot j hj16]
      simp [execInstPure, execDataProc3, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
        CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, rd_write]
    dsimp only [BitVec.reduceAdd]
    have eo : ∀ c : Nat, slot st j + BitVec.ofNat 64 c = st + BitVec.ofNat 64 (24 * j + c) := by
      intro c; unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e0 : slot st j = st + BitVec.ofNat 64 (24 * j) := rfl
    -- ldr x0, [x22, #8]  (the data pointer, null)
    refine stepLdr 0x1004d74#64 15732 .W64 .X64 0#5 (.Offset (.gpr 22#5) 8#64) (slot st j + 8#64)
      (fun _ => 0#64) rfl rfl (by decide) (by decide) rfl hg5 (fun _ => rfl) (hne _ (by decide))
      (fun _ => rfl) (fun b => rfl)
      (fun b => by rw [eo 8]; exact blkrw b _ 8 (by omega)) (fun b => ?_) ?_
    · show (M4 b).read64 (slot st j + 8#64) = 0#64
      rw [read64_wrote (w4 b) (by rw [eo 8]; exact blkns _ 8 (by omega)), hj]
      exact hdata b
    dsimp only [BitVec.reduceAdd]
    -- ldr w20, [x22, #0x10]  (the code)
    refine stepLdr 0x1004d78#64 15736 .W32 .W32 20#5 (.Offset (.gpr 22#5) 0x10#64)
      (slot st j + 16#64) (fun _ => code.setWidth 64) rfl rfl (by decide) (by decide) rfl hg5
      (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => rfl)
      (fun b => by rw [eo 16]; exact blkrw b _ 4 (by omega)) (fun b => ?_) ?_
    · show ((((M4 b).read32 (slot st j + 16#64)).setWidth 64).setWidth 32).setWidth 64 = _
      have e : (M4 b).read32 (slot st j + 16#64) = code := by
        rw [read32_wrote (w4 b) (by rw [eo 16]; exact blkns _ 4 (by omega)), hj]
        exact hcode hbt b
      rw [e]; simp
    dsimp only [BitVec.reduceAdd]
    -- bl free; free(NULL): b __libc_free; cbz x0; ret
    refine stepA 0x1004d7c#64 15740 (.bl 0x659c#64)
      (fun _ s => { s with regs := s.regs.write 30#5 0x1004d80#64, pc := 0x100b318#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => rfl) ?_
    dsimp only [BitVec.reduceAdd]
    refine stepA 0x100b318#64 41752 (.b 0x4b8#64) (fun _ s => { s with pc := 0x100b7d0#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => rfl) ?_
    dsimp only [BitVec.reduceAdd]
    refine stepA 0x100b7d0#64 42960 (.cbz .W64 false (.gpr 0#5) 0x358#64)
      (fun _ s => { s with pc := 0x100bb28#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · simp [execInstPure, CpuState.readReg, CpuState.readReg64, rd_write, CpuState.setPC]
    dsimp only [BitVec.reduceAdd]
    refine stepA 0x100bb28#64 43816 (.ret (.gpr 30#5)) (fun _ s => { s with pc := 0x1004d80#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
    dsimp only [BitVec.reduceAdd]
    -- stp xzr, xzr, [x22]
    have w8at : ∀ b, RwN (M4 b) (slot st j) 8 := fun b => by
      rw [e0]; exact blkrw b _ 8 (by omega)
    have w8at8 : ∀ b, RwN (M4 b) (slot st j + 8#64) 8 := fun b => by
      rw [eo 8]; exact blkrw b _ 8 (by omega)
    have w8at16 : ∀ b, RwN (M4 b) (slot st j + 16#64) 8 := fun b => by
      rw [eo 16]; exact blkrw b _ 8 (by omega)
    refine stepStp 0x1004d80#64 15744 .xzr .xzr (.Offset (.gpr 22#5) 0#64) (slot st j)
      (fun _ => 0#64) (fun _ => 0#64) rfl rfl (by decide) (by decide) hg5 (fun _ => rfl)
      (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) w8at w8at8 (fun _ => rfl) (fun _ => rfl) ?_
    · exact Prod.ext (by show slot st j + 0#64 = slot st j; exact BitVec.add_zero _) rfl
    have hg6 : ∀ (b : Bool), Code (((M4 b).write64 (slot st j) 0#64).write64 (slot st j + 8#64)
        0#64) := fun b =>
      code_write64 _ (code_write64 _ (codeM b) (w8at b)) (rwN_write64 _ _ (w8at8 b))
    dsimp only [BitVec.reduceAdd]
    -- str xzr, [x22, #0x10]
    refine stepStr 0x1004d84#64 15748 .X64 .xzr (.Offset (.gpr 22#5) 0x10#64) (slot st j + 16#64)
      (fun _ => 0#64) rfl rfl (by decide) (by decide)
      (fun b => ⟨hg6 b, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl)
      (fun b => rfl) (fun b => rwN_write64 _ _ (rwN_write64 _ _ (w8at16 b))) (fun _ => rfl) ?_
    have hg7 : ∀ (b : Bool), Code ((((M4 b).write64 (slot st j) 0#64).write64 (slot st j + 8#64)
        0#64).write64 (slot st j + 16#64) 0#64) := fun b =>
      code_write64 _ (hg6 b) (rwN_write64 _ _ (rwN_write64 _ _ (w8at16 b)))
    dsimp only [BitVec.reduceAdd, Mem.writeSized]
    -- str w21, [x19, #0x184]
    have botrw : ∀ b, RwN ((((M4 b).write64 (slot st j) 0#64).write64 (slot st j + 8#64)
        0#64).write64 (slot st j + 16#64) 0#64) (st + 0x184#64) 4 := fun b =>
      rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (blkrw b 0x184 4 (by omega))))
    refine stepStr 0x1004d88#64 15752 .W32 (.gpr 21#5) (.Offset (.gpr 19#5) 0x184#64)
      (st + 0x184#64) (fun _ => BitVec.ofNat 64 j) rfl rfl (by decide) (by decide)
      (fun b => ⟨hg7 b, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl)
      (fun b => rfl) botrw (fun _ => rfl) ?_
    have etr : (BitVec.ofNat 64 j).truncate 32 = BitVec.ofNat 32 j := by
      apply BitVec.eq_of_toNat_eq; simp
    have eW : ∀ b, (((((M4 b).write64 (slot st j) 0#64).write64 (slot st j + 8#64)
        0#64).write64 (slot st j + 16#64) 0#64).write32 (st + 0x184#64)
        ((BitVec.ofNat 64 j).truncate 32)) = getW st j (M4 b) := by
      intro b; rw [etr]; rfl
    have codeW : ∀ b, Code (getW st j (M4 b)) := fun b => by
      rw [← eW b]; exact code_write32 _ (hg7 b) (botrw b)
    dsimp only [BitVec.reduceAdd, Mem.writeSized]
    simp only [eW]
    have hg8 : Good (fun b => { S b with
      regs := R b, pstate := P b, sp := spa, tpidrEl0 := tp, pc := 0x1004d4c#64,
      mem := getW st j (M4 b) }) :=
      fun b => ⟨codeW b, (hg b).2.1, (hg b).2.2⟩
    refine stepA 0x1004d8c#64 15756 (.b 0x34#64) (fun _ s => { s with pc := 0x1004dc0#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg8 (fun _ => rfl)
      (hne _ (by decide)) (fun b => rfl) ?_
    dsimp only [BitVec.reduceAdd]
    refine stepA 0x1004dc0#64 15808 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
      (fun _ s => { s with regs := s.regs.write 0#5 (code.setWidth 64), pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg8 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · have e : (code.setWidth 64).setWidth 32 = code := by
        apply BitVec.eq_of_toNat_eq; simp
      simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
        evalLogical, shiftVal, shift32, rd_write, e]
    dsimp only [BitVec.reduceAdd]
    -- reload the callee-saved registers
    have wW : ∀ b, Wrote (InRange st 400) (M4 b) (getW st j (M4 b)) := by
      intro b
      have stp : ∀ (m' : Memory) (c v : BitVec 64), Wrote (InRange st 400) (M4 b) m' →
          InSet (InRange st 400) c 8 → RwN (M4 b) c 8 →
          Wrote (InRange st 400) (M4 b) (m'.write64 c v) :=
        fun m' c v w h r => w.trans (Wrote.w64 v h (w.rwN r))
      have w3 := stp _ _ 0#64 (stp _ _ 0#64 (stp _ _ 0#64 (Wrote.refl _ _)
        (by rw [e0]; exact blk _ 8 (by omega)) (w8at b))
        (by rw [eo 8]; exact blk _ 8 (by omega)) (w8at8 b))
        (by rw [eo 16]; exact blk _ 8 (by omega)) (w8at16 b)
      exact w3.trans (Wrote.w32 _ (blk 0x184 4 (by omega))
        (w3.rwN (blkrw b 0x184 4 (by omega))))
    have rs := fun b => restore b (getW st j) (fun x hx => read64_wrote (wW b)
      (fun i hi h => hbl _ h (hx i hi)))
    have rwW : ∀ b x, RwN (S b).mem x 8 → RwN (getW st j (M4 b)) x 8 :=
      fun b x h => (wW b).rwN ((w4 b).rwN h)
    refine stepLdp 0x1004dc4#64 15812 20#5 19#5 (.Offset .sp 0x20#64) (spa + 32#64)
      (fun b => (S b).regs.read 20#5) (fun b => (S b).regs.read 19#5) rfl rfl (by decide)
      (by decide) (by decide) (by decide) hg8 (fun _ => rfl) (hne _ (by decide))
      (fun b => alspa) (fun b => rfl) (fun b => rwW b _ (sl32 b))
      (fun b => rwW b _ (sl40 b)) (fun b => (rs b).2.2.2.2.1)
      (fun b => by rw [show spa + 32#64 + 8#64 = spa + 40#64 by bv_omega]; exact (rs b).2.2.2.2.2) ?_
    dsimp only [BitVec.reduceAdd]
    refine stepLdp 0x1004dc8#64 15816 22#5 21#5 (.Offset .sp 0x10#64) (spa + 16#64)
      (fun b => (S b).regs.read 22#5) (fun b => (S b).regs.read 21#5) rfl rfl (by decide)
      (by decide) (by decide) (by decide) hg8 (fun _ => rfl) (hne _ (by decide))
      (fun b => alspa) (fun b => rfl) (fun b => rwW b _ (sl16 b))
      (fun b => rwW b _ (sl24 b)) (fun b => (rs b).2.2.1)
      (fun b => by rw [show spa + 16#64 + 8#64 = spa + 24#64 by bv_omega]; exact (rs b).2.2.2.1) ?_
    dsimp only [BitVec.reduceAdd]
    refine stepLdpPost 0x1004dcc#64 15820 29#5 30#5 0x30#64 spa (fun b => (S b).regs.read 29#5)
      (fun _ => 0x1002618#64) rfl rfl (by decide) (by decide) rfl rfl hg8 (fun _ => rfl)
      (hne _ (by decide)) (fun _ => rfl) (fun _ => alspa) (fun b => rwW b _ (sl0 b))
      (fun b => rwW b _ (sl8 b))
      (fun b => by have h := (rs b).1; rwa [BitVec.add_zero] at h) (fun b => (rs b).2.1) ?_
      (fun b => Nat.le_of_eq (by rw [hsp b, show spa + 0x30#64 = sp by rw [hspa]; bv_omega]))
    dsimp only [BitVec.reduceAdd]
    refine stepA 0x1004dd0#64 15824 (.ret (.gpr 30#5)) (fun _ s => { s with pc := 0x1002618#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg8 (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
    dsimp only [BitVec.reduceAdd]
    have esp : spa + 48#64 = sp := by rw [hspa]; bv_omega
    simp only [esp]
    subst hj
    refine Reach.done (fun b => Or.inl ⟨(hg b).2.1, (hra b).symm, (hsp b).symm⟩)
      ((hQ _).2 hbt ?_)
    refine ⟨fun _ => rfl, fun b => (hsp b).symm, fun b => ?_, fun b i hi0 hi => ?_,
      fun b => ⟨M4 b, w4 b, rfl⟩, fun b => ⟨rfl, rfl, (htp b).symm, rfl, rfl, rfl, rfl⟩⟩
    · simp [rd_write]
    · have n1 : i ≠ 1#5 := fun e => by subst e; exact absurd hi (by decide)
      have n2 : i ≠ 2#5 := fun e => by subst e; exact absurd hi (by decide)
      have n8 : i ≠ 8#5 := fun e => by subst e; exact absurd hi (by decide)
      have n9 : i ≠ 9#5 := fun e => by subst e; exact absurd hi (by decide)
      show _ = (S b).regs.read i
      simp only [rd_write, if_neg hi0, if_neg n8, if_neg n9]
      by_cases a30 : i = 30#5
      · rw [if_pos a30, a30, hra]
      by_cases a29 : i = 29#5
      · rw [if_neg a30, if_pos a29, a29]
      by_cases a21 : i = 21#5
      · rw [if_neg a30, if_neg a29, if_pos a21, a21]
      by_cases a22 : i = 22#5
      · rw [if_neg a30, if_neg a29, if_neg a21, if_pos a22, a22]
      by_cases a19 : i = 19#5
      · rw [if_neg a30, if_neg a29, if_neg a21, if_neg a22, if_pos a19, a19]
      by_cases a20 : i = 20#5
      · rw [if_neg a30, if_neg a29, if_neg a21, if_neg a22, if_neg a19, if_pos a20, a20]
      simp only [if_neg a30, if_neg a29, if_neg a21, if_neg a22, if_neg a19, if_neg a20]
      rw [hR b i hi0 n1 n2 n8]
      simp only [rd_write, if_neg a30, if_neg a29, if_neg hi0]

end Q793
end

section
/-!
# q771: `ErrOk.get` for entry states whose queue already owns its blocks (`p.O ≠ []`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793

theorem returnSites_get : returnSites errGetAddr = [0x1002618#64] := by decide +kernel

/-- Every frozen segment of the image lies inside the static image. -/
theorem frozen_inImage : ∀ r ∈ scriptImg.segments, r.perm.frozen = true → ∀ i, i < r.bytes.length →
    InImage (r.start + BitVec.ofNat 64 i) := by
  intro r hr hfr i hi
  unfold scriptImg at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have go : ∀ (s : BitVec 64) (n : Nat), 0x1000000 ≤ s.toNat → s.toNat + n ≤ 0x1012000 → i < n →
      InImage (s + BitVec.ofNat 64 i) := by
    intro s n h1 h2 h3
    unfold InImage InRange
    rw [toNat_add_of s i (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [len_fileBytes] at hi
    exact go 0x1000000#64 _ (by decide) (by decide) hi
  · simp only [len_fileBytes] at hi
    exact go 0x1001000#64 _ (by decide) (by decide) hi
  · simp [Perm.frozen] at hfr
  · simp [Perm.frozen] at hfr

/-- The frozen bytes are not writable, so no write set of writable bytes contains one. -/
theorem imageLoaded_of {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hg : ∀ x, A x → ¬ InGot x) (hrw : ∀ x, A x → IsRw s.mem x) :
    ImageLoaded s' := by
  refine imageLoaded_wrote h w hg (fun r hr hfr i hi ha => ?_)
  have hp := (h.1 r hr hfr i hi).1
  rw [(hrw _ ha).1] at hp
  have e : r.perm = Perm.rw := (Option.some.inj hp).symm
  rw [e] at hfr
  exact absurd hfr (by decide)

theorem apart_nat (b : BitVec 64) (o k o' n : Nat) (h : o + k ≤ o' ∨ o' + n ≤ o)
    (ho : o + k < 2 ^ 32) (ho' : o' + n < 2 ^ 32) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') n := by
  intro i hi
  unfold Off
  have e : b + BitVec.ofNat 64 o + BitVec.ofNat 64 i - (b + BitVec.ofNat 64 o')
      = BitVec.ofNat 64 (o + i) - BitVec.ofNat 64 o' := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Reads outside entry `j` and the `bottom` field are not changed by `getW`. -/
theorem getW_read (m : Memory) (st : BitVec 64) (j o k : Nat) (hj : j < 16)
    (h1 : o + k ≤ 24 * j ∨ 24 * j + 24 ≤ o) (h2 : o + k ≤ 388 ∨ 392 ≤ o) (ho : o + k ≤ 400) :
    (k = 4 → (getW st j m).read32 (st + BitVec.ofNat 64 o) = m.read32 (st + BitVec.ofNat 64 o)) ∧
    (k = 8 → (getW st j m).read64 (st + BitVec.ofNat 64 o) = m.read64 (st + BitVec.ofNat 64 o)) := by
  have e0 : slot st j = st + BitVec.ofNat 64 (24 * j) := rfl
  have e8 : slot st j + 8#64 = st + BitVec.ofNat 64 (24 * j + 8) := by
    rw [e0, BitVec.ofNat_add (24 * j) 8, BitVec.add_assoc]
  have e16 : slot st j + 16#64 = st + BitVec.ofNat 64 (24 * j + 16) := by
    rw [e0, BitVec.ofNat_add (24 * j) 16, BitVec.add_assoc]
  have eb : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
  unfold getW
  rw [e8, e16, e0, eb]
  constructor <;> intro hk <;> subst hk
  · rw [read32_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
      read32_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
      read32_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
      read32_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega))]
  · rw [read64_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega))]

theorem getW_bot (m : Memory) (st : BitVec 64) (j : Nat) :
    (getW st j m).read32 (st + 0x184#64) = BitVec.ofNat 32 j := read32_write32_same _ _ _

theorem getW_data (m : Memory) (st : BitVec 64) (j : Nat) (hj : j < 16) :
    (getW st j m).read64 (slot st j + 8#64) = 0#64 := by
  have e0 : slot st j = st + BitVec.ofNat 64 (24 * j) := rfl
  have e8 : slot st j + 8#64 = st + BitVec.ofNat 64 (24 * j + 8) := by
    rw [e0, BitVec.ofNat_add (24 * j) 8, BitVec.add_assoc]
  have e16 : slot st j + 16#64 = st + BitVec.ofNat 64 (24 * j + 16) := by
    rw [e0, BitVec.ofNat_add (24 * j) 16, BitVec.add_assoc]
  have eb : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
  unfold getW
  rw [e8, e16, e0, eb,
    read64_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read64_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read64_write64_same]

theorem get_ready (k : State → State) (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) HInv) (env : HeapEnv) :
    CtCallOut (kernelProgram k) errGetAddr
      (fun p s => ErrCallPre HInv EInv env p s ∧ p.O ≠ [])
      (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
      (fun p N s₀ s => ErrCallPost HInv EInv env p p.Q.tail N s₀ s ∧
        (s.regs.read 0).setWidth 32 = p.Q.head?.getD 0#32) := by
  refine ctCallOut_of_nruns k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨henv1, hdit1, hal1, hra1, ⟨hH1, hE1, hOL, -, -, hsec, -, ⟨hlo1, -, hstk1⟩, hoth1⟩, hO⟩ := h1
  obtain ⟨henv2, hdit2, -, hra2, ⟨hH2, hE2, -, -, -, -, -, ⟨-, -, hstk2⟩, -⟩, -⟩ := h2
  rw [returnSites_get, List.mem_singleton] at hra1 hra2
  have hlow' := hlow
  obtain ⟨lreg, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hlow
  obtain ⟨S, hS⟩ : ∃ S : Bool → State, S = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have S1 : S false = s1 := by rw [hS]; rfl
  have S2 : S true = s2 := by rw [hS]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (S b) := by
    intro P a c b; cases b
    · rw [S1]; exact a
    · rw [S2]; exact c
  -- the initialised representation, with the same blocks in both runs
  obtain ⟨st, tb, top, bot, hOe, hR1, hQ1⟩ : ∃ st tb top bot, p.O = [(st, 400), (tb, 40)] ∧
      Ready env s1 st tb top bot ∧ p.Q = ringQ s1.mem st top bot := by
    rcases hE1 with ⟨h, -⟩ | h
    · exact absurd h hO
    · exact h
  obtain ⟨st', tb', top2, bot2, hOe2, hR2, hQ2⟩ : ∃ st tb top bot,
      p.O = [(st, 400), (tb, 40)] ∧ Ready env s2 st tb top bot ∧ p.Q = ringQ s2.mem st top bot := by
    rcases hE2 with ⟨h, -⟩ | h
    · exact absurd h hO
    · exact h
  have e := hOe.symm.trans hOe2
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e
  obtain ⟨e1, e2⟩ := e
  subst e1; subst e2
  have hst64 : st.toNat + 400 < 2 ^ 64 := by have := hR1.stOwn.2.2.1; omega
  have htb64 : tb.toNat + 40 < 2 ^ 64 := by have := hR1.tbOwn.2.2.1; omega
  have inO : ∀ a, InRange st 400 a ∨ InRange tb 40 a → InLive p.O a := by
    intro a h
    rcases h with h | h
    · exact ⟨(st, 400), by rw [hOe]; simp, h⟩
    · exact ⟨(tb, 40), by rw [hOe]; simp, h⟩
  have blk_pub : ∀ a, InRange st 400 a → ¬ p.sec.mem a := by
    intro a h hs
    rcases hsec a hs with ⟨-, h'⟩ | h'
    · exact h' (inO a (Or.inl h))
    · exact (hR1.stOwn.2.2.2 a h).2.1 h'
  have rd32 : ∀ o, o + 4 ≤ 400 →
      s1.mem.read32 (st + BitVec.ofNat 64 o) = s2.mem.read32 (st + BitVec.ofNat 64 o) := by
    intro o ho
    refine read32_congr (m := s2.mem) (m' := s1.mem) (P := InRange st 400)
      (fun a h => lmem a (blk_pub a h)) _ (sub_range st 400 o 4 hst64 ho)
  have etop : top2 = top := by
    have h := (hR1.topW.symm.trans ((rd32 0x180 (by omega)).trans hR2.topW))
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at h'
    have := hR1.topLt; have := hR2.topLt; omega
  have ebot : bot2 = bot := by
    have h := (hR1.botW.symm.trans ((rd32 0x184 (by omega)).trans hR2.botW))
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at h'
    have := hR1.botLt; have := hR2.botLt; omega
  rw [etop, ebot] at hR2 hQ2
  have hj : (bot + 1) % 16 < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨code, hcodeE⟩ : ∃ c, c = s1.mem.read32 (slot st ((bot + 1) % 16) + 16#64) := ⟨_, rfl⟩
  have code2 : s2.mem.read32 (slot st ((bot + 1) % 16) + 16#64) = code := by
    rw [hcodeE]
    have e : slot st ((bot + 1) % 16) + 16#64 = st + BitVec.ofNat 64 (24 * ((bot + 1) % 16) + 16) := by
      unfold slot; rw [BitVec.ofNat_add (24 * ((bot + 1) % 16)) 16, BitVec.add_assoc]
    rw [e]
    exact (rd32 _ (by omega)).symm
  -- the statics and the stack
  have statics : ∀ s : State, EnvOk s → Ready env s st tb top bot →
      Statics s.mem tpAddr st tb := by
    intro s hv hR
    have rw_of : ∀ (x : BitVec 64) (n : Nat), (∀ i, i < n → ErrStatic (x + BitVec.ofNat 64 i)) →
        RwN s.mem x n := fun x n h i hi => errStatic_rw hv (h i hi)
    exact ⟨hR.once, hR.created, hR.key, by rw [tsd_tp]; exact hR.tsd, hR.tsd0, hR.tab0, hR.tbOwn.1,
      rw_of _ _ (es_bss _ (by decide) (by decide)), rw_of _ _ (es_bss _ (by decide) (by decide)),
      rw_of _ _ (es_bss _ (by decide) (by decide)), by rw [tsd_tp]; exact rw_of _ _ es_tsd,
      rw_of _ _ es_musl,
      fun i hi => (hR.tbOwn.2.2.2 _ (inRange_add tb 40 i htb64 (by omega))).1⟩
  have stk2 : ∀ a, stackBelow p.stackLo s1.sp a → IsRw s2.mem a := by
    intro a h
    rw [lsp] at h
    exact (hstk2 a h).1
  have hlo : p.stackLo.toNat + 16384 ≤ s1.sp.toNat := hlo1
  have hlo128 : (s1.sp - 128#64).toNat + 128 ≤ s1.sp.toNat := fr_lo _ (by omega)
  have subF : ∀ a, stackBelow (s1.sp - 128#64) s1.sp a → stackBelow p.stackLo s1.sp a :=
    fun a h => fr_sub (by omega) h
  have static_stack : ∀ (x : BitVec 64) (n : Nat), (∀ i, i < n → ErrStatic (x + BitVec.ofNat 64 i)) →
      ∀ i, i < n → ¬ stackBelow p.stackLo s1.sp (x + BitVec.ofNat 64 i) :=
    fun x n h i hi hs => (hstk1 _ hs).2 (errStatic_image (h i hi))
  have apart : StackApart (stackBelow p.stackLo s1.sp) tpAddr tb := by
    refine ⟨static_stack _ _ (es_bss _ (by decide) (by decide)),
      static_stack _ _ (es_bss _ (by decide) (by decide)),
      static_stack _ _ (es_bss _ (by decide) (by decide)), by rw [tsd_tp]; exact static_stack _ _ es_tsd,
      static_stack _ _ es_musl, ?_⟩
    intro i hi hs
    exact (hR1.tbOwn.2.2.2 _ (inRange_add tb 40 i htb64 (by omega))).2.1 (hoth1 _ hs)
  have blk_stack : ∀ a, InRange st 400 a → ¬ stackBelow p.stackLo s1.sp a :=
    fun a h hs => (hR1.stOwn.2.2.2 a h).2.1 (hoth1 a hs)
  have good : Good S := by
    intro b; cases b
    · rw [S1]; exact ⟨code_of_loaded hi1, hrun1, hdit1⟩
    · rw [S2]; exact ⟨code_of_loaded hi2, lst ▸ hrun1, hdit2⟩
  -- the two runs
  have run : Reach k S S (fun T =>
      (bot = top → GetEnd S (stackBelow (s1.sp - 128#64) s1.sp) st 0x1002618#64 0#64 id T) ∧
      (bot ≠ top → GetEnd S (stackBelow (s1.sp - 128#64) s1.sp) st 0x1002618#64 (code.setWidth 64)
        (getW st ((bot + 1) % 16)) T)) := by
    refine get_exec S s1.sp tpAddr st tb (s1.sp - 128#64) top bot code good
      (both (P := fun s => s.pc = 0x1004d34#64) hpc1 (lpc ▸ hpc1))
      (both (P := fun s => s.sp = s1.sp) rfl lsp.symm) hal1 hlo128
      (both (P := fun s => s.tpidrEl0 = tpAddr) henv1.1 henv2.1)
      (both (P := fun s => s.regs.read 30#5 = 0x1002618#64) hra1 hra2)
      (both (P := fun s => Statics s.mem tpAddr st tb) (statics _ henv1 hR1)
        (statics _ henv2 hR2))
      (both (P := fun s => ∀ a, stackBelow (s1.sp - 128#64) s1.sp a → IsRw s.mem a)
        (fun a h => (hstk1 a (subF a h)).1) (fun a h => stk2 a (subF a h)))
      (errStackApart_mono apart subF) hR1.stOwn.1 (fun a h hs => blk_stack a h (subF a hs))
      (both (P := fun s => ∀ a, InRange st 400 a → IsRw s.mem a)
        (fun a h => (hR1.stOwn.2.2.2 a h).1) (fun a h => (hR2.stOwn.2.2.2 a h).1))
      hst64 hR1.topLt hR1.botLt
      (both (P := fun s => s.mem.read32 (st + 0x180#64) = BitVec.ofNat 32 top) hR1.topW hR2.topW)
      (both (P := fun s => s.mem.read32 (st + 0x184#64) = BitVec.ofNat 32 bot) hR1.botW hR2.botW)
      (both (P := fun s => s.mem.read64 (slot st ((bot + 1) % 16) + 8#64) = 0#64)
        (hR1.data _ hj) (hR2.data _ hj))
      (fun _ => both (P := fun s => s.mem.read32 (slot st ((bot + 1) % 16) + 16#64) = code)
        hcodeE.symm code2)
      _ (fun T => ⟨fun h hg => ⟨fun _ => hg, fun h' => absurd h h'⟩,
        fun h hg => ⟨fun h' => absurd h' h, fun _ => hg⟩⟩)
  obtain ⟨tr, T, hruns, hcs, heqv, hend⟩ := run (fun _ => Nat.le_refl _)
  -- one description for both cases
  obtain ⟨c, W, hc, hW, hge⟩ : ∃ (c : BitVec 64) (W : Memory → Memory),
      (bot = top ∧ c = 0#64 ∧ W = id ∨
        bot ≠ top ∧ c = code.setWidth 64 ∧ W = getW st ((bot + 1) % 16)) ∧
      True ∧ GetEnd S (stackBelow (s1.sp - 128#64) s1.sp) st 0x1002618#64 c W T := by
    by_cases h : bot = top
    · exact ⟨0#64, id, Or.inl ⟨h, rfl, rfl⟩, trivial, hend.1 h⟩
    · exact ⟨_, _, Or.inr ⟨h, rfl, rfl⟩, trivial, hend.2 h⟩
  clear hW
  have r1 := hruns false
  have r2 := hruns true
  rw [S1] at r1
  rw [S2] at r2
  have c1 := hcs false
  have c2 := hcs true
  rw [S1] at c1
  rw [S2] at c2
  -- the block writes
  have sub : ∀ (o n : Nat), o + n ≤ 400 → InSet (InRange st 400) (st + BitVec.ofNat 64 o) n :=
    fun o n h => sub_range st 400 o n hst64 h
  have eo : ∀ j c : Nat, slot st j + BitVec.ofNat 64 c = st + BitVec.ofNat 64 (24 * j + c) := by
    intro j c; unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have wblk : ∀ m : Memory, (∀ a, InRange st 400 a → IsRw m a) → Wrote (InRange st 400) m (W m) := by
    intro m hm
    rcases hc with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact Wrote.refl _ _
    have rwo : ∀ o n, o + n ≤ 400 → RwN m (st + BitVec.ofNat 64 o) n :=
      fun o n h i hi => hm _ (sub o n h i hi)
    have step : ∀ (m' : Memory) (o : Nat) (x v : BitVec 64), Wrote (InRange st 400) m m' →
        x = st + BitVec.ofNat 64 o → o + 8 ≤ 400 → Wrote (InRange st 400) m (m'.write64 x v) := by
      intro m' o x v w e h
      subst e
      exact w.trans (Wrote.w64 v (sub o 8 h) (w.rwN (rwo o 8 h)))
    have w3 := step _ (24 * ((bot + 1) % 16) + 16) _ 0#64
      (step _ (24 * ((bot + 1) % 16) + 8) _ 0#64
        (step _ (24 * ((bot + 1) % 16)) _ 0#64 (Wrote.refl _ _) rfl (by omega))
        (eo _ 8) (by omega)) (eo _ 16) (by omega)
    exact w3.trans (Wrote.w32 _ (sub 0x184 4 (by omega)) (w3.rwN (rwo 0x184 4 (by omega))))
  have same : ∀ (m1 m2 : Memory) a, m1.read8 a = m2.read8 a → (W m1).read8 a = (W m2).read8 a := by
    intro m1 m2 a h
    rcases hc with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact h
    · exact same_w32 _ _ (same_w64 _ _ (same_w64 _ _ (same_w64 _ _ h)))
  -- the whole write set of each run
  have total : ∀ b, (∀ a, stackBelow (s1.sp - 128#64) s1.sp a → IsRw (S b).mem a) →
      (∀ a, InRange st 400 a → IsRw (S b).mem a) →
      ∃ M4, Wrote (stackBelow (s1.sp - 128#64) s1.sp) (S b).mem M4 ∧ (T b).mem = W M4 ∧
        Wrote (InRange st 400) M4 (T b).mem ∧
        Wrote (fun a => stackBelow (s1.sp - 128#64) s1.sp a ∨ InRange st 400 a) (S b).mem (T b).mem := by
    intro b _ hb
    obtain ⟨M4, w4, e⟩ := hge.mem b
    have w := wblk M4 (fun a h => w4.isRw (hb a h))
    rw [← e] at w
    exact ⟨M4, w4, e, w, (w4.mono fun _ h => Or.inl h).trans (w.mono fun _ h => Or.inr h)⟩
  have hrw1 : ∀ a, InRange st 400 a → IsRw (S false).mem a := by
    rw [S1]; exact fun a h => (hR1.stOwn.2.2.2 a h).1
  have hrw2 : ∀ a, InRange st 400 a → IsRw (S true).mem a := by
    rw [S2]; exact fun a h => (hR2.stOwn.2.2.2 a h).1
  obtain ⟨M1, w41, e41, wb1, wt1⟩ := total false (by rw [S1]; exact fun a h => (hstk1 a (subF a h)).1) hrw1
  obtain ⟨M2, w42, e42, wb2, wt2⟩ := total true (by rw [S2]; exact fun a h => stk2 a (subF a h)) hrw2
  rw [S1] at w41 wt1
  rw [S2] at w42 wt2
  have hQhead : p.Q.head?.getD 0#32 = c.setWidth 32 ∧
      ∀ m' : Memory, (∀ j, j < 16 → j ≠ (bot + 1) % 16 →
          m'.read32 (slot st j + 16#64) = s1.mem.read32 (slot st j + 16#64)) →
        bot ≠ top → ringQ m' st top ((bot + 1) % 16) = p.Q.tail := by
    rcases hc with ⟨hbt, hc, -⟩ | ⟨hbt, hc, -⟩
    · refine ⟨?_, fun _ _ h => absurd hbt h⟩
      rw [hQ1, hc, hbt, ring_empty _ _ _ hR1.topLt]
      rfl
    · have h := head_tail_ring s1.mem s1.mem st top bot hR1.topLt hR1.botLt hbt (fun _ _ _ => rfl)
      refine ⟨?_, fun m' hm _ => ?_⟩
      · rw [hQ1, h.1, Option.getD_some, ← hcodeE, hc]
        apply BitVec.eq_of_toNat_eq; simp
      · rw [hQ1]
        exact (head_tail_ring s1.mem m' st top bot hR1.topLt hR1.botLt hbt hm).2
  -- the postcondition, for either run
  have post : ∀ b (s : State), S b = s → Ready env s st tb top bot → EnvOk s →
      HInv env p.L p.R p.b p.n p.t s → s.sp = s1.sp →
      s.regs.read 30#5 = 0x1002618#64 → ImageLoaded s → s.mem.read32 (st + 0x180#64) =
        BitVec.ofNat 32 top → (∀ a, stackBelow (s1.sp - 128#64) s1.sp a → IsRw s.mem a ∧ env.others a ∧
        ¬ InImage a) →
      (∀ j, j < 16 → s.mem.read32 (slot st j + 16#64) = s1.mem.read32 (slot st j + 16#64)) →
      EnvKept s (T b) ∧ (T b).dit = s.dit ∧ ImageLoaded (T b) ∧
        ErrCallPost HInv EInv env p p.Q.tail [] s (T b) ∧
        ((T b).regs.read 0).setWidth 32 = p.Q.head?.getD 0#32 := by
    intro b s hSb hR hv hHI hsp hra himg htopW hstk hcodes
    obtain ⟨hv, hstatus, htpT, hfpsr, hditT, hexcl, hos⟩ := hge.rest b
    rw [hSb] at hv hstatus htpT hfpsr hditT hexcl hos
    have hrun : s.status = .Running := by
      have := (good b).2.1; rwa [hSb] at this
    obtain ⟨M4, w4, eT, wb, wt⟩ := total b
      (by rw [hSb]; exact fun a h => (hstk a h).1)
      (by rw [hSb]; exact fun a h => (hR.stOwn.2.2.2 a h).1)
    rw [hSb] at w4 wt
    have hArw : ∀ x, stackBelow (s1.sp - 128#64) s1.sp x ∨ InRange st 400 x → IsRw s.mem x := by
      rintro x (h | h)
      · exact (hstk x h).1
      · exact (hR.stOwn.2.2.2 x h).1
    have hAimg : ImageLoaded (T b) := by
      refine imageLoaded_of himg wt ?_ hArw
      rintro x (h | h) hgot
      · exact (hstk x h).2.2 (got_image hgot)
      · exact (hR.stOwn.2.2.2 x h).2.2 (got_image hgot)
    have hmemO : ∀ a, ¬ (stackBelow (s1.sp - 128#64) s1.sp a ∨ InRange st 400 a) →
        (T b).mem.read8 a = s.mem.read8 a := wt.rd
    have notblk_static : ∀ a, ErrStatic a →
        ¬ (stackBelow (s1.sp - 128#64) s1.sp a ∨ InRange st 400 a) := by
      rintro a h (hs | hs)
      · exact (hstk a hs).2.2 (errStatic_image h)
      · exact (hR.stOwn.2.2.2 a hs).2.2 (errStatic_image h)
    have x0 : (T b).regs.read 0#5 = c := hge.x0 b
    have hkept : EnvKept s (T b) := envKept_of_wrote wt (by
      rintro a (h | h)
      · exact (hstk a h).2.2
      · exact (hR.stOwn.2.2.2 a h).2.2) htpT
    refine ⟨hkept, hditT, hAimg, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl,
      fun e he => absurd he List.not_mem_nil, ?_⟩, ?_⟩
    · refine ⟨hstatus.trans hrun, by rw [hge.pc b]; exact hra.symm, ?_, ?_, ?_⟩
      · rw [hge.sp b, hSb]
      · intro i h19 h29
        have := hge.keep b i (fun e => by subst e; exact absurd h19 (by decide)) (by omega)
        rwa [hSb] at this
      · intro i _ _
        rw [hv]
    · -- memory frame
      intro a ha
      refine ⟨wt.perm a, wt.vm a, hmemO a ?_⟩
      rintro (h | h)
      · exact ha (Or.inr (Or.inr (Or.inl (by rw [hsp]; exact subF a h))))
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (inO a (Or.inl h)))))))
    · exact fun a _ => ⟨wt.perm a, wt.vm a⟩
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · -- the representations
      simp only [if_true, List.append_nil, Nat.zero_mul, Nat.sub_zero]
      refine ⟨hH.frame env p.L p.R p.b p.n p.t s (T b) hHI ?_, ?_⟩
      · refine ⟨fun a => ⟨wt.perm a, wt.vm a⟩, fun a hl ho _ => hmemO a ?_, by rw [hos],
          by rw [hos], by unfold CpuState.physMemAvail; rw [hos], htpT⟩
        rintro (h | h)
        · rw [← hsp] at h
          exact ho ((hstk a (by rw [← hsp]; exact h)).2.1)
        · exact hl ⟨(st, 400), hOL _ (by rw [hOe]; simp), h⟩
      have mem_static : ∀ a, ErrStatic a → (T b).mem.read8 a = s.mem.read8 a :=
        fun a h => hmemO a (notblk_static a h)
      have mem_tb : ∀ a, InRange tb 40 a → (T b).mem.read8 a = s.mem.read8 a := by
        intro a h
        refine hmemO a ?_
        rintro (hs | hs)
        · exact (hR.tbOwn.2.2.2 a h).2.1 (hstk a hs).2.1
        · exact hR.apart a hs h
      refine Or.inr ?_
      -- statics and the table are not written
      have r32 : ∀ x : BitVec 64, (∀ i, i < 4 → ErrStatic (x + BitVec.ofNat 64 i)) →
          (T b).mem.read32 x = s.mem.read32 x := fun x h =>
        read32_congr (P := ErrStatic) mem_static x h
      have r64 : ∀ x : BitVec 64, (∀ i, i < 8 → ErrStatic (x + BitVec.ofNat 64 i)) →
          (T b).mem.read64 x = s.mem.read64 x := fun x h =>
        read64_congr (P := ErrStatic) mem_static x h
      have own : ∀ x n, Owned env s.mem x n → Owned env (T b).mem x n := fun x n h =>
        ⟨h.1, h.2.1, h.2.2.1, fun a ha => ⟨wt.isRw (h.2.2.2 a ha).1, (h.2.2.2 a ha).2⟩⟩
      -- the block: bytes `top`, the other entries, and the new `bottom`
      have blkr : ∀ (o n : Nat), o + n ≤ 400 → ∀ i, i < n →
          ¬ stackBelow (s1.sp - 128#64) s1.sp (st + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
        fun o n h i hi hs => blk_stack _ (sub o n h i hi) (subF _ hs)
      have m4_32 : ∀ o, o + 4 ≤ 400 → M4.read32 (st + BitVec.ofNat 64 o)
          = s.mem.read32 (st + BitVec.ofNat 64 o) := fun o h => read32_wrote w4 (blkr o 4 h)
      have m4_64 : ∀ o, o + 8 ≤ 400 → M4.read64 (st + BitVec.ofNat 64 o)
          = s.mem.read64 (st + BitVec.ofNat 64 o) := fun o h => read64_wrote w4 (blkr o 8 h)
      have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
      have e184 : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
      have esl : ∀ i c : Nat, slot st i + BitVec.ofNat 64 c = st + BitVec.ofNat 64 (24 * i + c) := eo
      have statT : Ready env (T b) st tb top (if bot = top then bot else (bot + 1) % 16) →
          ringQ (T b).mem st top (if bot = top then bot else (bot + 1) % 16) = p.Q.tail →
          ∃ st' tb' top' bot', p.O = [(st', 400), (tb', 40)] ∧ Ready env (T b) st' tb' top' bot' ∧
            p.Q.tail = ringQ (T b).mem st' top' bot' :=
        fun h1 h2 => ⟨st, tb, top, _, hOe, h1, h2.symm⟩
      have top4 : (T b).mem.read32 (st + 0x180#64) = BitVec.ofNat 32 top := by
        rw [eT, e180]
        rcases hc with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact (m4_32 384 (by omega)).trans (e180 ▸ htopW)
        · rw [(getW_read M4 st _ 384 4 hj (by omega) (by omega) (by omega)).1 rfl,
            m4_32 384 (by omega)]
          exact e180 ▸ htopW
      have bot4 : (T b).mem.read32 (st + 0x184#64)
          = BitVec.ofNat 32 (if bot = top then bot else (bot + 1) % 16) := by
        rw [eT]
        rcases hc with ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩
        · rw [if_pos h, id, e184, m4_32 388 (by omega), ← e184]
          exact hR.botW
        · rw [if_neg h, getW_bot]
      have data' : ∀ i, i < 16 → (T b).mem.read64 (slot st i + 8#64) = 0#64 := by
        intro i hi
        have hs : slot st i + 8#64 = st + BitVec.ofNat 64 (24 * i + 8) := esl i 8
        rw [eT]
        rcases hc with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · rw [id, hs, m4_64 _ (by omega), ← hs]
          exact hR.data i hi
        · by_cases hij : i = (bot + 1) % 16
          · rw [hij, getW_data _ _ _ hj]
          · rw [hs, (getW_read M4 st _ (24 * i + 8) 8 hj (by omega) (by omega) (by omega)).2 rfl,
              m4_64 _ (by omega), ← hs]
            exact hR.data i hi
      have code' : bot ≠ top → ∀ i, i < 16 → i ≠ (bot + 1) % 16 →
          (T b).mem.read32 (slot st i + 16#64) = s1.mem.read32 (slot st i + 16#64) := by
        intro hne i hi hij
        have hs : slot st i + 16#64 = st + BitVec.ofNat 64 (24 * i + 16) := esl i 16
        rw [eT]
        rcases hc with ⟨h, -, -⟩ | ⟨-, -, rfl⟩
        · exact absurd h hne
        · rw [← hcodes i hi, hs,
            (getW_read M4 st _ (24 * i + 16) 4 hj (by omega) (by omega) (by omega)).1 rfl,
            m4_32 _ (by omega)]
      refine statT ⟨?_, ?_, ?_, ?_, ?_, ?_, own _ _ hR.stOwn, own _ _ hR.tbOwn, hR.apart,
        hR.topLt, ?_, top4, bot4, data', ?_⟩ ?_
      · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact hR.once
      · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact hR.created
      · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact hR.key
      · rw [r64 _ es_tsd]; exact hR.tsd
      · rw [r64 _ es_musl]; exact hR.tsd0
      · rw [read64_congr (P := InRange tb 40) mem_tb tb
          (fun i hi => inRange_add tb 40 i htb64 (by omega))]
        exact hR.tab0
      · split
        · exact hR.botLt
        · exact hj
      · have e188 : st + 0x188#64 = st + BitVec.ofNat 64 392 := rfl
        rw [eT, e188]
        rcases hc with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact (m4_64 392 (by omega)).trans (e188 ▸ hR.toFree)
        · rw [(getW_read M4 st _ 392 8 hj (by omega) (by omega) (by omega)).2 rfl,
            m4_64 392 (by omega)]
          exact e188 ▸ hR.toFree
      · by_cases h : bot = top
        · rw [if_pos h, hQ1, h, ring_empty _ _ _ hR1.topLt, ring_empty _ _ _ hR1.topLt]
          rfl
        · rw [if_neg h]
          exact hQhead.2 _ (code' h) h
    · show ((T b).regs.read 0#5).setWidth 32 = _
      rw [x0, hQhead.1]
  refine ⟨T false, T true, tr false, tr true, r1, r2, c1, c2, heqv, ?_⟩
  have p1 := post false s1 S1 hR1 henv1 hH1 rfl hra1 hi1 hR1.topW
    (fun a h => ⟨(hstk1 a (subF a h)).1, hoth1 a (subF a h), (hstk1 a (subF a h)).2⟩)
    (fun _ _ => rfl)
  have p2 := post true s2 S2 hR2 henv2 hH2 lsp.symm hra2 hi2 hR2.topW
    (fun a h => ⟨(hstk2 a (lsp ▸ subF a h)).1, hoth1 a (subF a h),
      (hstk2 a (lsp ▸ subF a h)).2⟩) (fun j hj => by
      have e : slot st j + 16#64 = st + BitVec.ofNat 64 (24 * j + 16) := eo j 16
      rw [e]; exact (rd32 _ (by omega)).symm)
  refine ⟨p1.2.2.1, p2.2.2.1, [], ?_, ⟨p1.1, p1.2.1, p1.2.2.2⟩, ⟨p2.1, p2.2.1, p2.2.2.2⟩⟩
  -- low equivalence at the return
  have rest1 := hge.rest false
  have rest2 := hge.rest true
  rw [S1] at rest1
  rw [S2] at rest2
  obtain ⟨v1, st1', tp1, fp1, d1, ex1, os1⟩ := rest1
  obtain ⟨v2, st2', tp2, fp2, d2, ex2, os2⟩ := rest2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : ¬ (p.sec.regs i ∨ (i.toNat ≤ 18 ∧ ¬ i = 0#5)) := hi
    by_cases h0 : i = 0#5
    · subst h0
      rw [hge.x0 false, hge.x0 true]
    · have h18 : 18 < i.toNat := Nat.lt_of_not_le fun h => hi' (Or.inr ⟨h, h0⟩)
      rw [hge.keep false i h0 h18, hge.keep true i h0 h18, S1, S2]
      exact lreg i (fun h => hi' (Or.inl h))
  · intro i hi
    rw [v1, v2]
    exact lvl i (fun h => hi (Or.inl h))
  · exact fun i hi => absurd trivial hi
  · exact fun h => absurd trivial h
  · intro a; rw [wt1.perm a, wt2.perm a]; exact lperm a
  · intro a; rw [wt1.vm a, wt2.vm a]; exact lvm a
  · intro a ha
    have ha' : ¬ (p.sec.mem a ∨ stackBelow p.stackLo s1.sp a) := ha
    rw [e41, e42]
    refine same _ _ _ ?_
    rw [w41.rd a (fun h => ha' (Or.inr (subF a h))), w42.rd a (fun h => ha' (Or.inr (subF a h)))]
    exact lmem a (fun h => ha' (Or.inl h))
  · rw [hge.sp false, hge.sp true, S1, S2]; exact lsp
  · rw [hge.pc false, hge.pc true]
  · rw [tp1, tp2]; exact ltp
  · rw [fp1, fp2]; exact lfpsr
  · rw [d1, d2]; exact ldit
  · rw [ex1, ex2]; exact lexcl
  · rw [st1', st2']; exact lst
  · rw [os1, os2]; exact los

end Q793
end

section
/-!
# q771: `ERR_clear_error` after the first use, in lockstep

Sixteen identical blocks, each loading the next data pointer, zeroing the previous entry and calling
`free(NULL)`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- Zero the three words of the entry at `x`. -/
def zslot (m : Memory) (x : BitVec 64) : Memory :=
  ((m.write64 x 0#64).write64 (x + 8#64) 0#64).write64 (x + 16#64) 0#64

/-- The first `n` entries zeroed. -/
def zN (m : Memory) (st : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => zslot (zN m st n) (slot st n)

/-- All block writes of `ERR_clear_error`. -/
def clearW (st : BitVec 64) (m : Memory) : Memory :=
  ((zN m st 16).write64 (st + 0x180#64) 0#64).write64 (st + 0x180#64 + 8#64) 0#64

theorem slot_add (st : BitVec 64) (j c : Nat) :
    slot st j + BitVec.ofNat 64 c = st + BitVec.ofNat 64 (24 * j + c) := by
  unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem zslot_read64 (m : Memory) (st : BitVec 64) (j o : Nat) (hj : j < 16)
    (h : o + 8 ≤ 24 * j ∨ 24 * j + 24 ≤ o) (ho : o + 8 ≤ 400) :
    (zslot m (slot st j)).read64 (st + BitVec.ofNat 64 o) = m.read64 (st + BitVec.ofNat 64 o) := by
  have e0 : slot st j = st + BitVec.ofNat 64 (24 * j) := rfl
  have e8 : slot st j + 8#64 = st + BitVec.ofNat 64 (24 * j + 8) := slot_add st j 8
  have e16 : slot st j + 16#64 = st + BitVec.ofNat 64 (24 * j + 16) := slot_add st j 16
  unfold zslot
  rw [e8, e16, e0,
    read64_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read64_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read64_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega))]

theorem zN_read64 (m : Memory) (st : BitVec 64) (n o : Nat) (hn : n ≤ 16) (h : 24 * n ≤ o)
    (ho : o + 8 ≤ 400) :
    (zN m st n).read64 (st + BitVec.ofNat 64 o) = m.read64 (st + BitVec.ofNat 64 o) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold zN
    rw [zslot_read64 _ st n o (by omega) (by omega) ho]
    exact ih (by omega) (by omega)

theorem zN_data (m : Memory) (st : BitVec 64) (n i : Nat) (hn : n ≤ 16) (hi : i < n) :
    (zN m st n).read64 (slot st i + 8#64) = 0#64 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : slot st i + 8#64 = st + BitVec.ofNat 64 (24 * i + 8) := slot_add st i 8
    unfold zN
    by_cases h : i = n
    · subst h
      have e0 : slot st i = st + BitVec.ofNat 64 (24 * i) := rfl
      have e16 : slot st i + 16#64 = st + BitVec.ofNat 64 (24 * i + 16) := slot_add st i 16
      unfold zslot
      rw [e16, e, read64_write64_apart _ _ _ _
        (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)), read64_write64_same]
    · rw [e, zslot_read64 _ st n _ (by omega) (by omega) (by omega), ← e]
      exact ih (by omega) (by omega)

/-- `slot st i`'s three words are inside the block. -/
theorem slot_sub (st : BitVec 64) (i c : Nat) (hst : st.toNat + 400 < 2 ^ 64) (hi : i < 16)
    (hc : c + 8 ≤ 24) : InSet (InRange st 400) (slot st i + BitVec.ofNat 64 c) 8 := by
  rw [slot_add]; exact sub_range st 400 _ 8 hst (by omega)

theorem zslot_wrote {A : BitVec 64 → Prop} {m : Memory} {x : BitVec 64}
    (h0 : InSet A x 8) (h8 : InSet A (x + 8#64) 8) (h16 : InSet A (x + 16#64) 8)
    (r0 : RwN m x 8) (r8 : RwN m (x + 8#64) 8) (r16 : RwN m (x + 16#64) 8) :
    Wrote A m (zslot m x) := by
  have w1 : Wrote A m (m.write64 x 0#64) := Wrote.w64 _ h0 r0
  have w2 := w1.trans (Wrote.w64 0#64 h8 (w1.rwN r8))
  exact w2.trans (Wrote.w64 0#64 h16 (w2.rwN r16))

theorem zslot_code {m : Memory} {x : BitVec 64} (h : Code m)
    (r0 : RwN m x 8) (r8 : RwN m (x + 8#64) 8) (r16 : RwN m (x + 16#64) 8) : Code (zslot m x) :=
  code_write64 _ (code_write64 _ (code_write64 _ h r0) (rwN_write64 _ _ r8))
    (rwN_write64 _ _ (rwN_write64 _ _ r16))

theorem zN_wrote {m : Memory} {st : BitVec 64} (hst : st.toNat + 400 < 2 ^ 64)
    (hrw : ∀ a, InRange st 400 a → IsRw m a) (n : Nat) (hn : n ≤ 16) :
    Wrote (InRange st 400) m (zN m st n) := by
  induction n with
  | zero => exact Wrote.refl _ _
  | succ n ih =>
    have w := ih (by omega)
    have s0 : InSet (InRange st 400) (slot st n) 8 := by
      have h := slot_sub st n 0 hst (by omega) (by omega)
      rwa [BitVec.add_zero] at h
    have s8 : InSet (InRange st 400) (slot st n + 8#64) 8 := slot_sub st n 8 hst (by omega) (by omega)
    have s16 : InSet (InRange st 400) (slot st n + 16#64) 8 :=
      slot_sub st n 16 hst (by omega) (by omega)
    have r : ∀ x, InSet (InRange st 400) x 8 → RwN (zN m st n) x 8 :=
      fun x h => w.rwN (fun i hi => hrw _ (h i hi))
    exact w.trans (zslot_wrote s0 s8 s16 (r _ s0) (r _ s8) (r _ s16))

theorem zN_code {m : Memory} {st : BitVec 64} (hst : st.toNat + 400 < 2 ^ 64)
    (hrw : ∀ a, InRange st 400 a → IsRw m a) (h : Code m) (n : Nat) (hn : n ≤ 16) :
    Code (zN m st n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have w := zN_wrote hst hrw n (by omega)
    have r : ∀ x, InSet (InRange st 400) x 8 → RwN (zN m st n) x 8 :=
      fun x h => w.rwN (fun i hi => hrw _ (h i hi))
    have s0 : InSet (InRange st 400) (slot st n) 8 := by
      have h := slot_sub st n 0 hst (by omega) (by omega)
      rwa [BitVec.add_zero] at h
    exact zslot_code (ih (by omega)) (r _ s0) (r _ (slot_sub st n 8 hst (by omega) (by omega)))
      (r _ (slot_sub st n 16 hst (by omega) (by omega)))

/-- `free(NULL)`: `b __libc_free; cbz x0; ret`. -/
theorem freeNull (ret : BitVec 64) (hg : Good S) (hpc : ∀ b, (S b).pc = 0x100b318#64)
    (hra : ∀ b, qcode ((s₀ b).regs.read 30) = false)
    (h0 : ∀ b, (S b).regs.read 0#5 = 0#64) (h30 : ∀ b, (S b).regs.read 30#5 = ret)
    (h : Reach k s₀ (fun b => { S b with pc := ret }) Q) : Reach k s₀ S Q := by
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (s₀ b).regs.read 30 :=
    fun pc hq b => ne_ra (hra b) hq
  refine stepA 0x100b318#64 41752 (.b 0x4b8#64) (fun _ s => { s with pc := 0x100b7d0#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.setPC, hpc b]
  refine stepA 0x100b7d0#64 42960 (.cbz .W64 false (.gpr 0#5) 0x358#64)
    (fun _ s => { s with pc := 0x100bb28#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, h0 b]
  refine stepA 0x100bb28#64 43816 (.ret (.gpr 30#5)) (fun _ s => { s with pc := ret })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) h
  simp [execInstPure, CpuState.readReg64, CpuState.setPC, h30 b]

/-- One of the sixteen blocks, at `pcv`: `ldr x0,[x19,#c1]; stp xzr,xzr,[x19,#c2];
str xzr,[x19,#c3]; bl free`. It zeroes entry `j`. -/
theorem clearBlock (pcv : BitVec 64) (o j : Nat) (c1 c2 c3 off : BitVec 64)
    (S0 : Bool → State) (R : Bool → RegFile) (M : Bool → Memory) (st : BitVec 64)
    (hd1 : decode (word o) = some (.ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 19#5) c1)))
    (hd2 : decode (word (o + 4)) = some (.stp .W64 .xzr .xzr (.Offset (.gpr 19#5) c2)))
    (hd3 : decode (word (o + 8)) = some (.str .X64 .xzr (.Offset (.gpr 19#5) c3)))
    (hd4 : decode (word (o + 12)) = some (.bl off))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 16 ≤ 0xe000) (h4 : o % 4 = 0)
    (hq : qcode pcv = true ∧ qcode (pcv + 4#64) = true ∧ qcode (pcv + 4#64 + 4#64) = true ∧
      qcode (pcv + 4#64 + 4#64 + 4#64) = true)
    (hoff : pcv + 4#64 + 4#64 + 4#64 + off = 0x100b318#64)
    (hj : j < 16) (hc1 : c1 = BitVec.ofNat 64 (24 * (j + 1) + 8))
    (hc2 : c2 = BitVec.ofNat 64 (24 * j)) (hc3 : c3 = BitVec.ofNat 64 (24 * j + 16))
    (hst : st.toNat + 400 < 2 ^ 64)
    (hS0 : ∀ b, (S0 b).status = .Running ∧ (S0 b).dit = true)
    (hra : ∀ b, qcode ((s₀ b).regs.read 30) = false)
    (hR : ∀ b, (R b).read 19#5 = st)
    (hrw : ∀ b a, InRange st 400 a → IsRw (M b) a)
    (hcode : ∀ b, Code (M b))
    (h0 : ∀ b, (M b).read64 (st + c1) = 0#64)
    (h : ∀ R' : Bool → RegFile, (∀ b, (R' b).read 0#5 = 0#64) →
      (∀ b i, i ≠ 0#5 → i ≠ 30#5 → (R' b).read i = (R b).read i) →
      Reach k s₀ (fun b => { S0 b with
        regs := R' b, pc := pcv + 4#64 + 4#64 + 4#64 + 4#64, mem := zN (M b) st (j + 1) }) Q) :
    Reach k s₀ (fun b => { S0 b with regs := R b, pc := pcv, mem := zN (M b) st j }) Q := by
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (s₀ b).regs.read 30 :=
    fun pc hq b => ne_ra (hra b) hq
  have good : ∀ (R : Bool → RegFile) (pc : BitVec 64) (m : Bool → Memory), (∀ b, Code (m b)) →
      Good (fun b => { S0 b with regs := R b, pc := pc, mem := m b }) :=
    fun R pc m hc b => ⟨hc b, (hS0 b).1, (hS0 b).2⟩
  have codej : ∀ b, Code (zN (M b) st j) :=
    fun b => zN_code hst (hrw b) (hcode b) j (by omega)
  have wj : ∀ b, Wrote (InRange st 400) (M b) (zN (M b) st j) :=
    fun b => zN_wrote hst (hrw b) j (by omega)
  have rwj : ∀ b (c : Nat), c + 8 ≤ 400 → RwN (zN (M b) st j) (st + BitVec.ofNat 64 c) 8 :=
    fun b c hc => (wj b).rwN (fun i hi => hrw b _ (sub_range st 400 c 8 hst hc i hi))
  have e0 : slot st j = st + c2 := by rw [hc2]; rfl
  have e8 : slot st j + 8#64 = st + BitVec.ofNat 64 (24 * j + 8) := slot_add st j 8
  have e16 : slot st j + 16#64 = st + c3 := by rw [hc3]; exact slot_add st j 16
  have r0 : ∀ b, RwN (zN (M b) st j) (slot st j) 8 := fun b => rwj b (24 * j) (by omega)
  have r8 : ∀ b, RwN (zN (M b) st j) (slot st j + 8#64) 8 := fun b => by
    rw [e8]; exact rwj b _ (by omega)
  have r16 : ∀ b, RwN (zN (M b) st j) (slot st j + 16#64) 8 := fun b => by
    rw [slot_add st j 16]; exact rwj b _ (by omega)
  -- ldr x0, [x19, #c1]
  refine stepLdr pcv o .W64 .X64 0#5 (.Offset (.gpr 19#5) c1) (st + c1) (fun _ => 0#64)
    hd1 ha (by omega) h4 rfl (good R pcv _ codej) (fun _ => rfl) (hne _ hq.1) (fun _ => rfl)
    (fun b => ?_) (fun b => by rw [hc1]; exact rwj b _ (by omega)) (fun b => ?_) ?_ (qcode_not_main hq.1)
  · show ((R b).read 19#5 + c1, none) = (st + c1, none)
    rw [hR b]
  · show (zN (M b) st j).read64 (st + c1) = 0#64
    have e := zN_read64 (M b) st j (24 * (j + 1) + 8) (by omega) (by omega) (by omega)
    rw [← hc1] at e
    rw [e]; exact h0 b
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (R b).write 0#5 0#64 := ⟨_, rfl⟩
  have eR1 : ∀ b, (R b).write 0#5 0#64 = R1 b := fun b => by rw [hR1]
  simp only [eR1]
  have h19 : ∀ b, (R1 b).read 19#5 = st := fun b => by
    rw [← eR1, rd_write, if_neg (by decide)]; exact hR b
  -- stp xzr, xzr, [x19, #c2]
  refine stepStp (pcv + 4#64) (o + 4) .xzr .xzr (.Offset (.gpr 19#5) c2) (slot st j)
    (fun _ => 0#64) (fun _ => 0#64) hd2 (by rw [ha]; apply BitVec.eq_of_toNat_eq; simp; omega)
    (by omega) (by omega) (good R1 _ _ codej) (fun _ => rfl) (hne _ hq.2.1) (fun _ => rfl)
    (fun b => ?_) r0 r8 (fun _ => rfl) (fun _ => rfl) ?_ (qcode_not_main hq.2.1)
  · show ((R1 b).read 19#5 + c2, none) = (slot st j, none)
    rw [h19 b, e0]
  have c2' : ∀ b, Code (((zN (M b) st j).write64 (slot st j) 0#64).write64 (slot st j + 8#64)
      0#64) := fun b =>
    code_write64 _ (code_write64 _ (codej b) (r0 b)) (rwN_write64 _ _ (r8 b))
  -- str xzr, [x19, #c3]
  refine stepStr (pcv + 4#64 + 4#64) (o + 8) .X64 .xzr (.Offset (.gpr 19#5) c3)
    (slot st j + 16#64) (fun _ => 0#64) hd3
    (by rw [ha]; apply BitVec.eq_of_toNat_eq; simp; omega)
    (by omega) (by omega) (good R1 _ _ c2') (fun _ => rfl) (hne _ hq.2.2.1) (fun _ => rfl)
    (fun b => ?_) (fun b => rwN_write64 _ _ (rwN_write64 _ _ (r16 b))) (fun _ => rfl) ?_
    (qcode_not_main hq.2.2.1)
  · show ((R1 b).read 19#5 + c3, none) = (slot st j + 16#64, none)
    rw [h19 b, e16]
  have eW : ∀ b, (((zN (M b) st j).write64 (slot st j) 0#64).write64 (slot st j + 8#64)
      0#64).write64 (slot st j + 16#64) 0#64 = zN (M b) st (j + 1) := fun _ => rfl
  dsimp only [Mem.writeSized]
  simp only [eW]
  have code' : ∀ b, Code (zN (M b) st (j + 1)) :=
    fun b => zN_code hst (hrw b) (hcode b) (j + 1) (by omega)
  -- bl free
  obtain ⟨ret, hret⟩ : ∃ r, r = pcv + 4#64 + 4#64 + 4#64 + 4#64 := ⟨_, rfl⟩
  refine stepA (pcv + 4#64 + 4#64 + 4#64) (o + 12) (.bl off)
    (fun _ s => { s with regs := s.regs.write 30#5 ret, pc := 0x100b318#64 })
    hd4 (by rw [ha]; apply BitVec.eq_of_toNat_eq; simp; omega)
    (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) (good R1 _ _ code') (fun _ => rfl)
    (hne _ hq.2.2.2) (fun b => ?_) ?_ (qcode_not_main hq.2.2.2)
  · simp [execInstPure, CpuState.writeReg64, CpuState.setPC, hoff, hret]
  refine freeNull ret (good (fun b => (R1 b).write 30#5 ret) _ _ code') (fun _ => rfl) hra
    (fun b => ?_) (fun b => ?_) ?_
  · show ((R1 b).write 30#5 ret).read 0#5 = 0#64
    rw [rd_write, if_neg (by decide), ← eR1, rd_write, if_pos rfl]
  · show ((R1 b).write 30#5 ret).read 30#5 = ret
    rw [rd_write, if_pos rfl]
  rw [hret]
  refine h (fun b => (R1 b).write 30#5 (pcv + 4#64 + 4#64 + 4#64 + 4#64)) (fun b => ?_)
    (fun b i h0 h30 => ?_)
  · rw [rd_write, if_neg (by decide), ← eR1, rd_write, if_pos rfl]
  · rw [rd_write, if_neg h30, ← eR1, rd_write, if_neg h0]

end Q793
end

section
open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793

/-- What the run of `ERR_clear_error` establishes about each final state `T b`. -/
structure ClearEnd (S : Bool → State) (A : BitVec 64 → Prop) (st ret : BitVec 64)
    (T : Bool → State) : Prop where
  pc : ∀ b, (T b).pc = ret
  sp : ∀ b, (T b).sp = (S b).sp
  x0 : ∀ b, (T b).regs.read 0#5 = 0#64
  keep : ∀ b (i : BitVec 5), i ≠ 0#5 → 18 < i.toNat → (T b).regs.read i = (S b).regs.read i
  mem : ∀ b, ∃ M4, Wrote A (S b).mem M4 ∧ (T b).mem = clearW st M4
  rest : ∀ b, (T b).vregs = (S b).vregs ∧ (T b).status = (S b).status ∧
    (T b).tpidrEl0 = (S b).tpidrEl0 ∧ (T b).fpsr = (S b).fpsr ∧ (T b).dit = (S b).dit ∧
    (T b).exclFails = (S b).exclFails ∧ (T b).os = (S b).os

attribute [local irreducible] Mem.write64 Mem.write32 Mem.read64 Mem.read32 zN in
set_option maxHeartbeats 1000000 in
theorem clear_exec {k : State → State} (S : Bool → State) (sp tp st tb lo ret : BitVec 64)
    (hg : Good S) (hpc : ∀ b, (S b).pc = 0x1004dd4#64) (hsp : ∀ b, (S b).sp = sp)
    (hal : sp.toNat % 16 = 0) (hlo : lo.toNat + 128 ≤ sp.toNat)
    (htp : ∀ b, (S b).tpidrEl0 = tp) (hret : ∀ b, (S b).regs.read 30#5 = ret)
    (hq : qcode ret = false)
    (hst : ∀ b, Statics (S b).mem tp st tb)
    (hstk : ∀ b a, stackBelow lo sp a → IsRw (S b).mem a)
    (hap : StackApart (stackBelow lo sp) tp tb) (hstne : st ≠ 0#64)
    (hbl : ∀ a, InRange st 400 a → ¬ stackBelow lo sp a)
    (hblrw : ∀ b a, InRange st 400 a → IsRw (S b).mem a) (hst64 : st.toNat + 400 < 2 ^ 64)
    (hdata : ∀ b j, j < 16 → (S b).mem.read64 (slot st j + 8#64) = 0#64)
    (hfree : ∀ b, (S b).mem.read64 (st + 0x188#64) = 0#64)
    (Q : (Bool → State) → Prop)
    (hQ : ∀ T, ClearEnd S (stackBelow lo sp) st ret T → Q T) :
    Reach k S S Q := by
  have hqS : ∀ b, qcode ((S b).regs.read 30) = false := fun b => by
    show qcode ((S b).regs.read 30#5) = false; rw [hret b]; exact hq
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (S b).regs.read 30 :=
    fun pc h b => ne_ra (hqS b) h
  obtain ⟨spa, hspa⟩ : ∃ spa, spa = sp - 32#64 := ⟨_, rfl⟩
  have espa : sp + 0xffffffffffffffe0#64 = spa := by rw [hspa]; bv_omega
  have alspa : (spa &&& 0xf#64 == 0#64) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [hspa, BitVec.toNat_and,
      show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := sp.isLt
    omega
  have hA32 : InSet (stackBelow lo sp) spa 32 :=
    inSet_stack lo sp _ 32 32 hspa (by omega) (by omega) hlo
  have hB32 : InSet (stackBelow lo sp) (spa - 32#64) 32 :=
    inSet_stack lo sp _ 64 32 (by rw [hspa]; bv_omega) (by omega) (by omega) hlo
  have r32 : ∀ b, RwN (S b).mem spa 32 := fun b i hi => hstk b _ (hA32 i hi)
  have rB : ∀ b, RwN (S b).mem (spa - 32#64) 32 := fun b i hi => hstk b _ (hB32 i hi)
  have sl : ∀ (b : Bool) (c : Nat), c + 8 ≤ 32 → RwN (S b).mem (spa + BitVec.ofNat 64 c) 8 :=
    fun b c hc i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact r32 b _ (by omega)
  have sl0 : ∀ b, RwN (S b).mem spa 8 := fun b i hi => r32 b i (by omega)
  have sl8 : ∀ b, RwN (S b).mem (spa + 8#64) 8 := fun b => sl b 8 (by omega)
  have sl16 : ∀ b, RwN (S b).mem (spa + 16#64) 8 := fun b => sl b 16 (by omega)
  -- stp x29, x30, [sp, #-32]!
  refine stepStpPre 0x1004dd4#64 15828 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64 sp
    (fun b => (S b).regs.read 29#5) (fun _ => ret) rfl rfl (by decide) (by decide) hg hpc
    (hne _ (by decide)) hsp (fun b => ?_) (fun b => by rw [espa]; exact sl0 b)
    (fun b => by rw [espa]; exact sl8 b) (fun _ => rfl) hret ?_ (by bv_omega)
  · show ((S b).sp &&& 0xf#64 == 0#64) = true
    rw [hsp b]
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,
      show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using hal
  simp only [espa]
  have c1 : ∀ b, Code (((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64) ret) :=
    fun b => code_write64 _ (code_write64 _ (hg b).1 (sl0 b)) (rwN_write64 _ _ (sl8 b))
  have hg1 : Good (fun b => { S b with
      mem := ((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64) ret,
      sp := spa, pc := 0x1004dd4#64 + 4#64 }) :=
    fun b => ⟨c1 b, (hg b).2.1, (hg b).2.2⟩
  dsimp only [BitVec.reduceAdd]
  -- mov w0, wzr
  refine stepA 0x1004dd8#64 15832 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg1 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32]
  dsimp only [BitVec.reduceAdd]
  -- str x19, [sp, #16]
  refine stepStr 0x1004ddc#64 15836 .X64 (.gpr 19#5) (.Offset .sp 0x10#64) (spa + 16#64)
    (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide)
    (fun b => ⟨c1 b, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun b => alspa)
    (fun b => rfl) (fun b => rwN_write64 _ _ (rwN_write64 _ _ (sl16 b))) (fun _ => rfl) ?_
  dsimp only [BitVec.reduceAdd, Mem.writeSized]
  have c2 : ∀ b, Code ((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
      ret).write64 (spa + 16#64) ((S b).regs.read 19#5)) :=
    fun b => code_write64 _ (c1 b) (rwN_write64 _ _ (rwN_write64 _ _ (sl16 b)))
  have good2 : ∀ (R : Bool → RegFile) (pc : BitVec 64), Good (fun b => { S b with
      regs := R b, sp := spa, pc := pc,
      mem := (((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
        ret).write64 (spa + 16#64) ((S b).regs.read 19#5) }) :=
    fun R pc b => ⟨c2 b, (hg b).2.1, (hg b).2.2⟩
  -- mov x29, sp
  refine stepA 0x1004de0#64 15840 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ s => { s with regs := s.regs.write 29#5 spa, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg64, evalAddSub,
      AddWithCarry64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
    try bv_omega
  dsimp only [BitVec.reduceAdd]
  -- bl CRYPTO_get_thread_local
  refine stepA 0x1004de4#64 15844 (.bl 0x18e0#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004de8#64, pc := 0x10066c4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _) (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  have wf : ∀ b, Wrote (stackBelow lo sp) (S b).mem
      ((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64) ret).write64
        (spa + 16#64) ((S b).regs.read 19#5)) := by
    intro b
    have sub : ∀ (c : BitVec 64) (o : Nat), c = spa + BitVec.ofNat 64 o → o + 8 ≤ 32 →
        InSet (stackBelow lo sp) c 8 := by
      intro c o e h i hi
      rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA32 _ (by omega)
    have w1 : Wrote (stackBelow lo sp) (S b).mem ((S b).mem.write64 spa ((S b).regs.read 29#5)) :=
      Wrote.w64 _ (sub _ 0 (BitVec.add_zero _).symm (by omega)) (sl0 b)
    have w2 := w1.trans (Wrote.w64 ret (sub _ 8 rfl (by omega)) (w1.rwN (sl8 b)))
    exact w2.trans (Wrote.w64 _ (sub _ 16 rfl (by omega)) (w2.rwN (sl16 b)))
  have hstat : ∀ (m m' : Memory), Statics m tp st tb → Wrote (stackBelow lo sp) m m' →
      Statics m' tp st tb := by
    intro m m' h w
    exact ⟨(read32_wrote w hap.once).trans h.once, (read32_wrote w hap.created).trans h.created,
      (read32_wrote w hap.key).trans h.key, (read64_wrote w hap.tsd).trans h.tsd,
      (read64_wrote w hap.tsd0).trans h.tsd0, (read64_wrote w hap.tab0).trans h.tab0, h.tbne,
      w.rwN h.rOnce, w.rwN h.rCreated, w.rwN h.rKey, w.rwN h.rTsd, w.rwN h.rTsd0, w.rwN h.rTab⟩
  refine getTL spa tp st tb 0x1004de8#64 (fun b => (S b).regs.read 19#5) (fun _ => spa)
    (stackBelow lo sp) (good2 _ _) hqS
    (fun _ => rfl) (fun _ => rfl)
    (by rw [hspa, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := sp.isLt; omega)
    (by rw [hspa, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := sp.isLt; omega)
    htp (fun b => by simp [rd_write]) (fun b => by simp [rd_write])
    (fun b => by simp [rd_write]) (fun b => by simp [rd_write])
    (fun b => hstat _ _ (hst b) (wf b)) (fun b => (wf b).rwN (rB b)) hB32 hap ?_
  intro R P hR0 hR
  obtain ⟨M4, hM4⟩ : ∃ M4 : Bool → Memory, M4 = fun b =>
      (((((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64) ret).write64
        (spa + 16#64) ((S b).regs.read 19#5)).write64 (spa - 32#64) spa).write64
        (spa - 24#64) 0x1004de8#64).write64 (spa - 16#64) ((S b).regs.read 19#5)) := ⟨_, rfl⟩
  have em : ∀ b, (((((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
      ret).write64 (spa + 16#64) ((S b).regs.read 19#5)).write64 (spa - 32#64) spa).write64
      (spa - 24#64) 0x1004de8#64).write64 (spa - 16#64) ((S b).regs.read 19#5)) = M4 b := by
    intro b; rw [hM4]
  simp only [em]
  have e24 : spa - 24#64 = spa - 32#64 + BitVec.ofNat 64 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have e16 : spa - 16#64 = spa - 32#64 + BitVec.ofNat 64 16 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have subB : ∀ (c : BitVec 64) (o : Nat), c = spa - 32#64 + BitVec.ofNat 64 o → o + 8 ≤ 32 →
      InSet (stackBelow lo sp) c 8 ∧ ∀ b, RwN (S b).mem c 8 := by
    intro c o e h
    refine ⟨fun i hi => ?_, fun b i hi => ?_⟩
    · rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hB32 _ (by omega)
    · rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]; exact rB b _ (by omega)
  have s32 := subB (spa - 32#64) 0 (BitVec.add_zero _).symm (by omega)
  have s24 := subB (spa - 24#64) 8 e24 (by omega)
  have s16 := subB (spa - 16#64) 16 e16 (by omega)
  have w4c : ∀ b, Wrote (stackBelow lo sp) (S b).mem (M4 b) ∧ Code (M4 b) := by
    intro b
    rw [← em b]
    have w0 := wf b
    have a1 := w0.trans (Wrote.w64 spa s32.1 (w0.rwN (s32.2 b)))
    have b1 := code_write64 spa (c2 b) (w0.rwN (s32.2 b))
    have a2 := a1.trans (Wrote.w64 0x1004de8#64 s24.1 (a1.rwN (s24.2 b)))
    have b2 := code_write64 0x1004de8#64 b1 (a1.rwN (s24.2 b))
    have a3 := a2.trans (Wrote.w64 ((S b).regs.read 19#5) s16.1 (a2.rwN (s16.2 b)))
    have b3 := code_write64 ((S b).regs.read 19#5) b2 (a2.rwN (s16.2 b))
    exact ⟨a3, b3⟩
  have w4 : ∀ b, Wrote (stackBelow lo sp) (S b).mem (M4 b) := fun b => (w4c b).1
  have codeM : ∀ b, Code (M4 b) := fun b => (w4c b).2
  obtain ⟨S0, hS0⟩ : ∃ S0 : Bool → State, S0 = fun b =>
      { S b with sp := spa, tpidrEl0 := tp, pstate := P b } := ⟨_, rfl⟩
  have hS0g : ∀ b, (S0 b).status = .Running ∧ (S0 b).dit = true := fun b => by
    rw [hS0]; exact ⟨(hg b).2.1, (hg b).2.2⟩
  have goodS0 : ∀ (R : Bool → RegFile) (pc : BitVec 64) (m : Bool → Memory), (∀ b, Code (m b)) →
      Good (fun b => { S0 b with regs := R b, pc := pc, mem := m b }) :=
    fun R pc m hc b => ⟨hc b, (hS0g b).1, (hS0g b).2⟩
  have eS : ∀ (R : Bool → RegFile) (pc : BitVec 64),
      (fun b => { S b with
        regs := R b, sp := spa, pstate := P b, pc := pc,
        tpidrEl0 := tp, mem := M4 b })
      = fun b => { S0 b with regs := R b, pc := pc, mem := M4 b } := by
    intro R pc; rw [hS0]
  rw [eS]
  -- mov x19, x0
  refine stepA 0x1004de8#64 15848 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 19#5 st, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (goodS0 _ _ _ codeM)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      hR0 b]
  dsimp only [BitVec.reduceAdd]
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (R b).write 19#5 st := ⟨_, rfl⟩
  have eR1 : ∀ b, (R b).write 19#5 st = R1 b := fun b => by rw [hR1]
  simp only [eR1]
  have h19 : ∀ b, (R1 b).read 19#5 = st := fun b => by rw [← eR1, rd_write, if_pos rfl]
  have h0R : ∀ b, (R1 b).read 0#5 = st := fun b => by
    rw [← eR1, rd_write, if_neg (by decide)]; exact hR0 b
  -- cbz x0 (not taken)
  refine stepA 0x1004dec#64 15852 (.cbz .W64 false (.gpr 0#5) 0x11c#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (goodS0 _ _ _ codeM)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, h0R b, beq_false_of_ne hstne,
      CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  -- the block, through the stack writes
  have blk : ∀ (o n : Nat), o + n ≤ 400 → InSet (InRange st 400) (st + BitVec.ofNat 64 o) n :=
    fun o n h => sub_range st 400 o n hst64 h
  have blkns : ∀ (o n : Nat), o + n ≤ 400 → ∀ i, i < n →
      ¬ stackBelow lo sp (st + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n h i hi => hbl _ (blk o n h i hi)
  have rwM : ∀ b a, InRange st 400 a → IsRw (M4 b) a := fun b a h => (w4 b).isRw (hblrw b a h)
  have blkrw : ∀ b (o n : Nat), o + n ≤ 400 → RwN (M4 b) (st + BitVec.ofNat 64 o) n :=
    fun b o n h i hi => rwM b _ (blk o n h i hi)
  have h0M : ∀ b (j : Nat), j < 16 → (M4 b).read64 (st + BitVec.ofNat 64 (24 * j + 8)) = 0#64 := by
    intro b j hj
    rw [read64_wrote (w4 b) (blkns _ 8 (by omega)), ← slot_add st j 8]
    exact hdata b j hj
  have h0F : ∀ b, (M4 b).read64 (st + BitVec.ofNat 64 392) = 0#64 := fun b =>
    (read64_wrote (w4 b) (blkns 392 8 (by omega))).trans (hfree b)
  -- ldr x0, [x19, #8]
  refine stepLdr 0x1004df0#64 15856 .W64 .X64 0#5 (.Offset (.gpr 19#5) 0x8#64) (st + 0x8#64)
    (fun _ => 0#64) rfl rfl (by decide) (by decide) rfl (goodS0 _ _ _ codeM)
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => blkrw b 8 8 (by omega)) (fun b => h0M b 0 (by omega)) ?_
  · show ((R1 b).read 19#5 + 0x8#64, none) = (st + 0x8#64, none)
    rw [h19 b]
  dsimp only [BitVec.reduceAdd]
  obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => (R1 b).write 0#5 0#64 := ⟨_, rfl⟩
  have eR2 : ∀ b, (R1 b).write 0#5 0#64 = R2 b := fun b => by rw [hR2]
  simp only [eR2]
  -- bl free
  refine stepA 0x1004df4#64 15860 (.bl 0x6524#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004df8#64, pc := 0x100b318#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (goodS0 _ _ _ codeM)
    (fun _ => rfl) (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine freeNull 0x1004df8#64 (goodS0 (fun b => (R2 b).write 30#5 0x1004df8#64) _ _ codeM)
    (fun _ => rfl) hqS (fun b => ?_) (fun b => ?_) ?_
  · show ((R2 b).write 30#5 0x1004df8#64).read 0#5 = 0#64
    rw [rd_write, if_neg (by decide), ← eR2, rd_write, if_pos rfl]
  · show ((R2 b).write 30#5 0x1004df8#64).read 30#5 = 0x1004df8#64
    rw [rd_write, if_pos rfl]
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b => (R2 b).write 30#5 0x1004df8#64 := ⟨_, rfl⟩
  have eR3 : ∀ b, (R2 b).write 30#5 0x1004df8#64 = R3 b := fun b => by rw [hR3]
  simp only [eR3]
  suffices z0 : Reach k S (fun b => { S0 b with
      regs := R3 b, pc := 0x1004df8#64, mem := zN (M4 b) st 0 }) Q by
    simpa only [zN] using z0
  have g19 : ∀ b, (R3 b).read 19#5 = st := fun b => by
    rw [← eR3, rd_write, if_neg (by decide), ← eR2, rd_write, if_neg (by decide)]; exact h19 b
  refine clearBlock 0x1004df8#64 15864 0 0x20#64 0x0#64 0x10#64 0x6514#64 S0 R3 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19 rwM codeM
    (fun b => h0M b 1 (by omega)) (fun R4 z0 k0 => ?_)
  have g19_1 : ∀ b, (R4 b).read 19#5 = st := fun b => by
    rw [k0 b 19#5 (by decide) (by decide)]; exact g19 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e08#64 15880 1 0x38#64 0x18#64 0x28#64 0x6504#64 S0 R4 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_1 rwM codeM
    (fun b => h0M b 2 (by omega)) (fun R5 z1 k1 => ?_)
  have g19_2 : ∀ b, (R5 b).read 19#5 = st := fun b => by
    rw [k1 b 19#5 (by decide) (by decide)]; exact g19_1 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e18#64 15896 2 0x50#64 0x30#64 0x40#64 0x64f4#64 S0 R5 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_2 rwM codeM
    (fun b => h0M b 3 (by omega)) (fun R6 z2 k2 => ?_)
  have g19_3 : ∀ b, (R6 b).read 19#5 = st := fun b => by
    rw [k2 b 19#5 (by decide) (by decide)]; exact g19_2 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e28#64 15912 3 0x68#64 0x48#64 0x58#64 0x64e4#64 S0 R6 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_3 rwM codeM
    (fun b => h0M b 4 (by omega)) (fun R7 z3 k3 => ?_)
  have g19_4 : ∀ b, (R7 b).read 19#5 = st := fun b => by
    rw [k3 b 19#5 (by decide) (by decide)]; exact g19_3 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e38#64 15928 4 0x80#64 0x60#64 0x70#64 0x64d4#64 S0 R7 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_4 rwM codeM
    (fun b => h0M b 5 (by omega)) (fun R8 z4 k4 => ?_)
  have g19_5 : ∀ b, (R8 b).read 19#5 = st := fun b => by
    rw [k4 b 19#5 (by decide) (by decide)]; exact g19_4 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e48#64 15944 5 0x98#64 0x78#64 0x88#64 0x64c4#64 S0 R8 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_5 rwM codeM
    (fun b => h0M b 6 (by omega)) (fun R9 z5 k5 => ?_)
  have g19_6 : ∀ b, (R9 b).read 19#5 = st := fun b => by
    rw [k5 b 19#5 (by decide) (by decide)]; exact g19_5 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e58#64 15960 6 0xb0#64 0x90#64 0xa0#64 0x64b4#64 S0 R9 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_6 rwM codeM
    (fun b => h0M b 7 (by omega)) (fun R10 z6 k6 => ?_)
  have g19_7 : ∀ b, (R10 b).read 19#5 = st := fun b => by
    rw [k6 b 19#5 (by decide) (by decide)]; exact g19_6 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e68#64 15976 7 0xc8#64 0xa8#64 0xb8#64 0x64a4#64 S0 R10 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_7 rwM codeM
    (fun b => h0M b 8 (by omega)) (fun R11 z7 k7 => ?_)
  have g19_8 : ∀ b, (R11 b).read 19#5 = st := fun b => by
    rw [k7 b 19#5 (by decide) (by decide)]; exact g19_7 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e78#64 15992 8 0xe0#64 0xc0#64 0xd0#64 0x6494#64 S0 R11 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_8 rwM codeM
    (fun b => h0M b 9 (by omega)) (fun R12 z8 k8 => ?_)
  have g19_9 : ∀ b, (R12 b).read 19#5 = st := fun b => by
    rw [k8 b 19#5 (by decide) (by decide)]; exact g19_8 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e88#64 16008 9 0xf8#64 0xd8#64 0xe8#64 0x6484#64 S0 R12 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_9 rwM codeM
    (fun b => h0M b 10 (by omega)) (fun R13 z9 k9 => ?_)
  have g19_10 : ∀ b, (R13 b).read 19#5 = st := fun b => by
    rw [k9 b 19#5 (by decide) (by decide)]; exact g19_9 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e98#64 16024 10 0x110#64 0xf0#64 0x100#64 0x6474#64 S0 R13 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_10 rwM codeM
    (fun b => h0M b 11 (by omega)) (fun R14 z10 k10 => ?_)
  have g19_11 : ∀ b, (R14 b).read 19#5 = st := fun b => by
    rw [k10 b 19#5 (by decide) (by decide)]; exact g19_10 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004ea8#64 16040 11 0x128#64 0x108#64 0x118#64 0x6464#64 S0 R14 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_11 rwM codeM
    (fun b => h0M b 12 (by omega)) (fun R15 z11 k11 => ?_)
  have g19_12 : ∀ b, (R15 b).read 19#5 = st := fun b => by
    rw [k11 b 19#5 (by decide) (by decide)]; exact g19_11 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004eb8#64 16056 12 0x140#64 0x120#64 0x130#64 0x6454#64 S0 R15 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_12 rwM codeM
    (fun b => h0M b 13 (by omega)) (fun R16 z12 k12 => ?_)
  have g19_13 : ∀ b, (R16 b).read 19#5 = st := fun b => by
    rw [k12 b 19#5 (by decide) (by decide)]; exact g19_12 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004ec8#64 16072 13 0x158#64 0x138#64 0x148#64 0x6444#64 S0 R16 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_13 rwM codeM
    (fun b => h0M b 14 (by omega)) (fun R17 z13 k13 => ?_)
  have g19_14 : ∀ b, (R17 b).read 19#5 = st := fun b => by
    rw [k13 b 19#5 (by decide) (by decide)]; exact g19_13 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004ed8#64 16088 14 0x170#64 0x150#64 0x160#64 0x6434#64 S0 R17 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_14 rwM codeM
    (fun b => h0M b 15 (by omega)) (fun R18 z14 k14 => ?_)
  have g19_15 : ∀ b, (R18 b).read 19#5 = st := fun b => by
    rw [k14 b 19#5 (by decide) (by decide)]; exact g19_14 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004ee8#64 16104 15 0x188#64 0x168#64 0x178#64 0x6424#64 S0 R18 M4 st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_15 rwM codeM
    (fun b => h0F b) (fun R19 z15 k15 => ?_)
  have g19_16 : ∀ b, (R19 b).read 19#5 = st := fun b => by
    rw [k15 b 19#5 (by decide) (by decide)]; exact g19_15 b
  dsimp only [BitVec.reduceAdd]
  have codeZ : ∀ b, Code (zN (M4 b) st 16) := fun b => zN_code hst64 (rwM b) (codeM b) 16 (by omega)
  have wZ : ∀ b, Wrote (InRange st 400) (M4 b) (zN (M4 b) st 16) :=
    fun b => zN_wrote hst64 (rwM b) 16 (by omega)
  have rt : ∀ b, RwN (zN (M4 b) st 16) (st + 0x180#64) 8 :=
    fun b => (wZ b).rwN (blkrw b 384 8 (by omega))
  have rt8 : ∀ b, RwN (zN (M4 b) st 16) (st + 0x180#64 + 8#64) 8 := fun b => by
    rw [show st + 0x180#64 + 8#64 = st + BitVec.ofNat 64 392 by rw [BitVec.add_assoc]; rfl]
    exact (wZ b).rwN (blkrw b 392 8 (by omega))
  -- stp xzr, xzr, [x19, #0x180]
  refine stepStp 0x1004ef8#64 16120 .xzr .xzr (.Offset (.gpr 19#5) 0x180#64) (st + 0x180#64)
    (fun _ => 0#64) (fun _ => 0#64) rfl rfl (by decide) (by decide) (goodS0 _ _ _ codeZ)
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) rt rt8 (fun _ => rfl)
    (fun _ => rfl) ?_
  · show ((R19 b).read 19#5 + 0x180#64, none) = (st + 0x180#64, none)
    rw [g19_16 b]
  have eW : ∀ b, ((zN (M4 b) st 16).write64 (st + 0x180#64) 0#64).write64
      (st + 0x180#64 + 8#64) 0#64 = clearW st (M4 b) := fun _ => rfl
  simp only [eW]
  dsimp only [BitVec.reduceAdd]
  have codeW : ∀ b, Code (clearW st (M4 b)) := fun b => by
    rw [← eW b]
    exact code_write64 _ (code_write64 _ (codeZ b) (rt b)) (rwN_write64 _ _ (rt8 b))
  have wW : ∀ b, Wrote (InRange st 400) (M4 b) (clearW st (M4 b)) := by
    intro b
    rw [← eW b]
    have i1 : InSet (InRange st 400) (st + 0x180#64) 8 := blk 384 8 (by omega)
    have i2 : InSet (InRange st 400) (st + 0x180#64 + 8#64) 8 := by
      rw [show st + 0x180#64 + 8#64 = st + BitVec.ofNat 64 392 by rw [BitVec.add_assoc]; rfl]
      exact blk 392 8 (by omega)
    have a1 := (wZ b).trans (Wrote.w64 0#64 i1 (rt b))
    exact a1.trans (Wrote.w64 0#64 i2 (rwN_write64 _ _ (rt8 b)))
  -- the saved registers
  have saved : ∀ b, (clearW st (M4 b)).read64 spa = (S b).regs.read 29#5 ∧
      (clearW st (M4 b)).read64 (spa + 8#64) = ret ∧
      (clearW st (M4 b)).read64 (spa + 16#64) = (S b).regs.read 19#5 := by
    intro b
    have ns : ∀ (o : Nat), o + 8 ≤ 32 → ∀ i, i < 8 →
        ¬ InRange st 400 (spa + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      intro o ho i hi h
      refine hbl _ h ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA32 _ (by omega)
    have back : ∀ (o : Nat), o + 8 ≤ 32 →
        (clearW st (M4 b)).read64 (spa + BitVec.ofNat 64 o)
          = (M4 b).read64 (spa + BitVec.ofNat 64 o) :=
      fun o ho => read64_wrote (wW b) (ns o ho)
    have ap : ∀ (c1 c2 : BitVec 64) (m : Memory) (v : BitVec 64),
        8 ≤ (c1 - c2).toNat ∧ (c1 - c2).toNat + 8 ≤ 2 ^ 64 →
        (m.write64 (spa + c2) v).read64 (spa + c1) = m.read64 (spa + c1) :=
      fun c1 c2 m v h => rd_off m spa c1 c2 v h
    have n32 : spa - 32#64 = spa + (-32#64) := BitVec.sub_eq_add_neg _ _
    have n24 : spa - 24#64 = spa + (-24#64) := BitVec.sub_eq_add_neg _ _
    have n16 : spa - 16#64 = spa + (-16#64) := BitVec.sub_eq_add_neg _ _
    have z : spa = spa + 0#64 := (BitVec.add_zero spa).symm
    have a0 := back 0 (by omega)
    have a8 := back 8 (by omega)
    have a16 := back 16 (by omega)
    rw [show spa + BitVec.ofNat 64 0 = spa from BitVec.add_zero _] at a0
    change _ = (M4 b).read64 (spa + 8#64) at a8
    change (clearW st (M4 b)).read64 (spa + 8#64) = _ at a8
    change (clearW st (M4 b)).read64 (spa + 16#64) = (M4 b).read64 (spa + 16#64) at a16
    refine ⟨a0.trans ?_, a8.trans ?_, a16.trans ?_⟩
    · have h0' : (M4 b).read64 (spa + 0#64) = (S b).regs.read 29#5 := by
        rw [← em b, n32, n24, n16, show (S b).mem.write64 spa ((S b).regs.read 29#5)
          = (S b).mem.write64 (spa + 0#64) ((S b).regs.read 29#5) by rw [BitVec.add_zero]]
        rw [ap _ _ _ _ (by decide), ap _ _ _ _ (by decide), ap _ _ _ _ (by decide),
          ap _ _ _ _ (by decide), ap _ _ _ _ (by decide), read64_write64_same]
      rwa [BitVec.add_zero] at h0'
    · rw [← em b, n32, n24, n16, ap _ _ _ _ (by decide), ap _ _ _ _ (by decide),
        ap _ _ _ _ (by decide), ap _ _ _ _ (by decide), read64_write64_same]
    · rw [← em b, n32, n24, n16, ap _ _ _ _ (by decide), ap _ _ _ _ (by decide),
        ap _ _ _ _ (by decide), read64_write64_same]
  have rwW : ∀ b (c : BitVec 64) (o : Nat), c = spa + BitVec.ofNat 64 o → o + 8 ≤ 32 →
      RwN (clearW st (M4 b)) c 8 := by
    intro b c o e h
    refine (wW b).rwN ((w4 b).rwN (fun i hi => ?_))
    rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]; exact r32 b _ (by omega)
  -- ldr x19, [sp, #16]
  refine stepLdr 0x1004efc#64 16124 .W64 .X64 19#5 (.Offset .sp 0x10#64) (spa + 16#64)
    (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide) rfl (goodS0 _ _ _ codeW)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) (fun b => ?_)
    (fun b => rwW b _ 16 rfl (by omega)) (fun b => (saved b).2.2) ?_
  · show ((S0 b).sp &&& 0xf#64 == 0#64) = true
    rw [hS0]; exact alspa
  · show ((S0 b).sp + 0x10#64, none) = (spa + 16#64, none)
    rw [hS0]
  dsimp only [BitVec.reduceAdd]
  -- ldp x29, x30, [sp], #32
  refine stepLdpPost 0x1004f00#64 16128 29#5 30#5 0x20#64 spa (fun b => (S b).regs.read 29#5)
    (fun _ => ret) rfl rfl (by decide) (by decide) rfl rfl (goodS0 _ _ _ codeW) (fun _ => rfl)
    (hne _ (by decide)) (fun b => by rw [hS0]) (fun b => ?_)
    (fun b => rwW b _ 0 (BitVec.add_zero _).symm (by omega)) (fun b => rwW b _ 8 rfl (by omega))
    (fun b => (saved b).1) (fun b => (saved b).2.1) ?_
    (fun b => Nat.le_of_eq (by rw [hsp b, show spa + 0x20#64 = sp by rw [hspa]; bv_omega]))
  · show ((S0 b).sp &&& 0xf#64 == 0#64) = true
    rw [hS0]; exact alspa
  have espb : spa + 0x20#64 = sp := by rw [hspa]; bv_omega
  rw [espb]
  dsimp only [BitVec.reduceAdd]
  -- ret
  refine stepA 0x1004f04#64 16132 (.ret (.gpr 30#5)) (fun _ s => { s with pc := ret })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨codeW b, (hS0g b).1, (hS0g b).2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
  refine Reach.done (fun b => Or.inl ⟨(hS0g b).1, (hret b).symm, (hsp b).symm⟩) (hQ _ ?_)
  -- registers
  have k0 : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 30#5 → (R19 b).read i = (R3 b).read i := by
    intro b i h0 h30
    rw [k15 b i h0 h30, k14 b i h0 h30, k13 b i h0 h30, k12 b i h0 h30, k11 b i h0 h30, k10 b i h0 h30, k9 b i h0 h30, k8 b i h0 h30, k7 b i h0 h30, k6 b i h0 h30, k5 b i h0 h30, k4 b i h0 h30, k3 b i h0 h30, k2 b i h0 h30, k1 b i h0 h30, k0 b i h0 h30]
  have x0 : ∀ b, (R19 b).read 0#5 = 0#64 := z15
  refine ⟨fun _ => rfl, fun b => (hsp b).symm, fun b => ?_, fun b i h0 h18 => ?_,
    fun b => ⟨M4 b, w4 b, rfl⟩, fun b => ?_⟩
  · simp only [rd_write]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    exact x0 b
  · simp only [rd_write]
    by_cases e30 : i = 30#5
    · rw [if_pos e30, e30, hret b]
    rw [if_neg e30]
    by_cases e29 : i = 29#5
    · rw [if_pos e29, e29]
    rw [if_neg e29]
    by_cases e19 : i = 19#5
    · rw [if_pos e19, e19]
    rw [if_neg e19, k0 b i h0 e30, ← eR3, rd_write, if_neg e30, ← eR2, rd_write, if_neg h0,
      ← eR1, rd_write, if_neg e19]
    have hn : ∀ j : BitVec 5, j.toNat ≤ 18 → i ≠ j := fun j hj e => by subst e; omega
    rw [hR b i h0 (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide))]
    show ((((S b).regs.write 0#5 0#64).write 29#5 spa).write 30#5 0x1004de8#64).read i = _
    rw [rd_write, if_neg e30, rd_write, if_neg e29, rd_write, if_neg h0]
  · rw [hS0]
    exact ⟨rfl, rfl, (htp b).symm, rfl, rfl, rfl, rfl⟩

end Q793
end

section
/-!
# q771: `ErrOk.clear` for entry states whose queue already owns its blocks (`p.O ≠ []`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793

theorem returnSites_clear : returnSites errClearAddr = [0x1001908#64] := by decide +kernel

/-- Both halves of a doubleword that reads zero read zero. -/
theorem read32_of_read64_zero (m : Memory) (a : BitVec 64) (h : m.read64 a = 0#64) :
    m.read32 a = 0#32 ∧ m.read32 (a + 4#64) = 0#32 := by
  have e : ∀ c d : BitVec 64, a + 4#64 + c = a + (4#64 + c) := fun c _ => BitVec.add_assoc _ _ _
  have h' : ∀ i, i < 64 → (m.read64 a).getLsbD i = false := fun i _ => by rw [h]; simp
  unfold Mem.read64 at h'
  unfold Mem.read32
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := h' i (by omega)
    simp only [BitVec.getLsbD_append] at this ⊢
    rw [BitVec.getLsbD_zero]
    repeat' split at this
    all_goals (repeat' split)
    all_goals first | exact this | omega
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := h' (i + 32) (by omega)
    simp only [BitVec.getLsbD_append] at this ⊢
    rw [BitVec.getLsbD_zero]
    repeat' split at this
    all_goals (repeat' split)
    all_goals first | omega | (rw [show i + 32 - 8 - 8 - 8 - 8 = i by omega] at this; exact this) | skip
    all_goals first
      | (rw [show i + 32 - 8 - 8 - 8 - 8 - 8 = i - 8 by omega] at this; exact this)
      | (rw [show i + 32 - 8 - 8 - 8 - 8 - 8 - 8 = i - 8 - 8 by omega] at this; exact this)
      | (rw [show i + 32 - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i - 8 - 8 - 8 by omega] at this; exact this)

theorem clear_ready (k : State → State) (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) HInv) (env : HeapEnv) :
    CtCallOut (kernelProgram k) errClearAddr
      (fun p s => ErrCallPre HInv EInv env p s ∧ p.O ≠ [])
      (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
      (fun p N s₀ s => ErrCallPost HInv EInv env p [] N s₀ s) := by
  refine ctCallOut_of_nruns k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨henv1, hdit1, hal1, hra1, ⟨hH1, hE1, hOL, -, -, hsec, -, ⟨hlo1, -, hstk1⟩, hoth1⟩, hO⟩ := h1
  obtain ⟨henv2, hdit2, -, hra2, ⟨hH2, hE2, -, -, -, -, -, ⟨-, -, hstk2⟩, -⟩, -⟩ := h2
  rw [returnSites_clear, List.mem_singleton] at hra1 hra2
  have hlow' := hlow
  obtain ⟨lreg, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hlow
  obtain ⟨S, hS⟩ : ∃ S : Bool → State, S = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have S1 : S false = s1 := by rw [hS]; rfl
  have S2 : S true = s2 := by rw [hS]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (S b) := by
    intro P a c b; cases b
    · rw [S1]; exact a
    · rw [S2]; exact c
  -- the initialised representation, with the same blocks in both runs
  obtain ⟨st, tb, top, bot, hOe, hR1, hQ1⟩ : ∃ st tb top bot, p.O = [(st, 400), (tb, 40)] ∧
      Ready env s1 st tb top bot ∧ p.Q = ringQ s1.mem st top bot := by
    rcases hE1 with ⟨h, -⟩ | h
    · exact absurd h hO
    · exact h
  obtain ⟨st', tb', top2, bot2, hOe2, hR2, hQ2⟩ : ∃ st tb top bot,
      p.O = [(st, 400), (tb, 40)] ∧ Ready env s2 st tb top bot ∧ p.Q = ringQ s2.mem st top bot := by
    rcases hE2 with ⟨h, -⟩ | h
    · exact absurd h hO
    · exact h
  have e := hOe.symm.trans hOe2
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e
  obtain ⟨e1, e2⟩ := e
  subst e1; subst e2
  have hst64 : st.toNat + 400 < 2 ^ 64 := by have := hR1.stOwn.2.2.1; omega
  have htb64 : tb.toNat + 40 < 2 ^ 64 := by have := hR1.tbOwn.2.2.1; omega
  have inO : ∀ a, InRange st 400 a ∨ InRange tb 40 a → InLive p.O a := by
    intro a h
    rcases h with h | h
    · exact ⟨(st, 400), by rw [hOe]; simp, h⟩
    · exact ⟨(tb, 40), by rw [hOe]; simp, h⟩
  have blk_pub : ∀ a, InRange st 400 a → ¬ p.sec.mem a := by
    intro a h hs
    rcases hsec a hs with ⟨-, h'⟩ | h'
    · exact h' (inO a (Or.inl h))
    · exact (hR1.stOwn.2.2.2 a h).2.1 h'
  have rd32 : ∀ o, o + 4 ≤ 400 →
      s1.mem.read32 (st + BitVec.ofNat 64 o) = s2.mem.read32 (st + BitVec.ofNat 64 o) := by
    intro o ho
    refine read32_congr (m := s2.mem) (m' := s1.mem) (P := InRange st 400)
      (fun a h => lmem a (blk_pub a h)) _ (sub_range st 400 o 4 hst64 ho)
  have etop : top2 = top := by
    have h := (hR1.topW.symm.trans ((rd32 0x180 (by omega)).trans hR2.topW))
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at h'
    have := hR1.topLt; have := hR2.topLt; omega
  have ebot : bot2 = bot := by
    have h := (hR1.botW.symm.trans ((rd32 0x184 (by omega)).trans hR2.botW))
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at h'
    have := hR1.botLt; have := hR2.botLt; omega
  rw [etop, ebot] at hR2 hQ2
  -- the statics and the stack
  have statics : ∀ s : State, EnvOk s → Ready env s st tb top bot →
      Statics s.mem tpAddr st tb := by
    intro s hv hR
    have rw_of : ∀ (x : BitVec 64) (n : Nat), (∀ i, i < n → ErrStatic (x + BitVec.ofNat 64 i)) →
        RwN s.mem x n := fun x n h i hi => errStatic_rw hv (h i hi)
    exact ⟨hR.once, hR.created, hR.key, by rw [tsd_tp]; exact hR.tsd, hR.tsd0, hR.tab0, hR.tbOwn.1,
      rw_of _ _ (es_bss _ (by decide) (by decide)), rw_of _ _ (es_bss _ (by decide) (by decide)),
      rw_of _ _ (es_bss _ (by decide) (by decide)), by rw [tsd_tp]; exact rw_of _ _ es_tsd,
      rw_of _ _ es_musl,
      fun i hi => (hR.tbOwn.2.2.2 _ (inRange_add tb 40 i htb64 (by omega))).1⟩
  have stk2 : ∀ a, stackBelow p.stackLo s1.sp a → IsRw s2.mem a := by
    intro a h
    rw [lsp] at h
    exact (hstk2 a h).1
  have hlo : p.stackLo.toNat + 16384 ≤ s1.sp.toNat := hlo1
  have hlo128 : (s1.sp - 128#64).toNat + 128 ≤ s1.sp.toNat := fr_lo _ (by omega)
  have subF : ∀ a, stackBelow (s1.sp - 128#64) s1.sp a → stackBelow p.stackLo s1.sp a :=
    fun a h => fr_sub (by omega) h
  have static_stack : ∀ (x : BitVec 64) (n : Nat), (∀ i, i < n → ErrStatic (x + BitVec.ofNat 64 i)) →
      ∀ i, i < n → ¬ stackBelow p.stackLo s1.sp (x + BitVec.ofNat 64 i) :=
    fun x n h i hi hs => (hstk1 _ hs).2 (errStatic_image (h i hi))
  have apart : StackApart (stackBelow p.stackLo s1.sp) tpAddr tb := by
    refine ⟨static_stack _ _ (es_bss _ (by decide) (by decide)),
      static_stack _ _ (es_bss _ (by decide) (by decide)),
      static_stack _ _ (es_bss _ (by decide) (by decide)), by rw [tsd_tp]; exact static_stack _ _ es_tsd,
      static_stack _ _ es_musl, ?_⟩
    intro i hi hs
    exact (hR1.tbOwn.2.2.2 _ (inRange_add tb 40 i htb64 (by omega))).2.1 (hoth1 _ hs)
  have blk_stack : ∀ a, InRange st 400 a → ¬ stackBelow p.stackLo s1.sp a :=
    fun a h hs => (hR1.stOwn.2.2.2 a h).2.1 (hoth1 a hs)
  have good : Good S := by
    intro b; cases b
    · rw [S1]; exact ⟨code_of_loaded hi1, hrun1, hdit1⟩
    · rw [S2]; exact ⟨code_of_loaded hi2, lst ▸ hrun1, hdit2⟩
  -- the two runs
  have run : Reach k S S (fun T => ClearEnd S (stackBelow (s1.sp - 128#64) s1.sp) st 0x1001908#64 T) := by
    refine clear_exec S s1.sp tpAddr st tb (s1.sp - 128#64) 0x1001908#64 good
      (both (P := fun s => s.pc = 0x1004dd4#64) hpc1 (lpc ▸ hpc1))
      (both (P := fun s => s.sp = s1.sp) rfl lsp.symm) hal1 hlo128
      (both (P := fun s => s.tpidrEl0 = tpAddr) henv1.1 henv2.1)
      (both (P := fun s => s.regs.read 30#5 = 0x1001908#64) hra1 hra2) (by decide)
      (both (P := fun s => Statics s.mem tpAddr st tb) (statics _ henv1 hR1)
        (statics _ henv2 hR2))
      (both (P := fun s => ∀ a, stackBelow (s1.sp - 128#64) s1.sp a → IsRw s.mem a)
        (fun a h => (hstk1 a (subF a h)).1) (fun a h => stk2 a (subF a h)))
      (errStackApart_mono apart subF) hR1.stOwn.1 (fun a h hs => blk_stack a h (subF a hs))
      (both (P := fun s => ∀ a, InRange st 400 a → IsRw s.mem a)
        (fun a h => (hR1.stOwn.2.2.2 a h).1) (fun a h => (hR2.stOwn.2.2.2 a h).1))
      hst64
      (both (P := fun s => ∀ j, j < 16 → s.mem.read64 (slot st j + 8#64) = 0#64) hR1.data hR2.data)
      (both (P := fun s => s.mem.read64 (st + 0x188#64) = 0#64) hR1.toFree hR2.toFree)
      _ (fun T h => h)
  obtain ⟨tr, T, hruns, hcs, heqv, hge⟩ := run (fun _ => Nat.le_refl _)
  have r1 := hruns false
  have r2 := hruns true
  rw [S1] at r1
  rw [S2] at r2
  have c1 := hcs false
  have c2 := hcs true
  rw [S1] at c1
  rw [S2] at c2
  -- the block writes
  have sub : ∀ (o n : Nat), o + n ≤ 400 → InSet (InRange st 400) (st + BitVec.ofNat 64 o) n :=
    fun o n h => sub_range st 400 o n hst64 h
  have eo : ∀ j c : Nat, slot st j + BitVec.ofNat 64 c = st + BitVec.ofNat 64 (24 * j + c) :=
    slot_add st
  have wblk : ∀ m : Memory, (∀ a, InRange st 400 a → IsRw m a) →
      Wrote (InRange st 400) m (clearW st m) := by
    intro m hm
    have wz := zN_wrote hst64 hm 16 (by omega)
    have e188 : st + 0x180#64 + 8#64 = st + BitVec.ofNat 64 392 := by rw [BitVec.add_assoc]; rfl
    have r1 : RwN (zN m st 16) (st + 0x180#64) 8 :=
      wz.rwN (fun i hi => hm _ (sub 384 8 (by omega) i hi))
    have r2 : RwN (zN m st 16) (st + 0x180#64 + 8#64) 8 := by
      rw [e188]; exact wz.rwN (fun i hi => hm _ (sub 392 8 (by omega) i hi))
    have a1 := wz.trans (Wrote.w64 0#64 (sub 384 8 (by omega)) r1)
    unfold clearW
    exact a1.trans (Wrote.w64 0#64 (by rw [e188]; exact sub 392 8 (by omega)) (rwN_write64 _ _ r2))
  have same : ∀ (m1 m2 : Memory) a, m1.read8 a = m2.read8 a →
      (clearW st m1).read8 a = (clearW st m2).read8 a := by
    intro m1 m2 a h
    have z : ∀ n, (zN m1 st n).read8 a = (zN m2 st n).read8 a := by
      intro n
      induction n with
      | zero => exact h
      | succ n ih => exact same_w64 _ _ (same_w64 _ _ (same_w64 _ _ ih))
    exact same_w64 _ _ (same_w64 _ _ (z 16))
  -- the whole write set of each run
  have total : ∀ b, (∀ a, stackBelow (s1.sp - 128#64) s1.sp a → IsRw (S b).mem a) →
      (∀ a, InRange st 400 a → IsRw (S b).mem a) →
      ∃ M4, Wrote (stackBelow (s1.sp - 128#64) s1.sp) (S b).mem M4 ∧ (T b).mem = clearW st M4 ∧
        Wrote (InRange st 400) M4 (T b).mem ∧
        Wrote (fun a => stackBelow (s1.sp - 128#64) s1.sp a ∨ InRange st 400 a) (S b).mem (T b).mem := by
    intro b _ hb
    obtain ⟨M4, w4, e⟩ := hge.mem b
    have w := wblk M4 (fun a h => w4.isRw (hb a h))
    rw [← e] at w
    exact ⟨M4, w4, e, w, (w4.mono fun _ h => Or.inl h).trans (w.mono fun _ h => Or.inr h)⟩
  have hrw1 : ∀ a, InRange st 400 a → IsRw (S false).mem a := by
    rw [S1]; exact fun a h => (hR1.stOwn.2.2.2 a h).1
  have hrw2 : ∀ a, InRange st 400 a → IsRw (S true).mem a := by
    rw [S2]; exact fun a h => (hR2.stOwn.2.2.2 a h).1
  obtain ⟨M1, w41, e41, wb1, wt1⟩ := total false (by rw [S1]; exact fun a h => (hstk1 a (subF a h)).1) hrw1
  obtain ⟨M2, w42, e42, wb2, wt2⟩ := total true (by rw [S2]; exact fun a h => stk2 a (subF a h)) hrw2
  rw [S1] at w41 wt1
  rw [S2] at w42 wt2
  -- the postcondition, for either run
  have post : ∀ b (s : State), S b = s → Ready env s st tb top bot → EnvOk s →
      HInv env p.L p.R p.b p.n p.t s → s.sp = s1.sp →
      s.regs.read 30#5 = 0x1001908#64 → ImageLoaded s →
      (∀ a, stackBelow (s1.sp - 128#64) s1.sp a → IsRw s.mem a ∧ env.others a ∧
        ¬ InImage a) →
      EnvKept s (T b) ∧ (T b).dit = s.dit ∧ ImageLoaded (T b) ∧
        ErrCallPost HInv EInv env p [] [] s (T b) := by
    intro b s hSb hR hv hHI hsp hra himg hstk
    obtain ⟨hv, hstatus, htpT, hfpsr, hditT, hexcl, hos⟩ := hge.rest b
    rw [hSb] at hv hstatus htpT hfpsr hditT hexcl hos
    have hrun : s.status = .Running := by
      have := (good b).2.1; rwa [hSb] at this
    obtain ⟨M4, w4, eT, wb, wt⟩ := total b
      (by rw [hSb]; exact fun a h => (hstk a h).1)
      (by rw [hSb]; exact fun a h => (hR.stOwn.2.2.2 a h).1)
    rw [hSb] at w4 wt
    have hArw : ∀ x, stackBelow (s1.sp - 128#64) s1.sp x ∨ InRange st 400 x → IsRw s.mem x := by
      rintro x (h | h)
      · exact (hstk x h).1
      · exact (hR.stOwn.2.2.2 x h).1
    have hAimg : ImageLoaded (T b) := by
      refine imageLoaded_of himg wt ?_ hArw
      rintro x (h | h) hgot
      · exact (hstk x h).2.2 (got_image hgot)
      · exact (hR.stOwn.2.2.2 x h).2.2 (got_image hgot)
    have hmemO : ∀ a, ¬ (stackBelow (s1.sp - 128#64) s1.sp a ∨ InRange st 400 a) →
        (T b).mem.read8 a = s.mem.read8 a := wt.rd
    have notblk_static : ∀ a, ErrStatic a →
        ¬ (stackBelow (s1.sp - 128#64) s1.sp a ∨ InRange st 400 a) := by
      rintro a h (hs | hs)
      · exact (hstk a hs).2.2 (errStatic_image h)
      · exact (hR.stOwn.2.2.2 a hs).2.2 (errStatic_image h)
    have hkept : EnvKept s (T b) := envKept_of_wrote wt (by
      rintro a (h | h)
      · exact (hstk a h).2.2
      · exact (hR.stOwn.2.2.2 a h).2.2) htpT
    refine ⟨hkept, hditT, hAimg, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl,
      fun e he => absurd he List.not_mem_nil, ?_⟩
    · refine ⟨hstatus.trans hrun, by rw [hge.pc b]; exact hra.symm, ?_, ?_, ?_⟩
      · rw [hge.sp b, hSb]
      · intro i h19 h29
        have := hge.keep b i (fun e => by subst e; exact absurd h19 (by decide)) (by omega)
        rwa [hSb] at this
      · intro i _ _
        rw [hv]
    · -- memory frame
      intro a ha
      refine ⟨wt.perm a, wt.vm a, hmemO a ?_⟩
      rintro (h | h)
      · exact ha (Or.inr (Or.inr (Or.inl (by rw [hsp]; exact subF a h))))
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (inO a (Or.inl h)))))))
    · exact fun a _ => ⟨wt.perm a, wt.vm a⟩
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · -- the representations
      simp only [if_true, List.append_nil, Nat.zero_mul, Nat.sub_zero]
      refine ⟨hH.frame env p.L p.R p.b p.n p.t s (T b) hHI ?_, ?_⟩
      · refine ⟨fun a => ⟨wt.perm a, wt.vm a⟩, fun a hl ho _ => hmemO a ?_, by rw [hos],
          by rw [hos], by unfold CpuState.physMemAvail; rw [hos], htpT⟩
        rintro (h | h)
        · rw [← hsp] at h
          exact ho ((hstk a (by rw [← hsp]; exact h)).2.1)
        · exact hl ⟨(st, 400), hOL _ (by rw [hOe]; simp), h⟩
      have mem_static : ∀ a, ErrStatic a → (T b).mem.read8 a = s.mem.read8 a :=
        fun a h => hmemO a (notblk_static a h)
      have mem_tb : ∀ a, InRange tb 40 a → (T b).mem.read8 a = s.mem.read8 a := by
        intro a h
        refine hmemO a ?_
        rintro (hs | hs)
        · exact (hR.tbOwn.2.2.2 a h).2.1 (hstk a hs).2.1
        · exact hR.apart a hs h
      refine Or.inr ?_
      -- statics and the table are not written
      have r32 : ∀ x : BitVec 64, (∀ i, i < 4 → ErrStatic (x + BitVec.ofNat 64 i)) →
          (T b).mem.read32 x = s.mem.read32 x := fun x h =>
        read32_congr (P := ErrStatic) mem_static x h
      have r64 : ∀ x : BitVec 64, (∀ i, i < 8 → ErrStatic (x + BitVec.ofNat 64 i)) →
          (T b).mem.read64 x = s.mem.read64 x := fun x h =>
        read64_congr (P := ErrStatic) mem_static x h
      have own : ∀ x n, Owned env s.mem x n → Owned env (T b).mem x n := fun x n h =>
        ⟨h.1, h.2.1, h.2.2.1, fun a ha => ⟨wt.isRw (h.2.2.2 a ha).1, (h.2.2.2 a ha).2⟩⟩
      -- the block: bytes `top`, the other entries, and the new `bottom`
      have blkr : ∀ (o n : Nat), o + n ≤ 400 → ∀ i, i < n →
          ¬ stackBelow (s1.sp - 128#64) s1.sp (st + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
        fun o n h i hi hs => blk_stack _ (sub o n h i hi) (subF _ hs)
      have m4_32 : ∀ o, o + 4 ≤ 400 → M4.read32 (st + BitVec.ofNat 64 o)
          = s.mem.read32 (st + BitVec.ofNat 64 o) := fun o h => read32_wrote w4 (blkr o 4 h)
      have m4_64 : ∀ o, o + 8 ≤ 400 → M4.read64 (st + BitVec.ofNat 64 o)
          = s.mem.read64 (st + BitVec.ofNat 64 o) := fun o h => read64_wrote w4 (blkr o 8 h)
      have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
      have e184 : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
      have esl : ∀ i c : Nat, slot st i + BitVec.ofNat 64 c = st + BitVec.ofNat 64 (24 * i + c) := eo
      have m4_64' : (T b).mem = clearW st M4 := eT
      have ap : ∀ o k o' n, o + k ≤ o' ∨ o' + n ≤ o → o + k < 2 ^ 32 → o' + n < 2 ^ 32 →
          Apart (st + BitVec.ofNat 64 o) k (st + BitVec.ofNat 64 o') n := apart_nat st
      have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
      have e184 : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
      have e188 : st + 0x188#64 = st + BitVec.ofNat 64 392 := rfl
      have e188' : st + 0x180#64 + 8#64 = st + BitVec.ofNat 64 392 := by rw [BitVec.add_assoc]; rfl
      have tb64 : ((zN M4 st 16).write64 (st + 0x180#64) 0#64 |>.write64
          (st + 0x180#64 + 8#64) 0#64).read64 (st + 0x180#64) = 0#64 := by
        rw [e188', e180, read64_write64_apart _ _ _ _ (ap _ _ _ _ (by omega) (by omega) (by omega)),
          read64_write64_same]
      have half := read32_of_read64_zero _ _ tb64
      have top4 : (T b).mem.read32 (st + 0x180#64) = BitVec.ofNat 32 0 := by
        rw [eT]; exact half.1
      have bot4 : (T b).mem.read32 (st + 0x184#64) = BitVec.ofNat 32 0 := by
        rw [eT, show st + 0x184#64 = st + 0x180#64 + 4#64 by rw [BitVec.add_assoc]; rfl]
        exact half.2
      have free4 : (T b).mem.read64 (st + 0x188#64) = 0#64 := by
        rw [eT, e188, ← e188']; unfold clearW; exact read64_write64_same _ _ _
      have data' : ∀ i, i < 16 → (T b).mem.read64 (slot st i + 8#64) = 0#64 := by
        intro i hi
        have hs : slot st i + 8#64 = st + BitVec.ofNat 64 (24 * i + 8) := eo i 8
        rw [eT]
        unfold clearW
        rw [e188', e180, hs,
          read64_write64_apart _ _ _ _ (ap _ _ _ _ (by omega) (by omega) (by omega)),
          read64_write64_apart _ _ _ _ (ap _ _ _ _ (by omega) (by omega) (by omega)), ← hs]
        exact zN_data M4 st 16 i (by omega) hi
      refine ⟨st, tb, 0, 0, hOe, ⟨?_, ?_, ?_, ?_, ?_, ?_, own _ _ hR.stOwn, own _ _ hR.tbOwn,
        hR.apart, by omega, by omega, top4, bot4, data', free4⟩, (ring_empty _ _ 0 (by omega)).symm⟩
      · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact hR.once
      · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact hR.created
      · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact hR.key
      · rw [r64 _ es_tsd]; exact hR.tsd
      · rw [r64 _ es_musl]; exact hR.tsd0
      · rw [read64_congr (P := InRange tb 40) mem_tb tb
          (fun i hi => inRange_add tb 40 i htb64 (by omega))]
        exact hR.tab0
  refine ⟨T false, T true, tr false, tr true, r1, r2, c1, c2, heqv, ?_⟩
  have p1 := post false s1 S1 hR1 henv1 hH1 rfl hra1 hi1 (fun a h => ⟨(hstk1 a (subF a h)).1, hoth1 a (subF a h), (hstk1 a (subF a h)).2⟩)
  have p2 := post true s2 S2 hR2 henv2 hH2 lsp.symm hra2 hi2 (fun a h => ⟨(hstk2 a (lsp ▸ subF a h)).1, hoth1 a (subF a h),
      (hstk2 a (lsp ▸ subF a h)).2⟩)
  refine ⟨p1.2.2.1, p2.2.2.1, [], ?_, ⟨p1.1, p1.2.1, p1.2.2.2⟩, ⟨p2.1, p2.2.1, p2.2.2.2⟩⟩
  -- low equivalence at the return
  have rest1 := hge.rest false
  have rest2 := hge.rest true
  rw [S1] at rest1
  rw [S2] at rest2
  obtain ⟨v1, st1', tp1, fp1, d1, ex1, os1⟩ := rest1
  obtain ⟨v2, st2', tp2, fp2, d2, ex2, os2⟩ := rest2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : ¬ (p.sec.regs i ∨ (i.toNat ≤ 18 ∧ ¬ i = 0#5)) := hi
    by_cases h0 : i = 0#5
    · subst h0
      rw [hge.x0 false, hge.x0 true]
    · have h18 : 18 < i.toNat := Nat.lt_of_not_le fun h => hi' (Or.inr ⟨h, h0⟩)
      rw [hge.keep false i h0 h18, hge.keep true i h0 h18, S1, S2]
      exact lreg i (fun h => hi' (Or.inl h))
  · intro i hi
    rw [v1, v2]
    exact lvl i (fun h => hi (Or.inl h))
  · exact fun i hi => absurd trivial hi
  · exact fun h => absurd trivial h
  · intro a; rw [wt1.perm a, wt2.perm a]; exact lperm a
  · intro a; rw [wt1.vm a, wt2.vm a]; exact lvm a
  · intro a ha
    have ha' : ¬ (p.sec.mem a ∨ stackBelow p.stackLo s1.sp a) := ha
    rw [e41, e42]
    refine same _ _ _ ?_
    rw [w41.rd a (fun h => ha' (Or.inr (subF a h))), w42.rd a (fun h => ha' (Or.inr (subF a h)))]
    exact lmem a (fun h => ha' (Or.inl h))
  · rw [hge.sp false, hge.sp true, S1, S2]; exact lsp
  · rw [hge.pc false, hge.pc true]
  · rw [tp1, tp2]; exact ltp
  · rw [fp1, fp2]; exact lfpsr
  · rw [d1, d2]; exact ldit
  · rw [ex1, ex2]; exact lexcl
  · rw [st1', st2']; exact lst
  · rw [os1, os2]; exact los

end Q793
end

section
/-!
# q771: halfword writes, the write invariant, and the ring after a push
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793

theorem read8_write16_off (m : Memory) (a x : BitVec 64) (v : BitVec 16) (h : Off x a 2) :
    (m.write16 a v).read8 x = m.read8 x := by
  unfold Mem.write16
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (by omega) (by omega)), if_neg (ne_of_off h (by omega) (by omega))]

theorem same_w16 {m1 m2 : Memory} {x : BitVec 64} (a : BitVec 64) (v : BitVec 16)
    (h : m1.read8 x = m2.read8 x) : (m1.write16 a v).read8 x = (m2.write16 a v).read8 x := by
  unfold Mem.write16
  exact same_w8 _ _ (same_w8 _ _ h)

theorem read64_write16_apart (m : Memory) (a x : BitVec 64) (v : BitVec 16) (h : Apart x 8 a 2) :
    (m.write16 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 2) (fun y hy => read8_write16_off m a y v hy) x h

theorem read32_write16_apart (m : Memory) (a x : BitVec 64) (v : BitVec 16) (h : Apart x 4 a 2) :
    (m.write16 a v).read32 x = m.read32 x :=
  read32_congr (P := fun y => Off y a 2) (fun y hy => read8_write16_off m a y v hy) x h

/-- Code is loaded and only bytes of `A` differ from `m0`. -/
def Inv0 (A : BitVec 64 → Prop) (m0 m : Memory) : Prop := Code m ∧ Wrote A m0 m

section
variable {A : BitVec 64 → Prop} {m0 m : Memory} {a : BitVec 64}

theorem Inv0.rwN (h : Inv0 A m0 m) (hA : ∀ x, A x → IsRw m0 x) {n : Nat} (ha : InSet A a n) :
    RwN m a n := h.2.rwN (fun i hi => hA _ (ha i hi))

theorem Inv0.w64 (h : Inv0 A m0 m) (hA : ∀ x, A x → IsRw m0 x) (ha : InSet A a 8) (v : BitVec 64) :
    Inv0 A m0 (m.write64 a v) :=
  ⟨code_write64 _ h.1 (h.rwN hA ha), h.2.trans (Wrote.w64 v ha (h.rwN hA ha))⟩

theorem Inv0.w32 (h : Inv0 A m0 m) (hA : ∀ x, A x → IsRw m0 x) (ha : InSet A a 4) (v : BitVec 32) :
    Inv0 A m0 (m.write32 a v) :=
  ⟨code_write32 _ h.1 (h.rwN hA ha), h.2.trans (Wrote.w32 v ha (h.rwN hA ha))⟩

theorem Inv0.w16 (h : Inv0 A m0 m) (hA : ∀ x, A x → IsRw m0 x) (ha : InSet A a 2) (v : BitVec 16) :
    Inv0 A m0 (m.write16 a v) := by
  have r := h.rwN hA ha
  have c1 : Code (m.write8 (a + 0#64) (v.extractLsb' 0 8)) := code_write8 _ h.1 (r 0 (by omega))
  have w1 : Wrote A m (m.write8 (a + 0#64) (v.extractLsb' 0 8)) :=
    Wrote.w8 _ (ha 0 (by omega)) (r 0 (by omega))
  have r1 : IsRw (m.write8 (a + 0#64) (v.extractLsb' 0 8)) (a + 1#64) := w1.isRw (r 1 (by omega))
  unfold Mem.write16
  exact ⟨code_write8 _ c1 r1, h.2.trans (w1.trans (Wrote.w8 _ (ha 1 (by omega)) r1))⟩

end

theorem ring_push (f g : Nat → BitVec 32) (top bot : Nat) (c : BitVec 32) (ht : top < 16)
    (hb : bot < 16) (hj : g ((top + 1) % 16) = c)
    (h : ∀ i, i < 16 → i ≠ (top + 1) % 16 → g i = f i) :
    (List.range (((top + 1) % 16 + 16 - (if (top + 1) % 16 = bot then ((top + 1) % 16 + 1) % 16
        else bot)) % 16)).map (fun i => g (((if (top + 1) % 16 = bot
          then ((top + 1) % 16 + 1) % 16 else bot) + 1 + i) % 16))
      = errPush ((List.range ((top + 16 - bot) % 16)).map fun i => f ((bot + 1 + i) % 16)) c := by
  unfold errPush
  rw [List.length_map, List.length_range]
  by_cases hf : (top + 1) % 16 = bot
  · have hl : (top + 16 - bot) % 16 = 15 := by omega
    have hn : ((top + 1) % 16 + 16 - ((top + 1) % 16 + 1) % 16) % 16 = 15 := by omega
    rw [if_pos hf, hl, if_neg (by omega), hn]
    apply List.ext_getElem
    · simp
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, List.getElem_drop]
    by_cases hi : i = 14
    · subst hi
      rw [List.getElem_append_right (by simp)]
      simp only [List.getElem_singleton]
      rw [← hj]; congr 1; omega
    · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range,
        h _ (by omega) (by omega)]
      congr 1; omega
  · have hl : (top + 16 - bot) % 16 < 15 := by omega
    have hn : ((top + 1) % 16 + 16 - bot) % 16 = (top + 16 - bot) % 16 + 1 := by omega
    rw [if_neg hf, if_pos hl, hn, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      exact h _ (by omega) (by omega)
    · rw [← hj]; congr 2; omega

/-- The word `ERR_put_error` stores is `ERR_PACK(lib, reason)`. -/
theorem pack_eq (lib reason : Nat) (hl : lib < 2 ^ 32) (hr : reason < 2 ^ 32) :
    (BitVec.ofNat 32 reason &&& 0xfff#32) ||| (BitVec.ofNat 32 lib <<< 24)
      = errPack lib reason := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 32 reason &&& 0xfff#32).toNat = reason % 4096 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0xfff#32).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h2 : (BitVec.ofNat 32 lib <<< 24).toNat = (lib % 256) * 2 ^ 24 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_or, h1, h2, errPack, BitVec.toNat_ofNat, Nat.or_comm,
    Nat.mul_comm (lib % 256), ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

end Q793
end

section
/-!
# q771: `ERR_put_error` after the first use, in lockstep
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793

/-- The new `bottom` of a push that writes entry `j`. -/
def putBot (j bot : Nat) : Nat := if j = bot then (j + 1) % 16 else bot

/-- All block writes of `ERR_put_error`. -/
def putW (st : BitVec 64) (top bot : Nat) (file line : BitVec 64) (code : BitVec 32)
    (m : Memory) : Memory :=
  let j := (top + 1) % 16
  let m1 := m.write32 (st + 0x180#64) (BitVec.ofNat 32 j)
  let m2 := if j = bot then m1.write32 (st + 0x184#64) (BitVec.ofNat 32 ((j + 1) % 16)) else m1
  ((((m2.write64 (slot st j + 8#64) 0#64).write64 (slot st j + 8#64 + 8#64) 0#64).write64
    (slot st j) file).write16 (slot st j + 0x14#64) (line.truncate 16)).write32
    (slot st j + 0x10#64) code

structure PutEnd (S : Bool → State) (A : BitVec 64 → Prop) (ret : BitVec 64)
    (W : Memory → Memory) (T : Bool → State) : Prop where
  pc : ∀ b, (T b).pc = ret
  sp : ∀ b, (T b).sp = (S b).sp
  x0 : ∀ b, (T b).regs.read 0#5 = 0#64
  keep : ∀ b (i : BitVec 5), i ≠ 0#5 → 18 < i.toNat → (T b).regs.read i = (S b).regs.read i
  mem : ∀ b, ∃ M4, Wrote A (S b).mem M4 ∧ (T b).mem = W M4
  rest : ∀ b, (T b).vregs = (S b).vregs ∧ (T b).status = (S b).status ∧
    (T b).tpidrEl0 = (S b).tpidrEl0 ∧ (T b).fpsr = (S b).fpsr ∧ (T b).dit = (S b).dit ∧
    (T b).exclFails = (S b).exclFails ∧ (T b).os = (S b).os

theorem lo32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem and15 : ∀ n, n < 16 →
    (AddWithCarry32 (BitVec.ofNat 32 n) 1#32 false).1.setWidth 64 &&& 15#64
      = (BitVec.ofNat 32 ((n + 1) % 16)).setWidth 64 := by decide

theorem and15' : ∀ n, n < 16 →
    (AddWithCarry32 (BitVec.ofNat 32 n) 2#32 false).1.setWidth 64 &&& 15#64
      = (BitVec.ofNat 32 (((n + 1) % 16 + 1) % 16)).setWidth 64 := by decide

theorem madd24' (j : Nat) (hj : j < 16) :
    (BitVec.ofNat 32 j).setWidth 64 * 24#64 = BitVec.ofNat 64 (24 * j) := by
  have h1 : (BitVec.ofNat 32 j).setWidth 64 = BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h1, Nat.mul_comm, BitVec.ofNat_mul]

theorem madd24 (st : BitVec 64) (j : Nat) (hj : j < 16) :
    st + (BitVec.ofNat 32 j).setWidth 64 * 24#64 = slot st j := by
  unfold slot; rw [madd24' j hj]

attribute [local irreducible] Mem.write64 Mem.write32 Mem.write16 Mem.read64 Mem.read32 in
set_option maxHeartbeats 2000000 in
theorem put_exec {k : State → State} (S : Bool → State) (sp tp st tb lo ret file line : BitVec 64)
    (top bot lib reason : Nat)
    (hg : Good S) (hpc : ∀ b, (S b).pc = 0x1004f38#64) (hsp : ∀ b, (S b).sp = sp)
    (hal : sp.toNat % 16 = 0) (hlo : lo.toNat + 128 ≤ sp.toNat)
    (htp : ∀ b, (S b).tpidrEl0 = tp) (hret : ∀ b, (S b).regs.read 30#5 = ret)
    (hq : qcode ret = false)
    (h0 : ∀ b, ((S b).regs.read 0#5).setWidth 32 = BitVec.ofNat 32 lib)
    (h2 : ∀ b, ((S b).regs.read 2#5).setWidth 32 = BitVec.ofNat 32 reason)
    (h3 : ∀ b, (S b).regs.read 3#5 = file) (h4 : ∀ b, (S b).regs.read 4#5 = line)
    (hlib : lib < 2 ^ 32) (hreason : reason < 2 ^ 32) (hnot : ¬ (lib = 2 ∧ reason = 0))
    (hst : ∀ b, Statics (S b).mem tp st tb)
    (hstk : ∀ b a, stackBelow lo sp a → IsRw (S b).mem a)
    (hap : StackApart (stackBelow lo sp) tp tb) (hstne : st ≠ 0#64)
    (hbl : ∀ a, InRange st 400 a → ¬ stackBelow lo sp a)
    (hblrw : ∀ b a, InRange st 400 a → IsRw (S b).mem a) (hst64 : st.toNat + 400 < 2 ^ 64)
    (htop : top < 16) (hbot : bot < 16)
    (htopW : ∀ b, (S b).mem.read32 (st + 0x180#64) = BitVec.ofNat 32 top)
    (hbotW : ∀ b, (S b).mem.read32 (st + 0x184#64) = BitVec.ofNat 32 bot)
    (hdata : ∀ b j, j < 16 → (S b).mem.read64 (slot st j + 8#64) = 0#64)
    (Q : (Bool → State) → Prop)
    (hQ : ∀ T, PutEnd S (stackBelow lo sp) ret
      (putW st top bot file ((line.setWidth 32).setWidth 64) (errPack lib reason)) T → Q T) :
    Reach k S S Q := by
  have hqS : ∀ b, qcode ((S b).regs.read 30) = false := fun b => by
    show qcode ((S b).regs.read 30#5) = false; rw [hret b]; exact hq
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (S b).regs.read 30 :=
    fun pc h b => ne_ra (hqS b) h
  obtain ⟨spa, hspa⟩ : ∃ spa, spa = sp - 64#64 := ⟨_, rfl⟩
  have espa : sp + 0xffffffffffffffc0#64 = spa := by rw [hspa]; bv_omega
  have alspa : (spa &&& 0xf#64 == 0#64) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [hspa, BitVec.toNat_and,
      show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := sp.isLt
    omega
  have hA64 : InSet (stackBelow lo sp) spa 64 :=
    inSet_stack lo sp _ 64 64 hspa (by omega) (by omega) hlo
  have hB32 : InSet (stackBelow lo sp) (spa - 32#64) 32 :=
    inSet_stack lo sp _ 96 32 (by rw [hspa]; bv_omega) (by omega) (by omega) hlo
  -- the write invariant over the stack frames
  have sRw : ∀ b x, stackBelow lo sp x → IsRw (S b).mem x := hstk
  have sub : ∀ (o n : Nat), o + n ≤ 64 → InSet (stackBelow lo sp) (spa + BitVec.ofNat 64 o) n := by
    intro o n h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA64 _ (by omega)
  have i0 : InSet (stackBelow lo sp) spa 8 := fun i hi => hA64 i (by omega)
  have i8 : InSet (stackBelow lo sp) (spa + 8#64) 8 := sub 8 8 (by omega)
  have i16 : InSet (stackBelow lo sp) (spa + 0x10#64) 8 := sub 16 8 (by omega)
  have i32 : InSet (stackBelow lo sp) (spa + 0x20#64) 8 := sub 32 8 (by omega)
  have i40 : InSet (stackBelow lo sp) (spa + 0x20#64 + 8#64) 8 := by
    rw [show spa + 0x20#64 + 8#64 = spa + BitVec.ofNat 64 40 by rw [BitVec.add_assoc]; rfl]
    exact sub 40 8 (by omega)
  have i48 : InSet (stackBelow lo sp) (spa + 0x30#64) 8 := sub 48 8 (by omega)
  have i56 : InSet (stackBelow lo sp) (spa + 0x30#64 + 8#64) 8 := by
    rw [show spa + 0x30#64 + 8#64 = spa + BitVec.ofNat 64 56 by rw [BitVec.add_assoc]; rfl]
    exact sub 56 8 (by omega)
  have start : ∀ b, Inv0 (stackBelow lo sp) (S b).mem (S b).mem :=
    fun b => ⟨(hg b).1, Wrote.refl _ _⟩
  have good : ∀ (R : Bool → RegFile) (sp' : BitVec 64) (P : Bool → PState) (pc : BitVec 64)
      (m : Bool → Memory), (∀ b, Code (m b)) → Good (fun b => { S b with
        regs := R b, sp := sp', pstate := P b, pc := pc, tpidrEl0 := tp, mem := m b }) :=
    fun R sp' P pc m h b => ⟨h b, (hg b).2.1, (hg b).2.2⟩
  have m1 := fun b => (start b).w64 (sRw b) i0 ((S b).regs.read 29#5)
  have m2 := fun b => (m1 b).w64 (sRw b) i8 ret
  -- stp x29, x30, [sp, #-64]!
  refine stepStpPre 0x1004f38#64 16184 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffc0#64 sp
    (fun b => (S b).regs.read 29#5) (fun _ => ret) rfl rfl (by decide) (by decide) hg hpc
    (hne _ (by decide)) hsp (fun b => ?_) (fun b => by rw [espa]; exact (start b).rwN (sRw b) i0)
    (fun b => by rw [espa]; exact (start b).rwN (sRw b) i8) (fun _ => rfl) hret ?_ (by bv_omega)
  · show ((S b).sp &&& 0xf#64 == 0#64) = true
    rw [hsp b, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,
      show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using hal
  simp only [espa]
  dsimp only [BitVec.reduceAdd]
  have m3 := fun b => (m2 b).w64 (sRw b) i32 ((S b).regs.read 22#5)
  have m4 := fun b => (m3 b).w64 (sRw b) i40 ((S b).regs.read 21#5)
  -- stp x22, x21, [sp, #32]
  refine stepStp 0x1004f3c#64 16188 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x20#64) (spa + 0x20#64)
    (fun b => (S b).regs.read 22#5) (fun b => (S b).regs.read 21#5) rfl rfl (by decide) (by decide)
    (fun b => ⟨(m2 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun _ => alspa) (fun _ => rfl) (fun b => (m2 b).rwN (sRw b) i32)
    (fun b => (m2 b).rwN (sRw b) i40) (fun _ => rfl) (fun _ => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- mov w21, w0
  refine stepA 0x1004f40#64 16192 (.logicalShift .W32 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with
      regs := s.regs.write 21#5 ((BitVec.ofNat 32 lib).setWidth 64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨(m4 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      evalLogical, shiftVal, shift32, h0 b]
  dsimp only [BitVec.reduceAdd]
  -- mov w0, wzr
  refine stepA 0x1004f44#64 16196 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨(m4 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32]
  dsimp only [BitVec.reduceAdd]
  have m5 := fun b => (m4 b).w64 (sRw b) i16 ((S b).regs.read 23#5)
  -- str x23, [sp, #16]
  refine stepStr 0x1004f48#64 16200 .X64 (.gpr 23#5) (.Offset .sp 0x10#64) (spa + 0x10#64)
    (fun b => (S b).regs.read 23#5) rfl rfl (by decide) (by decide)
    (fun b => ⟨(m4 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun _ => alspa) (fun _ => rfl) (fun b => (m4 b).rwN (sRw b) i16)
    (fun b => by simp [CpuState.readReg64, rd_write]) ?_
  dsimp only [BitVec.reduceAdd, Mem.writeSized]
  -- mov x29, sp
  refine stepA 0x1004f4c#64 16204 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ s => { s with regs := s.regs.write 29#5 spa, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨(m5 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg64, evalAddSub,
      AddWithCarry64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
    try bv_omega
  dsimp only [BitVec.reduceAdd]
  -- mov w22, w2
  refine stepA 0x1004f50#64 16208 (.logicalShift .W32 .ORR (.gpr 22#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ s => { s with
      regs := s.regs.write 22#5 ((BitVec.ofNat 32 reason).setWidth 64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨(m5 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      evalLogical, shiftVal, shift32, rd_write, h2 b]
  dsimp only [BitVec.reduceAdd]
  have m6 := fun b => (m5 b).w64 (sRw b) i48 ((S b).regs.read 20#5)
  have m7 := fun b => (m6 b).w64 (sRw b) i56 ((S b).regs.read 19#5)
  -- stp x20, x19, [sp, #48]
  refine stepStp 0x1004f54#64 16212 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x30#64) (spa + 0x30#64)
    (fun b => (S b).regs.read 20#5) (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide)
    (fun b => ⟨(m5 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun _ => alspa) (fun _ => rfl) (fun b => (m5 b).rwN (sRw b) i48)
    (fun b => (m5 b).rwN (sRw b) i56) (fun b => by simp [CpuState.readReg64, rd_write])
    (fun b => by simp [CpuState.readReg64, rd_write]) ?_
  dsimp only [BitVec.reduceAdd]
  -- mov w19, w4
  refine stepA 0x1004f58#64 16216 (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 4#5) .LSL 0)
    (fun _ s => { s with
      regs := s.regs.write 19#5 ((line.setWidth 32).setWidth 64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨(m7 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      evalLogical, shiftVal, shift32, rd_write, h4 b]
  dsimp only [BitVec.reduceAdd]
  -- mov x20, x3
  refine stepA 0x1004f5c#64 16220 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 20#5 file, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨(m7 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      rd_write, h3 b]
  dsimp only [BitVec.reduceAdd]
  -- bl CRYPTO_get_thread_local
  refine stepA 0x1004f60#64 16224 (.bl 0x1764#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004f64#64, pc := 0x10066c4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨(m7 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  have hstat : ∀ (m m' : Memory), Statics m tp st tb → Wrote (stackBelow lo sp) m m' →
      Statics m' tp st tb := by
    intro m m' h w
    exact ⟨(read32_wrote w hap.once).trans h.once, (read32_wrote w hap.created).trans h.created,
      (read32_wrote w hap.key).trans h.key, (read64_wrote w hap.tsd).trans h.tsd,
      (read64_wrote w hap.tsd0).trans h.tsd0, (read64_wrote w hap.tab0).trans h.tab0, h.tbne,
      w.rwN h.rOnce, w.rwN h.rCreated, w.rwN h.rKey, w.rwN h.rTsd, w.rwN h.rTsd0, w.rwN h.rTab⟩
  have rB : ∀ b, RwN (S b).mem (spa - 32#64) 32 := fun b i hi => hstk b _ (hB32 i hi)
  refine getTL spa tp st tb 0x1004f64#64 (fun _ => (line.setWidth 32).setWidth 64) (fun _ => spa)
    (stackBelow lo sp) (fun b => ⟨(m7 b).1, (hg b).2.1, (hg b).2.2⟩) hqS
    (fun _ => rfl) (fun _ => rfl)
    (by rw [hspa, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := sp.isLt; omega)
    (by rw [hspa, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := sp.isLt; omega)
    htp (fun b => by simp [rd_write]) (fun b => by simp [rd_write])
    (fun b => by simp [rd_write]) (fun b => by simp [rd_write])
    (fun b => hstat _ _ (hst b) (m7 b).2) (fun b => (m7 b).2.rwN (rB b)) hB32 hap ?_
  intro R P hR0 hR
  have e24 : spa - 24#64 = spa - 32#64 + BitVec.ofNat 64 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have e16 : spa - 16#64 = spa - 32#64 + BitVec.ofNat 64 16 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have j32 : InSet (stackBelow lo sp) (spa - 32#64) 8 := fun i hi => hB32 i (by omega)
  have j24 : InSet (stackBelow lo sp) (spa - 24#64) 8 := by
    intro i hi; rw [e24, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hB32 _ (by omega)
  have j16 : InSet (stackBelow lo sp) (spa - 16#64) 8 := by
    intro i hi; rw [e16, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hB32 _ (by omega)
  have m8 := fun b => (m7 b).w64 (sRw b) j32 spa
  have m9 := fun b => (m8 b).w64 (sRw b) j24 0x1004f64#64
  have m10 := fun b => (m9 b).w64 (sRw b) j16 ((line.setWidth 32).setWidth 64)
  obtain ⟨M, hM⟩ : ∃ M : Bool → Memory, M = fun b => (((((((((((S b).mem.write64 spa
      ((S b).regs.read 29#5)).write64 (spa + 8#64) ret).write64 (spa + 0x20#64)
      ((S b).regs.read 22#5)).write64 (spa + 0x20#64 + 8#64) ((S b).regs.read 21#5)).write64
      (spa + 0x10#64) ((S b).regs.read 23#5)).write64 (spa + 0x30#64)
      ((S b).regs.read 20#5)).write64 (spa + 0x30#64 + 8#64) ((S b).regs.read 19#5)).write64
      (spa - 32#64) spa).write64 (spa - 24#64) 0x1004f64#64).write64 (spa - 16#64)
      ((line.setWidth 32).setWidth 64)) := ⟨_, rfl⟩
  have mM : ∀ b, Inv0 (stackBelow lo sp) (S b).mem (M b) := fun b => by rw [hM]; exact m10 b
  have eM : ∀ b, (((((((((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64)
      ret).write64 (spa + 0x20#64) ((S b).regs.read 22#5)).write64 (spa + 0x20#64 + 8#64)
      ((S b).regs.read 21#5)).write64 (spa + 0x10#64) ((S b).regs.read 23#5)).write64
      (spa + 0x30#64) ((S b).regs.read 20#5)).write64 (spa + 0x30#64 + 8#64)
      ((S b).regs.read 19#5)).write64 (spa - 32#64) spa).write64 (spa - 24#64)
      0x1004f64#64).write64 (spa - 16#64) ((line.setWidth 32).setWidth 64)) = M b :=
    fun b => by rw [hM]
  simp only [eM]
  -- the registers after the call
  have r21 : ∀ b, (R b).read 21#5 = (BitVec.ofNat 32 lib).setWidth 64 := fun b => by
    rw [hR b 21#5 (by decide) (by decide) (by decide) (by decide)]; simp [rd_write]
  have r22 : ∀ b, (R b).read 22#5 = (BitVec.ofNat 32 reason).setWidth 64 := fun b => by
    rw [hR b 22#5 (by decide) (by decide) (by decide) (by decide)]; simp [rd_write]
  have r20 : ∀ b, (R b).read 20#5 = file := fun b => by
    rw [hR b 20#5 (by decide) (by decide) (by decide) (by decide)]; simp [rd_write]
  have r19 : ∀ b, (R b).read 19#5 = (line.setWidth 32).setWidth 64 := fun b => by
    rw [hR b 19#5 (by decide) (by decide) (by decide) (by decide)]; simp [rd_write]
  have rHi : ∀ b (i : BitVec 5), i ≠ 0#5 → 18 < i.toNat → i ≠ 19#5 → i ≠ 20#5 → i ≠ 21#5 →
      i ≠ 22#5 → i ≠ 29#5 → i ≠ 30#5 → (R b).read i = (S b).regs.read i := by
    intro b i h0' h18 n19 n20 n21 n22 n29 n30
    have hn : ∀ j : BitVec 5, j.toNat ≤ 18 → i ≠ j := fun j hj e => by subst e; omega
    rw [hR b i h0' (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide))]
    simp only [rd_write, if_neg n19, if_neg n20, if_neg n21, if_neg n22, if_neg n29, if_neg n30,
      if_neg h0']
  have blk : ∀ (o n : Nat), o + n ≤ 400 → InSet (InRange st 400) (st + BitVec.ofNat 64 o) n :=
    fun o n h => sub_range st 400 o n hst64 h
  have blkns : ∀ (o n : Nat), o + n ≤ 400 → ∀ i, i < n →
      ¬ stackBelow lo sp (st + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n h i hi => hbl _ (blk o n h i hi)
  have bRw : ∀ b x, InRange st 400 x → IsRw (M b) x := fun b x h => (mM b).2.isRw (hblrw b x h)
  -- mov x23, x0
  refine stepA 0x1004f64#64 16228 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 23#5 st, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (good _ _ _ _ _ (fun b => (mM b).1)) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      hR0 b]
  dsimp only [BitVec.reduceAdd]
  -- cbz x0 (not taken)
  refine stepA 0x1004f68#64 16232 (.cbz .W64 false (.gpr 0#5) 0x7c#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (good _ _ _ _ _ (fun b => (mM b).1)) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, rd_write, hR0 b,
      beq_false_of_ne hstne, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (R b).write 23#5 st := ⟨_, rfl⟩
  have eR1 : ∀ b, (R b).write 23#5 st = R1 b := fun b => by rw [hR1]
  simp only [eR1]
  have g : ∀ b i, i ≠ 23#5 → (R1 b).read i = (R b).read i := fun b i h => by
    rw [← eR1, rd_write, if_neg h]
  have g23 : ∀ b, (R1 b).read 23#5 = st := fun b => by rw [← eR1, rd_write, if_pos rfl]
  -- the `errno` test: both ways reach 0x1004f80
  suffices h80 : ∀ P' : Bool → PState, Reach k S (fun b => { S b with
      regs := R1 b, sp := spa, pstate := P' b, pc := 0x1004f80#64, tpidrEl0 := tp,
      mem := M b }) Q by
    -- cmp w21, #2
    refine stepA 0x1004f6c#64 16236 (.addSubImm .W32 .SUBS .xzr (.gpr 21#5) 2#12 false)
      (fun b s => { s with
        pstate := (AddWithCarry32 (BitVec.ofNat 32 lib) (~~~2#32) true).2, pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨(mM b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun b => ?_) ?_
    · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, evalAddSub, CpuState.writeReg, CpuState.writeReg64,
        CpuState.advancePC, CpuState.setPState, g b 21#5 (by decide), r21 b, lo32]
    dsimp only [BitVec.reduceAdd]
    have zf : (AddWithCarry32 (BitVec.ofNat 32 lib) (~~~2#32) true).2.z = decide (lib = 2) := by
      have e : ∀ x : BitVec 32, (AddWithCarry32 x (~~~2#32) true).2.z = decide (x = 2#32) := by
        intro x
        have e1 : (AddWithCarry32 x (~~~2#32) true).1 = x - 2#32 := by
          apply BitVec.eq_of_toNat_eq
          simp [AddWithCarry32]
          omega
        have : (AddWithCarry32 x (~~~2#32) true).2.z = (x - 2#32 == 0#32) := by
          rw [← e1]; rfl
        rw [this]
        by_cases hx : x = 2#32
        · subst hx; decide
        · rw [decide_eq_false hx, beq_eq_false_iff_ne]
          intro h; apply hx; bv_omega
      rw [e]
      congr 1
      apply propext
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simpa [Nat.mod_eq_of_lt hlib] using this
      · rintro rfl; rfl
    by_cases hl : lib = 2
    · have hr0 : BitVec.ofNat 32 reason ≠ 0#32 := by
        intro h
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt hreason] at this
        exact hnot ⟨hl, this⟩
      refine stepA 0x1004f70#64 16240 (.bCond .NE 0x10#64)
        (fun _ s => { s with pc := 0x1004f74#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨(mM b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) ?_
      · have zt : (AddWithCarry32 (BitVec.ofNat 32 lib) (~~~2#32) true).2.z = true := by
          rw [zf]; exact decide_eq_true hl
        simp only [execInstPure, ConditionHolds, zt]
        rfl
      refine stepA 0x1004f74#64 16244 (.cbz .W32 true (.gpr 22#5) 0xc#64)
        (fun _ s => { s with pc := 0x1004f80#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨(mM b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) (h80 _)
      have hr64 : (BitVec.ofNat 32 reason).setWidth 64 ≠ 0#64 := by
        intro h
        have := congrArg (BitVec.setWidth 32) h
        rw [lo32] at this
        exact hr0 this
      simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
        CpuState.setPC, g b 22#5 (by decide), r22 b, lo32, bne_iff_ne, hr0, hr64]
    · refine stepA 0x1004f70#64 16240 (.bCond .NE 0x10#64)
        (fun _ s => { s with pc := 0x1004f80#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨(mM b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) (h80 _)
      have zt : (AddWithCarry32 (BitVec.ofNat 32 lib) (~~~2#32) true).2.z = false := by
        rw [zf]; exact decide_eq_false hl
      simp only [execInstPure, ConditionHolds, zt]
      rfl
  intro P'
  obtain ⟨j, hj⟩ : ∃ j, j = (top + 1) % 16 := ⟨_, rfl⟩
  have hj16 : j < 16 := by omega
  have topM : ∀ b, (M b).read32 (st + 0x180#64) = BitVec.ofNat 32 top := fun b =>
    (read32_wrote (mM b).2 (blkns 0x180 4 (by omega))).trans (htopW b)
  have botM : ∀ b, (M b).read32 (st + 0x184#64) = BitVec.ofNat 32 bot := fun b =>
    (read32_wrote (mM b).2 (blkns 0x184 4 (by omega))).trans (hbotW b)
  -- the write invariant over the block, from `M`
  have bstart : ∀ b, Inv0 (InRange st 400) (M b) (M b) := fun b => ⟨(mM b).1, Wrote.refl _ _⟩
  have k180 : InSet (InRange st 400) (st + 0x180#64) 4 := blk 384 4 (by omega)
  have k184 : InSet (InRange st 400) (st + 0x184#64) 4 := blk 388 4 (by omega)
  -- ldr w8, [x23, #0x180]
  refine stepLdr 0x1004f80#64 16256 .W32 .W32 8#5 (.Offset (.gpr 23#5) 0x180#64) (st + 0x180#64)
    (fun _ => (BitVec.ofNat 32 top).setWidth 64) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨(mM b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (bstart b).rwN (bRw b) k180) (fun b => ?_) ?_
  · show ((R1 b).read 23#5 + 0x180#64, none) = (st + 0x180#64, none)
    rw [g23 b]
  · show ((((M b).read32 (st + 0x180#64)).setWidth 64).setWidth 32).setWidth 64 = _
    rw [topM b, lo32]
  dsimp only [BitVec.reduceAdd]
  -- ldr w10, [x23, #0x184]
  refine stepLdr 0x1004f84#64 16260 .W32 .W32 10#5 (.Offset (.gpr 23#5) 0x184#64) (st + 0x184#64)
    (fun _ => (BitVec.ofNat 32 bot).setWidth 64) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨(mM b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (bstart b).rwN (bRw b) k184) (fun b => ?_) ?_
  · show (((R1 b).write 8#5 _).read 23#5 + 0x184#64, none) = (st + 0x184#64, none)
    rw [rd_write, if_neg (by decide), g23 b]
  · show ((((M b).read32 (st + 0x184#64)).setWidth 64).setWidth 32).setWidth 64 = _
    rw [botM b, lo32]
  dsimp only [BitVec.reduceAdd]
  -- add w9, w8, #1
  refine stepA 0x1004f88#64 16264 (.addSubImm .W32 .ADD (.gpr 9#5) (.gpr 8#5) 1#12 false)
    (fun _ s => { s with
      regs := s.regs.write 9#5 ((AddWithCarry32 (BitVec.ofNat 32 top) 1#32 false).1.setWidth 64),
      pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨(mM b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, evalAddSub, CpuState.writeReg, CpuState.writeReg64,
      CpuState.advancePC, rd_write, lo32]
  dsimp only [BitVec.reduceAdd]
  -- and w9, w9, #0xf
  refine stepA 0x1004f8c#64 16268
    (.logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0x0000000f0000000f#64)
    (fun _ s => { s with
      regs := s.regs.write 9#5 ((BitVec.ofNat 32 j).setWidth 64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨(mM b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · have e := and15 top htop
    rw [← hj] at e
    simp [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      evalLogical, rd_write, e]
  dsimp only [BitVec.reduceAdd]
  -- cmp w9, w10
  refine stepA 0x1004f90#64 16272 (.addSubShift .W32 .SUBS .xzr (.gpr 9#5) (.gpr 10#5) .LSL 0)
    (fun _ s => { s with
      pstate := (AddWithCarry32 (BitVec.ofNat 32 j) (~~~(BitVec.ofNat 32 bot)) true).2,
      pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨(mM b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, evalAddSub, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      CpuState.setPState, shiftVal, shift32, rd_write, lo32]
  dsimp only [BitVec.reduceAdd]
  have n1 := fun b => (bstart b).w32 (bRw b) k180 (BitVec.ofNat 32 j)
  -- str w9, [x23, #0x180]
  refine stepStr 0x1004f94#64 16276 .W32 (.gpr 9#5) (.Offset (.gpr 23#5) 0x180#64)
    (st + 0x180#64) (fun _ => (BitVec.ofNat 32 j).setWidth 64) rfl rfl (by decide) (by decide)
    (fun b => ⟨(mM b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (bstart b).rwN (bRw b) k180)
    (fun b => by simp [CpuState.readReg64, rd_write]) ?_
  · show (_, none) = (st + 0x180#64, none)
    simp [CpuState.readReg64, rd_write, g23 b]
  have tr32 : ∀ n : Nat, ((BitVec.ofNat 32 n).setWidth 64).truncate 32 = BitVec.ofNat 32 n :=
    fun n => lo32 _
  dsimp only [BitVec.reduceAdd, Mem.writeSized]
  simp only [tr32]
  -- the join at 0x1004fa8
  suffices ha8 : ∀ (R2 : Bool → RegFile) (P2 : Bool → PState) (M2 : Bool → Memory),
      (∀ b i, i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → (R2 b).read i = (R1 b).read i) →
      (∀ b, (R2 b).read 9#5 = (BitVec.ofNat 32 j).setWidth 64) →
      (∀ b, M2 b = if j = bot
        then ((M b).write32 (st + 0x180#64) (BitVec.ofNat 32 j)).write32 (st + 0x184#64)
          (BitVec.ofNat 32 ((j + 1) % 16))
        else (M b).write32 (st + 0x180#64) (BitVec.ofNat 32 j)) →
      (∀ b, Inv0 (InRange st 400) (M b) (M2 b)) →
      Reach k S (fun b => { S b with
        regs := R2 b, sp := spa, pstate := P2 b, pc := 0x1004fa8#64, tpidrEl0 := tp,
        mem := M2 b }) Q by
    have zf : (AddWithCarry32 (BitVec.ofNat 32 j) (~~~(BitVec.ofNat 32 bot)) true).2.z
        = decide (j = bot) := cmp_z j hj16 bot hbot
    by_cases hf : j = bot
    · refine stepA 0x1004f98#64 16280 (.bCond .NE 0x10#64)
        (fun _ s => { s with pc := 0x1004f9c#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨(n1 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) ?_
      · have zt : (AddWithCarry32 (BitVec.ofNat 32 j) (~~~(BitVec.ofNat 32 bot)) true).2.z
            = true := by rw [zf]; exact decide_eq_true hf
        simp only [execInstPure, ConditionHolds, zt]
        rfl
      -- add w8, w8, #2
      refine stepA 0x1004f9c#64 16284 (.addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 2#12 false)
        (fun _ s => { s with
          regs := s.regs.write 8#5
            ((AddWithCarry32 (BitVec.ofNat 32 top) 2#32 false).1.setWidth 64),
          pc := s.pc + 4#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨(n1 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) ?_
      · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32,
          CpuState.readReg64, evalAddSub, CpuState.writeReg, CpuState.writeReg64,
          CpuState.advancePC, rd_write, lo32]
      dsimp only [BitVec.reduceAdd]
      refine stepA 0x1004fa0#64 16288
        (.logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0x0000000f0000000f#64)
        (fun _ s => { s with
          regs := s.regs.write 8#5 ((BitVec.ofNat 32 ((j + 1) % 16)).setWidth 64),
          pc := s.pc + 4#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨(n1 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) ?_
      · have e := and15' top htop
        rw [← hj] at e
        simp [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg32,
          CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
          evalLogical, rd_write, e]
      dsimp only [BitVec.reduceAdd]
      have n2 := fun b => (n1 b).w32 (bRw b) k184 (BitVec.ofNat 32 ((j + 1) % 16))
      refine stepStr 0x1004fa4#64 16292 .W32 (.gpr 8#5) (.Offset (.gpr 23#5) 0x184#64)
        (st + 0x184#64) (fun _ => (BitVec.ofNat 32 ((j + 1) % 16)).setWidth 64) rfl rfl
        (by decide) (by decide)
        (fun b => ⟨(n1 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun _ => rfl) (fun b => ?_) (fun b => (n1 b).rwN (bRw b) k184)
        (fun b => by simp [CpuState.readReg64, rd_write]) ?_
      · show (_, none) = (st + 0x184#64, none)
        simp [CpuState.readReg64, rd_write, g23 b]
      dsimp only [BitVec.reduceAdd, Mem.writeSized]
      simp only [tr32]
      refine ha8 _ _ _ (fun b i h8 h9 h10 => ?_) (fun b => ?_) (fun b => (if_pos hf).symm) n2
      · simp only [rd_write, if_neg h8, if_neg h9, if_neg h10]
      · simp [rd_write]
    · refine stepA 0x1004f98#64 16280 (.bCond .NE 0x10#64)
        (fun _ s => { s with pc := 0x1004fa8#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨(n1 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) ?_
      · have zt : (AddWithCarry32 (BitVec.ofNat 32 j) (~~~(BitVec.ofNat 32 bot)) true).2.z
            = false := by rw [zf]; exact decide_eq_false hf
        simp only [execInstPure, ConditionHolds, zt]
        rfl
      refine ha8 _ _ _ (fun b i h8 h9 h10 => ?_) (fun b => ?_) (fun b => (if_neg hf).symm) n1
      · simp only [rd_write, if_neg h8, if_neg h9, if_neg h10]
      · simp [rd_write]
  intro R2 P2 M2 g2 g29 eM2 m2i
  have o23 : ∀ b, (R2 b).read 23#5 = st := fun b => by
    rw [g2 b _ (by decide) (by decide) (by decide), g23]
  have o21 : ∀ b, (R2 b).read 21#5 = (BitVec.ofNat 32 lib).setWidth 64 := fun b => by
    rw [g2 b _ (by decide) (by decide) (by decide), g b _ (by decide), r21]
  have o22 : ∀ b, (R2 b).read 22#5 = (BitVec.ofNat 32 reason).setWidth 64 := fun b => by
    rw [g2 b _ (by decide) (by decide) (by decide), g b _ (by decide), r22]
  have o20 : ∀ b, (R2 b).read 20#5 = file := fun b => by
    rw [g2 b _ (by decide) (by decide) (by decide), g b _ (by decide), r20]
  have o19 : ∀ b, (R2 b).read 19#5 = (line.setWidth 32).setWidth 64 := fun b => by
    rw [g2 b _ (by decide) (by decide) (by decide), g b _ (by decide), r19]
  have good2 : ∀ (R : Bool → RegFile) (pc : BitVec 64) (m : Bool → Memory), (∀ b, Code (m b)) →
      Good (fun b => { S b with
        regs := R b, sp := spa, pstate := P2 b, pc := pc, tpidrEl0 := tp, mem := m b }) :=
    fun R pc m h b => ⟨h b, (hg b).2.1, (hg b).2.2⟩
  have c2 := fun b => (m2i b).1
  -- mov w8, #24
  refine stepA 0x1004fa8#64 16296 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x18#16 0)
    (fun _ s => { s with regs := s.regs.write 8#5 24#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  -- umaddl x23, w9, w8, x23
  refine stepA 0x1004fac#64 16300
    (.dataProc3 .W64 .UMADDL (.gpr 23#5) (.gpr 9#5) (.gpr 8#5) (.gpr 23#5))
    (fun _ s => { s with regs := s.regs.write 23#5 (slot st j), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · have e := madd24 st j hj16
    have e24 : (24#64 : BitVec 64).setWidth 32 = 24#32 := rfl
    have e24' : (24#32 : BitVec 32).setWidth 64 = 24#64 := rfl
    simp [execInstPure, execDataProc3, CpuState.readReg32, CpuState.readReg64, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, rd_write, g29 b, o23 b, lo32, e24, e24', e]
  dsimp only [BitVec.reduceAdd]
  have ks : ∀ (c n : Nat), c + n ≤ 24 →
      InSet (InRange st 400) (slot st j + BitVec.ofNat 64 c) n := by
    intro c n h; rw [slot_add]; exact blk _ n (by omega)
  have s0 : InSet (InRange st 400) (slot st j) 8 := fun i hi => by
    have h := ks 0 8 (by omega) i hi
    rwa [BitVec.add_zero] at h
  have s8 : InSet (InRange st 400) (slot st j + 8#64) 8 := ks 8 8 (by omega)
  have s16 : InSet (InRange st 400) (slot st j + 8#64 + 8#64) 8 := by
    rw [show slot st j + 8#64 + 8#64 = slot st j + BitVec.ofNat 64 16 by
      rw [BitVec.add_assoc]; rfl]
    exact ks 16 8 (by omega)
  have s14 : InSet (InRange st 400) (slot st j + 0x14#64) 2 := ks 20 2 (by omega)
  have s10 : InSet (InRange st 400) (slot st j + 0x10#64) 4 := ks 16 4 (by omega)
  have dataM : ∀ b, (M2 b).read64 (slot st j + 8#64) = 0#64 := by
    intro b
    have e : slot st j + 8#64 = st + BitVec.ofNat 64 (24 * j + 8) := slot_add st j 8
    have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
    have e184 : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
    have r : (M b).read64 (st + BitVec.ofNat 64 (24 * j + 8)) = 0#64 := by
      rw [read64_wrote (mM b).2 (blkns _ 8 (by omega)), ← e]; exact hdata b j hj16
    rw [eM2 b, e, e180, e184]
    split
    · rw [read64_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
        read64_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega))]
      exact r
    · rw [read64_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega))]
      exact r
  -- ldr x0, [x23, #8]
  refine stepLdr 0x1004fb0#64 16304 .W64 .X64 0#5 (.Offset (.gpr 23#5) 0x8#64)
    (slot st j + 8#64) (fun _ => 0#64) rfl rfl (by decide) (by decide) rfl (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => (m2i b).rwN (bRw b) s8) (fun b => dataM b) ?_
  · show ((((R2 b).write 8#5 24#64).write 23#5 (slot st j)).read 23#5 + 0x8#64, none)
      = (slot st j + 8#64, none)
    rw [rd_write, if_pos rfl]
  dsimp only [BitVec.reduceAdd]
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b =>
      (((R2 b).write 8#5 24#64).write 23#5 (slot st j)).write 0#5 0#64 := ⟨_, rfl⟩
  have eR3 : ∀ b, (((R2 b).write 8#5 24#64).write 23#5 (slot st j)).write 0#5 0#64 = R3 b :=
    fun b => by rw [hR3]
  simp only [eR3]
  -- bl free
  refine stepA 0x1004fb4#64 16308 (.bl 0x6364#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004fb8#64, pc := 0x100b318#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine freeNull 0x1004fb8#64
    (good2 (fun b => (R3 b).write 30#5 0x1004fb8#64) _ _ c2) (fun _ => rfl) hqS
    (fun b => ?_) (fun b => ?_) ?_
  · show ((R3 b).write 30#5 0x1004fb8#64).read 0#5 = 0#64
    rw [rd_write, if_neg (by decide), ← eR3, rd_write, if_pos rfl]
  · show ((R3 b).write 30#5 0x1004fb8#64).read 30#5 = 0x1004fb8#64
    rw [rd_write, if_pos rfl]
  obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile, R4 = fun b => (R3 b).write 30#5 0x1004fb8#64 :=
    ⟨_, rfl⟩
  have eR4 : ∀ b, (R3 b).write 30#5 0x1004fb8#64 = R4 b := fun b => by rw [hR4]
  simp only [eR4]
  have p : ∀ b i, i ≠ 0#5 → i ≠ 8#5 → i ≠ 23#5 → i ≠ 30#5 → (R4 b).read i = (R2 b).read i := by
    intro b i a c d e
    rw [← eR4, rd_write, if_neg e, ← eR3, rd_write, if_neg a, rd_write, if_neg d, rd_write,
      if_neg c]
  have p0 : ∀ b, (R4 b).read 0#5 = 0#64 := fun b => by
    rw [← eR4, rd_write, if_neg (by decide), ← eR3, rd_write, if_pos rfl]
  have p23 : ∀ b, (R4 b).read 23#5 = slot st j := fun b => by
    rw [← eR4, rd_write, if_neg (by decide), ← eR3, rd_write, if_neg (by decide), rd_write,
      if_pos rfl]
  have p19 : ∀ b, (R4 b).read 19#5 = (line.setWidth 32).setWidth 64 := fun b => by
    rw [p b _ (by decide) (by decide) (by decide) (by decide), o19]
  have p20 : ∀ b, (R4 b).read 20#5 = file := fun b => by
    rw [p b _ (by decide) (by decide) (by decide) (by decide), o20]
  have p21 : ∀ b, (R4 b).read 21#5 = (BitVec.ofNat 32 lib).setWidth 64 := fun b => by
    rw [p b _ (by decide) (by decide) (by decide) (by decide), o21]
  have p22 : ∀ b, (R4 b).read 22#5 = (BitVec.ofNat 32 reason).setWidth 64 := fun b => by
    rw [p b _ (by decide) (by decide) (by decide) (by decide), o22]
  -- and w8, w22, #0xfff
  refine stepA 0x1004fb8#64 16312
    (.logicalImm .W32 .AND (.gpr 8#5) (.gpr 22#5) 0x00000fff00000fff#64)
    (fun _ s => { s with
      regs := s.regs.write 8#5 ((BitVec.ofNat 32 reason &&& 0xfff#32).setWidth 64),
      pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      evalLogical, p22 b, lo32]
  dsimp only [BitVec.reduceAdd]
  have w1 := fun b => (m2i b).w64 (bRw b) s8 0#64
  have w2 := fun b => (w1 b).w64 (bRw b) s16 0#64
  have c3 := fun b => (w2 b).1
  -- stp xzr, xzr, [x23, #8]
  refine stepStp 0x1004fbc#64 16316 .xzr .xzr (.Offset (.gpr 23#5) 0x8#64) (slot st j + 8#64)
    (fun _ => 0#64) (fun _ => 0#64) rfl rfl (by decide) (by decide) (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => (m2i b).rwN (bRw b) s8) (fun b => (m2i b).rwN (bRw b) s16) (fun _ => rfl)
    (fun _ => rfl) ?_
  · show (_, none) = (slot st j + 8#64, none)
    simp [CpuState.readReg64, rd_write, p23 b]
  dsimp only [BitVec.reduceAdd]
  -- orr w8, w8, w21, lsl #24
  refine stepA 0x1004fc0#64 16320
    (.logicalShift .W32 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 21#5) .LSL 24)
    (fun _ s => { s with
      regs := s.regs.write 8#5 ((errPack lib reason).setWidth 64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _ _ c3)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · have e := pack_eq lib reason hlib hreason
    simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      evalLogical, shiftVal, shift32, rd_write, p21 b, lo32, e]
  dsimp only [BitVec.reduceAdd]
  have s0' : InSet (InRange st 400) (slot st j + 0#64) 8 := by rw [BitVec.add_zero]; exact s0
  have w3 := fun b => (w2 b).w64 (bRw b) s0 file
  have w4 := fun b => (w3 b).w16 (bRw b) s14 (((line.setWidth 32).setWidth 64).truncate 16)
  have w5 := fun b => (w4 b).w32 (bRw b) s10 (errPack lib reason)
  -- str x20, [x23]
  refine stepStr 0x1004fc4#64 16324 .X64 (.gpr 20#5) (.Offset (.gpr 23#5) 0#64) (slot st j)
    (fun _ => file) rfl rfl (by decide) (by decide) (good2 _ _ _ c3) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => (w2 b).rwN (bRw b) s0)
    (fun b => by simp [CpuState.readReg64, rd_write, p20 b]) ?_
  · show (_, none) = (slot st j, none)
    simp [CpuState.readReg64, rd_write, p23 b]
  dsimp only [BitVec.reduceAdd, Mem.writeSized]
  -- strh w19, [x23, #0x14]
  refine stepStr 0x1004fc8#64 16328 .H16 (.gpr 19#5) (.Offset (.gpr 23#5) 0x14#64)
    (slot st j + 0x14#64) (fun _ => (line.setWidth 32).setWidth 64) rfl rfl (by decide)
    (by decide) (good2 _ _ _ (fun b => (w3 b).1)) (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (w3 b).rwN (bRw b) s14)
    (fun b => by simp [CpuState.readReg64, rd_write, p19 b]) ?_
  · show (_, none) = (slot st j + 0x14#64, none)
    simp [CpuState.readReg64, rd_write, p23 b]
  dsimp only [BitVec.reduceAdd, Mem.writeSized]
  -- str w8, [x23, #0x10]
  refine stepStr 0x1004fcc#64 16332 .W32 (.gpr 8#5) (.Offset (.gpr 23#5) 0x10#64)
    (slot st j + 0x10#64) (fun _ => (errPack lib reason).setWidth 64) rfl rfl (by decide)
    (by decide) (good2 _ _ _ (fun b => (w4 b).1)) (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (w4 b).rwN (bRw b) s10)
    (fun b => by simp [CpuState.readReg64, rd_write]) ?_
  · show (_, none) = (slot st j + 0x10#64, none)
    simp [CpuState.readReg64, rd_write, p23 b]
  have tr : ((errPack lib reason).setWidth 64).truncate 32 = errPack lib reason := lo32 _
  dsimp only [BitVec.reduceAdd, Mem.writeSized]
  simp only [tr]
  have eW : ∀ b, (((((M2 b).write64 (slot st j + 8#64) 0#64).write64 (slot st j + 8#64 + 8#64)
      0#64).write64 (slot st j) file).write16 (slot st j + 0x14#64)
      (((line.setWidth 32).setWidth 64).truncate 16)).write32 (slot st j + 0x10#64)
      (errPack lib reason)
      = putW st top bot file ((line.setWidth 32).setWidth 64) (errPack lib reason) (M b) := by
    intro b
    unfold putW
    simp only [← hj, eM2 b]
  have wW : ∀ b, Inv0 (InRange st 400) (M b) (putW st top bot file ((line.setWidth 32).setWidth 64)
      (errPack lib reason) (M b)) := fun b => eW b ▸ w5 b
  simp only [eW]
  obtain ⟨N, hN⟩ : ∃ N : Bool → Memory, N = fun b => putW st top bot file
      ((line.setWidth 32).setWidth 64) (errPack lib reason) (M b) := ⟨_, rfl⟩
  have eN : ∀ b, putW st top bot file ((line.setWidth 32).setWidth 64) (errPack lib reason) (M b)
      = N b := fun b => by rw [hN]
  simp only [eN]
  have wN : ∀ b, Inv0 (InRange st 400) (M b) (N b) := fun b => eN b ▸ wW b
  -- the saved registers
  have saved : ∀ b (o : Nat), o + 8 ≤ 64 →
      (N b).read64 (spa + BitVec.ofNat 64 o) = (M b).read64 (spa + BitVec.ofNat 64 o) := by
    intro b o ho
    refine read64_wrote (wN b).2 (fun i hi h => hbl _ h ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA64 _ (by omega)
  have ap : ∀ (c1 c2 : BitVec 64) (m : Memory) (v : BitVec 64),
      8 ≤ (c1 - c2).toNat ∧ (c1 - c2).toNat + 8 ≤ 2 ^ 64 →
      (m.write64 (spa + c2) v).read64 (spa + c1) = m.read64 (spa + c1) :=
    fun c1 c2 m v h => rd_off m spa c1 c2 v h
  have n32 : spa - 32#64 = spa + (-32#64) := BitVec.sub_eq_add_neg _ _
  have n24 : spa - 24#64 = spa + (-24#64) := BitVec.sub_eq_add_neg _ _
  have n16 : spa - 16#64 = spa + (-16#64) := BitVec.sub_eq_add_neg _ _
  have a40 : spa + 0x20#64 + 8#64 = spa + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have a56 : spa + 0x30#64 + 8#64 = spa + 0x38#64 := by rw [BitVec.add_assoc]; rfl
  have sv : ∀ b, (N b).read64 spa = (S b).regs.read 29#5 ∧
      (N b).read64 (spa + 8#64) = ret ∧
      (N b).read64 (spa + 0x10#64) = (S b).regs.read 23#5 ∧
      (N b).read64 (spa + 0x20#64) = (S b).regs.read 22#5 ∧
      (N b).read64 (spa + 0x28#64) = (S b).regs.read 21#5 ∧
      (N b).read64 (spa + 0x30#64) = (S b).regs.read 20#5 ∧
      (N b).read64 (spa + 0x38#64) = (S b).regs.read 19#5 := by
    intro b
    have z : (S b).mem.write64 spa ((S b).regs.read 29#5)
        = (S b).mem.write64 (spa + 0#64) ((S b).regs.read 29#5) := by rw [BitVec.add_zero]
    have s0 := saved b 0 (by omega)
    have h0' : (M b).read64 (spa + 0#64) = (S b).regs.read 29#5 := by
      rw [← eM b, a40, a56, n32, n24, n16, z]
      simp (disch := decide) only [ap, read64_write64_same]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [BitVec.add_zero] at h0'
      have e0 : spa + BitVec.ofNat 64 0 = spa := BitVec.add_zero _
      rw [e0] at s0
      exact s0.trans h0'
    all_goals
      first
      | refine (saved b 8 (by omega)).trans ?_
      | refine (saved b 16 (by omega)).trans ?_
      | refine (saved b 32 (by omega)).trans ?_
      | refine (saved b 40 (by omega)).trans ?_
      | refine (saved b 48 (by omega)).trans ?_
      | refine (saved b 56 (by omega)).trans ?_
    all_goals
      rw [← eM b, a40, a56, n32, n24, n16]
      simp (disch := decide) only [ap, read64_write64_same]
  have rwS : ∀ b (c : BitVec 64) (o : Nat), c = spa + BitVec.ofNat 64 o → o + 8 ≤ 64 →
      RwN (N b) c 8 := by
    intro b c o e h
    refine (wN b).2.rwN ((mM b).2.rwN (fun i hi => hstk b _ ?_))
    rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA64 _ (by omega)
  have cN := fun b => (wN b).1
  -- ldp x20, x19, [sp, #48]
  refine stepLdp 0x1004fd0#64 16336 20#5 19#5 (.Offset .sp 0x30#64) (spa + 0x30#64)
    (fun b => (S b).regs.read 20#5) (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide)
    rfl rfl (good2 _ _ _ cN) (fun _ => rfl) (hne _ (by decide)) (fun _ => alspa) (fun _ => rfl)
    (fun b => rwS b _ 48 rfl (by omega)) (fun b => by rw [a56]; exact rwS b _ 56 rfl (by omega))
    (fun b => (sv b).2.2.2.2.2.1) (fun b => by rw [a56]; exact (sv b).2.2.2.2.2.2) ?_
  dsimp only [BitVec.reduceAdd]
  -- ldr x23, [sp, #16]
  refine stepLdr 0x1004fd4#64 16340 .W64 .X64 23#5 (.Offset .sp 0x10#64) (spa + 0x10#64)
    (fun b => (S b).regs.read 23#5) rfl rfl (by decide) (by decide) rfl (good2 _ _ _ cN)
    (fun _ => rfl) (hne _ (by decide)) (fun _ => alspa) (fun _ => rfl)
    (fun b => rwS b _ 16 rfl (by omega)) (fun b => (sv b).2.2.1) ?_
  dsimp only [BitVec.reduceAdd]
  -- ldp x22, x21, [sp, #32]
  refine stepLdp 0x1004fd8#64 16344 22#5 21#5 (.Offset .sp 0x20#64) (spa + 0x20#64)
    (fun b => (S b).regs.read 22#5) (fun b => (S b).regs.read 21#5) rfl rfl (by decide) (by decide)
    rfl rfl (good2 _ _ _ cN) (fun _ => rfl) (hne _ (by decide)) (fun _ => alspa) (fun _ => rfl)
    (fun b => rwS b _ 32 rfl (by omega)) (fun b => by rw [a40]; exact rwS b _ 40 rfl (by omega))
    (fun b => (sv b).2.2.2.1) (fun b => by rw [a40]; exact (sv b).2.2.2.2.1) ?_
  dsimp only [BitVec.reduceAdd]
  -- ldp x29, x30, [sp], #64
  refine stepLdpPost 0x1004fdc#64 16348 29#5 30#5 0x40#64 spa (fun b => (S b).regs.read 29#5)
    (fun _ => ret) rfl rfl (by decide) (by decide) rfl rfl (good2 _ _ _ cN) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun _ => alspa)
    (fun b => rwS b _ 0 (BitVec.add_zero _).symm (by omega)) (fun b => rwS b _ 8 rfl (by omega))
    (fun b => (sv b).1) (fun b => (sv b).2.1) ?_
    (fun b => Nat.le_of_eq (by rw [hsp b, show spa + 0x40#64 = sp by rw [hspa]; bv_omega]))
  have espb : spa + 0x40#64 = sp := by rw [hspa]; bv_omega
  rw [espb]
  dsimp only [BitVec.reduceAdd]
  -- ret
  refine stepA 0x1004fe0#64 16352 (.ret (.gpr 30#5)) (fun _ s => { s with pc := ret })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨cN b, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
  refine Reach.done (fun b => Or.inl ⟨(hg b).2.1, (hret b).symm, (hsp b).symm⟩) (hQ _ ?_)
  refine ⟨fun _ => rfl, fun b => (hsp b).symm, fun b => ?_, fun b i hi0 h18 => ?_,
    fun b => ⟨M b, (mM b).2, (eN b).symm⟩, fun b => ⟨rfl, rfl, (htp b).symm, rfl, rfl, rfl, rfl⟩⟩
  · simp [rd_write, p0 b]
  · simp only [rd_write]
    by_cases e30 : i = 30#5
    · rw [if_pos e30, e30, hret b]
    rw [if_neg e30]
    by_cases e29 : i = 29#5
    · rw [if_pos e29, e29]
    rw [if_neg e29]
    by_cases e21 : i = 21#5
    · rw [if_pos e21, e21]
    rw [if_neg e21]
    by_cases e22 : i = 22#5
    · rw [if_pos e22, e22]
    rw [if_neg e22]
    by_cases e23 : i = 23#5
    · rw [if_pos e23, e23]
    rw [if_neg e23]
    by_cases e19 : i = 19#5
    · rw [if_pos e19, e19]
    rw [if_neg e19]
    by_cases e20 : i = 20#5
    · rw [if_pos e20, e20]
    have hn : ∀ j : BitVec 5, j.toNat ≤ 18 → i ≠ j := fun j hj e => by subst e; omega
    rw [if_neg e20, if_neg (hn _ (by decide)), p b i hi0 (hn _ (by decide)) e23 e30,
      g2 b i (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide)), g b i e23]
    rw [if_neg (hn 8#5 (by decide))]
    exact rHi b i hi0 h18 e19 e20 e21 e22 e29 e30

end Q793
end

section
/-!
# q771: `ErrOk.put` for entry states whose queue already owns its blocks (`p.O ≠ []`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793

theorem returnSites_put : returnSites errPutAddr = [0x1003acc#64, 0x1003c24#64, 0x100483c#64,
    0x100492c#64, 0x10049f8#64, 0x1005224#64, 0x10052cc#64, 0x10053d0#64, 0x1005454#64,
    0x10055d4#64, 0x10056e4#64, 0x10057dc#64, 0x1005804#64, 0x100582c#64, 0x100598c#64,
    0x1005b7c#64, 0x1005d34#64, 0x1005fc4#64, 0x1006024#64, 0x10060d4#64, 0x1006188#64] := by
  decide +kernel

theorem putW_wrote (m : Memory) (st : BitVec 64) (top bot : Nat) (file ln : BitVec 64)
    (c : BitVec 32) (hst : st.toNat + 400 < 2 ^ 64) (hm : ∀ a, InRange st 400 a → IsRw m a) :
    Wrote (InRange st 400) m (putW st top bot file ln c m) := by
  have hj : (top + 1) % 16 < 16 := Nat.mod_lt _ (by decide)
  have blk : ∀ (o n : Nat), o + n ≤ 400 → InSet (InRange st 400) (st + BitVec.ofNat 64 o) n :=
    fun o n h => sub_range st 400 o n hst h
  have ks : ∀ (d n : Nat), d + n ≤ 24 →
      InSet (InRange st 400) (slot st ((top + 1) % 16) + BitVec.ofNat 64 d) n := by
    intro d n h; rw [slot_add]; exact blk _ n (by omega)
  have s0 : InSet (InRange st 400) (slot st ((top + 1) % 16)) 8 := fun i hi => by
    have h := ks 0 8 (by omega) i hi
    rwa [BitVec.add_zero] at h
  have rw' : ∀ {m' : Memory} {x : BitVec 64} {n : Nat}, Wrote (InRange st 400) m m' →
      InSet (InRange st 400) x n → RwN m' x n :=
    fun w h => w.rwN (fun i hi => hm _ (h i hi))
  have h64 : ∀ (m' : Memory) (x v : BitVec 64), Wrote (InRange st 400) m m' →
      InSet (InRange st 400) x 8 → Wrote (InRange st 400) m (m'.write64 x v) :=
    fun m' x v w h => w.trans (Wrote.w64 v h (rw' w h))
  have h32 : ∀ (m' : Memory) (x : BitVec 64) (v : BitVec 32), Wrote (InRange st 400) m m' →
      InSet (InRange st 400) x 4 → Wrote (InRange st 400) m (m'.write32 x v) :=
    fun m' x v w h => w.trans (Wrote.w32 v h (rw' w h))
  have h16 : ∀ (m' : Memory) (x : BitVec 64) (v : BitVec 16), Wrote (InRange st 400) m m' →
      InSet (InRange st 400) x 2 → Wrote (InRange st 400) m (m'.write16 x v) := by
    intro m' x v w h
    have r := rw' w h
    have w1 : Wrote (InRange st 400) m' (m'.write8 (x + 0#64) (v.extractLsb' 0 8)) :=
      Wrote.w8 _ (h 0 (by omega)) (r 0 (by omega))
    unfold Mem.write16
    exact w.trans (w1.trans (Wrote.w8 _ (h 1 (by omega)) (w1.isRw (r 1 (by omega)))))
  have a1 := h32 m _ (BitVec.ofNat 32 ((top + 1) % 16)) (Wrote.refl _ _) (blk 384 4 (by omega))
  have a2 : Wrote (InRange st 400) m (if (top + 1) % 16 = bot
      then (m.write32 (st + 0x180#64) (BitVec.ofNat 32 ((top + 1) % 16))).write32 (st + 0x184#64)
        (BitVec.ofNat 32 (((top + 1) % 16 + 1) % 16))
      else m.write32 (st + 0x180#64) (BitVec.ofNat 32 ((top + 1) % 16))) := by
    split
    · exact h32 _ _ _ a1 (blk 388 4 (by omega))
    · exact a1
  unfold putW
  have s16 : InSet (InRange st 400) (slot st ((top + 1) % 16) + 8#64 + 8#64) 8 := by
    rw [BitVec.add_assoc]; exact ks 16 8 (by omega)
  exact h32 _ _ _ (h16 _ _ _ (h64 _ _ _ (h64 _ _ _ (h64 _ _ _ a2 (ks 8 8 (by omega))) s16) s0)
    (ks 20 2 (by omega))) (ks 16 4 (by omega))

theorem putW_same (st : BitVec 64) (top bot : Nat) (file ln : BitVec 64) (c : BitVec 32)
    {m1 m2 : Memory} {a : BitVec 64} (h : m1.read8 a = m2.read8 a) :
    (putW st top bot file ln c m1).read8 a = (putW st top bot file ln c m2).read8 a := by
  unfold putW
  refine same_w32 _ _ (same_w16 _ _ (same_w64 _ _ (same_w64 _ _ (same_w64 _ _ ?_))))
  split
  · exact same_w32 _ _ (same_w32 _ _ h)
  · exact same_w32 _ _ h

/-- Reads outside entry `j`, `top` and `bottom` are not changed by `putW`. -/
theorem putW_read (m : Memory) (st : BitVec 64) (top bot : Nat) (file ln : BitVec 64)
    (c : BitVec 32) (o k : Nat)
    (h1 : o + k ≤ 24 * ((top + 1) % 16) ∨ 24 * ((top + 1) % 16) + 24 ≤ o)
    (h2 : o + k ≤ 384 ∨ 392 ≤ o) (ho : o + k ≤ 400) :
    (k = 4 → (putW st top bot file ln c m).read32 (st + BitVec.ofNat 64 o)
      = m.read32 (st + BitVec.ofNat 64 o)) ∧
    (k = 8 → (putW st top bot file ln c m).read64 (st + BitVec.ofNat 64 o)
      = m.read64 (st + BitVec.ofNat 64 o)) := by
  have hj : (top + 1) % 16 < 16 := Nat.mod_lt _ (by decide)
  have es : ∀ d : Nat, slot st ((top + 1) % 16) + BitVec.ofNat 64 d
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + d) := slot_add st _
  have e8 : slot st ((top + 1) % 16) + 8#64 = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 8) :=
    es 8
  have e16 : slot st ((top + 1) % 16) + 8#64 + 8#64
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 16) := by
    rw [BitVec.add_assoc]; exact es 16
  have e14 : slot st ((top + 1) % 16) + 0x14#64
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 20) := es 20
  have e10 : slot st ((top + 1) % 16) + 0x10#64
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 16) := es 16
  have e0 : slot st ((top + 1) % 16) = st + BitVec.ofNat 64 (24 * ((top + 1) % 16)) := rfl
  have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
  have e184 : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
  unfold putW
  dsimp only
  rw [e16, e8, e14, e10, e180, e184, e0]
  have ap : ∀ k o' n, o + k ≤ o' ∨ o' + n ≤ o → o + k < 2 ^ 32 → o' + n < 2 ^ 32 →
      Apart (st + BitVec.ofNat 64 o) k (st + BitVec.ofNat 64 o') n :=
    fun k o' n => apart_nat st o k o' n
  constructor <;> intro hk <;> subst hk
  · rw [read32_write32_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega)),
      read32_write16_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega)),
      read32_write64_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega)),
      read32_write64_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega)),
      read32_write64_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega))]
    split
    · rw [read32_write32_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega)),
        read32_write32_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega))]
    · rw [read32_write32_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega))]
  · rw [read64_write32_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega)),
      read64_write16_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega))]
    split
    · rw [read64_write32_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega)),
        read64_write32_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega))]
    · rw [read64_write32_apart _ _ _ _ (ap _ _ _ (by omega) (by omega) (by omega))]

theorem putW_code (m : Memory) (st : BitVec 64) (top bot : Nat) (file ln : BitVec 64)
    (c : BitVec 32) :
    (putW st top bot file ln c m).read32 (slot st ((top + 1) % 16) + 16#64) = c :=
  read32_write32_same _ _ _

theorem putW_data (m : Memory) (st : BitVec 64) (top bot : Nat) (file ln : BitVec 64)
    (c : BitVec 32) :
    (putW st top bot file ln c m).read64 (slot st ((top + 1) % 16) + 8#64) = 0#64 := by
  have hj : (top + 1) % 16 < 16 := Nat.mod_lt _ (by decide)
  have es : ∀ d : Nat, slot st ((top + 1) % 16) + BitVec.ofNat 64 d
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + d) := slot_add st _
  have e8 : slot st ((top + 1) % 16) + 8#64 = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 8) :=
    es 8
  have e16 : slot st ((top + 1) % 16) + 8#64 + 8#64
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 16) := by
    rw [BitVec.add_assoc]; exact es 16
  have e14 : slot st ((top + 1) % 16) + 0x14#64
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 20) := es 20
  have e10 : slot st ((top + 1) % 16) + 0x10#64
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 16) := es 16
  have e0 : slot st ((top + 1) % 16) = st + BitVec.ofNat 64 (24 * ((top + 1) % 16)) := rfl
  unfold putW
  dsimp only
  rw [e16, e8, e14, e10, e0,
    read64_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read64_write16_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read64_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read64_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read64_write64_same]

theorem putW_hdr (m : Memory) (st : BitVec 64) (top bot : Nat) (file ln : BitVec 64)
    (c : BitVec 32) (o : Nat) (h : 384 ≤ o) (ho : o + 4 ≤ 392) :
    (putW st top bot file ln c m).read32 (st + BitVec.ofNat 64 o)
      = (if (top + 1) % 16 = bot
          then (m.write32 (st + 0x180#64) (BitVec.ofNat 32 ((top + 1) % 16))).write32 (st + 0x184#64)
            (BitVec.ofNat 32 (((top + 1) % 16 + 1) % 16))
          else m.write32 (st + 0x180#64) (BitVec.ofNat 32 ((top + 1) % 16))).read32
          (st + BitVec.ofNat 64 o) := by
  have hj : (top + 1) % 16 < 16 := Nat.mod_lt _ (by decide)
  have es : ∀ d : Nat, slot st ((top + 1) % 16) + BitVec.ofNat 64 d
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + d) := slot_add st _
  have e8 : slot st ((top + 1) % 16) + 8#64 = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 8) :=
    es 8
  have e16 : slot st ((top + 1) % 16) + 8#64 + 8#64
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 16) := by
    rw [BitVec.add_assoc]; exact es 16
  have e14 : slot st ((top + 1) % 16) + 0x14#64
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 20) := es 20
  have e10 : slot st ((top + 1) % 16) + 0x10#64
      = st + BitVec.ofNat 64 (24 * ((top + 1) % 16) + 16) := es 16
  have e0 : slot st ((top + 1) % 16) = st + BitVec.ofNat 64 (24 * ((top + 1) % 16)) := rfl
  unfold putW
  dsimp only
  rw [e16, e8, e14, e10, e0,
    read32_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read32_write16_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read32_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read32_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
    read32_write64_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega))]

theorem putW_top (m : Memory) (st : BitVec 64) (top bot : Nat) (file ln : BitVec 64)
    (c : BitVec 32) :
    (putW st top bot file ln c m).read32 (st + 0x180#64) = BitVec.ofNat 32 ((top + 1) % 16) := by
  have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
  have e184 : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
  rw [e180, putW_hdr m st top bot file ln c 384 (by omega) (by omega), e180, e184]
  split
  · rw [read32_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
      read32_write32_same]
  · rw [read32_write32_same]

theorem putW_bot (m : Memory) (st : BitVec 64) (top bot : Nat) (file ln : BitVec 64)
    (c : BitVec 32) (h : m.read32 (st + 0x184#64) = BitVec.ofNat 32 bot) :
    (putW st top bot file ln c m).read32 (st + 0x184#64)
      = BitVec.ofNat 32 (putBot ((top + 1) % 16) bot) := by
  have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
  have e184 : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
  rw [e184, putW_hdr m st top bot file ln c 388 (by omega) (by omega), e180, e184]
  unfold putBot
  split
  · rw [read32_write32_same]
  · rw [read32_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
      ← e184]
    exact h

theorem put_ready (k : State → State) (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) HInv) (env : HeapEnv) :
    CtCallOut (kernelProgram k) errPutAddr
      (fun p s => (ErrCallPre HInv EInv env p s ∧
        (s.regs.read 0).setWidth 32 = BitVec.ofNat 32 p.lib ∧
        (s.regs.read 2).setWidth 32 = BitVec.ofNat 32 p.reason ∧
        p.lib < 2 ^ 32 ∧ p.reason < 2 ^ 32 ∧ ¬ (p.lib = 2 ∧ p.reason = 0) ∧
        ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ p.sec.regs i) ∧ p.O ≠ [])
      (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
      (fun p N s₀ s => ErrCallPost HInv EInv env p (errPush p.Q (errPack p.lib p.reason)) N s₀ s) := by
  refine ctCallOut_of_nruns k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨henv1, hdit1, hal1, hra1, ⟨⟨hH1, hE1, hOL, -, -, hsec, h30, ⟨hlo1, -, hstk1⟩, hoth1⟩, hw0, hw2,
    hlib, hreason, hnot, hpub⟩, hO⟩ := h1
  obtain ⟨henv2, hdit2, -, hra2, ⟨⟨hH2, hE2, -, -, -, -, -, ⟨-, -, hstk2⟩, -⟩, hw0', hw2', -⟩, -⟩ := h2
  obtain ⟨ret, hretE⟩ : ∃ r, r = s1.regs.read 30#5 := ⟨_, rfl⟩
  have hq : qcode ret = false := by
    have key : qcode (s1.regs.read 30) = false := by
      rw [returnSites_put] at hra1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hra1
      rcases hra1 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      all_goals (rw [h]; decide)
    rw [hretE]; exact key
  have hra2' : s2.regs.read 30#5 = ret := by
    obtain ⟨lreg, -⟩ := hlow
    rw [hretE]; exact (lreg 30#5 h30).symm
  replace hra1 : s1.regs.read 30#5 = ret := hretE.symm
  have hlow' := hlow
  obtain ⟨lreg, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hlow
  obtain ⟨S, hS⟩ : ∃ S : Bool → State, S = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have S1 : S false = s1 := by rw [hS]; rfl
  have S2 : S true = s2 := by rw [hS]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (S b) := by
    intro P a c b; cases b
    · rw [S1]; exact a
    · rw [S2]; exact c
  -- the initialised representation, with the same blocks in both runs
  obtain ⟨st, tb, top, bot, hOe, hR1, hQ1⟩ : ∃ st tb top bot, p.O = [(st, 400), (tb, 40)] ∧
      Ready env s1 st tb top bot ∧ p.Q = ringQ s1.mem st top bot := by
    rcases hE1 with ⟨h, -⟩ | h
    · exact absurd h hO
    · exact h
  obtain ⟨st', tb', top2, bot2, hOe2, hR2, hQ2⟩ : ∃ st tb top bot,
      p.O = [(st, 400), (tb, 40)] ∧ Ready env s2 st tb top bot ∧ p.Q = ringQ s2.mem st top bot := by
    rcases hE2 with ⟨h, -⟩ | h
    · exact absurd h hO
    · exact h
  have e := hOe.symm.trans hOe2
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e
  obtain ⟨e1, e2⟩ := e
  subst e1; subst e2
  have hst64 : st.toNat + 400 < 2 ^ 64 := by have := hR1.stOwn.2.2.1; omega
  have htb64 : tb.toNat + 40 < 2 ^ 64 := by have := hR1.tbOwn.2.2.1; omega
  have inO : ∀ a, InRange st 400 a ∨ InRange tb 40 a → InLive p.O a := by
    intro a h
    rcases h with h | h
    · exact ⟨(st, 400), by rw [hOe]; simp, h⟩
    · exact ⟨(tb, 40), by rw [hOe]; simp, h⟩
  have blk_pub : ∀ a, InRange st 400 a → ¬ p.sec.mem a := by
    intro a h hs
    rcases hsec a hs with ⟨-, h'⟩ | h'
    · exact h' (inO a (Or.inl h))
    · exact (hR1.stOwn.2.2.2 a h).2.1 h'
  have rd32 : ∀ o, o + 4 ≤ 400 →
      s1.mem.read32 (st + BitVec.ofNat 64 o) = s2.mem.read32 (st + BitVec.ofNat 64 o) := by
    intro o ho
    refine read32_congr (m := s2.mem) (m' := s1.mem) (P := InRange st 400)
      (fun a h => lmem a (blk_pub a h)) _ (sub_range st 400 o 4 hst64 ho)
  have etop : top2 = top := by
    have h := (hR1.topW.symm.trans ((rd32 0x180 (by omega)).trans hR2.topW))
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at h'
    have := hR1.topLt; have := hR2.topLt; omega
  have ebot : bot2 = bot := by
    have h := (hR1.botW.symm.trans ((rd32 0x184 (by omega)).trans hR2.botW))
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at h'
    have := hR1.botLt; have := hR2.botLt; omega
  rw [etop, ebot] at hR2 hQ2
  -- the statics and the stack
  have statics : ∀ s : State, EnvOk s → Ready env s st tb top bot →
      Statics s.mem tpAddr st tb := by
    intro s hv hR
    have rw_of : ∀ (x : BitVec 64) (n : Nat), (∀ i, i < n → ErrStatic (x + BitVec.ofNat 64 i)) →
        RwN s.mem x n := fun x n h i hi => errStatic_rw hv (h i hi)
    exact ⟨hR.once, hR.created, hR.key, by rw [tsd_tp]; exact hR.tsd, hR.tsd0, hR.tab0, hR.tbOwn.1,
      rw_of _ _ (es_bss _ (by decide) (by decide)), rw_of _ _ (es_bss _ (by decide) (by decide)),
      rw_of _ _ (es_bss _ (by decide) (by decide)), by rw [tsd_tp]; exact rw_of _ _ es_tsd,
      rw_of _ _ es_musl,
      fun i hi => (hR.tbOwn.2.2.2 _ (inRange_add tb 40 i htb64 (by omega))).1⟩
  have stk2 : ∀ a, stackBelow p.stackLo s1.sp a → IsRw s2.mem a := by
    intro a h
    rw [lsp] at h
    exact (hstk2 a h).1
  have hlo : p.stackLo.toNat + 16384 ≤ s1.sp.toNat := hlo1
  have hlo128 : (s1.sp - 128#64).toNat + 128 ≤ s1.sp.toNat := fr_lo _ (by omega)
  have subF : ∀ a, stackBelow (s1.sp - 128#64) s1.sp a → stackBelow p.stackLo s1.sp a :=
    fun a h => fr_sub (by omega) h
  have static_stack : ∀ (x : BitVec 64) (n : Nat), (∀ i, i < n → ErrStatic (x + BitVec.ofNat 64 i)) →
      ∀ i, i < n → ¬ stackBelow p.stackLo s1.sp (x + BitVec.ofNat 64 i) :=
    fun x n h i hi hs => (hstk1 _ hs).2 (errStatic_image (h i hi))
  have apart : StackApart (stackBelow p.stackLo s1.sp) tpAddr tb := by
    refine ⟨static_stack _ _ (es_bss _ (by decide) (by decide)),
      static_stack _ _ (es_bss _ (by decide) (by decide)),
      static_stack _ _ (es_bss _ (by decide) (by decide)), by rw [tsd_tp]; exact static_stack _ _ es_tsd,
      static_stack _ _ es_musl, ?_⟩
    intro i hi hs
    exact (hR1.tbOwn.2.2.2 _ (inRange_add tb 40 i htb64 (by omega))).2.1 (hoth1 _ hs)
  have blk_stack : ∀ a, InRange st 400 a → ¬ stackBelow p.stackLo s1.sp a :=
    fun a h hs => (hR1.stOwn.2.2.2 a h).2.1 (hoth1 a hs)
  have good : Good S := by
    intro b; cases b
    · rw [S1]; exact ⟨code_of_loaded hi1, hrun1, hdit1⟩
    · rw [S2]; exact ⟨code_of_loaded hi2, lst ▸ hrun1, hdit2⟩
  -- the two runs
  have hfile : s2.regs.read 3#5 = s1.regs.read 3#5 := (lreg 3#5 (hpub 3#5 (by decide))).symm
  have hline : s2.regs.read 4#5 = s1.regs.read 4#5 := (lreg 4#5 (hpub 4#5 (by decide))).symm
  obtain ⟨file, hfileE⟩ : ∃ f, f = s1.regs.read 3#5 := ⟨_, rfl⟩
  obtain ⟨line, hlineE⟩ : ∃ f, f = s1.regs.read 4#5 := ⟨_, rfl⟩
  obtain ⟨ln, hln⟩ : ∃ f : BitVec 64, f = (line.setWidth 32).setWidth 64 := ⟨_, rfl⟩
  obtain ⟨c, hcE⟩ : ∃ c, c = errPack p.lib p.reason := ⟨_, rfl⟩
  have run : Reach k S S (fun T => PutEnd S (stackBelow (s1.sp - 128#64) s1.sp) ret
      (putW st top bot file ln c) T) := by
    rw [hln, hcE]
    refine put_exec S s1.sp tpAddr st tb (s1.sp - 128#64) ret file line top bot p.lib p.reason good
      (both (P := fun s => s.pc = 0x1004f38#64) hpc1 (lpc ▸ hpc1))
      (both (P := fun s => s.sp = s1.sp) rfl lsp.symm) hal1 hlo128
      (both (P := fun s => s.tpidrEl0 = tpAddr) henv1.1 henv2.1)
      (both (P := fun s => s.regs.read 30#5 = ret) hra1 hra2') hq
      (both (P := fun s => (s.regs.read 0#5).setWidth 32 = BitVec.ofNat 32 p.lib) hw0 hw0')
      (both (P := fun s => (s.regs.read 2#5).setWidth 32 = BitVec.ofNat 32 p.reason) hw2 hw2')
      (both (P := fun s => s.regs.read 3#5 = file) hfileE.symm (hfile.trans hfileE.symm))
      (both (P := fun s => s.regs.read 4#5 = line) hlineE.symm (hline.trans hlineE.symm))
      hlib hreason hnot
      (both (P := fun s => Statics s.mem tpAddr st tb) (statics _ henv1 hR1)
        (statics _ henv2 hR2))
      (both (P := fun s => ∀ a, stackBelow (s1.sp - 128#64) s1.sp a → IsRw s.mem a)
        (fun a h => (hstk1 a (subF a h)).1) (fun a h => stk2 a (subF a h)))
      (errStackApart_mono apart subF) hR1.stOwn.1 (fun a h hs => blk_stack a h (subF a hs))
      (both (P := fun s => ∀ a, InRange st 400 a → IsRw s.mem a)
        (fun a h => (hR1.stOwn.2.2.2 a h).1) (fun a h => (hR2.stOwn.2.2.2 a h).1))
      hst64 hR1.topLt hR1.botLt
      (both (P := fun s => s.mem.read32 (st + 0x180#64) = BitVec.ofNat 32 top) hR1.topW hR2.topW)
      (both (P := fun s => s.mem.read32 (st + 0x184#64) = BitVec.ofNat 32 bot) hR1.botW hR2.botW)
      (both (P := fun s => ∀ j, j < 16 → s.mem.read64 (slot st j + 8#64) = 0#64) hR1.data hR2.data)
      _ (fun T h => h)
  obtain ⟨tr, T, hruns, hcs, heqv, hge⟩ := run (fun _ => Nat.le_refl _)
  have r1 := hruns false
  have r2 := hruns true
  rw [S1] at r1
  rw [S2] at r2
  have c1 := hcs false
  have c2 := hcs true
  rw [S1] at c1
  rw [S2] at c2
  -- the block writes
  have sub : ∀ (o n : Nat), o + n ≤ 400 → InSet (InRange st 400) (st + BitVec.ofNat 64 o) n :=
    fun o n h => sub_range st 400 o n hst64 h
  have eo : ∀ j c : Nat, slot st j + BitVec.ofNat 64 c = st + BitVec.ofNat 64 (24 * j + c) :=
    slot_add st
  have wblk : ∀ m : Memory, (∀ a, InRange st 400 a → IsRw m a) →
      Wrote (InRange st 400) m (putW st top bot file ln c m) :=
    fun m hm => putW_wrote m st top bot file ln c hst64 hm
  have same : ∀ (m1 m2 : Memory) a, m1.read8 a = m2.read8 a →
      (putW st top bot file ln c m1).read8 a = (putW st top bot file ln c m2).read8 a :=
    fun m1 m2 a h => putW_same st top bot file ln c h
  -- the whole write set of each run
  have total : ∀ b, (∀ a, stackBelow (s1.sp - 128#64) s1.sp a → IsRw (S b).mem a) →
      (∀ a, InRange st 400 a → IsRw (S b).mem a) →
      ∃ M4, Wrote (stackBelow (s1.sp - 128#64) s1.sp) (S b).mem M4 ∧ (T b).mem = putW st top bot file ln c M4 ∧
        Wrote (InRange st 400) M4 (T b).mem ∧
        Wrote (fun a => stackBelow (s1.sp - 128#64) s1.sp a ∨ InRange st 400 a) (S b).mem (T b).mem := by
    intro b _ hb
    obtain ⟨M4, w4, e⟩ := hge.mem b
    have w := wblk M4 (fun a h => w4.isRw (hb a h))
    rw [← e] at w
    exact ⟨M4, w4, e, w, (w4.mono fun _ h => Or.inl h).trans (w.mono fun _ h => Or.inr h)⟩
  have hrw1 : ∀ a, InRange st 400 a → IsRw (S false).mem a := by
    rw [S1]; exact fun a h => (hR1.stOwn.2.2.2 a h).1
  have hrw2 : ∀ a, InRange st 400 a → IsRw (S true).mem a := by
    rw [S2]; exact fun a h => (hR2.stOwn.2.2.2 a h).1
  obtain ⟨M1, w41, e41, wb1, wt1⟩ := total false (by rw [S1]; exact fun a h => (hstk1 a (subF a h)).1) hrw1
  obtain ⟨M2, w42, e42, wb2, wt2⟩ := total true (by rw [S2]; exact fun a h => stk2 a (subF a h)) hrw2
  rw [S1] at w41 wt1
  rw [S2] at w42 wt2
  -- the postcondition, for either run
  have post : ∀ b (s : State), S b = s → Ready env s st tb top bot → EnvOk s →
      HInv env p.L p.R p.b p.n p.t s → s.sp = s1.sp →
      s.regs.read 30#5 = ret → ImageLoaded s →
      (∀ a, stackBelow (s1.sp - 128#64) s1.sp a → IsRw s.mem a ∧ env.others a ∧
        ¬ InImage a) →
      s.mem.read32 (st + 0x180#64) = BitVec.ofNat 32 top →
      s.mem.read32 (st + 0x184#64) = BitVec.ofNat 32 bot →
      (∀ j, j < 16 → s.mem.read32 (slot st j + 16#64) = s1.mem.read32 (slot st j + 16#64)) →
      EnvKept s (T b) ∧ (T b).dit = s.dit ∧ ImageLoaded (T b) ∧
        ErrCallPost HInv EInv env p (errPush p.Q (errPack p.lib p.reason)) [] s (T b) := by
    intro b s hSb hR hv hHI hsp hra himg hstk htopW hbotW hcodes
    obtain ⟨hv, hstatus, htpT, hfpsr, hditT, hexcl, hos⟩ := hge.rest b
    rw [hSb] at hv hstatus htpT hfpsr hditT hexcl hos
    have hrun : s.status = .Running := by
      have := (good b).2.1; rwa [hSb] at this
    obtain ⟨M4, w4, eT, wb, wt⟩ := total b
      (by rw [hSb]; exact fun a h => (hstk a h).1)
      (by rw [hSb]; exact fun a h => (hR.stOwn.2.2.2 a h).1)
    rw [hSb] at w4 wt
    have hArw : ∀ x, stackBelow (s1.sp - 128#64) s1.sp x ∨ InRange st 400 x → IsRw s.mem x := by
      rintro x (h | h)
      · exact (hstk x h).1
      · exact (hR.stOwn.2.2.2 x h).1
    have hAimg : ImageLoaded (T b) := by
      refine imageLoaded_of himg wt ?_ hArw
      rintro x (h | h) hgot
      · exact (hstk x h).2.2 (got_image hgot)
      · exact (hR.stOwn.2.2.2 x h).2.2 (got_image hgot)
    have hmemO : ∀ a, ¬ (stackBelow (s1.sp - 128#64) s1.sp a ∨ InRange st 400 a) →
        (T b).mem.read8 a = s.mem.read8 a := wt.rd
    have notblk_static : ∀ a, ErrStatic a →
        ¬ (stackBelow (s1.sp - 128#64) s1.sp a ∨ InRange st 400 a) := by
      rintro a h (hs | hs)
      · exact (hstk a hs).2.2 (errStatic_image h)
      · exact (hR.stOwn.2.2.2 a hs).2.2 (errStatic_image h)
    have hkept : EnvKept s (T b) := envKept_of_wrote wt (by
      rintro a (h | h)
      · exact (hstk a h).2.2
      · exact (hR.stOwn.2.2.2 a h).2.2) htpT
    refine ⟨hkept, hditT, hAimg, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl,
      fun e he => absurd he List.not_mem_nil, ?_⟩
    · refine ⟨hstatus.trans hrun, by rw [hge.pc b]; exact hra.symm, ?_, ?_, ?_⟩
      · rw [hge.sp b, hSb]
      · intro i h19 h29
        have := hge.keep b i (fun e => by subst e; exact absurd h19 (by decide)) (by omega)
        rwa [hSb] at this
      · intro i _ _
        rw [hv]
    · -- memory frame
      intro a ha
      refine ⟨wt.perm a, wt.vm a, hmemO a ?_⟩
      rintro (h | h)
      · exact ha (Or.inr (Or.inr (Or.inl (by rw [hsp]; exact subF a h))))
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (inO a (Or.inl h)))))))
    · exact fun a _ => ⟨wt.perm a, wt.vm a⟩
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · rw [hos]
    · -- the representations
      simp only [if_true, List.append_nil, Nat.zero_mul, Nat.sub_zero]
      refine ⟨hH.frame env p.L p.R p.b p.n p.t s (T b) hHI ?_, ?_⟩
      · refine ⟨fun a => ⟨wt.perm a, wt.vm a⟩, fun a hl ho _ => hmemO a ?_, by rw [hos],
          by rw [hos], by unfold CpuState.physMemAvail; rw [hos], htpT⟩
        rintro (h | h)
        · rw [← hsp] at h
          exact ho ((hstk a (by rw [← hsp]; exact h)).2.1)
        · exact hl ⟨(st, 400), hOL _ (by rw [hOe]; simp), h⟩
      have mem_static : ∀ a, ErrStatic a → (T b).mem.read8 a = s.mem.read8 a :=
        fun a h => hmemO a (notblk_static a h)
      have mem_tb : ∀ a, InRange tb 40 a → (T b).mem.read8 a = s.mem.read8 a := by
        intro a h
        refine hmemO a ?_
        rintro (hs | hs)
        · exact (hR.tbOwn.2.2.2 a h).2.1 (hstk a hs).2.1
        · exact hR.apart a hs h
      refine Or.inr ?_
      -- statics and the table are not written
      have r32 : ∀ x : BitVec 64, (∀ i, i < 4 → ErrStatic (x + BitVec.ofNat 64 i)) →
          (T b).mem.read32 x = s.mem.read32 x := fun x h =>
        read32_congr (P := ErrStatic) mem_static x h
      have r64 : ∀ x : BitVec 64, (∀ i, i < 8 → ErrStatic (x + BitVec.ofNat 64 i)) →
          (T b).mem.read64 x = s.mem.read64 x := fun x h =>
        read64_congr (P := ErrStatic) mem_static x h
      have own : ∀ x n, Owned env s.mem x n → Owned env (T b).mem x n := fun x n h =>
        ⟨h.1, h.2.1, h.2.2.1, fun a ha => ⟨wt.isRw (h.2.2.2 a ha).1, (h.2.2.2 a ha).2⟩⟩
      -- the block: bytes `top`, the other entries, and the new `bottom`
      have blkr : ∀ (o n : Nat), o + n ≤ 400 → ∀ i, i < n →
          ¬ stackBelow (s1.sp - 128#64) s1.sp (st + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
        fun o n h i hi hs => blk_stack _ (sub o n h i hi) (subF _ hs)
      have m4_32 : ∀ o, o + 4 ≤ 400 → M4.read32 (st + BitVec.ofNat 64 o)
          = s.mem.read32 (st + BitVec.ofNat 64 o) := fun o h => read32_wrote w4 (blkr o 4 h)
      have m4_64 : ∀ o, o + 8 ≤ 400 → M4.read64 (st + BitVec.ofNat 64 o)
          = s.mem.read64 (st + BitVec.ofNat 64 o) := fun o h => read64_wrote w4 (blkr o 8 h)
      have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
      have e184 : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
      have esl : ∀ i c : Nat, slot st i + BitVec.ofNat 64 c = st + BitVec.ofNat 64 (24 * i + c) := eo
      have hj : (top + 1) % 16 < 16 := Nat.mod_lt _ (by decide)
      have hb' : putBot ((top + 1) % 16) bot < 16 := by
        unfold putBot; split
        · exact Nat.mod_lt _ (by decide)
        · exact hR.botLt
      have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
      have e184 : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
      have e188 : st + 0x188#64 = st + BitVec.ofNat 64 392 := rfl
      have top4 : (T b).mem.read32 (st + 0x180#64) = BitVec.ofNat 32 ((top + 1) % 16) := by
        rw [eT]; exact putW_top _ _ _ _ _ _ _
      have bot4 : (T b).mem.read32 (st + 0x184#64)
          = BitVec.ofNat 32 (putBot ((top + 1) % 16) bot) := by
        rw [eT]; exact putW_bot _ _ _ _ _ _ _ ((read32_wrote w4 (blkr 388 4 (by omega))).trans hbotW)
      have free4 : (T b).mem.read64 (st + 0x188#64) = 0#64 := by
        rw [eT, e188, (putW_read M4 st top bot file ln c 392 8 (Or.inr (by omega)) (by omega)
          (by omega)).2 rfl, m4_64 392 (by omega), ← e188]
        exact hR.toFree
      have data' : ∀ i, i < 16 → (T b).mem.read64 (slot st i + 8#64) = 0#64 := by
        intro i hi
        have hs : slot st i + 8#64 = st + BitVec.ofNat 64 (24 * i + 8) := eo i 8
        rw [eT]
        by_cases hij : i = (top + 1) % 16
        · rw [hij]; exact putW_data _ _ _ _ _ _ _
        · rw [hs, (putW_read M4 st top bot file ln c (24 * i + 8) 8 (by omega) (by omega)
            (by omega)).2 rfl, m4_64 _ (by omega), ← hs]
          exact hR.data i hi
      have hring : ringQ (T b).mem st ((top + 1) % 16) (putBot ((top + 1) % 16) bot)
          = errPush p.Q (errPack p.lib p.reason) := by
        rw [hQ1, ← hcE]
        unfold ringQ
        refine ring_push (fun i => s1.mem.read32 (slot st i + 16#64))
          (fun i => (T b).mem.read32 (slot st i + 16#64)) top bot c hR.topLt hR.botLt ?_ ?_
        · show (T b).mem.read32 (slot st ((top + 1) % 16) + 16#64) = c
          rw [eT]; exact putW_code _ _ _ _ _ _ _
        · intro i hi hij
          have hs : slot st i + 16#64 = st + BitVec.ofNat 64 (24 * i + 16) := eo i 16
          show (T b).mem.read32 (slot st i + 16#64) = s1.mem.read32 (slot st i + 16#64)
          rw [← hcodes i hi, eT, hs, (putW_read M4 st top bot file ln c (24 * i + 16) 4 (by omega)
            (by omega) (by omega)).1 rfl, m4_32 _ (by omega)]
      refine ⟨st, tb, (top + 1) % 16, putBot ((top + 1) % 16) bot, hOe,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, own _ _ hR.stOwn, own _ _ hR.tbOwn,
        hR.apart, hj, hb', top4, bot4, data', free4⟩, hring.symm⟩
      · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact hR.once
      · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact hR.created
      · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact hR.key
      · rw [r64 _ es_tsd]; exact hR.tsd
      · rw [r64 _ es_musl]; exact hR.tsd0
      · rw [read64_congr (P := InRange tb 40) mem_tb tb
          (fun i hi => inRange_add tb 40 i htb64 (by omega))]
        exact hR.tab0
  refine ⟨T false, T true, tr false, tr true, r1, r2, c1, c2, heqv, ?_⟩
  have p1 := post false s1 S1 hR1 henv1 hH1 rfl hra1 hi1 (fun a h => ⟨(hstk1 a (subF a h)).1, hoth1 a (subF a h), (hstk1 a (subF a h)).2⟩) hR1.topW hR1.botW (fun _ _ => rfl)
  have rd32 : ∀ o, o + 4 ≤ 400 →
      s1.mem.read32 (st + BitVec.ofNat 64 o) = s2.mem.read32 (st + BitVec.ofNat 64 o) := by
    intro o ho
    refine read32_congr (m := s2.mem) (m' := s1.mem) (P := InRange st 400)
      (fun a h => lmem a (blk_pub a h)) _ (sub_range st 400 o 4 hst64 ho)
  have p2 := post true s2 S2 hR2 henv2 hH2 lsp.symm hra2' hi2
    (fun a h => ⟨(hstk2 a (lsp ▸ subF a h)).1, hoth1 a (subF a h),
      (hstk2 a (lsp ▸ subF a h)).2⟩) hR2.topW hR2.botW (fun j hj => by
      have e : slot st j + 16#64 = st + BitVec.ofNat 64 (24 * j + 16) := eo j 16
      rw [e]; exact (rd32 _ (by omega)).symm)
  refine ⟨p1.2.2.1, p2.2.2.1, [], ?_, ⟨p1.1, p1.2.1, p1.2.2.2⟩, ⟨p2.1, p2.2.1, p2.2.2.2⟩⟩
  -- low equivalence at the return
  have rest1 := hge.rest false
  have rest2 := hge.rest true
  rw [S1] at rest1
  rw [S2] at rest2
  obtain ⟨v1, st1', tp1, fp1, d1, ex1, os1⟩ := rest1
  obtain ⟨v2, st2', tp2, fp2, d2, ex2, os2⟩ := rest2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : ¬ (p.sec.regs i ∨ (i.toNat ≤ 18 ∧ ¬ i = 0#5)) := hi
    by_cases h0 : i = 0#5
    · subst h0
      rw [hge.x0 false, hge.x0 true]
    · have h18 : 18 < i.toNat := Nat.lt_of_not_le fun h => hi' (Or.inr ⟨h, h0⟩)
      rw [hge.keep false i h0 h18, hge.keep true i h0 h18, S1, S2]
      exact lreg i (fun h => hi' (Or.inl h))
  · intro i hi
    rw [v1, v2]
    exact lvl i (fun h => hi (Or.inl h))
  · exact fun i hi => absurd trivial hi
  · exact fun h => absurd trivial h
  · intro a; rw [wt1.perm a, wt2.perm a]; exact lperm a
  · intro a; rw [wt1.vm a, wt2.vm a]; exact lvm a
  · intro a ha
    have ha' : ¬ (p.sec.mem a ∨ stackBelow p.stackLo s1.sp a) := ha
    rw [e41, e42]
    refine same _ _ _ ?_
    rw [w41.rd a (fun h => ha' (Or.inr (subF a h))), w42.rd a (fun h => ha' (Or.inr (subF a h)))]
    exact lmem a (fun h => ha' (Or.inl h))
  · rw [hge.sp false, hge.sp true, S1, S2]; exact lsp
  · rw [hge.pc false, hge.pc true]
  · rw [tp1, tp2]; exact ltp
  · rw [fp1, fp2]; exact lfpsr
  · rw [d1, d2]; exact ldit
  · rw [ex1, ex2]; exact lexcl
  · rw [st1', st2']; exact lst
  · rw [os1, os2]; exact los

end Q793
end

section
/-!
# q793: `ErrOk` from the first-use calls (session-13 bundles)

Everything of `exists_errOk_of_heapOk_v2` except the three calls from an unused queue (`p.O = []`):
`ErrOk` with `EInv` follows from `HeapOk_v2` and those three.
-/

open Arm64 ChachaPolyCt

namespace Q793

/-- A call contract follows from the two cases of a condition on the shared parameters. -/
theorem ctCallOut_split {prog : Program} {entry : BitVec 64} {P W : Type}
    {Pre : P → State → Prop} {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} (C : P → Prop)
    (h1 : CtCallOut prog entry (fun p s => Pre p s ∧ C p) secIn secOut Post)
    (h2 : CtCallOut prog entry (fun p s => Pre p s ∧ ¬ C p) secIn secOut Post) :
    CtCallOut prog entry Pre secIn secOut Post := by
  refine ⟨fun p s₁ s₂ a b c d e f g h i => ?_, fun p s a b c d g => ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := g
    obtain ⟨k1, k2, k3, k4, k5⟩ := h
    by_cases hC : C p
    · exact h1.1 p s₁ s₂ a b c d e f ⟨g1, g2, g3, g4, g5, hC⟩ ⟨k1, k2, k3, k4, k5, hC⟩ i
    · exact h2.1 p s₁ s₂ a b c d e f ⟨g1, g2, g3, g4, g5, hC⟩ ⟨k1, k2, k3, k4, k5, hC⟩ i
  · obtain ⟨g1, g2, g3, g4, g5⟩ := g
    by_cases hC : C p
    · exact h1.2 p s a b c d ⟨g1, g2, g3, g4, g5, hC⟩
    · exact h2.2 p s a b c d ⟨g1, g2, g3, g4, g5, hC⟩

theorem errOk_of_firstUse (k : State → State)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) HInv)
    (put0 : ∀ env, CtCallOut (kernelProgram k) errPutAddr
      (fun p s => (ErrCallPre HInv EInv env p s ∧
        (s.regs.read 0).setWidth 32 = BitVec.ofNat 32 p.lib ∧
        (s.regs.read 2).setWidth 32 = BitVec.ofNat 32 p.reason ∧
        p.lib < 2 ^ 32 ∧ p.reason < 2 ^ 32 ∧ ¬ (p.lib = 2 ∧ p.reason = 0) ∧
        ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ p.sec.regs i) ∧ p.O = [])
      (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
      (fun p N s₀ s =>
        ErrCallPost HInv EInv env p (errPush p.Q (errPack p.lib p.reason)) N s₀ s))
    (get0 : ∀ env, CtCallOut (kernelProgram k) errGetAddr
      (fun p s => ErrCallPre HInv EInv env p s ∧ p.O = [])
      (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
      (fun p N s₀ s => ErrCallPost HInv EInv env p p.Q.tail N s₀ s ∧
        (s.regs.read 0).setWidth 32 = p.Q.head?.getD 0#32))
    (clear0 : ∀ env, CtCallOut (kernelProgram k) errClearAddr
      (fun p s => ErrCallPre HInv EInv env p s ∧ p.O = [])
      (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
      (fun p N s₀ s => ErrCallPost HInv EInv env p [] N s₀ s)) :
    ErrOk (kernelProgram k) HInv EInv where
  init := einv_init
  frame := einv_frame
  bound := einv_bound
  put := fun env => ctCallOut_split (fun p => p.O = []) (put0 env) (put_ready k HInv hH env)
  get := fun env => ctCallOut_split (fun p => p.O = []) (get0 env) (get_ready k HInv hH env)
  clear := fun env => ctCallOut_split (fun p => p.O = []) (clear0 env) (clear_ready k HInv hH env)

end Q793
end

section
/-!
# q784: a whole inner call inside the lockstep runs

`Q793.Reach` (since q784) relates the two runs' traces by `ctTraceEquiv`, so a callee that meets a
`CtCallOut` contract can be stepped over in one go: both runs enter it at the same public
parameter, and continue from its two stop states, which agree outside the callee's output secrets.
-/

open Arm64 ChachaPolyCt

namespace Q793



theorem err_reach_call {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (p : P)
    (hpc : ∀ b, (S b).pc = entry) (hrun : ∀ b, (S b).status = .Running)
    (hil : ∀ b, ImageLoaded (S b)) (hnot : ∀ b, ¬ CallStop (S b) (S b))
    (hpre : ∀ b, EnvOk (S b) ∧ (S b).dit = true ∧ (S b).sp.toNat % 16 = 0 ∧
      (S b).regs.read 30 ∈ returnSites entry ∧ Pre p (S b))
    (hlow : LowEq (secIn p) (S false) (S true))
    (hframe : ∀ b, (S b).sp.toNat < (s₀ b).sp.toNat)
    (hpostRun : ∀ b w s', Post p w (S b) s' → s'.status = .Running)
    (h : ∀ (T : Bool → State) (w : W), (∀ b, CallStop (S b) (T b)) → (∀ b, ImageLoaded (T b)) →
      LowEq (secOut p w (S false) (T false)) (T false) (T true) →
      (∀ b, EnvKept (S b) (T b) ∧ (T b).dit = (S b).dit ∧ Post p w (S b) (T b)) → Reach k s₀ T Q) :
    Reach k s₀ S Q := by
  intro _
  have run : ∀ b, ∃ t a, RunTo (kernelProgram k) (CallStop (S b)) (S b) t a := by
    intro b
    have := (hc.1 p (S b) (S b) (hpc b) (hrun b) (hil b) (hil b) (hnot b) (hnot b) (hpre b)
      (hpre b) (lowEq_refl _ _)).1
    exact Q793.Ossl.runTo_of_reaches this
  obtain ⟨t1, a1, r1⟩ := run false
  obtain ⟨t2, a2, r2⟩ := run true
  obtain ⟨heq, il1, il2, w, hlw, hp1, hp2⟩ :=
    (hc.1 p (S false) (S true) (hpc false) (hrun false) (hil false) (hil true) (hnot false)
      (hnot true) (hpre false) (hpre true) hlow).2 t1 t2 a1 a2 r1 r2
  obtain ⟨T, hT⟩ : ∃ T : Bool → State, T = fun b => bif b then t2 else t1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Bool → List Effect, A = fun b => bif b then a2 else a1 := ⟨_, rfl⟩
  have rT : ∀ b, RunTo (kernelProgram k) (CallStop (S b)) (S b) (T b) (A b) := by
    intro b; cases b
    · rw [hT, hA]; exact r1
    · rw [hT, hA]; exact r2
  have pT : ∀ b, EnvKept (S b) (T b) ∧ (T b).dit = (S b).dit ∧ Post p w (S b) (T b) := by
    intro b; cases b
    · rw [hT]; exact hp1
    · rw [hT]; exact hp2
  have cT : ∀ b, CallStop (S b) (T b) := fun b => runTo_stop (rT b)
  have spT : ∀ b, (T b).sp = (S b).sp := by
    intro b
    rcases cT b with ⟨-, -, e⟩ | ⟨c, e⟩ | ⟨c, e⟩
    · exact e
    · rw [hpostRun b w _ (pT b).2.2] at e; cases e
    · rw [hpostRun b w _ (pT b).2.2] at e; cases e
  have ilT : ∀ b, ImageLoaded (T b) := by
    intro b; cases b
    · rw [hT]; exact il1
    · rw [hT]; exact il2
  have lT : LowEq (secOut p w (S false) (T false)) (T false) (T true) := by
    rw [hT]; exact hlw
  obtain ⟨tr, S', hr, hcs, he, hq⟩ := h T w cT ilT lT pT
    (fun b => by rw [spT b]; exact Nat.le_of_lt (hframe b))
  have nest : ∀ b, RunTo (kernelProgram k) (NStop (S b)) (S b) (T b) (A b) := by
    intro b
    exact (hc.2 p (S b) (hpc b) (hrun b) (hil b) (hnot b) (hpre b)) _ _ (rT b)
  refine ⟨fun b => A b ++ tr b, S', fun b => nstop_compose (nest b) (hframe b) (hr b), hcs, ?_, hq⟩
  have e1 : A false = a1 := by rw [hA]; rfl
  have e2 : A true = a2 := by rw [hA]; rfl
  show ctTraceEquiv (A false ++ tr false) (A true ++ tr true)
  rw [e1, e2]
  exact ctTraceEquiv_append heq he

end Q793
end

section
/-!
# q793: `CRYPTO_get_thread_local(0)` on the queue's first use, in lockstep

The prologue, the `bl pthread_once` (composed with `PthreadOk.onceInit`), the checks of
`g_thread_local_key_created`, the `bl tss_get` (composed with `PthreadOk.getSpecific`), which
returns the null word 0 of `__pthread_tsd_main`, and the epilogue returning 0.
-/

open Arm64 ChachaPolyCt

namespace Q793

/-! ## Generic facts -/

theorem tl0_sub32 (sp : BitVec 64) (h : 32 ≤ sp.toNat) : (sp - 32#64).toNat = sp.toNat - 32 := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

/-- The 32 bytes of the frame: below `sp`, not below `sp - 32`. -/
theorem tl0_frame (lo sp : BitVec 64) (h : lo.toNat + 32 ≤ sp.toNat) (i : Nat) (hi : i < 32) :
    stackBelow lo sp (sp - 32#64 + BitVec.ofNat 64 i) ∧
      ¬ stackBelow lo (sp - 32#64) (sp - 32#64 + BitVec.ofNat 64 i) := by
  have h1 := tl0_sub32 sp (by omega)
  unfold stackBelow
  rw [toNat_add_of _ _ (by have := sp.isLt; omega), h1]
  omega

theorem tl0_below (lo sp a : BitVec 64) (h : 32 ≤ sp.toNat) (ha : stackBelow lo (sp - 32#64) a) :
    stackBelow lo sp a := by
  unfold stackBelow at *
  rw [tl0_sub32 sp h] at ha
  omega

theorem tl0_toNat_append_mul {a b : Nat} (x : BitVec a) (y : BitVec b) :
    (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem tl0_readLe_4 (m : Memory) (a : BitVec 64) : readLe m a 4 = (m.read32 a).toNat := by
  unfold readLe readLe readLe readLe readLe Mem.read32
  simp only [tl0_toNat_append_mul, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

theorem tl0_readLe_8 (m : Memory) (a : BitVec 64) : readLe m a 8 = (m.read64 a).toNat := by
  unfold readLe readLe readLe readLe readLe readLe readLe readLe readLe Mem.read64
  simp only [tl0_toNat_append_mul, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

theorem tl0_readLe_zero (m : Memory) : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → m.read8 (a + BitVec.ofNat 64 i) = 0#8) → readLe m a n = 0 := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold readLe
    have h0 := h 0 (by omega)
    rw [BitVec.add_zero] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 i])]
    rfl

theorem tl0_read32_of_readLe {m : Memory} {a : BitVec 64} {v : Nat} (h : readLe m a 4 = v)
    (hv : v < 2 ^ 32) : m.read32 a = BitVec.ofNat 32 v := by
  rw [tl0_readLe_4] at h
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem tl0_read64_of_readLe {m : Memory} {a : BitVec 64} {v : BitVec 64}
    (h : readLe m a 8 = v.toNat) : m.read64 a = v := by
  rw [tl0_readLe_8] at h
  exact BitVec.eq_of_toNat_eq h

/-! ## The tail: `cbz x0` taken, the epilogue -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem tl0_tail {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}
    (Y : Bool → State) (sp ret : BitVec 64) (v19 v29 : Bool → BitVec 64)
    (hg : Good Y) (hra : ∀ b, qcode ((s₀ b).regs.read 30) = false)
    (hpc : ∀ b, (Y b).pc = 0x1006704#64) (hsp : ∀ b, (Y b).sp = sp - 32#64)
    (hal : sp.toNat % 16 = 0) (h32 : 32 ≤ sp.toNat)
    (hsp0 : ∀ b, sp.toNat ≤ (s₀ b).sp.toNat)
    (h0 : ∀ b, (Y b).regs.read 0#5 = 0#64)
    (hrw : ∀ b, RwN (Y b).mem (sp - 32#64) 32)
    (m29 : ∀ b, (Y b).mem.read64 (sp - 32#64) = v29 b)
    (m30 : ∀ b, (Y b).mem.read64 (sp - 24#64) = ret)
    (m19 : ∀ b, (Y b).mem.read64 (sp - 16#64) = v19 b)
    (h : Reach k s₀ (fun b => { Y b with
      regs := (((Y b).regs.write 19#5 (v19 b)).write 29#5 (v29 b)).write 30#5 ret,
      sp := sp, pc := ret }) Q) :
    Reach k s₀ Y Q := by
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (s₀ b).regs.read 30 :=
    fun pc hq b => ne_ra (hra b) hq
  have al : ((sp - 32#64) &&& 0xf#64 == 0#64) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, tl0_sub32 sp h32]
    rw [show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_ofNat]
    omega
  have e24 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have rw16 : ∀ b, RwN (Y b).mem (sp - 16#64) 8 := by
    intro b i hi
    have e : sp - 16#64 + BitVec.ofNat 64 i = sp - 32#64 + BitVec.ofNat 64 (16 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [e]; exact hrw b _ (by omega)
  have rw24 : ∀ b, RwN (Y b).mem (sp - 24#64) 8 := by
    intro b i hi
    have e : sp - 24#64 + BitVec.ofNat 64 i = sp - 32#64 + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [e]; exact hrw b _ (by omega)
  -- cbz x0 (taken)
  refine stepA 0x1006704#64 22276 (.cbz .W64 false (.gpr 0#5) 0x10#64)
    (fun _ s => { s with pc := 0x1006714#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, h0 b, hpc b, CpuState.setPC]
  -- ldr x19, [sp, #16]
  refine stepLdr 0x1006714#64 22292 .W64 .X64 19#5 (.Offset .sp 0x10#64) (sp - 16#64) v19
    rfl rfl (by decide) (by decide) rfl hg (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) (fun b => ?_) (fun b => rw16 b) (fun b => m19 b) ?_
  · show ((Y b).sp &&& 0xf#64 == 0#64) = true
    rw [hsp b]; exact al
  · show ((Y b).sp + 0x10#64, (none : Option (Reg × BitVec 64))) = _
    rw [hsp b]
    exact Prod.ext (by show sp - 32#64 + 0x10#64 = sp - 16#64; bv_omega) rfl
  dsimp only [BitVec.reduceAdd]
  -- ldp x29, x30, [sp], #32
  refine stepLdpPost 0x1006718#64 22296 29#5 30#5 0x20#64 (sp - 32#64) v29 (fun _ => ret)
    rfl rfl (by decide) (by decide) rfl rfl hg (fun _ => rfl) (hne _ (by decide)) hsp
    (fun b => ?_) (fun b i hi => hrw b i (by omega)) (fun b => by rw [e24]; exact rw24 b)
    (fun b => m29 b) (fun b => by rw [e24]; exact m30 b) ?_
    (fun b => by rw [show sp - 32#64 + 0x20#64 = sp by bv_omega]; exact hsp0 b)
  · show ((Y b).sp &&& 0xf#64 == 0#64) = true
    rw [hsp b]; exact al
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x100671c#64 22300 (.ret (.gpr 30#5))
    (fun _ s => { s with pc := ret })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
  have esp : sp - 32#64 + 0x20#64 = sp := by bv_omega
  simp only [esp]
  exact h

/-! ## What the first call writes, and the statement's shapes -/

/-- The bytes `pthread_once`'s first call may write: `g_thread_local_init_once`,
`g_thread_local_key_created`, `g_thread_local_key`, musl's key machinery, the thread's `tsd`
pointer. -/
def TLOut (a : BitVec 64) : Prop :=
  InRange tlOnceAddr 12 a ∨ KeyBytes a ∨ InRange tdTsdAddr 8 a

/-- The secrets at the return: the caller's, the caller-saved registers except `x0`, the flags,
the stack below the entry `sp`. -/
def tl0Sec (sec : Secrets) (lo sp : BitVec 64) : Secrets :=
  Secrets.afterCall sec (fun i => i = 0#5) (stackBelow lo sp)

theorem tlOut_errStatic {a : BitVec 64} (h : TLOut a) : ErrStatic a := by
  simp only [TLOut, KeyBytes, ErrStatic, InRange, tlOnceAddr, keysAddr, nextKeyAddr, keyLockAddr,
    tdTsdAddr, bsslThreadLocalAddr, muslTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *
  omega

theorem frozen_not_tlOut {a : BitVec 64} (h : FrozenStatic a) : ¬ TLOut a := by
  simp only [FrozenStatic, InVmlock, vmlockAddr, InGot, InThreadDesc, InErrno, TLOut, KeyBytes, InRange, gotAddr, gotLen,
    libcAddr, threadDescAddr, errnoAddr, tdTsdUsedAddr, tlOnceAddr, keysAddr, nextKeyAddr,
    keyLockAddr, tdTsdAddr, BitVec.toNat_ofNat] at *
  omega

theorem isReadable_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨Perm.rw, h.1, rfl⟩, h.2⟩

theorem tl0_lowEq_regs {S : Secrets} {R : BitVec 5 → Prop} {y1 y2 : State} (h : LowEq S y1 y2)
    (r1 r2 : RegFile) (pc : BitVec 64) (hr : ∀ i, ¬ R i → r1.read i = r2.read i) :
    LowEq { S with regs := R } { y1 with regs := r1, pc := pc } { y2 with regs := r2, pc := pc } := by
  obtain ⟨a, b, c, d, e, f, g, i, -, rest⟩ := h
  exact ⟨hr, b, c, d, e, f, g, i, rfl, rest⟩

theorem tl0_lowEq_regs_sp {S : Secrets} {y1 y2 : State} (h : LowEq S y1 y2) (r1 r2 : RegFile)
    (sp pc : BitVec 64) (hr : ∀ i, ¬ S.regs i → r1.read i = r2.read i) :
    LowEq S { y1 with regs := r1, sp := sp, pc := pc } { y2 with regs := r2, sp := sp, pc := pc } := by
  obtain ⟨a, b, c, d, e, f, g, -, -, rest⟩ := h
  exact ⟨hr, b, c, d, e, f, g, rfl, rfl, rest⟩

/-- The keys table read through bytes that agree. -/
theorem keysOf_congr {m m' : Memory} (h : ∀ a, KeyBytes a → m'.read8 a = m.read8 a) :
    keysOf m' = keysOf m := by
  unfold keysOf
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  refine readLe_congr h 8 _ fun i hi => Or.inl ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add keysAddr 1024 _ (by decide) (by omega)

theorem keysOf_zero {m : Memory} (h : ∀ a, KeyBytes a → m.read8 a = 0#8) :
    keysOf m = List.replicate 128 0 := by
  unfold keysOf
  rw [show List.replicate 128 0 = (List.range 128).map (fun _ => (0 : Nat)) by
    rw [List.map_const', List.length_range]]
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  refine tl0_readLe_zero m 8 _ fun i hi => h _ (Or.inl ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add keysAddr 1024 _ (by decide) (by omega)

theorem firstFreeKey_zero : firstFreeKey (List.replicate 128 0) 0 = some 0 := by decide

/-- The secrets `pthread_once` is entered with: as at the return, with `x0`, `x1`, `x30` public. -/
def tl0Sec1 (sec : Secrets) (lo sp : BitVec 64) : Secrets :=
  { tl0Sec sec lo sp with regs := fun i => (tl0Sec sec lo sp).regs i ∧ i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 30#5 }

/-- The secrets `tss_get` is entered with: as at the return, with `x0`, `x8`, `x30` public. -/
def tl0Sec2 (sec : Secrets) (lo sp : BitVec 64) : Secrets :=
  { tl0Sec sec lo sp with regs := fun i => (tl0Sec sec lo sp).regs i ∧ i ≠ 0#5 ∧ i ≠ 8#5 ∧ i ≠ 30#5 }

/-- The secrets after a pthread call entered below the frame are the return's. -/
theorem tl0_sub_out (sec sec' : Secrets) (lo sp sp' : BitVec 64) (h32 : 32 ≤ sp.toNat)
    (hsp' : sp' = sp - 32#64)
    (hr : ∀ i, sec'.regs i → (tl0Sec sec lo sp).regs i) (hv : sec'.vlo = (tl0Sec sec lo sp).vlo)
    (hm : sec'.mem = (tl0Sec sec lo sp).mem) :
    Secrets.Sub (Secrets.afterCall sec' (fun i => i = 0#5) (stackBelow lo sp'))
      (tl0Sec sec lo sp) := by
  subst hsp'
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun _ _ => trivial, fun _ => trivial, fun a ha => ?_⟩
  · rcases hi with hi | hi
    · exact hr i hi
    · exact Or.inr hi
  · rcases hi with hi | hi
    · rw [hv] at hi; exact hi
    · exact Or.inr hi
  · rcases ha with ha | ha
    · rw [hm] at ha; exact ha
    · exact Or.inr (tl0_below lo sp a h32 ha)

/-- The two runs at the return of `pthread_once` (`0x10066e8`). -/
structure TL0Mid (S : Bool → State) (lo sp ret : BitVec 64) (sec : Secrets) (T : Bool → State) :
    Prop where
  pc : ∀ b, (T b).pc = 0x10066e8#64
  spv : ∀ b, (T b).sp = sp - 32#64
  run : ∀ b, (T b).status = .Running
  dit : ∀ b, (T b).dit = true
  ret0 : ∀ b, retInt (T b) = 0#32
  saved : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 → (T b).regs.read i = (S b).regs.read i
  vsaved : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((T b).vregs.read i).extractLsb' 0 64 = ((S b).vregs.read i).extractLsb' 0 64
  tp : ∀ b, (T b).tpidrEl0 = (S b).tpidrEl0
  os : ∀ b, (T b).os = (S b).os
  il : ∀ b, ImageLoaded (T b)
  perm : ∀ b a, (T b).mem.perm a = (S b).mem.perm a ∧ (T b).mem.vmMeta a = (S b).mem.vmMeta a
  frame : ∀ b a, ¬ TLOut a → ¬ stackBelow lo sp a → (T b).mem.read8 a = (S b).mem.read8 a
  m29 : ∀ b, (T b).mem.read64 (sp - 32#64) = (S b).regs.read 29#5
  m30 : ∀ b, (T b).mem.read64 (sp - 24#64) = ret
  m19 : ∀ b, (T b).mem.read64 (sp - 16#64) = (S b).regs.read 19#5
  once : ∀ b, (T b).mem.read32 tlOnceAddr = 2#32
  created : ∀ b, (T b).mem.read32 tlKeyCreatedAddr = 1#32
  key : ∀ b, (T b).mem.read32 tlKeyAddr = 0#32
  tsd : ∀ b, (T b).mem.read64 tdTsdAddr = muslTsdAddr
  tsd0 : ∀ b, (T b).mem.read64 muslTsdAddr = 0#64
  keys : ∀ b, keysOf (T b).mem = (List.replicate 128 0).set 0 tlDestructorAddr.toNat
  nextKey : ∀ b, readLe (T b).mem nextKeyAddr 4 = 0
  keyLock : ∀ b j, j < 56 → (T b).mem.read8 (keyLockAddr + BitVec.ofNat 64 j) = 0#8
  low : LowEq (tl0Sec sec lo sp) (T false) (T true)

/-- The two runs at the return of `CRYPTO_get_thread_local(0)` on the queue's first use. -/
structure TL0End (S : Bool → State) (lo sp ret : BitVec 64) (sec : Secrets) (T : Bool → State) :
    Prop where
  pc : ∀ b, (T b).pc = ret
  spv : ∀ b, (T b).sp = sp
  run : ∀ b, (T b).status = .Running
  x0 : ∀ b, (T b).regs.read 0#5 = 0#64
  x30 : ∀ b, (T b).regs.read 30#5 = ret
  saved : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (S b).regs.read i
  vsaved : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((T b).vregs.read i).extractLsb' 0 64 = ((S b).vregs.read i).extractLsb' 0 64
  tp : ∀ b, (T b).tpidrEl0 = (S b).tpidrEl0
  os : ∀ b, (T b).os = (S b).os
  dit : ∀ b, (T b).dit = (S b).dit
  env : ∀ b, EnvKept (S b) (T b)
  il : ∀ b, ImageLoaded (T b)
  perm : ∀ b a, (T b).mem.perm a = (S b).mem.perm a ∧ (T b).mem.vmMeta a = (S b).mem.vmMeta a
  frame : ∀ b a, ¬ TLOut a → ¬ stackBelow lo sp a → (T b).mem.read8 a = (S b).mem.read8 a
  once : ∀ b, (T b).mem.read32 tlOnceAddr = 2#32
  created : ∀ b, (T b).mem.read32 tlKeyCreatedAddr = 1#32
  key : ∀ b, (T b).mem.read32 tlKeyAddr = 0#32
  tsd : ∀ b, (T b).mem.read64 tdTsdAddr = muslTsdAddr
  tsd0 : ∀ b, (T b).mem.read64 muslTsdAddr = 0#64
  keys : ∀ b, keysOf (T b).mem = (List.replicate 128 0).set 0 tlDestructorAddr.toNat
  nextKey : ∀ b, readLe (T b).mem nextKeyAddr 4 = 0
  keyLock : ∀ b j, j < 56 → (T b).mem.read8 (keyLockAddr + BitVec.ofNat 64 j) = 0#8
  low : LowEq (tl0Sec sec lo sp) (T false) (T true)

/-! ## From the return of `pthread_once` to the end -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem tl0_mid {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}
    (hP : PthreadOk (kernelProgram k)) (S T : Bool → State) (sp lo ret : BitVec 64)
    (sec : Secrets) (hra : ∀ b, qcode ((s₀ b).regs.read 30) = false)
    (hsp0 : ∀ b, sp.toNat ≤ (s₀ b).sp.toNat) (hal : sp.toNat % 16 = 0)
    (hlo : lo.toNat + 1056 ≤ sp.toNat) (hsp48 : sp.toNat ≤ 2 ^ 48)
    (hstk : ∀ b a, stackBelow lo sp a → IsRw (S b).mem a ∧ ¬ InImage a)
    (henv : ∀ b, EnvOk (S b)) (hsE : ∀ a, ErrStatic a → ¬ sec.mem a)
    (hditS : ∀ b, (S b).dit = true) (hlow : LowEq sec (S false) (S true))
    (hT : TL0Mid S lo sp ret sec T)
    (h : ∀ U, TL0End S lo sp ret sec U → Reach k s₀ U Q) :
    Reach k s₀ T Q := by
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (s₀ b).regs.read 30 :=
    fun pc hq b => ne_ra (hra b) hq
  have hg : Good T := fun b => ⟨code_of_loaded (hT.il b), hT.run b, hT.dit b⟩
  have h32 : 32 ≤ sp.toNat := by omega
  have rwS : ∀ b a, ErrStatic a → IsRw (T b).mem a :=
    fun b a ha => isRw_congr (hT.perm b a) (errStatic_rw (henv b) ha)
  have stS : ∀ b a, ErrStatic a → ¬ stackBelow lo sp a :=
    fun b a ha hs => (hstk b a hs).2 (errStatic_image ha)
  -- cbnz w0 (not taken)
  refine stepA 0x10066e8#64 22248 (.cbz .W32 true (.gpr 0#5) 0x38#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hT.pc
    (hne _ (by decide)) (fun b => ?_) ?_
  · have e : ((T b).regs.read 0#5).setWidth 32 = 0#32 := hT.ret0 b
    simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, e,
      CpuState.advancePC]
  simp only [hT.pc]
  dsimp only [BitVec.reduceAdd]
  have es : ∀ x : BitVec 64, x.toNat + 4 ≤ 0x1011080 → 0x1011020 ≤ x.toNat →
      ∀ i, i < 4 → ErrStatic (x + BitVec.ofNat 64 i) := fun x h1 h2 => es_bss x h2 h1
  -- adrp x8; ldr w8, [x8, #0x24]; cbz w8 (not taken); adrp x8; ldr w0, [x8, #0x28]; bl tss_get
  refine stepA 0x10066ec#64 22252 (.adr true (.gpr 8#5) 0xb000#64)
    (fun _ s => { s with regs := s.regs.write 8#5 0x1011000#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · exact exec_adrp _ 8#5 _ 0x10066ec#64 _ rfl rfl (by decide)
  dsimp only [BitVec.reduceAdd]
  refine stepLdr 0x10066f0#64 22256 .W32 .W32 8#5 (.Offset (.gpr 8#5) 0x24#64) 0x1011024#64
    (fun _ => 1#64) rfl rfl (by decide) (by decide) rfl hg (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => rfl) (fun b i hi => rwS b _ (es _ (by decide) (by decide) i hi))
    (fun b => ?_) ?_
  · show ((((T b).mem.read32 0x1011024#64).setWidth 64 |>.setWidth 32).setWidth 64) = 1#64
    rw [show (0x1011024#64 : BitVec 64) = tlKeyCreatedAddr from rfl, hT.created b]
    rfl
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10066f4#64 22260 (.cbz .W32 false (.gpr 8#5) 0x1c#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10066f8#64 22264 (.adr true (.gpr 8#5) 0xb000#64)
    (fun _ s => { s with regs := s.regs.write 8#5 0x1011000#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · exact exec_adrp _ 8#5 _ 0x10066f8#64 _ rfl rfl (by decide)
  dsimp only [BitVec.reduceAdd]
  refine stepLdr 0x10066fc#64 22268 .W32 .W32 0#5 (.Offset (.gpr 8#5) 0x28#64) 0x1011028#64
    (fun _ => 0#64) rfl rfl (by decide) (by decide) rfl hg (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => rfl) (fun b i hi => rwS b _ (es _ (by decide) (by decide) i hi))
    (fun b => ?_) ?_
  · show ((((T b).mem.read32 0x1011028#64).setWidth 64 |>.setWidth 32).setWidth 64) = 0#64
    rw [show (0x1011028#64 : BitVec 64) = tlKeyAddr from rfl, hT.key b]
    rfl
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1006700#64 22272 (.bl 0x7548#64)
    (fun _ s => { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + 0x7548#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  have hsub : ∀ b, (T b).sp.toNat < (s₀ b).sp.toNat := by
    intro b; rw [hT.spv b, tl0_sub32 sp h32]; have := hsp0 b; omega
  have pubS : ∀ b a, ErrStatic a → IsReadable (T b).mem a ∧ ¬ (tl0Sec2 sec lo sp).mem a := by
    intro b a ha
    refine ⟨isReadable_of_rw (rwS b a ha), ?_⟩
    rintro (h | h)
    · exact hsE a ha h
    · exact stS b a ha h
  refine err_reach_call hP.getSpecific ⟨tl0Sec2 sec lo sp, lo, ⟨0#64, 0#64, tpAddr, 0#64⟩⟩
    (fun b => rfl) (fun b => hT.run b) (fun b => hT.il b) (fun b => ?_) (fun b => ?_) ?_
    (fun b => by show (T b).sp.toNat < _; exact hsub b) (fun b w s' hp => hp.1.1.1) ?_
  · rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
    · simp [rd_write] at h1
    · rw [hT.run b] at h1; cases h1
    · rw [hT.run b] at h1; cases h1
  · have hspX : (T b).sp = sp - 32#64 := hT.spv b
    have pubIn : ∀ x : BitVec 64, x.toNat + 8 < 2 ^ 64 → (∀ a, InRange x 8 a → ErrStatic a) →
        PubBytes (tl0Sec2 sec lo sp) (T b) (x, 8) ∧
          ∀ a, InBuf (x, 8) a → ¬ stackBelow lo (T b).sp a := by
      intro x hx hE
      refine ⟨⟨by show x.toNat + 8 ≤ 2 ^ 64; omega, fun a ha => pubS b a (hE a ha)⟩,
        fun a ha hs => stS b a (hE a ha) ?_⟩
      rw [hspX] at hs
      exact tl0_below lo sp a h32 hs
    have tsdE : ∀ a, InRange tdTsdAddr 8 a → ErrStatic a := fun a h => Or.inr (Or.inr (Or.inl h))
    have muslE : ∀ a, InRange muslTsdAddr 8 a → ErrStatic a := by
      intro a h
      refine Or.inr (Or.inl ?_)
      simp only [InRange, muslTsdAddr, BitVec.toNat_ofNat] at *
      omega
    have hrd : readLe (T b).mem (tsdPtrAddr tpAddr) 8 = muslTsdAddr.toNat := by
      rw [show tsdPtrAddr tpAddr = tdTsdAddr from tsd_tp, tl0_readLe_8, hT.tsd b]
    refine ⟨⟨(hT.tp b).trans (henv b).1, fun a ha => isRw_congr (hT.perm b a) ((henv b).2.1 a ha),
      fun a ha => (hT.frame b a (frozen_not_tlOut (Or.inr (Or.inr (Or.inl ha))))
        (fun hs => (hstk b a hs).2 (vmlock_image ha))).trans ((henv b).2.2 a ha)⟩,
      hT.dit b, ?_, ?_, ⟨⟨fun i hi _ => ?_, fun j hj => ?_⟩, by simp [pthShape], by simp [pthShape],
      by simp [pthShape], fun i hi => ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_, ?_⟩, (hT.tp b).trans (henv b).1, by show (0#64 : BitVec 64).toNat < 128; decide,
      ?_, ?_⟩
    · show (T b).sp.toNat % 16 = 0
      rw [hspX, tl0_sub32 sp h32]; omega
    · simp [rd_write]
      decide +kernel
    · obtain rfl : i = 0 := by simp [pthShape] at hi; omega
      simp [pthShape, rd_write]
    · simp [pthShape] at hj
    · rintro ⟨-, h0, -⟩
      apply h0
      apply BitVec.eq_of_toNat_eq
      simp [pthShape] at hi
      simp only [BitVec.toNat_ofNat]
      omega
    · rintro ⟨-, -, -, h⟩; exact h rfl
    · simp [pthShape] at hx
    · simp [pthShape] at hx
    · simp [pthShape] at hx
    · simp [pthShape] at hx
    · simp [pthShape] at hx
    · show lo.toNat + 1024 ≤ (T b).sp.toNat ∧ (T b).sp.toNat ≤ 2 ^ 48 ∧
        ∀ a, stackBelow lo (T b).sp a → IsRw (T b).mem a ∧ ¬ InImage a
      rw [hspX, tl0_sub32 sp h32]
      refine ⟨by omega, by omega, fun a ha => ?_⟩
      have ha' := tl0_below lo sp a h32 ha
      exact ⟨isRw_congr (hT.perm b a) (hstk b a ha').1, (hstk b a ha').2⟩
    · rw [show tsdPtrAddr tpAddr = tdTsdAddr from tsd_tp]
      exact pubIn tdTsdAddr (by decide) tsdE
    · show PubIn _ (T b) (BitVec.ofNat 64 (readLe (T b).mem (tsdPtrAddr tpAddr) 8) +
        BitVec.ofNat 64 (8 * (0#64 : BitVec 64).toNat), 8)
      rw [hrd, show BitVec.ofNat 64 muslTsdAddr.toNat + BitVec.ofNat 64 (8 * (0#64 : BitVec 64).toNat)
        = muslTsdAddr from by decide]
      exact pubIn muslTsdAddr (by decide) muslE
  · refine tl0_lowEq_regs hT.low _ _ _ fun i hi => ?_
    simp only [rd_write]
    by_cases a30 : i = 30#5
    · simp [a30]
    by_cases a0 : i = 0#5
    · simp [a0]
    by_cases a8 : i = 8#5
    · simp [a8]
    simp only [a30, a0, a8, if_false]
    exact hT.low.1 i fun h => hi ⟨h, a0, a8, a30⟩
  intro Y w hcs hilY hlowY hpost
  -- what `tss_get` kept and returned
  have noOut : ∀ a, ¬ PlainOut (pthShape 1 []
      ⟨tl0Sec2 sec lo sp, lo, ⟨0#64, 0#64, tpAddr, 0#64⟩⟩) a := by
    rintro a ⟨x, hx, -⟩; simp [pthShape] at hx
  have yfr : ∀ b a, ¬ stackBelow lo (sp - 32#64) a → (Y b).mem.perm a = (T b).mem.perm a ∧
      (Y b).mem.vmMeta a = (T b).mem.vmMeta a ∧ (Y b).mem.read8 a = (T b).mem.read8 a := by
    intro b a ha
    refine (hpost b).2.2.1.2.1 a ?_
    rintro (h | h)
    · exact noOut a h
    · exact ha (by rw [← hT.spv b]; exact h)
  have yperm : ∀ b a, (Y b).mem.perm a = (T b).mem.perm a ∧ (Y b).mem.vmMeta a = (T b).mem.vmMeta a :=
    fun b a => (hpost b).2.2.1.2.2.1 a trivial
  have yst : ∀ b a, ErrStatic a → (Y b).mem.read8 a = (T b).mem.read8 a :=
    fun b a ha => (yfr b a fun hs => stS b a ha (tl0_below lo sp a h32 hs)).2.2
  have yrw : ∀ b a, stackBelow lo sp a → IsRw (Y b).mem a :=
    fun b a ha => isRw_congr (yperm b a) (isRw_congr (hT.perm b a) (hstk b a ha).1)
  have fr : ∀ c : Nat, c + 8 ≤ 32 → ∀ i, i < 8 →
      ¬ stackBelow lo (sp - 32#64) (sp - 32#64 + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
    intro c hc i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (tl0_frame lo sp (by omega) _ (by omega)).2
  have yslot : ∀ b c, c + 8 ≤ 32 → (Y b).mem.read64 (sp - 32#64 + BitVec.ofNat 64 c) =
      (T b).mem.read64 (sp - 32#64 + BitVec.ofNat 64 c) :=
    fun b c hc => read64_congr (P := fun a => ¬ stackBelow lo (sp - 32#64) a)
      (fun a ha => (yfr b a ha).2.2) _ (fr c hc)
  have e24 : sp - 24#64 = sp - 32#64 + BitVec.ofNat 64 8 := by bv_omega
  have e16 : sp - 16#64 = sp - 32#64 + BitVec.ofNat 64 16 := by bv_omega
  have e32 : sp - 32#64 = sp - 32#64 + BitVec.ofNat 64 0 := by bv_omega
  have hx0 : ∀ b, (Y b).regs.read 0#5 = 0#64 := by
    intro b
    have h := (hpost b).2.2.2
    have hrd : readLe (T b).mem (tsdPtrAddr tpAddr) 8 = muslTsdAddr.toNat := by
      rw [show tsdPtrAddr tpAddr = tdTsdAddr from tsd_tp, tl0_readLe_8, hT.tsd b]
    change ((Y b).regs.read 0).toNat = readLe (T b).mem (BitVec.ofNat 64
      (readLe (T b).mem (tsdPtrAddr tpAddr) 8) + BitVec.ofNat 64 (8 * (0#64 : BitVec 64).toNat)) 8 at h
    rw [hrd, show BitVec.ofNat 64 muslTsdAddr.toNat + BitVec.ofNat 64 (8 * (0#64 : BitVec 64).toNat)
      = muslTsdAddr from by decide, tl0_readLe_8, hT.tsd0 b] at h
    exact BitVec.eq_of_toNat_eq h
  have hgY : Good Y := fun b => ⟨code_of_loaded (hilY b), (hpost b).2.2.1.1.1,
    (hpost b).2.1.trans (hT.dit b)⟩
  refine tl0_tail Y sp ret (fun b => (S b).regs.read 19#5) (fun b => (S b).regs.read 29#5) hgY hra
    (fun b => by rw [(hpost b).2.2.1.1.2.1]; simp [rd_write])
    (fun b => by rw [(hpost b).2.2.1.1.2.2.1]; exact hT.spv b) hal h32 hsp0 hx0
    (fun b i hi => yrw b _ ((tl0_frame lo sp (by omega) i hi).1))
    (fun b => by rw [e32, yslot b 0 (by omega), ← e32]; exact hT.m29 b)
    (fun b => by rw [e24, yslot b 8 (by omega), ← e24]; exact hT.m30 b)
    (fun b => by rw [e16, yslot b 16 (by omega), ← e16]; exact hT.m19 b) ?_
  have keyErr : ∀ a, KeyBytes a → ErrStatic a := fun a h => tlOut_errStatic (Or.inr (Or.inl h))
  have lowY : LowEq (tl0Sec sec lo sp) (Y false) (Y true) :=
    Ossl.lowEq_mono hlowY (tl0_sub_out sec (tl0Sec2 sec lo sp) lo sp (T false).sp h32 (hT.spv false)
      (fun i h => h.1) rfl rfl)
  refine h _ ⟨fun b => rfl, fun b => rfl, fun b => (hpost b).2.2.1.1.1, fun b => ?_, fun b => ?_,
    fun b i h1 h2 => ?_, fun b i h1 h2 => ((hpost b).2.2.1.1.2.2.2.2 i h1 h2).trans (hT.vsaved b i h1 h2),
    fun b => (hpost b).2.2.1.2.2.2.2.1.trans (hT.tp b),
    fun b => (hpost b).2.2.1.2.2.2.1.trans (hT.os b),
    fun b => (hpost b).2.1.trans ((hT.dit b).trans (hditS b).symm), fun b => ?_, fun b => hilY b,
    fun b a => ⟨(yperm b a).1.trans (hT.perm b a).1, (yperm b a).2.trans (hT.perm b a).2⟩,
    fun b a h1 h2 => (yfr b a (fun hs => h2 (tl0_below lo sp a h32 hs))).2.2.trans (hT.frame b a h1 h2),
    fun b => (read32_congr (yst b) _ (es_bss tlOnceAddr (by decide) (by decide))).trans (hT.once b),
    fun b => (read32_congr (yst b) _ (es_bss tlKeyCreatedAddr (by decide) (by decide))).trans
      (hT.created b),
    fun b => (read32_congr (yst b) _ (es_bss tlKeyAddr (by decide) (by decide))).trans (hT.key b),
    fun b => (read64_congr (yst b) _ es_tsd).trans (hT.tsd b),
    fun b => (read64_congr (yst b) _ es_musl).trans (hT.tsd0 b),
    fun b => (keysOf_congr (fun a ha => yst b a (keyErr a ha))).trans (hT.keys b),
    fun b => (readLe_congr (yst b) 4 _ (fun i hi => keyErr _
      (Or.inr (Or.inl (inRange_add nextKeyAddr 4 i (by decide) hi))))).trans (hT.nextKey b),
    fun b j hj => (yst b _ (keyErr _ (Or.inr (Or.inr (inRange_add keyLockAddr 56 j (by decide) hj))))).trans
      (hT.keyLock b j hj), ?_⟩
  · show ((((Y b).regs.write 19#5 _).write 29#5 _).write 30#5 ret).read 0#5 = 0#64
    simp [rd_write, hx0 b]
  · show ((((Y b).regs.write 19#5 _).write 29#5 _).write 30#5 ret).read 30#5 = ret
    simp [rd_write]
  · show ((((Y b).regs.write 19#5 _).write 29#5 _).write 30#5 ret).read i = _
    simp only [rd_write]
    by_cases a30 : i = 30#5
    · rw [a30] at h2; exact absurd h2 (by decide)
    rw [if_neg a30]
    by_cases a29 : i = 29#5
    · rw [if_pos a29, a29]
    rw [if_neg a29]
    by_cases a19 : i = 19#5
    · rw [if_pos a19, a19]
    rw [if_neg a19, (hpost b).2.2.1.1.2.2.2.1 i h1 h2]
    have n19 : i.toNat ≠ 19 := fun e => a19 (BitVec.eq_of_toNat_eq e)
    have n29 : i.toNat ≠ 29 := fun e => a29 (BitVec.eq_of_toNat_eq e)
    have a0 : i ≠ 0#5 := fun e => by rw [e] at h1; exact absurd h1 (by decide)
    have a8 : i ≠ 8#5 := fun e => by rw [e] at h1; exact absurd h1 (by decide)
    show ((((((T b).regs.write 8#5 _).write 8#5 _).write 8#5 _).write 0#5 _).write 30#5 _).read i = _
    simp only [rd_write, a30, a0, a8, if_false]
    exact hT.saved b i (by omega) (by omega)
  · refine ⟨(hpost b).2.2.1.2.2.2.2.1.trans (hT.tp b), fun a _ =>
      ⟨(yperm b a).1.trans (hT.perm b a).1, (yperm b a).2.trans (hT.perm b a).2⟩, fun a hf => ?_⟩
    have ns : ¬ stackBelow lo sp a := fun hs => (hstk b a hs).2 (frozenStatic_image hf)
    exact (yfr b a (fun hs => ns (tl0_below lo sp a h32 hs))).2.2.trans
      (hT.frame b a (frozen_not_tlOut hf) ns)
  · refine tl0_lowEq_regs_sp lowY _ _ sp ret fun i hi => ?_
    simp only [rd_write]
    by_cases a30 : i = 30#5
    · simp [a30]
    by_cases a29 : i = 29#5
    · simp only [a29, if_true, if_false]
      exact hlow.1 29#5 fun h => hi (by rw [a29]; exact Or.inl h)
    by_cases a19 : i = 19#5
    · simp only [a19, if_true, if_false]
      exact hlow.1 19#5 fun h => hi (by rw [a19]; exact Or.inl h)
    simp only [a30, a29, a19, if_false]
    exact lowY.1 i hi

/-! ## The whole call -/

theorem outs_tlOut : ∀ x ∈ (tlOnceAddr, 12) :: keyOuts tpAddr, ∀ a, InBuf x a → TLOut a := by
  intro x hx a ha
  simp only [keyOuts, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ha
  · exact Or.inr (Or.inl (Or.inl ha))
  · exact Or.inr (Or.inl (Or.inr (Or.inl ha)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr ha)))
  · exact Or.inr (Or.inr (by rw [← tsd_tp]; exact ha))

theorem outs_bound : ∀ x ∈ (tlOnceAddr, 12) :: keyOuts tpAddr,
    x.2 < 2 ^ 64 ∧ x.1.toNat + x.2 ≤ 2 ^ 64 := by
  intro x hx
  simp only [keyOuts, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

theorem tl0_keysReady (sec : Secrets) (s : State) (htp : s.tpidrEl0 = tpAddr)
    (hrw : ∀ a, ErrStatic a → IsRw s.mem a) (hpub : ∀ a, ErrStatic a → ¬ sec.mem a)
    (hz : ∀ a, ErrStatic a → ¬ InRange tdTsdAddr 8 a → s.mem.read8 a = 0#8)
    (ht : readLe s.mem tdTsdAddr 8 = 0 ∨ readLe s.mem tdTsdAddr 8 = muslTsdAddr.toNat) :
    KeysReady sec s := by
  have e : tsdPtrAddr s.tpidrEl0 = tdTsdAddr := by rw [htp]; exact tsd_tp
  have keyErr : ∀ a, KeyBytes a → ErrStatic a := fun a h => tlOut_errStatic (Or.inr (Or.inl h))
  have keyNT : ∀ a, KeyBytes a → ¬ InRange tdTsdAddr 8 a := by
    intro a h
    simp only [KeyBytes, InRange, keysAddr, nextKeyAddr, keyLockAddr, tdTsdAddr,
      BitVec.toNat_ofNat] at *
    omega
  have tsdE : ∀ a, InRange tdTsdAddr 8 a → ErrStatic a := fun a h => Or.inr (Or.inr (Or.inl h))
  unfold KeysReady
  rw [e]
  refine ⟨fun a ha => ?_, fun a ha hk => keyNT a hk ha, fun j hj => ?_, ?_, ht⟩
  · have hE : ErrStatic a := by
      rcases ha with ha | ha
      · exact keyErr a ha
      · exact tsdE a ha
    exact ⟨hrw a hE, hpub a hE⟩
  · have ha : KeyBytes (keyLockAddr + BitVec.ofNat 64 j) :=
      Or.inr (Or.inr (inRange_add keyLockAddr 56 j (by decide) hj))
    exact hz _ (keyErr _ ha) (keyNT _ ha)
  · rw [tl0_readLe_zero s.mem 4 nextKeyAddr fun i hi =>
      have ha : KeyBytes (nextKeyAddr + BitVec.ofNat 64 i) :=
        Or.inr (Or.inl (inRange_add nextKeyAddr 4 i (by decide) hi))
      hz _ (keyErr _ ha) (keyNT _ ha)]
    decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `CRYPTO_get_thread_local(0)` on the queue's first use (`ErrZero`), in lockstep: `pthread_once`
runs `thread_local_init` (`PthreadOk.onceInit`), which takes key 0; `tss_get(0)` (`PthreadOk.getSpecific`)
reads the null word 0 of `__pthread_tsd_main`; the call returns 0 (`TL0End`). -/
theorem getTL_first {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (hP : PthreadOk (kernelProgram k)) (sp lo ret : BitVec 64) (sec : Secrets)
    (hg : Good S) (hra : ∀ b, qcode ((s₀ b).regs.read 30) = false)
    (hpc : ∀ b, (S b).pc = 0x10066c4#64) (hsp : ∀ b, (S b).sp = sp) (hal : sp.toNat % 16 = 0)
    (henv : ∀ b, EnvOk (S b)) (hil : ∀ b, ImageLoaded (S b)) (hstk : ∀ b, StackOk lo 1056 (S b))
    (h0 : ∀ b, ((S b).regs.read 0#5).setWidth 32 = 0#32) (h30 : ∀ b, (S b).regs.read 30#5 = ret)
    (hz : ∀ b, ErrZero (S b)) (hlow : LowEq sec (S false) (S true))
    (hsE : ∀ a, ErrStatic a → ¬ sec.mem a)
    (h : ∀ T, TL0End S lo sp ret sec T → Reach k s₀ T Q) :
    Reach k s₀ S Q := by
  refine Reach.assume fun hsb => ?_
  have hsp0 : ∀ b, sp.toNat ≤ (s₀ b).sp.toNat := fun b => by rw [← hsp b]; exact hsb b
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (s₀ b).regs.read 30 :=
    fun pc hq b => ne_ra (hra b) hq
  have hlo : lo.toNat + 1056 ≤ sp.toNat := by have := (hstk false).1; rwa [hsp false] at this
  have hsp48 : sp.toNat ≤ 2 ^ 48 := by have := (hstk false).2.1; rwa [hsp false] at this
  have h32 : 32 ≤ sp.toNat := by omega
  have hstk' : ∀ b a, stackBelow lo sp a → IsRw (S b).mem a ∧ ¬ InImage a := by
    intro b a ha
    exact (hstk b).2.2 a (by rw [hsp b]; exact ha)
  have rwF : ∀ b, RwN (S b).mem (sp - 32#64) 32 := fun b i hi =>
    (hstk' b _ (tl0_frame lo sp (by omega) i hi).1).1
  have hA : InSet (stackBelow lo sp) (sp - 32#64) 32 := fun i hi => (tl0_frame lo sp (by omega) i hi).1
  have al : ∀ c : BitVec 64, c.toNat % 16 = 0 → ((sp + c) &&& 0xf#64 == 0#64) = true := by
    intro c hc
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_add]
    rw [show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_ofNat]
    omega
  have e32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by bv_omega
  have e24 : sp + 0xffffffffffffffe0#64 + 8#64 = sp - 24#64 := by bv_omega
  have rw32 : ∀ b, RwN (S b).mem (sp - 32#64) 8 := fun b i hi => rwF b i (by omega)
  have s24 : InSet (stackBelow lo sp) (sp - 24#64) 8 := by
    intro i hi
    have e : sp - 24#64 + BitVec.ofNat 64 i = sp - 32#64 + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [e]; exact hA _ (by omega)
  have s16 : InSet (stackBelow lo sp) (sp - 16#64) 8 := by
    intro i hi
    have e : sp - 16#64 + BitVec.ofNat 64 i = sp - 32#64 + BitVec.ofNat 64 (16 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [e]; exact hA _ (by omega)
  have s32 : InSet (stackBelow lo sp) (sp - 32#64) 8 := fun i hi => hA i (by omega)
  have rw24 : ∀ b, RwN (S b).mem (sp - 24#64) 8 := fun b i hi => (hstk' b _ (s24 i hi)).1
  have rw16 : ∀ b, RwN (S b).mem (sp - 16#64) 8 := fun b i hi => (hstk' b _ (s16 i hi)).1
  -- stp x29, x30, [sp, #-32]!
  refine stepStpPre 0x10066c4#64 22212 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64 sp
    (fun b => (S b).regs.read 29#5) (fun _ => ret) rfl rfl (by decide) (by decide) hg hpc
    (hne _ (by decide)) hsp (fun b => ?_) (fun b => by rw [e32]; exact rw32 b)
    (fun b => by rw [e24]; exact rw24 b) (fun _ => rfl) h30 ?_ (by bv_omega)
  · show ((S b).sp &&& 0xf#64 == 0#64) = true
    rw [hsp b]
    simpa using al 0#64 rfl
  have e24' : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  simp only [e32, e24']
  have hg1 : Good (fun b => { S b with
      mem := ((S b).mem.write64 (sp - 32#64) ((S b).regs.read 29#5)).write64 (sp - 24#64) ret,
      sp := sp - 32#64, pc := 0x10066c4#64 + 4#64 }) := by
    refine good_mem hg _ (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
    exact code_write64 _ (code_write64 _ (hg b).1 (rw32 b)) (rwN_write64 _ _ (rw24 b))
  -- str x19, [sp, #16]
  refine stepStr 0x10066c8#64 22216 .X64 (.gpr 19#5) (.Offset .sp 0x10#64) (sp - 16#64)
    (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide) hg1 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) (fun b => ?_)
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (rw16 b))) (fun _ => rfl) ?_
  · show ((sp - 32#64) &&& 0xf#64 == 0#64) = true
    rw [← e32]
    exact al _ rfl
  · show (sp - 32#64 + 0x10#64, (none : Option (Reg × BitVec 64))) = _
    exact Prod.ext (by show sp - 32#64 + 0x10#64 = sp - 16#64; bv_omega) rfl
  let M : Bool → Memory := fun b =>
    (((S b).mem.write64 (sp - 32#64) ((S b).regs.read 29#5)).write64 (sp - 24#64) ret).write64
      (sp - 16#64) ((S b).regs.read 19#5)
  have hg2 : Good (fun b => { S b with mem := M b, sp := sp - 32#64, pc := 0x10066c8#64 + 4#64 }) := by
    refine good_mem hg1 _ (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
    exact code_write64 _ (hg1 b).1 (rwN_write64 _ _ (rwN_write64 _ _ (rw16 b)))
  dsimp only [Mem.writeSized]
  have wM : ∀ b, Wrote (stackBelow lo sp) (S b).mem (M b) := by
    intro b
    have w1 := Wrote.w64 ((S b).regs.read 29#5) s32 (rw32 b)
    have w2 := w1.trans (Wrote.w64 ret s24 (w1.rwN (rw24 b)))
    exact w2.trans (Wrote.w64 _ s16 (w2.rwN (rw16 b)))
  -- mov w19, w0
  refine stepA 0x10066cc#64 22220 (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 19#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · have e : ((S b).regs.read 0#5).setWidth 32 = 0#32 := h0 b
    show _ = _
    simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32, e]
  dsimp only [BitVec.reduceAdd]
  -- nop; adr x0, once; nop; adr x1, thread_local_init
  refine stepA 0x10066d0#64 22224 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10066d4#64 22228 (.adr false (.gpr 0#5) 0xa94c#64)
    (fun _ s => { s with regs := s.regs.write 0#5 (s.pc + 0xa94c#64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10066d8#64 22232 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10066dc#64 22236 (.adr false (.gpr 1#5) 0x48#64)
    (fun _ s => { s with regs := s.regs.write 1#5 (s.pc + 0x48#64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- add x29, sp, #0
  refine stepA 0x10066e0#64 22240 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ s => { s with regs := s.regs.write 29#5 s.sp, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg64, evalAddSub,
      AddWithCarry64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
    try bv_omega
  dsimp only [BitVec.reduceAdd]
  -- bl pthread_once
  refine stepA 0x10066e4#64 22244 (.bl 0x7f4c#64)
    (fun _ s => { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + 0x7f4c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  have hditS : ∀ b, (S b).dit = true := fun b => (hg b).2.2
  have tpS : ∀ b, (S b).tpidrEl0 = tpAddr := fun b => (henv b).1
  obtain ⟨X, hX⟩ : ∃ X : Bool → State, X = fun b => { S b with
      regs := (((((S b).regs.write 19#5 0#64).write 0#5 0x1011020#64).write 1#5 0x1006724#64).write
        29#5 (sp - 32#64)).write 30#5 0x10066e8#64,
      mem := M b, sp := sp - 32#64, pc := 0x100e630#64 } := ⟨_, rfl⟩
  suffices hh : Reach k s₀ X Q by rw [hX] at hh; exact hh
  have xmem : ∀ b, (X b).mem = M b := fun b => by rw [hX]
  have xsp : ∀ b, (X b).sp = sp - 32#64 := fun b => by rw [hX]
  have xtp : ∀ b, (X b).tpidrEl0 = tpAddr := fun b => by rw [hX]; exact tpS b
  have xst : ∀ b, (X b).status = .Running := fun b => by rw [hX]; exact (hg b).2.1
  have xdit : ∀ b, (X b).dit = true := fun b => by rw [hX]; exact hditS b
  have xvr : ∀ b, (X b).vregs = (S b).vregs := fun b => by rw [hX]
  have xr30 : ∀ b, (X b).regs.read 30#5 = 0x10066e8#64 := fun b => by rw [hX]; simp [rd_write]
  have xr0 : ∀ b, (X b).regs.read 0#5 = tlOnceAddr := fun b => by rw [hX]; simp [rd_write]; rfl
  have xr1 : ∀ b, (X b).regs.read 1#5 = tlInitAddr := fun b => by rw [hX]; simp [rd_write]; rfl
  have xr : ∀ b i, i ≠ 30#5 → i ≠ 29#5 → i ≠ 1#5 → i ≠ 0#5 → i ≠ 19#5 →
      (X b).regs.read i = (S b).regs.read i := by
    intro b i a30 a29 a1 a0 a19
    rw [hX]
    show (((((((S b).regs.write 19#5 0#64).write 0#5 _).write 1#5 _).write 29#5 _).write 30#5 _).read i) = _
    simp only [rd_write, a30, a29, a1, a0, a19, if_false]
  have rwM : ∀ b a, ErrStatic a → IsRw (M b) a :=
    fun b a ha => (wM b).isRw (errStatic_rw (henv b) ha)
  have stS : ∀ a, ErrStatic a → ¬ stackBelow lo sp a :=
    fun a ha hs => (hstk' false a hs).2 (errStatic_image ha)
  have mS : ∀ b a, ErrStatic a → (M b).read8 a = (S b).mem.read8 a :=
    fun b a ha => (wM b).rd a (stS a ha)
  have zS : ∀ b a, ErrStatic a → ¬ InRange tdTsdAddr 8 a → (M b).read8 a = 0#8 :=
    fun b a ha hn => (mS b a ha).trans ((hz b).1 a ha hn)
  have keyErr : ∀ a, KeyBytes a → ErrStatic a := fun a h => tlOut_errStatic (Or.inr (Or.inl h))
  have keyNT : ∀ a, KeyBytes a → ¬ InRange tdTsdAddr 8 a := by
    intro a h
    simp only [KeyBytes, InRange, keysAddr, nextKeyAddr, keyLockAddr, tdTsdAddr,
      BitVec.toNat_ofNat] at *
    omega
  have onceE : ∀ a, InRange tlOnceAddr 12 a → ErrStatic a := fun a h => tlOut_errStatic (Or.inl h)
  have onceNT : ∀ a, InRange tlOnceAddr 12 a → ¬ InRange tdTsdAddr 8 a := by
    intro a h
    simp only [InRange, tlOnceAddr, tdTsdAddr, BitVec.toNat_ofNat] at *
    omega
  have keysM : ∀ b, keysOf (M b) = List.replicate 128 0 :=
    fun b => keysOf_zero fun a ha => zS b a (keyErr a ha) (keyNT a ha)
  have nkM : ∀ b, readLe (M b) nextKeyAddr 4 = 0 := fun b => tl0_readLe_zero _ 4 _ fun i hi =>
    have ha := inRange_add nextKeyAddr 4 i (by decide) hi
    zS b _ (keyErr _ (Or.inr (Or.inl ha))) (keyNT _ (Or.inr (Or.inl ha)))
  have hff : ∀ b, firstFreeKey (keysOf (M b)) (readLe (M b) nextKeyAddr 4) = some 0 := by
    intro b; rw [keysM b, nkM b]; exact firstFreeKey_zero
  have tsdM : ∀ b, readLe (M b) tdTsdAddr 8 = 0 ∨ readLe (M b) tdTsdAddr 8 = muslTsdAddr.toNat := by
    intro b
    rw [readLe_congr (mS b) 8 _ es_tsd]
    exact (hz b).2
  have pubE : ∀ a, ErrStatic a → ¬ (tl0Sec1 sec lo sp).mem a := by
    rintro a ha (h | h)
    · exact hsE a ha h
    · exact stS a ha h
  refine err_reach_call hP.onceInit
    ⟨tl0Sec1 sec lo sp, lo, ⟨tlOnceAddr, tlInitAddr, tpAddr, 0#64⟩⟩
    (fun b => by rw [hX]; rfl) xst (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
    (fun b => by rw [xsp b, tl0_sub32 sp h32]; have := hsp0 b; omega)
    (fun b w s' hp => hp.1.1.1) ?_
  · refine imageLoaded_wrote (s := S b) (hil b) (by rw [xmem b]; exact wM b)
      (fun x hx g => (hstk' b x hx).2 (got_image g))
      (fun r hr hfr i hi hs => (hstk' b _ hs).2 (frozen_inImage r hr hfr i hi))
  · rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
    · rw [hX] at h1; simp [rd_write] at h1
    · rw [xst b] at h1; cases h1
    · rw [xst b] at h1; cases h1
  · have hx' : ∀ x, x ∈ (pthShape 2 ((tlOnceAddr, 12) :: keyOuts tpAddr)
        ⟨tl0Sec1 sec lo sp, lo, ⟨tlOnceAddr, tlInitAddr, tpAddr, 0#64⟩⟩).outs →
        x ∈ (tlOnceAddr, 12) :: keyOuts tpAddr := fun x hx => hx
    have hxs : ∀ x, x ∈ (pthShape 2 ((tlOnceAddr, 12) :: keyOuts tpAddr)
        ⟨tl0Sec1 sec lo sp, lo, ⟨tlOnceAddr, tlInitAddr, tpAddr, 0#64⟩⟩).ins ++
        (pthShape 2 ((tlOnceAddr, 12) :: keyOuts tpAddr)
        ⟨tl0Sec1 sec lo sp, lo, ⟨tlOnceAddr, tlInitAddr, tpAddr, 0#64⟩⟩).outs →
        x ∈ (tlOnceAddr, 12) :: keyOuts tpAddr := fun x hx => by simpa [pthShape] using hx
    have hxsp : ∀ x, x ∈ (tlOnceAddr, 12) :: keyOuts tpAddr → ∀ a, InBuf x a →
        ¬ stackBelow lo (X b).sp a := by
      intro x hx a ha hs
      rw [xsp b] at hs
      exact stS a (tlOut_errStatic (outs_tlOut x hx a ha)) (tl0_below lo sp a h32 hs)
    refine ⟨⟨xtp b, fun a ha => by rw [xmem b]; exact (wM b).isRw ((henv b).2.1 a ha),
      fun a ha => by
        rw [xmem b, (wM b).rd a (fun h => (hstk' b a h).2 (vmlock_image ha))]
        exact (henv b).2.2 a ha⟩, xdit b, ?_,
      ?_, ⟨⟨fun i hi _ => ?_, fun j hj => ?_⟩, by simp [pthShape], by simp [pthShape],
      by simp [pthShape], fun i hi => ?_, ?_, fun x hx => outs_bound x (hxs x hx),
      fun x hx => ?_, fun x hx a ha => ?_, fun x hx => hxsp x (hxs x hx),
      fun x hx a ha hf => frozen_not_tlOut hf (outs_tlOut x (hx' x hx) a ha), ?_⟩,
      xtp b, rfl, rfl, ⟨by decide, fun a ha => ⟨isReadable_of_rw ?_, pubE a (onceE a ha)⟩⟩, ?_,
      fun a ha => ⟨?_, ?_⟩, ?_⟩
    · rw [xsp b, tl0_sub32 sp h32]; omega
    · rw [hX]; simp [rd_write]; decide +kernel
    · have : i = 0 ∨ i = 1 := by simp [pthShape] at hi; omega
      rcases this with rfl | rfl
      · exact xr0 b
      · exact xr1 b
    · exact absurd (show 8 + j < 2 from hj) (by omega)
    · rintro ⟨-, h0, h1, -⟩
      have : i.toNat = 0 ∨ i.toNat = 1 := by simp [pthShape] at hi; omega
      rcases this with e | e
      · exact h0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      · exact h1 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    · rintro ⟨-, -, -, h⟩; exact h rfl
    · simp [pthShape] at hx
    · rw [xmem b]; exact rwM b a (tlOut_errStatic (outs_tlOut x (hx' x hx) a ha))
    · show lo.toNat + 1024 ≤ (X b).sp.toNat ∧ (X b).sp.toNat ≤ 2 ^ 48 ∧
        ∀ a, stackBelow lo (X b).sp a → IsRw (X b).mem a ∧ ¬ InImage a
      rw [xsp b, xmem b, tl0_sub32 sp h32]
      refine ⟨by omega, by omega, fun a ha => ?_⟩
      have ha' := tl0_below lo sp a h32 ha
      exact ⟨(wM b).isRw (hstk' b a ha').1, (hstk' b a ha').2⟩
    · rw [xmem b]; exact rwM b a (onceE a ha)
    · rw [xmem b]
      exact tl0_readLe_zero _ 8 _ fun i hi =>
        have ha := inRange_add tlOnceAddr 12 i (by decide) (by omega)
        zS b _ (onceE _ ha) (onceNT _ ha)
    · rw [xmem b]; exact rwM b a (onceE a ha)
    · rw [show tsdPtrAddr tpAddr = tdTsdAddr from tsd_tp]; exact onceNT a ha
    · refine tl0_keysReady _ _ (xtp b) (fun a ha => by rw [xmem b]; exact rwM b a ha) pubE
        (fun a ha hn => by rw [xmem b]; exact zS b a ha hn) (by rw [xmem b]; exact tsdM b)
  · obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hlow
    rw [hX]
    refine ⟨fun i hi => ?_, fun i hi => lvl i (fun h => hi (Or.inl h)), fun i hi => absurd trivial hi,
      fun hf => absurd trivial hf, fun a => ?_, fun a => ?_, fun a ha => ?_, rfl, rfl, ltp, lfpsr, ldit,
      lexcl, lst, los⟩
    · show (((((((S false).regs.write 19#5 0#64).write 0#5 _).write 1#5 _).write 29#5 _).write 30#5 _).read i) =
        (((((((S true).regs.write 19#5 0#64).write 0#5 _).write 1#5 _).write 29#5 _).write 30#5 _).read i)
      simp only [rd_write]
      by_cases a30 : i = 30#5
      · simp [a30]
      by_cases a29 : i = 29#5
      · simp [a29]
      by_cases a1 : i = 1#5
      · simp [a1]
      by_cases a0 : i = 0#5
      · simp [a0]
      by_cases a19 : i = 19#5
      · simp [a19]
      simp only [a30, a29, a1, a0, a19, if_false]
      exact lr i fun h => hi ⟨Or.inl h, a0, a1, a30⟩
    · show (M false).perm a = (M true).perm a
      rw [(wM false).perm, (wM true).perm]; exact lperm a
    · show (M false).vmMeta a = (M true).vmMeta a
      rw [(wM false).vm, (wM true).vm]; exact lvm a
    · show (M false).read8 a = (M true).read8 a
      rw [(wM false).rd a (fun h => ha (Or.inr h)), (wM true).rd a (fun h => ha (Or.inr h))]
      exact lmem a (fun h => ha (Or.inl h))
  intro T w hcs hilT hlowT hpost
  have pp : ∀ b, PlainPost lo (pthShape 2 ((tlOnceAddr, 12) :: keyOuts tpAddr)
      ⟨tl0Sec1 sec lo sp, lo, ⟨tlOnceAddr, tlInitAddr, tpAddr, 0#64⟩⟩) (X b) (T b) :=
    fun b => (hpost b).2.2.1
  have tfr : ∀ b a, ¬ TLOut a → ¬ stackBelow lo (sp - 32#64) a → (T b).mem.perm a = (M b).perm a ∧
      (T b).mem.vmMeta a = (M b).vmMeta a ∧ (T b).mem.read8 a = (M b).read8 a := by
    intro b a h1 h2
    have := (pp b).2.1 a ?_
    · rw [xmem b] at this; exact this
    rintro (⟨x, hx, hxa⟩ | hs)
    · exact h1 (outs_tlOut x hx a hxa)
    · rw [xsp b] at hs; exact h2 hs
  have tperm : ∀ b a, (T b).mem.perm a = (M b).perm a ∧ (T b).mem.vmMeta a = (M b).vmMeta a := by
    intro b a
    have := (pp b).2.2.1 a trivial
    rw [xmem b] at this; exact this
  have slotP : ∀ c : Nat, c + 8 ≤ 32 → ∀ i, i < 8 →
      ¬ TLOut (sp - 32#64 + BitVec.ofNat 64 c + BitVec.ofNat 64 i) ∧
        ¬ stackBelow lo (sp - 32#64) (sp - 32#64 + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
    intro c hc i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hf := tl0_frame lo sp (by omega) (c + i) (by omega)
    exact ⟨fun ht => (hstk' false _ hf.1).2 (errStatic_image (tlOut_errStatic ht)), hf.2⟩
  have tslot : ∀ b c, c + 8 ≤ 32 → (T b).mem.read64 (sp - 32#64 + BitVec.ofNat 64 c) =
      (M b).read64 (sp - 32#64 + BitVec.ofNat 64 c) :=
    fun b c hc => read64_congr (P := fun a => ¬ TLOut a ∧ ¬ stackBelow lo (sp - 32#64) a)
      (fun a ha => (tfr b a ha.1 ha.2).2.2) _ (slotP c hc)
  have e24 : sp - 24#64 = sp - 32#64 + BitVec.ofNat 64 8 := by bv_omega
  have e16 : sp - 16#64 = sp - 32#64 + BitVec.ofNat 64 16 := by bv_omega
  have e32' : sp - 32#64 = sp - 32#64 + BitVec.ofNat 64 0 := by bv_omega
  have m29M : ∀ b, (M b).read64 (sp - 32#64) = (S b).regs.read 29#5 := by
    intro b
    simp only [M]
    rw [read64_write64_apart _ _ _ _ (by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg (x := sp) (y := 16#64)]
        exact apart_off _ _ _ _ _ (by decide)),
      read64_write64_apart _ _ _ _ (by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg (x := sp) (y := 24#64)]
        exact apart_off _ _ _ _ _ (by decide)),
      read64_write64_same]
  have m30M : ∀ b, (M b).read64 (sp - 24#64) = ret := by
    intro b
    simp only [M]
    rw [read64_write64_apart _ _ _ _ (by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg (x := sp) (y := 16#64)]
        exact apart_off _ _ _ _ _ (by decide)),
      read64_write64_same]
  have m19M : ∀ b, (M b).read64 (sp - 16#64) = (S b).regs.read 19#5 := by
    intro b
    simp only [M]
    rw [read64_write64_same]
  have muslNT : ∀ a, InRange muslTsdAddr 8 a → ¬ TLOut a := by
    intro a h
    simp only [TLOut, KeyBytes, InRange, muslTsdAddr, tlOnceAddr, keysAddr, nextKeyAddr, keyLockAddr,
      tdTsdAddr, BitVec.toNat_ofNat] at *
    omega
  have muslE : ∀ a, InRange muslTsdAddr 8 a → ErrStatic a := by
    intro a h
    refine Or.inr (Or.inl ?_)
    simp only [InRange, muslTsdAddr, BitVec.toNat_ofNat] at *
    omega
  have muslTD : ∀ a, InRange muslTsdAddr 8 a → ¬ InRange tdTsdAddr 8 a := by
    intro a h
    simp only [InRange, muslTsdAddr, tdTsdAddr, BitVec.toNat_ofNat] at *
    omega
  have ke : ∀ b, readLe (T b).mem tlKeyAddr 4 = 0 ∧ readLe (T b).mem nextKeyAddr 4 = 0 ∧
      keysOf (T b).mem = (List.replicate 128 0).set 0 tlDestructorAddr.toNat ∧
      readLe (T b).mem tdTsdAddr 8 = muslTsdAddr.toNat ∧
      (∀ j < 56, (T b).mem.read8 (keyLockAddr + BitVec.ofNat 64 j) = 0#8) := by
    intro b
    obtain ⟨k1, k2, k3⟩ := (hpost b).2.2.2.2.2.1
    rw [xmem b, hff b] at k3
    obtain ⟨k31, k32, k33⟩ := k3
    rw [keysM b, if_neg (by decide)] at k33
    rw [(pp b).2.2.2.2.1, xtp b, show tsdPtrAddr tpAddr = tdTsdAddr from tsd_tp] at k1
    exact ⟨k31, k32, k33, k1, k2⟩
  refine tl0_mid hP S T sp lo ret sec hra hsp0 hal hlo hsp48 hstk' henv hsE hditS hlow
    ⟨fun b => ?_, fun b => (pp b).1.2.2.1.trans (xsp b), fun b => (pp b).1.1,
      fun b => (hpost b).2.1.trans (xdit b), fun b => (hpost b).2.2.2.1, fun b i h1 h2 => ?_,
      fun b i h1 h2 => ((pp b).1.2.2.2.2 i h1 h2).trans (by rw [xvr b]),
      fun b => (pp b).2.2.2.2.1.trans (by rw [hX]), fun b => (pp b).2.2.2.1.trans (by rw [hX]), hilT,
      fun b a => ⟨(tperm b a).1.trans ((wM b).perm a), (tperm b a).2.trans ((wM b).vm a)⟩,
      fun b a h1 h2 => (tfr b a h1 (fun hs => h2 (tl0_below lo sp a h32 hs))).2.2.trans ((wM b).rd a h2),
      fun b => by rw [e32', tslot b 0 (by omega), ← e32', m29M b],
      fun b => by rw [e24, tslot b 8 (by omega), ← e24, m30M b],
      fun b => by rw [e16, tslot b 16 (by omega), ← e16, m19M b],
      fun b => tl0_read32_of_readLe (hpost b).2.2.2.2.1 (by decide), fun b => ?_,
      fun b => tl0_read32_of_readLe (ke b).1 (by decide),
      fun b => tl0_read64_of_readLe (ke b).2.2.2.1, fun b => ?_, fun b => (ke b).2.2.1,
      fun b => (ke b).2.1, fun b j hj => (ke b).2.2.2.2 j hj, ?_⟩ h
  · rw [(pp b).1.2.1, hX]; simp [rd_write]
  · rw [(pp b).1.2.2.2.1 i (by omega) (by omega)]
    refine xr b i ?_ ?_ ?_ ?_ ?_ <;> intro e <;> rw [e] at h1 h2 <;> revert h1 h2 <;> decide
  · have hc := (hpost b).2.2.2.2.2.2
    rw [xmem b, hff b] at hc
    simp only [Option.isSome_some, ↓reduceIte] at hc
    exact tl0_read32_of_readLe hc (by decide)
  · rw [read64_congr (P := fun a => ¬ TLOut a ∧ ¬ stackBelow lo (sp - 32#64) a)
      (fun a ha => (tfr b a ha.1 ha.2).2.2) _ (fun i hi =>
        have ha := inRange_add muslTsdAddr 8 i (by decide) hi
        ⟨muslNT _ ha, fun hs => stS _ (muslE _ ha) (tl0_below lo sp _ h32 hs)⟩)]
    apply BitVec.eq_of_toNat_eq
    rw [← tl0_readLe_8, tl0_readLe_zero _ 8 _ fun i hi =>
      have ha := inRange_add muslTsdAddr 8 i (by decide) hi
      zS b _ (muslE _ ha) (muslTD _ ha)]
    rfl
  · exact Ossl.lowEq_mono hlowT (tl0_sub_out sec (tl0Sec1 sec lo sp) lo sp (X false).sp h32 (xsp false)
      (fun i h => h.1) rfl rfl)

end Q793
end

section
/-!
# q793: `CRYPTO_set_thread_local(0, st, dtor)` on the queue's first use, in lockstep

Entered right after `CRYPTO_get_thread_local` returned 0 and the caller's `calloc(1, 400)`
returned `st`: `pthread_once` (done), `tss_get` (0), `calloc(1, 40)` (`tb`),
`pthread_setspecific(0, tb)`, `g_destructors[0] := dtor` under `g_destructors_lock`,
`tb[0] := st`, return 1. Every callee is stepped over with its contract (`PthreadOk`,
`HeapOk_v2.calloc`) by `Q793.err_reach_call`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.SetTL

/-- The secrets the two runs may differ in, inside and at the end of the call. -/
def sig (sec : Secrets) (lo sp : BitVec 64) : Secrets :=
  Secrets.afterCall sec (fun i => i = 0#5) (stackBelow lo sp)

/-- `sig` with `x1` public (for the callees that take two arguments). -/
def sig1 (sec : Secrets) (lo sp : BitVec 64) : Secrets :=
  { sig sec lo sp with regs := fun i => (sig sec lo sp).regs i ∧ i ≠ 1#5 }

/-- The queue's static bytes the call writes: `__pthread_tsd_main[0]`, `tsd_used`, the lock word of
`g_destructors_lock`, `g_destructors[0]`. -/
def SetW (a : BitVec 64) : Prop :=
  InRange muslTsdAddr 8 a ∨ InRange tdTsdUsedAddr 1 a ∨ InRange 0x101105c#64 4 a ∨
    InRange 0x1011030#64 8 a

/-- The footprint of the whole call (`HeapCallFp` with `extra := SetW`, entry `sp`). -/
def Fp (env : HeapEnv) (L : Live) (lo sp : BitVec 64) (a : BitVec 64) : Prop :=
  (¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a) ∨ HeapStatic a ∨ stackBelow lo sp a ∨
    InErrno a ∨ SetW a

theorem fp_eq (env : HeapEnv) (L : Live) (lo : BitVec 64) (s : State) :
    HeapCallFp env L lo s SetW = Fp env L lo s.sp := rfl

/-- The frame the prologue writes, at `f = sp - 64`. -/
def proM (m : Memory) (f v29 ret v22 v21 v20 v19 v23 : BitVec 64) : Memory :=
  ((((((m.write64 f v29).write64 (f + 8#64) ret).write64 (f + 0x20#64) v22).write64
    (f + 0x20#64 + 8#64) v21).write64 (f + 0x30#64) v20).write64 (f + 0x30#64 + 8#64) v19).write64
    (f + 0x10#64) v23

def frameOf (s : State) (sp ret : BitVec 64) : Memory :=
  proM s.mem (sp - 64#64) (s.regs.read 29#5) ret (s.regs.read 22#5) (s.regs.read 21#5)
    (s.regs.read 20#5) (s.regs.read 19#5) (s.regs.read 23#5)

theorem proM_reads (m : Memory) (f v29 ret v22 v21 v20 v19 v23 : BitVec 64) :
    let M := proM m f v29 ret v22 v21 v20 v19 v23
    M.read64 (f + 0#64) = v29 ∧ M.read64 (f + 8#64) = ret ∧ M.read64 (f + 0x10#64) = v23 ∧
    M.read64 (f + 0x20#64) = v22 ∧ M.read64 (f + 0x20#64 + 8#64) = v21 ∧
    M.read64 (f + 0x30#64) = v20 ∧ M.read64 (f + 0x30#64 + 8#64) = v19 := by
  have e4 : f + 0x20#64 + 8#64 = f + 0x28#64 := by bv_omega
  have e5 : f + 0x30#64 + 8#64 = f + 0x38#64 := by bv_omega
  have e0 : f = f + 0#64 := (BitVec.add_zero f).symm
  unfold proM
  rw [e4, e5]
  generalize hb : f = b at e0 ⊢
  intro M
  have hM : M = ((((((m.write64 (b + 0#64) v29).write64 (b + 8#64) ret).write64 (b + 0x20#64)
      v22).write64 (b + 0x28#64) v21).write64 (b + 0x30#64) v20).write64 (b + 0x38#64) v19).write64
      (b + 0x10#64) v23 := by
    simp only [M, BitVec.add_zero]
  rw [hM]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [rd_off, read64_write64_same]

theorem proM_wrote {m : Memory} {f : BitVec 64} (v29 ret v22 v21 v20 v19 v23 : BitVec 64)
    (hf : f.toNat + 64 < 2 ^ 64) (r : RwN m f 64) :
    Wrote (InRange f 64) m (proM m f v29 ret v22 v21 v20 v19 v23) := by
  have h1 : InSet (InRange f 64) f 64 := fun i hi => inRange_add f 64 i hf hi
  have sub : ∀ (o : Nat) (c : BitVec 64), c = f + BitVec.ofNat 64 o →
      o + 8 ≤ 64 → InSet (InRange f 64) c 8 ∧ RwN m c 8 := by
    intro o c e h
    subst e
    exact ⟨fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h1 _ (by omega),
      fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact r _ (by omega)⟩
  have st : ∀ (m' : Memory) (c v : BitVec 64), Wrote (InRange f 64) m m' →
      InSet (InRange f 64) c 8 ∧ RwN m c 8 → Wrote (InRange f 64) m (m'.write64 c v) :=
    fun m' c v w h => w.trans (Wrote.w64 v h.1 (w.rwN h.2))
  have z : f = f + BitVec.ofNat 64 0 := (BitVec.add_zero f).symm
  unfold proM
  refine st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _
    (Wrote.refl _ m) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact sub 0 _ z (by omega)
  · exact sub 8 _ rfl (by omega)
  · exact sub 32 _ rfl (by omega)
  · exact sub 40 _ (by bv_omega) (by omega)
  · exact sub 48 _ rfl (by omega)
  · exact sub 56 _ (by bv_omega) (by omega)
  · exact sub 16 _ rfl (by omega)

/-- The OS fields every callee keeps (`HeapCallPost`'s). -/
def OsKept (s s' : State) : Prop :=
  s'.os.brkStart = s.os.brkStart ∧ s'.os.fs = s.os.fs ∧ s'.os.trace = s.os.trace ∧
    s'.os.sigActions = s.os.sigActions ∧ s'.os.sigAltStack = s.os.sigAltStack ∧
    s'.os.sigMask = s.os.sigMask ∧ s'.os.sigPending = s.os.sigPending

theorem osKept_trans {a b c : State} (h1 : OsKept a b) (h2 : OsKept b c) : OsKept a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩

theorem osKept_of_eq {a b : State} (h : b.os = a.os) : OsKept a b := by
  rw [OsKept, h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Facts about the entry states and the caller that hold all along. -/
structure Base (s₀ S : Bool → State) (env : HeapEnv) (L : Live) (lo sp ret : BitVec 64)
    (sec : Secrets) : Prop where
  run : ∀ b, (S b).status = .Running
  dit : ∀ b, (S b).dit = true
  img : ∀ b, ImageLoaded (S b)
  envok : ∀ b, EnvOk (S b)
  spEq : ∀ b, (S b).sp = sp
  al : sp.toNat % 16 = 0
  loLe : lo.toNat + 8256 ≤ sp.toNat
  sp48 : sp.toNat ≤ 2 ^ 48
  stk : ∀ b a, stackBelow lo sp a → IsRw (S b).mem a ∧ ¬ InImage a
  oth : ∀ a, stackBelow lo sp a → env.others a
  secm : ∀ a, sec.mem a → InLive L a ∨ env.others a
  live : ∀ a, InLive L a → ¬ InImage a
  s0 : ¬ sec.regs 0#5
  s30 : ¬ sec.regs 30#5
  low : LowEq sec (S false) (S true)
  x30 : ∀ b, (S b).regs.read 30#5 = ret
  hs0 : ∀ b, sp.toNat ≤ (s₀ b).sp.toNat
  hra : ∀ b, ¬ (0x1006758 ≤ ((s₀ b).regs.read 30).toNat ∧ ((s₀ b).regs.read 30).toNat < 0x1006834)

/-- The invariant between two instructions of the call (after the prologue). -/
structure Mid (S : Bool → State) (env : HeapEnv) (L : Live) (lo sp st dtor ret : BitVec 64)
    (sec : Secrets) (U : Bool → State) : Prop where
  good : Good U
  img : ∀ b, ImageLoaded (U b)
  ek : ∀ b, EnvKept (S b) (U b)
  fr : ∀ b, MemFrame (Fp env L lo sp) (S b) (U b)
  pk : ∀ b, PermKept (fun a => env.others a ∨ InLive L a) (S b) (U b)
  low : LowEq (sig sec lo sp) (U false) (U true)
  spEq : ∀ b, (U b).sp = sp - 64#64
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((U b).vregs.read i).extractLsb' 0 64 = ((S b).vregs.read i).extractLsb' 0 64
  os : ∀ b, OsKept (S b) (U b)
  frame : ∀ b a, InRange (sp - 64#64) 64 a → (U b).mem.read8 a = (frameOf (S b) sp ret).read8 a
  r19 : ∀ b, (U b).regs.read 19#5 = st
  r20 : ∀ b, (U b).regs.read 20#5 = dtor
  r21 : ∀ b, (U b).regs.read 21#5 = 0#64
  r24 : ∀ b (i : BitVec 5), 24 ≤ i.toNat → i.toNat ≤ 28 → (U b).regs.read i = (S b).regs.read i
  r29 : ∀ b, (U b).regs.read 29#5 = sp - 64#64

/-! ## Layout facts -/

theorem setW_facts {a : BitVec 64} (h : SetW a) :
    ErrStatic a ∧ ¬ FrozenStatic a ∧ ¬ InGot a ∧ InImage a ∧ ¬ HeapStatic a ∧ ¬ InErrno a := by
  simp only [SetW, ErrStatic, FrozenStatic, InGot, InVmlock, vmlockAddr, InImage, HeapStatic, InErrno, InThreadDesc,
    InRange, muslTsdAddr, tdTsdUsedAddr, bsslThreadLocalAddr, tdTsdAddr, gotAddr, gotLen, libcAddr,
    threadDescAddr, errnoAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr,
    BitVec.toNat_ofNat] at *
  omega

theorem errStatic_facts {a : BitVec 64} (h : ErrStatic a) :
    InImage a ∧ ¬ HeapStatic a ∧ ¬ InErrno a ∧ ¬ InGot a := by
  simp only [ErrStatic, InGot, InImage, HeapStatic, InErrno,
    InRange, muslTsdAddr, tdTsdUsedAddr, bsslThreadLocalAddr, tdTsdAddr, gotAddr, gotLen,
    errnoAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, BitVec.toNat_ofNat] at *
  omega

namespace Base

variable {s₀ S : Bool → State} {env : HeapEnv} {L : Live} {lo sp ret : BitVec 64} {sec : Secrets}

theorem stk_img (B : Base s₀ S env L lo sp ret sec) {a : BitVec 64} (h : stackBelow lo sp a) :
    ¬ InImage a := (B.stk false a h).2

/-- No image byte is secret. -/
theorem img_pub (B : Base s₀ S env L lo sp ret sec) {a : BitVec 64} (h : InImage a) :
    ¬ (sig sec lo sp).mem a := by
  rintro (hs | hs)
  · rcases B.secm a hs with h1 | h1
    · exact B.live a h1 h
    · exact env.others_offImage a h1 h
  · exact B.stk_img hs h

theorem envOk {U : Bool → State} (B : Base s₀ S env L lo sp ret sec) (h : ∀ b, EnvKept (S b) (U b))
    (b : Bool) : EnvOk (U b) := by
  exact envOk_of_kept (B.envok b) (h b)

theorem sp64 (B : Base s₀ S env L lo sp ret sec) : (sp - 64#64).toNat = sp.toNat - 64 := by
  have := B.loLe
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

/-- The frame `[sp - 64, sp)` is on the stack. -/
theorem frame_stk (B : Base s₀ S env L lo sp ret sec) {a : BitVec 64}
    (h : InRange (sp - 64#64) 64 a) : stackBelow lo sp a := by
  have := B.sp64; have := B.loLe
  unfold InRange at h; unfold stackBelow; omega

theorem below_sub (B : Base s₀ S env L lo sp ret sec) {a : BitVec 64}
    (h : stackBelow lo (sp - 64#64) a) : stackBelow lo sp a := by
  have := B.sp64
  unfold stackBelow at *; omega

theorem below_frame (B : Base s₀ S env L lo sp ret sec) {a : BitVec 64}
    (h : stackBelow lo (sp - 64#64) a) : ¬ InRange (sp - 64#64) 64 a := by
  have := B.sp64
  unfold stackBelow at h; unfold InRange; omega

end Base

/-! ## Secrets -/

theorem sub_sig (sec : Secrets) (lo sp : BitVec 64) : Secrets.Sub sec (sig sec lo sp) :=
  ⟨fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ _ => trivial, fun _ => trivial,
    fun _ h => Or.inl h⟩

theorem sub_sig1 (sec : Secrets) (lo sp : BitVec 64) : Secrets.Sub (sig1 sec lo sp) (sig sec lo sp) :=
  ⟨fun _ h => h.1, fun _ h => h, fun _ h => h, fun h => h, fun _ h => h⟩

theorem sub_refl (s : Secrets) : Secrets.Sub s s :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ h => h⟩

/-- The secrets after a callee entered at `x ≤ sp` with secrets inside `sig` are inside `sig`. -/
theorem sub_after {σ sec : Secrets} {lo sp x : BitVec 64} (h : Secrets.Sub σ (sig sec lo sp))
    (hx : x.toNat ≤ sp.toNat) :
    Secrets.Sub (Secrets.afterCall σ (fun i => i = 0#5) (stackBelow lo x)) (sig sec lo sp) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun _ _ => trivial, fun _ => trivial, fun a ha => ?_⟩
  · rcases hi with hi | hi
    · exact h.1 i hi
    · exact Or.inr hi
  · rcases hi with hi | hi
    · exact h.2.1 i hi
    · exact Or.inr hi
  · rcases ha with ha | ha
    · exact h.2.2.2.2 a ha
    · exact Or.inr (by unfold stackBelow at *; omega)

theorem low_sig1 {sec : Secrets} {lo sp : BitVec 64} {s1 s2 : State}
    (h : LowEq (sig sec lo sp) s1 s2) (h1 : s1.regs.read 1#5 = s2.regs.read 1#5) :
    LowEq (sig1 sec lo sp) s1 s2 := by
  obtain ⟨a, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases e : i = 1#5
  · rw [e]; exact h1
  · exact a i (fun h' => hi ⟨h', e⟩)

/-! ## Explicit updates between calls -/

theorem mid_upd {s₀ S U : Bool → State} {env : HeapEnv} {L : Live} {lo sp st dtor ret : BitVec 64}
    {sec : Secrets} (B : Base s₀ S env L lo sp ret sec) (hm : Mid S env L lo sp st dtor ret sec U)
    (R : Bool → RegFile) (P : Bool → PState) (pc : BitVec 64) (M : Bool → Memory)
    (A : BitVec 64 → Prop) (hA : ∀ a, A a → SetW a) (hw : ∀ b, Wrote A (U b).mem (M b))
    (hml : ∀ a, A a → (M false).read8 a = (M true).read8 a)
    (hR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 22#5 → i ≠ 23#5 →
      (R b).read i = (U b).regs.read i)
    (hRl : ∀ i, ¬ (sig sec lo sp).regs i → (R false).read i = (R true).read i) :
    Mid S env L lo sp st dtor ret sec
      (fun b => { U b with regs := R b, pstate := P b, pc := pc, mem := M b }) := by
  have img : ∀ b, ImageLoaded ({ U b with regs := R b, pstate := P b, pc := pc, mem := M b }) :=
    fun b => imageLoaded_of (hm.img b) (hw b) (fun x hx => (setW_facts (hA x hx)).2.2.1)
      (fun x hx => errStatic_rw (B.envOk hm.ek b) (setW_facts (hA x hx)).1)
  obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hm.low
  refine ⟨fun b => ⟨code_of_loaded (img b), (hm.good b).2.1, (hm.good b).2.2⟩, img,
    fun b => Ossl.envKept_trans' (hm.ek b) ⟨rfl, fun a _ => ⟨(hw b).perm a, (hw b).vm a⟩,
      fun a ha => (hw b).rd a (fun h => (setW_facts (hA a h)).2.1 ha)⟩,
    fun b a ha => ?_, fun b a ha => ?_, ?_, fun b => hm.spEq b, fun b => hm.vlo b, fun b => hm.os b,
    fun b a ha => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b i h1 h2 => ?_, fun b => ?_⟩
  · obtain ⟨p1, v1, r1⟩ := hm.fr b a ha
    exact ⟨((hw b).perm a).trans p1, ((hw b).vm a).trans v1,
      ((hw b).rd a (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (hA a h))))))).trans r1⟩
  · obtain ⟨p1, v1⟩ := hm.pk b a ha
    exact ⟨((hw b).perm a).trans p1, ((hw b).vm a).trans v1⟩
  · refine ⟨hRl, lvl, lvh, fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_,
      lsp, rfl, ltp, lfpsr, ldit, lexcl, lst, los⟩
    · show (M false).perm a = (M true).perm a
      rw [(hw false).perm, (hw true).perm]; exact lperm a
    · show (M false).vmMeta a = (M true).vmMeta a
      rw [(hw false).vm, (hw true).vm]; exact lvm a
    · show (M false).read8 a = (M true).read8 a
      by_cases h : A a
      · exact hml a h
      · rw [(hw false).rd a h, (hw true).rd a h]; exact lmem a ha
  · show (M b).read8 a = _
    rw [(hw b).rd a (fun h => (setW_facts (hA a h)).2.2.2.1 |> B.stk_img (B.frame_stk ha))]
    exact hm.frame b a ha
  · show (R b).read 19#5 = st
    rw [hR b 19#5 (by decide) (by decide) (by decide) (by decide)]; exact hm.r19 b
  · show (R b).read 20#5 = dtor
    rw [hR b 20#5 (by decide) (by decide) (by decide) (by decide)]; exact hm.r20 b
  · show (R b).read 21#5 = 0#64
    rw [hR b 21#5 (by decide) (by decide) (by decide) (by decide)]; exact hm.r21 b
  · show (R b).read i = _
    rw [hR b i (by omega) (by omega) (by intro e; subst e; simp at h1)
      (by intro e; subst e; simp at h1)]; exact hm.r24 b i h1 h2
  · show (R b).read 29#5 = _
    rw [hR b 29#5 (by decide) (by decide) (by decide) (by decide)]; exact hm.r29 b

/-! ## Stepping over a callee -/

section calls

variable {k : State → State} {s₀ S U : Bool → State} {Q : (Bool → State) → Prop} {env : HeapEnv}
  {L : Live} {lo sp st dtor ret : BitVec 64} {sec : Secrets}

theorem not_stop (hrun : ∀ b, (U b).status = .Running) {entry r : BitVec 64}
    (hpc : ∀ b, (U b).pc = entry) (h30 : ∀ b, (U b).regs.read 30#5 = r) (hne : r ≠ entry) :
    ∀ b, ¬ CallStop (U b) (U b) := by
  intro b h
  rcases h with ⟨-, e, -⟩ | ⟨c, e⟩ | ⟨c, e⟩
  · rw [hpc b] at e; exact hne ((h30 b).symm.trans e.symm)
  · rw [hrun b] at e; cases e
  · rw [hrun b] at e; cases e

theorem sp_frame (B : Base s₀ S env L lo sp ret sec) (hm : Mid S env L lo sp st dtor ret sec U) :
    ∀ b, (U b).sp.toNat < (s₀ b).sp.toNat := by
  intro b
  rw [hm.spEq b, B.sp64]
  have := B.hs0 b; have := B.loLe; omega

theorem sp_al (B : Base s₀ S env L lo sp ret sec) (hm : Mid S env L lo sp st dtor ret sec U) :
    ∀ b, (U b).sp.toNat % 16 = 0 := by
  intro b
  rw [hm.spEq b, B.sp64]
  have := B.al; have := B.loLe; omega

/-- A callee meeting a leaf contract (the pthread layer). -/
theorem pcall {entry : BitVec 64} {sh : PlainArgs PthArgs → PlainShape}
    {pre : PlainArgs PthArgs → State → Prop} {post : PlainArgs PthArgs → State → State → Prop}
    (hc : PlainCall (kernelProgram k) entry sh pre (fun p s₀ => pthSecOut p s₀) post)
    (B : Base s₀ S env L lo sp ret sec) (hm : Mid S env L lo sp st dtor ret sec U)
    (p : PlainArgs PthArgs) (hps : Secrets.Sub p.sec (sig sec lo sp)) (hplo : p.stackLo = lo)
    (hpc : ∀ b, (U b).pc = entry) (r : BitVec 64) (hr : r ∈ returnSites entry) (hne : r ≠ entry)
    (h30 : ∀ b, (U b).regs.read 30#5 = r)
    (hpre : ∀ b, PlainPre p.sec p.stackLo (sh p) (U b) ∧ pre p (U b))
    (hlow : LowEq p.sec (U false) (U true))
    (houts : ∀ a, PlainOut (sh p) a → SetW a)
    (h : ∀ T : Bool → State, Mid S env L lo sp st dtor ret sec T → (∀ b, (T b).pc = r) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      (∀ b, post p (U b) (T b)) →
      (∀ b a, ¬ PlainOut (sh p) a → ¬ stackBelow lo (sp - 64#64) a →
        (T b).mem.read8 a = (U b).mem.read8 a) →
      (∀ b a, (T b).mem.perm a = (U b).mem.perm a ∧ (T b).mem.vmMeta a = (U b).mem.vmMeta a) →
      (∀ b, (T b).os = (U b).os) → (∀ b, (T b).tpidrEl0 = (U b).tpidrEl0) →
      Reach k s₀ T Q) : Reach k s₀ U Q := by
  unfold PlainCall CtCall at hc
  refine err_reach_call hc p hpc (fun b => (hm.good b).2.1) hm.img
    (not_stop (fun b => (hm.good b).2.1) hpc h30 hne)
    (fun b => ⟨B.envOk hm.ek b, (hm.good b).2.2, sp_al B hm b, (h30 b).symm ▸ hr, hpre b⟩)
    hlow (sp_frame B hm) (fun b w s' hp => hp.1.1.1) (fun T w hcs hil hlw hpost => ?_)
  have abi := fun b => (hpost b).2.2.1.1
  have mf : ∀ b, MemFrame (fun a => PlainOut (sh p) a ∨ stackBelow lo (sp - 64#64) a) (U b) (T b) := by
    intro b
    have := (hpost b).2.2.1.2.1
    rw [hplo, hm.spEq b] at this
    exact this
  have pk := fun b => (hpost b).2.2.1.2.2.1
  have hos := fun b => (hpost b).2.2.1.2.2.2.1
  have htp := fun b => (hpost b).2.2.1.2.2.2.2.1
  have mid : Mid S env L lo sp st dtor ret sec T := by
    refine ⟨fun b => ⟨code_of_loaded (hil b), (abi b).1, ((hpost b).2.1).trans (hm.good b).2.2⟩,
      hil, fun b => Ossl.envKept_trans' (hm.ek b) (hpost b).1, fun b a ha => ?_, fun b a ha => ?_,
      ?_, fun b => ?_, fun b i h1 h2 => ?_, fun b => osKept_trans (hm.os b) (osKept_of_eq (hos b)),
      fun b a ha => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b i h1 h2 => ?_, fun b => ?_⟩
    · obtain ⟨p1, v1, r1⟩ := hm.fr b a ha
      obtain ⟨p2, v2, r2⟩ := mf b a (by
        rintro (h' | h')
        · exact ha (Or.inr (Or.inr (Or.inr (Or.inr (houts a h')))))
        · exact ha (Or.inr (Or.inr (Or.inl (B.below_sub h')))))
      exact ⟨p2.trans p1, v2.trans v1, r2.trans r1⟩
    · obtain ⟨p1, v1⟩ := hm.pk b a ha
      obtain ⟨p2, v2⟩ := pk b a trivial
      exact ⟨p2.trans p1, v2.trans v1⟩
    · refine Ossl.lowEq_mono hlw ?_
      show Secrets.Sub (Secrets.afterCall p.sec (fun i => i = 0#5)
        (stackBelow p.stackLo (U false).sp)) _
      rw [hplo]
      exact sub_after hps (by rw [hm.spEq false, B.sp64]; omega)
    · rw [(abi b).2.2.1]; exact hm.spEq b
    · rw [(abi b).2.2.2.2 i h1 h2]; exact hm.vlo b i h1 h2
    · rw [(mf b a (by
        rintro (h' | h')
        · exact (setW_facts (houts a h')).2.2.2.1 |> B.stk_img (B.frame_stk ha)
        · exact B.below_frame h' ha)).2.2]
      exact hm.frame b a ha
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hm.r19 b
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hm.r20 b
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hm.r21 b
    · rw [(abi b).2.2.2.1 _ (by omega) (by omega)]; exact hm.r24 b i h1 h2
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hm.r29 b
  refine h T mid (fun b => (abi b).2.1.trans (h30 b)) (fun b i h1 h2 => (abi b).2.2.2.1 i h1 h2)
    (fun b => (hpost b).2.2.2) (fun b a h1 h2 => (mf b a (fun h' => h'.elim h1 h2)).2.2)
    (fun b a => pk b a trivial) hos htp

theorem site_calloc : (0x10067f0#64 : BitVec 64) ∈ returnSites callocAddr := by decide +kernel

theorem sig1_0 (B : Base s₀ S env L lo sp ret sec) : ¬ (sig1 sec lo sp).regs 0#5 := by
  rintro ⟨h | h, -⟩
  · exact B.s0 h
  · exact h.2 rfl

theorem sig1_1 : ¬ (sig1 sec lo sp).regs 1#5 := fun h => h.2 rfl

theorem sig1_30 (B : Base s₀ S env L lo sp ret sec) : ¬ (sig1 sec lo sp).regs 30#5 := by
  rintro ⟨h | h, -⟩
  · exact B.s30 h
  · exact absurd h.1 (by decide)

theorem sig_0 (B : Base s₀ S env L lo sp ret sec) : ¬ (sig sec lo sp).regs 0#5 := by
  rintro (h | h)
  · exact B.s0 h
  · exact h.2 rfl

theorem sig_30 (B : Base s₀ S env L lo sp ret sec) : ¬ (sig sec lo sp).regs 30#5 := by
  rintro (h | h)
  · exact B.s30 h
  · exact absurd h.1 (by decide)

/-- `calloc(1, 40)`. -/
theorem ccall {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (B : Base s₀ S env L lo sp ret sec)
    (hm : Mid S env L lo sp st dtor ret sec U) {R bc nc tc : Nat}
    (hpc : ∀ b, (U b).pc = callocAddr) (h30 : ∀ b, (U b).regs.read 30#5 = 0x10067f0#64)
    (h0 : ∀ b, (U b).regs.read 0#5 = 1#64) (h1 : ∀ b, (U b).regs.read 1#5 = 40#64)
    (hinv : ∀ b, HInv env L R bc nc tc (U b)) (hR : 40 ≤ R) (hb : mallocPhysCost 40 ≤ bc)
    (hn : mapCountCost 40 ≤ nc) (ht : mapByteCost 40 ≤ tc)
    (h : ∀ (T : Bool → State) (tb : BitVec 64), Mid S env L lo sp st dtor ret sec T →
      (∀ b, (T b).pc = 0x10067f0#64) → (∀ b, (T b).regs.read 0#5 = tb) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      (∀ b, FreshBlock env.others L (T b).mem tb 40) →
      (∀ b, HInv env (L ++ [(tb, 40)]) R (bc - mallocPhysCost 40) (nc - mapCountCost 40)
        (tc - mapByteCost 40) (T b)) →
      (∀ b a, ErrStatic a → (T b).mem.read8 a = (U b).mem.read8 a) →
      Reach k s₀ T Q) : Reach k s₀ U Q := by
  have hc := hH.calloc env
  unfold CtCall at hc
  let p : HeapArgs := ⟨sig1 sec lo sp, L, R, bc, nc, tc, 1, 40, 0, lo⟩
  refine err_reach_call hc p hpc (fun b => (hm.good b).2.1) hm.img
    (not_stop (fun b => (hm.good b).2.1) hpc h30 (by decide))
    (fun b => ⟨B.envOk hm.ek b, (hm.good b).2.2, sp_al B hm b, (h30 b).symm ▸ site_calloc,
      ⟨hinv b, fun a ha => ?_, sig1_0 B, sig1_30 B, ⟨?_, ?_, fun a ha => ?_⟩, fun a ha => ?_⟩,
      h0 b, sig1_1, h1 b, (show (1 : Nat) < 2 ^ 64 by decide), (show (40 : Nat) < 2 ^ 64 by decide),
      (show 1 ≤ 1 * 40 by decide), (show 1 * 40 ≤ R by omega),
      (show mallocPhysCost (1 * 40) ≤ bc from hb), (show mapCountCost (1 * 40) ≤ nc from hn),
      (show mapByteCost (1 * 40) ≤ tc from ht)⟩)
    (low_sig1 hm.low (by rw [h1, h1])) (sp_frame B hm) (fun b w s' hp => hp.1.1.1)
    (fun T w hcs hil hlw hpost => ?_)
  · rcases ha with ha | ha
    · exact B.secm a ha
    · exact Or.inr (B.oth a ha)
  · show lo.toNat + 8192 ≤ (U b).sp.toNat
    rw [hm.spEq b, B.sp64]; have := B.loLe; omega
  · show (U b).sp.toNat ≤ 2 ^ 48
    rw [hm.spEq b, B.sp64]; have := B.sp48; omega
  · rw [hm.spEq b] at ha
    have hs := B.below_sub ha
    exact ⟨isRw_congr (hm.pk b a (Or.inl (B.oth a hs))) (B.stk b a hs).1, B.stk_img hs⟩
  · rw [hm.spEq b] at ha
    exact B.oth a (B.below_sub ha)
  -- after the call
  have abi := fun b => (hpost b).2.2.1.1
  have mf : ∀ b a, ¬ Fp env L lo sp a → (T b).mem.perm a = (U b).mem.perm a ∧
      (T b).mem.vmMeta a = (U b).mem.vmMeta a ∧ (T b).mem.read8 a = (U b).mem.read8 a := by
    intro b a ha
    refine (hpost b).2.2.1.2.1 a ?_
    rintro (h' | h' | h' | h' | h')
    · exact ha (Or.inl h')
    · exact ha (Or.inr (Or.inl h'))
    · rw [hm.spEq b] at h'; exact ha (Or.inr (Or.inr (Or.inl (B.below_sub h'))))
    · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · exact h'
  have mfr : ∀ b a, env.others a → ¬ stackBelow lo (sp - 64#64) a →
      (T b).mem.read8 a = (U b).mem.read8 a := by
    intro b a ho hb
    refine ((hpost b).2.2.1.2.1 a ?_).2.2
    rintro (h' | h' | h' | h' | h')
    · exact h'.2.1 ho
    · exact env.others_offImage a ho (Ossl.heapStatic_image' h')
    · rw [hm.spEq b] at h'; exact hb h'
    · exact env.others_offImage a ho (Ossl.errno_image' h')
    · exact h'
  have pk : ∀ b a, env.others a ∨ InLive L a →
      (T b).mem.perm a = (U b).mem.perm a ∧ (T b).mem.vmMeta a = (U b).mem.vmMeta a := by
    intro b a ha
    refine (hpost b).2.2.1.2.2.1 a ?_
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr ⟨ha, id⟩
  have hos : ∀ b, OsKept (U b) (T b) := fun b => by
    obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7⟩ := (hpost b).2.2.1
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have mid : Mid S env L lo sp st dtor ret sec T := by
    refine ⟨fun b => ⟨code_of_loaded (hil b), (abi b).1, ((hpost b).2.1).trans (hm.good b).2.2⟩,
      hil, fun b => Ossl.envKept_trans' (hm.ek b) (hpost b).1, fun b a ha => ?_, fun b a ha => ?_,
      ?_, fun b => ?_, fun b i h1 h2 => ?_, fun b => osKept_trans (hm.os b) (hos b),
      fun b a ha => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b i h1 h2 => ?_, fun b => ?_⟩
    · obtain ⟨p1, v1, r1⟩ := hm.fr b a ha
      obtain ⟨p2, v2, r2⟩ := mf b a ha
      exact ⟨p2.trans p1, v2.trans v1, r2.trans r1⟩
    · obtain ⟨p1, v1⟩ := hm.pk b a ha
      obtain ⟨p2, v2⟩ := pk b a ha
      exact ⟨p2.trans p1, v2.trans v1⟩
    · refine Ossl.lowEq_mono hlw ?_
      exact sub_after (sub_sig1 sec lo sp) (by rw [hm.spEq false, B.sp64]; omega)
    · rw [(abi b).2.2.1]; exact hm.spEq b
    · rw [(abi b).2.2.2.2 i h1 h2]; exact hm.vlo b i h1 h2
    · rw [mfr b a (B.oth a (B.frame_stk ha)) (fun h' => B.below_frame h' ha)]
      exact hm.frame b a ha
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hm.r19 b
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hm.r20 b
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hm.r21 b
    · rw [(abi b).2.2.2.1 _ (by omega) (by omega)]; exact hm.r24 b i h1 h2
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hm.r29 b
  have tbEq : (T true).regs.read 0#5 = (T false).regs.read 0#5 := by
    refine (hlw.1 0#5 ?_).symm
    rintro (h' | h')
    · exact sig1_0 B h'
    · exact h'.2 rfl
  have tbB : ∀ b, (T b).regs.read 0#5 = (T false).regs.read 0#5 := by
    intro b; cases b
    · rfl
    · exact tbEq
  refine h T ((T false).regs.read 0#5) mid (fun b => (abi b).2.1.trans (h30 b)) tbB
    (fun b i h1 h2 => (abi b).2.2.2.1 i h1 h2) (fun b => ?_) (fun b => ?_) (fun b a ha => ?_)
  · have := (hpost b).2.2.2.1
    rw [show (T b).regs.read 0 = (T false).regs.read 0#5 from tbB b] at this
    exact this
  · have := (hpost b).2.2.2.2.2
    rw [show (T b).regs.read 0 = (T false).regs.read 0#5 from tbB b] at this
    exact this
  · have e := errStatic_facts ha
    refine ((hpost b).2.2.1.2.1 a ?_).2.2
    rintro (h' | h' | h' | h' | h')
    · exact h'.2.2 e.1
    · exact e.2.1 h'
    · rw [hm.spEq b] at h'; exact B.stk_img (B.below_sub h') e.1
    · exact e.2.2.1 h'
    · exact h'

theorem hinv_step {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (B : Base s₀ S env L lo sp ret sec) {s s' : State}
    {Lx : Live} {R b n t : Nat}
    (hp : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (hrd : ∀ a, ¬ SetW a → ¬ stackBelow lo sp a → ¬ InLive Lx a → s'.mem.read8 a = s.mem.read8 a)
    (hos : s'.os = s.os) (htp : s'.tpidrEl0 = s.tpidrEl0) (h : HInv env Lx R b n t s) :
    HInv env Lx R b n t s' := by
  refine hH.frame env Lx R b n t s s' h ⟨hp, fun a h1 h2 h3 => hrd a (fun hs => ?_)
    (fun hs => h2 (B.oth a hs)) h1, by rw [hos], by rw [hos], ?_, htp⟩
  · have e := setW_facts hs
    rcases h3 with h3 | h3 | h3
    · exact h3 e.2.2.2.1
    · exact e.2.2.2.2.1 h3
    · exact e.2.1 h3
  · show s'.os.physMemAvail = s.os.physMemAvail
    rw [hos]

theorem plainPre_pth (B : Base s₀ S env L lo sp ret sec) (hm : Mid S env L lo sp st dtor ret sec U)
    (p : PlainArgs PthArgs) (hplo : p.stackLo = lo) (n : Nat) (outs : List Buf)
    (hn : n = 1 ∨ n = 2)
    (h0 : ∀ b, (U b).regs.read 0#5 = p.arg.a0) (h1 : n = 2 → ∀ b, (U b).regs.read 1#5 = p.arg.a1)
    (hreg : ∀ i : BitVec 5, i.toNat < n → ¬ p.sec.regs i) (h30 : ¬ p.sec.regs 30#5)
    (hout : ∀ x ∈ outs, x.2 < 2 ^ 64 ∧ x.1.toNat + x.2 ≤ 2 ^ 64 ∧
      ∀ a, InBuf x a → ErrStatic a ∧ ¬ FrozenStatic a) :
    ∀ b, PlainPre p.sec p.stackLo (pthShape n outs p) (U b) := by
  intro b
  have st : StackOk lo 1024 (U b) := by
    refine ⟨?_, ?_, fun a ha => ?_⟩
    · rw [hm.spEq b, B.sp64]; have := B.loLe; omega
    · rw [hm.spEq b, B.sp64]; have := B.sp48; omega
    · rw [hm.spEq b] at ha
      have hs := B.below_sub ha
      exact ⟨isRw_congr (hm.pk b a (Or.inl (B.oth a hs))) (B.stk b a hs).1, B.stk_img hs⟩
  refine ⟨⟨fun i hi _ => ?_, fun j hj => ?_⟩, ?_, ?_, ?_, fun i hi => hreg i hi, h30,
    fun x hx => ?_, fun x hx => ?_, fun x hx a ha => ?_, fun x hx a ha => ?_,
    fun x hx a ha => (hout x hx).2.2 a ha |>.2, by rw [hplo]; exact st⟩
  · rcases hn with rfl | rfl
    · simp only [pthShape, List.take_succ_cons, List.take_zero, List.length_cons,
        List.length_nil] at hi ⊢
      obtain rfl : i = 0 := by omega
      exact h0 b
    · simp only [pthShape, List.take_succ_cons, List.take_zero, List.length_cons,
        List.length_nil] at hi ⊢
      rcases i with _ | _ | i
      · exact h0 b
      · exact h1 rfl b
      · omega
  · rcases hn with rfl | rfl <;>
      simp only [pthShape, List.take_succ_cons, List.take_zero, List.length_cons,
        List.length_nil] at hj <;> omega
  · rcases hn with rfl | rfl <;> simp [pthShape]
  · rcases hn with rfl | rfl <;> simp [pthShape]
  · rcases hn with rfl | rfl <;> simp [pthShape]
  · simp only [pthShape, List.nil_append] at hx
    exact ⟨(hout x hx).1, (hout x hx).2.1⟩
  · simp [pthShape] at hx
  · simp only [pthShape] at hx
    exact errStatic_rw (B.envOk hm.ek b) ((hout x hx).2.2 a ha).1
  · simp only [pthShape, List.nil_append] at hx
    rw [hplo, hm.spEq b]
    intro hs
    exact B.stk_img (B.below_sub hs) (errStatic_facts ((hout x hx).2.2 a ha).1).1

end calls

/-! ## The end -/

/-- The statics at entry (after `CRYPTO_get_thread_local`'s first `pthread_once`). -/
structure Init (m : Memory) : Prop where
  once : m.read32 0x1011020#64 = 2#32
  created : m.read32 0x1011024#64 = 1#32
  key : m.read32 0x1011028#64 = 0#32
  tsd : m.read64 tdTsdAddr = muslTsdAddr
  tsd0 : m.read64 muslTsdAddr = 0#64
  lock : ∀ a, InRange 0x1011058#64 12 a → m.read8 a = 0#8

/-- What the call leaves, at its return. -/
structure Done (S : Bool → State) (env : HeapEnv) (L : Live) (lo sp st dtor ret : BitVec 64)
    (sec : Secrets) (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (R bc nc tc : Nat) (T : Bool → State) (tb : BitVec 64) : Prop where
  abi : ∀ b, AbiReturn (S b) (T b)
  x0 : ∀ b, (T b).regs.read 0#5 = 1#64
  x30 : ∀ b, (T b).regs.read 30#5 = ret
  dit : ∀ b, (T b).dit = (S b).dit
  ek : ∀ b, EnvKept (S b) (T b)
  img : ∀ b, ImageLoaded (T b)
  os : ∀ b, OsKept (S b) (T b)
  fr : ∀ b, MemFrame (HeapCallFp env L lo (S b) SetW) (S b) (T b)
  pk : ∀ b, PermKept (fun a => env.others a ∨ InLive L a) (S b) (T b)
  low : LowEq (Secrets.afterCall sec (fun i => i = 0#5) (stackBelow lo sp)) (T false) (T true)
  fresh : ∀ b, FreshBlock env.others L (T b).mem tb 40
  hinv : ∀ b, HInv env (L ++ [(tb, 40)]) R (bc - mallocPhysCost 40) (nc - mapCountCost 40)
    (tc - mapByteCost 40) (T b)
  once : ∀ b, (T b).mem.read32 0x1011020#64 = 2#32
  created : ∀ b, (T b).mem.read32 0x1011024#64 = 1#32
  key : ∀ b, (T b).mem.read32 0x1011028#64 = 0#32
  tsd : ∀ b, (T b).mem.read64 tdTsdAddr = muslTsdAddr
  tsd0 : ∀ b, (T b).mem.read64 muslTsdAddr = tb
  tab0 : ∀ b, (T b).mem.read64 tb = st
  dtor : ∀ b, (T b).mem.read64 0x1011030#64 = dtor
  lock : ∀ b, (T b).mem.read32 0x101105c#64 = 0#32
  used : ∀ b, (T b).mem.read8 tdTsdUsedAddr = (S b).mem.read8 tdTsdUsedAddr ||| 1#8


/-- A byte of the queue's statics the call does not write, by its address. -/
def NatStat (j : Nat) : Prop :=
  (0x1011020 ≤ j ∧ j < 0x1011080 ∨ 0x10115e0 ≤ j ∧ j < 0x1011e20 ∨
    0x10110f8 ≤ j ∧ j < 0x1011100 ∨ j = 0x10110ba) ∧
  ¬ (0x10115e0 ≤ j ∧ j < 0x10115e8 ∨ j = 0x10110ba ∨ 0x101105c ≤ j ∧ j < 0x1011060 ∨
    0x1011030 ≤ j ∧ j < 0x1011038)

theorem ns_of {a : BitVec 64} (h : NatStat a.toNat) : ErrStatic a ∧ ¬ SetW a := by
  simp only [NatStat, ErrStatic, SetW, InRange, muslTsdAddr, tdTsdUsedAddr, bsslThreadLocalAddr,
    tdTsdAddr, BitVec.toNat_ofNat] at *
  omega

theorem ns_rng (x : BitVec 64) (n : Nat) (hx : x.toNat + n < 2 ^ 64)
    (h : ∀ i, i < n → NatStat (x.toNat + i)) :
    ∀ i, i < n → ErrStatic (x + BitVec.ofNat 64 i) ∧ ¬ SetW (x + BitVec.ofNat 64 i) := by
  intro i hi
  refine ns_of ?_
  rw [toNat_add_of x i (by omega)]
  exact h i hi

theorem ns_once : ∀ i, i < 4 → ErrStatic (0x1011020#64 + BitVec.ofNat 64 i) ∧
    ¬ SetW (0x1011020#64 + BitVec.ofNat 64 i) :=
  ns_rng _ 4 (by decide) (fun i hi => by simp only [NatStat, BitVec.toNat_ofNat]; omega)
theorem ns_created : ∀ i, i < 4 → ErrStatic (0x1011024#64 + BitVec.ofNat 64 i) ∧
    ¬ SetW (0x1011024#64 + BitVec.ofNat 64 i) :=
  ns_rng _ 4 (by decide) (fun i hi => by simp only [NatStat, BitVec.toNat_ofNat]; omega)
theorem ns_key : ∀ i, i < 4 → ErrStatic (0x1011028#64 + BitVec.ofNat 64 i) ∧
    ¬ SetW (0x1011028#64 + BitVec.ofNat 64 i) :=
  ns_rng _ 4 (by decide) (fun i hi => by simp only [NatStat, BitVec.toNat_ofNat]; omega)
theorem ns_tsd : ∀ i, i < 8 → ErrStatic (tdTsdAddr + BitVec.ofNat 64 i) ∧
    ¬ SetW (tdTsdAddr + BitVec.ofNat 64 i) :=
  ns_rng _ 8 (by decide) (fun i hi => by simp only [NatStat, tdTsdAddr, BitVec.toNat_ofNat]; omega)
theorem ns_lock0 : ∀ i, i < 4 → ErrStatic (0x1011058#64 + BitVec.ofNat 64 i) ∧
    ¬ SetW (0x1011058#64 + BitVec.ofNat 64 i) :=
  ns_rng _ 4 (by decide) (fun i hi => by simp only [NatStat, BitVec.toNat_ofNat]; omega)
theorem ns_lock8 : ∀ i, i < 4 → ErrStatic (0x1011060#64 + BitVec.ofNat 64 i) ∧
    ¬ SetW (0x1011060#64 + BitVec.ofNat 64 i) :=
  ns_rng _ 4 (by decide) (fun i hi => by simp only [NatStat, BitVec.toNat_ofNat]; omega)

theorem es_rng (x : BitVec 64) (n : Nat) (hx : x.toNat + n < 2 ^ 64)
    (h : ∀ i, i < n → ErrStatic (BitVec.ofNat 64 (x.toNat + i))) :
    ∀ i, i < n → ErrStatic (x + BitVec.ofNat 64 i) := by
  intro i hi
  have := h i hi
  rwa [← toNat_add_of x i (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem es_g0 : ∀ i, i < 8 → ErrStatic (0x1011030#64 + BitVec.ofNat 64 i) :=
  es_rng _ 8 (by decide) (fun i hi => Or.inl (by
    simp only [InRange, bsslThreadLocalAddr, BitVec.toNat_ofNat]; omega))

theorem es_lockw : ∀ i, i < 4 → ErrStatic (0x101105c#64 + BitVec.ofNat 64 i) :=
  es_rng _ 4 (by decide) (fun i hi => Or.inl (by
    simp only [InRange, bsslThreadLocalAddr, BitVec.toNat_ofNat]; omega))

/-- Static bytes the call reads, over a write off the image. -/
theorem rd_off_img {m m' : Memory} {A : BitVec 64 → Prop} (w : Wrote A m m')
    (hA : ∀ a, A a → ¬ InImage a) {x : BitVec 64} {n : Nat}
    (hx : ∀ i, i < n → ErrStatic (x + BitVec.ofNat 64 i)) :
    ∀ i, i < n → ¬ A (x + BitVec.ofNat 64 i) :=
  fun i hi h => hA _ h (errStatic_facts (hx i hi)).1

theorem regs_final (r : RegFile) (v20 v19 v23 v22 v21 v29 ret : BitVec 64) (i : BitVec 5) :
    ((((((((r.write 0#5 1#64).write 20#5 v20).write 19#5 v19).write 23#5 v23).write 22#5 v22).write
      21#5 v21).write 29#5 v29).write 30#5 ret).read i =
    if i = 30#5 then ret else if i = 29#5 then v29 else if i = 21#5 then v21 else
    if i = 22#5 then v22 else if i = 23#5 then v23 else if i = 19#5 then v19 else
    if i = 20#5 then v20 else if i = 0#5 then 1#64 else r.read i := by
  simp only [rd_write]

section segs

variable {k : State → State} {s₀ S U : Bool → State} {Q : (Bool → State) → Prop} {env : HeapEnv}
  {L : Live} {lo sp st dtor ret : BitVec 64} {sec : Secrets}
  {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}

theorem spal (B : Base s₀ S env L lo sp ret sec) :
    ((sp - 64#64) &&& 0xf#64 == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, B.sp64]
  rw [show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := B.al; have := B.loLe
  simp only [BitVec.toNat_ofNat]
  omega


theorem readLe_read32 (m : Memory) (a : BitVec 64) : (m.read32 a).toNat = readLe m a 4 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read32
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

theorem readLe4_of {m : Memory} {a : BitVec 64} {v : BitVec 32} (h : m.read32 a = v) :
    readLe m a 4 = v.toNat := by rw [← readLe_read32, h]

theorem readLe8_of {m : Memory} {a : BitVec 64} {v : BitVec 64} (h : m.read64 a = v) :
    readLe m a 8 = v.toNat := by rw [← Ossl.readLe_read64, h]

theorem isReadable_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨Perm.rw, h.1, rfl⟩, h.2⟩

theorem pubBytes_static (B : Base s₀ S env L lo sp ret sec) (hm : Mid S env L lo sp st dtor ret sec U)
    {σ : Secrets} (hps : Secrets.Sub σ (sig sec lo sp)) (x : Buf) (hx : x.1.toNat + x.2 ≤ 2 ^ 64)
    (hes : ∀ a, InBuf x a → ErrStatic a) (b : Bool) : PubBytes σ (U b) x :=
  ⟨hx, fun a ha => ⟨isReadable_of_rw (errStatic_rw (B.envOk hm.ek b) (hes a ha)),
    fun h' => B.img_pub (errStatic_facts (hes a ha)).1 (hps.2.2.2.2 a h')⟩⟩

theorem pubIn_static (B : Base s₀ S env L lo sp ret sec) (hm : Mid S env L lo sp st dtor ret sec U)
    (p : PlainArgs PthArgs) (hps : Secrets.Sub p.sec (sig sec lo sp)) (hplo : p.stackLo = lo)
    (x : Buf) (hx : x.1.toNat + x.2 ≤ 2 ^ 64) (hes : ∀ a, InBuf x a → ErrStatic a) (b : Bool) :
    PubIn p (U b) x :=
  ⟨pubBytes_static B hm hps x hx hes b, fun a ha hs => by
    rw [hplo, hm.spEq b] at hs
    exact B.stk_img (B.below_sub hs) (errStatic_facts (hes a ha)).1⟩

theorem es_of (x : BitVec 64) (n : Nat) (hx : x.toNat + n < 2 ^ 64)
    (h : ∀ j, x.toNat ≤ j → j < x.toNat + n → (0x1011020 ≤ j ∧ j < 0x1011080 ∨
      0x10115e0 ≤ j ∧ j < 0x1011e20 ∨ 0x10110f8 ≤ j ∧ j < 0x1011100 ∨ j = 0x10110ba)) :
    ∀ a, InBuf (x, n) a → ErrStatic a := by
  intro a ha
  have := h a.toNat ha.1 ha.2
  simp only [ErrStatic, InRange, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat]
  omega

theorem es_froz_of (x : BitVec 64) (n : Nat)
    (h : ∀ j, x.toNat ≤ j → j < x.toNat + n → (0x1011020 ≤ j ∧ j < 0x1011080 ∨
      0x10115e0 ≤ j ∧ j < 0x1011e20 ∨ 0x10110f8 ≤ j ∧ j < 0x1011100 ∨ j = 0x10110ba)) :
    ∀ a, InBuf (x, n) a → ErrStatic a ∧ ¬ FrozenStatic a := by
  intro a ha
  have := h a.toNat ha.1 ha.2
  simp only [ErrStatic, FrozenStatic, InGot, InVmlock, vmlockAddr, InThreadDesc, InErrno, InRange, bsslThreadLocalAddr,
    muslTsdAddr, tdTsdAddr, tdTsdUsedAddr, gotAddr, gotLen, libcAddr, threadDescAddr, errnoAddr,
    BitVec.toNat_ofNat]
  omega


theorem readLe_zero {m : Memory} : ∀ (n : Nat) (x : BitVec 64),
    (∀ i, i < n → m.read8 (x + BitVec.ofNat 64 i) = 0#8) → readLe m x n = 0 := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x hx
    unfold readLe
    rw [show m.read8 x = 0#8 by simpa using hx 0 (by omega), ih (x + 1#64)]
    · rfl
    intro i hi
    have := hx (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem nin_rng (x a : BitVec 64) (n k : Nat) (h : x.toNat + k ≤ a.toNat ∨ a.toNat + n ≤ x.toNat)
    (hx : x.toNat + k < 2 ^ 64) : ∀ i, i < k → ¬ InRange a n (x + BitVec.ofNat 64 i) := by
  intro i hi h'
  unfold InRange at h'
  rw [toNat_add_of x i (by omega)] at h'
  omega

theorem read32_eq_of_readLe {m : Memory} {a : BitVec 64} {v : BitVec 32}
    (h : readLe m a 4 = v.toNat) : m.read32 a = v :=
  BitVec.eq_of_toNat_eq (by rw [readLe_read32]; exact h)

theorem read64_eq_of_readLe {m : Memory} {a : BitVec 64} {v : BitVec 64}
    (h : readLe m a 8 = v.toNat) : m.read64 a = v :=
  BitVec.eq_of_toNat_eq (by rw [Ossl.readLe_read64]; exact h)

theorem site_unlock : (0x10067d8#64 : BitVec 64) ∈ returnSites mutexUnlockAddr := by decide +kernel
theorem site_lock : (0x10067bc#64 : BitVec 64) ∈ returnSites mutexLockAddr := by decide +kernel
theorem site_set : (0x1006804#64 : BitVec 64) ∈ returnSites setSpecificAddr := by decide +kernel
theorem site_get : (0x10067a8#64 : BitVec 64) ∈ returnSites getSpecificAddr := by decide +kernel
theorem site_once : (0x100678c#64 : BitVec 64) ∈ returnSites pthreadOnceAddr := by decide +kernel

theorem lw {P : BitVec 5 → Prop} {r1 r2 : RegFile} (h : ∀ i, ¬ P i → r1.read i = r2.read i)
    (d : BitVec 5) (v : BitVec 64) : ∀ i, ¬ P i → (r1.write d v).read i = (r2.write d v).read i := by
  intro i hi
  rw [rd_write, rd_write]
  split
  · rfl
  · exact h i hi

theorem reg0_only {σ : Secrets} (h0 : ¬ σ.regs 0#5) : ∀ i : BitVec 5, i.toNat < 1 → ¬ σ.regs i := by
  intro i hi
  obtain rfl : i = 0#5 := BitVec.eq_of_toNat_eq (by simp; omega)
  exact h0

theorem reg01 {σ : Secrets} (h0 : ¬ σ.regs 0#5) (h1 : ¬ σ.regs 1#5) :
    ∀ i : BitVec 5, i.toNat < 2 → ¬ σ.regs i := by
  intro i hi
  rcases (show i.toNat = 0 ∨ i.toNat = 1 by omega) with e | e
  · obtain rfl : i = 0#5 := BitVec.eq_of_toNat_eq e
    exact h0
  · obtain rfl : i = 1#5 := BitVec.eq_of_toNat_eq e
    exact h1

theorem nr (B : Base s₀ S env L lo sp ret sec) {pc : BitVec 64}
    (h : 0x1006758 ≤ pc.toNat ∧ pc.toNat < 0x1006834) : ∀ b, pc ≠ (s₀ b).regs.read 30 :=
  fun b e => B.hra b (e ▸ h)

theorem done_of (hH : HeapOk_v2 (kernelProgram k) HInv) (B : Base s₀ S env L lo sp ret sec)
    (hm : Mid S env L lo sp st dtor ret sec U) {tb : BitVec 64} {R bc nc tc : Nat}
    (hfr : ∀ b, FreshBlock env.others L (U b).mem tb 40)
    (hinv : ∀ b, HInv env (L ++ [(tb, 40)]) R (bc - mallocPhysCost 40) (nc - mapCountCost 40)
      (tc - mapByteCost 40) (U b))
    (hI : ∀ b, Init (S b).mem)
    (hst : ∀ b a, ErrStatic a → ¬ SetW a → (U b).mem.read8 a = (S b).mem.read8 a)
    (htsd0 : ∀ b, (U b).mem.read64 muslTsdAddr = tb)
    (hdt : ∀ b, (U b).mem.read64 0x1011030#64 = dtor)
    (hlk : ∀ b, (U b).mem.read32 0x101105c#64 = 0#32)
    (hused : ∀ b, (U b).mem.read8 tdTsdUsedAddr = (S b).mem.read8 tdTsdUsedAddr ||| 1#8) :
    Done S env L lo sp st dtor ret sec HInv R bc nc tc (fun b => { U b with
      regs := ((((((((U b).regs.write 0#5 1#64).write 20#5 ((S b).regs.read 20#5)).write 19#5
        ((S b).regs.read 19#5)).write 23#5 ((S b).regs.read 23#5)).write 22#5
        ((S b).regs.read 22#5)).write 21#5 ((S b).regs.read 21#5)).write 29#5
        ((S b).regs.read 29#5)).write 30#5 ret,
      sp := sp, pc := ret, mem := (U b).mem.write64 tb st }) tb := by
  have rtb : ∀ b, RwN (U b).mem tb 8 := fun b i hi =>
    ((hfr b).2.2.2.2 _ (inRange_add tb 40 i (by have := (hfr b).2.2.2.1; omega) (by omega))).1
  have wtb : ∀ b, Wrote (InRange tb 40) (U b).mem ((U b).mem.write64 tb st) := fun b =>
    Wrote.w64 st (fun i hi => inRange_add tb 40 i (by have := (hfr b).2.2.2.1; omega) (by omega))
      (rtb b)
  have tbimg : ∀ b a, InRange tb 40 a → ¬ InImage a := fun b a h => ((hfr b).2.2.2.2 a h).2.2.2
  have hfp : ∀ b a, InRange tb 40 a → Fp env L lo sp a := fun b a h =>
    Or.inl ⟨((hfr b).2.2.2.2 a h).2.1, ((hfr b).2.2.2.2 a h).2.2.1, ((hfr b).2.2.2.2 a h).2.2.2⟩
  have sv : ∀ i : BitVec 5, ¬ (sig sec lo sp).regs i → (S false).regs.read i = (S true).regs.read i :=
    fun i hi => B.low.1 i (fun h' => hi (Or.inl h'))
  have k32 : ∀ b x, (∀ i, i < 4 → ErrStatic (x + BitVec.ofNat 64 i) ∧ ¬ SetW (x + BitVec.ofNat 64 i)) →
      ((U b).mem.write64 tb st).read32 x = (S b).mem.read32 x := by
    intro b x hx
    rw [read32_wrote (wtb b) (rd_off_img (wtb b) (tbimg b) (fun i hi => (hx i hi).1))]
    exact read32_congr (P := fun a => ErrStatic a ∧ ¬ SetW a) (fun a h => hst b a h.1 h.2) x hx
  refine ⟨fun b => ⟨(hm.good b).2.1, (B.x30 b).symm, (B.spEq b).symm, fun i h1 h2 => ?_,
      fun i h1 h2 => hm.vlo b i h1 h2⟩, fun b => ?_, fun b => ?_,
    fun b => (hm.good b).2.2.trans (B.dit b).symm,
    fun b => Ossl.envKept_trans' (hm.ek b) (Ossl.envKept_of_wrote (wtb b) (tbimg b) rfl),
    fun b => imageLoaded_of (hm.img b) (wtb b) (fun x hx hg => tbimg b x hx (Ossl.got_image hg))
      (fun x hx => (hfr b).2.2.2.2 x hx |>.1),
    fun b => hm.os b, fun b a ha => ?_, fun b a ha => ?_, ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_⟩
  · show (((((((((U b).regs.write 0#5 1#64).write 20#5 _).write 19#5 _).write 23#5 _).write 22#5
      _).write 21#5 _).write 29#5 _).write 30#5 ret).read i = _
    rw [regs_final]
    by_cases c30 : i = 30#5
    · subst c30; simp at h2
    rw [if_neg c30]
    by_cases c29 : i = 29#5
    · rw [if_pos c29, c29]
    rw [if_neg c29]
    by_cases c21 : i = 21#5
    · rw [if_pos c21, c21]
    rw [if_neg c21]
    by_cases c22 : i = 22#5
    · rw [if_pos c22, c22]
    rw [if_neg c22]
    by_cases c23 : i = 23#5
    · rw [if_pos c23, c23]
    rw [if_neg c23]
    by_cases c19 : i = 19#5
    · rw [if_pos c19, c19]
    rw [if_neg c19]
    by_cases c20 : i = 20#5
    · rw [if_pos c20, c20]
    rw [if_neg c20]
    by_cases c0 : i = 0#5
    · subst c0; simp at h1
    rw [if_neg c0]
    refine hm.r24 b i ?_ (by
      have : i.toNat ≠ 29 := fun e => c29 (BitVec.eq_of_toNat_eq e)
      omega)
    rcases Nat.lt_or_ge i.toNat 24 with h | h
    · exfalso
      have : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 := by omega
      rcases this with e | e | e | e | e
      · exact c19 (BitVec.eq_of_toNat_eq e)
      · exact c20 (BitVec.eq_of_toNat_eq e)
      · exact c21 (BitVec.eq_of_toNat_eq e)
      · exact c22 (BitVec.eq_of_toNat_eq e)
      · exact c23 (BitVec.eq_of_toNat_eq e)
    · exact h
  · show (((((((((U b).regs.write 0#5 1#64).write 20#5 _).write 19#5 _).write 23#5 _).write 22#5
      _).write 21#5 _).write 29#5 _).write 30#5 ret).read 0#5 = _
    rw [regs_final]; rfl
  · show (((((((((U b).regs.write 0#5 1#64).write 20#5 _).write 19#5 _).write 23#5 _).write 22#5
      _).write 21#5 _).write 29#5 _).write 30#5 ret).read 30#5 = _
    rw [regs_final]; rfl
  · rw [fp_eq, B.spEq b] at ha
    obtain ⟨p1, v1, r1⟩ := hm.fr b a ha
    exact ⟨((wtb b).perm a).trans p1, ((wtb b).vm a).trans v1,
      ((wtb b).rd a (fun h' => ha (hfp b a h'))).trans r1⟩
  · obtain ⟨p1, v1⟩ := hm.pk b a ha
    exact ⟨((wtb b).perm a).trans p1, ((wtb b).vm a).trans v1⟩
  · obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hm.low
    refine ⟨fun i hi => ?_, lvl, lvh, fun h' => absurd trivial h', fun a => ?_, fun a => ?_,
      fun a ha => ?_, rfl, rfl, ltp, lfpsr, ldit, lexcl, lst, los⟩
    · show (((((((((U false).regs.write 0#5 1#64).write 20#5 _).write 19#5 _).write 23#5 _).write
        22#5 _).write 21#5 _).write 29#5 _).write 30#5 ret).read i =
        (((((((((U true).regs.write 0#5 1#64).write 20#5 _).write 19#5 _).write 23#5 _).write
        22#5 _).write 21#5 _).write 29#5 _).write 30#5 ret).read i
      rw [regs_final, regs_final]
      by_cases c30 : i = 30#5
      · rw [if_pos c30, if_pos c30]
      rw [if_neg c30, if_neg c30]
      by_cases c29 : i = 29#5
      · rw [if_pos c29, if_pos c29]; subst c29; exact sv _ hi
      rw [if_neg c29, if_neg c29]
      by_cases c21 : i = 21#5
      · rw [if_pos c21, if_pos c21]; subst c21; exact sv _ hi
      rw [if_neg c21, if_neg c21]
      by_cases c22 : i = 22#5
      · rw [if_pos c22, if_pos c22]; subst c22; exact sv _ hi
      rw [if_neg c22, if_neg c22]
      by_cases c23 : i = 23#5
      · rw [if_pos c23, if_pos c23]; subst c23; exact sv _ hi
      rw [if_neg c23, if_neg c23]
      by_cases c19 : i = 19#5
      · rw [if_pos c19, if_pos c19]; subst c19; exact sv _ hi
      rw [if_neg c19, if_neg c19]
      by_cases c20 : i = 20#5
      · rw [if_pos c20, if_pos c20]; subst c20; exact sv _ hi
      rw [if_neg c20, if_neg c20]
      by_cases c0 : i = 0#5
      · rw [if_pos c0, if_pos c0]
      rw [if_neg c0, if_neg c0]
      exact lr i hi
    · show ((U false).mem.write64 tb st).perm a = ((U true).mem.write64 tb st).perm a
      rw [(wtb false).perm, (wtb true).perm]; exact lperm a
    · show ((U false).mem.write64 tb st).vmMeta a = ((U true).mem.write64 tb st).vmMeta a
      rw [(wtb false).vm, (wtb true).vm]; exact lvm a
    · exact same_w64 tb st (lmem a ha)
  · exact ⟨(hfr b).1, (hfr b).2.1, (hfr b).2.2.1, (hfr b).2.2.2.1, fun a ha =>
      ⟨(wtb b).isRw ((hfr b).2.2.2.2 a ha).1, ((hfr b).2.2.2.2 a ha).2⟩⟩
  · refine hinv_step hH B (s := U b) (fun a => ⟨(wtb b).perm a, (wtb b).vm a⟩)
      (fun a _ _ hl => (wtb b).rd a (fun h' => hl ⟨(tb, 40), by simp, h'⟩)) rfl rfl (hinv b)
  · rw [k32 b _ ns_once]; exact (hI b).once
  · rw [k32 b _ ns_created]; exact (hI b).created
  · rw [k32 b _ ns_key]; exact (hI b).key
  · show ((U b).mem.write64 tb st).read64 tdTsdAddr = _
    rw [read64_wrote (wtb b) (rd_off_img (wtb b) (tbimg b) (fun i hi => (ns_tsd i hi).1)),
      read64_congr (P := fun a => ErrStatic a ∧ ¬ SetW a) (fun a h => hst b a h.1 h.2) _ ns_tsd]
    exact (hI b).tsd
  · show ((U b).mem.write64 tb st).read64 muslTsdAddr = _
    rw [read64_wrote (wtb b) (rd_off_img (wtb b) (tbimg b) es_musl)]; exact htsd0 b
  · exact read64_write64_same _ _ _
  · show ((U b).mem.write64 tb st).read64 0x1011030#64 = _
    rw [read64_wrote (wtb b) (rd_off_img (wtb b) (tbimg b)
      es_g0)]; exact hdt b
  · show ((U b).mem.write64 tb st).read32 0x101105c#64 = _
    rw [read32_wrote (wtb b) (rd_off_img (wtb b) (tbimg b) es_lockw)]; exact hlk b
  · show ((U b).mem.write64 tb st).read8 tdTsdUsedAddr = _
    rw [(wtb b).rd _ (fun h' => tbimg b _ h' (by
      simp only [InImage, InRange, tdTsdUsedAddr, BitVec.toNat_ofNat]; omega))]
    exact hused b

/-- From `mutex_unlock`'s return to `ret`. -/
theorem segE (hH : HeapOk_v2 (kernelProgram k) HInv) (B : Base s₀ S env L lo sp ret sec)
    (hm : Mid S env L lo sp st dtor ret sec U) {tb : BitVec 64} {R bc nc tc : Nat}
    (hpc : ∀ b, (U b).pc = 0x10067d8#64) (h22 : ∀ b, (U b).regs.read 22#5 = tb)
    (hfr : ∀ b, FreshBlock env.others L (U b).mem tb 40)
    (hinv : ∀ b, HInv env (L ++ [(tb, 40)]) R (bc - mallocPhysCost 40) (nc - mapCountCost 40)
      (tc - mapByteCost 40) (U b))
    (hI : ∀ b, Init (S b).mem)
    (hst : ∀ b a, ErrStatic a → ¬ SetW a → (U b).mem.read8 a = (S b).mem.read8 a)
    (htsd0 : ∀ b, (U b).mem.read64 muslTsdAddr = tb)
    (hdt : ∀ b, (U b).mem.read64 0x1011030#64 = dtor)
    (hlk : ∀ b, (U b).mem.read32 0x101105c#64 = 0#32)
    (hused : ∀ b, (U b).mem.read8 tdTsdUsedAddr = (S b).mem.read8 tdTsdUsedAddr ||| 1#8)
    (h : ∀ T, Done S env L lo sp st dtor ret sec HInv R bc nc tc T tb → Reach k s₀ T Q) :
    Reach k s₀ U Q := by
  have f64 : ∀ b, (U b).sp = sp - 64#64 := hm.spEq
  have rtb : ∀ b, RwN (U b).mem tb 8 := fun b i hi =>
    ((hfr b).2.2.2.2 _ (inRange_add tb 40 i (by have := (hfr b).2.2.2.1; omega) (by omega))).1
  -- mov w0, #1
  refine stepA 0x10067d8#64 22488 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun _ s => { s with regs := s.regs.write 0#5 1#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good hpc
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  simp only [hpc]
  dsimp only [BitVec.reduceAdd]
  -- str x19, [x22, w21, uxtw #3]
  refine stepStr 0x10067dc#64 22492 .X64 (.gpr 19#5) (.RegOffset (.gpr 22#5) (.gpr 21#5) .UXTW 3)
    tb (fun _ => st) rfl rfl (by decide) (by decide) hm.good (fun _ => rfl) (nr B (by decide))
    (fun b => rfl) (fun b => ?_) (fun b => rtb b) (fun b => ?_) ?_
  · simp [evalAddrMode, CpuState.readReg64, rd_write, h22 b, hm.r21 b, extendVal]
  · simp [CpuState.readReg64, rd_write, hm.r19 b]
  dsimp only [Mem.writeSized, BitVec.reduceAdd]
  -- b
  refine stepA 0x10067e0#64 22496 (.b 0x3c#64) (fun _ s => { s with pc := s.pc + 0x3c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (fun b => ?_) (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) ?_
  · exact ⟨code_write64 _ (hm.good b).1 (rtb b), (hm.good b).2.1, (hm.good b).2.2⟩
  dsimp only [BitVec.reduceAdd]
  -- the frame
  have hfr8 : ∀ b, (U b).sp.toNat + 0 = (sp - 64#64).toNat := fun b => by rw [f64 b]; rfl
  have wtb : ∀ b, Wrote (InRange tb 40) (U b).mem ((U b).mem.write64 tb st) := fun b =>
    Wrote.w64 st (fun i hi => inRange_add tb 40 i (by have := (hfr b).2.2.2.1; omega) (by omega))
      (rtb b)
  have frm : ∀ b a, InRange (sp - 64#64) 64 a →
      ((U b).mem.write64 tb st).read8 a = (frameOf (S b) sp ret).read8 a := by
    intro b a ha
    rw [(wtb b).rd a (fun h' => ((hfr b).2.2.2.2 a h').2.2.1 (B.oth a (B.frame_stk ha)))]
    exact hm.frame b a ha
  have frd : ∀ b (o : Nat), o + 8 ≤ 64 →
      ((U b).mem.write64 tb st).read64 (sp - 64#64 + BitVec.ofNat 64 o) =
        (frameOf (S b) sp ret).read64 (sp - 64#64 + BitVec.ofNat 64 o) := by
    intro b o ho
    refine read64_congr (frm b) _ (fun i hi => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add _ 64 _ (by rw [B.sp64]; have := B.sp48; omega) (by omega)
  have frw : ∀ b (o : Nat), o + 8 ≤ 64 → RwN ((U b).mem.write64 tb st) (sp - 64#64 + BitVec.ofNat 64 o) 8 := by
    intro b o ho i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have ha := inRange_add (sp - 64#64) 64 (o + i) (by rw [B.sp64]; have := B.sp48; omega) (by omega)
    have hs := B.frame_stk ha
    exact (wtb b).isRw (isRw_congr (hm.pk b _ (Or.inl (B.oth _ hs))) (B.stk b _ hs).1)
  have pr := fun b => proM_reads (S b).mem (sp - 64#64) ((S b).regs.read 29#5) ret
    ((S b).regs.read 22#5) ((S b).regs.read 21#5) ((S b).regs.read 20#5) ((S b).regs.read 19#5)
    ((S b).regs.read 23#5)
  have c30 : sp - 64#64 + 0x30#64 = sp - 64#64 + BitVec.ofNat 64 48 := rfl
  have c38 : sp - 64#64 + 0x30#64 + 8#64 = sp - 64#64 + BitVec.ofNat 64 56 := by
    rw [BitVec.add_assoc]; rfl
  have c10 : sp - 64#64 + 0x10#64 = sp - 64#64 + BitVec.ofNat 64 16 := rfl
  have c20 : sp - 64#64 + 0x20#64 = sp - 64#64 + BitVec.ofNat 64 32 := rfl
  have c28 : sp - 64#64 + 0x20#64 + 8#64 = sp - 64#64 + BitVec.ofNat 64 40 := by
    rw [BitVec.add_assoc]; rfl
  have c00 : sp - 64#64 = sp - 64#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have c08 : sp - 64#64 + 8#64 = sp - 64#64 + BitVec.ofNat 64 8 := rfl
  have gd : ∀ b, Code ((U b).mem.write64 tb st) := fun b => code_write64 _ (hm.good b).1 (rtb b)
  -- ldp x20, x19, [sp, #0x30]
  refine stepLdp 0x100681c#64 22556 20#5 19#5 (.Offset .sp 0x30#64) (sp - 64#64 + 0x30#64)
    (fun b => (S b).regs.read 20#5) (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide)
    rfl rfl (fun b => ⟨gd b, (hm.good b).2.1, (hm.good b).2.2⟩) (fun _ => rfl) (nr B (by decide))
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · show (((U b).sp &&& 0xf#64 == 0#64)) = true
    rw [f64 b]; exact spal B
  · show ((U b).sp + 0x30#64, none) = _
    rw [f64 b]
  · rw [c30]; exact frw b 48 (by omega)
  · rw [c38]; exact frw b 56 (by omega)
  · show ((U b).mem.write64 tb st).read64 _ = _
    rw [c30, frd b 48 (by omega), ← c30]; exact (pr b).2.2.2.2.2.1
  · show ((U b).mem.write64 tb st).read64 _ = _
    rw [c38, frd b 56 (by omega), ← c38]; exact (pr b).2.2.2.2.2.2
  dsimp only [BitVec.reduceAdd]
  -- ldr x23, [sp, #0x10]
  refine stepLdr 0x1006820#64 22560 .W64 .X64 23#5 (.Offset .sp 0x10#64) (sp - 64#64 + 0x10#64)
    (fun b => (S b).regs.read 23#5) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨gd b, (hm.good b).2.1, (hm.good b).2.2⟩) (fun _ => rfl) (nr B (by decide))
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · show (((U b).sp &&& 0xf#64 == 0#64)) = true
    rw [f64 b]; exact spal B
  · show ((U b).sp + 0x10#64, none) = _
    rw [f64 b]
  · rw [c10]; exact frw b 16 (by omega)
  · show ((U b).mem.write64 tb st).read64 _ = _
    rw [c10, frd b 16 (by omega), ← c10]; exact (pr b).2.2.1
  dsimp only [BitVec.reduceAdd]
  -- ldp x22, x21, [sp, #0x20]
  refine stepLdp 0x1006824#64 22564 22#5 21#5 (.Offset .sp 0x20#64) (sp - 64#64 + 0x20#64)
    (fun b => (S b).regs.read 22#5) (fun b => (S b).regs.read 21#5) rfl rfl (by decide) (by decide)
    rfl rfl (fun b => ⟨gd b, (hm.good b).2.1, (hm.good b).2.2⟩) (fun _ => rfl) (nr B (by decide))
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · show (((U b).sp &&& 0xf#64 == 0#64)) = true
    rw [f64 b]; exact spal B
  · show ((U b).sp + 0x20#64, none) = _
    rw [f64 b]
  · rw [c20]; exact frw b 32 (by omega)
  · rw [c28]; exact frw b 40 (by omega)
  · show ((U b).mem.write64 tb st).read64 _ = _
    rw [c20, frd b 32 (by omega), ← c20]; exact (pr b).2.2.2.1
  · show ((U b).mem.write64 tb st).read64 _ = _
    rw [c28, frd b 40 (by omega), ← c28]; exact (pr b).2.2.2.2.1
  dsimp only [BitVec.reduceAdd]
  -- ldp x29, x30, [sp], #0x40
  refine stepLdpPost 0x1006828#64 22568 29#5 30#5 0x40#64 (sp - 64#64)
    (fun b => (S b).regs.read 29#5) (fun _ => ret) rfl rfl (by decide) (by decide) rfl rfl
    (fun b => ⟨gd b, (hm.good b).2.1, (hm.good b).2.2⟩) (fun _ => rfl) (nr B (by decide))
    f64 (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
    (fun b => by rw [show sp - 64#64 + 0x40#64 = sp by bv_omega]; exact B.hs0 b)
  · show (((U b).sp &&& 0xf#64 == 0#64)) = true
    rw [f64 b]; exact spal B
  · rw [c00]; exact frw b 0 (by omega)
  · rw [c08]; exact frw b 8 (by omega)
  · show ((U b).mem.write64 tb st).read64 _ = _
    rw [c00, frd b 0 (by omega)]; exact (pr b).1
  · show ((U b).mem.write64 tb st).read64 _ = _
    rw [c08, frd b 8 (by omega), ← c08]; exact (pr b).2.1
  dsimp only [BitVec.reduceAdd]
  -- ret
  refine stepA 0x100682c#64 22572 (.ret (.gpr 30#5)) (fun _ s => { s with pc := ret })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gd b, (hm.good b).2.1, (hm.good b).2.2⟩) (fun _ => rfl) (nr B (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
  have esp : sp - 64#64 + 0x40#64 = sp := by bv_omega
  simp only [esp]
  exact h _ (done_of hH B hm hfr hinv hI hst htsd0 hdt hlk hused)


/-- From `mutex_lock`'s return to `mutex_unlock`'s return. -/
theorem segD (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (B : Base s₀ S env L lo sp ret sec)
    (hm : Mid S env L lo sp st dtor ret sec U) {tb : BitVec 64} {R bc nc tc : Nat}
    (hpc : ∀ b, (U b).pc = 0x10067bc#64) (h0 : ∀ b, ((U b).regs.read 0#5).setWidth 32 = 0#32)
    (h22 : ∀ b, (U b).regs.read 22#5 = tb)
    (hfr : ∀ b, FreshBlock env.others L (U b).mem tb 40)
    (hinv : ∀ b, HInv env (L ++ [(tb, 40)]) R (bc - mallocPhysCost 40) (nc - mapCountCost 40)
      (tc - mapByteCost 40) (U b))
    (hI : ∀ b, Init (S b).mem)
    (hst : ∀ b a, ErrStatic a → ¬ SetW a → (U b).mem.read8 a = (S b).mem.read8 a)
    (htsd0 : ∀ b, (U b).mem.read64 muslTsdAddr = tb)
    (hlk : ∀ b, (U b).mem.read32 0x101105c#64 = 16#32)
    (hused : ∀ b, (U b).mem.read8 tdTsdUsedAddr = (S b).mem.read8 tdTsdUsedAddr ||| 1#8)
    (h : ∀ T, Done S env L lo sp st dtor ret sec HInv R bc nc tc T tb → Reach k s₀ T Q) :
    Reach k s₀ U Q := by
  have rg : ∀ b, RwN (U b).mem 0x1011030#64 8 := fun b i hi =>
    errStatic_rw (B.envOk hm.ek b) (es_g0 i hi)
  -- cbnz w0 (not taken)
  refine stepA 0x10067bc#64 22460 (.cbz .W32 true (.gpr 0#5) 0x54#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good hpc
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h0 b,
      CpuState.advancePC]
  simp only [hpc]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10067c0#64 22464 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10067c4#64 22468 (.adr false (.gpr 8#5) 0xa86c#64)
    (fun _ s => { s with regs := s.regs.write 8#5 0x1011030#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10067c8#64 22472 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10067cc#64 22476 (.adr false (.gpr 0#5) 0xa88c#64)
    (fun _ s => { s with regs := s.regs.write 0#5 0x1011058#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- str x20, [x8, w21, uxtw #3]
  refine stepStr 0x10067d0#64 22480 .X64 (.gpr 20#5) (.RegOffset (.gpr 8#5) (.gpr 21#5) .UXTW 3)
    0x1011030#64 (fun _ => dtor) rfl rfl (by decide) (by decide) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) (fun b => ?_) rg (fun b => ?_) ?_
  · simp [evalAddrMode, CpuState.readReg64, rd_write, hm.r21 b, extendVal]
  · simp [CpuState.readReg64, rd_write, hm.r20 b]
  dsimp only [Mem.writeSized, BitVec.reduceAdd]
  -- bl pthread_mutex_unlock
  refine stepA 0x10067d4#64 22484 (.bl 0x7b34#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x10067d8#64, pc := 0x100e308#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_write64 _ (hm.good b).1 (rg b), (hm.good b).2.1, (hm.good b).2.2⟩)
    (fun _ => rfl) (nr B (by decide)) (fun b => rfl) ?_
  have wd : ∀ b, Wrote (InRange 0x1011030#64 8) (U b).mem ((U b).mem.write64 0x1011030#64 dtor) :=
    fun b => Wrote.w64 dtor (fun i hi => inRange_add _ 8 i (by decide) hi) (rg b)
  have hmid := mid_upd B hm
    (fun b => (((U b).regs.write 8#5 0x1011030#64).write 0#5 0x1011058#64).write 30#5 0x10067d8#64)
    (fun b => (U b).pstate) 0x100e308#64 (fun b => (U b).mem.write64 0x1011030#64 dtor)
    (InRange 0x1011030#64 8) (fun a h' => Or.inr (Or.inr (Or.inr h'))) wd
    (fun a ha => same_w64 _ _ (hm.low.2.2.2.2.2.2.1 a
      (B.img_pub (setW_facts (Or.inr (Or.inr (Or.inr ha)))).2.2.2.1)))
    (fun b i h1 h2 h3 h4 => by
      simp only [rd_write]
      rw [if_neg (by intro e; subst e; simp at h2), if_neg (by intro e; subst e; simp at h1),
        if_neg (by intro e; subst e; simp at h1)])
    (lw (lw (lw hm.low.1 _ _) _ _) _ _)
  let p : PlainArgs PthArgs := ⟨sig sec lo sp, lo, ⟨0x1011058#64, 0#64, tpAddr, 0#64⟩⟩
  -- what the bytes of the statics are at the call
  have kU : ∀ b a, ¬ InRange 0x1011030#64 8 a →
      ((U b).mem.write64 0x1011030#64 dtor).read8 a = (U b).mem.read8 a := fun b a h' => (wd b).rd a h'
  have kS : ∀ b (x : BitVec 64) (n : Nat), (∀ i, i < n → ErrStatic (x + BitVec.ofNat 64 i) ∧
      ¬ SetW (x + BitVec.ofNat 64 i)) →
      readLe ((U b).mem.write64 0x1011030#64 dtor) x n = readLe (S b).mem x n := by
    intro b x n hx
    refine readLe_congr (P := fun a => ErrStatic a ∧ ¬ SetW a) (fun a h' => ?_) n x hx
    rw [kU b a (fun h'' => h'.2 (Or.inr (Or.inr (Or.inr h''))))]
    exact hst b a h'.1 h'.2
  have lz : ∀ b (x : BitVec 64) (n : Nat), (∀ i, i < n → InRange 0x1011058#64 12 (x + BitVec.ofNat 64 i)) →
      readLe (S b).mem x n = 0 := fun b x n hx => readLe_zero n x (fun i hi => (hI b).lock _ (hx i hi))
  refine pcall hP.mutexUnlock B hmid p (sub_refl _) rfl (fun _ => rfl) 0x10067d8#64 site_unlock
    (by decide) (fun b => by simp [rd_write])
    (fun b => ⟨plainPre_pth B hmid p rfl 1 _ (Or.inl rfl) (fun b => by simp [rd_write]; rfl)
      (fun h => absurd h (by decide)) (reg0_only (sig_0 B)) (sig_30 B) ?_ b, ?_⟩) hmid.low ?_ ?_
  · intro x hx
    simp only [pthShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨show (4 : Nat) < 2 ^ 64 by decide,
      show (0x1011058#64 + 4#64 : BitVec 64).toNat + 4 ≤ 2 ^ 64 by decide,
      es_froz_of _ _ (fun j h1 h2 => by
      simp only [p, BitVec.reduceAdd, BitVec.toNat_ofNat] at h1 h2; omega)⟩
  · refine ⟨show (0x1011058#64 : BitVec 64).toNat % 4 = 0 by decide,
      pubIn_static B hmid p (sub_refl _) rfl _
      (show (0x1011058#64 : BitVec 64).toNat + 40 ≤ 2 ^ 64 by decide)
      (es_of _ _ (show (0x1011058#64 : BitVec 64).toNat + 40 < 2 ^ 64 by decide) (fun j h1 h2 => by
        simp only [p, BitVec.toNat_ofNat] at h1 h2; omega)) b, ?_, ?_, ?_⟩
    · show readLe ((U b).mem.write64 0x1011030#64 dtor) 0x1011058#64 4 % 16 = 0
      rw [kS b _ 4 ns_lock0, lz b _ 4 (fun i hi => inRange_add _ 12 i (by decide) (by omega))]
    · show readLe ((U b).mem.write64 0x1011030#64 dtor) (0x1011058#64 + 4#64) 4 = 16
      rw [← readLe_read32, read32_wrote (wd b) (nin_rng _ _ 8 4 (by decide) (by decide))]
      rw [show (0x1011058#64 : BitVec 64) + 4#64 = 0x101105c#64 by decide, hlk b]; rfl
    · show readLe ((U b).mem.write64 0x1011030#64 dtor) (0x1011058#64 + 8#64) 4 = 0
      rw [show (0x1011058#64 : BitVec 64) + 8#64 = 0x1011060#64 by decide, kS b _ 4 ns_lock8,
        lz b _ 4 (fun i hi => by
          have := inRange_add 0x1011058#64 12 (8 + i) (by decide) (by omega)
          rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)]
  · rintro a ⟨x, hx, ha⟩
    simp only [pthShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact Or.inr (Or.inr (Or.inl ha))
  intro T hmT hpcT hrT hpost hmf hpk hos htp
  have npo : ∀ a, ¬ InRange 0x101105c#64 4 a → ¬ PlainOut (pthShape 1 [(p.arg.a0 + 4#64, 4)] p) a := by
    rintro a hn ⟨x, hx, ha⟩
    simp only [pthShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact hn ha
  have kTU : ∀ b a, InImage a → ¬ InRange 0x101105c#64 4 a → ¬ InRange 0x1011030#64 8 a →
      (T b).mem.read8 a = (U b).mem.read8 a := fun b a hi hn hg => by
    rw [hmf b a (npo a hn) (fun hs => B.stk_img (B.below_sub hs) hi)]
    exact kU b a hg
  have img : ∀ (x : BitVec 64) (n : Nat), x.toNat + n ≤ 0x1012000 → 0x1000000 ≤ x.toNat →
      ∀ i, i < n → InImage (x + BitVec.ofNat 64 i) := by
    intro x n h1 h2 i hi
    unfold InImage InRange
    rw [toNat_add_of x i (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  refine segE hH B hmT hpcT (fun b => ?_) (fun b => ?_) (fun b => ?_) hI (fun b a hes hns => ?_)
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) h
  · rw [hrT b 22#5 (by decide) (by decide)]
    simp [rd_write, h22 b]
  · exact ⟨(hfr b).1, (hfr b).2.1, (hfr b).2.2.1, (hfr b).2.2.2.1, fun a ha =>
      ⟨isRw_congr (hpk b a) ((wd b).isRw ((hfr b).2.2.2.2 a ha).1), ((hfr b).2.2.2.2 a ha).2⟩⟩
  · refine hinv_step hH B (s := { U b with
        regs := (((U b).regs.write 8#5 0x1011030#64).write 0#5 0x1011058#64).write 30#5 0x10067d8#64,
        pstate := (U b).pstate, pc := 0x100e308#64, mem := (U b).mem.write64 0x1011030#64 dtor })
      (hpk b) (fun a hs hst' _ => hmf b a (npo a (fun h' => hs (Or.inr (Or.inr (Or.inl h')))))
        (fun h' => hst' (B.below_sub h'))) (hos b) (htp b) ?_
    exact hinv_step hH B (s := U b) (fun a => ⟨(wd b).perm a, (wd b).vm a⟩)
      (fun a hs _ _ => (wd b).rd a (fun h' => hs (Or.inr (Or.inr (Or.inr h'))))) rfl rfl (hinv b)
  · rw [kTU b a (errStatic_facts hes).1 (fun h' => hns (Or.inr (Or.inr (Or.inl h'))))
      (fun h' => hns (Or.inr (Or.inr (Or.inr h'))))]
    exact hst b a hes hns
  · rw [read64_congr (P := fun a => InImage a ∧ ¬ InRange 0x101105c#64 4 a ∧ ¬ InRange 0x1011030#64 8 a)
      (fun a h' => kTU b a h'.1 h'.2.1 h'.2.2) muslTsdAddr (fun i hi =>
        ⟨img _ 8 (by decide) (by decide) i hi, nin_rng _ _ 4 8 (by decide) (by decide) i hi,
          nin_rng _ _ 8 8 (by decide) (by decide) i hi⟩)]
    exact htsd0 b
  · rw [read64_congr (P := fun a => InImage a ∧ ¬ InRange 0x101105c#64 4 a)
      (fun a h' => hmf b a (npo a h'.2) (fun hs => B.stk_img (B.below_sub hs) h'.1)) 0x1011030#64
      (fun i hi => ⟨img _ 8 (by decide) (by decide) i hi, nin_rng _ _ 4 8 (by decide) (by decide) i hi⟩)]
    exact read64_write64_same _ _ _
  · refine read32_eq_of_readLe ?_
    rw [show (0x101105c#64 : BitVec 64) = 0x1011058#64 + 4#64 by decide]
    exact (hpost b).2
  · rw [kTU b _ (by simp only [InImage, InRange, tdTsdUsedAddr, BitVec.toNat_ofNat]; omega)
      (by simp only [InRange, tdTsdUsedAddr, BitVec.toNat_ofNat]; omega)
      (by simp only [InRange, tdTsdUsedAddr, BitVec.toNat_ofNat]; omega)]
    exact hused b

theorem img_rng (x : BitVec 64) (n : Nat) (h1 : x.toNat + n ≤ 0x1012000) (h2 : 0x1000000 ≤ x.toNat) :
    ∀ i, i < n → InImage (x + BitVec.ofNat 64 i) := by
  intro i hi
  unfold InImage InRange
  rw [toNat_add_of x i (by omega)]
  simp only [BitVec.toNat_ofNat]; omega

/-- From `pthread_setspecific`'s return to `mutex_lock`'s return. -/
theorem segC (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (B : Base s₀ S env L lo sp ret sec)
    (hm : Mid S env L lo sp st dtor ret sec U) {tb : BitVec 64} {R bc nc tc : Nat}
    (hpc : ∀ b, (U b).pc = 0x1006804#64) (h0 : ∀ b, ((U b).regs.read 0#5).setWidth 32 = 0#32)
    (h22 : ∀ b, (U b).regs.read 22#5 = tb)
    (hfr : ∀ b, FreshBlock env.others L (U b).mem tb 40)
    (hinv : ∀ b, HInv env (L ++ [(tb, 40)]) R (bc - mallocPhysCost 40) (nc - mapCountCost 40)
      (tc - mapByteCost 40) (U b))
    (hI : ∀ b, Init (S b).mem)
    (hst : ∀ b a, ErrStatic a → ¬ SetW a → (U b).mem.read8 a = (S b).mem.read8 a)
    (htsd0 : ∀ b, (U b).mem.read64 muslTsdAddr = tb)
    (hlk : ∀ b, (U b).mem.read32 0x101105c#64 = 0#32)
    (hused : ∀ b, (U b).mem.read8 tdTsdUsedAddr = (S b).mem.read8 tdTsdUsedAddr ||| 1#8)
    (h : ∀ T, Done S env L lo sp st dtor ret sec HInv R bc nc tc T tb → Reach k s₀ T Q) :
    Reach k s₀ U Q := by
  -- cbz w0 (taken)
  refine stepA 0x1006804#64 22532 (.cbz .W32 false (.gpr 0#5) 0xffffffffffffffac#64)
    (fun _ s => { s with pc := 0x10067b0#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good hpc
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h0 b,
      CpuState.setPC, hpc b]
  refine stepA 0x10067b0#64 22448 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10067b4#64 22452 (.adr false (.gpr 0#5) 0xa8a4#64)
    (fun _ s => { s with regs := s.regs.write 0#5 0x1011058#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10067b8#64 22456 (.bl 0x755c#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x10067bc#64, pc := 0x100dd14#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good
    (fun _ => rfl) (nr B (by decide)) (fun b => rfl) ?_
  have hmid := mid_upd B hm
    (fun b => ((U b).regs.write 0#5 0x1011058#64).write 30#5 0x10067bc#64)
    (fun b => (U b).pstate) 0x100dd14#64 (fun b => (U b).mem)
    (fun _ => False) (fun a h' => h'.elim) (fun b => Wrote.refl _ _) (fun a h' => h'.elim)
    (fun b i h1 h2 h3 h4 => by
      simp only [rd_write]
      rw [if_neg (by intro e; subst e; simp at h2), if_neg (by intro e; subst e; simp at h1)])
    (lw (lw hm.low.1 _ _) _ _)
  let p : PlainArgs PthArgs := ⟨sig sec lo sp, lo, ⟨0x1011058#64, 0#64, tpAddr, 0#64⟩⟩
  have lz : ∀ b (x : BitVec 64) (n : Nat), (∀ i, i < n → InRange 0x1011058#64 12 (x + BitVec.ofNat 64 i)) →
      readLe (S b).mem x n = 0 := fun b x n hx => readLe_zero n x (fun i hi => (hI b).lock _ (hx i hi))
  refine pcall hP.mutexLock B hmid p (sub_refl _) rfl (fun _ => rfl) 0x10067bc#64 site_lock
    (by decide) (fun b => by simp [rd_write])
    (fun b => ⟨plainPre_pth B hmid p rfl 1 _ (Or.inl rfl) (fun b => by simp [rd_write]; rfl)
      (fun h => absurd h (by decide)) (reg0_only (sig_0 B)) (sig_30 B) ?_ b, ?_⟩) hmid.low ?_ ?_
  · intro x hx
    simp only [pthShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨show (4 : Nat) < 2 ^ 64 by decide,
      show (0x1011058#64 + 4#64 : BitVec 64).toNat + 4 ≤ 2 ^ 64 by decide,
      es_froz_of _ _ (fun j h1 h2 => by
      simp only [p, BitVec.reduceAdd, BitVec.toNat_ofNat] at h1 h2; omega)⟩
  · refine ⟨show (0x1011058#64 : BitVec 64).toNat % 4 = 0 by decide,
      pubIn_static B hmid p (sub_refl _) rfl _
      (show (0x1011058#64 : BitVec 64).toNat + 40 ≤ 2 ^ 64 by decide)
      (es_of _ _ (show (0x1011058#64 : BitVec 64).toNat + 40 < 2 ^ 64 by decide) (fun j h1 h2 => by
        simp only [p, BitVec.toNat_ofNat] at h1 h2; omega)) b, ?_, ?_⟩
    · show readLe (U b).mem 0x1011058#64 4 % 16 = 0
      rw [readLe_congr (P := fun a => ErrStatic a ∧ ¬ SetW a) (fun a h' => hst b a h'.1 h'.2) 4 _
        ns_lock0, lz b _ 4 (fun i hi => inRange_add _ 12 i (by decide) (by omega))]
    · show readLe (U b).mem (0x1011058#64 + 4#64) 4 = 0
      rw [show (0x1011058#64 : BitVec 64) + 4#64 = 0x101105c#64 by decide, readLe4_of (hlk b)]; rfl
  · rintro a ⟨x, hx, ha⟩
    simp only [pthShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact Or.inr (Or.inr (Or.inl ha))
  intro T hmT hpcT hrT hpost hmf hpk hos htp
  have npo : ∀ a, ¬ InRange 0x101105c#64 4 a → ¬ PlainOut (pthShape 1 [(p.arg.a0 + 4#64, 4)] p) a := by
    rintro a hn ⟨x, hx, ha⟩
    simp only [pthShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact hn ha
  have kTU : ∀ b a, InImage a → ¬ InRange 0x101105c#64 4 a →
      (T b).mem.read8 a = (U b).mem.read8 a := fun b a hi hn =>
    hmf b a (npo a hn) (fun hs => B.stk_img (B.below_sub hs) hi)
  refine segD hP hH B hmT hpcT (fun b => (hpost b).1) (fun b => ?_) (fun b => ?_) (fun b => ?_) hI
    (fun b a hes hns => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) h
  · rw [hrT b 22#5 (by decide) (by decide)]
    simp [rd_write, h22 b]
  · exact ⟨(hfr b).1, (hfr b).2.1, (hfr b).2.2.1, (hfr b).2.2.2.1, fun a ha =>
      ⟨isRw_congr (hpk b a) ((hfr b).2.2.2.2 a ha).1, ((hfr b).2.2.2.2 a ha).2⟩⟩
  · exact hinv_step hH B (hpk b) (fun a hs hst' _ => hmf b a
      (npo a (fun h' => hs (Or.inr (Or.inr (Or.inl h'))))) (fun h' => hst' (B.below_sub h')))
      (hos b) (htp b) (hinv_step hH B (s := U b) (fun a => ⟨rfl, rfl⟩) (fun a _ _ _ => rfl) rfl rfl
        (hinv b))
  · rw [kTU b a (errStatic_facts hes).1 (fun h' => hns (Or.inr (Or.inr (Or.inl h'))))]
    exact hst b a hes hns
  · rw [read64_congr (P := fun a => InImage a ∧ ¬ InRange 0x101105c#64 4 a)
      (fun a h' => kTU b a h'.1 h'.2) muslTsdAddr (fun i hi =>
        ⟨img_rng _ 8 (by decide) (by decide) i hi, nin_rng _ _ 4 8 (by decide) (by decide) i hi⟩)]
    exact htsd0 b
  · refine read32_eq_of_readLe ?_
    rw [show (0x101105c#64 : BitVec 64) = 0x1011058#64 + 4#64 by decide]
    exact (hpost b).2
  · rw [kTU b _ (by simp only [InImage, InRange, tdTsdUsedAddr, BitVec.toNat_ofNat]; omega)
      (by simp only [InRange, tdTsdUsedAddr, BitVec.toNat_ofNat]; omega)]
    exact hused b

theorem tw0 : tsdWord muslTsdAddr 0#64 = muslTsdAddr := by decide
theorem tu0 : tsdUsedAddr tpAddr = tdTsdUsedAddr := by decide
theorem tp0 : tsdPtrAddr tpAddr = tdTsdAddr := by decide

/-- From `calloc`'s return to `pthread_setspecific`'s return. -/
theorem segB (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (B : Base s₀ S env L lo sp ret sec)
    (hm : Mid S env L lo sp st dtor ret sec U) {tb : BitVec 64} {R bc nc tc : Nat}
    (hpc : ∀ b, (U b).pc = 0x10067f0#64) (h0 : ∀ b, (U b).regs.read 0#5 = tb)
    (h23 : ∀ b, (U b).regs.read 23#5 = 0x1011000#64)
    (hfr : ∀ b, FreshBlock env.others L (U b).mem tb 40)
    (hinv : ∀ b, HInv env (L ++ [(tb, 40)]) R (bc - mallocPhysCost 40) (nc - mapCountCost 40)
      (tc - mapByteCost 40) (U b))
    (hI : ∀ b, Init (S b).mem)
    (hst : ∀ b a, ErrStatic a → (U b).mem.read8 a = (S b).mem.read8 a)
    (h : ∀ T, Done S env L lo sp st dtor ret sec HInv R bc nc tc T tb → Reach k s₀ T Q) :
    Reach k s₀ U Q := by
  have tbne : tb ≠ 0#64 := (hfr false).1
  -- cbz x0 (not taken)
  refine stepA 0x10067f0#64 22512 (.cbz .W64 false (.gpr 0#5) 0x20#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good hpc
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, h0 b, beq_false_of_ne tbne,
      CpuState.advancePC]
  simp only [hpc]
  dsimp only [BitVec.reduceAdd]
  -- mov x22, x0
  refine stepA 0x10067f4#64 22516 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 22#5 tb, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      h0 b]
  dsimp only [BitVec.reduceAdd]
  -- ldr w0, [x23, #0x28]
  refine stepLdr 0x10067f8#64 22520 .W32 .W32 0#5 (.Offset (.gpr 23#5) 0x28#64) 0x1011028#64
    (fun _ => 0#64) rfl rfl (by decide) (by decide) rfl hm.good (fun _ => rfl) (nr B (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b i hi => errStatic_rw (B.envOk hm.ek b) (ns_key i hi).1)
    (fun b => ?_) ?_
  · simp [evalAddrMode, CpuState.readReg64, rd_write, h23 b]
  · show (((U b).mem.read32 0x1011028#64).setWidth 64 |>.setWidth 32).setWidth 64 = 0#64
    rw [read32_congr (P := ErrStatic) (fun a h' => hst b a h') _ (fun i hi => (ns_key i hi).1),
      (hI b).key]
    rfl
  dsimp only [BitVec.reduceAdd]
  -- mov x1, x22
  refine stepA 0x10067fc#64 22524 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 22#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 1#5 tb, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      rd_write]
  dsimp only [BitVec.reduceAdd]
  -- bl pthread_setspecific
  refine stepA 0x1006800#64 22528 (.bl 0x8118#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1006804#64, pc := 0x100e918#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good
    (fun _ => rfl) (nr B (by decide)) (fun b => rfl) ?_
  have hmid := mid_upd B hm
    (fun b => ((((U b).regs.write 22#5 tb).write 0#5 0#64).write 1#5 tb).write 30#5 0x1006804#64)
    (fun b => (U b).pstate) 0x100e918#64 (fun b => (U b).mem)
    (fun _ => False) (fun a h' => h'.elim) (fun b => Wrote.refl _ _) (fun a h' => h'.elim)
    (fun b i h1 h2 h3 h4 => by
      simp only [rd_write]
      rw [if_neg (by intro e; subst e; simp at h2), if_neg (by intro e; subst e; simp at h1),
        if_neg (by intro e; subst e; simp at h1), if_neg h3])
    (lw (lw (lw (lw hm.low.1 _ _) _ _) _ _) _ _)
  let p : PlainArgs PthArgs := ⟨sig1 sec lo sp, lo, ⟨0#64, tb, tpAddr, muslTsdAddr⟩⟩
  refine pcall hP.setSpecific B hmid p (sub_sig1 _ _ _) rfl (fun _ => rfl) 0x1006804#64 site_set
    (by decide) (fun b => by simp [rd_write])
    (fun b => ⟨plainPre_pth B hmid p rfl 2 _ (Or.inr rfl) (fun b => by simp [rd_write]; rfl)
      (fun _ b => by simp [rd_write]; rfl) (reg01 (sig1_0 B) sig1_1) (sig1_30 B) ?_ b, ?_⟩)
    (low_sig1 hmid.low (by simp [rd_write])) ?_ ?_
  · intro x hx
    simp only [pthShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨show (8 : Nat) < 2 ^ 64 by decide, ?_, ?_⟩
      · show (tsdWord muslTsdAddr 0#64).toNat + 8 ≤ 2 ^ 64
        rw [tw0]; decide
      · show ∀ a, InBuf (tsdWord muslTsdAddr 0#64, 8) a → _
        rw [tw0]
        exact es_froz_of _ _ (fun j h1 h2 => by
          simp only [muslTsdAddr, BitVec.toNat_ofNat] at h1 h2; omega)
    · refine ⟨show (1 : Nat) < 2 ^ 64 by decide, ?_, ?_⟩
      · show (tsdUsedAddr tpAddr).toNat + 1 ≤ 2 ^ 64
        rw [tu0]; decide
      · show ∀ a, InBuf (tsdUsedAddr tpAddr, 1) a → _
        rw [tu0]
        exact es_froz_of _ _ (fun j h1 h2 => by
          simp only [tdTsdUsedAddr, BitVec.toNat_ofNat] at h1 h2; omega)
  · have ep : tsdPtrAddr p.arg.tp = tdTsdAddr := tp0
    have eu : tsdUsedAddr p.arg.tp = tdTsdUsedAddr := tu0
    refine ⟨(B.envOk hmid.ek b).1, show (0#64 : BitVec 64).toNat < 128 by decide, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · show readLe (U b).mem (tsdPtrAddr tpAddr) 8 = muslTsdAddr.toNat
      rw [tp0, readLe_congr (P := ErrStatic) (fun a h' => hst b a h') 8 _ es_tsd]
      exact readLe8_of (hI b).tsd
    · rw [ep]
      exact pubIn_static B hmid p (sub_sig1 _ _ _) rfl (tdTsdAddr, 8) (by decide)
        (es_of _ _ (by decide) (fun j h1 h2 => by
          simp only [tdTsdAddr, BitVec.toNat_ofNat] at h1 h2; omega)) b
    · exact pubBytes_static B hmid (sub_sig1 _ _ _) (muslTsdAddr, 8) (by decide)
        (es_of _ _ (by decide) (fun j h1 h2 => by
          simp only [muslTsdAddr, BitVec.toNat_ofNat] at h1 h2; omega)) b
    · rw [eu]
      exact pubBytes_static B hmid (sub_sig1 _ _ _) (tdTsdUsedAddr, 1) (by decide)
        (es_of _ _ (by decide) (fun j h1 h2 => by
          simp only [tdTsdUsedAddr, BitVec.toNat_ofNat] at h1 h2; omega)) b
    · rw [ep, eu]
      intro a ha
      have h1 : InRange muslTsdAddr 8 a := ha
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have h2 : InRange tdTsdAddr 8 a := h'
        simp only [InRange, muslTsdAddr, tdTsdAddr, BitVec.toNat_ofNat] at h1 h2; omega
      · have h2 : InRange tdTsdUsedAddr 1 a := h'
        simp only [InRange, muslTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at h1 h2; omega
    · rw [ep, eu]
      intro a ha h'
      have h1 : InRange tdTsdUsedAddr 1 a := ha
      have h2 : InRange tdTsdAddr 8 a := h'
      simp only [InRange, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at h1 h2; omega
  · rintro a ⟨x, hx, ha⟩
    simp only [pthShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl (show InRange muslTsdAddr 8 a from ha)
    · have eu : tsdUsedAddr p.arg.tp = tdTsdUsedAddr := tu0
      rw [eu] at ha
      exact Or.inr (Or.inl ha)
  intro T hmT hpcT hrT hpost hmf hpk hos htp
  have eu : tsdUsedAddr p.arg.tp = tdTsdUsedAddr := tu0
  have npo : ∀ a, ¬ InRange muslTsdAddr 8 a → ¬ InRange tdTsdUsedAddr 1 a →
      ¬ PlainOut (pthShape 2 [(tsdWord p.arg.tsd p.arg.a0, 8), (tsdUsedAddr p.arg.tp, 1)] p) a := by
    rintro a h1 h2 ⟨x, hx, ha⟩
    simp only [pthShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h1 ha
    · rw [eu] at ha; exact h2 ha
  have kTU : ∀ b a, InImage a → ¬ InRange muslTsdAddr 8 a → ¬ InRange tdTsdUsedAddr 1 a →
      (T b).mem.read8 a = (U b).mem.read8 a := fun b a hi h1 h2 =>
    hmf b a (npo a h1 h2) (fun hs => B.stk_img (B.below_sub hs) hi)
  have m0 : ∀ b, readLe (U b).mem muslTsdAddr 8 = 0 := fun b => by
    rw [readLe_congr (P := ErrStatic) (fun a h' => hst b a h') 8 _ es_musl]
    exact readLe8_of (hI b).tsd0
  have tbn : tb.toNat ≠ 0 := fun e => tbne (BitVec.eq_of_toNat_eq e)
  refine segC hP hH B hmT hpcT (fun b => (hpost b).1) (fun b => ?_) (fun b => ?_) (fun b => ?_) hI
    (fun b a hes hns => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) h
  · rw [hrT b 22#5 (by decide) (by decide)]
    simp [rd_write]
  · exact ⟨(hfr b).1, (hfr b).2.1, (hfr b).2.2.1, (hfr b).2.2.2.1, fun a ha =>
      ⟨isRw_congr (hpk b a) ((hfr b).2.2.2.2 a ha).1, ((hfr b).2.2.2.2 a ha).2⟩⟩
  · exact hinv_step hH B (hpk b) (fun a hs hst' _ => hmf b a
      (npo a (fun h' => hs (Or.inl h')) (fun h' => hs (Or.inr (Or.inl h'))))
      (fun h' => hst' (B.below_sub h')))
      (hos b) (htp b) (hinv_step hH B (s := U b) (fun a => ⟨rfl, rfl⟩) (fun a _ _ _ => rfl) rfl rfl
        (hinv b))
  · rw [kTU b a (errStatic_facts hes).1 (fun h' => hns (Or.inl h'))
      (fun h' => hns (Or.inr (Or.inl h')))]
    exact hst b a hes
  · exact read64_eq_of_readLe (hpost b).2.1
  · rw [read32_congr (P := fun a => InImage a ∧ ¬ InRange muslTsdAddr 8 a ∧ ¬ InRange tdTsdUsedAddr 1 a)
      (fun a h' => kTU b a h'.1 h'.2.1 h'.2.2) 0x101105c#64 (fun i hi =>
        ⟨img_rng _ 4 (by decide) (by decide) i hi, nin_rng _ _ 8 4 (by decide) (by decide) i hi,
          nin_rng _ _ 1 4 (by decide) (by decide) i hi⟩)]
    refine read32_eq_of_readLe ?_
    rw [readLe_congr (P := ErrStatic) (fun a h' => hst b a h') 4 _ es_lockw]
    exact readLe_zero 4 _ (fun i hi => (hI b).lock _ (by
      have := inRange_add 0x1011058#64 12 (4 + i) (by decide) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this))
  · have e := (hpost b).2.2
    rw [eu] at e
    have e2 : ¬ readLe (U b).mem (tsdWord muslTsdAddr 0#64) 8 = tb.toNat := by
      rw [tw0, m0 b]; exact fun h' => tbn h'.symm
    rw [if_neg e2] at e
    rw [e, hst b _ (Or.inr (Or.inr (Or.inr ⟨Nat.le_refl _, by
      simp only [tdTsdUsedAddr, BitVec.toNat_ofNat]; omega⟩)))]

/-- From `tss_get`'s return to `calloc`'s return. -/
theorem segA2 (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (B : Base s₀ S env L lo sp ret sec)
    (hm : Mid S env L lo sp st dtor ret sec U) {R bc nc tc : Nat}
    (hpc : ∀ b, (U b).pc = 0x10067a8#64) (h0 : ∀ b, (U b).regs.read 0#5 = 0#64)
    (h23 : ∀ b, (U b).regs.read 23#5 = 0x1011000#64)
    (hinv : ∀ b, HInv env L R bc nc tc (U b)) (hR : 40 ≤ R) (hb : mallocPhysCost 40 ≤ bc)
    (hn : mapCountCost 40 ≤ nc) (ht : mapByteCost 40 ≤ tc)
    (hI : ∀ b, Init (S b).mem)
    (hst : ∀ b a, ErrStatic a → (U b).mem.read8 a = (S b).mem.read8 a)
    (h : ∀ T tb, Done S env L lo sp st dtor ret sec HInv R bc nc tc T tb → Reach k s₀ T Q) :
    Reach k s₀ U Q := by
  -- mov x22, x0
  refine stepA 0x10067a8#64 22440 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 22#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good hpc
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      h0 b]
  simp only [hpc]
  dsimp only [BitVec.reduceAdd]
  -- cbz x0 (taken)
  refine stepA 0x10067ac#64 22444 (.cbz .W64 false (.gpr 0#5) 0x38#64)
    (fun _ s => { s with pc := 0x10067e4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, rd_write, h0 b, CpuState.setPC]
  -- mov w0, #1; mov w1, #40
  refine stepA 0x10067e4#64 22500 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun _ s => { s with regs := s.regs.write 0#5 1#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x10067e8#64 22504 (.moveWide .W32 .MOVZ (.gpr 1#5) 0x28#16 0)
    (fun _ s => { s with regs := s.regs.write 1#5 40#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  -- bl calloc
  refine stepA 0x10067ec#64 22508 (.bl 0x4a4c#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x10067f0#64, pc := 0x100b238#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good
    (fun _ => rfl) (nr B (by decide)) (fun b => rfl) ?_
  have hmid := mid_upd B hm
    (fun b => ((((U b).regs.write 22#5 0#64).write 0#5 1#64).write 1#5 40#64).write 30#5 0x10067f0#64)
    (fun b => (U b).pstate) 0x100b238#64 (fun b => (U b).mem)
    (fun _ => False) (fun a h' => h'.elim) (fun b => Wrote.refl _ _) (fun a h' => h'.elim)
    (fun b i h1 h2 h3 h4 => by
      simp only [rd_write]
      rw [if_neg (by intro e; subst e; simp at h2), if_neg (by intro e; subst e; simp at h1),
        if_neg (by intro e; subst e; simp at h1), if_neg h3])
    (lw (lw (lw (lw hm.low.1 _ _) _ _) _ _) _ _)
  refine ccall hH B hmid (fun _ => rfl) (fun b => by simp [rd_write]) (fun b => by simp [rd_write])
    (fun b => by simp [rd_write])
    (fun b => hinv_step hH B (s := U b) (fun a => ⟨rfl, rfl⟩) (fun a _ _ _ => rfl) rfl rfl (hinv b))
    hR hb hn ht (fun T tb hmT hpcT h0T hrT hfrT hinvT hstT => ?_)
  refine segB hP hH B hmT hpcT h0T (fun b => ?_) hfrT hinvT hI (fun b a ha => ?_) (fun T' => h T' tb)
  · rw [hrT b 23#5 (by decide) (by decide)]
    simp [rd_write, h23 b]
  · rw [hstT b a ha]; exact hst b a ha

/-- From `pthread_once`'s return to `tss_get`'s return. -/
theorem segA1 (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (B : Base s₀ S env L lo sp ret sec)
    (hm : Mid S env L lo sp st dtor ret sec U) {R bc nc tc : Nat}
    (hpc : ∀ b, (U b).pc = 0x100678c#64) (h0 : ∀ b, ((U b).regs.read 0#5).setWidth 32 = 0#32)
    (hinv : ∀ b, HInv env L R bc nc tc (U b)) (hR : 40 ≤ R) (hb : mallocPhysCost 40 ≤ bc)
    (hn : mapCountCost 40 ≤ nc) (ht : mapByteCost 40 ≤ tc)
    (hI : ∀ b, Init (S b).mem)
    (hst : ∀ b a, ErrStatic a → (U b).mem.read8 a = (S b).mem.read8 a)
    (h : ∀ T tb, Done S env L lo sp st dtor ret sec HInv R bc nc tc T tb → Reach k s₀ T Q) :
    Reach k s₀ U Q := by
  -- cbnz w0 (not taken)
  refine stepA 0x100678c#64 22412 (.cbz .W32 true (.gpr 0#5) 0xa4#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good hpc
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h0 b,
      CpuState.advancePC]
  simp only [hpc]
  dsimp only [BitVec.reduceAdd]
  -- adrp x8; ldr w8, [x8, #0x24]
  refine stepA 0x1006790#64 22416 (.adr true (.gpr 8#5) 0xb000#64)
    (fun _ s => { s with regs := s.regs.write 8#5 0x1011000#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · exact exec_adrp _ 8#5 _ 0x1006790#64 _ rfl rfl (by decide)
  dsimp only [BitVec.reduceAdd]
  refine stepLdr 0x1006794#64 22420 .W32 .W32 8#5 (.Offset (.gpr 8#5) 0x24#64) 0x1011024#64
    (fun _ => 1#64) rfl rfl (by decide) (by decide) rfl hm.good (fun _ => rfl) (nr B (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b i hi => errStatic_rw (B.envOk hm.ek b) (ns_created i hi).1)
    (fun b => ?_) ?_
  · simp [evalAddrMode, CpuState.readReg64, rd_write]
  · show (((U b).mem.read32 0x1011024#64).setWidth 64 |>.setWidth 32).setWidth 64 = 1#64
    rw [read32_congr (P := ErrStatic) (fun a h' => hst b a h') _ (fun i hi => (ns_created i hi).1),
      (hI b).created]
    rfl
  dsimp only [BitVec.reduceAdd]
  -- cbz w8 (not taken)
  refine stepA 0x1006798#64 22424 (.cbz .W32 false (.gpr 8#5) 0x78#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, rd_write,
      CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  -- adrp x23; ldr w0, [x23, #0x28]
  refine stepA 0x100679c#64 22428 (.adr true (.gpr 23#5) 0xb000#64)
    (fun _ s => { s with regs := s.regs.write 23#5 0x1011000#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · exact exec_adrp _ 23#5 _ 0x100679c#64 _ rfl rfl (by decide)
  dsimp only [BitVec.reduceAdd]
  refine stepLdr 0x10067a0#64 22432 .W32 .W32 0#5 (.Offset (.gpr 23#5) 0x28#64) 0x1011028#64
    (fun _ => 0#64) rfl rfl (by decide) (by decide) rfl hm.good (fun _ => rfl) (nr B (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b i hi => errStatic_rw (B.envOk hm.ek b) (ns_key i hi).1)
    (fun b => ?_) ?_
  · simp [evalAddrMode, CpuState.readReg64, rd_write]
  · show (((U b).mem.read32 0x1011028#64).setWidth 64 |>.setWidth 32).setWidth 64 = 0#64
    rw [read32_congr (P := ErrStatic) (fun a h' => hst b a h') _ (fun i hi => (ns_key i hi).1),
      (hI b).key]
    rfl
  dsimp only [BitVec.reduceAdd]
  -- bl tss_get
  refine stepA 0x10067a4#64 22436 (.bl 0x74a4#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x10067a8#64, pc := 0x100dc48#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good
    (fun _ => rfl) (nr B (by decide)) (fun b => rfl) ?_
  have hmid := mid_upd B hm
    (fun b => (((((U b).regs.write 8#5 0x1011000#64).write 8#5 1#64).write 23#5 0x1011000#64).write
      0#5 0#64).write 30#5 0x10067a8#64)
    (fun b => (U b).pstate) 0x100dc48#64 (fun b => (U b).mem)
    (fun _ => False) (fun a h' => h'.elim) (fun b => Wrote.refl _ _) (fun a h' => h'.elim)
    (fun b i h1 h2 h3 h4 => by
      simp only [rd_write]
      rw [if_neg (by intro e; subst e; simp at h2), if_neg (by intro e; subst e; simp at h1),
        if_neg h4, if_neg (by intro e; subst e; simp at h1),
        if_neg (by intro e; subst e; simp at h1)])
    (lw (lw (lw (lw (lw hm.low.1 _ _) _ _) _ _) _ _) _ _)
  let p : PlainArgs PthArgs := ⟨sig sec lo sp, lo, ⟨0#64, 0#64, tpAddr, 0#64⟩⟩
  have rdT : ∀ b, readLe (U b).mem (tsdPtrAddr p.arg.tp) 8 = muslTsdAddr.toNat := fun b => by
    show readLe (U b).mem (tsdPtrAddr tpAddr) 8 = muslTsdAddr.toNat
    rw [tp0, readLe_congr (P := ErrStatic) (fun a h' => hst b a h') 8 _ es_tsd]
    exact readLe8_of (hI b).tsd
  have eA : ∀ b, BitVec.ofNat 64 (readLe (U b).mem (tsdPtrAddr p.arg.tp) 8) +
      BitVec.ofNat 64 (8 * p.arg.a0.toNat) = muslTsdAddr := fun b => by
    rw [rdT b]
    exact (show BitVec.ofNat 64 muslTsdAddr.toNat + BitVec.ofNat 64 (8 * (0#64 : BitVec 64).toNat)
      = muslTsdAddr by decide)
  have npo : ∀ a, ¬ PlainOut (pthShape 1 [] p) a := by
    rintro a ⟨x, hx, _⟩
    simp [pthShape] at hx
  refine pcall hP.getSpecific B hmid p (sub_refl _) rfl (fun _ => rfl) 0x10067a8#64 site_get
    (by decide) (fun b => by simp [rd_write])
    (fun b => ⟨plainPre_pth B hmid p rfl 1 _ (Or.inl rfl) (fun b => by simp [rd_write]; rfl)
      (fun e => absurd e (by decide)) (reg0_only (sig_0 B)) (sig_30 B)
      (fun x hx => by simp at hx) b, ?_⟩)
    hmid.low (fun a h' => (npo a h').elim) ?_
  · have ep : tsdPtrAddr p.arg.tp = tdTsdAddr := tp0
    refine ⟨(B.envOk hmid.ek b).1, show (0#64 : BitVec 64).toNat < 128 by decide, ?_, ?_⟩
    · rw [ep]
      exact pubIn_static B hmid p (sub_refl _) rfl (tdTsdAddr, 8) (by decide)
        (es_of _ _ (by decide) (fun j h1 h2 => by
          simp only [tdTsdAddr, BitVec.toNat_ofNat] at h1 h2; omega)) b
    · show PubIn p (U b) _
      rw [eA b]
      exact pubIn_static B hmid p (sub_refl _) rfl (muslTsdAddr, 8) (by decide)
        (es_of _ _ (by decide) (fun j h1 h2 => by
          simp only [muslTsdAddr, BitVec.toNat_ofNat] at h1 h2; omega)) b
  intro T hmT hpcT hrT hpost hmf hpk hos htp
  have kT : ∀ b a, ErrStatic a → (T b).mem.read8 a = (U b).mem.read8 a := fun b a hes =>
    hmf b a (npo a) (fun hs => B.stk_img (B.below_sub hs) (errStatic_facts hes).1)
  refine segA2 hP hH B hmT hpcT (fun b => ?_) (fun b => ?_) (fun b => ?_) hR hb hn ht hI
    (fun b a hes => (kT b a hes).trans (hst b a hes)) h
  · have e := hpost b
    show (T b).regs.read 0#5 = 0#64
    have e' : ((T b).regs.read 0#5).toNat = 0 := by
      refine e.trans ?_
      show readLe (U b).mem (BitVec.ofNat 64 (readLe (U b).mem (tsdPtrAddr p.arg.tp) 8) +
        BitVec.ofNat 64 (8 * p.arg.a0.toNat)) 8 = 0
      rw [eA b, readLe_congr (P := ErrStatic) (fun a h' => hst b a h') 8 _ es_musl]
      exact readLe8_of (hI b).tsd0
    exact BitVec.eq_of_toNat_eq e'
  · rw [hrT b 23#5 (by decide) (by decide)]
    simp [rd_write]
  · exact hinv_step hH B (hpk b) (fun a _ hs' _ => hmf b a (npo a) (fun h' => hs' (B.below_sub h')))
      (hos b) (htp b) (hinv_step hH B (s := U b) (fun a => ⟨rfl, rfl⟩) (fun a _ _ _ => rfl) rfl rfl
        (hinv b))

/-- The invariant right after the prologue. -/
theorem mid_pro (B : Base s₀ S env L lo sp ret sec) (R : Bool → RegFile) (pc : BitVec 64)
    (h19 : ∀ b, (R b).read 19#5 = st) (h20 : ∀ b, (R b).read 20#5 = dtor)
    (h21 : ∀ b, (R b).read 21#5 = 0#64)
    (h24 : ∀ b (i : BitVec 5), 24 ≤ i.toNat → i.toNat ≤ 28 → (R b).read i = (S b).regs.read i)
    (h29 : ∀ b, (R b).read 29#5 = sp - 64#64)
    (hRl : ∀ i, ¬ (sig sec lo sp).regs i → (R false).read i = (R true).read i) :
    Mid S env L lo sp st dtor ret sec
      (fun b => { S b with regs := R b, sp := sp - 64#64, pc := pc, mem := frameOf (S b) sp ret }) := by
  have hF : (sp - 64#64).toNat + 64 < 2 ^ 64 := by rw [B.sp64]; have := B.sp48; omega
  have w : ∀ b, Wrote (InRange (sp - 64#64) 64) (S b).mem (frameOf (S b) sp ret) := fun b =>
    proM_wrote _ _ _ _ _ _ _ hF (fun i hi => (B.stk b _ (B.frame_stk (inRange_add _ 64 i hF hi))).1)
  have img : ∀ b,
      ImageLoaded ({ S b with regs := R b, sp := sp - 64#64, pc := pc, mem := frameOf (S b) sp ret }) := fun b =>
    imageLoaded_of (B.img b) (w b) (fun x hx hg => B.stk_img (B.frame_stk hx) (got_image hg))
      (fun x hx => (B.stk b x (B.frame_stk hx)).1)
  obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := B.low
  refine ⟨fun b => ⟨code_of_loaded (img b), B.run b, B.dit b⟩, img,
    fun b => envKept_of_wrote (w b) (fun a ha => B.stk_img (B.frame_stk ha)) rfl,
    fun b a ha => ⟨(w b).perm a, (w b).vm a, (w b).rd a
      (fun h' => ha (Or.inr (Or.inr (Or.inl (B.frame_stk h')))))⟩,
    fun b a _ => ⟨(w b).perm a, (w b).vm a⟩, ⟨hRl, fun i hi => lvl i (fun h' => hi (Or.inl h')),
      fun i hi => absurd trivial hi, fun h' => absurd trivial h', fun a => ?_, fun a => ?_,
      fun a ha => ?_, rfl, rfl, ltp, lfpsr, ldit, lexcl, lst, los⟩,
    fun b => rfl, fun b i _ _ => rfl, fun b => osKept_of_eq rfl, fun b a _ => rfl, h19, h20, h21,
    h24, h29⟩
  · show (frameOf (S false) sp ret).perm a = (frameOf (S true) sp ret).perm a
    rw [(w false).perm, (w true).perm]; exact lperm a
  · show (frameOf (S false) sp ret).vmMeta a = (frameOf (S true) sp ret).vmMeta a
    rw [(w false).vm, (w true).vm]; exact lvm a
  · show (frameOf (S false) sp ret).read8 a = (frameOf (S true) sp ret).read8 a
    have hn : ¬ InRange (sp - 64#64) 64 a := fun h' => ha (Or.inr (B.frame_stk h'))
    rw [(w false).rd a hn, (w true).rd a hn]
    exact lmem a (fun h' => ha (Or.inl h'))

set_option maxHeartbeats 2000000 in
/-- The prologue and `pthread_once`. -/
theorem segP (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (B : Base s₀ S env L lo sp ret sec) {R bc nc tc : Nat}
    (hpc : ∀ b, (S b).pc = 0x1006758#64) (h0 : ∀ b, (S b).regs.read 0#5 = 0#64)
    (h1 : ∀ b, (S b).regs.read 1#5 = st) (h2 : ∀ b, (S b).regs.read 2#5 = dtor)
    (hinv : ∀ b, HInv env L R bc nc tc (S b)) (hR : 40 ≤ R) (hb : mallocPhysCost 40 ≤ bc)
    (hn : mapCountCost 40 ≤ nc) (ht : mapByteCost 40 ≤ tc)
    (hI : ∀ b, Init (S b).mem)
    (h : ∀ T tb, Done S env L lo sp st dtor ret sec HInv R bc nc tc T tb → Reach k s₀ T Q) :
    Reach k s₀ S Q := by
  have hg : Good S := fun b => ⟨code_of_loaded (B.img b), B.run b, B.dit b⟩
  have al : ∀ c : BitVec 64, c.toNat % 16 = 0 → ((sp + c) &&& 0xf#64 == 0#64) = true := by
    intro c hc
    have := B.al
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_add]
    rw [show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_ofNat]
    omega
  have hF : (sp - 64#64).toNat + 64 < 2 ^ 64 := by rw [B.sp64]; have := B.sp48; omega
  have e64 : sp + 0xffffffffffffffc0#64 = sp - 64#64 := by bv_omega
  have e56 : sp + 0xffffffffffffffc0#64 + 8#64 = sp - 64#64 + 8#64 := by bv_omega
  have sF : ∀ (o : Nat) (c : BitVec 64), c = sp - 64#64 + BitVec.ofNat 64 o → o + 8 ≤ 64 →
      ∀ b, RwN (S b).mem c 8 := by
    intro o c e ho b i hi
    subst e
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (B.stk b _ (B.frame_stk (inRange_add _ 64 _ hF (by omega)))).1
  -- stp x29, x30, [sp, #-64]!
  refine stepStpPre 0x1006758#64 22360 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffc0#64 sp
    (fun b => (S b).regs.read 29#5) (fun _ => ret) rfl rfl (by decide) (by decide) hg hpc
    (nr B (by decide)) B.spEq (fun b => ?_) (fun b => by rw [e64]; exact sF 0 _ (by bv_omega) (by omega) b)
    (fun b => by rw [e56]; exact sF 8 _ rfl (by omega) b) (fun b => rfl) B.x30 ?_ (by bv_omega)
  · show ((S b).sp &&& 0xf#64 == 0#64) = true
    rw [B.spEq b]
    simpa using al 0#64 rfl
  simp only [e64, e56]
  dsimp only [BitVec.reduceAdd]
  have hg1 := good_mem hg (fun b => { S b with
      mem := ((S b).mem.write64 (sp - 64#64) ((S b).regs.read 29#5)).write64 (sp - 64#64 + 8#64) ret,
      sp := sp - 64#64, pc := 0x100675c#64 })
    (fun b => code_write64 _ (code_write64 _ (hg b).1 (sF 0 _ (by bv_omega) (by omega) b))
      (rwN_write64 _ _ (sF 8 _ rfl (by omega) b))) (fun _ => rfl) (fun _ => rfl)
  -- stp x22, x21, [sp, #0x20]
  refine stepStp 0x100675c#64 22364 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x20#64) (sp - 64#64 + 0x20#64)
    (fun b => (S b).regs.read 22#5) (fun b => (S b).regs.read 21#5) rfl rfl (by decide) (by decide)
    hg1 (fun _ => rfl) (nr B (by decide)) (fun b => ?_) (fun b => rfl)
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (sF 32 _ rfl (by omega) b)))
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (sF 40 _ (by bv_omega) (by omega) b)))
    (fun b => rfl) (fun b => rfl) ?_
  · show ((sp - 64#64) &&& 0xf#64 == 0#64) = true
    rw [← e64]
    exact al _ rfl
  dsimp only [BitVec.reduceAdd]
  have hg2 := good_mem hg1 (fun b => { S b with
      mem := ((((S b).mem.write64 (sp - 64#64) ((S b).regs.read 29#5)).write64 (sp - 64#64 + 8#64)
        ret).write64 (sp - 64#64 + 0x20#64) ((S b).regs.read 22#5)).write64
        (sp - 64#64 + 0x20#64 + 8#64) ((S b).regs.read 21#5),
      sp := sp - 64#64, pc := 0x1006760#64 })
    (fun b => code_write64 _ (code_write64 _ (hg1 b).1
      (rwN_write64 _ _ (rwN_write64 _ _ (sF 32 _ rfl (by omega) b))))
      (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (sF 40 _ (by bv_omega) (by omega) b)))))
    (fun _ => rfl) (fun _ => rfl)
  -- mov w21, w0
  refine stepA 0x1006760#64 22368 (.logicalShift .W32 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 21#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32, h0 b]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1006764#64 22372 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1006768#64 22376 (.adr false (.gpr 0#5) 0xa8b8#64)
    (fun _ s => { s with regs := s.regs.write 0#5 (s.pc + 0xa8b8#64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- stp x20, x19, [sp, #0x30]
  refine stepStp 0x100676c#64 22380 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x30#64) (sp - 64#64 + 0x30#64)
    (fun b => (S b).regs.read 20#5) (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide)
    hg2 (fun _ => rfl) (nr B (by decide)) (fun b => ?_) (fun b => rfl)
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _
      (sF 48 _ rfl (by omega) b)))))
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _
      (sF 56 _ (by bv_omega) (by omega) b)))))
    (fun b => by simp [CpuState.readReg64, rd_write]) (fun b => by simp [CpuState.readReg64, rd_write]) ?_
  · show ((sp - 64#64) &&& 0xf#64 == 0#64) = true
    rw [← e64]
    exact al _ rfl
  dsimp only [BitVec.reduceAdd]
  have hg3 := good_mem hg2 (fun b => { S b with
      mem := ((((((S b).mem.write64 (sp - 64#64) ((S b).regs.read 29#5)).write64 (sp - 64#64 + 8#64)
        ret).write64 (sp - 64#64 + 0x20#64) ((S b).regs.read 22#5)).write64
        (sp - 64#64 + 0x20#64 + 8#64) ((S b).regs.read 21#5)).write64 (sp - 64#64 + 0x30#64)
        ((S b).regs.read 20#5)).write64 (sp - 64#64 + 0x30#64 + 8#64) ((S b).regs.read 19#5),
      sp := sp - 64#64, pc := 0x1006770#64 })
    (fun b => code_write64 _ (code_write64 _ (hg2 b).1
      (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _
        (sF 48 _ rfl (by omega) b))))))
      (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _
        (sF 56 _ (by bv_omega) (by omega) b)))))))
    (fun _ => rfl) (fun _ => rfl)
  -- mov x19, x1
  refine stepA 0x1006770#64 22384 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 19#5 st, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg3 (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      rd_write, h1 b]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1006774#64 22388 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg3 (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1006778#64 22392 (.adr false (.gpr 1#5) 0xffffffffffffffac#64)
    (fun _ s => { s with regs := s.regs.write 1#5 0x1006724#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg3 (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  -- str x23, [sp, #0x10]
  refine stepStr 0x100677c#64 22396 .X64 (.gpr 23#5) (.Offset .sp 0x10#64) (sp - 64#64 + 0x10#64)
    (fun b => (S b).regs.read 23#5) rfl rfl (by decide) (by decide) hg3 (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) (fun b => rfl)
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _
      (rwN_write64 _ _ (sF 16 _ rfl (by omega) b)))))))
    (fun b => by simp [CpuState.readReg64, rd_write]) ?_
  · show ((sp - 64#64) &&& 0xf#64 == 0#64) = true
    rw [← e64]
    exact al _ rfl
  dsimp only [Mem.writeSized, BitVec.reduceAdd]
  have hg4 := good_mem hg3 (fun b => { S b with
      regs := ((((S b).regs.write 21#5 0#64).write 0#5 0x1011020#64).write 19#5 st).write 1#5
        0x1006724#64,
      mem := frameOf (S b) sp ret, sp := sp - 64#64, pc := 0x1006780#64 })
    (fun b => code_write64 _ (hg3 b).1
      (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _
        (rwN_write64 _ _ (sF 16 _ rfl (by omega) b))))))))
    (fun _ => rfl) (fun _ => rfl)
  -- add x29, sp, #0
  refine stepA 0x1006780#64 22400 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ s => { s with regs := s.regs.write 29#5 s.sp, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg4 (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg64, evalAddSub,
      AddWithCarry64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
    try bv_omega
  dsimp only [BitVec.reduceAdd]
  -- mov x20, x2
  refine stepA 0x1006784#64 22404 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 20#5 dtor, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg4 (fun _ => rfl)
    (nr B (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      rd_write, h2 b]
  dsimp only [BitVec.reduceAdd]
  -- bl pthread_once
  refine stepA 0x1006788#64 22408 (.bl 0x7ea8#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x100678c#64, pc := 0x100e630#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg4 (fun _ => rfl)
    (nr B (by decide)) (fun b => rfl) ?_
  have hmid := mid_pro (st := st) (dtor := dtor) B
    (fun b => ((((((((S b).regs.write 21#5 0#64).write 0#5 0x1011020#64).write 19#5 st).write 1#5
      0x1006724#64).write 29#5 (sp - 64#64)).write 20#5 dtor).write 30#5 0x100678c#64))
    0x100e630#64 (fun b => by simp [rd_write]) (fun b => by simp [rd_write])
    (fun b => by simp [rd_write])
    (fun b i h1 h2 => by
      simp only [rd_write]
      rw [if_neg (by intro e; subst e; simp at h2), if_neg (by intro e; subst e; simp at h1),
        if_neg (by intro e; subst e; simp at h2), if_neg (by intro e; subst e; simp at h1),
        if_neg (by intro e; subst e; simp at h1), if_neg (by intro e; subst e; simp at h1),
        if_neg (by intro e; subst e; simp at h1)])
    (fun b => by simp [rd_write])
    (lw (lw (lw (lw (lw (lw (lw (Ossl.lowEq_mono B.low (sub_sig sec lo sp)).1 _ _) _ _) _ _) _ _)
      _ _) _ _) _ _)
  have hF : (sp - 64#64).toNat + 64 < 2 ^ 64 := by rw [B.sp64]; have := B.sp48; omega
  have w : ∀ b, Wrote (InRange (sp - 64#64) 64) (S b).mem (frameOf (S b) sp ret) := fun b =>
    proM_wrote _ _ _ _ _ _ _ hF (fun i hi => (B.stk b _ (B.frame_stk (inRange_add _ 64 i hF hi))).1)
  have kS : ∀ b a, ErrStatic a → (frameOf (S b) sp ret).read8 a = (S b).mem.read8 a := fun b a hes =>
    (w b).rd a (fun h' => B.stk_img (B.frame_stk h') (errStatic_facts hes).1)
  let p : PlainArgs PthArgs := ⟨sig1 sec lo sp, lo, ⟨0x1011020#64, 0x1006724#64, tpAddr, 0#64⟩⟩
  have npo : ∀ a, ¬ PlainOut (pthShape 2 [] p) a := by
    rintro a ⟨x, hx, _⟩
    simp [pthShape] at hx
  refine pcall hP.onceDone B hmid p (sub_sig1 _ _ _) rfl (fun _ => rfl) 0x100678c#64 site_once
    (by decide) (fun b => by simp [rd_write])
    (fun b => ⟨plainPre_pth B hmid p rfl 2 _ (Or.inr rfl) (fun b => by simp [rd_write]; rfl)
      (fun _ b => by simp [rd_write]; rfl) (reg01 (sig1_0 B) sig1_1) (sig1_30 B)
      (fun x hx => by simp at hx) b, ?_, ?_⟩)
    (low_sig1 hmid.low (by simp [rd_write])) (fun a h' => (npo a h').elim) ?_
  · exact pubIn_static B hmid p (sub_sig1 _ _ _) rfl (0x1011020#64, 4) (by decide)
      (es_of _ _ (by decide) (fun j h1 h2 => by simp only [BitVec.toNat_ofNat] at h1 h2; omega)) b
  · show readLe (frameOf (S b) sp ret) 0x1011020#64 4 = 2
    rw [readLe_congr (P := ErrStatic) (fun a h' => kS b a h') 4 _ (fun i hi => (ns_once i hi).1)]
    exact readLe4_of (hI b).once
  intro T hmT hpcT hrT hpost hmf hpk hos htp
  have kT : ∀ b a, ErrStatic a → (T b).mem.read8 a = (frameOf (S b) sp ret).read8 a :=
    fun b a hes => hmf b a (npo a) (fun hs => B.stk_img (B.below_sub hs) (errStatic_facts hes).1)
  refine segA1 hP hH B hmT hpcT (fun b => hpost b) (fun b => ?_) hR hb hn ht hI
    (fun b a hes => (kT b a hes).trans (kS b a hes)) h
  exact hinv_step hH B (hpk b) (fun a _ hs' _ => hmf b a (npo a) (fun h' => hs' (B.below_sub h')))
    (hos b) (htp b) (hinv_step hH B (s := S b) (fun a => ⟨(w b).perm a, (w b).vm a⟩)
      (fun a _ hs' _ => (w b).rd a (fun h' => hs' (B.frame_stk h'))) rfl rfl (hinv b))

end segs

end Q793.SetTL

namespace Q793

/-- `CRYPTO_set_thread_local(0, st, dtor)` (0x1006758..0x100682c) on the queue's first use, in
lockstep: `pthread_once` (done) → `tss_get(0)` = 0 → `calloc(1, 40)` = `tb` → `pthread_setspecific`
→ `g_destructors[0] := dtor` under the lock → `tb[0] := st` → return 1. The continuation gets
`SetTL.Done`: the ABI return to `ret`, `x0 = 1`, the fresh block `tb` (public: the same in both
runs) and the new `HInv`, the memory frame, and the statics `Ready` needs. -/
theorem setTL_first {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (env : HeapEnv) (L : Live) (lo sp st dtor ret : BitVec 64) (sec : Secrets) (R bc nc tc : Nat)
    (hrun : ∀ b, (S b).status = .Running) (hdit : ∀ b, (S b).dit = true)
    (himg : ∀ b, ImageLoaded (S b)) (henv : ∀ b, EnvOk (S b))
    (hpc : ∀ b, (S b).pc = 0x1006758#64) (hsp : ∀ b, (S b).sp = sp)
    (hal : sp.toNat % 16 = 0) (hlo : lo.toNat + 8256 ≤ sp.toNat) (hsp48 : sp.toNat ≤ 2 ^ 48)
    (hstk : ∀ b a, stackBelow lo sp a → IsRw (S b).mem a ∧ ¬ InImage a)
    (hoth : ∀ a, stackBelow lo sp a → env.others a)
    (hsecm : ∀ a, sec.mem a → InLive L a ∨ env.others a)
    (hs0 : ¬ sec.regs 0#5) (hs30 : ¬ sec.regs 30#5) (hlow : LowEq sec (S false) (S true))
    (h0 : ∀ b, (S b).regs.read 0#5 = 0#64) (h1 : ∀ b, (S b).regs.read 1#5 = st)
    (h2 : ∀ b, (S b).regs.read 2#5 = dtor) (h30 : ∀ b, (S b).regs.read 30#5 = ret)
    (hsb : ∀ b, sp.toNat ≤ (s₀ b).sp.toNat)
    (hra : ∀ b, ¬ (0x1006758 ≤ ((s₀ b).regs.read 30).toNat ∧
      ((s₀ b).regs.read 30).toNat < 0x1006834))
    (hI : ∀ b, SetTL.Init (S b).mem)
    (hinv : ∀ b, HInv env L R bc nc tc (S b)) (hR : 40 ≤ R) (hb : mallocPhysCost 40 ≤ bc)
    (hn : mapCountCost 40 ≤ nc) (ht : mapByteCost 40 ≤ tc)
    (h : ∀ T tb, SetTL.Done S env L lo sp st dtor ret sec HInv R bc nc tc T tb → Reach k s₀ T Q) :
    Reach k s₀ S Q := by
  have live : ∀ a, InLive L a → ¬ InImage a := by
    rintro a ⟨e, he, hr⟩
    exact (((hH.live env L R bc nc tc (S false) (hinv false)).2 e he).2 a hr).2.2
  exact SetTL.segP hP hH ⟨hrun, hdit, himg, henv, hsp, hal, hlo, hsp48, hstk, hoth, hsecm, live, hs0,
    hs30, hlow, h30, hsb, hra⟩ hpc h0 h1 h2 hinv hR hb hn ht hI h

end Q793
end

section
/-!
# q793: `ERR_put_error` on the queue's first use (`p.O = []`)

The prologue, `CRYPTO_get_thread_local(0)` (`getTL_first`, returns 0), `calloc(1, 400)`
(`HeapOk_v2.calloc`, the zeroed `ERR_STATE` block `st`), `CRYPTO_set_thread_local(0, st,
err_state_free)` (`setTL_first`, returns 1), then the push into the empty ring of `st`
(`top = bot = 0`), `free(NULL)` of the slot's data pointer, and the epilogue.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Put0

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- Normalise the states to explicit `sp` and `pc`. -/
theorem reach_norm {U : Bool → State} {spa c : BitVec 64} (hsp : ∀ b, (U b).sp = spa)
    (hpc : ∀ b, (U b).pc = c) (h : Reach k s₀ (fun b => { U b with sp := spa, pc := c }) Q) :
    Reach k s₀ U Q := by
  have e : (fun b => { U b with sp := spa, pc := c }) = U := by
    funext b; rw [← hsp b, ← hpc b]
  rwa [e] at h

/-- The two runs at the return of `ERR_put_error`, from the push at `0x1004f6c`. -/
structure TailEnd (U : Bool → State) (spa ret : BitVec 64) (W : Memory → Memory)
    (v29 v23 v22 v21 v20 v19 : Bool → BitVec 64) (T : Bool → State) : Prop where
  pc : ∀ b, (T b).pc = ret
  sp : ∀ b, (T b).sp = spa + 0x40#64
  x0 : ∀ b, (T b).regs.read 0#5 = 0#64
  x19 : ∀ b, (T b).regs.read 19#5 = v19 b
  x20 : ∀ b, (T b).regs.read 20#5 = v20 b
  x21 : ∀ b, (T b).regs.read 21#5 = v21 b
  x22 : ∀ b, (T b).regs.read 22#5 = v22 b
  x23 : ∀ b, (T b).regs.read 23#5 = v23 b
  x29 : ∀ b, (T b).regs.read 29#5 = v29 b
  x30 : ∀ b, (T b).regs.read 30#5 = ret
  keep : ∀ b (i : BitVec 5), 23 < i.toNat → i ≠ 29#5 → i ≠ 30#5 →
    (T b).regs.read i = (U b).regs.read i
  mem : ∀ b, (T b).mem = W (U b).mem
  rest : ∀ b, (T b).vregs = (U b).vregs ∧ (T b).status = (U b).status ∧
    (T b).tpidrEl0 = (U b).tpidrEl0 ∧ (T b).fpsr = (U b).fpsr ∧ (T b).dit = (U b).dit ∧
    (T b).exclFails = (U b).exclFails ∧ (T b).os = (U b).os

attribute [local irreducible] Mem.write64 Mem.write32 Mem.write16 Mem.read64 Mem.read32 in
set_option maxHeartbeats 4000000 in
/-- From `cmp w21, #2` (`0x1004f6c`, `x23 = st`) to the return: the push of `ERR_put_error`. -/
theorem tail (U : Bool → State) (spa st ret file ln : BitVec 64) (top bot lib reason : Nat)
    (v29 v23 v22 v21 v20 v19 : Bool → BitVec 64)
    (hg : Good U) (hpc : ∀ b, (U b).pc = 0x1004f6c#64) (hsp : ∀ b, (U b).sp = spa)
    (hqS : ∀ b, qcode ((s₀ b).regs.read 30) = false)
    (hret0 : ∀ b, (s₀ b).regs.read 30#5 = ret) (hsp0 : ∀ b, (s₀ b).sp = spa + 0x40#64)
    (alspa : (spa &&& 0xf#64 == 0#64) = true)
    (r23 : ∀ b, (U b).regs.read 23#5 = st)
    (r21 : ∀ b, (U b).regs.read 21#5 = (BitVec.ofNat 32 lib).setWidth 64)
    (r22 : ∀ b, (U b).regs.read 22#5 = (BitVec.ofNat 32 reason).setWidth 64)
    (r20 : ∀ b, (U b).regs.read 20#5 = file)
    (r19 : ∀ b, (U b).regs.read 19#5 = ln)
    (hfr : ∀ b (o : Nat), o + 8 ≤ 64 → RwN (U b).mem (spa + BitVec.ofNat 64 o) 8)
    (f0 : ∀ b, (U b).mem.read64 spa = v29 b) (f8 : ∀ b, (U b).mem.read64 (spa + 8#64) = ret)
    (f16 : ∀ b, (U b).mem.read64 (spa + 0x10#64) = v23 b)
    (f32 : ∀ b, (U b).mem.read64 (spa + 0x20#64) = v22 b)
    (f40 : ∀ b, (U b).mem.read64 (spa + 0x28#64) = v21 b)
    (f48 : ∀ b, (U b).mem.read64 (spa + 0x30#64) = v20 b)
    (f56 : ∀ b, (U b).mem.read64 (spa + 0x38#64) = v19 b)
    (hbl : ∀ (o : Nat), o < 64 → ¬ InRange st 400 (spa + BitVec.ofNat 64 o))
    (hblrw : ∀ b a, InRange st 400 a → IsRw (U b).mem a) (hst64 : st.toNat + 400 < 2 ^ 64)
    (htop : top < 16) (hbot : bot < 16)
    (htopW : ∀ b, (U b).mem.read32 (st + 0x180#64) = BitVec.ofNat 32 top)
    (hbotW : ∀ b, (U b).mem.read32 (st + 0x184#64) = BitVec.ofNat 32 bot)
    (hdata : ∀ b j, j < 16 → (U b).mem.read64 (slot st j + 8#64) = 0#64)
    (hlib : lib < 2 ^ 32) (hreason : reason < 2 ^ 32) (hnot : ¬ (lib = 2 ∧ reason = 0))
    (hQ : ∀ T, TailEnd U spa ret (putW st top bot file ln (errPack lib reason))
      v29 v23 v22 v21 v20 v19 T → Q T) :
    Reach k s₀ U Q := by
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (s₀ b).regs.read 30 :=
    fun pc h b => ne_ra (hqS b) h
  refine reach_norm hsp hpc ?_
  have blk : ∀ (o n : Nat), o + n ≤ 400 → InSet (InRange st 400) (st + BitVec.ofNat 64 o) n :=
    fun o n h => sub_range st 400 o n hst64 h
  have bRw : ∀ b x, InRange st 400 x → IsRw (U b).mem x := hblrw
  -- the `errno` test: both ways reach 0x1004f80
  suffices h80 : ∀ P' : Bool → PState, Reach k s₀ (fun b => { U b with
      sp := spa, pstate := P' b, pc := 0x1004f80#64 }) Q by
    -- cmp w21, #2
    refine stepA 0x1004f6c#64 16236 (.addSubImm .W32 .SUBS .xzr (.gpr 21#5) 2#12 false)
      (fun b s => { s with
        pstate := (AddWithCarry32 (BitVec.ofNat 32 lib) (~~~2#32) true).2, pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hg b) (fun _ => rfl) (hne _ (by decide))
      (fun b => ?_) ?_
    · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, evalAddSub, CpuState.writeReg, CpuState.writeReg64,
        CpuState.advancePC, CpuState.setPState, r21 b, lo32]
    dsimp only [BitVec.reduceAdd]
    have zf : (AddWithCarry32 (BitVec.ofNat 32 lib) (~~~2#32) true).2.z = decide (lib = 2) := by
      have e : ∀ x : BitVec 32, (AddWithCarry32 x (~~~2#32) true).2.z = decide (x = 2#32) := by
        intro x
        have e1 : (AddWithCarry32 x (~~~2#32) true).1 = x - 2#32 := by
          apply BitVec.eq_of_toNat_eq
          simp [AddWithCarry32]
          omega
        have : (AddWithCarry32 x (~~~2#32) true).2.z = (x - 2#32 == 0#32) := by
          rw [← e1]; rfl
        rw [this]
        by_cases hx : x = 2#32
        · subst hx; decide
        · rw [decide_eq_false hx, beq_eq_false_iff_ne]
          intro h; apply hx; bv_omega
      rw [e]
      congr 1
      apply propext
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simpa [Nat.mod_eq_of_lt hlib] using this
      · rintro rfl; rfl
    by_cases hl : lib = 2
    · have hr0 : BitVec.ofNat 32 reason ≠ 0#32 := by
        intro h
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt hreason] at this
        exact hnot ⟨hl, this⟩
      refine stepA 0x1004f70#64 16240 (.bCond .NE 0x10#64)
        (fun _ s => { s with pc := 0x1004f74#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => hg b) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) ?_
      · have zt : (AddWithCarry32 (BitVec.ofNat 32 lib) (~~~2#32) true).2.z = true := by
          rw [zf]; exact decide_eq_true hl
        simp only [execInstPure, ConditionHolds, zt]
        rfl
      refine stepA 0x1004f74#64 16244 (.cbz .W32 true (.gpr 22#5) 0xc#64)
        (fun _ s => { s with pc := 0x1004f80#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => hg b) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) (h80 _)
      have hr64 : (BitVec.ofNat 32 reason).setWidth 64 ≠ 0#64 := by
        intro h
        have := congrArg (BitVec.setWidth 32) h
        rw [lo32] at this
        exact hr0 this
      simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
        CpuState.setPC, r22 b, lo32, bne_iff_ne, hr0, hr64]
    · refine stepA 0x1004f70#64 16240 (.bCond .NE 0x10#64)
        (fun _ s => { s with pc := 0x1004f80#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => hg b) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) (h80 _)
      have zt : (AddWithCarry32 (BitVec.ofNat 32 lib) (~~~2#32) true).2.z = false := by
        rw [zf]; exact decide_eq_false hl
      simp only [execInstPure, ConditionHolds, zt]
      rfl
  intro P'
  obtain ⟨j, hj⟩ : ∃ j, j = (top + 1) % 16 := ⟨_, rfl⟩
  have hj16 : j < 16 := by omega
  -- the write invariant over the block
  have bstart : ∀ b, Inv0 (InRange st 400) (U b).mem (U b).mem := fun b => ⟨(hg b).1, Wrote.refl _ _⟩
  have k180 : InSet (InRange st 400) (st + 0x180#64) 4 := blk 384 4 (by omega)
  have k184 : InSet (InRange st 400) (st + 0x184#64) 4 := blk 388 4 (by omega)
  -- ldr w8, [x23, #0x180]
  refine stepLdr 0x1004f80#64 16256 .W32 .W32 8#5 (.Offset (.gpr 23#5) 0x180#64) (st + 0x180#64)
    (fun _ => (BitVec.ofNat 32 top).setWidth 64) rfl rfl (by decide) (by decide) rfl
    (fun b => hg b) (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (bstart b).rwN (bRw b) k180) (fun b => ?_) ?_
  · show ((U b).regs.read 23#5 + 0x180#64, none) = (st + 0x180#64, none)
    rw [r23 b]
  · show (((((U b).mem.read32 (st + 0x180#64)).setWidth 64).setWidth 32).setWidth 64) = _
    rw [htopW b, lo32]
  dsimp only [BitVec.reduceAdd]
  -- ldr w10, [x23, #0x184]
  refine stepLdr 0x1004f84#64 16260 .W32 .W32 10#5 (.Offset (.gpr 23#5) 0x184#64) (st + 0x184#64)
    (fun _ => (BitVec.ofNat 32 bot).setWidth 64) rfl rfl (by decide) (by decide) rfl
    (fun b => hg b) (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (bstart b).rwN (bRw b) k184) (fun b => ?_) ?_
  · show (((U b).regs.write 8#5 _).read 23#5 + 0x184#64, none) = (st + 0x184#64, none)
    rw [rd_write, if_neg (by decide), r23 b]
  · show (((((U b).mem.read32 (st + 0x184#64)).setWidth 64).setWidth 32).setWidth 64) = _
    rw [hbotW b, lo32]
  dsimp only [BitVec.reduceAdd]
  -- add w9, w8, #1
  refine stepA 0x1004f88#64 16264 (.addSubImm .W32 .ADD (.gpr 9#5) (.gpr 8#5) 1#12 false)
    (fun _ s => { s with
      regs := s.regs.write 9#5 ((AddWithCarry32 (BitVec.ofNat 32 top) 1#32 false).1.setWidth 64),
      pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hg b) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, evalAddSub, CpuState.writeReg, CpuState.writeReg64,
      CpuState.advancePC, rd_write, lo32]
  dsimp only [BitVec.reduceAdd]
  -- and w9, w9, #0xf
  refine stepA 0x1004f8c#64 16268
    (.logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0x0000000f0000000f#64)
    (fun _ s => { s with
      regs := s.regs.write 9#5 ((BitVec.ofNat 32 j).setWidth 64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hg b) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · have e := and15 top htop
    rw [← hj] at e
    simp [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      evalLogical, rd_write, e]
  dsimp only [BitVec.reduceAdd]
  -- cmp w9, w10
  refine stepA 0x1004f90#64 16272 (.addSubShift .W32 .SUBS .xzr (.gpr 9#5) (.gpr 10#5) .LSL 0)
    (fun _ s => { s with
      pstate := (AddWithCarry32 (BitVec.ofNat 32 j) (~~~(BitVec.ofNat 32 bot)) true).2,
      pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hg b) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, evalAddSub, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      CpuState.setPState, shiftVal, shift32, rd_write, lo32]
  dsimp only [BitVec.reduceAdd]
  have n1 := fun b => (bstart b).w32 (bRw b) k180 (BitVec.ofNat 32 j)
  -- str w9, [x23, #0x180]
  refine stepStr 0x1004f94#64 16276 .W32 (.gpr 9#5) (.Offset (.gpr 23#5) 0x180#64)
    (st + 0x180#64) (fun _ => (BitVec.ofNat 32 j).setWidth 64) rfl rfl (by decide) (by decide)
    (fun b => hg b) (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (bstart b).rwN (bRw b) k180)
    (fun b => by simp [CpuState.readReg64, rd_write]) ?_
  · show (_, none) = (st + 0x180#64, none)
    simp [CpuState.readReg64, rd_write, r23 b]
  have tr32 : ∀ n : Nat, ((BitVec.ofNat 32 n).setWidth 64).truncate 32 = BitVec.ofNat 32 n :=
    fun n => lo32 _
  dsimp only [BitVec.reduceAdd, Mem.writeSized]
  simp only [tr32]
  -- the join at 0x1004fa8
  suffices ha8 : ∀ (R2 : Bool → RegFile) (P2 : Bool → PState) (M2 : Bool → Memory),
      (∀ b i, i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → (R2 b).read i = (U b).regs.read i) →
      (∀ b, (R2 b).read 9#5 = (BitVec.ofNat 32 j).setWidth 64) →
      (∀ b, M2 b = if j = bot
        then (((U b).mem).write32 (st + 0x180#64) (BitVec.ofNat 32 j)).write32 (st + 0x184#64)
          (BitVec.ofNat 32 ((j + 1) % 16))
        else ((U b).mem).write32 (st + 0x180#64) (BitVec.ofNat 32 j)) →
      (∀ b, Inv0 (InRange st 400) (U b).mem (M2 b)) →
      Reach k s₀ (fun b => { U b with
        regs := R2 b, sp := spa, pstate := P2 b, pc := 0x1004fa8#64, mem := M2 b }) Q by
    have zf : (AddWithCarry32 (BitVec.ofNat 32 j) (~~~(BitVec.ofNat 32 bot)) true).2.z
        = decide (j = bot) := cmp_z j hj16 bot hbot
    by_cases hf : j = bot
    · refine stepA 0x1004f98#64 16280 (.bCond .NE 0x10#64)
        (fun _ s => { s with pc := 0x1004f9c#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨(n1 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) ?_
      · have zt : (AddWithCarry32 (BitVec.ofNat 32 j) (~~~(BitVec.ofNat 32 bot)) true).2.z
            = true := by rw [zf]; exact decide_eq_true hf
        simp only [execInstPure, ConditionHolds, zt]
        rfl
      -- add w8, w8, #2
      refine stepA 0x1004f9c#64 16284 (.addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 2#12 false)
        (fun _ s => { s with
          regs := s.regs.write 8#5
            ((AddWithCarry32 (BitVec.ofNat 32 top) 2#32 false).1.setWidth 64),
          pc := s.pc + 4#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨(n1 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) ?_
      · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32,
          CpuState.readReg64, evalAddSub, CpuState.writeReg, CpuState.writeReg64,
          CpuState.advancePC, rd_write, lo32]
      dsimp only [BitVec.reduceAdd]
      refine stepA 0x1004fa0#64 16288
        (.logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0x0000000f0000000f#64)
        (fun _ s => { s with
          regs := s.regs.write 8#5 ((BitVec.ofNat 32 ((j + 1) % 16)).setWidth 64),
          pc := s.pc + 4#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨(n1 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) ?_
      · have e := and15' top htop
        rw [← hj] at e
        simp [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg32,
          CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
          evalLogical, rd_write, e]
      dsimp only [BitVec.reduceAdd]
      have n2 := fun b => (n1 b).w32 (bRw b) k184 (BitVec.ofNat 32 ((j + 1) % 16))
      refine stepStr 0x1004fa4#64 16292 .W32 (.gpr 8#5) (.Offset (.gpr 23#5) 0x184#64)
        (st + 0x184#64) (fun _ => (BitVec.ofNat 32 ((j + 1) % 16)).setWidth 64) rfl rfl
        (by decide) (by decide)
        (fun b => ⟨(n1 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun _ => rfl) (fun b => ?_) (fun b => (n1 b).rwN (bRw b) k184)
        (fun b => by simp [CpuState.readReg64, rd_write]) ?_
      · show (_, none) = (st + 0x184#64, none)
        simp [CpuState.readReg64, rd_write, r23 b]
      dsimp only [BitVec.reduceAdd, Mem.writeSized]
      simp only [tr32]
      refine ha8 _ _ _ (fun b i h8 h9 h10 => ?_) (fun b => ?_) (fun b => (if_pos hf).symm) n2
      · simp only [rd_write, if_neg h8, if_neg h9, if_neg h10]
      · simp [rd_write]
    · refine stepA 0x1004f98#64 16280 (.bCond .NE 0x10#64)
        (fun _ s => { s with pc := 0x1004fa8#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨(n1 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
        (fun b => ?_) ?_
      · have zt : (AddWithCarry32 (BitVec.ofNat 32 j) (~~~(BitVec.ofNat 32 bot)) true).2.z
            = false := by rw [zf]; exact decide_eq_false hf
        simp only [execInstPure, ConditionHolds, zt]
        rfl
      refine ha8 _ _ _ (fun b i h8 h9 h10 => ?_) (fun b => ?_) (fun b => (if_neg hf).symm) n1
      · simp only [rd_write, if_neg h8, if_neg h9, if_neg h10]
      · simp [rd_write]
  intro R2 P2 M2 g2 g29 eM2 m2i
  have o23 : ∀ b, (R2 b).read 23#5 = st := fun b => by
    rw [g2 b _ (by decide) (by decide) (by decide), r23]
  have o21 : ∀ b, (R2 b).read 21#5 = (BitVec.ofNat 32 lib).setWidth 64 := fun b => by
    rw [g2 b _ (by decide) (by decide) (by decide), r21]
  have o22 : ∀ b, (R2 b).read 22#5 = (BitVec.ofNat 32 reason).setWidth 64 := fun b => by
    rw [g2 b _ (by decide) (by decide) (by decide), r22]
  have o20 : ∀ b, (R2 b).read 20#5 = file := fun b => by
    rw [g2 b _ (by decide) (by decide) (by decide), r20]
  have o19 : ∀ b, (R2 b).read 19#5 = ln := fun b => by
    rw [g2 b _ (by decide) (by decide) (by decide), r19]
  have good2 : ∀ (R : Bool → RegFile) (pc : BitVec 64) (m : Bool → Memory), (∀ b, Code (m b)) →
      Good (fun b => { U b with
        regs := R b, sp := spa, pstate := P2 b, pc := pc, mem := m b }) :=
    fun R pc m h b => ⟨h b, (hg b).2.1, (hg b).2.2⟩
  have c2 := fun b => (m2i b).1
  -- mov w8, #24
  refine stepA 0x1004fa8#64 16296 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x18#16 0)
    (fun _ s => { s with regs := s.regs.write 8#5 24#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  -- umaddl x23, w9, w8, x23
  refine stepA 0x1004fac#64 16300
    (.dataProc3 .W64 .UMADDL (.gpr 23#5) (.gpr 9#5) (.gpr 8#5) (.gpr 23#5))
    (fun _ s => { s with regs := s.regs.write 23#5 (slot st j), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · have e := madd24 st j hj16
    have e24 : (24#64 : BitVec 64).setWidth 32 = 24#32 := rfl
    have e24' : (24#32 : BitVec 32).setWidth 64 = 24#64 := rfl
    simp [execInstPure, execDataProc3, CpuState.readReg32, CpuState.readReg64, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, rd_write, g29 b, o23 b, lo32, e24, e24', e]
  dsimp only [BitVec.reduceAdd]
  have ks : ∀ (c n : Nat), c + n ≤ 24 →
      InSet (InRange st 400) (slot st j + BitVec.ofNat 64 c) n := by
    intro c n h; rw [slot_add]; exact blk _ n (by omega)
  have s0 : InSet (InRange st 400) (slot st j) 8 := fun i hi => by
    have h := ks 0 8 (by omega) i hi
    rwa [BitVec.add_zero] at h
  have s8 : InSet (InRange st 400) (slot st j + 8#64) 8 := ks 8 8 (by omega)
  have s16 : InSet (InRange st 400) (slot st j + 8#64 + 8#64) 8 := by
    rw [show slot st j + 8#64 + 8#64 = slot st j + BitVec.ofNat 64 16 by
      rw [BitVec.add_assoc]; rfl]
    exact ks 16 8 (by omega)
  have s14 : InSet (InRange st 400) (slot st j + 0x14#64) 2 := ks 20 2 (by omega)
  have s10 : InSet (InRange st 400) (slot st j + 0x10#64) 4 := ks 16 4 (by omega)
  have dataM : ∀ b, (M2 b).read64 (slot st j + 8#64) = 0#64 := by
    intro b
    have e : slot st j + 8#64 = st + BitVec.ofNat 64 (24 * j + 8) := slot_add st j 8
    have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
    have e184 : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
    have r : (U b).mem.read64 (st + BitVec.ofNat 64 (24 * j + 8)) = 0#64 := by
      rw [← e]; exact hdata b j hj16
    rw [eM2 b, e, e180, e184]
    split
    · rw [read64_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega)),
        read64_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega))]
      exact r
    · rw [read64_write32_apart _ _ _ _ (apart_nat st _ _ _ _ (by omega) (by omega) (by omega))]
      exact r
  -- ldr x0, [x23, #8]
  refine stepLdr 0x1004fb0#64 16304 .W64 .X64 0#5 (.Offset (.gpr 23#5) 0x8#64)
    (slot st j + 8#64) (fun _ => 0#64) rfl rfl (by decide) (by decide) rfl (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => (m2i b).rwN (bRw b) s8) (fun b => dataM b) ?_
  · show ((((R2 b).write 8#5 24#64).write 23#5 (slot st j)).read 23#5 + 0x8#64, none)
      = (slot st j + 8#64, none)
    rw [rd_write, if_pos rfl]
  dsimp only [BitVec.reduceAdd]
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b =>
      (((R2 b).write 8#5 24#64).write 23#5 (slot st j)).write 0#5 0#64 := ⟨_, rfl⟩
  have eR3 : ∀ b, (((R2 b).write 8#5 24#64).write 23#5 (slot st j)).write 0#5 0#64 = R3 b :=
    fun b => by rw [hR3]
  simp only [eR3]
  -- bl free
  refine stepA 0x1004fb4#64 16308 (.bl 0x6364#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004fb8#64, pc := 0x100b318#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine freeNull 0x1004fb8#64
    (good2 (fun b => (R3 b).write 30#5 0x1004fb8#64) _ _ c2) (fun _ => rfl) hqS
    (fun b => ?_) (fun b => ?_) ?_
  · show ((R3 b).write 30#5 0x1004fb8#64).read 0#5 = 0#64
    rw [rd_write, if_neg (by decide), ← eR3, rd_write, if_pos rfl]
  · show ((R3 b).write 30#5 0x1004fb8#64).read 30#5 = 0x1004fb8#64
    rw [rd_write, if_pos rfl]
  obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile, R4 = fun b => (R3 b).write 30#5 0x1004fb8#64 :=
    ⟨_, rfl⟩
  have eR4 : ∀ b, (R3 b).write 30#5 0x1004fb8#64 = R4 b := fun b => by rw [hR4]
  simp only [eR4]
  have p : ∀ b i, i ≠ 0#5 → i ≠ 8#5 → i ≠ 23#5 → i ≠ 30#5 → (R4 b).read i = (R2 b).read i := by
    intro b i a c d e
    rw [← eR4, rd_write, if_neg e, ← eR3, rd_write, if_neg a, rd_write, if_neg d, rd_write,
      if_neg c]
  have p0 : ∀ b, (R4 b).read 0#5 = 0#64 := fun b => by
    rw [← eR4, rd_write, if_neg (by decide), ← eR3, rd_write, if_pos rfl]
  have p23 : ∀ b, (R4 b).read 23#5 = slot st j := fun b => by
    rw [← eR4, rd_write, if_neg (by decide), ← eR3, rd_write, if_neg (by decide), rd_write,
      if_pos rfl]
  have p19 : ∀ b, (R4 b).read 19#5 = ln := fun b => by
    rw [p b _ (by decide) (by decide) (by decide) (by decide), o19]
  have p20 : ∀ b, (R4 b).read 20#5 = file := fun b => by
    rw [p b _ (by decide) (by decide) (by decide) (by decide), o20]
  have p21 : ∀ b, (R4 b).read 21#5 = (BitVec.ofNat 32 lib).setWidth 64 := fun b => by
    rw [p b _ (by decide) (by decide) (by decide) (by decide), o21]
  have p22 : ∀ b, (R4 b).read 22#5 = (BitVec.ofNat 32 reason).setWidth 64 := fun b => by
    rw [p b _ (by decide) (by decide) (by decide) (by decide), o22]
  -- and w8, w22, #0xfff
  refine stepA 0x1004fb8#64 16312
    (.logicalImm .W32 .AND (.gpr 8#5) (.gpr 22#5) 0x00000fff00000fff#64)
    (fun _ s => { s with
      regs := s.regs.write 8#5 ((BitVec.ofNat 32 reason &&& 0xfff#32).setWidth 64),
      pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      evalLogical, p22 b, lo32]
  dsimp only [BitVec.reduceAdd]
  have w1 := fun b => (m2i b).w64 (bRw b) s8 0#64
  have w2 := fun b => (w1 b).w64 (bRw b) s16 0#64
  have c3 := fun b => (w2 b).1
  -- stp xzr, xzr, [x23, #8]
  refine stepStp 0x1004fbc#64 16316 .xzr .xzr (.Offset (.gpr 23#5) 0x8#64) (slot st j + 8#64)
    (fun _ => 0#64) (fun _ => 0#64) rfl rfl (by decide) (by decide) (good2 _ _ _ c2)
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => (m2i b).rwN (bRw b) s8) (fun b => (m2i b).rwN (bRw b) s16) (fun _ => rfl)
    (fun _ => rfl) ?_
  · show (_, none) = (slot st j + 8#64, none)
    simp [CpuState.readReg64, rd_write, p23 b]
  dsimp only [BitVec.reduceAdd]
  -- orr w8, w8, w21, lsl #24
  refine stepA 0x1004fc0#64 16320
    (.logicalShift .W32 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 21#5) .LSL 24)
    (fun _ s => { s with
      regs := s.regs.write 8#5 ((errPack lib reason).setWidth 64), pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (good2 _ _ _ c3)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · have e := pack_eq lib reason hlib hreason
    simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      evalLogical, shiftVal, shift32, rd_write, p21 b, lo32, e]
  dsimp only [BitVec.reduceAdd]
  have w3 := fun b => (w2 b).w64 (bRw b) s0 file
  have w4 := fun b => (w3 b).w16 (bRw b) s14 (ln.truncate 16)
  have w5 := fun b => (w4 b).w32 (bRw b) s10 (errPack lib reason)
  -- str x20, [x23]
  refine stepStr 0x1004fc4#64 16324 .X64 (.gpr 20#5) (.Offset (.gpr 23#5) 0#64) (slot st j)
    (fun _ => file) rfl rfl (by decide) (by decide) (good2 _ _ _ c3) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => (w2 b).rwN (bRw b) s0)
    (fun b => by simp [CpuState.readReg64, rd_write, p20 b]) ?_
  · show (_, none) = (slot st j, none)
    simp [CpuState.readReg64, rd_write, p23 b]
  dsimp only [BitVec.reduceAdd, Mem.writeSized]
  -- strh w19, [x23, #0x14]
  refine stepStr 0x1004fc8#64 16328 .H16 (.gpr 19#5) (.Offset (.gpr 23#5) 0x14#64)
    (slot st j + 0x14#64) (fun _ => ln) rfl rfl (by decide)
    (by decide) (good2 _ _ _ (fun b => (w3 b).1)) (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (w3 b).rwN (bRw b) s14)
    (fun b => by simp [CpuState.readReg64, rd_write, p19 b]) ?_
  · show (_, none) = (slot st j + 0x14#64, none)
    simp [CpuState.readReg64, rd_write, p23 b]
  dsimp only [BitVec.reduceAdd, Mem.writeSized]
  -- str w8, [x23, #0x10]
  refine stepStr 0x1004fcc#64 16332 .W32 (.gpr 8#5) (.Offset (.gpr 23#5) 0x10#64)
    (slot st j + 0x10#64) (fun _ => (errPack lib reason).setWidth 64) rfl rfl (by decide)
    (by decide) (good2 _ _ _ (fun b => (w4 b).1)) (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (w4 b).rwN (bRw b) s10)
    (fun b => by simp [CpuState.readReg64, rd_write]) ?_
  · show (_, none) = (slot st j + 0x10#64, none)
    simp [CpuState.readReg64, rd_write, p23 b]
  have tr : ((errPack lib reason).setWidth 64).truncate 32 = errPack lib reason := lo32 _
  dsimp only [BitVec.reduceAdd, Mem.writeSized]
  simp only [tr]
  have eW : ∀ b, (((((M2 b).write64 (slot st j + 8#64) 0#64).write64 (slot st j + 8#64 + 8#64)
      0#64).write64 (slot st j) file).write16 (slot st j + 0x14#64)
      (ln.truncate 16)).write32 (slot st j + 0x10#64)
      (errPack lib reason)
      = putW st top bot file ln (errPack lib reason) (U b).mem := by
    intro b
    unfold putW
    simp only [← hj, eM2 b]
  have wW : ∀ b, Inv0 (InRange st 400) (U b).mem (putW st top bot file ln
      (errPack lib reason) (U b).mem) := fun b => eW b ▸ w5 b
  simp only [eW]
  obtain ⟨N, hN⟩ : ∃ N : Bool → Memory, N = fun b => putW st top bot file
      ln (errPack lib reason) (U b).mem := ⟨_, rfl⟩
  have eN : ∀ b, putW st top bot file ln (errPack lib reason) (U b).mem
      = N b := fun b => by rw [hN]
  simp only [eN]
  have wN : ∀ b, Inv0 (InRange st 400) (U b).mem (N b) := fun b => eN b ▸ wW b
  -- the saved registers
  have saved : ∀ b (o : Nat), o + 8 ≤ 64 →
      (N b).read64 (spa + BitVec.ofNat 64 o) = (U b).mem.read64 (spa + BitVec.ofNat 64 o) := by
    intro b o ho
    refine read64_wrote (wN b).2 (fun i hi h => hbl (o + i) (by omega) ?_)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h
  have sv : ∀ b, (N b).read64 spa = v29 b ∧
      (N b).read64 (spa + 8#64) = ret ∧
      (N b).read64 (spa + 0x10#64) = v23 b ∧
      (N b).read64 (spa + 0x20#64) = v22 b ∧
      (N b).read64 (spa + 0x28#64) = v21 b ∧
      (N b).read64 (spa + 0x30#64) = v20 b ∧
      (N b).read64 (spa + 0x38#64) = v19 b := by
    intro b
    refine ⟨?_, (saved b 8 (by omega)).trans (f8 b), (saved b 16 (by omega)).trans (f16 b),
      (saved b 32 (by omega)).trans (f32 b), (saved b 40 (by omega)).trans (f40 b),
      (saved b 48 (by omega)).trans (f48 b), (saved b 56 (by omega)).trans (f56 b)⟩
    have s0 := saved b 0 (by omega)
    have e0 : spa + BitVec.ofNat 64 0 = spa := BitVec.add_zero _
    rw [e0] at s0
    exact s0.trans (f0 b)
  have a40 : spa + 0x20#64 + 8#64 = spa + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have a56 : spa + 0x30#64 + 8#64 = spa + 0x38#64 := by rw [BitVec.add_assoc]; rfl
  have rwS : ∀ b (c : BitVec 64) (o : Nat), c = spa + BitVec.ofNat 64 o → o + 8 ≤ 64 →
      RwN (N b) c 8 := by
    intro b c o e h
    rw [e]; exact (wN b).2.rwN (hfr b o h)
  have cN := fun b => (wN b).1
  -- ldp x20, x19, [sp, #48]
  refine stepLdp 0x1004fd0#64 16336 20#5 19#5 (.Offset .sp 0x30#64) (spa + 0x30#64)
    (fun b => v20 b) (fun b => v19 b) rfl rfl (by decide) (by decide)
    rfl rfl (good2 _ _ _ cN) (fun _ => rfl) (hne _ (by decide)) (fun _ => alspa) (fun _ => rfl)
    (fun b => rwS b _ 48 rfl (by omega)) (fun b => by rw [a56]; exact rwS b _ 56 rfl (by omega))
    (fun b => (sv b).2.2.2.2.2.1) (fun b => by rw [a56]; exact (sv b).2.2.2.2.2.2) ?_
  dsimp only [BitVec.reduceAdd]
  -- ldr x23, [sp, #16]
  refine stepLdr 0x1004fd4#64 16340 .W64 .X64 23#5 (.Offset .sp 0x10#64) (spa + 0x10#64)
    (fun b => v23 b) rfl rfl (by decide) (by decide) rfl (good2 _ _ _ cN)
    (fun _ => rfl) (hne _ (by decide)) (fun _ => alspa) (fun _ => rfl)
    (fun b => rwS b _ 16 rfl (by omega)) (fun b => (sv b).2.2.1) ?_
  dsimp only [BitVec.reduceAdd]
  -- ldp x22, x21, [sp, #32]
  refine stepLdp 0x1004fd8#64 16344 22#5 21#5 (.Offset .sp 0x20#64) (spa + 0x20#64)
    (fun b => v22 b) (fun b => v21 b) rfl rfl (by decide) (by decide)
    rfl rfl (good2 _ _ _ cN) (fun _ => rfl) (hne _ (by decide)) (fun _ => alspa) (fun _ => rfl)
    (fun b => rwS b _ 32 rfl (by omega)) (fun b => by rw [a40]; exact rwS b _ 40 rfl (by omega))
    (fun b => (sv b).2.2.2.1) (fun b => by rw [a40]; exact (sv b).2.2.2.2.1) ?_
  dsimp only [BitVec.reduceAdd]
  -- ldp x29, x30, [sp], #64
  refine stepLdpPost 0x1004fdc#64 16348 29#5 30#5 0x40#64 spa (fun b => v29 b)
    (fun _ => ret) rfl rfl (by decide) (by decide) rfl rfl (good2 _ _ _ cN) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun _ => alspa)
    (fun b => rwS b _ 0 (BitVec.add_zero _).symm (by omega)) (fun b => rwS b _ 8 rfl (by omega))
    (fun b => (sv b).1) (fun b => (sv b).2.1) ?_
    (fun b => Nat.le_of_eq (by rw [hsp0 b]))
  dsimp only [BitVec.reduceAdd]
  -- ret
  refine stepA 0x1004fe0#64 16352 (.ret (.gpr 30#5)) (fun _ s => { s with pc := ret })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨cN b, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
  refine Reach.done (fun b => Or.inl ⟨(hg b).2.1, (hret0 b).symm, (hsp0 b).symm⟩) (hQ _ ?_)
  refine ⟨fun _ => rfl, fun _ => rfl, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b i h23 h29 h30 => ?_,
    fun b => (eN b).symm, fun b => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp [rd_write, p0 b]
  all_goals try simp [rd_write]
  have hn : ∀ j : BitVec 5, j.toNat ≤ 23 → i ≠ j := fun j hj e => by subst e; omega
  rw [if_neg h30, if_neg h29, if_neg (hn _ (by decide)), if_neg (hn _ (by decide)),
    if_neg (hn _ (by decide)), if_neg (hn _ (by decide)), if_neg (hn _ (by decide)),
    p b i (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide)) h30,
    g2 b i (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide))]
  simp only [if_neg (hn 8#5 (by decide))]

/-! ## The first-use path -/

/-- Facts about the two entry states of `ERR_put_error`. -/
structure Base (S : Bool → State) (env : HeapEnv) (L : Live) (lo sp ret : BitVec 64)
    (sec : Secrets) (lib reason : Nat) (file line : BitVec 64) : Prop where
  run : ∀ b, (S b).status = .Running
  dit : ∀ b, (S b).dit = true
  img : ∀ b, ImageLoaded (S b)
  envok : ∀ b, EnvOk (S b)
  pc : ∀ b, (S b).pc = 0x1004f38#64
  spEq : ∀ b, (S b).sp = sp
  al : sp.toNat % 16 = 0
  loLe : lo.toNat + 16384 ≤ sp.toNat
  sp48 : sp.toNat ≤ 2 ^ 48
  stk : ∀ b a, stackBelow lo sp a → IsRw (S b).mem a ∧ ¬ InImage a
  oth : ∀ a, stackBelow lo sp a → env.others a
  secm : ∀ a, sec.mem a → InLive L a ∨ env.others a
  live : ∀ a, InLive L a → ¬ InImage a
  sreg : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ sec.regs i
  s30 : ¬ sec.regs 30#5
  low : LowEq sec (S false) (S true)
  x30 : ∀ b, (S b).regs.read 30#5 = ret
  hq : qcode ret = false
  hra : ¬ (0x1006758 ≤ ret.toNat ∧ ret.toNat < 0x1006834)
  w0 : ∀ b, ((S b).regs.read 0#5).setWidth 32 = BitVec.ofNat 32 lib
  w2 : ∀ b, ((S b).regs.read 2#5).setWidth 32 = BitVec.ofNat 32 reason
  x3 : ∀ b, (S b).regs.read 3#5 = file
  x4 : ∀ b, (S b).regs.read 4#5 = line
  zero : ∀ b, ErrZero (S b)

/-- The footprint of the whole call (`HeapCallFp` with `extra := ErrStatic ∨ InLive []`). -/
def Fp (env : HeapEnv) (L : Live) (lo sp : BitVec 64) (a : BitVec 64) : Prop :=
  (¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a) ∨ HeapStatic a ∨ stackBelow lo sp a ∨
    InErrno a ∨ (ErrStatic a ∨ InLive [] a)

/-- The frame the prologue writes, at `spa = sp - 64`. -/
def proF (s : State) (spa ret : BitVec 64) : Memory :=
  ((((((s.mem.write64 spa (s.regs.read 29#5)).write64 (spa + 8#64) ret).write64 (spa + 0x20#64)
    (s.regs.read 22#5)).write64 (spa + 0x20#64 + 8#64) (s.regs.read 21#5)).write64 (spa + 0x10#64)
    (s.regs.read 23#5)).write64 (spa + 0x30#64) (s.regs.read 20#5)).write64 (spa + 0x30#64 + 8#64)
    (s.regs.read 19#5)

theorem proF_reads (s : State) (spa ret : BitVec 64) :
    (proF s spa ret).read64 (spa + BitVec.ofNat 64 0) = s.regs.read 29#5 ∧
    (proF s spa ret).read64 (spa + BitVec.ofNat 64 8) = ret ∧
    (proF s spa ret).read64 (spa + BitVec.ofNat 64 16) = s.regs.read 23#5 ∧
    (proF s spa ret).read64 (spa + BitVec.ofNat 64 32) = s.regs.read 22#5 ∧
    (proF s spa ret).read64 (spa + BitVec.ofNat 64 40) = s.regs.read 21#5 ∧
    (proF s spa ret).read64 (spa + BitVec.ofNat 64 48) = s.regs.read 20#5 ∧
    (proF s spa ret).read64 (spa + BitVec.ofNat 64 56) = s.regs.read 19#5 := by
  have e4 : spa + 0x20#64 + 8#64 = spa + 0x28#64 := by bv_omega
  have e5 : spa + 0x30#64 + 8#64 = spa + 0x38#64 := by bv_omega
  have e0 : s.mem.write64 spa (s.regs.read 29#5) = s.mem.write64 (spa + 0#64) (s.regs.read 29#5) := by
    rw [BitVec.add_zero]
  unfold proF
  rw [e4, e5, e0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [rd_off, read64_write64_same, BitVec.ofNat_eq_ofNat]

theorem proF_wrote (s : State) {spa : BitVec 64} (ret : BitVec 64) (hf : spa.toNat + 64 < 2 ^ 64)
    (r : RwN s.mem spa 64) : Wrote (InRange spa 64) s.mem (proF s spa ret) := by
  have h1 : InSet (InRange spa 64) spa 64 := fun i hi => inRange_add spa 64 i hf hi
  have sub : ∀ (o : Nat) (c : BitVec 64), c = spa + BitVec.ofNat 64 o →
      o + 8 ≤ 64 → InSet (InRange spa 64) c 8 ∧ RwN s.mem c 8 := by
    intro o c e h
    subst e
    exact ⟨fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h1 _ (by omega),
      fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact r _ (by omega)⟩
  have st : ∀ (m' : Memory) (c v : BitVec 64), Wrote (InRange spa 64) s.mem m' →
      InSet (InRange spa 64) c 8 ∧ RwN s.mem c 8 → Wrote (InRange spa 64) s.mem (m'.write64 c v) :=
    fun m' c v w h => w.trans (Wrote.w64 v h.1 (w.rwN h.2))
  have z : spa = spa + BitVec.ofNat 64 0 := (BitVec.add_zero spa).symm
  unfold proF
  refine st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _ (st _ _ _
    (Wrote.refl _ _) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact sub 0 _ z (by omega)
  · exact sub 8 _ rfl (by omega)
  · exact sub 32 _ rfl (by omega)
  · exact sub 40 _ (by bv_omega) (by omega)
  · exact sub 16 _ rfl (by omega)
  · exact sub 48 _ rfl (by omega)
  · exact sub 56 _ (by bv_omega) (by omega)

/-- The invariant between two instructions after the prologue (frame at `sp - 64`). -/
structure Mid (S : Bool → State) (env : HeapEnv) (L : Live) (lo sp ret : BitVec 64)
    (sec : Secrets) (lib reason : Nat) (file line : BitVec 64) (U : Bool → State) : Prop where
  good : Good U
  img : ∀ b, ImageLoaded (U b)
  ek : ∀ b, EnvKept (S b) (U b)
  fr : ∀ b, MemFrame (Fp env L lo sp) (S b) (U b)
  pk : ∀ b, PermKept (fun a => env.others a ∨ InLive L a) (S b) (U b)
  low : LowEq (SetTL.sig sec lo sp) (U false) (U true)
  spEq : ∀ b, (U b).sp = sp - 64#64
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((U b).vregs.read i).extractLsb' 0 64 = ((S b).vregs.read i).extractLsb' 0 64
  os : ∀ b, SetTL.OsKept (S b) (U b)
  frame : ∀ b a, InRange (sp - 64#64) 64 a →
    (U b).mem.read8 a = (proF (S b) (sp - 64#64) ret).read8 a
  r19 : ∀ b, (U b).regs.read 19#5 = (line.setWidth 32).setWidth 64
  r20 : ∀ b, (U b).regs.read 20#5 = file
  r21 : ∀ b, (U b).regs.read 21#5 = (BitVec.ofNat 32 lib).setWidth 64
  r22 : ∀ b, (U b).regs.read 22#5 = (BitVec.ofNat 32 reason).setWidth 64
  r24 : ∀ b (i : BitVec 5), 24 ≤ i.toNat → i.toNat ≤ 28 → (U b).regs.read i = (S b).regs.read i
  r29 : ∀ b, (U b).regs.read 29#5 = sp - 64#64

section segs

variable {S U : Bool → State} {env : HeapEnv} {L : Live} {lo sp ret : BitVec 64} {sec : Secrets}
  {lib reason : Nat} {file line : BitVec 64}
  {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}

namespace Base

theorem stk_img (B : Base S env L lo sp ret sec lib reason file line) {a : BitVec 64}
    (h : stackBelow lo sp a) : ¬ InImage a := (B.stk false a h).2

theorem sp64 (B : Base S env L lo sp ret sec lib reason file line) :
    (sp - 64#64).toNat = sp.toNat - 64 := by
  have := B.loLe
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem frame_stk (B : Base S env L lo sp ret sec lib reason file line) {a : BitVec 64}
    (h : InRange (sp - 64#64) 64 a) : stackBelow lo sp a := by
  have := B.sp64; have := B.loLe
  unfold InRange at h; unfold stackBelow; omega

theorem below_sub (B : Base S env L lo sp ret sec lib reason file line) {a : BitVec 64}
    (h : stackBelow lo (sp - 64#64) a) : stackBelow lo sp a := by
  have := B.sp64
  unfold stackBelow at *; omega

theorem below_frame (B : Base S env L lo sp ret sec lib reason file line) {a : BitVec 64}
    (h : stackBelow lo (sp - 64#64) a) : ¬ InRange (sp - 64#64) 64 a := by
  have := B.sp64
  unfold stackBelow at h; unfold InRange; omega

theorem hqS (B : Base S env L lo sp ret sec lib reason file line) :
    ∀ b, qcode ((S b).regs.read 30) = false := fun b => by
  show qcode ((S b).regs.read 30#5) = false; rw [B.x30 b]; exact B.hq

theorem envOk {U : Bool → State} (B : Base S env L lo sp ret sec lib reason file line)
    (h : ∀ b, EnvKept (S b) (U b)) (b : Bool) : EnvOk (U b) := by
  exact envOk_of_kept (B.envok b) (h b)

/-- No image byte is secret. -/
theorem img_pub (B : Base S env L lo sp ret sec lib reason file line) {a : BitVec 64}
    (h : InImage a) : ¬ (SetTL.sig sec lo sp).mem a := by
  rintro (hs | hs)
  · rcases B.secm a hs with h1 | h1
    · exact B.live a h1 h
    · exact env.others_offImage a h1 h
  · exact B.stk_img hs h

end Base

theorem sig_0 (B : Base S env L lo sp ret sec lib reason file line) :
    ¬ (SetTL.sig sec lo sp).regs 0#5 := by
  rintro (h | h)
  · exact B.sreg 0#5 (by decide) h
  · exact h.2 rfl

theorem sig_30 (B : Base S env L lo sp ret sec lib reason file line) :
    ¬ (SetTL.sig sec lo sp).regs 30#5 := by
  rintro (h | h)
  · exact B.s30 h
  · exact absurd h.1 (by decide)

theorem sig_hi {i : BitVec 5} (h : 18 < i.toNat) (hs : ¬ sec.regs i) :
    ¬ (SetTL.sig sec lo sp).regs i := by
  rintro (h' | h')
  · exact hs h'
  · omega

/-- Register, flag and `pc` updates keep `Mid`. -/
theorem mid_upd (hm : Mid S env L lo sp ret sec lib reason file line U) (R : Bool → RegFile)
    (P : Bool → PState) (pc : BitVec 64)
    (hR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 →
      (R b).read i = (U b).regs.read i)
    (hRl : ∀ i, ¬ (SetTL.sig sec lo sp).regs i → (R false).read i = (R true).read i) :
    Mid S env L lo sp ret sec lib reason file line
      (fun b => { U b with regs := R b, pstate := P b, pc := pc }) := by
  obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hm.low
  refine ⟨fun b => hm.good b, fun b => hm.img b, fun b => hm.ek b, fun b => hm.fr b,
    fun b => hm.pk b, ⟨hRl, lvl, lvh, fun h => absurd trivial h, lperm, lvm, lmem, lsp, rfl, ltp,
      lfpsr, ldit, lexcl, lst, los⟩, fun b => hm.spEq b, fun b => hm.vlo b, fun b => hm.os b,
    fun b => hm.frame b, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b i h1 h2 => ?_,
    fun b => ?_⟩
  · show (R b).read 19#5 = _
    rw [hR b 19#5 (by decide) (by decide) (by decide)]; exact hm.r19 b
  · show (R b).read 20#5 = _
    rw [hR b 20#5 (by decide) (by decide) (by decide)]; exact hm.r20 b
  · show (R b).read 21#5 = _
    rw [hR b 21#5 (by decide) (by decide) (by decide)]; exact hm.r21 b
  · show (R b).read 22#5 = _
    rw [hR b 22#5 (by decide) (by decide) (by decide)]; exact hm.r22 b
  · show (R b).read i = _
    rw [hR b i (by omega) (by omega) (by intro e; subst e; simp at h1)]; exact hm.r24 b i h1 h2
  · show (R b).read 29#5 = _
    rw [hR b 29#5 (by decide) (by decide) (by decide)]; exact hm.r29 b

theorem lock_facts {a : BitVec 64} (h : InRange 0x1011058#64 12 a) :
    ErrStatic a ∧ ¬ InRange tdTsdAddr 8 a ∧ ¬ TLOut a ∧ InImage a := by
  simp only [ErrStatic, TLOut, KeyBytes, InRange, InImage, tlOnceAddr, keysAddr, nextKeyAddr,
    keyLockAddr, tdTsdAddr, bsslThreadLocalAddr, muslTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *
  omega

theorem tlOut_facts {a : BitVec 64} (h : TLOut a) :
    ErrStatic a ∧ InImage a ∧ ¬ HeapStatic a ∧ ¬ FrozenStatic a :=
  ⟨tlOut_errStatic h, errStatic_image (tlOut_errStatic h),
    fun h' => (SetTL.errStatic_facts (tlOut_errStatic h)).2.1 h', fun h' => frozen_not_tlOut h' h⟩

set_option maxHeartbeats 4000000 in
/-- The prologue and `CRYPTO_get_thread_local(0)` (returns 0). -/
theorem segPro (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (B : Base S env L lo sp ret sec lib reason file line) {R bb nn tt : Nat}
    (hinv : ∀ b, HInv env L R bb nn tt (S b))
    (h : ∀ T, Mid S env L lo sp ret sec lib reason file line T → (∀ b, (T b).pc = 0x1004f64#64) →
      (∀ b, (T b).regs.read 0#5 = 0#64) → (∀ b, SetTL.Init (T b).mem) →
      (∀ b, HInv env L R bb nn tt (T b)) → Reach k S T Q) :
    Reach k S S Q := by
  have hg : Good S := fun b => ⟨code_of_loaded (B.img b), B.run b, B.dit b⟩
  have hqS := B.hqS
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (S b).regs.read 30 :=
    fun pc h b => ne_ra (hqS b) h
  have hlo : lo.toNat + 128 ≤ sp.toNat := by have := B.loLe; omega
  obtain ⟨spa, hspa⟩ : ∃ spa, spa = sp - 64#64 := ⟨_, rfl⟩
  have spaN : spa.toNat = sp.toNat - 64 := by rw [hspa]; exact B.sp64
  have hF : spa.toNat + 64 < 2 ^ 64 := by have := B.sp48; omega
  have espa : sp + 0xffffffffffffffc0#64 = spa := by rw [hspa]; bv_omega
  have alspa : (spa &&& 0xf#64 == 0#64) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,
      show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, spaN]
    have := B.al; have := B.loLe
    simp only [BitVec.toNat_ofNat]
    omega
  have frS : ∀ a, InRange spa 64 a → stackBelow lo sp a := fun a ha => B.frame_stk (hspa ▸ ha)
  have hA64 : InSet (stackBelow lo sp) spa 64 := fun i hi => frS _ (inRange_add spa 64 i hF hi)
  have sRw : ∀ b x, stackBelow lo sp x → IsRw (S b).mem x := fun b x h => (B.stk b x h).1
  have sub : ∀ (o n : Nat), o + n ≤ 64 → InSet (stackBelow lo sp) (spa + BitVec.ofNat 64 o) n := by
    intro o n h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA64 _ (by omega)
  have i0 : InSet (stackBelow lo sp) spa 8 := fun i hi => hA64 i (by omega)
  have i8 : InSet (stackBelow lo sp) (spa + 8#64) 8 := sub 8 8 (by omega)
  have i16 : InSet (stackBelow lo sp) (spa + 0x10#64) 8 := sub 16 8 (by omega)
  have i32 : InSet (stackBelow lo sp) (spa + 0x20#64) 8 := sub 32 8 (by omega)
  have i40 : InSet (stackBelow lo sp) (spa + 0x20#64 + 8#64) 8 := by
    rw [show spa + 0x20#64 + 8#64 = spa + BitVec.ofNat 64 40 by rw [BitVec.add_assoc]; rfl]
    exact sub 40 8 (by omega)
  have i48 : InSet (stackBelow lo sp) (spa + 0x30#64) 8 := sub 48 8 (by omega)
  have i56 : InSet (stackBelow lo sp) (spa + 0x30#64 + 8#64) 8 := by
    rw [show spa + 0x30#64 + 8#64 = spa + BitVec.ofNat 64 56 by rw [BitVec.add_assoc]; rfl]
    exact sub 56 8 (by omega)
  -- the state at the entry of `CRYPTO_get_thread_local`
  obtain ⟨RG, hRG⟩ : ∃ RG : Bool → RegFile, RG = fun b =>
      (((((((S b).regs.write 21#5 ((BitVec.ofNat 32 lib).setWidth 64)).write 0#5 0#64).write 29#5
        spa).write 22#5 ((BitVec.ofNat 32 reason).setWidth 64)).write 19#5
        ((line.setWidth 32).setWidth 64)).write 20#5 file).write 30#5 0x1004f64#64 := ⟨_, rfl⟩
  suffices hG : Reach k S (fun b => { S b with
      regs := RG b, sp := spa, pc := 0x10066c4#64, mem := proF (S b) spa ret }) Q by
    have start : ∀ b, Inv0 (stackBelow lo sp) (S b).mem (S b).mem :=
      fun b => ⟨(hg b).1, Wrote.refl _ _⟩
    have m1 := fun b => (start b).w64 (sRw b) i0 ((S b).regs.read 29#5)
    have m2 := fun b => (m1 b).w64 (sRw b) i8 ret
    -- stp x29, x30, [sp, #-64]!
    refine stepStpPre 0x1004f38#64 16184 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffc0#64 sp
      (fun b => (S b).regs.read 29#5) (fun _ => ret) rfl rfl (by decide) (by decide) hg B.pc
      (hne _ (by decide)) B.spEq (fun b => ?_)
      (fun b => by rw [espa]; exact (start b).rwN (sRw b) i0)
      (fun b => by rw [espa]; exact (start b).rwN (sRw b) i8) (fun _ => rfl) B.x30 ?_ (by bv_omega)
    · show ((S b).sp &&& 0xf#64 == 0#64) = true
      rw [B.spEq b, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and,
        show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simpa using B.al
    simp only [espa]
    dsimp only [BitVec.reduceAdd]
    have m3 := fun b => (m2 b).w64 (sRw b) i32 ((S b).regs.read 22#5)
    have m4 := fun b => (m3 b).w64 (sRw b) i40 ((S b).regs.read 21#5)
    -- stp x22, x21, [sp, #32]
    refine stepStp 0x1004f3c#64 16188 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x20#64)
      (spa + 0x20#64) (fun b => (S b).regs.read 22#5) (fun b => (S b).regs.read 21#5) rfl rfl
      (by decide) (by decide)
      (fun b => ⟨(m2 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun _ => alspa) (fun _ => rfl) (fun b => (m2 b).rwN (sRw b) i32)
      (fun b => (m2 b).rwN (sRw b) i40) (fun _ => rfl) (fun _ => rfl) ?_
    dsimp only [BitVec.reduceAdd]
    -- mov w21, w0
    refine stepA 0x1004f40#64 16192 (.logicalShift .W32 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0)
      (fun _ s => { s with
        regs := s.regs.write 21#5 ((BitVec.ofNat 32 lib).setWidth 64), pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨(m4 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun b => ?_) ?_
    · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
        evalLogical, shiftVal, shift32, B.w0 b]
    dsimp only [BitVec.reduceAdd]
    -- mov w0, wzr
    refine stepA 0x1004f44#64 16196 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
      (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨(m4 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun b => ?_) ?_
    · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
        evalLogical, shiftVal, shift32]
    dsimp only [BitVec.reduceAdd]
    have m5 := fun b => (m4 b).w64 (sRw b) i16 ((S b).regs.read 23#5)
    -- str x23, [sp, #16]
    refine stepStr 0x1004f48#64 16200 .X64 (.gpr 23#5) (.Offset .sp 0x10#64) (spa + 0x10#64)
      (fun b => (S b).regs.read 23#5) rfl rfl (by decide) (by decide)
      (fun b => ⟨(m4 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun _ => alspa) (fun _ => rfl) (fun b => (m4 b).rwN (sRw b) i16)
      (fun b => by simp [CpuState.readReg64, rd_write]) ?_
    dsimp only [BitVec.reduceAdd, Mem.writeSized]
    -- mov x29, sp
    refine stepA 0x1004f4c#64 16204 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
      (fun _ s => { s with regs := s.regs.write 29#5 spa, pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨(m5 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun b => ?_) ?_
    · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg64, evalAddSub,
        AddWithCarry64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
      try bv_omega
    dsimp only [BitVec.reduceAdd]
    -- mov w22, w2
    refine stepA 0x1004f50#64 16208 (.logicalShift .W32 .ORR (.gpr 22#5) .xzr (.gpr 2#5) .LSL 0)
      (fun _ s => { s with
        regs := s.regs.write 22#5 ((BitVec.ofNat 32 reason).setWidth 64), pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨(m5 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun b => ?_) ?_
    · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
        evalLogical, shiftVal, shift32, rd_write, B.w2 b]
    dsimp only [BitVec.reduceAdd]
    have m6 := fun b => (m5 b).w64 (sRw b) i48 ((S b).regs.read 20#5)
    have m7 := fun b => (m6 b).w64 (sRw b) i56 ((S b).regs.read 19#5)
    -- stp x20, x19, [sp, #48]
    refine stepStp 0x1004f54#64 16212 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x30#64)
      (spa + 0x30#64) (fun b => (S b).regs.read 20#5) (fun b => (S b).regs.read 19#5) rfl rfl
      (by decide) (by decide)
      (fun b => ⟨(m5 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun _ => alspa) (fun _ => rfl) (fun b => (m5 b).rwN (sRw b) i48)
      (fun b => (m5 b).rwN (sRw b) i56) (fun b => by simp [CpuState.readReg64, rd_write])
      (fun b => by simp [CpuState.readReg64, rd_write]) ?_
    dsimp only [BitVec.reduceAdd]
    -- mov w19, w4
    refine stepA 0x1004f58#64 16216 (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 4#5) .LSL 0)
      (fun _ s => { s with
        regs := s.regs.write 19#5 ((line.setWidth 32).setWidth 64), pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨(m7 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun b => ?_) ?_
    · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
        evalLogical, shiftVal, shift32, rd_write, B.x4 b]
    dsimp only [BitVec.reduceAdd]
    -- mov x20, x3
    refine stepA 0x1004f5c#64 16220 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 3#5) .LSL 0)
      (fun _ s => { s with regs := s.regs.write 20#5 file, pc := s.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨(m7 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun b => ?_) ?_
    · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
        CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
        rd_write, B.x3 b]
    dsimp only [BitVec.reduceAdd]
    -- bl CRYPTO_get_thread_local
    refine stepA 0x1004f60#64 16224 (.bl 0x1764#64)
      (fun _ s => { s with regs := s.regs.write 30#5 0x1004f64#64, pc := 0x10066c4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨(m7 b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun b => rfl) ?_
    rw [hRG] at hG
    exact hG
  -- facts about the state at the entry of `CRYPTO_get_thread_local`
  have w : ∀ b, Wrote (InRange spa 64) (S b).mem (proF (S b) spa ret) := fun b =>
    proF_wrote (S b) ret hF (fun i hi => sRw b _ (hA64 i hi))
  have imgG : ∀ b, ImageLoaded ({ S b with
      regs := RG b, sp := spa, pc := 0x10066c4#64, mem := proF (S b) spa ret }) := fun b =>
    imageLoaded_of (B.img b) (w b) (fun x hx hgt => B.stk_img (frS x hx) (got_image hgt))
      (fun x hx => sRw b x (frS x hx))
  have ekG : ∀ b, EnvKept (S b) ({ S b with
      regs := RG b, sp := spa, pc := 0x10066c4#64, mem := proF (S b) spa ret }) := fun b =>
    envKept_of_wrote (w b) (fun a ha => B.stk_img (frS a ha)) rfl
  have rG : ∀ b (i : BitVec 5), (RG b).read i =
      if i = 30#5 then 0x1004f64#64 else if i = 20#5 then file
      else if i = 19#5 then (line.setWidth 32).setWidth 64
      else if i = 22#5 then (BitVec.ofNat 32 reason).setWidth 64 else if i = 29#5 then spa
      else if i = 0#5 then 0#64 else if i = 21#5 then (BitVec.ofNat 32 lib).setWidth 64
      else (S b).regs.read i := fun b i => by rw [hRG]; simp only [rd_write]
  obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := B.low
  have lowG : LowEq (SetTL.sig sec lo sp)
      ({ S false with
        regs := RG false, sp := spa, pc := 0x10066c4#64, mem := proF (S false) spa ret })
      ({ S true with
        regs := RG true, sp := spa, pc := 0x10066c4#64, mem := proF (S true) spa ret }) := by
    refine ⟨fun i hi => ?_, fun i hi => lvl i (fun h' => hi (Or.inl h')),
      fun i hi => absurd trivial hi, fun h' => absurd trivial h', fun a => ?_, fun a => ?_,
      fun a ha => ?_, rfl, rfl, ltp, lfpsr, ldit, lexcl, lst, los⟩
    · show (RG false).read i = (RG true).read i
      rw [rG, rG]
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      exact lr i (fun h' => hi (Or.inl h'))
    · show (proF (S false) spa ret).perm a = (proF (S true) spa ret).perm a
      rw [(w false).perm, (w true).perm]; exact lperm a
    · show (proF (S false) spa ret).vmMeta a = (proF (S true) spa ret).vmMeta a
      rw [(w false).vm, (w true).vm]; exact lvm a
    · show (proF (S false) spa ret).read8 a = (proF (S true) spa ret).read8 a
      have hn : ¬ InRange spa 64 a := fun h' => ha (Or.inr (frS a h'))
      rw [(w false).rd a hn, (w true).rd a hn]
      exact lmem a (fun h' => ha (Or.inl h'))
  have hsE : ∀ a, ErrStatic a → ¬ (SetTL.sig sec lo sp).mem a :=
    fun a ha => B.img_pub (errStatic_image ha)
  refine getTL_first hP spa lo 0x1004f64#64 (SetTL.sig sec lo sp)
    (fun b => ⟨code_of_loaded (imgG b), B.run b, B.dit b⟩) hqS (fun _ => rfl) (fun _ => rfl)
    (by rw [spaN]; have := B.al; have := B.loLe; omega) (fun b => B.envOk ekG b) imgG
    (fun b => ⟨by show lo.toNat + 1056 ≤ spa.toNat; rw [spaN]; have := B.loLe; omega,
      by show spa.toNat ≤ 2 ^ 48; rw [spaN]; have := B.sp48; omega, fun a ha => ?_⟩)
    (fun b => by show ((RG b).read 0#5).setWidth 32 = 0#32; rw [rG]; rfl)
    (fun b => by show (RG b).read 30#5 = _; rw [rG]; rfl)
    (fun b => errZero_congr (s := S b) (fun a ha => (w b).rd a
      (fun h' => B.stk_img (frS a h') (errStatic_image ha))) (B.zero b))
    lowG hsE (fun T hT => ?_)
  · have hs : stackBelow lo sp a := by
      have : stackBelow lo spa a := ha
      unfold stackBelow at *; omega
    exact ⟨(w b).isRw (sRw b a hs), B.stk_img hs⟩
  -- after the call
  have ntl : ∀ a, InRange spa 64 a → ¬ TLOut a := fun a ha h' =>
    B.stk_img (frS a ha) (tlOut_facts h').2.1
  have nbl : ∀ a, InRange spa 64 a → ¬ stackBelow lo spa a := fun a ha h' => by
    unfold InRange at ha; unfold stackBelow at h'; omega
  have bsub : ∀ a, stackBelow lo spa a → stackBelow lo sp a := fun a h' => by
    unfold stackBelow at *; omega
  -- bytes outside the frame, `TLOut` and the stack are those of the entry
  have same : ∀ b a, ¬ TLOut a → ¬ stackBelow lo sp a → (T b).mem.read8 a = (S b).mem.read8 a :=
    fun b a h1 h2 => (hT.frame b a h1 (fun h' => h2 (bsub a h'))).trans
      ((w b).rd a (fun h' => h2 (frS a h')))
  have hmid : Mid S env L lo sp ret sec lib reason file line T := by
    refine ⟨fun b => ⟨code_of_loaded (hT.il b), hT.run b, (hT.dit b).trans (B.dit b)⟩, hT.il,
      fun b => Ossl.envKept_trans' (ekG b) (hT.env b), fun b a ha => ?_,
      fun b a _ => ?_, Ossl.lowEq_mono hT.low (SetTL.sub_after (SetTL.sub_refl _)
        (by rw [spaN]; omega)), fun b => (hT.spv b).trans hspa,
      fun b i h1 h2 => hT.vsaved b i h1 h2, fun b => SetTL.osKept_of_eq (hT.os b),
      fun b a ha => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b i h1 h2 => ?_,
      fun b => ?_⟩
    · obtain ⟨p1, v1⟩ := hT.perm b a
      refine ⟨p1.trans ((w b).perm a), v1.trans ((w b).vm a), same b a ?_ ?_⟩
      · exact fun h' => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlOut_facts h').1)))))
      · exact fun h' => ha (Or.inr (Or.inr (Or.inl h')))
    · obtain ⟨p1, v1⟩ := hT.perm b a
      exact ⟨p1.trans ((w b).perm a), v1.trans ((w b).vm a)⟩
    · rw [← hspa] at ha ⊢
      exact hT.frame b a (ntl a ha) (nbl a ha)
    · rw [hT.saved b _ (by decide) (by decide)]; show (RG b).read _ = _; rw [rG]; rfl
    · rw [hT.saved b _ (by decide) (by decide)]; show (RG b).read _ = _; rw [rG]; rfl
    · rw [hT.saved b _ (by decide) (by decide)]; show (RG b).read _ = _; rw [rG]; rfl
    · rw [hT.saved b _ (by decide) (by decide)]; show (RG b).read _ = _; rw [rG]; rfl
    · rw [hT.saved b _ (by omega) (by omega)]; show (RG b).read _ = _; rw [rG]
      have hn : ∀ j : BitVec 5, j.toNat ≤ 23 ∨ 29 ≤ j.toNat → i ≠ j := fun j hj e => by
        subst e; omega
      rw [if_neg (hn _ (by decide)), if_neg (hn _ (by decide)), if_neg (hn _ (by decide)),
        if_neg (hn _ (by decide)), if_neg (hn _ (by decide)), if_neg (hn _ (by decide)),
        if_neg (hn _ (by decide))]
    · rw [hT.saved b _ (by decide) (by decide)]; show (RG b).read _ = _; rw [rG]; exact hspa
  refine h T hmid hT.pc hT.x0 (fun b => ⟨hT.once b, hT.created b, hT.key b, hT.tsd b, hT.tsd0 b,
    fun a ha => ?_⟩) (fun b => ?_)
  · obtain ⟨e1, e2, e3, e4⟩ := lock_facts ha
    rw [same b a e3 (fun h' => B.stk_img h' e4)]
    exact (B.zero b).1 a e1 e2
  · refine hH.frame env L R bb nn tt (S b) (T b) (hinv b) ⟨fun a => ?_, fun a h1 h2 h3 => ?_,
      ?_, ?_, ?_, ?_⟩
    · obtain ⟨p1, v1⟩ := hT.perm b a
      exact ⟨p1.trans ((w b).perm a), v1.trans ((w b).vm a)⟩
    · refine same b a (fun h' => ?_) (fun h' => h2 (B.oth a h'))
      obtain ⟨-, f2, f3, f4⟩ := tlOut_facts h'
      rcases h3 with h3 | h3 | h3
      · exact h3 f2
      · exact f3 h3
      · exact f4 h3
    · show (T b).os.brk = (S b).os.brk; rw [hT.os b]
    · show (T b).os.brkStart = (S b).os.brkStart; rw [hT.os b]
    · show (T b).os.physMemAvail = (S b).os.physMemAvail; rw [hT.os b]
    · exact hT.tp b

theorem site_calloc : (0x1004ff0#64 : BitVec 64) ∈ returnSites callocAddr := by decide +kernel

theorem sp_frame (B : Base S env L lo sp ret sec lib reason file line)
    (hm : Mid S env L lo sp ret sec lib reason file line U) :
    ∀ b, (U b).sp.toNat < (S b).sp.toNat := by
  intro b
  rw [hm.spEq b, B.sp64, B.spEq b]
  have := B.loLe; omega

theorem sp_al (B : Base S env L lo sp ret sec lib reason file line)
    (hm : Mid S env L lo sp ret sec lib reason file line U) :
    ∀ b, (U b).sp.toNat % 16 = 0 := by
  intro b
  rw [hm.spEq b, B.sp64]
  have := B.al; have := B.loLe; omega

theorem sig1_0 (B : Base S env L lo sp ret sec lib reason file line) :
    ¬ (SetTL.sig1 sec lo sp).regs 0#5 := fun h => sig_0 B h.1

theorem sig1_30 (B : Base S env L lo sp ret sec lib reason file line) :
    ¬ (SetTL.sig1 sec lo sp).regs 30#5 := fun h => sig_30 B h.1

theorem mpc_eq : mallocPhysCost 40 = mallocPhysCost 400 := by decide
theorem mcc_eq : mapCountCost 40 = mapCountCost 400 := by decide
theorem mbc_eq : mapByteCost 40 = mapByteCost 400 := by decide

set_option maxHeartbeats 2000000 in
/-- `mov x23, x0`, `cbz x0` (taken), `calloc(1, 400)`. -/
theorem segCalloc (hH : HeapOk_v2 (kernelProgram k) HInv)
    (B : Base S env L lo sp ret sec lib reason file line)
    (hm : Mid S env L lo sp ret sec lib reason file line U) {R bb nn tt : Nat}
    (hpc : ∀ b, (U b).pc = 0x1004f64#64) (h0 : ∀ b, (U b).regs.read 0#5 = 0#64)
    (hI : ∀ b, SetTL.Init (U b).mem) (hinv : ∀ b, HInv env L R bb nn tt (U b))
    (hR : 400 ≤ R) (hb : mallocPhysCost 400 ≤ bb) (hn : mapCountCost 400 ≤ nn)
    (ht : mapByteCost 400 ≤ tt)
    (h : ∀ (T : Bool → State) (st : BitVec 64), Mid S env L lo sp ret sec lib reason file line T →
      (∀ b, (T b).pc = 0x1004ff0#64) → (∀ b, (T b).regs.read 0#5 = st) →
      (∀ b, FreshBlock env.others L (T b).mem st 400) →
      (∀ b a, InRange st 400 a → (T b).mem.read8 a = 0#8) →
      (∀ b, HInv env (L ++ [(st, 400)]) R (bb - mallocPhysCost 400) (nn - mapCountCost 400)
        (tt - mapByteCost 400) (T b)) →
      (∀ b, SetTL.Init (T b).mem) → Reach k S T Q) :
    Reach k S U Q := by
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (S b).regs.read 30 :=
    fun pc h b => ne_ra (B.hqS b) h
  -- mov x23, x0
  refine stepA 0x1004f64#64 16228 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 23#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good hpc
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      h0 b]
  simp only [hpc]
  dsimp only [BitVec.reduceAdd]
  -- cbz x0 (taken)
  refine stepA 0x1004f68#64 16232 (.cbz .W64 false (.gpr 0#5) 0x7c#64)
    (fun _ s => { s with pc := 0x1004fe4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, rd_write, h0 b, CpuState.setPC]
  -- mov w0, #1; mov w1, #400
  refine stepA 0x1004fe4#64 16356 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun _ s => { s with regs := s.regs.write 0#5 1#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004fe8#64 16360 (.moveWide .W32 .MOVZ (.gpr 1#5) 0x190#16 0)
    (fun _ s => { s with regs := s.regs.write 1#5 400#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  -- bl calloc
  refine stepA 0x1004fec#64 16364 (.bl 0x624c#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004ff0#64, pc := 0x100b238#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good
    (fun _ => rfl) (hne _ (by decide)) (fun b => rfl) ?_
  have hmc := mid_upd hm
    (fun b => ((((U b).regs.write 23#5 0#64).write 0#5 1#64).write 1#5 400#64).write 30#5
      0x1004ff0#64)
    (fun b => (U b).pstate) 0x100b238#64
    (fun b i h1 h2 h3 => by
      simp only [rd_write]
      rw [if_neg (by intro e; subst e; simp at h2), if_neg (by intro e; subst e; simp at h1),
        if_neg (by intro e; subst e; simp at h1), if_neg h3])
    (SetTL.lw (SetTL.lw (SetTL.lw (SetTL.lw hm.low.1 _ _) _ _) _ _) _ _)
  -- the call
  have hc := hH.calloc env
  unfold CtCall at hc
  let p : HeapArgs := ⟨SetTL.sig1 sec lo sp, L, R, bb, nn, tt, 1, 400, 0, lo⟩
  refine err_reach_call hc p (fun _ => rfl) (fun b => (hmc.good b).2.1) hmc.img
    (SetTL.not_stop (entry := callocAddr) (r := 0x1004ff0#64) (fun b => (hmc.good b).2.1)
      (fun _ => rfl) (fun b => by simp [rd_write]) (by decide))
    (fun b => ⟨B.envOk hmc.ek b, (hmc.good b).2.2, sp_al B hmc b,
      by simp [rd_write, site_calloc],
      ⟨hH.frame env L R bb nn tt (U b) _ (hinv b) ⟨fun a => ⟨rfl, rfl⟩, fun a _ _ _ => rfl, rfl,
        rfl, rfl, rfl⟩, fun a ha => ?_, sig1_0 B, sig1_30 B, ⟨?_, ?_, fun a ha => ?_⟩, fun a ha => ?_⟩,
      by simp [rd_write]; rfl, fun h' => h'.2 rfl, by simp [rd_write]; rfl,
      (show (1 : Nat) < 2 ^ 64 by decide), (show (400 : Nat) < 2 ^ 64 by decide),
      (show 1 ≤ 1 * 400 by decide), (show 1 * 400 ≤ R by omega),
      (show mallocPhysCost (1 * 400) ≤ bb from hb), (show mapCountCost (1 * 400) ≤ nn from hn),
      (show mapByteCost (1 * 400) ≤ tt from ht)⟩)
    (SetTL.low_sig1 hmc.low (by simp [rd_write])) (sp_frame B hmc) (fun b w s' hp => hp.1.1.1)
    (fun T w hcs hil hlw hpost => ?_)
  · rcases ha with ha | ha
    · exact B.secm a ha
    · exact Or.inr (B.oth a ha)
  · show lo.toNat + 8192 ≤ (U b).sp.toNat
    rw [hm.spEq b, B.sp64]; have := B.loLe; omega
  · show (U b).sp.toNat ≤ 2 ^ 48
    rw [hm.spEq b, B.sp64]; have := B.sp48; omega
  · change stackBelow lo (U b).sp a at ha
    rw [hm.spEq b] at ha
    have hs := B.below_sub ha
    exact ⟨isRw_congr (hm.pk b a (Or.inl (B.oth a hs))) (B.stk b a hs).1, B.stk_img hs⟩
  · change stackBelow lo (U b).sp a at ha
    rw [hm.spEq b] at ha
    exact B.oth a (B.below_sub ha)
  -- after the call
  have abi := fun b => (hpost b).2.2.1.1
  have mf : ∀ b a, ¬ Fp env L lo sp a → (T b).mem.perm a = (U b).mem.perm a ∧
      (T b).mem.vmMeta a = (U b).mem.vmMeta a ∧ (T b).mem.read8 a = (U b).mem.read8 a := by
    intro b a ha
    refine (hpost b).2.2.1.2.1 a ?_
    rintro (h' | h' | h' | h' | h')
    · exact ha (Or.inl h')
    · exact ha (Or.inr (Or.inl h'))
    · change stackBelow lo (U b).sp a at h'
      rw [hm.spEq b] at h'; exact ha (Or.inr (Or.inr (Or.inl (B.below_sub h'))))
    · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · exact h'
  have mfr : ∀ b a, env.others a → ¬ stackBelow lo (sp - 64#64) a →
      (T b).mem.read8 a = (U b).mem.read8 a := by
    intro b a ho hb'
    refine ((hpost b).2.2.1.2.1 a ?_).2.2
    rintro (h' | h' | h' | h' | h')
    · exact h'.2.1 ho
    · exact env.others_offImage a ho (Ossl.heapStatic_image' h')
    · change stackBelow lo (U b).sp a at h'
      rw [hm.spEq b] at h'; exact hb' h'
    · exact env.others_offImage a ho (Ossl.errno_image' h')
    · exact h'
  have pk : ∀ b a, env.others a ∨ InLive L a →
      (T b).mem.perm a = (U b).mem.perm a ∧ (T b).mem.vmMeta a = (U b).mem.vmMeta a := by
    intro b a ha
    refine (hpost b).2.2.1.2.2.1 a ?_
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr ⟨ha, id⟩
  have hos : ∀ b, SetTL.OsKept (U b) (T b) := fun b => by
    obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7⟩ := (hpost b).2.2.1
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have mid : Mid S env L lo sp ret sec lib reason file line T := by
    refine ⟨fun b => ⟨code_of_loaded (hil b), (abi b).1, ((hpost b).2.1).trans (hm.good b).2.2⟩,
      hil, fun b => Ossl.envKept_trans' (hm.ek b) (hpost b).1, fun b a ha => ?_, fun b a ha => ?_,
      ?_, fun b => ?_, fun b i h1 h2 => ?_, fun b => SetTL.osKept_trans (hm.os b) (hos b),
      fun b a ha => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b i h1 h2 => ?_,
      fun b => ?_⟩
    · obtain ⟨p1, v1, r1⟩ := hm.fr b a ha
      obtain ⟨p2, v2, r2⟩ := mf b a ha
      exact ⟨p2.trans p1, v2.trans v1, r2.trans r1⟩
    · obtain ⟨p1, v1⟩ := hm.pk b a ha
      obtain ⟨p2, v2⟩ := pk b a ha
      exact ⟨p2.trans p1, v2.trans v1⟩
    · refine Ossl.lowEq_mono hlw ?_
      exact SetTL.sub_after (SetTL.sub_sig1 sec lo sp)
        (by show (U false).sp.toNat ≤ sp.toNat; rw [hm.spEq false, B.sp64]; omega)
    · rw [(abi b).2.2.1]; exact hm.spEq b
    · rw [(abi b).2.2.2.2 i h1 h2]; exact hm.vlo b i h1 h2
    · rw [mfr b a (B.oth a (B.frame_stk ha)) (fun h' => B.below_frame h' ha)]
      exact hm.frame b a ha
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact (hmc.r19 b)
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact (hmc.r20 b)
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact (hmc.r21 b)
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact (hmc.r22 b)
    · rw [(abi b).2.2.2.1 _ (by omega) (by omega)]; exact hmc.r24 b i h1 h2
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact (hmc.r29 b)
  have stEq : (T true).regs.read 0#5 = (T false).regs.read 0#5 := by
    refine (hlw.1 0#5 ?_).symm
    rintro (h' | h')
    · exact sig1_0 B h'
    · exact h'.2 rfl
  have stB : ∀ b, (T b).regs.read 0#5 = (T false).regs.read 0#5 := by
    intro b; cases b
    · rfl
    · exact stEq
  have stat : ∀ b a, ErrStatic a → (T b).mem.read8 a = (U b).mem.read8 a := by
    intro b a ha
    have e := SetTL.errStatic_facts ha
    refine ((hpost b).2.2.1.2.1 a ?_).2.2
    rintro (h' | h' | h' | h' | h')
    · exact h'.2.2 e.1
    · exact e.2.1 h'
    · change stackBelow lo (U b).sp a at h'
      rw [hm.spEq b] at h'; exact B.stk_img (B.below_sub h') e.1
    · exact e.2.2.1 h'
    · exact h'
  refine h T ((T false).regs.read 0#5) mid (fun b => (abi b).2.1.trans (by simp [rd_write])) stB
    (fun b => ?_) (fun b a ha => ?_) (fun b => ?_) (fun b => ?_)
  · have := (hpost b).2.2.2.1
    rw [show (T b).regs.read 0 = (T false).regs.read 0#5 from stB b] at this
    exact this
  · have := (hpost b).2.2.2.2.1 a
    rw [show (T b).regs.read 0 = (T false).regs.read 0#5 from stB b] at this
    exact this ha
  · have := (hpost b).2.2.2.2.2
    rw [show (T b).regs.read 0 = (T false).regs.read 0#5 from stB b] at this
    exact this
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI b
    refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · rw [read32_congr (P := ErrStatic) (stat b) _ (es_bss _ (by decide) (by decide))]; exact i1
    · rw [read32_congr (P := ErrStatic) (stat b) _ (es_bss _ (by decide) (by decide))]; exact i2
    · rw [read32_congr (P := ErrStatic) (stat b) _ (es_bss _ (by decide) (by decide))]; exact i3
    · rw [read64_congr (P := ErrStatic) (stat b) _ es_tsd]; exact i4
    · rw [read64_congr (P := ErrStatic) (stat b) _ es_musl]; exact i5
    · rw [stat b a (lock_facts ha).1]; exact i6 a ha

/-- The statics `Ready` reads. -/
structure Stat (m : Memory) (st tb : BitVec 64) : Prop where
  once : m.read32 0x1011020#64 = 2#32
  created : m.read32 0x1011024#64 = 1#32
  key : m.read32 0x1011028#64 = 0#32
  tsd : m.read64 tdTsdAddr = muslTsdAddr
  tsd0 : m.read64 muslTsdAddr = tb
  tab0 : m.read64 tb = st

theorem inLive_app {L : Live} {e : BitVec 64 × Nat} {a : BitVec 64} :
    InLive (L ++ [e]) a ↔ InLive L a ∨ InRange e.1 e.2 a := by
  constructor
  · rintro ⟨f, hf, ha⟩
    rcases List.mem_append.1 hf with hf | hf
    · exact Or.inl ⟨f, hf, ha⟩
    · rw [List.mem_singleton] at hf; subst hf; exact Or.inr ha
  · rintro (⟨f, hf, ha⟩ | ha)
    · exact ⟨f, List.mem_append_left _ hf, ha⟩
    · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self _), ha⟩

set_option maxHeartbeats 4000000 in
/-- `cbz x0` (not taken), `CRYPTO_set_thread_local(0, st, err_state_free)` (returns 1),
`cbnz w0` (taken). -/
theorem segSet (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (B : Base S env L lo sp ret sec lib reason file line)
    (hm : Mid S env L lo sp ret sec lib reason file line U) {R bb nn tt : Nat} {st : BitVec 64}
    (hpc : ∀ b, (U b).pc = 0x1004ff0#64) (h0 : ∀ b, (U b).regs.read 0#5 = st)
    (hfst : ∀ b, FreshBlock env.others L (U b).mem st 400)
    (hz : ∀ b a, InRange st 400 a → (U b).mem.read8 a = 0#8)
    (hinv : ∀ b, HInv env (L ++ [(st, 400)]) R bb nn tt (U b))
    (hI : ∀ b, SetTL.Init (U b).mem) (hR : 40 ≤ R) (hb : mallocPhysCost 40 ≤ bb)
    (hn : mapCountCost 40 ≤ nn) (ht : mapByteCost 40 ≤ tt)
    (h : ∀ (W : Bool → State) (tb : BitVec 64), Mid S env L lo sp ret sec lib reason file line W →
      (∀ b, (W b).pc = 0x1004f6c#64) → (∀ b, (W b).regs.read 23#5 = st) →
      (∀ b, FreshBlock env.others L (W b).mem st 400) →
      (∀ b a, InRange st 400 a → (W b).mem.read8 a = 0#8) →
      (∀ b, FreshBlock env.others (L ++ [(st, 400)]) (W b).mem tb 40) →
      (∀ b, HInv env (L ++ [(st, 400)] ++ [(tb, 40)]) R (bb - mallocPhysCost 40)
        (nn - mapCountCost 40) (tt - mapByteCost 40) (W b)) →
      (∀ b, Stat (W b).mem st tb) → Reach k S W Q) :
    Reach k S U Q := by
  have hne : ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (S b).regs.read 30 :=
    fun pc h b => ne_ra (B.hqS b) h
  have stne : st ≠ 0#64 := (hfst false).1
  -- cbz x0 (not taken)
  refine stepA 0x1004ff0#64 16368 (.cbz .W64 false (.gpr 0#5) 0xffffffffffffffe0#64)
    (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good hpc
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, h0 b, beq_false_of_ne stne,
      CpuState.advancePC]
  simp only [hpc]
  dsimp only [BitVec.reduceAdd]
  -- mov x23, x0
  refine stepA 0x1004ff4#64 16372 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 23#5 st, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      h0 b]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004ff8#64 16376 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- adr x2, err_state_free
  refine stepA 0x1004ffc#64 16380 (.adr false (.gpr 2#5) 0x18#64)
    (fun _ s => { s with regs := s.regs.write 2#5 0x1005014#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  -- mov w0, wzr
  refine stepA 0x1005000#64 16384 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32]
  dsimp only [BitVec.reduceAdd]
  -- mov x1, x23
  refine stepA 0x1005004#64 16388 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 23#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 1#5 st, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      rd_write]
  dsimp only [BitVec.reduceAdd]
  -- bl CRYPTO_set_thread_local
  refine stepA 0x1005008#64 16392 (.bl 0x1750#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x100500c#64, pc := 0x1006758#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm.good
    (fun _ => rfl) (hne _ (by decide)) (fun b => rfl) ?_
  have hmc := mid_upd hm
    (fun b => (((((U b).regs.write 23#5 st).write 2#5 0x1005014#64).write 0#5 0#64).write 1#5
      st).write 30#5 0x100500c#64)
    (fun b => (U b).pstate) 0x1006758#64
    (fun b i h1 h2 h3 => by
      simp only [rd_write]
      rw [if_neg (by intro e; subst e; simp at h2), if_neg (by intro e; subst e; simp at h1),
        if_neg (by intro e; subst e; simp at h1), if_neg (by intro e; subst e; simp at h1),
        if_neg h3])
    (SetTL.lw (SetTL.lw (SetTL.lw (SetTL.lw (SetTL.lw hm.low.1 _ _) _ _) _ _) _ _) _ _)
  have spaN := B.sp64
  have hstkV : ∀ b a, stackBelow lo (sp - 64#64) a → IsRw (U b).mem a ∧ ¬ InImage a := by
    intro b a ha
    have hs := B.below_sub ha
    exact ⟨isRw_congr (hm.pk b a (Or.inl (B.oth a hs))) (B.stk b a hs).1, B.stk_img hs⟩
  refine setTL_first hP hH env (L ++ [(st, 400)]) lo (sp - 64#64) st 0x1005014#64 0x100500c#64
    (SetTL.sig sec lo sp) R bb nn tt (fun b => (hmc.good b).2.1) (fun b => (hmc.good b).2.2)
    hmc.img (fun b => B.envOk hmc.ek b) (fun _ => rfl) hmc.spEq
    (by rw [spaN]; have := B.al; have := B.loLe; omega) (by rw [spaN]; have := B.loLe; omega)
    (by rw [spaN]; have := B.sp48; omega) hstkV (fun a ha => B.oth a (B.below_sub ha))
    (fun a ha => ?_) (sig_0 B) (sig_30 B) hmc.low (fun b => by simp [rd_write])
    (fun b => by simp [rd_write]) (fun b => by simp [rd_write]) (fun b => by simp [rd_write])
    (fun b => by rw [B.spEq b, spaN]; omega)
    (fun b => by
      show ¬ (_ ≤ ((S b).regs.read 30#5).toNat ∧ ((S b).regs.read 30#5).toNat < _)
      rw [B.x30 b]; exact B.hra)
    hI (fun b => hH.frame env _ R bb nn tt (U b) _ (hinv b)
      ⟨fun a => ⟨rfl, rfl⟩, fun a _ _ _ => rfl, rfl, rfl, rfl, rfl⟩) hR hb hn ht
    (fun T tb hd => ?_)
  · rcases ha with ha | ha
    · rcases B.secm a ha with h' | h'
      · exact Or.inl (inLive_app.2 (Or.inl h'))
      · exact Or.inr h'
    · exact Or.inr (B.oth a ha)
  -- after the call: `cbnz w0` (taken)
  have abi := hd.abi
  have hpcT : ∀ b, (T b).pc = 0x100500c#64 := fun b => (abi b).2.1.trans (by simp [rd_write])
  refine stepA 0x100500c#64 16396 (.cbz .W32 true (.gpr 0#5) 0xffffffffffffff60#64)
    (fun _ s => { s with pc := 0x1004f6c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_of_loaded (hd.img b), (abi b).1, (hd.dit b).trans (hmc.good b).2.2⟩)
    hpcT (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hd.x0 b,
      CpuState.setPC, hpcT b]
  -- the invariant at the return
  have fpI : ∀ b a, ¬ Fp env L lo sp a →
      ¬ SetTL.Fp env (L ++ [(st, 400)]) lo (U b).sp a := by
    intro b a ha
    rintro (h' | h' | h' | h' | h')
    · exact ha (Or.inl ⟨fun h2 => h'.1 (inLive_app.2 (Or.inl h2)), h'.2⟩)
    · exact ha (Or.inr (Or.inl h'))
    · rw [hm.spEq b] at h'; exact ha (Or.inr (Or.inr (Or.inl (B.below_sub h'))))
    · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (SetTL.setW_facts h').1)))))
  have stIn : ∀ a, InRange st 400 a → InLive (L ++ [(st, 400)]) a :=
    fun a ha => inLive_app.2 (Or.inr ha)
  have stI : ∀ b a, InRange st 400 a → (T b).mem.perm a = (U b).mem.perm a ∧
      (T b).mem.vmMeta a = (U b).mem.vmMeta a ∧ (T b).mem.read8 a = (U b).mem.read8 a := by
    intro b a ha
    refine hd.fr b a ?_
    obtain ⟨-, -, -, -, f⟩ := hfst b
    obtain ⟨-, -, fo, fi⟩ := f a ha
    rintro (h' | h' | h' | h' | h')
    · exact h'.1 (stIn a ha)
    · exact fi (Ossl.heapStatic_image' h')
    · change stackBelow lo (U b).sp a at h'
      rw [hm.spEq b] at h'; exact fo (B.oth a (B.below_sub h'))
    · exact fi (Ossl.errno_image' h')
    · exact fi (SetTL.setW_facts h').2.2.2.1
  have mid : Mid S env L lo sp ret sec lib reason file line
      (fun b => { T b with pc := 0x1004f6c#64 }) := by
    refine ⟨fun b => ⟨code_of_loaded (hd.img b), (abi b).1, (hd.dit b).trans (hmc.good b).2.2⟩,
      fun b => hd.img b, fun b => Ossl.envKept_trans' (hmc.ek b) (hd.ek b), fun b a ha => ?_,
      fun b a ha => ?_, ?_, fun b => ?_, fun b i h1 h2 => ?_,
      fun b => SetTL.osKept_trans (hmc.os b) (hd.os b), fun b a ha => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b i h1 h2 => ?_, fun b => ?_⟩
    · obtain ⟨p1, v1, r1⟩ := hmc.fr b a ha
      obtain ⟨p2, v2, r2⟩ := hd.fr b a (fpI b a ha)
      exact ⟨p2.trans p1, v2.trans v1, r2.trans r1⟩
    · obtain ⟨p1, v1⟩ := hmc.pk b a ha
      obtain ⟨p2, v2⟩ := hd.pk b a (by
        rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr (inLive_app.2 (Or.inl ha)))
      exact ⟨p2.trans p1, v2.trans v1⟩
    · obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
        Ossl.lowEq_mono hd.low (SetTL.sub_after (SetTL.sub_refl _) (by rw [spaN]; omega))
      exact ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, rfl, ltp, lfpsr, ldit, lexcl, lst, los⟩
    · show (T b).sp = _
      rw [(abi b).2.2.1]; exact hmc.spEq b
    · show ((T b).vregs.read i).extractLsb' 0 64 = _
      rw [(abi b).2.2.2.2 i h1 h2]; exact hmc.vlo b i h1 h2
    · show (T b).mem.read8 a = _
      have hfo := B.oth a (B.frame_stk ha)
      rw [(hd.fr b a (by
        rintro (h' | h' | h' | h' | h')
        · exact h'.2.1 hfo
        · exact env.others_offImage a hfo (Ossl.heapStatic_image' h')
        · change stackBelow lo (U b).sp a at h'
          rw [hm.spEq b] at h'; exact B.below_frame h' ha
        · exact env.others_offImage a hfo (Ossl.errno_image' h')
        · exact env.others_offImage a hfo (SetTL.setW_facts h').2.2.2.1)).2.2]
      exact hmc.frame b a ha
    · show (T b).regs.read 19#5 = _
      rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hmc.r19 b
    · show (T b).regs.read 20#5 = _
      rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hmc.r20 b
    · show (T b).regs.read 21#5 = _
      rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hmc.r21 b
    · show (T b).regs.read 22#5 = _
      rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hmc.r22 b
    · show (T b).regs.read i = _
      rw [(abi b).2.2.2.1 _ (by omega) (by omega)]; exact hmc.r24 b i h1 h2
    · show (T b).regs.read 29#5 = _
      rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hmc.r29 b
  refine h _ tb mid (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b a ha => ?_)
    (fun b => hd.fresh b) (fun b => ?_) (fun b => ⟨hd.once b, hd.created b, hd.key b, hd.tsd b,
      hd.tsd0 b, hd.tab0 b⟩)
  · show (T b).regs.read 23#5 = st
    rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; simp [rd_write]
  · obtain ⟨f1, f0, f2, f3, f⟩ := hfst b
    refine ⟨f1, f0, f2, f3, fun a ha => ?_⟩
    obtain ⟨g1, g2, g3, g4⟩ := f a ha
    obtain ⟨p1, v1, -⟩ := stI b a ha
    exact ⟨isRw_congr ⟨p1, v1⟩ g1, g2, g3, g4⟩
  · show (T b).mem.read8 a = 0#8
    rw [(stI b a ha).2.2]; exact hz b a ha
  · exact hH.frame env _ R _ _ _ (T b) _ (hd.hinv b)
      ⟨fun a => ⟨rfl, rfl⟩, fun a _ _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem zero32 {m : Memory} {x : BitVec 64} (h : ∀ i, i < 4 → m.read8 (x + BitVec.ofNat 64 i) = 0#8) :
    m.read32 x = 0#32 := SetTL.read32_eq_of_readLe (SetTL.readLe_zero 4 x h)

theorem zero64 {m : Memory} {x : BitVec 64} (h : ∀ i, i < 8 → m.read8 (x + BitVec.ofNat 64 i) = 0#8) :
    m.read64 x = 0#64 := SetTL.read64_eq_of_readLe (SetTL.readLe_zero 8 x h)

/-- What the whole call gives, for the two runs. -/
def Post (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (env : HeapEnv)
    (p : ErrArgs) (S T : Bool → State) : Prop :=
  ∃ N : Live, (∀ b, EnvKept (S b) (T b) ∧ (T b).dit = (S b).dit ∧ ImageLoaded (T b) ∧
    ErrCallPost HInv EInv env p (errPush p.Q (errPack p.lib p.reason)) N (S b) (T b)) ∧
    LowEq (errSecOut p (S false)) (T false) (T true)

set_option maxHeartbeats 4000000 in
/-- The push into the fresh `ERR_STATE` block, the return, and the postcondition. -/
theorem segFin (hH : HeapOk_v2 (kernelProgram k) HInv) (p : ErrArgs)
    {S W : Bool → State} {sp ret file line st tb : BitVec 64}
    (B : Base S env p.L p.stackLo sp ret p.sec p.lib p.reason file line)
    (hm : Mid S env p.L p.stackLo sp ret p.sec p.lib p.reason file line W)
    (hO : p.O = []) (hQ : p.Q = []) (hlib : p.lib < 2 ^ 32) (hreason : p.reason < 2 ^ 32)
    (hnot : ¬ (p.lib = 2 ∧ p.reason = 0))
    (hpc : ∀ b, (W b).pc = 0x1004f6c#64) (h23 : ∀ b, (W b).regs.read 23#5 = st)
    (hfst : ∀ b, FreshBlock env.others p.L (W b).mem st 400)
    (hz : ∀ b a, InRange st 400 a → (W b).mem.read8 a = 0#8)
    (hftb : ∀ b, FreshBlock env.others (p.L ++ [(st, 400)]) (W b).mem tb 40)
    (hinv : ∀ b, HInv env (p.L ++ [(st, 400)] ++ [(tb, 40)]) p.R
      (p.b - mallocPhysCost 400 - mallocPhysCost 40) (p.n - mapCountCost 400 - mapCountCost 40)
      (p.t - mapByteCost 400 - mapByteCost 40) (W b))
    (hstat : ∀ b, Stat (W b).mem st tb) :
    Reach k S W (Post HInv env p S) := by
  have spaN := B.sp64
  have hF : (sp - 64#64).toNat + 64 < 2 ^ 64 := by rw [spaN]; have := B.sp48; omega
  have hst64 : st.toNat + 400 < 2 ^ 64 := by have := (hfst false).2.2.2.1; omega
  have htb64 : tb.toNat + 40 < 2 ^ 64 := by have := (hftb false).2.2.2.1; omega
  have alspa : ((sp - 64#64) &&& 0xf#64 == 0#64) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,
      show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, spaN]
    have := B.al; have := B.loLe
    simp only [BitVec.toNat_ofNat]
    omega
  have inF : ∀ (o : Nat), o < 64 → InRange (sp - 64#64) 64 (sp - 64#64 + BitVec.ofNat 64 o) :=
    fun o ho => inRange_add _ 64 o hF ho
  have fr64 : ∀ b (o : Nat), o + 8 ≤ 64 → (W b).mem.read64 (sp - 64#64 + BitVec.ofNat 64 o)
      = (proF (S b) (sp - 64#64) ret).read64 (sp - 64#64 + BitVec.ofNat 64 o) := by
    intro b o ho
    refine read64_congr (P := InRange (sp - 64#64) 64) (fun a h => hm.frame b a h) _ (fun i hi => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inF _ (by omega)
  have stOff : ∀ b a, InRange st 400 a → ¬ env.others a ∧ ¬ InImage a :=
    fun b a h => ⟨((hfst b).2.2.2.2 a h).2.2.1, ((hfst b).2.2.2.2 a h).2.2.2⟩
  have blk : ∀ (o n : Nat), o + n ≤ 400 → ∀ i, i < n →
      InRange st 400 (st + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n h => sub_range st 400 o n hst64 h
  have f0 : ∀ b, (W b).mem.read64 (sp - 64#64) = (S b).regs.read 29#5 := by
    intro b
    have h1 := fr64 b 0 (by omega)
    have h2 := (proF_reads (S b) (sp - 64#64) ret).1
    rw [BitVec.add_zero] at h1 h2
    exact h1.trans h2
  refine tail W (sp - 64#64) st ret file ((line.setWidth 32).setWidth 64) 0 0 p.lib p.reason
    (fun b => (S b).regs.read 29#5) (fun b => (S b).regs.read 23#5) (fun b => (S b).regs.read 22#5)
    (fun b => (S b).regs.read 21#5) (fun b => (S b).regs.read 20#5) (fun b => (S b).regs.read 19#5)
    hm.good hpc hm.spEq B.hqS B.x30 (fun b => by rw [B.spEq b]; bv_omega) alspa h23 hm.r21 hm.r22
    hm.r20 hm.r19 (fun b o ho i hi => ?_) f0
    (fun b => (fr64 b 8 (by omega)).trans (proF_reads (S b) _ ret).2.1)
    (fun b => (fr64 b 16 (by omega)).trans (proF_reads (S b) _ ret).2.2.1)
    (fun b => (fr64 b 32 (by omega)).trans (proF_reads (S b) _ ret).2.2.2.1)
    (fun b => (fr64 b 40 (by omega)).trans (proF_reads (S b) _ ret).2.2.2.2.1)
    (fun b => (fr64 b 48 (by omega)).trans (proF_reads (S b) _ ret).2.2.2.2.2.1)
    (fun b => (fr64 b 56 (by omega)).trans (proF_reads (S b) _ ret).2.2.2.2.2.2)
    (fun o ho h' => (stOff false _ h').1 (B.oth _ (B.frame_stk (inF o ho))))
    (fun b a h' => ((hfst b).2.2.2.2 a h').1) hst64 (by decide) (by decide)
    (fun b => zero32 fun i hi => hz b _ (blk 384 4 (by omega) i hi))
    (fun b => zero32 fun i hi => hz b _ (blk 388 4 (by omega) i hi))
    (fun b j hj => by
      rw [slot_add]; exact zero64 fun i hi => hz b _ (blk (24 * j + 8) 8 (by omega) i hi))
    hlib hreason hnot (fun T hT => ?_)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := B.frame_stk (inF (o + i) (by omega))
    exact isRw_congr (hm.pk b _ (Or.inl (B.oth _ hs))) (B.stk b _ hs).1
  -- the postcondition
  obtain ⟨c, hc⟩ : ∃ c, c = errPack p.lib p.reason := ⟨_, rfl⟩
  rw [← hc] at hT
  have wT : ∀ b, Wrote (InRange st 400) (W b).mem (T b).mem := fun b => by
    rw [hT.mem b]
    exact putW_wrote _ st 0 0 file _ c hst64 (fun a h' => ((hfst b).2.2.2.2 a h').1)
  have ek : ∀ b, EnvKept (S b) (T b) := fun b => Ossl.envKept_trans' (hm.ek b)
    (envKept_of_wrote (wT b) (fun a h' => (stOff b a h').2) (hT.rest b).2.2.1)
  have img : ∀ b, ImageLoaded (T b) := fun b => imageLoaded_of (hm.img b) (wT b)
    (fun x hx hg => (stOff b x hx).2 (got_image hg)) (fun x hx => ((hfst b).2.2.2.2 x hx).1)
  have notst : ∀ b a, ¬ InRange st 400 a → (T b).mem.read8 a = (W b).mem.read8 a :=
    fun b a h' => (wT b).rd a h'
  have fpst : ∀ a, InRange st 400 a → Fp env p.L p.stackLo sp a := fun a h' =>
    Or.inl ⟨((hfst false).2.2.2.2 a h').2.1, (stOff false a h').1, (stOff false a h').2⟩
  have spS : ∀ b, (S b).sp = sp := B.spEq
  -- the registers at the return
  have regT : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (S b).regs.read i := by
    intro b i h1 h2
    by_cases c19 : i = 19#5
    · subst c19; exact hT.x19 b
    by_cases c20 : i = 20#5
    · subst c20; exact hT.x20 b
    by_cases c21 : i = 21#5
    · subst c21; exact hT.x21 b
    by_cases c22 : i = 22#5
    · subst c22; exact hT.x22 b
    by_cases c23 : i = 23#5
    · subst c23; exact hT.x23 b
    by_cases c29 : i = 29#5
    · subst c29; exact hT.x29 b
    have n : ∀ j : Nat, i.toNat = j → j < 32 → i = BitVec.ofNat 5 j := fun j e hj =>
      BitVec.eq_of_toNat_eq (by rw [e]; simp; omega)
    have h24 : 24 ≤ i.toNat := by
      rcases (show i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
        24 ≤ i.toNat by omega) with e | e | e | e | e | e
      · exact absurd (n 19 e (by omega)) c19
      · exact absurd (n 20 e (by omega)) c20
      · exact absurd (n 21 e (by omega)) c21
      · exact absurd (n 22 e (by omega)) c22
      · exact absurd (n 23 e (by omega)) c23
      · exact e
    have h28 : i.toNat ≤ 28 := by
      rcases (show i.toNat ≤ 28 ∨ i.toNat = 29 by omega) with e | e
      · exact e
      · exact absurd (n 29 e (by omega)) c29
    rw [hT.keep b i (by omega) c29 (fun e => by subst e; simp at h28)]
    exact hm.r24 b i h24 h28
  refine ⟨[(st, 400), (tb, 40)], fun b => ⟨ek b, ?_, img b, ?_⟩, ?_⟩
  · rw [(hT.rest b).2.2.2.2.1, (hm.good b).2.2, B.dit b]
  · -- `ErrCallPost`
    obtain ⟨rv, rst, rtp, rfp, rdit, rex, ros⟩ := hT.rest b
    refine ⟨⟨⟨by rw [rst]; exact (hm.good b).2.1, by rw [hT.pc b]; exact (B.x30 b).symm,
        by rw [hT.sp b, spS b]; bv_omega, fun i h1 h2 => regT b i h1 h2,
        fun i h1 h2 => by rw [rv]; exact hm.vlo b i h1 h2⟩, fun a ha => ?_, fun a ha => ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h' => absurd hO h', fun e he => ?_, ?_⟩
    · have ha' : ¬ Fp env p.L p.stackLo sp a := by
        intro hf; apply ha
        unfold HeapCallFp; rw [hO, spS b]; exact hf
      obtain ⟨p1, v1, r1⟩ := hm.fr b a ha'
      exact ⟨((wT b).perm a).trans p1, ((wT b).vm a).trans v1,
        (notst b a (fun h' => ha' (fpst a h'))).trans r1⟩
    · obtain ⟨p1, v1⟩ := hm.pk b a (by
        rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr ha.1)
      exact ⟨((wT b).perm a).trans p1, ((wT b).vm a).trans v1⟩
    all_goals try (rw [ros]; first
      | exact (hm.os b).1 | exact (hm.os b).2.1 | exact (hm.os b).2.2.1 | exact (hm.os b).2.2.2.1
      | exact (hm.os b).2.2.2.2.1 | exact (hm.os b).2.2.2.2.2.1 | exact (hm.os b).2.2.2.2.2.2)
    · -- fresh blocks
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · obtain ⟨f1, f0, f2, f3, f⟩ := hfst b
        exact ⟨f1, f0, f2, f3, fun a ha => ⟨(wT b).isRw (f a ha).1, (f a ha).2⟩⟩
      · obtain ⟨f1, f0, f2, f3, f⟩ := hftb b
        exact ⟨f1, f0, f2, f3, fun a ha => ⟨(wT b).isRw (f a ha).1,
          fun h' => (f a ha).2.1 (inLive_app.2 (Or.inl h')), (f a ha).2.2⟩⟩
    · -- the representations
      dsimp only
      rw [if_neg (List.cons_ne_nil _ _), Nat.one_mul, Nat.one_mul, Nat.one_mul]
      have tbst : ∀ a, InRange tb 40 a → ¬ InRange st 400 a := fun a h1 h2 =>
        ((hftb b).2.2.2.2 a h1).2.1 (inLive_app.2 (Or.inr h2))
      constructor
      · have hi := hH.frame env _ _ _ _ _ (W b) (T b) (hinv b)
          ⟨fun a => ⟨(wT b).perm a, (wT b).vm a⟩,
            fun a h1 _ _ => notst b a (fun h2 => h1 (inLive_app.2 (Or.inl (inLive_app.2 (Or.inr h2))))),
            by rw [ros], by rw [ros], by unfold CpuState.physMemAvail; rw [ros], rtp⟩
        have e1 : p.L ++ [(st, 400)] ++ [(tb, 40)] = p.L ++ [(st, 400), (tb, 40)] := by simp
        have e2 : p.b - mallocPhysCost 400 - mallocPhysCost 40 = p.b - errFirstPhys := by
          unfold errFirstPhys; rw [mpc_eq]; omega
        have e3 : p.n - mapCountCost 400 - mapCountCost 40 = p.n - errFirstCount := by
          unfold errFirstCount; rw [mcc_eq]; omega
        have e4 : p.t - mapByteCost 400 - mapByteCost 40 = p.t - errFirstBytes := by
          unfold errFirstBytes; rw [mbc_eq]; omega
        rw [e1, e2, e3, e4] at hi
        exact hi
      · rw [hO, hQ, List.nil_append]
        refine Or.inr ⟨st, tb, 1, 0, rfl, ?_, ?_⟩
        · have r32 : ∀ x : BitVec 64, (∀ i, i < 4 → ErrStatic (x + BitVec.ofNat 64 i)) →
              (T b).mem.read32 x = (W b).mem.read32 x := fun x hx =>
            read32_wrote (wT b) (fun i hi h' => (stOff b _ h').2 (errStatic_image (hx i hi)))
          have r64 : ∀ x : BitVec 64, (∀ i, i < 8 → ErrStatic (x + BitVec.ofNat 64 i)) →
              (T b).mem.read64 x = (W b).mem.read64 x := fun x hx =>
            read64_wrote (wT b) (fun i hi h' => (stOff b _ h').2 (errStatic_image (hx i hi)))
          have own : ∀ x n, FreshBlock env.others p.L (W b).mem x n → Owned env (T b).mem x n :=
            fun x n h' => ⟨h'.1, h'.2.2.1, h'.2.2.2.1, fun a ha =>
              ⟨(wT b).isRw (h'.2.2.2.2 a ha).1, (h'.2.2.2.2 a ha).2.2⟩⟩
          have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
          have e184 : st + 0x184#64 = st + BitVec.ofNat 64 388 := rfl
          have e188 : st + 0x188#64 = st + BitVec.ofNat 64 392 := rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, own _ _ (hfst b), own _ _ ⟨(hftb b).1, (hftb b).2.1,
            (hftb b).2.2.1, (hftb b).2.2.2.1, fun a ha => ⟨((hftb b).2.2.2.2 a ha).1,
              fun h' => ((hftb b).2.2.2.2 a ha).2.1 (inLive_app.2 (Or.inl h')),
              ((hftb b).2.2.2.2 a ha).2.2⟩⟩,
            fun a h1 h2 => tbst a h2 h1, by decide, by decide, ?_, ?_, ?_, ?_⟩
          · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact (hstat b).once
          · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact (hstat b).created
          · rw [r32 _ (es_bss _ (by decide) (by decide))]; exact (hstat b).key
          · rw [r64 _ es_tsd]; exact (hstat b).tsd
          · rw [r64 _ es_musl]; exact (hstat b).tsd0
          · rw [read64_wrote (wT b) (fun i hi => tbst _ (inRange_add tb 40 i htb64 (by omega)))]
            exact (hstat b).tab0
          · rw [hT.mem b]; exact putW_top _ _ _ _ _ _ _
          · rw [hT.mem b, putW_bot _ _ _ _ _ _ _
              (zero32 fun i hi => hz b _ (blk 388 4 (by omega) i hi))]
            rfl
          · intro j hj
            have hs : slot st j + 8#64 = st + BitVec.ofNat 64 (24 * j + 8) := slot_add st j 8
            rw [hT.mem b]
            by_cases hij : j = (0 + 1) % 16
            · rw [hij]; exact putW_data _ _ _ _ _ _ _
            · rw [hs, (putW_read (W b).mem st 0 0 file _ c (24 * j + 8) 8 (by omega) (by omega)
                (by omega)).2 rfl]
              exact zero64 fun i hi => hz b _ (blk (24 * j + 8) 8 (by omega) i hi)
          · rw [hT.mem b, e188, (putW_read (W b).mem st 0 0 file _ c 392 8 (Or.inr (by omega))
              (by omega) (by omega)).2 rfl]
            exact zero64 fun i hi => hz b _ (blk 392 8 (by omega) i hi)
        · have e : ringQ (T b).mem st 1 0 = [(T b).mem.read32 (slot st ((0 + 1) % 16) + 16#64)] := by
            unfold ringQ; rfl
          rw [e, hT.mem b, putW_code, hc]
          rfl
  · -- low equivalence at the return
    have r1 := hT.rest false
    have r2 := hT.rest true
    obtain ⟨v1, st1', tp1, fp1, d1, ex1, os1⟩ := r1
    obtain ⟨v2, st2', tp2, fp2, d2, ex2, os2⟩ := r2
    obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
      hm.low
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h' => absurd trivial h', fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · have hi' : ¬ (p.sec.regs i ∨ (i.toNat ≤ 18 ∧ ¬ i = 0#5)) := hi
      by_cases h0 : i = 0#5
      · subst h0; rw [hT.x0, hT.x0]
      have h18 : 18 < i.toNat := Nat.lt_of_not_le fun h => hi' (Or.inr ⟨h, h0⟩)
      have hs : ¬ p.sec.regs i := fun h => hi' (Or.inl h)
      by_cases h30 : i = 30#5
      · subst h30; rw [hT.x30, hT.x30]
      by_cases h31 : i.toNat ≤ 29
      · rw [regT false i (by omega) h31, regT true i (by omega) h31]
        exact B.low.1 i hs
      · have h29 : i ≠ 29#5 := fun e => by subst e; simp at h31
        rw [hT.keep false i (by omega) h29 h30, hT.keep true i (by omega) h29 h30]
        exact lr i (sig_hi h18 hs)
    · rw [v1, v2]; exact lvl i hi
    · rw [(wT false).perm a, (wT true).perm a]; exact lperm a
    · rw [(wT false).vm a, (wT true).vm a]; exact lvm a
    · rw [hT.mem false, hT.mem true]
      refine putW_same st 0 0 file _ c (lmem a ?_)
      have e : errSecOut p (S false) = SetTL.sig p.sec p.stackLo sp := by
        unfold errSecOut SetTL.sig; rw [spS false]
      rw [e] at ha; exact ha
    · rw [hT.sp, hT.sp]
    · rw [hT.pc, hT.pc]
    · rw [tp1, tp2]; exact ltp
    · rw [fp1, fp2]; exact lfpsr
    · rw [d1, d2]; exact ldit
    · rw [ex1, ex2]; exact lexcl
    · rw [st1', st2']; exact lst
    · rw [os1, os2]; exact los

end segs

end Q793.Put0

namespace Q793

open Put0 in
/-- `ERR_put_error` on the queue's first use (it owns no blocks yet), not the `errno` case. -/
theorem put0 (k : State → State)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hP : PthreadOk (kernelProgram k)) (env : HeapEnv) :
    CtCallOut (kernelProgram k) errPutAddr
      (fun p s => (ErrCallPre HInv EInv env p s ∧
        (s.regs.read 0).setWidth 32 = BitVec.ofNat 32 p.lib ∧
        (s.regs.read 2).setWidth 32 = BitVec.ofNat 32 p.reason ∧
        p.lib < 2 ^ 32 ∧ p.reason < 2 ^ 32 ∧ ¬ (p.lib = 2 ∧ p.reason = 0) ∧
        ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ p.sec.regs i) ∧ p.O = [])
      (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
      (fun p N s₀ s =>
        ErrCallPost HInv EInv env p (errPush p.Q (errPack p.lib p.reason)) N s₀ s) := by
  refine ctCallOut_of_nruns k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨henv1, hdit1, hal1, hra1, ⟨⟨hH1, hE1, -, hcred, hR400, hsec, hs30, ⟨hlo1, hsp48, hstk1⟩,
    hoth1⟩, hw0, hw2, hlib, hreason, hnot, hpub⟩, hO⟩ := h1
  obtain ⟨henv2, hdit2, -, hra2, ⟨⟨hH2, hE2, -, -, -, -, -, ⟨-, -, hstk2⟩, -⟩, hw0', hw2', -⟩, -⟩ := h2
  obtain ⟨ret, hretE⟩ : ∃ r, r = s1.regs.read 30#5 := ⟨_, rfl⟩
  have hq : qcode ret = false ∧ ¬ (0x1006758 ≤ ret.toNat ∧ ret.toNat < 0x1006834) := by
    have key : qcode (s1.regs.read 30) = false ∧
        ¬ (0x1006758 ≤ (s1.regs.read 30).toNat ∧ (s1.regs.read 30).toNat < 0x1006834) := by
      rw [returnSites_put] at hra1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hra1
      rcases hra1 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      all_goals (rw [h]; decide)
    rw [hretE]; exact key
  have hra2' : s2.regs.read 30#5 = ret := by
    rw [hretE]; exact (hlow.1 30#5 hs30).symm
  replace hra1 : s1.regs.read 30#5 = ret := hretE.symm
  have lsp : s1.sp = s2.sp := hlow.2.2.2.2.2.2.2.1
  have lst : s1.status = s2.status := hlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lpc : s1.pc = s2.pc := hlow.2.2.2.2.2.2.2.2.1
  obtain ⟨hQ, hz1⟩ : p.Q = [] ∧ ErrZero s1 := by
    rcases hE1 with ⟨-, h, h'⟩ | ⟨st, tb, top, bot, h, -⟩
    · exact ⟨h, h'⟩
    · rw [hO] at h; exact absurd h (by simp)
  have hz2 : ErrZero s2 := by
    rcases hE2 with ⟨-, -, h'⟩ | ⟨st, tb, top, bot, h, -⟩
    · exact h'
    · rw [hO] at h; exact absurd h (by simp)
  obtain ⟨S, hS⟩ : ∃ S : Bool → State, S = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have S1 : S false = s1 := by rw [hS]; rfl
  have S2 : S true = s2 := by rw [hS]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (S b) := by
    intro P a c b; cases b
    · rw [S1]; exact a
    · rw [S2]; exact c
  have live : ∀ a, InLive p.L a → ¬ InImage a := by
    rintro a ⟨e, he, hr⟩
    exact (((hH.live env p.L p.R p.b p.n p.t s1 hH1).2 e he).2 a hr).2.2
  have hfile : s2.regs.read 3#5 = s1.regs.read 3#5 := (hlow.1 3#5 (hpub 3#5 (by decide))).symm
  have hline : s2.regs.read 4#5 = s1.regs.read 4#5 := (hlow.1 4#5 (hpub 4#5 (by decide))).symm
  have B : Base S env p.L p.stackLo s1.sp ret p.sec p.lib p.reason (s1.regs.read 3#5)
      (s1.regs.read 4#5) := by
    refine ⟨both (P := fun s => s.status = .Running) hrun1 (lst ▸ hrun1),
      both (P := fun s => s.dit = true) hdit1 hdit2, both (P := ImageLoaded) hi1 hi2,
      both (P := EnvOk) henv1 henv2,
      both (P := fun s => s.pc = 0x1004f38#64) hpc1 (lpc ▸ hpc1),
      both (P := fun s => s.sp = s1.sp) rfl lsp.symm, hal1, hlo1, hsp48,
      both (P := fun s => ∀ a, stackBelow p.stackLo s1.sp a → IsRw s.mem a ∧ ¬ InImage a)
        hstk1 (fun a h => hstk2 a (lsp ▸ h)), hoth1, fun a ha => ?_, live, hpub, hs30, ?_,
      both (P := fun s => s.regs.read 30#5 = ret) hra1 hra2', hq.1, hq.2,
      both (P := fun s => (s.regs.read 0#5).setWidth 32 = BitVec.ofNat 32 p.lib) hw0 hw0',
      both (P := fun s => (s.regs.read 2#5).setWidth 32 = BitVec.ofNat 32 p.reason) hw2 hw2',
      both (P := fun s => s.regs.read 3#5 = s1.regs.read 3#5) rfl hfile,
      both (P := fun s => s.regs.read 4#5 = s1.regs.read 4#5) rfl hline,
      both (P := ErrZero) hz1 hz2⟩
    · rcases hsec a ha with h | h
      · exact Or.inl h.1
      · exact Or.inr h
    · rw [S1, S2]; exact hlow
  obtain ⟨c1, c2, c3⟩ := hcred hO
  have hb : mallocPhysCost 400 ≤ p.b := by unfold errFirstPhys at c1; omega
  have hn : mapCountCost 400 ≤ p.n := by unfold errFirstCount at c2; omega
  have ht : mapByteCost 400 ≤ p.t := by unfold errFirstBytes at c3; omega
  have hb' : mallocPhysCost 40 ≤ p.b - mallocPhysCost 400 := by
    rw [mpc_eq]; unfold errFirstPhys at c1; omega
  have hn' : mapCountCost 40 ≤ p.n - mapCountCost 400 := by
    rw [mcc_eq]; unfold errFirstCount at c2; omega
  have ht' : mapByteCost 40 ≤ p.t - mapByteCost 400 := by
    rw [mbc_eq]; unfold errFirstBytes at c3; omega
  have run : Reach k S S (Post HInv env p S) :=
    segPro hP hH B (both (P := HInv env p.L p.R p.b p.n p.t) hH1 hH2)
      (fun _ hm hpc h0 hI hinv => segCalloc hH B hm hpc h0 hI hinv hR400 hb hn ht
        (fun _ _ hm2 hpc2 h02 hfst hz hinv2 hI2 => segSet hP hH B hm2 hpc2 h02 hfst hz hinv2 hI2
          (by omega) hb' hn' ht'
          (fun _ _ hm3 hpc3 h23 hfst3 hz3 hftb hinv3 hstat => segFin hH p B hm3 hO hQ hlib
            hreason hnot hpc3 h23 hfst3 hz3 hftb hinv3 hstat)))
  obtain ⟨tr, T, hruns, hcs, heqv, N, hpost, low⟩ := run (fun _ => Nat.le_refl _)
  have r1 := hruns false
  have r2 := hruns true
  have d1 := hcs false
  have d2 := hcs true
  have p1 := hpost false
  have p2 := hpost true
  rw [S1] at r1 d1 p1 low
  rw [S2] at r2 d2 p2
  exact ⟨T false, T true, tr false, tr true, r1, r2, d1, d2, heqv, p1.2.2.1, p2.2.2.1, N, low,
    ⟨p1.1, p1.2.1, p1.2.2.2⟩, ⟨p2.1, p2.2.1, p2.2.2.2⟩⟩


end Q793
end

section
/-!
# q793: `ERR_get_error` on the queue's first use (`p.O = []`), in lockstep

The prologue, `CRYPTO_get_thread_local(0)` (`Q793.getTL_first`), `calloc(1, 400)`
(`HeapOk_v2.calloc`), `CRYPTO_set_thread_local(0, st, err_state_free)` (`Q793.setTL_first`), and the
ready tail with the zeroed `ERR_STATE` block (`top = bot = 0`: returns 0).

The first part (`Q793.Get0.Base`, `Mid`, `tcall`, `ccall`, `scall`, `Fin`, `fin_of`, `ct_first`) is
shared with `ERR_clear_error` (`ErrClear0.lean`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Get0

open SetTL (sig OsKept osKept_trans osKept_of_eq sub_after sub_refl lw)

/-! ## The footprint, the entry facts, the invariant between calls -/

/-- What an ERR function's first use may change: `HeapCallFp` with the queue's statics. -/
def Fp (env : HeapEnv) (L : Live) (lo sp : BitVec 64) (a : BitVec 64) : Prop :=
  (¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a) ∨ HeapStatic a ∨ stackBelow lo sp a ∨
    InErrno a ∨ ErrStatic a

/-- Facts about the entry states of an ERR function's first use. -/
structure Base (S : Bool → State) (env : HeapEnv) (L : Live) (lo sp ret : BitVec 64)
    (sec : Secrets) : Prop where
  run : ∀ b, (S b).status = .Running
  dit : ∀ b, (S b).dit = true
  img : ∀ b, ImageLoaded (S b)
  envok : ∀ b, EnvOk (S b)
  spEq : ∀ b, (S b).sp = sp
  al : sp.toNat % 16 = 0
  loLe : lo.toNat + 16384 ≤ sp.toNat
  sp48 : sp.toNat ≤ 2 ^ 48
  stk : ∀ b a, stackBelow lo sp a → IsRw (S b).mem a ∧ ¬ InImage a
  oth : ∀ a, stackBelow lo sp a → env.others a
  secm : ∀ a, sec.mem a → InLive L a ∨ env.others a
  live : ∀ a, InLive L a → ¬ InImage a
  s30 : ¬ sec.regs 30#5
  low : LowEq sec (S false) (S true)
  x30 : ∀ b, (S b).regs.read 30#5 = ret
  qret : qcode ret = false
  nret : ¬ (0x1006758 ≤ ret.toNat ∧ ret.toNat < 0x1006834)
  zero : ∀ b, ErrZero (S b)

/-- The frame `[spa, spa + fs)` below `sp`. -/
structure Geo (lo sp spa : BitVec 64) (fs : Nat) : Prop where
  eq : spa.toNat + fs = sp.toNat
  pos : 16 ≤ fs
  le : fs ≤ 64
  al : fs % 16 = 0

/-- The invariant between two instructions of the call, after the prologue: `FM` is the memory
the prologue left, `HInv` holds at `(Lh, R, bh, nh, th)`. -/
structure Mid (S : Bool → State) (env : HeapEnv) (L : Live) (lo sp : BitVec 64) (sec : Secrets)
    (spa : BitVec 64) (fs : Nat) (FM : Bool → Memory)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (Lh : Live) (R bh nh th : Nat)
    (U : Bool → State) : Prop where
  good : Good U
  img : ∀ b, ImageLoaded (U b)
  ek : ∀ b, EnvKept (S b) (U b)
  fr : ∀ b, MemFrame (Fp env L lo sp) (S b) (U b)
  pk : ∀ b, PermKept (fun a => env.others a ∨ InLive L a) (S b) (U b)
  low : LowEq (sig sec lo sp) (U false) (U true)
  spEq : ∀ b, (U b).sp = spa
  vlo : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
    ((U b).vregs.read i).extractLsb' 0 64 = ((S b).vregs.read i).extractLsb' 0 64
  os : ∀ b, OsKept (S b) (U b)
  frame : ∀ b a, InRange spa fs a → (U b).mem.read8 a = (FM b).read8 a
  r20 : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 → (U b).regs.read i = (S b).regs.read i
  r29 : ∀ b, (U b).regs.read 29#5 = spa
  hinv : ∀ b, HInv env Lh R bh nh th (U b)

section lemmas

variable {k : State → State} {S U : Bool → State} {Q : (Bool → State) → Prop} {env : HeapEnv}
  {L : Live} {lo sp ret spa : BitVec 64} {fs : Nat} {sec : Secrets} {FM : Bool → Memory}
  {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop} {Lh : Live} {R bh nh th : Nat}

theorem inLive_of_app {L : Live} {e : BitVec 64 × Nat} {a : BitVec 64} (h : InLive L a) :
    InLive (L ++ [e]) a := by
  obtain ⟨f, hf, hr⟩ := h
  exact ⟨f, List.mem_append_left _ hf, hr⟩

theorem inLive_last {L : Live} {e : BitVec 64 × Nat} {a : BitVec 64} (h : InRange e.1 e.2 a) :
    InLive (L ++ [e]) a :=
  ⟨e, List.mem_append_right _ (List.mem_singleton_self _), h⟩

theorem errStatic_facts {a : BitVec 64} (h : ErrStatic a) :
    InImage a ∧ ¬ HeapStatic a ∧ ¬ InErrno a ∧ ¬ InGot a ∧ ¬ FrozenStatic a := by
  simp only [ErrStatic, InGot, InImage, HeapStatic, InErrno, FrozenStatic, InVmlock, vmlockAddr, InThreadDesc,
    InRange, muslTsdAddr, tdTsdUsedAddr, bsslThreadLocalAddr, tdTsdAddr, gotAddr, gotLen,
    errnoAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, libcAddr, threadDescAddr,
    BitVec.toNat_ofNat] at *
  omega

namespace Base

theorem stk_img (B : Base S env L lo sp ret sec) {a : BitVec 64} (h : stackBelow lo sp a) :
    ¬ InImage a := (B.stk false a h).2

theorem img_pub (B : Base S env L lo sp ret sec) {a : BitVec 64} (h : InImage a) :
    ¬ (sig sec lo sp).mem a := by
  rintro (hs | hs)
  · rcases B.secm a hs with h1 | h1
    · exact B.live a h1 h
    · exact env.others_offImage a h1 h
  · exact B.stk_img hs h

theorem envOk' (B : Base S env L lo sp ret sec) (h : ∀ b, EnvKept (S b) (U b)) (b : Bool) :
    EnvOk (U b) := by
  exact envOk_of_kept (B.envok b) (h b)

theorem sig_30 (B : Base S env L lo sp ret sec) : ¬ (sig sec lo sp).regs 30#5 := by
  rintro (h | h)
  · exact B.s30 h
  · exact absurd h.1 (by decide)

theorem sv (B : Base S env L lo sp ret sec) (i : BitVec 5) (hi : ¬ (sig sec lo sp).regs i) :
    (S false).regs.read i = (S true).regs.read i := B.low.1 i (fun h' => hi (Or.inl h'))

end Base

namespace Geo

theorem lt (G : Geo lo sp spa fs) : spa.toNat < sp.toNat := by have := G.eq; have := G.pos; omega

theorem spa_al (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs) : spa.toNat % 16 = 0 := by
  have := G.eq; have := G.al; have := B.al; omega

theorem lo_le (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs) :
    lo.toNat + 16320 ≤ spa.toNat := by
  have := G.eq; have := G.le; have := B.loLe; omega

theorem below_sub (G : Geo lo sp spa fs) {a : BitVec 64} (h : stackBelow lo spa a) :
    stackBelow lo sp a := by
  have := G.lt; unfold stackBelow at *; omega

theorem frame_stk (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs) {a : BitVec 64}
    (h : InRange spa fs a) : stackBelow lo sp a := by
  have := G.eq; have := G.lo_le B; unfold InRange at h; unfold stackBelow; omega

theorem below_frame (G : Geo lo sp spa fs) {a : BitVec 64} (h : stackBelow lo spa a) :
    ¬ InRange spa fs a := by
  unfold stackBelow at h; unfold InRange; omega

theorem below_frame' (G : Geo lo sp spa fs) {a : BitVec 64} (h : InRange spa fs a) :
    ¬ stackBelow lo spa a := fun h' => G.below_frame h' h

theorem fit (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs) : spa.toNat + fs < 2 ^ 64 := by
  have := G.eq; have := B.sp48; omega

end Geo

namespace Mid

theorem stkU (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs)
    (hm : Mid S env L lo sp sec spa fs FM HInv Lh R bh nh th U) (b : Bool) {a : BitVec 64}
    (h : stackBelow lo spa a) : IsRw (U b).mem a ∧ ¬ InImage a := by
  have hs := G.below_sub h
  exact ⟨isRw_congr (hm.pk b a (Or.inl (B.oth a hs))) (B.stk b a hs).1, B.stk_img hs⟩

theorem frameRw (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs)
    (hm : Mid S env L lo sp sec spa fs FM HInv Lh R bh nh th U) (b : Bool) {a : BitVec 64}
    (h : InRange spa fs a) : IsRw (U b).mem a := by
  have hs := G.frame_stk B h
  exact isRw_congr (hm.pk b a (Or.inl (B.oth a hs))) (B.stk b a hs).1

theorem sp_lt (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs)
    (hm : Mid S env L lo sp sec spa fs FM HInv Lh R bh nh th U) (b : Bool) :
    (U b).sp.toNat < (S b).sp.toNat := by
  rw [hm.spEq b, B.spEq b]; exact G.lt

end Mid

/-- A register-only step keeps the invariant. -/
theorem mid_regs (hH : HeapOk_v2 (kernelProgram k) HInv)
    (hm : Mid S env L lo sp sec spa fs FM HInv Lh R bh nh th U) (Rg : Bool → RegFile)
    (P : Bool → PState) (pc : BitVec 64)
    (h20 : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 → (Rg b).read i = (U b).regs.read i)
    (h29 : ∀ b, (Rg b).read 29#5 = spa)
    (hl : ∀ i, ¬ (sig sec lo sp).regs i → (Rg false).read i = (Rg true).read i) :
    Mid S env L lo sp sec spa fs FM HInv Lh R bh nh th
      (fun b => { U b with regs := Rg b, pstate := P b, pc := pc }) := by
  obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hm.low
  refine ⟨fun b => hm.good b, fun b => hm.img b, fun b => hm.ek b, fun b => hm.fr b,
    fun b => hm.pk b, ⟨hl, lvl, lvh, fun h => absurd trivial h, lperm, lvm, lmem, lsp, rfl, ltp,
      lfpsr, ldit, lexcl, lst, los⟩, fun b => hm.spEq b, fun b => hm.vlo b, fun b => hm.os b,
    fun b => hm.frame b, fun b i h1 h2 => (h20 b i h1 h2).trans (hm.r20 b i h1 h2), h29,
    fun b => ?_⟩
  exact hH.frame env Lh R bh nh th (U b) _ (hm.hinv b)
    ⟨fun a => ⟨rfl, rfl⟩, fun a _ _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-! ## `CRYPTO_get_thread_local(0)` -/

theorem tlOut_static {a : BitVec 64} (h : TLOut a) : ErrStatic a := tlOut_errStatic h

theorem lock_facts {a : BitVec 64} (h : InRange 0x1011058#64 12 a) :
    ErrStatic a ∧ ¬ TLOut a ∧ ¬ InRange tdTsdAddr 8 a := by
  simp only [ErrStatic, TLOut, KeyBytes, InRange, tlOnceAddr, keysAddr, nextKeyAddr, keyLockAddr,
    tdTsdAddr, bsslThreadLocalAddr, muslTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *
  omega

set_option maxHeartbeats 1000000 in
/-- `bl CRYPTO_get_thread_local` with `x0 = 0`, from `ErrZero`: returns 0, the statics as
`CRYPTO_set_thread_local` wants them (`SetTL.Init`). -/
theorem tcall (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs)
    (hm : Mid S env L lo sp sec spa fs FM HInv L R bh nh th U)
    (r : BitVec 64) (hpc : ∀ b, (U b).pc = 0x10066c4#64) (h30 : ∀ b, (U b).regs.read 30#5 = r)
    (h0 : ∀ b, ((U b).regs.read 0#5).setWidth 32 = 0#32) (hz : ∀ b, ErrZero (U b))
    (h : ∀ T : Bool → State, Mid S env L lo sp sec spa fs FM HInv L R bh nh th T →
      (∀ b, (T b).pc = r) → (∀ b, (T b).regs.read 0#5 = 0#64) →
      (∀ b, (T b).regs.read 19#5 = (U b).regs.read 19#5) →
      (∀ b, SetTL.Init (T b).mem) → Reach k S T Q) : Reach k S U Q := by
  have hra : ∀ b, qcode ((S b).regs.read 30) = false := fun b => by
    show qcode ((S b).regs.read 30#5) = false
    rw [B.x30 b]; exact B.qret
  have hlo := G.lo_le B
  refine getTL_first hP spa lo r (sig sec lo sp) hm.good hra hpc hm.spEq (G.spa_al B)
    (B.envOk' hm.ek) hm.img (fun b => ⟨by rw [hm.spEq b]; omega,
      by rw [hm.spEq b]; have := B.sp48; have := G.lt; omega,
      fun a ha => by rw [hm.spEq b] at ha; exact hm.stkU B G b ha⟩) h0 h30 hz hm.low
    (fun a ha => B.img_pub (errStatic_image ha)) (fun T hT => ?_)
  have nT : ∀ a, ¬ Fp env L lo sp a → ¬ TLOut a ∧ ¬ stackBelow lo spa a := fun a ha =>
    ⟨fun h' => ha (Or.inr (Or.inr (Or.inr (Or.inr (tlOut_static h'))))),
      fun h' => ha (Or.inr (Or.inr (Or.inl (G.below_sub h'))))⟩
  have nS : ∀ a, stackBelow lo sp a → ¬ TLOut a := fun a hs h' =>
    B.stk_img hs (errStatic_image (tlOut_static h'))
  have mid : Mid S env L lo sp sec spa fs FM HInv L R bh nh th T := by
    refine ⟨fun b => ⟨code_of_loaded (hT.il b), hT.run b, (hT.dit b).trans (hm.good b).2.2⟩,
      hT.il, fun b => Ossl.envKept_trans' (hm.ek b) (hT.env b), fun b a ha => ?_,
      fun b a ha => ?_, ?_, hT.spv, fun b i h1 h2 => (hT.vsaved b i h1 h2).trans (hm.vlo b i h1 h2),
      fun b => osKept_trans (hm.os b) (osKept_of_eq (hT.os b)), fun b a ha => ?_,
      fun b i h1 h2 => (hT.saved b i (by omega) (by omega)).trans (hm.r20 b i h1 h2),
      fun b => (hT.saved b 29#5 (by decide) (by decide)).trans (hm.r29 b), fun b => ?_⟩
    · obtain ⟨p1, v1, r1⟩ := hm.fr b a ha
      obtain ⟨n1, n2⟩ := nT a ha
      exact ⟨(hT.perm b a).1.trans p1, (hT.perm b a).2.trans v1, (hT.frame b a n1 n2).trans r1⟩
    · obtain ⟨p1, v1⟩ := hm.pk b a ha
      exact ⟨(hT.perm b a).1.trans p1, (hT.perm b a).2.trans v1⟩
    · refine Ossl.lowEq_mono hT.low ?_
      unfold tl0Sec
      exact sub_after (sub_refl _) (by have := G.lt; omega)
    · rw [hT.frame b a (nS a (G.frame_stk B ha)) (G.below_frame' ha)]
      exact hm.frame b a ha
    · refine hH.frame env L R bh nh th (U b) (T b) (hm.hinv b)
        ⟨fun a => hT.perm b a, fun a h1 h2 h3 => hT.frame b a ?_ ?_, ?_, ?_, ?_, hT.tp b⟩
      · intro ht
        have e := errStatic_facts (tlOut_static ht)
        rcases h3 with h3 | h3 | h3
        · exact h3 e.1
        · exact e.2.1 h3
        · exact e.2.2.2.2 h3
      · exact fun hs => h2 (B.oth a (G.below_sub hs))
      · rw [hT.os b]
      · rw [hT.os b]
      · show (T b).os.physMemAvail = (U b).os.physMemAvail
        rw [hT.os b]
  refine h T mid hT.pc hT.x0 (fun b => hT.saved b 19#5 (by decide) (by decide)) (fun b => ?_)
  refine ⟨hT.once b, hT.created b, hT.key b, hT.tsd b, hT.tsd0 b, fun a ha => ?_⟩
  obtain ⟨e1, e2, e3⟩ := lock_facts ha
  rw [hT.frame b a e2 (fun hs => B.stk_img (G.below_sub hs) (errStatic_image e1))]
  exact (hz b).1 a e1 e3

end lemmas

/-! ## `calloc(1, 400)` -/

/-- `sig` with `x0` and `x1` public. -/
def sig01 (sec : Secrets) (lo sp : BitVec 64) : Secrets :=
  { sig sec lo sp with regs := fun i => (sig sec lo sp).regs i ∧ i ≠ 0#5 ∧ i ≠ 1#5 }

/-- `sig` with `x0` public. -/
def sig0 (sec : Secrets) (lo sp : BitVec 64) : Secrets :=
  { sig sec lo sp with regs := fun i => (sig sec lo sp).regs i ∧ i ≠ 0#5 }

theorem sub01 (sec : Secrets) (lo sp : BitVec 64) : Secrets.Sub (sig01 sec lo sp) (sig sec lo sp) :=
  ⟨fun _ h => h.1, fun _ h => h, fun _ h => h, fun h => h, fun _ h => h⟩

theorem sub0 (sec : Secrets) (lo sp : BitVec 64) : Secrets.Sub (sig0 sec lo sp) (sig sec lo sp) :=
  ⟨fun _ h => h.1, fun _ h => h, fun _ h => h, fun h => h, fun _ h => h⟩

theorem low01 {sec : Secrets} {lo sp : BitVec 64} {s1 s2 : State} (h : LowEq (sig sec lo sp) s1 s2)
    (h0 : s1.regs.read 0#5 = s2.regs.read 0#5) (h1 : s1.regs.read 1#5 = s2.regs.read 1#5) :
    LowEq (sig01 sec lo sp) s1 s2 := by
  obtain ⟨a, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases e0 : i = 0#5
  · rw [e0]; exact h0
  by_cases e1 : i = 1#5
  · rw [e1]; exact h1
  exact a i (fun h' => hi ⟨h', e0, e1⟩)

theorem low0 {sec : Secrets} {lo sp : BitVec 64} {s1 s2 : State} (h : LowEq (sig sec lo sp) s1 s2)
    (h0 : s1.regs.read 0#5 = s2.regs.read 0#5) : LowEq (sig0 sec lo sp) s1 s2 := by
  obtain ⟨a, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases e0 : i = 0#5
  · rw [e0]; exact h0
  exact a i (fun h' => hi ⟨h', e0⟩)

section calls

variable {k : State → State} {S U : Bool → State} {Q : (Bool → State) → Prop} {env : HeapEnv}
  {L : Live} {lo sp ret spa : BitVec 64} {fs : Nat} {sec : Secrets} {FM : Bool → Memory}
  {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop} {R bh nh th : Nat}

theorem not_stop (hrun : ∀ b, (U b).status = .Running) {entry r : BitVec 64}
    (hpc : ∀ b, (U b).pc = entry) (h30 : ∀ b, (U b).regs.read 30#5 = r) (hne : r ≠ entry) :
    ∀ b, ¬ CallStop (U b) (U b) := SetTL.not_stop hrun hpc h30 hne

set_option maxHeartbeats 1000000 in
/-- `bl calloc` with `x0 = 1`, `x1 = 400`. -/
theorem ccall (hH : HeapOk_v2 (kernelProgram k) HInv) (B : Base S env L lo sp ret sec)
    (G : Geo lo sp spa fs) (hm : Mid S env L lo sp sec spa fs FM HInv L R bh nh th U)
    (r : BitVec 64) (hsite : r ∈ returnSites callocAddr) (hne : r ≠ callocAddr)
    (hpc : ∀ b, (U b).pc = callocAddr) (h30 : ∀ b, (U b).regs.read 30#5 = r)
    (h0 : ∀ b, (U b).regs.read 0#5 = 1#64) (h1 : ∀ b, (U b).regs.read 1#5 = 400#64)
    (hR : 400 ≤ R) (hb : mallocPhysCost 400 ≤ bh) (hn : mapCountCost 400 ≤ nh)
    (ht : mapByteCost 400 ≤ th)
    (h : ∀ (T : Bool → State) (st : BitVec 64),
      Mid S env L lo sp sec spa fs FM HInv (L ++ [(st, 400)]) R (bh - mallocPhysCost 400)
        (nh - mapCountCost 400) (th - mapByteCost 400) T →
      (∀ b, (T b).pc = r) → (∀ b, (T b).regs.read 0#5 = st) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      (∀ b, FreshBlock env.others L (T b).mem st 400) →
      (∀ b a, InRange st 400 a → (T b).mem.read8 a = 0#8) →
      (∀ b a, ErrStatic a → (T b).mem.read8 a = (U b).mem.read8 a) →
      Reach k S T Q) : Reach k S U Q := by
  have hc := hH.calloc env
  unfold CtCall at hc
  have hlo := G.lo_le B
  let p : HeapArgs := ⟨sig01 sec lo sp, L, R, bh, nh, th, 1, 400, 0, lo⟩
  have s0 : ¬ (sig01 sec lo sp).regs 0#5 := fun h' => h'.2.1 rfl
  have s1 : ¬ (sig01 sec lo sp).regs 1#5 := fun h' => h'.2.2 rfl
  have s30 : ¬ (sig01 sec lo sp).regs 30#5 := fun h' => B.sig_30 h'.1
  refine err_reach_call hc p hpc (fun b => (hm.good b).2.1) hm.img
    (not_stop (fun b => (hm.good b).2.1) hpc h30 hne)
    (fun b => ⟨B.envOk' hm.ek b, (hm.good b).2.2, by rw [hm.spEq b]; exact G.spa_al B,
      (h30 b).symm ▸ hsite,
      ⟨hm.hinv b, fun a ha => ?_, s0, s30, ⟨?_, ?_, fun a ha => ?_⟩, fun a ha => ?_⟩,
      h0 b, s1, h1 b, (show (1 : Nat) < 2 ^ 64 by decide), (show (400 : Nat) < 2 ^ 64 by decide),
      (show 1 ≤ 1 * 400 by decide), (show 1 * 400 ≤ R by omega),
      (show mallocPhysCost (1 * 400) ≤ bh from hb), (show mapCountCost (1 * 400) ≤ nh from hn),
      (show mapByteCost (1 * 400) ≤ th from ht)⟩)
    (low01 hm.low ((h0 false).trans (h0 true).symm) ((h1 false).trans (h1 true).symm)) (fun b => hm.sp_lt B G b)
    (fun b w s' hp => hp.1.1.1) (fun T w hcs hil hlw hpost => ?_)
  · rcases ha with ha | ha
    · exact B.secm a ha
    · exact Or.inr (B.oth a ha)
  · show lo.toNat + 8192 ≤ (U b).sp.toNat
    rw [hm.spEq b]; omega
  · show (U b).sp.toNat ≤ 2 ^ 48
    rw [hm.spEq b]; have := B.sp48; have := G.lt; omega
  · rw [hm.spEq b] at ha
    exact hm.stkU B G b ha
  · rw [hm.spEq b] at ha
    exact B.oth a (G.below_sub ha)
  -- after the call
  have abi := fun b => (hpost b).2.2.1.1
  have hfp : ∀ b a, HeapCallFp env L lo (U b) (fun _ => False) a → Fp env L lo sp a := by
    intro b a h'
    rcases h' with h' | h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · rw [hm.spEq b] at h'; exact Or.inr (Or.inr (Or.inl (G.below_sub h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact h'.elim
  have mf : ∀ b a, ¬ Fp env L lo sp a → (T b).mem.perm a = (U b).mem.perm a ∧
      (T b).mem.vmMeta a = (U b).mem.vmMeta a ∧ (T b).mem.read8 a = (U b).mem.read8 a :=
    fun b a ha => (hpost b).2.2.1.2.1 a (fun h' => ha (hfp b a h'))
  have pk : ∀ b a, env.others a ∨ InLive L a →
      (T b).mem.perm a = (U b).mem.perm a ∧ (T b).mem.vmMeta a = (U b).mem.vmMeta a := by
    intro b a ha
    refine (hpost b).2.2.1.2.2.1 a ?_
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr ⟨ha, id⟩
  have hos : ∀ b, OsKept (U b) (T b) := fun b => by
    obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7⟩ := (hpost b).2.2.1
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have kstk : ∀ b a, stackBelow lo sp a → ¬ stackBelow lo spa a →
      (T b).mem.read8 a = (U b).mem.read8 a := by
    intro b a hs hb
    refine ((hpost b).2.2.1.2.1 a ?_).2.2
    rintro (h' | h' | h' | h' | h')
    · exact h'.2.1 (B.oth a hs)
    · exact B.stk_img hs (Ossl.heapStatic_image' h')
    · rw [hm.spEq b] at h'; exact hb h'
    · exact B.stk_img hs (Ossl.errno_image' h')
    · exact h'
  have tbEq : (T true).regs.read 0#5 = (T false).regs.read 0#5 := by
    refine (hlw.1 0#5 ?_).symm
    rintro (h' | h')
    · exact s0 h'
    · exact h'.2 rfl
  have tbB : ∀ b, (T b).regs.read 0#5 = (T false).regs.read 0#5 := by
    intro b; cases b
    · rfl
    · exact tbEq
  have mid : Mid S env L lo sp sec spa fs FM HInv (L ++ [((T false).regs.read 0#5, 400)]) R
      (bh - mallocPhysCost 400) (nh - mapCountCost 400) (th - mapByteCost 400) T := by
    refine ⟨fun b => ⟨code_of_loaded (hil b), (abi b).1, ((hpost b).2.1).trans (hm.good b).2.2⟩,
      hil, fun b => Ossl.envKept_trans' (hm.ek b) (hpost b).1, fun b a ha => ?_, fun b a ha => ?_,
      ?_, fun b => ?_, fun b i h1 h2 => ?_, fun b => osKept_trans (hm.os b) (hos b),
      fun b a ha => ?_, fun b i h1 h2 => ?_, fun b => ?_, fun b => ?_⟩
    · obtain ⟨p1, v1, r1⟩ := hm.fr b a ha
      obtain ⟨p2, v2, r2⟩ := mf b a ha
      exact ⟨p2.trans p1, v2.trans v1, r2.trans r1⟩
    · obtain ⟨p1, v1⟩ := hm.pk b a ha
      obtain ⟨p2, v2⟩ := pk b a ha
      exact ⟨p2.trans p1, v2.trans v1⟩
    · refine Ossl.lowEq_mono hlw ?_
      exact sub_after (sub01 sec lo sp) (by rw [hm.spEq false]; have := G.lt; omega)
    · rw [(abi b).2.2.1]; exact hm.spEq b
    · rw [(abi b).2.2.2.2 i h1 h2]; exact hm.vlo b i h1 h2
    · rw [kstk b a (G.frame_stk B ha) (G.below_frame' ha)]
      exact hm.frame b a ha
    · rw [(abi b).2.2.2.1 _ (by omega) (by omega)]; exact hm.r20 b i h1 h2
    · rw [(abi b).2.2.2.1 _ (by decide) (by decide)]; exact hm.r29 b
    · have := (hpost b).2.2.2.2.2
      rw [show (T b).regs.read 0 = (T false).regs.read 0#5 from tbB b] at this
      exact this
  refine h T ((T false).regs.read 0#5) mid (fun b => (abi b).2.1.trans (h30 b)) tbB
    (fun b i h1 h2 => (abi b).2.2.2.1 i h1 h2) (fun b => ?_) (fun b a ha => ?_) (fun b a ha => ?_)
  · have := (hpost b).2.2.2.1
    rw [show (T b).regs.read 0 = (T false).regs.read 0#5 from tbB b] at this
    exact this
  · have := (hpost b).2.2.2.2.1
    rw [show (T b).regs.read 0 = (T false).regs.read 0#5 from tbB b] at this
    exact this a ha
  · have e := errStatic_facts ha
    refine ((hpost b).2.2.1.2.1 a ?_).2.2
    rintro (h' | h' | h' | h' | h')
    · exact h'.2.2 e.1
    · exact e.2.1 h'
    · rw [hm.spEq b] at h'; exact B.stk_img (G.below_sub h') e.1
    · exact e.2.2.1 h'
    · exact h'

/-! ## `CRYPTO_set_thread_local(0, st, dtor)` -/

set_option maxHeartbeats 1000000 in
theorem scall (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs) {st : BitVec 64}
    (hm : Mid S env L lo sp sec spa fs FM HInv (L ++ [(st, 400)]) R bh nh th U)
    (r dtor : BitVec 64) (hpc : ∀ b, (U b).pc = 0x1006758#64) (h30 : ∀ b, (U b).regs.read 30#5 = r)
    (h0 : ∀ b, (U b).regs.read 0#5 = 0#64) (h1 : ∀ b, (U b).regs.read 1#5 = st)
    (h2 : ∀ b, (U b).regs.read 2#5 = dtor) (hI : ∀ b, SetTL.Init (U b).mem)
    (hst : ∀ a, InRange st 400 a → ¬ InImage a ∧ ¬ env.others a)
    (hR : 40 ≤ R) (hb : mallocPhysCost 40 ≤ bh) (hn : mapCountCost 40 ≤ nh)
    (ht : mapByteCost 40 ≤ th)
    (h : ∀ (T : Bool → State) (tb : BitVec 64),
      Mid S env L lo sp sec spa fs FM HInv (L ++ [(st, 400)] ++ [(tb, 40)]) R
        (bh - mallocPhysCost 40) (nh - mapCountCost 40) (th - mapByteCost 40) T →
      (∀ b, (T b).pc = r) → (∀ b, (T b).regs.read 0#5 = 1#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      (∀ b, FreshBlock env.others (L ++ [(st, 400)]) (T b).mem tb 40) →
      (∀ b a, InRange st 400 a → (T b).mem.perm a = (U b).mem.perm a ∧
        (T b).mem.vmMeta a = (U b).mem.vmMeta a ∧ (T b).mem.read8 a = (U b).mem.read8 a) →
      (∀ b, (T b).mem.read32 0x1011020#64 = 2#32 ∧ (T b).mem.read32 0x1011024#64 = 1#32 ∧
        (T b).mem.read32 0x1011028#64 = 0#32 ∧ (T b).mem.read64 tdTsdAddr = muslTsdAddr ∧
        (T b).mem.read64 muslTsdAddr = tb ∧ (T b).mem.read64 tb = st) →
      Reach k S T Q) : Reach k S U Q := by
  have hlo := G.lo_le B
  have s0 : ¬ (sig0 sec lo sp).regs 0#5 := fun h' => h'.2 rfl
  have s30 : ¬ (sig0 sec lo sp).regs 30#5 := fun h' => B.sig_30 h'.1
  refine setTL_first hP hH env (L ++ [(st, 400)]) lo spa st dtor r (sig0 sec lo sp) R bh nh th
    (fun b => (hm.good b).2.1) (fun b => (hm.good b).2.2) hm.img (B.envOk' hm.ek) hpc hm.spEq
    (G.spa_al B) (by omega) (by have := B.sp48; have := G.lt; omega)
    (fun b a ha => hm.stkU B G b ha) (fun a ha => B.oth a (G.below_sub ha)) (fun a ha => ?_)
    s0 s30 (low0 hm.low ((h0 false).trans (h0 true).symm)) h0 h1 h2 h30
    (fun b => by rw [B.spEq b]; have := G.lt; omega) (fun b => by have := B.nret; rw [← B.x30 b] at this; exact this) hI
    hm.hinv hR hb hn ht (fun T tb D => ?_)
  · rcases ha with ha | ha
    · rcases B.secm a ha with h' | h'
      · exact Or.inl (inLive_of_app h')
      · exact Or.inr h'
    · exact Or.inr (B.oth a ha)
  have hfp : ∀ b a, HeapCallFp env (L ++ [(st, 400)]) lo (U b) SetTL.SetW a →
      Fp env L lo sp a := by
    intro b a h'
    rcases h' with h' | h' | h' | h' | h'
    · exact Or.inl ⟨fun hl => h'.1 (inLive_of_app hl), h'.2⟩
    · exact Or.inr (Or.inl h')
    · rw [hm.spEq b] at h'; exact Or.inr (Or.inr (Or.inl (G.below_sub h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (SetTL.setW_facts h').1)))
  have nfpS : ∀ b a, stackBelow lo sp a → ¬ stackBelow lo spa a →
      ¬ HeapCallFp env (L ++ [(st, 400)]) lo (U b) SetTL.SetW a := by
    intro b a hs hb h'
    rcases h' with h' | h' | h' | h' | h'
    · exact h'.2.1 (B.oth a hs)
    · exact B.stk_img hs (Ossl.heapStatic_image' h')
    · rw [hm.spEq b] at h'; exact hb h'
    · exact B.stk_img hs (Ossl.errno_image' h')
    · exact B.stk_img hs (SetTL.setW_facts h').2.2.2.1
  have nfpB : ∀ b a, InRange st 400 a → ¬ HeapCallFp env (L ++ [(st, 400)]) lo (U b) SetTL.SetW a := by
    intro b a hs h'
    rcases h' with h' | h' | h' | h' | h'
    · exact h'.1 (inLive_last hs)
    · exact (hst a hs).1 (Ossl.heapStatic_image' h')
    · rw [hm.spEq b] at h'; exact (hst a hs).2 (B.oth a (G.below_sub h'))
    · exact (hst a hs).1 (Ossl.errno_image' h')
    · exact (hst a hs).1 (SetTL.setW_facts h').2.2.2.1
  have mid : Mid S env L lo sp sec spa fs FM HInv (L ++ [(st, 400)] ++ [(tb, 40)]) R
      (bh - mallocPhysCost 40) (nh - mapCountCost 40) (th - mapByteCost 40) T := by
    refine ⟨fun b => ⟨code_of_loaded (D.img b), (D.abi b).1, (D.dit b).trans (hm.good b).2.2⟩,
      D.img, fun b => Ossl.envKept_trans' (hm.ek b) (D.ek b), fun b a ha => ?_, fun b a ha => ?_,
      ?_, fun b => ?_, fun b i h1 h2 => ?_, fun b => osKept_trans (hm.os b) (D.os b),
      fun b a ha => ?_, fun b i h1 h2 => ?_, fun b => ?_, D.hinv⟩
    · obtain ⟨p1, v1, r1⟩ := hm.fr b a ha
      obtain ⟨p2, v2, r2⟩ := D.fr b a (fun h' => ha (hfp b a h'))
      exact ⟨p2.trans p1, v2.trans v1, r2.trans r1⟩
    · obtain ⟨p1, v1⟩ := hm.pk b a ha
      have ha' : env.others a ∨ InLive (L ++ [(st, 400)]) a := by
        rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr (inLive_of_app ha)
      obtain ⟨p2, v2⟩ := D.pk b a ha'
      exact ⟨p2.trans p1, v2.trans v1⟩
    · refine Ossl.lowEq_mono D.low ?_
      exact sub_after (sub0 sec lo sp) (by have := G.lt; omega)
    · rw [(D.abi b).2.2.1]; exact hm.spEq b
    · rw [(D.abi b).2.2.2.2 i h1 h2]; exact hm.vlo b i h1 h2
    · rw [(D.fr b a (nfpS b a (G.frame_stk B ha) (G.below_frame' ha))).2.2]
      exact hm.frame b a ha
    · rw [(D.abi b).2.2.2.1 _ (by omega) (by omega)]; exact hm.r20 b i h1 h2
    · rw [(D.abi b).2.2.2.1 _ (by decide) (by decide)]; exact hm.r29 b
  refine h T tb mid (fun b => (D.abi b).2.1.trans (h30 b)) D.x0
    (fun b i h1 h2 => (D.abi b).2.2.2.1 i h1 h2) D.fresh (fun b a ha => D.fr b a (nfpB b a ha))
    (fun b => ⟨D.once b, D.created b, D.key b, D.tsd b, D.tsd0 b, D.tab0 b⟩)

end calls

/-! ## The end of a first use -/

/-- What the first use leaves at the return, `T b`, from the entry `S b`. -/
structure Fin (S : Bool → State) (env : HeapEnv) (L : Live) (lo sp : BitVec 64) (sec : Secrets)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (R bh nh th : Nat)
    (st tb : BitVec 64) (T : Bool → State) : Prop where
  abi : ∀ b, AbiReturn (S b) (T b)
  dit : ∀ b, (T b).dit = (S b).dit
  ek : ∀ b, EnvKept (S b) (T b)
  img : ∀ b, ImageLoaded (T b)
  os : ∀ b, OsKept (S b) (T b)
  fr : ∀ b, MemFrame (Fp env L lo sp) (S b) (T b)
  pk : ∀ b, PermKept (fun a => env.others a ∨ InLive L a) (S b) (T b)
  low : LowEq (sig sec lo sp) (T false) (T true)
  fst : ∀ b, FreshBlock env.others L (T b).mem st 400
  ftb : ∀ b, FreshBlock env.others (L ++ [(st, 400)]) (T b).mem tb 40
  hinv : ∀ b, HInv env (L ++ [(st, 400)] ++ [(tb, 40)]) R bh nh th (T b)
  ready : ∀ b, Ready env (T b) st tb 0 0

section fin

variable {k : State → State} {S U : Bool → State} {env : HeapEnv}
  {L : Live} {lo sp ret spa : BitVec 64} {fs : Nat} {sec : Secrets} {FM : Bool → Memory}
  {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop} {R bh nh th : Nat}

theorem fresh_facts {others : BitVec 64 → Prop} {L : Live} {m : Memory} {p : BitVec 64} {n : Nat}
    (h : FreshBlock others L m p n) {a : BitVec 64} (ha : InRange p n a) :
    ¬ InImage a ∧ ¬ others a ∧ ¬ InLive L a :=
  ⟨(h.2.2.2.2 a ha).2.2.2, (h.2.2.2.2 a ha).2.2.1, (h.2.2.2.2 a ha).2.1⟩

theorem fresh_keep {others : BitVec 64 → Prop} {L : Live} {m m' : Memory} {p : BitVec 64} {n : Nat}
    (h : FreshBlock others L m p n) (hp : ∀ a, InRange p n a → m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) :
    FreshBlock others L m' p n :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a ha => ⟨isRw_congr (hp a ha) (h.2.2.2.2 a ha).1, (h.2.2.2.2 a ha).2⟩⟩

theorem fresh_app {others : BitVec 64 → Prop} {L : Live} {e : BitVec 64 × Nat} {m : Memory}
    {p : BitVec 64} {n : Nat} (h : FreshBlock others (L ++ [e]) m p n) : FreshBlock others L m p n :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a ha => ⟨(h.2.2.2.2 a ha).1, fun hl => (h.2.2.2.2 a ha).2.1
    (inLive_of_app hl), (h.2.2.2.2 a ha).2.2⟩⟩

theorem static_not_st {st : BitVec 64} (hst : ∀ a, InRange st 400 a → ¬ InImage a)
    (x : BitVec 64) (n : Nat) (hx : ∀ i, i < n → ErrStatic (x + BitVec.ofNat 64 i)) :
    ∀ i, i < n → ¬ InRange st 400 (x + BitVec.ofNat 64 i) :=
  fun i hi h' => hst _ h' (errStatic_image (hx i hi))

set_option maxHeartbeats 1000000 in
/-- The return, from the invariant after `CRYPTO_set_thread_local`: the registers `Rg` (the
callee-saved ones restored), memory `M` (the writes to `st` of the tail). -/
theorem fin_of (hH : HeapOk_v2 (kernelProgram k) HInv) (B : Base S env L lo sp ret sec)
    {st tb : BitVec 64}
    (hm : Mid S env L lo sp sec spa fs FM HInv (L ++ [(st, 400)] ++ [(tb, 40)]) R bh nh th U)
    (Rg : Bool → RegFile) (P : Bool → PState) (M : Bool → Memory)
    (hR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (Rg b).read i = (S b).regs.read i)
    (hl : ∀ i, ¬ (sig sec lo sp).regs i → (Rg false).read i = (Rg true).read i)
    (hw : ∀ b, Wrote (InRange st 400) (U b).mem (M b))
    (hsame : ∀ a, InRange st 400 a → (M false).read8 a = (M true).read8 a)
    (fst : ∀ b, FreshBlock env.others L (U b).mem st 400)
    (ftb : ∀ b, FreshBlock env.others (L ++ [(st, 400)]) (U b).mem tb 40)
    (hstat : ∀ b, (U b).mem.read32 0x1011020#64 = 2#32 ∧ (U b).mem.read32 0x1011024#64 = 1#32 ∧
        (U b).mem.read32 0x1011028#64 = 0#32 ∧ (U b).mem.read64 tdTsdAddr = muslTsdAddr ∧
        (U b).mem.read64 muslTsdAddr = tb ∧ (U b).mem.read64 tb = st)
    (htop : ∀ b, (M b).read32 (st + 0x180#64) = 0#32)
    (hbot : ∀ b, (M b).read32 (st + 0x184#64) = 0#32)
    (hdata : ∀ b j, j < 16 → (M b).read64 (slot st j + 8#64) = 0#64)
    (hfree : ∀ b, (M b).read64 (st + 0x188#64) = 0#64) :
    Fin S env L lo sp sec HInv R bh nh th st tb
      (fun b => { U b with regs := Rg b, pstate := P b, sp := sp, pc := ret, mem := M b }) := by
  have stI : ∀ a, InRange st 400 a → ¬ InImage a := fun a ha => (fresh_facts (fst false) ha).1
  have stFp : ∀ a, InRange st 400 a → Fp env L lo sp a := fun a ha =>
    Or.inl ⟨(fresh_facts (fst false) ha).2.2, (fresh_facts (fst false) ha).2.1, stI a ha⟩
  have tbst : ∀ a, InRange tb 40 a → ¬ InRange st 400 a := fun a ha h' =>
    (fresh_facts (ftb false) ha).2.2 (inLive_last h')
  have htb64 : tb.toNat + 40 < 2 ^ 64 := by have := (ftb false).2.2.2.1; omega
  have hst64 : st.toNat + 400 < 2 ^ 64 := by have := (fst false).2.2.2.1; omega
  have r32 : ∀ b x, (∀ i, i < 4 → ErrStatic (x + BitVec.ofNat 64 i)) →
      (M b).read32 x = (U b).mem.read32 x := fun b x hx =>
    read32_wrote (hw b) (static_not_st stI x 4 hx)
  have r64 : ∀ b x, (∀ i, i < 8 → ErrStatic (x + BitVec.ofNat 64 i)) →
      (M b).read64 x = (U b).mem.read64 x := fun b x hx =>
    read64_wrote (hw b) (static_not_st stI x 8 hx)
  obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hm.low
  refine ⟨fun b => ⟨(hm.good b).2.1, (B.x30 b).symm, (B.spEq b).symm, hR b,
      fun i h1 h2 => hm.vlo b i h1 h2⟩, fun b => (hm.good b).2.2.trans (B.dit b).symm,
    fun b => Ossl.envKept_trans' (hm.ek b) (Ossl.envKept_of_wrote (hw b) stI rfl),
    fun b => imageLoaded_of (hm.img b) (hw b) (fun x hx hg => stI x hx (Ossl.got_image hg))
      (fun x hx => ((fst b).2.2.2.2 x hx).1),
    fun b => hm.os b, fun b a ha => ?_, fun b a ha => ?_, ?_,
    fun b => fresh_keep (fst b) (fun a _ => ⟨(hw b).perm a, (hw b).vm a⟩),
    fun b => fresh_keep (ftb b) (fun a _ => ⟨(hw b).perm a, (hw b).vm a⟩), fun b => ?_,
    fun b => ?_⟩
  · obtain ⟨p1, v1, r1⟩ := hm.fr b a ha
    exact ⟨((hw b).perm a).trans p1, ((hw b).vm a).trans v1,
      ((hw b).rd a (fun h' => ha (stFp a h'))).trans r1⟩
  · obtain ⟨p1, v1⟩ := hm.pk b a ha
    exact ⟨((hw b).perm a).trans p1, ((hw b).vm a).trans v1⟩
  · refine ⟨hl, lvl, lvh, fun h' => absurd trivial h', fun a => ?_, fun a => ?_, fun a ha => ?_,
      rfl, rfl, ltp, lfpsr, ldit, lexcl, lst, los⟩
    · show (M false).perm a = (M true).perm a
      rw [(hw false).perm, (hw true).perm]; exact lperm a
    · show (M false).vmMeta a = (M true).vmMeta a
      rw [(hw false).vm, (hw true).vm]; exact lvm a
    · show (M false).read8 a = (M true).read8 a
      by_cases h' : InRange st 400 a
      · exact hsame a h'
      · rw [(hw false).rd a h', (hw true).rd a h']; exact lmem a ha
  · refine hH.frame env _ R bh nh th (U b) _ (hm.hinv b)
      ⟨fun a => ⟨(hw b).perm a, (hw b).vm a⟩, fun a h1 _ _ => (hw b).rd a
        (fun h' => h1 (inLive_of_app (inLive_last h'))), rfl, rfl, rfl, rfl⟩
  · obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hstat b
    have own : ∀ {L' : Live} {p : BitVec 64} {n : Nat}, FreshBlock env.others L' (U b).mem p n →
        Owned env (M b) p n := fun h' =>
      ⟨h'.1, h'.2.2.1, h'.2.2.2.1, fun a ha => ⟨(hw b).isRw (h'.2.2.2.2 a ha).1, (h'.2.2.2.2 a ha).2.2.1,
        (h'.2.2.2.2 a ha).2.2.2⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, own (fst b), own (ftb b), fun a h1 h2 => tbst a h2 h1,
      by decide, by decide, htop b, hbot b, hdata b, hfree b⟩
    · show (M b).read32 0x1011020#64 = _
      rw [r32 b _ (es_bss _ (by decide) (by decide))]; exact o1
    · show (M b).read32 0x1011024#64 = _
      rw [r32 b _ (es_bss _ (by decide) (by decide))]; exact o2
    · show (M b).read32 0x1011028#64 = _
      rw [r32 b _ (es_bss _ (by decide) (by decide))]; exact o3
    · show (M b).read64 tdTsdAddr = _
      rw [r64 b _ es_tsd]; exact o4
    · show (M b).read64 muslTsdAddr = _
      rw [r64 b _ es_musl]; exact o5
    · show (M b).read64 tb = _
      rw [read64_wrote (hw b) (fun i hi => tbst _ (inRange_add tb 40 i htb64 (by omega)))]
      exact o6

end fin

/-! ## The whole call contract from the run -/

theorem cost40 : mallocPhysCost 40 = mallocPhysCost 400 := by simp [mallocPhysCost, mmapThreshold]
theorem count40 : mapCountCost 40 = mapCountCost 400 := rfl
theorem bytes40 : mapByteCost 40 = mapByteCost 400 := by simp [mapByteCost, mmapThreshold]

set_option maxHeartbeats 1000000 in
/-- An ERR function's `CtCallOut` on the first use, from its lockstep run (`Fin` at the return). -/
theorem ct_first (k : State → State)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) HInv) (env : HeapEnv)
    {entry ret0 : BitVec 64} (hsites : returnSites entry = [ret0])
    (hq : qcode ret0 = false) (hn : ¬ (0x1006758 ≤ ret0.toNat ∧ ret0.toNat < 0x1006834))
    {Post : ErrArgs → Live → State → State → Prop} (X : State → Prop)
    (hpost : ∀ p N s₀ s, p.Q = [] → ErrCallPost HInv EInv env p [] N s₀ s → X s → Post p N s₀ s)
    (run : ∀ (S : Bool → State) (L : Live) (lo sp : BitVec 64) (sec : Secrets) (R bc nc tc : Nat),
      (∀ b, (S b).pc = entry) → Base S env L lo sp ret0 sec → (∀ b, HInv env L R bc nc tc (S b)) →
      400 ≤ R → errFirstPhys ≤ bc → errFirstCount ≤ nc → errFirstBytes ≤ tc →
      Reach k S S (fun T => ∃ st tb, Fin S env L lo sp sec HInv R
        (bc - mallocPhysCost 400 - mallocPhysCost 40) (nc - mapCountCost 400 - mapCountCost 40)
        (tc - mapByteCost 400 - mapByteCost 40) st tb T ∧ ∀ b, X (T b))) :
    CtCallOut (kernelProgram k) entry (fun p s => ErrCallPre HInv EInv env p s ∧ p.O = [])
      (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀) Post := by
  refine ctCallOut_of_nruns k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨henv1, hdit1, hal1, hra1, ⟨hH1, hE1, -, hcred, hR400, hsec, hs30, ⟨hlo1, hsp48, hstk1⟩,
    hoth1⟩, hO⟩ := h1
  obtain ⟨henv2, hdit2, -, hra2, ⟨hH2, hE2, -, -, -, -, -, ⟨-, -, hstk2⟩, -⟩, -⟩ := h2
  rw [hsites, List.mem_singleton] at hra1 hra2
  have lsp : s1.sp = s2.sp := hlow.2.2.2.2.2.2.2.1
  have lst : s1.status = s2.status := hlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lpc : s1.pc = s2.pc := hlow.2.2.2.2.2.2.2.2.1
  obtain ⟨hQ, hz1⟩ : p.Q = [] ∧ ErrZero s1 := by
    rcases hE1 with ⟨-, h, h'⟩ | ⟨st, tb, top, bot, h, -⟩
    · exact ⟨h, h'⟩
    · rw [hO] at h; exact absurd h (by simp)
  have hz2 : ErrZero s2 := by
    rcases hE2 with ⟨-, -, h'⟩ | ⟨st, tb, top, bot, h, -⟩
    · exact h'
    · rw [hO] at h; exact absurd h (by simp)
  obtain ⟨S, hS⟩ : ∃ S : Bool → State, S = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have S1 : S false = s1 := by rw [hS]; rfl
  have S2 : S true = s2 := by rw [hS]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (S b) := by
    intro P a c b; cases b
    · rw [S1]; exact a
    · rw [S2]; exact c
  have hlo : p.stackLo.toNat + 16384 ≤ s1.sp.toNat := hlo1
  have live : ∀ a, InLive p.L a → ¬ InImage a := by
    rintro a ⟨e, he, hr⟩
    exact (((hH.live env p.L p.R p.b p.n p.t s1 hH1).2 e he).2 a hr).2.2
  have B : Base S env p.L p.stackLo s1.sp ret0 p.sec := by
    refine ⟨both (P := fun s => s.status = .Running) hrun1 (lst ▸ hrun1), both (P := fun s => s.dit = true) hdit1 hdit2, both (P := ImageLoaded) hi1 hi2,
      both (P := EnvOk) henv1 henv2,
      both (P := fun s => s.sp = s1.sp) rfl lsp.symm, hal1, hlo, hsp48,
      both (P := fun s => ∀ a, stackBelow p.stackLo s1.sp a → IsRw s.mem a ∧ ¬ InImage a)
        hstk1 (fun a h => hstk2 a (lsp ▸ h)), hoth1, fun a ha => ?_, live, hs30, ?_,
      both (P := fun s => s.regs.read 30#5 = ret0) hra1 hra2, hq, hn, both (P := ErrZero) hz1 hz2⟩
    · rcases hsec a ha with h | h
      · exact Or.inl h.1
      · exact Or.inr h
    · rw [S1, S2]; exact hlow
  obtain ⟨c1, c2, c3⟩ := hcred hO
  obtain ⟨tr, T, hruns, hcs, heqv, st, tb, F, hX⟩ :=
    run S p.L p.stackLo s1.sp p.sec p.R p.b p.n p.t
      (both (P := fun s => s.pc = entry) hpc1 (lpc ▸ hpc1)) B (both (P := HInv env p.L p.R p.b p.n p.t) hH1 hH2) hR400 c1 c2 c3
      (fun b => by rw [B.spEq b]; exact Nat.le_refl _)
  have hN : ([(st, 400), (tb, 40)] : Live) ≠ [] := by simp
  have post : ∀ b, ErrCallPost HInv EInv env p [] [(st, 400), (tb, 40)] (S b) (T b) := by
    intro b
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := F.os b
    refine ⟨⟨F.abi b, fun a ha => F.fr b a (fun h' => ha ?_),
      fun a ha => F.pk b a (ha.elim Or.inl (fun h => Or.inr h.1)), o1, o2, o3, o4, o5, o6, o7⟩,
      fun h => absurd hO h, fun e he => ?_, ?_⟩
    · rcases h' with h' | h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl (by rw [B.spEq b]; exact h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact F.fst b
      · exact fresh_app (F.ftb b)
    · dsimp only
      rw [if_neg hN, Nat.one_mul, Nat.one_mul, Nat.one_mul]
      refine ⟨?_, ?_⟩
      · have e : p.L ++ [(st, 400), (tb, 40)] = p.L ++ [(st, 400)] ++ [(tb, 40)] := by simp
        have e1 : p.b - errFirstPhys = p.b - mallocPhysCost 400 - mallocPhysCost 40 := by
          rw [cost40]; unfold errFirstPhys; omega
        have e2 : p.n - errFirstCount = p.n - mapCountCost 400 - mapCountCost 40 := by
          rw [count40]; unfold errFirstCount; omega
        have e3 : p.t - errFirstBytes = p.t - mapByteCost 400 - mapByteCost 40 := by
          rw [bytes40]; unfold errFirstBytes; omega
        rw [e, e1, e2, e3]
        exact F.hinv b
      · rw [hO, List.nil_append]
        exact Or.inr ⟨st, tb, 0, 0, rfl, F.ready b, (ring_empty _ _ 0 (by decide)).symm⟩
  have r1 := hruns false
  have r2 := hruns true
  have d1 := hcs false
  have d2 := hcs true
  have p1 := post false
  have p2 := post true
  have x1 := hX false
  have x2 := hX true
  have ek1 := F.ek false
  have ek2 := F.ek true
  have dt1 := F.dit false
  have dt2 := F.dit true
  have low := F.low
  rw [S1] at r1 d1 p1 ek1 dt1
  rw [S2] at r2 d2 p2 ek2 dt2
  exact ⟨T false, T true, tr false, tr true, r1, r2, d1, d2, heqv, F.img false, F.img true,
    [(st, 400), (tb, 40)], low, ⟨ek1, dt1, hpost p _ _ _ hQ p1 x1⟩, ⟨ek2, dt2, hpost p _ _ _ hQ p2 x2⟩⟩

/-! ## The invariant after a prologue -/

section pro

variable {k : State → State} {S : Bool → State} {env : HeapEnv}
  {L : Live} {lo sp ret spa : BitVec 64} {fs : Nat} {sec : Secrets}
  {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop} {R bh nh th : Nat}

theorem mid_pro (hH : HeapOk_v2 (kernelProgram k) HInv) (B : Base S env L lo sp ret sec)
    (G : Geo lo sp spa fs) (FM : Bool → Memory)
    (hw : ∀ b, Wrote (InRange spa fs) (S b).mem (FM b))
    (hinv : ∀ b, HInv env L R bh nh th (S b)) (Rg : Bool → RegFile) (pc : BitVec 64)
    (h20 : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 → (Rg b).read i = (S b).regs.read i)
    (h29 : ∀ b, (Rg b).read 29#5 = spa)
    (hl : ∀ i, ¬ (sig sec lo sp).regs i → (Rg false).read i = (Rg true).read i) :
    Mid S env L lo sp sec spa fs FM HInv L R bh nh th
      (fun b => { S b with regs := Rg b, sp := spa, pc := pc, mem := FM b }) := by
  have img : ∀ b, ImageLoaded ({ S b with regs := Rg b, sp := spa, pc := pc, mem := FM b }) :=
    fun b => imageLoaded_of (B.img b) (hw b)
      (fun x hx hg => B.stk_img (G.frame_stk B hx) (got_image hg))
      (fun x hx => (B.stk b x (G.frame_stk B hx)).1)
  obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := B.low
  refine ⟨fun b => ⟨code_of_loaded (img b), B.run b, B.dit b⟩, img,
    fun b => envKept_of_wrote (hw b) (fun a ha => B.stk_img (G.frame_stk B ha)) rfl,
    fun b a ha => ⟨(hw b).perm a, (hw b).vm a, (hw b).rd a
      (fun h' => ha (Or.inr (Or.inr (Or.inl (G.frame_stk B h')))))⟩,
    fun b a _ => ⟨(hw b).perm a, (hw b).vm a⟩, ⟨hl, fun i hi => lvl i (fun h' => hi (Or.inl h')),
      fun i hi => absurd trivial hi, fun h' => absurd trivial h', fun a => ?_, fun a => ?_,
      fun a ha => ?_, rfl, rfl, ltp, lfpsr, ldit, lexcl, lst, los⟩,
    fun b => rfl, fun b i _ _ => rfl, fun b => osKept_of_eq rfl, fun b a _ => rfl, h20, h29,
    fun b => ?_⟩
  · show (FM false).perm a = (FM true).perm a
    rw [(hw false).perm, (hw true).perm]; exact lperm a
  · show (FM false).vmMeta a = (FM true).vmMeta a
    rw [(hw false).vm, (hw true).vm]; exact lvm a
  · show (FM false).read8 a = (FM true).read8 a
    have hn : ¬ InRange spa fs a := fun h' => ha (Or.inr (G.frame_stk B h'))
    rw [(hw false).rd a hn, (hw true).rd a hn]
    exact lmem a (fun h' => ha (Or.inl h'))
  · exact hH.frame env L R bh nh th (S b) _ (hinv b)
      ⟨fun a => ⟨(hw b).perm a, (hw b).vm a⟩, fun a _ h2 _ => (hw b).rd a
        (fun h' => h2 (B.oth a (G.frame_stk B h'))), rfl, rfl, rfl, rfl⟩

end pro

/-! ## Small facts for the runs -/

section run

variable {k : State → State} {S U : Bool → State} {Q : (Bool → State) → Prop} {env : HeapEnv}
  {L : Live} {lo sp ret spa : BitVec 64} {fs : Nat} {sec : Secrets} {FM : Bool → Memory}
  {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop} {Lh : Live} {R bh nh th : Nat}

theorem hne_of (B : Base S env L lo sp ret sec) :
    ∀ (pc : BitVec 64), qcode pc = true → ∀ b, pc ≠ (S b).regs.read 30 :=
  fun pc hq b => ne_ra (by show qcode ((S b).regs.read 30#5) = false; rw [B.x30 b]; exact B.qret) hq

theorem frame_in (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs) (c i : Nat)
    (h : c + i < fs) : InRange spa fs (spa + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add spa fs _ (G.fit B) h

theorem frame64 (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs)
    (hm : Mid S env L lo sp sec spa fs FM HInv Lh R bh nh th U) (b : Bool) (c : Nat)
    (hc : c + 8 ≤ fs) :
    (U b).mem.read64 (spa + BitVec.ofNat 64 c) = (FM b).read64 (spa + BitVec.ofNat 64 c) :=
  read64_congr (P := InRange spa fs) (fun a h => (hm.frame b a h).symm) _
    (fun i hi => frame_in B G c i (by omega)) |>.symm

theorem frameRwN (B : Base S env L lo sp ret sec) (G : Geo lo sp spa fs)
    (hm : Mid S env L lo sp sec spa fs FM HInv Lh R bh nh th U) (b : Bool) (c : Nat)
    (hc : c + 8 ≤ fs) : RwN (U b).mem (spa + BitVec.ofNat 64 c) 8 :=
  fun i hi => hm.frameRw B G b (frame_in B G c i (by omega))

theorem blk_in {st : BitVec 64} (hst : st.toNat + 400 < 2 ^ 64) (c i : Nat) (h : c + i < 400) :
    InRange st 400 (st + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add st 400 _ hst h

theorem zero32 {m : Memory} {st : BitVec 64} (hst : st.toNat + 400 < 2 ^ 64)
    (hz : ∀ a, InRange st 400 a → m.read8 a = 0#8) (c : Nat) (hc : c + 4 ≤ 400) :
    m.read32 (st + BitVec.ofNat 64 c) = 0#32 :=
  tl0_read32_of_readLe (tl0_readLe_zero m 4 _ fun i hi => hz _ (blk_in hst c i (by omega)))
    (by decide)

theorem zero64 {m : Memory} {st : BitVec 64} (hst : st.toNat + 400 < 2 ^ 64)
    (hz : ∀ a, InRange st 400 a → m.read8 a = 0#8) (c : Nat) (hc : c + 8 ≤ 400) :
    m.read64 (st + BitVec.ofNat 64 c) = 0#64 :=
  tl0_read64_of_readLe (tl0_readLe_zero m 8 _ fun i hi => hz _ (blk_in hst c i (by omega)))

theorem blk_rw {m : Memory} {st : BitVec 64} (hst : st.toNat + 400 < 2 ^ 64)
    (hz : ∀ a, InRange st 400 a → IsRw m a) (c n : Nat) (hc : c + n ≤ 400) :
    RwN m (st + BitVec.ofNat 64 c) n :=
  fun i hi => hz _ (blk_in hst c i (by omega))

end run

/-! ## `ERR_get_error`: the tail on the ready path with the zeroed block -/

section get

variable {k : State → State} {S U : Bool → State} {env : HeapEnv}
  {L : Live} {lo sp ret spa : BitVec 64} {sec : Secrets} {FM : Bool → Memory}
  {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop} {R bh nh th : Nat}

/-- What the end of `ERR_get_error`'s first use gives. -/
def GetQ (S : Bool → State) (env : HeapEnv) (L : Live) (lo sp : BitVec 64) (sec : Secrets)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (R bh nh th : Nat)
    (T : Bool → State) : Prop :=
  ∃ st tb, Fin S env L lo sp sec HInv R bh nh th st tb T ∧
    ∀ b, ((T b).regs.read 0).setWidth 32 = 0#32

/-- The frame `ERR_get_error`'s prologue writes at `spa = sp - 48`. -/
def gFM (m : Memory) (spa x29 ret x22 x21 x20 x19 : BitVec 64) : Memory :=
  (((((m.write64 spa x29).write64 (spa + 8#64) ret).write64 (spa + 16#64) x22).write64
    (spa + 16#64 + 8#64) x21).write64 (spa + 32#64) x20).write64 (spa + 32#64 + 8#64) x19

set_option maxHeartbeats 2000000 in
theorem get_tail (hH : HeapOk_v2 (kernelProgram k) HInv) (B : Base S env L lo sp ret sec)
    (G : Geo lo sp spa 48) {st tb : BitVec 64}
    (hm : Mid S env L lo sp sec spa 48 FM HInv (L ++ [(st, 400)] ++ [(tb, 40)]) R bh nh th U)
    (hfm : ∀ b, (FM b).read64 (spa + BitVec.ofNat 64 0) = (S b).regs.read 29#5 ∧
      (FM b).read64 (spa + BitVec.ofNat 64 8) = ret ∧
      (FM b).read64 (spa + BitVec.ofNat 64 16) = (S b).regs.read 22#5 ∧
      (FM b).read64 (spa + BitVec.ofNat 64 24) = (S b).regs.read 21#5 ∧
      (FM b).read64 (spa + BitVec.ofNat 64 32) = (S b).regs.read 20#5 ∧
      (FM b).read64 (spa + BitVec.ofNat 64 40) = (S b).regs.read 19#5)
    (hpc : ∀ b, (U b).pc = 0x1004db8#64) (h0 : ∀ b, (U b).regs.read 0#5 = 1#64)
    (h19 : ∀ b, (U b).regs.read 19#5 = st)
    (fst : ∀ b, FreshBlock env.others L (U b).mem st 400)
    (ftb : ∀ b, FreshBlock env.others (L ++ [(st, 400)]) (U b).mem tb 40)
    (hz : ∀ b a, InRange st 400 a → (U b).mem.read8 a = 0#8)
    (hstat : ∀ b, (U b).mem.read32 0x1011020#64 = 2#32 ∧ (U b).mem.read32 0x1011024#64 = 1#32 ∧
        (U b).mem.read32 0x1011028#64 = 0#32 ∧ (U b).mem.read64 tdTsdAddr = muslTsdAddr ∧
        (U b).mem.read64 muslTsdAddr = tb ∧ (U b).mem.read64 tb = st) :
    Reach k S U (GetQ S env L lo sp sec HInv R bh nh th) := by
  have hne := hne_of B
  have hst64 : st.toNat + 400 < 2 ^ 64 := by have := (fst false).2.2.2.1; omega
  have hg : Good U := hm.good
  have alspa : (spa &&& 0xf#64 == 0#64) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    rw [show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := G.spa_al B
    simp only [BitVec.toNat_ofNat]
    omega
  have rwst : ∀ b c n, c + n ≤ 400 → RwN (U b).mem (st + BitVec.ofNat 64 c) n :=
    fun b c n h => blk_rw hst64 (fun a ha => ((fst b).2.2.2.2 a ha).1) c n h
  -- cbnz w0 (taken)
  refine stepA 0x1004db8#64 15800 (.cbz .W32 true (.gpr 0#5) 0xffffffffffffff9c#64)
    (fun _ s => { s with pc := 0x1004d54#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h0 b, hpc b,
      CpuState.setPC]
  -- ldr w8, [x19, #0x184]
  refine stepLdr 0x1004d54#64 15700 .W32 .W32 8#5 (.Offset (.gpr 19#5) 0x184#64) (st + 0x184#64)
    (fun _ => (BitVec.ofNat 32 0).setWidth 64) rfl rfl (by decide) (by decide) rfl hg
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => rwst b 0x184 4 (by omega)) (fun b => ?_) ?_
  · show ((U b).regs.read 19#5 + 0x184#64, none) = _
    rw [h19 b]
  · show ((((U b).mem.read32 (st + 0x184#64)).setWidth 64).setWidth 32).setWidth 64 = _
    rw [zero32 hst64 (hz b) 0x184 (by omega)]; rfl
  dsimp only [BitVec.reduceAdd]
  -- ldr w9, [x19, #0x180]
  refine stepLdr 0x1004d58#64 15704 .W32 .W32 9#5 (.Offset (.gpr 19#5) 0x180#64) (st + 0x180#64)
    (fun _ => (BitVec.ofNat 32 0).setWidth 64) rfl rfl (by decide) (by decide) rfl hg
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => rwst b 0x180 4 (by omega)) (fun b => ?_) ?_
  · show (((U b).regs.write 8#5 _).read 19#5 + 0x180#64, none) = _
    rw [rd_write, if_neg (by decide), h19 b]
  · show ((((U b).mem.read32 (st + 0x180#64)).setWidth 64).setWidth 32).setWidth 64 = _
    rw [zero32 hst64 (hz b) 0x180 (by omega)]; rfl
  dsimp only [BitVec.reduceAdd]
  -- cmp w8, w9
  refine stepA 0x1004d5c#64 15708 (.addSubShift .W32 .SUBS .xzr (.gpr 8#5) (.gpr 9#5) .LSL 0)
    (fun _ s => { s with
      pstate := (AddWithCarry32 (BitVec.ofNat 32 0) (~~~(BitVec.ofNat 32 0)) true).2,
      pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · have e32 : ∀ x : BitVec 32, (x.setWidth 64).setWidth 32 = x := fun x => by
      apply BitVec.eq_of_toNat_eq; simp
    simp [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      evalAddSub, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState,
      shiftVal, shift32, rd_write, e32]
  dsimp only [BitVec.reduceAdd]
  have hzf : (AddWithCarry32 (BitVec.ofNat 32 0) (~~~(BitVec.ofNat 32 0)) true).2.z = true := by
    rw [cmp_z 0 (by decide) 0 (by decide)]; rfl
  have hzf' : (AddWithCarry32 0#32 4294967295#32 true).2.z = true := by simpa using hzf
  -- b.eq (taken)
  refine stepA 0x1004d60#64 15712 (.bCond .EQ 0x5c#64) (fun _ s => { s with pc := 0x1004dbc#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, ConditionHolds, hzf, hzf', CpuState.setPC]
  -- mov w20, wzr; mov w0, w20
  refine stepA 0x1004dbc#64 15804 (.logicalShift .W32 .ORR (.gpr 20#5) .xzr .xzr .LSL 0)
    (fun _ s => { s with regs := s.regs.write 20#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004dc0#64 15808 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      evalLogical, shiftVal, shift32, rd_write]
  dsimp only [BitVec.reduceAdd]
  -- the frame
  have f0 : ∀ b, (U b).mem.read64 spa = (S b).regs.read 29#5 := fun b => by
    have h := (frame64 B G hm b 0 (by omega)).trans (hfm b).1
    rwa [BitVec.add_zero] at h
  have f8 : ∀ b, (U b).mem.read64 (spa + 8#64) = ret := fun b =>
    (frame64 B G hm b 8 (by omega)).trans (hfm b).2.1
  have f16 : ∀ b, (U b).mem.read64 (spa + 16#64) = (S b).regs.read 22#5 := fun b =>
    (frame64 B G hm b 16 (by omega)).trans (hfm b).2.2.1
  have f24 : ∀ b, (U b).mem.read64 (spa + 16#64 + 8#64) = (S b).regs.read 21#5 := fun b => by
    rw [show spa + 16#64 + 8#64 = spa + BitVec.ofNat 64 24 by bv_omega]
    exact (frame64 B G hm b 24 (by omega)).trans (hfm b).2.2.2.1
  have f32 : ∀ b, (U b).mem.read64 (spa + 32#64) = (S b).regs.read 20#5 := fun b =>
    (frame64 B G hm b 32 (by omega)).trans (hfm b).2.2.2.2.1
  have f40 : ∀ b, (U b).mem.read64 (spa + 32#64 + 8#64) = (S b).regs.read 19#5 := fun b => by
    rw [show spa + 32#64 + 8#64 = spa + BitVec.ofNat 64 40 by bv_omega]
    exact (frame64 B G hm b 40 (by omega)).trans (hfm b).2.2.2.2.2
  have rw0 : ∀ b, RwN (U b).mem spa 8 := fun b => by
    have h := frameRwN B G hm b 0 (by omega); rwa [BitVec.add_zero] at h
  have rw8 : ∀ b, RwN (U b).mem (spa + 8#64) 8 := fun b => frameRwN B G hm b 8 (by omega)
  have rw16 : ∀ b, RwN (U b).mem (spa + 16#64) 8 := fun b => frameRwN B G hm b 16 (by omega)
  have rw24 : ∀ b, RwN (U b).mem (spa + 16#64 + 8#64) 8 := fun b => by
    rw [show spa + 16#64 + 8#64 = spa + BitVec.ofNat 64 24 by bv_omega]
    exact frameRwN B G hm b 24 (by omega)
  have rw32 : ∀ b, RwN (U b).mem (spa + 32#64) 8 := fun b => frameRwN B G hm b 32 (by omega)
  have rw40 : ∀ b, RwN (U b).mem (spa + 32#64 + 8#64) 8 := fun b => by
    rw [show spa + 32#64 + 8#64 = spa + BitVec.ofNat 64 40 by bv_omega]
    exact frameRwN B G hm b 40 (by omega)
  -- ldp x20, x19, [sp, #0x20]
  refine stepLdp 0x1004dc4#64 15812 20#5 19#5 (.Offset .sp 0x20#64) (spa + 32#64)
    (fun b => (S b).regs.read 20#5) (fun b => (S b).regs.read 19#5) rfl rfl (by decide)
    (by decide) (by decide) (by decide) hg (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) (fun b => ?_) rw32 rw40 f32 f40 ?_
  · show ((U b).sp &&& 0xf#64 == 0#64) = true
    rw [hm.spEq b]; exact alspa
  · show ((U b).sp + 0x20#64, none) = _
    rw [hm.spEq b]
  dsimp only [BitVec.reduceAdd]
  -- ldp x22, x21, [sp, #0x10]
  refine stepLdp 0x1004dc8#64 15816 22#5 21#5 (.Offset .sp 0x10#64) (spa + 16#64)
    (fun b => (S b).regs.read 22#5) (fun b => (S b).regs.read 21#5) rfl rfl (by decide)
    (by decide) (by decide) (by decide) hg (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) (fun b => ?_) rw16 rw24 f16 f24 ?_
  · show ((U b).sp &&& 0xf#64 == 0#64) = true
    rw [hm.spEq b]; exact alspa
  · show ((U b).sp + 0x10#64, none) = _
    rw [hm.spEq b]
  dsimp only [BitVec.reduceAdd]
  have esp : spa + 0x30#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    have := G.eq; have := sp.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  -- ldp x29, x30, [sp], #0x30
  refine stepLdpPost 0x1004dcc#64 15820 29#5 30#5 0x30#64 spa (fun b => (S b).regs.read 29#5)
    (fun _ => ret) rfl rfl (by decide) (by decide) rfl rfl hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => hm.spEq b) (fun b => ?_) rw0 rw8 f0 f8 ?_
    (fun b => Nat.le_of_eq (by rw [esp, B.spEq b]))
  · show ((U b).sp &&& 0xf#64 == 0#64) = true
    rw [hm.spEq b]; exact alspa
  dsimp only [BitVec.reduceAdd]
  rw [esp]
  -- ret
  refine stepA 0x1004dd0#64 15824 (.ret (.gpr 30#5)) (fun _ s => { s with pc := ret })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
  refine Reach.done (fun b => Or.inl ⟨(hg b).2.1, (B.x30 b).symm, (B.spEq b).symm⟩) ?_
  obtain ⟨Rg, hRg⟩ : ∃ Rg : Bool → RegFile, Rg = fun b =>
      ((((((((((U b).regs.write 8#5 ((BitVec.ofNat 32 0).setWidth 64)).write 9#5
        ((BitVec.ofNat 32 0).setWidth 64)).write 20#5 0#64).write 0#5 0#64).write 20#5
        ((S b).regs.read 20#5)).write 19#5 ((S b).regs.read 19#5)).write 22#5
        ((S b).regs.read 22#5)).write 21#5 ((S b).regs.read 21#5)).write 29#5
        ((S b).regs.read 29#5)).write 30#5 ret := ⟨_, rfl⟩
  have hR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (Rg b).read i = (S b).regs.read i := by
    intro b i h1 h2
    rw [hRg]
    simp only [rd_write]
    by_cases c30 : i = 30#5
    · subst c30; simp at h2
    rw [if_neg c30]
    by_cases c29 : i = 29#5
    · rw [if_pos c29, c29]
    rw [if_neg c29]
    by_cases c21 : i = 21#5
    · rw [if_pos c21, c21]
    rw [if_neg c21]
    by_cases c22 : i = 22#5
    · rw [if_pos c22, c22]
    rw [if_neg c22]
    by_cases c19 : i = 19#5
    · rw [if_pos c19, c19]
    rw [if_neg c19]
    by_cases c20 : i = 20#5
    · rw [if_pos c20, c20]
    simp only [if_neg c20]
    have c0 : ¬ i = 0#5 := fun e => by subst e; simp at h1
    have c9 : ¬ i = 9#5 := fun e => by subst e; simp at h1
    have c8 : ¬ i = 8#5 := fun e => by subst e; simp at h1
    rw [if_neg c0, if_neg c9, if_neg c8]
    have h19 : i.toNat ≠ 19 := fun e => c19 (BitVec.eq_of_toNat_eq e)
    have h29 : i.toNat ≠ 29 := fun e => c29 (BitVec.eq_of_toNat_eq e)
    exact hm.r20 b i (by omega) (by omega)
  have hl : ∀ i, ¬ (sig sec lo sp).regs i → (Rg false).read i = (Rg true).read i := by
    intro i hi
    rw [hRg]
    simp only [rd_write]
    by_cases c30 : i = 30#5
    · rw [if_pos c30, if_pos c30]
    rw [if_neg c30, if_neg c30]
    by_cases c29 : i = 29#5
    · rw [if_pos c29, if_pos c29]; subst c29; exact B.sv _ hi
    rw [if_neg c29, if_neg c29]
    by_cases c21 : i = 21#5
    · rw [if_pos c21, if_pos c21]; subst c21; exact B.sv _ hi
    rw [if_neg c21, if_neg c21]
    by_cases c22 : i = 22#5
    · rw [if_pos c22, if_pos c22]; subst c22; exact B.sv _ hi
    rw [if_neg c22, if_neg c22]
    by_cases c19 : i = 19#5
    · rw [if_pos c19, if_pos c19]; subst c19; exact B.sv _ hi
    rw [if_neg c19, if_neg c19]
    by_cases c20 : i = 20#5
    · rw [if_pos c20, if_pos c20]; subst c20; exact B.sv _ hi
    simp only [if_neg c20]
    by_cases c0 : i = 0#5
    · rw [if_pos c0, if_pos c0]
    rw [if_neg c0, if_neg c0]
    by_cases c9 : i = 9#5
    · rw [if_pos c9, if_pos c9]
    rw [if_neg c9, if_neg c9]
    by_cases c8 : i = 8#5
    · rw [if_pos c8, if_pos c8]
    rw [if_neg c8, if_neg c8]
    exact hm.low.1 i hi
  have F := fin_of hH B hm Rg
    (fun _ => (AddWithCarry32 (BitVec.ofNat 32 0) (~~~(BitVec.ofNat 32 0)) true).2)
    (fun b => (U b).mem) hR hl (fun b => Wrote.refl _ _)
    (fun a h => (hz false a h).trans (hz true a h).symm) fst ftb hstat
    (fun b => zero32 hst64 (hz b) 0x180 (by omega)) (fun b => zero32 hst64 (hz b) 0x184 (by omega))
    (fun b j hj => by rw [slot_add]; exact zero64 hst64 (hz b) _ (by omega))
    (fun b => zero64 hst64 (hz b) 0x188 (by omega))
  subst hRg
  refine ⟨st, tb, F, fun b => ?_⟩
  simp [rd_write]

end get

/-! ## The frame, the register helpers -/

theorem gFM_reads (m : Memory) (spa x29 ret x22 x21 x20 x19 : BitVec 64) :
    (gFM m spa x29 ret x22 x21 x20 x19).read64 (spa + BitVec.ofNat 64 0) = x29 ∧
    (gFM m spa x29 ret x22 x21 x20 x19).read64 (spa + BitVec.ofNat 64 8) = ret ∧
    (gFM m spa x29 ret x22 x21 x20 x19).read64 (spa + BitVec.ofNat 64 16) = x22 ∧
    (gFM m spa x29 ret x22 x21 x20 x19).read64 (spa + BitVec.ofNat 64 24) = x21 ∧
    (gFM m spa x29 ret x22 x21 x20 x19).read64 (spa + BitVec.ofNat 64 32) = x20 ∧
    (gFM m spa x29 ret x22 x21 x20 x19).read64 (spa + BitVec.ofNat 64 40) = x19 := by
  have e4 : spa + 16#64 + 8#64 = spa + 24#64 := by bv_omega
  have e5 : spa + 32#64 + 8#64 = spa + 40#64 := by bv_omega
  have e0 : spa = spa + 0#64 := (BitVec.add_zero spa).symm
  unfold gFM
  rw [e4, e5]
  generalize hb : spa = b at e0 ⊢
  have hM : ((((((m.write64 b x29).write64 (b + 8#64) ret).write64 (b + 16#64) x22).write64
      (b + 24#64) x21).write64 (b + 32#64) x20).write64 (b + 40#64) x19) =
      ((((((m.write64 (b + 0#64) x29).write64 (b + 8#64) ret).write64 (b + 16#64) x22).write64
      (b + 24#64) x21).write64 (b + 32#64) x20).write64 (b + 40#64) x19) := by
    rw [BitVec.add_zero]
  rw [hM]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [rd_off, read64_write64_same]

theorem low_write {P : BitVec 5 → Prop} {r1 r2 : RegFile}
    (h : ∀ i, ¬ P i → r1.read i = r2.read i) (d : BitVec 5) (v : BitVec 64) :
    ∀ i, ¬ P i → (r1.write d v).read i = (r2.write d v).read i := by
  intro i hi
  rw [rd_write, rd_write]
  split
  · rfl
  · exact h i hi

/-! ## `ERR_get_error`'s whole first use -/

section getrun

variable {k : State → State} {S : Bool → State} {env : HeapEnv}
  {L : Live} {lo sp ret : BitVec 64} {sec : Secrets}
  {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop} {R bc nc tc : Nat}

set_option maxHeartbeats 4000000 in
theorem get_run (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (hpc : ∀ b, (S b).pc = 0x1004d34#64) (B : Base S env L lo sp ret sec)
    (hinv : ∀ b, HInv env L R bc nc tc (S b)) (hR : 400 ≤ R) (hb : errFirstPhys ≤ bc)
    (hn : errFirstCount ≤ nc) (ht : errFirstBytes ≤ tc) :
    Reach k S S (GetQ S env L lo sp sec HInv R (bc - mallocPhysCost 400 - mallocPhysCost 40)
      (nc - mapCountCost 400 - mapCountCost 40) (tc - mapByteCost 400 - mapByteCost 40)) := by
  have hne := hne_of B
  have hg : Good S := fun b => ⟨code_of_loaded (B.img b), B.run b, B.dit b⟩
  obtain ⟨spa, hspa⟩ : ∃ spa, spa = sp - 48#64 := ⟨_, rfl⟩
  have G : Geo lo sp spa 48 := by
    refine ⟨?_, by omega, by omega, by omega⟩
    rw [hspa, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    have := sp.isLt; have := B.loLe; omega
  have espa : sp + 0xffffffffffffffd0#64 = spa := by rw [hspa]; bv_omega
  have alspa : (spa &&& 0xf#64 == 0#64) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    rw [show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := G.spa_al B
    simp only [BitVec.toNat_ofNat]
    omega
  have ins : ∀ (x : BitVec 64) (c : Nat), x = spa + BitVec.ofNat 64 c → c + 8 ≤ 48 →
      InSet (InRange spa 48) x 8 := fun x c e h i hi => by rw [e]; exact frame_in B G c i (by omega)
  have rws : ∀ b (x : BitVec 64) (c : Nat), x = spa + BitVec.ofNat 64 c → c + 8 ≤ 48 →
      RwN (S b).mem x 8 := fun b x c e h i hi =>
    (B.stk b _ (G.frame_stk B (ins x c e h i hi))).1
  have z0 : spa = spa + BitVec.ofNat 64 0 := (BitVec.add_zero spa).symm
  have codeW : ∀ b (m' : Memory), Wrote (InRange spa 48) (S b).mem m' → Code m' :=
    fun b m' w => code_of_loaded (s := { S b with mem := m' }) (imageLoaded_of (B.img b) w
      (fun x hx hg => B.stk_img (G.frame_stk B hx) (got_image hg))
      (fun x hx => (B.stk b x (G.frame_stk B hx)).1))
  have W : ∀ b, Wrote (InRange spa 48) (S b).mem (gFM (S b).mem spa ((S b).regs.read 29#5) ret
      ((S b).regs.read 22#5) ((S b).regs.read 21#5) ((S b).regs.read 20#5)
      ((S b).regs.read 19#5)) := by
    intro b
    have st : ∀ (m' : Memory) (x v : BitVec 64) (c : Nat), Wrote (InRange spa 48) (S b).mem m' →
        x = spa + BitVec.ofNat 64 c → c + 8 ≤ 48 →
        Wrote (InRange spa 48) (S b).mem (m'.write64 x v) :=
      fun m' x v c w e h => w.trans (Wrote.w64 v (ins x c e h) (w.rwN (rws b x c e h)))
    unfold gFM
    exact st _ _ _ 40 (st _ _ _ 32 (st _ _ _ 24 (st _ _ _ 16 (st _ _ _ 8 (st _ _ _ 0
      (Wrote.refl _ _) z0 (by omega)) rfl (by omega)) rfl (by omega)) (by bv_omega) (by omega))
      rfl (by omega)) (by bv_omega) (by omega)
  have rwW : ∀ b (m' : Memory) (x : BitVec 64) (c : Nat), Wrote (InRange spa 48) (S b).mem m' →
      x = spa + BitVec.ofNat 64 c → c + 8 ≤ 48 → RwN m' x 8 :=
    fun b m' x c w e h => w.rwN (rws b x c e h)
  have stW : ∀ b (m' : Memory) (x v : BitVec 64) (c : Nat), Wrote (InRange spa 48) (S b).mem m' →
      x = spa + BitVec.ofNat 64 c → c + 8 ≤ 48 →
      Wrote (InRange spa 48) (S b).mem (m'.write64 x v) :=
    fun b m' x v c w e h => w.trans (Wrote.w64 v (ins x c e h) (w.rwN (rws b x c e h)))
  have W1 : ∀ b, Wrote (InRange spa 48) (S b).mem
      (((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64) ret) := fun b =>
    stW b _ _ _ 8 (stW b _ _ _ 0 (Wrote.refl _ _) z0 (by omega)) rfl (by omega)
  have W2 : ∀ b, Wrote (InRange spa 48) (S b).mem
      (((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64) ret).write64
        (spa + 16#64) ((S b).regs.read 22#5)).write64 (spa + 16#64 + 8#64) ((S b).regs.read 21#5)) :=
    fun b => stW b _ _ _ 24 (stW b _ _ _ 16 (W1 b) rfl (by omega)) (by bv_omega) (by omega)
  -- stp x29, x30, [sp, #-48]!
  refine stepStpPre 0x1004d34#64 15668 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffd0#64 sp
    (fun b => (S b).regs.read 29#5) (fun _ => ret) rfl rfl (by decide) (by decide) hg hpc
    (hne _ (by decide)) B.spEq (fun b => ?_) (fun b => by rw [espa]; exact rws b spa 0 z0 (by omega))
    (fun b => by rw [espa]; exact rws b _ 8 rfl (by omega)) (fun _ => rfl) B.x30 ?_
    (by rw [espa]; have := G.lt; omega)
  · show ((S b).sp &&& 0xf#64 == 0#64) = true
    rw [B.spEq b]
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,
      show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using B.al
  simp only [espa]
  dsimp only [BitVec.reduceAdd]
  have g1 : ∀ (Rg : Bool → RegFile) (pc : BitVec 64), Good (fun b => { S b with
      regs := Rg b, mem := ((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64) ret,
      sp := spa, pc := pc }) :=
    fun Rg pc b => ⟨codeW b _ (W1 b), B.run b, B.dit b⟩
  -- mov w0, wzr
  refine stepA 0x1004d38#64 15672 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (g1 (fun b => (S b).regs) _)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32]
  dsimp only [BitVec.reduceAdd]
  -- stp x22, x21, [sp, #16]
  refine stepStp 0x1004d3c#64 15676 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x10#64) (spa + 16#64)
    (fun b => (S b).regs.read 22#5) (fun b => (S b).regs.read 21#5) rfl rfl (by decide) (by decide)
    (g1 _ _) (fun _ => rfl) (hne _ (by decide)) (fun b => alspa) (fun b => rfl)
    (fun b => rwW b _ _ 16 (W1 b) rfl (by omega)) (fun b => rwW b _ _ 24 (W1 b) (by bv_omega) (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  have g2 : ∀ (Rg : Bool → RegFile) (pc : BitVec 64), Good (fun b => { S b with
      regs := Rg b, mem := ((((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64) ret).write64
        (spa + 16#64) ((S b).regs.read 22#5)).write64 (spa + 16#64 + 8#64) ((S b).regs.read 21#5),
      sp := spa, pc := pc }) :=
    fun Rg pc b => ⟨codeW b _ (W2 b), B.run b, B.dit b⟩
  -- mov x29, sp
  refine stepA 0x1004d40#64 15680 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ s => { s with regs := s.regs.write 29#5 spa, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (g2 _ _) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg64, evalAddSub,
      AddWithCarry64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
    try bv_omega
  dsimp only [BitVec.reduceAdd]
  -- stp x20, x19, [sp, #32]
  refine stepStp 0x1004d44#64 15684 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x20#64) (spa + 32#64)
    (fun b => (S b).regs.read 20#5) (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide)
    (g2 _ _) (fun _ => rfl) (hne _ (by decide)) (fun b => alspa) (fun b => rfl)
    (fun b => rwW b _ _ 32 (W2 b) rfl (by omega)) (fun b => rwW b _ _ 40 (W2 b) (by bv_omega) (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  have g3 : ∀ (Rg : Bool → RegFile) (pc : BitVec 64), Good (fun b => { S b with
      regs := Rg b, mem := gFM (S b).mem spa ((S b).regs.read 29#5) ret ((S b).regs.read 22#5)
        ((S b).regs.read 21#5) ((S b).regs.read 20#5) ((S b).regs.read 19#5),
      sp := spa, pc := pc }) :=
    fun Rg pc b => ⟨codeW b _ (W b), B.run b, B.dit b⟩
  -- bl CRYPTO_get_thread_local
  refine stepA 0x1004d48#64 15688 (.bl 0x197c#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004d4c#64, pc := 0x10066c4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (g3 _ _) (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  have cR : mallocPhysCost 400 ≤ bc := by unfold errFirstPhys at hb; omega
  have cN : mapCountCost 400 ≤ nc := by unfold errFirstCount at hn; omega
  have cT : mapByteCost 400 ≤ tc := by unfold errFirstBytes at ht; omega
  refine tcall hP hH B G (mid_pro hH B G _ W hinv
    (fun b => (((S b).regs.write 0#5 0#64).write 29#5 spa).write 30#5 0x1004d4c#64) 0x10066c4#64
    (fun b i h1 h2 => by
      rw [rd_write, if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide)])
    (fun b => by rw [rd_write, if_neg (by decide), rd_write, if_pos rfl])
    (low_write (low_write (low_write B.sv _ _) _ _) _ _))
    0x1004d4c#64 (fun _ => rfl) (fun b => by rw [rd_write, if_pos rfl])
    (fun b => by simp [rd_write])
    (fun b => errZero_congr (fun a ha => (W b).rd a
      (fun h => B.stk_img (G.frame_stk B h) (errStatic_image ha))) (B.zero b)) ?_
  intro T1 hm1 hpc1 hx0 hx19 hI
  -- mov x19, x0
  refine stepA 0x1004d4c#64 15692 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 19#5 0#64, pc := 0x1004d50#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm1.good
    hpc1 (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      hx0 b, hpc1 b]
  -- cbz x0 (taken)
  refine stepA 0x1004d50#64 15696 (.cbz .W64 false (.gpr 0#5) 0x40#64)
    (fun _ s => { s with pc := 0x1004d90#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm1.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, rd_write, hx0 b, CpuState.setPC]
  -- mov w0, #1; mov w1, #400
  refine stepA 0x1004d90#64 15760 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun _ s => { s with regs := s.regs.write 0#5 1#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm1.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004d94#64 15764 (.moveWide .W32 .MOVZ (.gpr 1#5) 0x190#16 0)
    (fun _ s => { s with regs := s.regs.write 1#5 400#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm1.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  -- bl calloc
  refine stepA 0x1004d98#64 15768 (.bl 0x64a0#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004d9c#64, pc := 0x100b238#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm1.good
    (fun _ => rfl) (hne _ (by decide)) (fun b => rfl) ?_
  refine ccall hH B G (mid_regs hH hm1
    (fun b => ((((T1 b).regs.write 19#5 0#64).write 0#5 1#64).write 1#5 400#64).write 30#5
      0x1004d9c#64) (fun b => (T1 b).pstate) 0x100b238#64
    (fun b i h1 h2 => by
      rw [rd_write, if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide)])
    (fun b => by
      rw [rd_write, if_neg (by decide), rd_write, if_neg (by decide), rd_write, if_neg (by decide),
        rd_write, if_neg (by decide)]; exact hm1.r29 b)
    (low_write (low_write (low_write (low_write hm1.low.1 _ _) _ _) _ _) _ _))
    0x1004d9c#64 (by decide +kernel) (by decide) (fun _ => rfl)
    (fun b => by rw [rd_write, if_pos rfl]) (fun b => by simp [rd_write])
    (fun b => by simp [rd_write]) (by omega) cR cN cT ?_
  intro T2 st hm2 hpc2 hx0' hk2 hfr hzr hes
  have hstne : st ≠ 0#64 := (hfr false).1
  -- cbz x0 (not taken)
  refine stepA 0x1004d9c#64 15772 (.cbz .W64 false (.gpr 0#5) 0x20#64)
    (fun _ s => { s with pc := 0x1004da0#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good hpc2
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, hx0' b, beq_false_of_ne hstne,
      CpuState.advancePC, hpc2 b]
  -- mov x19, x0
  refine stepA 0x1004da0#64 15776 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 19#5 st, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      hx0' b]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004da4#64 15780 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004da8#64 15784 (.adr false (.gpr 2#5) 0x26c#64)
    (fun _ s => { s with regs := s.regs.write 2#5 0x1005014#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004dac#64 15788 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004db0#64 15792 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 19#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 1#5 st, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      rd_write]
  dsimp only [BitVec.reduceAdd]
  -- bl CRYPTO_set_thread_local
  refine stepA 0x1004db4#64 15796 (.bl 0x19a4#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004db8#64, pc := 0x1006758#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good
    (fun _ => rfl) (hne _ (by decide)) (fun b => rfl) ?_
  have hI2 : ∀ b, SetTL.Init (T2 b).mem := fun b =>
    ⟨(read32_congr (P := ErrStatic) (hes b) _ (es_bss _ (by decide) (by decide))).trans (hI b).once,
      (read32_congr (P := ErrStatic) (hes b) _ (es_bss _ (by decide) (by decide))).trans
        (hI b).created,
      (read32_congr (P := ErrStatic) (hes b) _ (es_bss _ (by decide) (by decide))).trans (hI b).key,
      (read64_congr (P := ErrStatic) (hes b) _ es_tsd).trans (hI b).tsd,
      (read64_congr (P := ErrStatic) (hes b) _ es_musl).trans (hI b).tsd0,
      fun a ha => (hes b a (lock_facts ha).1).trans ((hI b).lock a ha)⟩
  refine scall hP hH B G (mid_regs hH hm2
    (fun b => ((((((T2 b).regs.write 19#5 st).write 2#5 0x1005014#64).write 0#5 0#64).write 1#5
      st).write 30#5 0x1004db8#64)) (fun b => (T2 b).pstate) 0x1006758#64
    (fun b i h1 h2 => by
      rw [rd_write, if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide)])
    (fun b => by
      rw [rd_write, if_neg (by decide), rd_write, if_neg (by decide), rd_write, if_neg (by decide),
        rd_write, if_neg (by decide), rd_write, if_neg (by decide)]; exact hm2.r29 b)
    (low_write (low_write (low_write (low_write (low_write hm2.low.1 _ _) _ _) _ _) _ _) _ _))
    0x1004db8#64 0x1005014#64 (fun _ => rfl)
    (fun b => by rw [rd_write, if_pos rfl]) (fun b => by simp [rd_write])
    (fun b => by simp [rd_write]) (fun b => by simp [rd_write]) hI2
    (fun a ha => ⟨(fresh_facts (hfr false) ha).1, (fresh_facts (hfr false) ha).2.1⟩)
    (by omega) (by rw [cost40]; unfold errFirstPhys at hb; omega)
    (by rw [count40]; unfold errFirstCount at hn; omega)
    (by rw [bytes40]; unfold errFirstBytes at ht; omega) ?_
  intro T3 tb hm3 hpc3 hx03 hk3 hftb hstb hstat3
  exact get_tail hH B G hm3 (fun b => gFM_reads _ _ _ _ _ _ _ _) hpc3 hx03
    (fun b => (hk3 b 19#5 (by decide) (by decide)).trans (by simp [rd_write]))
    (fun b => fresh_keep (hfr b) (fun a ha => ⟨(hstb b a ha).1, (hstb b a ha).2.1⟩)) hftb
    (fun b a ha => (hstb b a ha).2.2.trans (hzr b a ha)) hstat3

end getrun

end Q793.Get0

namespace Q793

/-- `ERR_get_error` on the queue's first use (`p.O = []`): the queue is empty, it returns 0 and
leaves the zeroed `ERR_STATE` block `st` and its thread-local table `tb` (`N = [(st, 400), (tb, 40)]`). -/
theorem get0 (k : State → State)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hP : PthreadOk (kernelProgram k)) (env : HeapEnv) :
    CtCallOut (kernelProgram k) errGetAddr
      (fun p s => ErrCallPre HInv EInv env p s ∧ p.O = [])
      (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
      (fun p N s₀ s => ErrCallPost HInv EInv env p p.Q.tail N s₀ s ∧
        (s.regs.read 0).setWidth 32 = p.Q.head?.getD 0#32) := by
  refine Get0.ct_first k HInv hH env returnSites_get (by decide) (by decide)
    (fun s => (s.regs.read 0).setWidth 32 = 0#32) ?_ ?_
  · intro p N s₀ s hQ hpost hx
    rw [hQ]
    exact ⟨hpost, hx⟩
  · intro S L lo sp sec R bc nc tc hpc B hinv hR hb hn ht
    exact Get0.get_run hP hH hpc B hinv hR hb hn ht

end Q793
end

section
/-!
# q793: `ERR_clear_error` on the queue's first use (`p.O = []`), in lockstep

The prologue, `CRYPTO_get_thread_local(0)`, `calloc(1, 400)`, `CRYPTO_set_thread_local(0, st,
err_state_free)` (the shared pieces of `ErrGet0.lean`), then the ready tail on the zeroed block:
sixteen `free(NULL)`s and the zeroing of `st` (`clearW`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Clear0

open Get0
open SetTL (sig OsKept osKept_trans osKept_of_eq sub_after sub_refl lw)

section tail

variable {k : State → State} {S U : Bool → State} {env : HeapEnv}
  {L : Live} {lo sp ret spa : BitVec 64} {sec : Secrets} {FM : Bool → Memory}
  {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop} {R bh nh th : Nat}

/-- What the end of `ERR_clear_error`'s first use gives. -/
def ClearQ (S : Bool → State) (env : HeapEnv) (L : Live) (lo sp : BitVec 64) (sec : Secrets)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (R bh nh th : Nat)
    (T : Bool → State) : Prop :=
  ∃ st tb, Fin S env L lo sp sec HInv R bh nh th st tb T ∧ ∀ b, (fun _ : State => True) (T b)

attribute [local irreducible] Mem.write64 Mem.write32 Mem.read64 Mem.read32 zN in
set_option maxHeartbeats 4000000 in
theorem clear_tail (hH : HeapOk_v2 (kernelProgram k) HInv) (B : Base S env L lo sp ret sec)
    (G : Geo lo sp spa 32) {st tb : BitVec 64}
    (hm : Mid S env L lo sp sec spa 32 FM HInv (L ++ [(st, 400)] ++ [(tb, 40)]) R bh nh th U)
    (hfm : ∀ b, (FM b).read64 (spa + BitVec.ofNat 64 0) = (S b).regs.read 29#5 ∧
      (FM b).read64 (spa + BitVec.ofNat 64 8) = ret ∧
      (FM b).read64 (spa + BitVec.ofNat 64 16) = (S b).regs.read 19#5)
    (hpc : ∀ b, (U b).pc = 0x1004df0#64) (h19 : ∀ b, (U b).regs.read 19#5 = st)
    (fst : ∀ b, FreshBlock env.others L (U b).mem st 400)
    (ftb : ∀ b, FreshBlock env.others (L ++ [(st, 400)]) (U b).mem tb 40)
    (hz : ∀ b a, InRange st 400 a → (U b).mem.read8 a = 0#8)
    (hstat : ∀ b, (U b).mem.read32 0x1011020#64 = 2#32 ∧ (U b).mem.read32 0x1011024#64 = 1#32 ∧
        (U b).mem.read32 0x1011028#64 = 0#32 ∧ (U b).mem.read64 tdTsdAddr = muslTsdAddr ∧
        (U b).mem.read64 muslTsdAddr = tb ∧ (U b).mem.read64 tb = st) :
    Reach k S U (ClearQ S env L lo sp sec HInv R bh nh th) := by
  have hne := hne_of B
  have hqS : ∀ b, qcode ((S b).regs.read 30) = false := fun b => by
    show qcode ((S b).regs.read 30#5) = false; rw [B.x30 b]; exact B.qret
  have hst64 : st.toNat + 400 < 2 ^ 64 := by have := (fst false).2.2.2.1; omega
  have hg : Good U := hm.good
  have hS0g : ∀ b, (U b).status = .Running ∧ (U b).dit = true := fun b => ⟨(hg b).2.1, (hg b).2.2⟩
  have codeM : ∀ b, Code ((fun b => (U b).mem) b) := fun b => (hg b).1
  have rwM : ∀ b a, InRange st 400 a → IsRw ((fun b => (U b).mem) b) a :=
    fun b a ha => ((fst b).2.2.2.2 a ha).1
  have alspa : (spa &&& 0xf#64 == 0#64) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    rw [show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := G.spa_al B
    simp only [BitVec.toNat_ofNat]
    omega
  have h0M : ∀ b (j : Nat), j < 16 → (U b).mem.read64 (st + BitVec.ofNat 64 (24 * j + 8)) = 0#64 :=
    fun b j hj => zero64 hst64 (hz b) _ (by omega)
  have h0F : ∀ b, (U b).mem.read64 (st + BitVec.ofNat 64 392) = 0#64 := fun b =>
    zero64 hst64 (hz b) 392 (by omega)
  -- ldr x0, [x19, #8]
  refine stepLdr 0x1004df0#64 15856 .W64 .X64 0#5 (.Offset (.gpr 19#5) 0x8#64) (st + 0x8#64)
    (fun _ => 0#64) rfl rfl (by decide) (by decide) rfl hg
    hpc (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => blk_rw hst64 (rwM b) 8 8 (by omega)) (fun b => h0M b 0 (by omega)) ?_
  · show ((U b).regs.read 19#5 + 0x8#64, none) = (st + 0x8#64, none)
    rw [h19 b]
  dsimp only [BitVec.reduceAdd]
  -- bl free
  refine stepA 0x1004df4#64 15860 (.bl 0x6524#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004df8#64, pc := 0x100b318#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg
    (fun _ => rfl) (hne _ (by decide)) (fun b => rfl) ?_
  refine freeNull 0x1004df8#64 hg (fun _ => rfl) hqS (fun b => ?_) (fun b => ?_) ?_
  · show (((U b).regs.write 0#5 0#64).write 30#5 0x1004df8#64).read 0#5 = 0#64
    rw [rd_write, if_neg (by decide), rd_write, if_pos rfl]
  · show (((U b).regs.write 0#5 0#64).write 30#5 0x1004df8#64).read 30#5 = 0x1004df8#64
    rw [rd_write, if_pos rfl]
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b =>
      ((U b).regs.write 0#5 0#64).write 30#5 0x1004df8#64 := ⟨_, rfl⟩
  have eR3 : ∀ b, ((U b).regs.write 0#5 0#64).write 30#5 0x1004df8#64 = R3 b := fun b => by
    rw [hR3]
  simp only [eR3]
  suffices z0 : Reach k S (fun b => { U b with
      regs := R3 b, pc := 0x1004df8#64, mem := zN ((fun b => (U b).mem) b) st 0 })
      (ClearQ S env L lo sp sec HInv R bh nh th) by
    simpa only [zN] using z0
  have g19 : ∀ b, (R3 b).read 19#5 = st := fun b => by
    rw [← eR3, rd_write, if_neg (by decide), rd_write, if_neg (by decide)]; exact h19 b
  refine clearBlock 0x1004df8#64 15864 0 0x20#64 0x0#64 0x10#64 0x6514#64 U R3 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19 rwM codeM
    (fun b => h0M b 1 (by omega)) (fun R4 z0 k0 => ?_)
  have g19_1 : ∀ b, (R4 b).read 19#5 = st := fun b => by
    rw [k0 b 19#5 (by decide) (by decide)]; exact g19 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e08#64 15880 1 0x38#64 0x18#64 0x28#64 0x6504#64 U R4 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_1 rwM codeM
    (fun b => h0M b 2 (by omega)) (fun R5 z1 k1 => ?_)
  have g19_2 : ∀ b, (R5 b).read 19#5 = st := fun b => by
    rw [k1 b 19#5 (by decide) (by decide)]; exact g19_1 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e18#64 15896 2 0x50#64 0x30#64 0x40#64 0x64f4#64 U R5 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_2 rwM codeM
    (fun b => h0M b 3 (by omega)) (fun R6 z2 k2 => ?_)
  have g19_3 : ∀ b, (R6 b).read 19#5 = st := fun b => by
    rw [k2 b 19#5 (by decide) (by decide)]; exact g19_2 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e28#64 15912 3 0x68#64 0x48#64 0x58#64 0x64e4#64 U R6 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_3 rwM codeM
    (fun b => h0M b 4 (by omega)) (fun R7 z3 k3 => ?_)
  have g19_4 : ∀ b, (R7 b).read 19#5 = st := fun b => by
    rw [k3 b 19#5 (by decide) (by decide)]; exact g19_3 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e38#64 15928 4 0x80#64 0x60#64 0x70#64 0x64d4#64 U R7 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_4 rwM codeM
    (fun b => h0M b 5 (by omega)) (fun R8 z4 k4 => ?_)
  have g19_5 : ∀ b, (R8 b).read 19#5 = st := fun b => by
    rw [k4 b 19#5 (by decide) (by decide)]; exact g19_4 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e48#64 15944 5 0x98#64 0x78#64 0x88#64 0x64c4#64 U R8 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_5 rwM codeM
    (fun b => h0M b 6 (by omega)) (fun R9 z5 k5 => ?_)
  have g19_6 : ∀ b, (R9 b).read 19#5 = st := fun b => by
    rw [k5 b 19#5 (by decide) (by decide)]; exact g19_5 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e58#64 15960 6 0xb0#64 0x90#64 0xa0#64 0x64b4#64 U R9 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_6 rwM codeM
    (fun b => h0M b 7 (by omega)) (fun R10 z6 k6 => ?_)
  have g19_7 : ∀ b, (R10 b).read 19#5 = st := fun b => by
    rw [k6 b 19#5 (by decide) (by decide)]; exact g19_6 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e68#64 15976 7 0xc8#64 0xa8#64 0xb8#64 0x64a4#64 U R10 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_7 rwM codeM
    (fun b => h0M b 8 (by omega)) (fun R11 z7 k7 => ?_)
  have g19_8 : ∀ b, (R11 b).read 19#5 = st := fun b => by
    rw [k7 b 19#5 (by decide) (by decide)]; exact g19_7 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e78#64 15992 8 0xe0#64 0xc0#64 0xd0#64 0x6494#64 U R11 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_8 rwM codeM
    (fun b => h0M b 9 (by omega)) (fun R12 z8 k8 => ?_)
  have g19_9 : ∀ b, (R12 b).read 19#5 = st := fun b => by
    rw [k8 b 19#5 (by decide) (by decide)]; exact g19_8 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e88#64 16008 9 0xf8#64 0xd8#64 0xe8#64 0x6484#64 U R12 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_9 rwM codeM
    (fun b => h0M b 10 (by omega)) (fun R13 z9 k9 => ?_)
  have g19_10 : ∀ b, (R13 b).read 19#5 = st := fun b => by
    rw [k9 b 19#5 (by decide) (by decide)]; exact g19_9 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004e98#64 16024 10 0x110#64 0xf0#64 0x100#64 0x6474#64 U R13 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_10 rwM codeM
    (fun b => h0M b 11 (by omega)) (fun R14 z10 k10 => ?_)
  have g19_11 : ∀ b, (R14 b).read 19#5 = st := fun b => by
    rw [k10 b 19#5 (by decide) (by decide)]; exact g19_10 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004ea8#64 16040 11 0x128#64 0x108#64 0x118#64 0x6464#64 U R14 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_11 rwM codeM
    (fun b => h0M b 12 (by omega)) (fun R15 z11 k11 => ?_)
  have g19_12 : ∀ b, (R15 b).read 19#5 = st := fun b => by
    rw [k11 b 19#5 (by decide) (by decide)]; exact g19_11 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004eb8#64 16056 12 0x140#64 0x120#64 0x130#64 0x6454#64 U R15 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_12 rwM codeM
    (fun b => h0M b 13 (by omega)) (fun R16 z12 k12 => ?_)
  have g19_13 : ∀ b, (R16 b).read 19#5 = st := fun b => by
    rw [k12 b 19#5 (by decide) (by decide)]; exact g19_12 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004ec8#64 16072 13 0x158#64 0x138#64 0x148#64 0x6444#64 U R16 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_13 rwM codeM
    (fun b => h0M b 14 (by omega)) (fun R17 z13 k13 => ?_)
  have g19_14 : ∀ b, (R17 b).read 19#5 = st := fun b => by
    rw [k13 b 19#5 (by decide) (by decide)]; exact g19_13 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004ed8#64 16088 14 0x170#64 0x150#64 0x160#64 0x6434#64 U R17 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_14 rwM codeM
    (fun b => h0M b 15 (by omega)) (fun R18 z14 k14 => ?_)
  have g19_15 : ∀ b, (R18 b).read 19#5 = st := fun b => by
    rw [k14 b 19#5 (by decide) (by decide)]; exact g19_14 b
  dsimp only [BitVec.reduceAdd]
  refine clearBlock 0x1004ee8#64 16104 15 0x188#64 0x168#64 0x178#64 0x6424#64 U R18 (fun b => (U b).mem) st
    rfl rfl rfl rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) rfl rfl rfl hst64 hS0g hqS g19_15 rwM codeM
    (fun b => h0F b) (fun R19 z15 k15 => ?_)
  have g19_16 : ∀ b, (R19 b).read 19#5 = st := fun b => by
    rw [k15 b 19#5 (by decide) (by decide)]; exact g19_15 b
  dsimp only [BitVec.reduceAdd]
  have blk : ∀ (o n : Nat), o + n ≤ 400 → InSet (InRange st 400) (st + BitVec.ofNat 64 o) n :=
    fun o n h => sub_range st 400 o n hst64 h
  have blkrw : ∀ b (o n : Nat), o + n ≤ 400 → RwN (U b).mem (st + BitVec.ofNat 64 o) n :=
    fun b o n h i hi => rwM b _ (blk o n h i hi)
  have codeZ : ∀ b, Code (zN (U b).mem st 16) := fun b => zN_code hst64 (rwM b) (codeM b) 16 (by omega)
  have wZ : ∀ b, Wrote (InRange st 400) (U b).mem (zN (U b).mem st 16) :=
    fun b => zN_wrote hst64 (rwM b) 16 (by omega)
  have rt : ∀ b, RwN (zN (U b).mem st 16) (st + 0x180#64) 8 :=
    fun b => (wZ b).rwN (blkrw b 384 8 (by omega))
  have rt8 : ∀ b, RwN (zN (U b).mem st 16) (st + 0x180#64 + 8#64) 8 := fun b => by
    rw [show st + 0x180#64 + 8#64 = st + BitVec.ofNat 64 392 by rw [BitVec.add_assoc]; rfl]
    exact (wZ b).rwN (blkrw b 392 8 (by omega))
  have goodZ : Good (fun b => { U b with
      regs := R19 b, pc := 0x1004ef8#64, mem := zN (U b).mem st 16 }) := fun b => ⟨codeZ b, (hS0g b).1, (hS0g b).2⟩
  -- stp xzr, xzr, [x19, #0x180]
  refine stepStp 0x1004ef8#64 16120 .xzr .xzr (.Offset (.gpr 19#5) 0x180#64) (st + 0x180#64)
    (fun _ => 0#64) (fun _ => 0#64) rfl rfl (by decide) (by decide) goodZ
    (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) rt rt8 (fun _ => rfl)
    (fun _ => rfl) ?_
  · show ((R19 b).read 19#5 + 0x180#64, none) = (st + 0x180#64, none)
    rw [g19_16 b]
  have eW : ∀ b, ((zN (U b).mem st 16).write64 (st + 0x180#64) 0#64).write64
      (st + 0x180#64 + 8#64) 0#64 = clearW st (U b).mem := fun _ => rfl
  simp only [eW]
  dsimp only [BitVec.reduceAdd]
  have codeW : ∀ b, Code (clearW st (U b).mem) := fun b => by
    rw [← eW b]
    exact code_write64 _ (code_write64 _ (codeZ b) (rt b)) (rwN_write64 _ _ (rt8 b))
  have wW : ∀ b, Wrote (InRange st 400) (U b).mem (clearW st (U b).mem) := by
    intro b
    rw [← eW b]
    have i1 : InSet (InRange st 400) (st + 0x180#64) 8 := blk 384 8 (by omega)
    have i2 : InSet (InRange st 400) (st + 0x180#64 + 8#64) 8 := by
      rw [show st + 0x180#64 + 8#64 = st + BitVec.ofNat 64 392 by rw [BitVec.add_assoc]; rfl]
      exact blk 392 8 (by omega)
    have a1 := (wZ b).trans (Wrote.w64 0#64 i1 (rt b))
    exact a1.trans (Wrote.w64 0#64 i2 (rwN_write64 _ _ (rt8 b)))
  -- the saved registers
  have nst : ∀ (c : Nat), c + 8 ≤ 32 → ∀ i, i < 8 →
      ¬ InRange st 400 (spa + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := fun c hc i hi h =>
    (fresh_facts (fst false) h).2.1 (B.oth _ (G.frame_stk B (frame_in B G c i (by omega))))
  have sv : ∀ b (c : Nat), c + 8 ≤ 32 →
      (clearW st (U b).mem).read64 (spa + BitVec.ofNat 64 c) = (FM b).read64 (spa + BitVec.ofNat 64 c) :=
    fun b c hc => (read64_wrote (wW b) (nst c hc)).trans (frame64 B G hm b c hc)
  have f0 : ∀ b, (clearW st (U b).mem).read64 spa = (S b).regs.read 29#5 := fun b => by
    have h := (sv b 0 (by omega)).trans (hfm b).1
    rwa [BitVec.add_zero] at h
  have f8 : ∀ b, (clearW st (U b).mem).read64 (spa + 8#64) = ret := fun b =>
    (sv b 8 (by omega)).trans (hfm b).2.1
  have f16 : ∀ b, (clearW st (U b).mem).read64 (spa + 16#64) = (S b).regs.read 19#5 := fun b =>
    (sv b 16 (by omega)).trans (hfm b).2.2
  have rwF : ∀ b (c : Nat), c + 8 ≤ 32 → RwN (clearW st (U b).mem) (spa + BitVec.ofNat 64 c) 8 :=
    fun b c hc => (wW b).rwN (frameRwN B G hm b c hc)
  have rw0 : ∀ b, RwN (clearW st (U b).mem) spa 8 := fun b => by
    have h := rwF b 0 (by omega); rwa [BitVec.add_zero] at h
  have goodW : ∀ (Rg : Bool → RegFile) (pc : BitVec 64), Good (fun b => { U b with
      regs := Rg b, pc := pc, mem := clearW st (U b).mem }) := fun Rg pc b => ⟨codeW b, (hS0g b).1, (hS0g b).2⟩
  -- ldr x19, [sp, #16]
  refine stepLdr 0x1004efc#64 16124 .W64 .X64 19#5 (.Offset .sp 0x10#64) (spa + 16#64)
    (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide) rfl (goodW _ _)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) (fun b => ?_)
    (fun b => rwF b 16 (by omega)) (fun b => f16 b) ?_
  · show ((U b).sp &&& 0xf#64 == 0#64) = true
    rw [hm.spEq b]; exact alspa
  · show ((U b).sp + 0x10#64, none) = (spa + 16#64, none)
    rw [hm.spEq b]
  dsimp only [BitVec.reduceAdd]
  have esp : spa + 0x20#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    have := G.eq; have := sp.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  -- ldp x29, x30, [sp], #32
  refine stepLdpPost 0x1004f00#64 16128 29#5 30#5 0x20#64 spa (fun b => (S b).regs.read 29#5)
    (fun _ => ret) rfl rfl (by decide) (by decide) rfl rfl (goodW _ _) (fun _ => rfl)
    (hne _ (by decide)) (fun b => hm.spEq b) (fun b => ?_) rw0 (fun b => rwF b 8 (by omega))
    f0 f8 ?_ (fun b => Nat.le_of_eq (by rw [esp, B.spEq b]))
  · show ((U b).sp &&& 0xf#64 == 0#64) = true
    rw [hm.spEq b]; exact alspa
  rw [esp]
  dsimp only [BitVec.reduceAdd]
  -- ret
  refine stepA 0x1004f04#64 16132 (.ret (.gpr 30#5)) (fun _ s => { s with pc := ret })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨codeW b, (hS0g b).1, (hS0g b).2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg64, CpuState.setPC, rd_write]
  refine Reach.done (fun b => Or.inl ⟨(hg b).2.1, (B.x30 b).symm, (B.spEq b).symm⟩) ?_
  have kk : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 30#5 → (R19 b).read i = (R3 b).read i := by
    intro b i h0 h30
    rw [k15 b i h0 h30, k14 b i h0 h30, k13 b i h0 h30, k12 b i h0 h30, k11 b i h0 h30, k10 b i h0 h30, k9 b i h0 h30, k8 b i h0 h30, k7 b i h0 h30, k6 b i h0 h30, k5 b i h0 h30, k4 b i h0 h30, k3 b i h0 h30, k2 b i h0 h30, k1 b i h0 h30, k0 b i h0 h30]
  have x0 : ∀ b, (R19 b).read 0#5 = 0#64 := z15
  obtain ⟨Rg, hRg⟩ : ∃ Rg : Bool → RegFile, Rg = fun b =>
      (((R19 b).write 19#5 ((S b).regs.read 19#5)).write 29#5 ((S b).regs.read 29#5)).write 30#5
        ret := ⟨_, rfl⟩
  have hR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (Rg b).read i = (S b).regs.read i := by
    intro b i h1 h2
    rw [hRg]
    simp only [rd_write]
    by_cases c30 : i = 30#5
    · subst c30; simp at h2
    rw [if_neg c30]
    by_cases c29 : i = 29#5
    · rw [if_pos c29, c29]
    rw [if_neg c29]
    by_cases c19 : i = 19#5
    · rw [if_pos c19, c19]
    rw [if_neg c19]
    have c0 : ¬ i = 0#5 := fun e => by subst e; simp at h1
    rw [kk b i c0 c30, ← eR3, rd_write, if_neg c30, rd_write, if_neg c0]
    have h19' : i.toNat ≠ 19 := fun e => c19 (BitVec.eq_of_toNat_eq e)
    have h29' : i.toNat ≠ 29 := fun e => c29 (BitVec.eq_of_toNat_eq e)
    exact hm.r20 b i (by omega) (by omega)
  have hl : ∀ i, ¬ (sig sec lo sp).regs i → (Rg false).read i = (Rg true).read i := by
    intro i hi
    rw [hRg]
    simp only [rd_write]
    by_cases c30 : i = 30#5
    · rw [if_pos c30, if_pos c30]
    rw [if_neg c30, if_neg c30]
    by_cases c29 : i = 29#5
    · rw [if_pos c29, if_pos c29]; subst c29; exact B.sv _ hi
    rw [if_neg c29, if_neg c29]
    by_cases c19 : i = 19#5
    · rw [if_pos c19, if_pos c19]; subst c19; exact B.sv _ hi
    rw [if_neg c19, if_neg c19]
    by_cases c0 : i = 0#5
    · subst c0; rw [x0, x0]
    rw [kk false i c0 c30, kk true i c0 c30, hR3]
    simp only [rd_write, if_neg c30, if_neg c0]
    exact hm.low.1 i hi
  -- the block
  have same : ∀ (m1 m2 : Memory) a, m1.read8 a = m2.read8 a →
      (clearW st m1).read8 a = (clearW st m2).read8 a := by
    intro m1 m2 a h
    have z : ∀ n, (zN m1 st n).read8 a = (zN m2 st n).read8 a := by
      intro n
      induction n with
      | zero => rw [zN, zN]; exact h
      | succ n ih => rw [zN, zN]; unfold zslot; exact same_w64 _ _ (same_w64 _ _ (same_w64 _ _ ih))
    exact same_w64 _ _ (same_w64 _ _ (z 16))
  have ap : ∀ o k o' n, o + k ≤ o' ∨ o' + n ≤ o → o + k < 2 ^ 32 → o' + n < 2 ^ 32 →
      Apart (st + BitVec.ofNat 64 o) k (st + BitVec.ofNat 64 o') n := apart_nat st
  have e180 : st + 0x180#64 = st + BitVec.ofNat 64 384 := rfl
  have e188 : st + 0x188#64 = st + BitVec.ofNat 64 392 := rfl
  have e188' : st + 0x180#64 + 8#64 = st + BitVec.ofNat 64 392 := by rw [BitVec.add_assoc]; rfl
  have tb64 : ∀ b, (clearW st (U b).mem).read64 (st + 0x180#64) = 0#64 := fun b => by
    unfold clearW
    rw [e188', e180, read64_write64_apart _ _ _ _ (ap _ _ _ _ (by omega) (by omega) (by omega)),
      read64_write64_same]
  have F := fin_of hH B hm Rg (fun b => (U b).pstate) (fun b => clearW st (U b).mem) hR hl wW
    (fun a h => same _ _ a ((hz false a h).trans (hz true a h).symm)) fst ftb hstat
    (fun b => (read32_of_read64_zero _ _ (tb64 b)).1)
    (fun b => by
      rw [show st + 0x184#64 = st + 0x180#64 + 4#64 by rw [BitVec.add_assoc]; rfl]
      exact (read32_of_read64_zero _ _ (tb64 b)).2)
    (fun b j hj => by
      have hs : slot st j + 8#64 = st + BitVec.ofNat 64 (24 * j + 8) := slot_add st j 8
      unfold clearW
      rw [e188', e180, hs,
        read64_write64_apart _ _ _ _ (ap _ _ _ _ (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (ap _ _ _ _ (by omega) (by omega) (by omega)), ← hs]
      exact zN_data _ st 16 j (by omega) hj)
    (fun b => by rw [e188, ← e188']; unfold clearW; exact read64_write64_same _ _ _)
  subst hRg
  exact ⟨st, tb, F, fun _ => trivial⟩

end tail

/-! ## The prologue's frame -/

/-- The frame `ERR_clear_error`'s prologue writes at `spa = sp - 32`. -/
def cFM (m : Memory) (spa x29 ret x19 : BitVec 64) : Memory :=
  ((m.write64 spa x29).write64 (spa + 8#64) ret).write64 (spa + 16#64) x19

theorem cFM_reads (m : Memory) (spa x29 ret x19 : BitVec 64) :
    (cFM m spa x29 ret x19).read64 (spa + BitVec.ofNat 64 0) = x29 ∧
    (cFM m spa x29 ret x19).read64 (spa + BitVec.ofNat 64 8) = ret ∧
    (cFM m spa x29 ret x19).read64 (spa + BitVec.ofNat 64 16) = x19 := by
  have e0 : spa = spa + 0#64 := (BitVec.add_zero spa).symm
  unfold cFM
  generalize hb : spa = b at e0 ⊢
  have hM : ((m.write64 b x29).write64 (b + 8#64) ret).write64 (b + 16#64) x19 =
      ((m.write64 (b + 0#64) x29).write64 (b + 8#64) ret).write64 (b + 16#64) x19 := by
    rw [BitVec.add_zero]
  rw [hM]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [rd_off, read64_write64_same]

section clearrun

variable {k : State → State} {S : Bool → State} {env : HeapEnv}
  {L : Live} {lo sp ret : BitVec 64} {sec : Secrets}
  {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop} {R bc nc tc : Nat}

set_option maxHeartbeats 4000000 in
theorem clear_run (hP : PthreadOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (hpc : ∀ b, (S b).pc = 0x1004dd4#64) (B : Base S env L lo sp ret sec)
    (hinv : ∀ b, HInv env L R bc nc tc (S b)) (hR : 400 ≤ R) (hb : errFirstPhys ≤ bc)
    (hn : errFirstCount ≤ nc) (ht : errFirstBytes ≤ tc) :
    Reach k S S (ClearQ S env L lo sp sec HInv R (bc - mallocPhysCost 400 - mallocPhysCost 40)
      (nc - mapCountCost 400 - mapCountCost 40) (tc - mapByteCost 400 - mapByteCost 40)) := by
  have hne := hne_of B
  have hg : Good S := fun b => ⟨code_of_loaded (B.img b), B.run b, B.dit b⟩
  obtain ⟨spa, hspa⟩ : ∃ spa, spa = sp - 32#64 := ⟨_, rfl⟩
  have G : Geo lo sp spa 32 := by
    refine ⟨?_, by omega, by omega, by omega⟩
    rw [hspa, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    have := sp.isLt; have := B.loLe; omega
  have espa : sp + 0xffffffffffffffe0#64 = spa := by rw [hspa]; bv_omega
  have alspa : (spa &&& 0xf#64 == 0#64) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    rw [show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := G.spa_al B
    simp only [BitVec.toNat_ofNat]
    omega
  have ins : ∀ (x : BitVec 64) (c : Nat), x = spa + BitVec.ofNat 64 c → c + 8 ≤ 32 →
      InSet (InRange spa 32) x 8 := fun x c e h i hi => by rw [e]; exact frame_in B G c i (by omega)
  have rws : ∀ b (x : BitVec 64) (c : Nat), x = spa + BitVec.ofNat 64 c → c + 8 ≤ 32 →
      RwN (S b).mem x 8 := fun b x c e h i hi =>
    (B.stk b _ (G.frame_stk B (ins x c e h i hi))).1
  have z0 : spa = spa + BitVec.ofNat 64 0 := (BitVec.add_zero spa).symm
  have codeW : ∀ b (m' : Memory), Wrote (InRange spa 32) (S b).mem m' → Code m' :=
    fun b m' w => code_of_loaded (s := { S b with mem := m' }) (imageLoaded_of (B.img b) w
      (fun x hx hg => B.stk_img (G.frame_stk B hx) (got_image hg))
      (fun x hx => (B.stk b x (G.frame_stk B hx)).1))
  have rwW : ∀ b (m' : Memory) (x : BitVec 64) (c : Nat), Wrote (InRange spa 32) (S b).mem m' →
      x = spa + BitVec.ofNat 64 c → c + 8 ≤ 32 → RwN m' x 8 :=
    fun b m' x c w e h => w.rwN (rws b x c e h)
  have stW : ∀ b (m' : Memory) (x v : BitVec 64) (c : Nat), Wrote (InRange spa 32) (S b).mem m' →
      x = spa + BitVec.ofNat 64 c → c + 8 ≤ 32 →
      Wrote (InRange spa 32) (S b).mem (m'.write64 x v) :=
    fun b m' x v c w e h => w.trans (Wrote.w64 v (ins x c e h) (w.rwN (rws b x c e h)))
  have W1 : ∀ b, Wrote (InRange spa 32) (S b).mem
      (((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64) ret) := fun b =>
    stW b _ _ _ 8 (stW b _ _ _ 0 (Wrote.refl _ _) z0 (by omega)) rfl (by omega)
  have W : ∀ b, Wrote (InRange spa 32) (S b).mem
      (cFM (S b).mem spa ((S b).regs.read 29#5) ret ((S b).regs.read 19#5)) :=
    fun b => stW b _ _ _ 16 (W1 b) rfl (by omega)
  -- stp x29, x30, [sp, #-32]!
  refine stepStpPre 0x1004dd4#64 15828 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64 sp
    (fun b => (S b).regs.read 29#5) (fun _ => ret) rfl rfl (by decide) (by decide) hg hpc
    (hne _ (by decide)) B.spEq (fun b => ?_) (fun b => by rw [espa]; exact rws b spa 0 z0 (by omega))
    (fun b => by rw [espa]; exact rws b _ 8 rfl (by omega)) (fun _ => rfl) B.x30 ?_
    (by rw [espa]; have := G.lt; omega)
  · show ((S b).sp &&& 0xf#64 == 0#64) = true
    rw [B.spEq b]
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,
      show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using B.al
  simp only [espa]
  dsimp only [BitVec.reduceAdd]
  have g1 : ∀ (Rg : Bool → RegFile) (pc : BitVec 64), Good (fun b => { S b with
      regs := Rg b, mem := ((S b).mem.write64 spa ((S b).regs.read 29#5)).write64 (spa + 8#64) ret,
      sp := spa, pc := pc }) :=
    fun Rg pc b => ⟨codeW b _ (W1 b), B.run b, B.dit b⟩
  -- mov w0, wzr
  refine stepA 0x1004dd8#64 15832 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (g1 (fun b => (S b).regs) _)
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32]
  dsimp only [BitVec.reduceAdd]
  -- str x19, [sp, #16]
  refine stepStr 0x1004ddc#64 15836 .X64 (.gpr 19#5) (.Offset .sp 0x10#64) (spa + 16#64)
    (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide)
    (g1 _ _) (fun _ => rfl) (hne _ (by decide)) (fun b => alspa)
    (fun b => rfl) (fun b => rwW b _ _ 16 (W1 b) rfl (by omega)) (fun _ => rfl) ?_
  dsimp only [BitVec.reduceAdd, Mem.writeSized]
  have g3 : ∀ (Rg : Bool → RegFile) (pc : BitVec 64), Good (fun b => { S b with
      regs := Rg b, mem := cFM (S b).mem spa ((S b).regs.read 29#5) ret ((S b).regs.read 19#5),
      sp := spa, pc := pc }) :=
    fun Rg pc b => ⟨codeW b _ (W b), B.run b, B.dit b⟩
  -- mov x29, sp
  refine stepA 0x1004de0#64 15840 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ s => { s with regs := s.regs.write 29#5 spa, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (g3 _ _) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg64, evalAddSub,
      AddWithCarry64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
    try bv_omega
  dsimp only [BitVec.reduceAdd]
  -- bl CRYPTO_get_thread_local
  refine stepA 0x1004de4#64 15844 (.bl 0x18e0#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004de8#64, pc := 0x10066c4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (g3 _ _) (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  have cR : mallocPhysCost 400 ≤ bc := by unfold errFirstPhys at hb; omega
  have cN : mapCountCost 400 ≤ nc := by unfold errFirstCount at hn; omega
  have cT : mapByteCost 400 ≤ tc := by unfold errFirstBytes at ht; omega
  refine tcall hP hH B G (mid_pro hH B G _ W hinv
    (fun b => (((S b).regs.write 0#5 0#64).write 29#5 spa).write 30#5 0x1004de8#64) 0x10066c4#64
    (fun b i h1 h2 => by
      rw [rd_write, if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide)])
    (fun b => by rw [rd_write, if_neg (by decide), rd_write, if_pos rfl])
    (low_write (low_write (low_write B.sv _ _) _ _) _ _))
    0x1004de8#64 (fun _ => rfl) (fun b => by rw [rd_write, if_pos rfl])
    (fun b => by simp [rd_write])
    (fun b => errZero_congr (fun a ha => (W b).rd a
      (fun h => B.stk_img (G.frame_stk B h) (errStatic_image ha))) (B.zero b)) ?_
  intro T1 hm1 hpc1 hx0 hx19 hI
  -- mov x19, x0
  refine stepA 0x1004de8#64 15848 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 19#5 0#64, pc := 0x1004dec#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm1.good
    hpc1 (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      hx0 b, hpc1 b]
  -- cbz x0 (taken)
  refine stepA 0x1004dec#64 15852 (.cbz .W64 false (.gpr 0#5) 0x11c#64)
    (fun _ s => { s with pc := 0x1004f08#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm1.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, rd_write, hx0 b, CpuState.setPC]
  -- mov w0, #1; mov w1, #400
  refine stepA 0x1004f08#64 16136 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun _ s => { s with regs := s.regs.write 0#5 1#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm1.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004f0c#64 16140 (.moveWide .W32 .MOVZ (.gpr 1#5) 0x190#16 0)
    (fun _ s => { s with regs := s.regs.write 1#5 400#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm1.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  dsimp only [BitVec.reduceAdd]
  -- bl calloc
  refine stepA 0x1004f10#64 16144 (.bl 0x6328#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004f14#64, pc := 0x100b238#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm1.good
    (fun _ => rfl) (hne _ (by decide)) (fun b => rfl) ?_
  refine ccall hH B G (mid_regs hH hm1
    (fun b => ((((T1 b).regs.write 19#5 0#64).write 0#5 1#64).write 1#5 400#64).write 30#5
      0x1004f14#64) (fun b => (T1 b).pstate) 0x100b238#64
    (fun b i h1 h2 => by
      rw [rd_write, if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide)])
    (fun b => by
      rw [rd_write, if_neg (by decide), rd_write, if_neg (by decide), rd_write, if_neg (by decide),
        rd_write, if_neg (by decide)]; exact hm1.r29 b)
    (low_write (low_write (low_write (low_write hm1.low.1 _ _) _ _) _ _) _ _))
    0x1004f14#64 (by decide +kernel) (by decide) (fun _ => rfl)
    (fun b => by rw [rd_write, if_pos rfl]) (fun b => by simp [rd_write])
    (fun b => by simp [rd_write]) (by omega) cR cN cT ?_
  intro T2 st hm2 hpc2 hx0' hk2 hfr hzr hes
  have hstne : st ≠ 0#64 := (hfr false).1
  -- cbz x0 (not taken)
  refine stepA 0x1004f14#64 16148 (.cbz .W64 false (.gpr 0#5) 0xffffffffffffffe8#64)
    (fun _ s => { s with pc := 0x1004f18#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good hpc2
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg64, hx0' b, beq_false_of_ne hstne,
      CpuState.advancePC, hpc2 b]
  -- mov x19, x0
  refine stepA 0x1004f18#64 16152 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 19#5 st, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      hx0' b]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004f1c#64 16156 .nop (fun _ s => { s with pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004f20#64 16160 (.adr false (.gpr 2#5) 0xf4#64)
    (fun _ s => { s with regs := s.regs.write 2#5 0x1005014#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => rfl) ?_
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004f24#64 16164 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ s => { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift32]
  dsimp only [BitVec.reduceAdd]
  refine stepA 0x1004f28#64 16168 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 19#5) .LSL 0)
    (fun _ s => { s with regs := s.regs.write 1#5 st, pc := s.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, evalLogical, shiftVal, shift64,
      rd_write]
  dsimp only [BitVec.reduceAdd]
  -- bl CRYPTO_set_thread_local
  refine stepA 0x1004f2c#64 16172 (.bl 0x182c#64)
    (fun _ s => { s with regs := s.regs.write 30#5 0x1004f30#64, pc := 0x1006758#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm2.good
    (fun _ => rfl) (hne _ (by decide)) (fun b => rfl) ?_
  have hI2 : ∀ b, SetTL.Init (T2 b).mem := fun b =>
    ⟨(read32_congr (P := ErrStatic) (hes b) _ (es_bss _ (by decide) (by decide))).trans (hI b).once,
      (read32_congr (P := ErrStatic) (hes b) _ (es_bss _ (by decide) (by decide))).trans
        (hI b).created,
      (read32_congr (P := ErrStatic) (hes b) _ (es_bss _ (by decide) (by decide))).trans (hI b).key,
      (read64_congr (P := ErrStatic) (hes b) _ es_tsd).trans (hI b).tsd,
      (read64_congr (P := ErrStatic) (hes b) _ es_musl).trans (hI b).tsd0,
      fun a ha => (hes b a (lock_facts ha).1).trans ((hI b).lock a ha)⟩
  refine scall hP hH B G (mid_regs hH hm2
    (fun b => ((((((T2 b).regs.write 19#5 st).write 2#5 0x1005014#64).write 0#5 0#64).write 1#5
      st).write 30#5 0x1004f30#64)) (fun b => (T2 b).pstate) 0x1006758#64
    (fun b i h1 h2 => by
      rw [rd_write, if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide), rd_write,
        if_neg (by intro e; subst e; revert h1 h2; decide)])
    (fun b => by
      rw [rd_write, if_neg (by decide), rd_write, if_neg (by decide), rd_write, if_neg (by decide),
        rd_write, if_neg (by decide), rd_write, if_neg (by decide)]; exact hm2.r29 b)
    (low_write (low_write (low_write (low_write (low_write hm2.low.1 _ _) _ _) _ _) _ _) _ _))
    0x1004f30#64 0x1005014#64 (fun _ => rfl)
    (fun b => by rw [rd_write, if_pos rfl]) (fun b => by simp [rd_write])
    (fun b => by simp [rd_write]) (fun b => by simp [rd_write]) hI2
    (fun a ha => ⟨(fresh_facts (hfr false) ha).1, (fresh_facts (hfr false) ha).2.1⟩)
    (by omega) (by rw [cost40]; unfold errFirstPhys at hb; omega)
    (by rw [count40]; unfold errFirstCount at hn; omega)
    (by rw [bytes40]; unfold errFirstBytes at ht; omega) ?_
  intro T3 tb hm3 hpc3 hx03 hk3 hftb hstb hstat3
  -- cbnz w0 (taken)
  refine stepA 0x1004f30#64 16176 (.cbz .W32 true (.gpr 0#5) 0xfffffffffffffec0#64)
    (fun _ s => { s with pc := 0x1004df0#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hm3.good hpc3
    (hne _ (by decide)) (fun b => ?_) ?_
  · simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hx03 b, hpc3 b,
      CpuState.setPC]
  exact clear_tail hH B G (mid_regs hH hm3 (fun b => (T3 b).regs) (fun b => (T3 b).pstate)
      0x1004df0#64 (fun b i _ _ => rfl) hm3.r29 hm3.low.1)
    (fun b => cFM_reads _ _ _ _ _) (fun _ => rfl)
    (fun b => (hk3 b 19#5 (by decide) (by decide)).trans (by simp [rd_write]))
    (fun b => fresh_keep (hfr b) (fun a ha => ⟨(hstb b a ha).1, (hstb b a ha).2.1⟩)) hftb
    (fun b a ha => (hstb b a ha).2.2.trans (hzr b a ha)) hstat3

end clearrun

end Q793.Clear0

namespace Q793

/-- `ERR_clear_error` on the queue's first use (`p.O = []`): it leaves the queue empty, with the
zeroed `ERR_STATE` block `st` and its thread-local table `tb` (`N = [(st, 400), (tb, 40)]`). -/
theorem clear0 (k : State → State)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hP : PthreadOk (kernelProgram k)) (env : HeapEnv) :
    CtCallOut (kernelProgram k) errClearAddr
      (fun p s => ErrCallPre HInv EInv env p s ∧ p.O = [])
      (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
      (fun p N s₀ s => ErrCallPost HInv EInv env p [] N s₀ s) := by
  refine Get0.ct_first k HInv hH env returnSites_clear (by decide) (by decide)
    (fun _ => True) (fun p N s₀ s _ hpost _ => hpost) ?_
  intro S L lo sp sec R bc nc tc hpc B hinv hR hb hn ht
  exact Clear0.clear_run hP hH hpc B hinv hR hb hn ht

end Q793
end

namespace Q793
open Arm64 ChachaPolyCt

theorem exists_errOk_of_heapOk_dev :
    ∀ k, KernelOk k → ∀ HInv, HeapOk_v2 (kernelProgram k) HInv →
      ∃ EInv, ErrOk (kernelProgram k) HInv EInv := fun k hk HInv hH =>
  have hP := ChachaPolyCt.pthreadOk k hk
  ⟨EInv, errOk_of_firstUse k HInv hH (put0 k HInv hH hP) (get0 k HInv hH hP) (clear0 k HInv hH hP)⟩

end Q793

open ChachaPolyCt in
theorem solution :
    ∀ k, KernelOk k → ∀ HInv, HeapOk_v2 (kernelProgram k) HInv → ∃ EInv, ErrOk (kernelProgram k) HInv EInv :=
  Q793.exists_errOk_of_heapOk_dev
