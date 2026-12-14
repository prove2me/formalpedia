-- Prove2me | solution 1 for ChachaPolyCt.osslOk_of_heapOk_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T02:38:47.003505+00:00
-- url     : https://prove2.me/submissions/86d343e7-308c-4f70-9701-c3d31687ba7e

import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl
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

theorem add_ofNat_ne (a : BitVec 64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : i ≠ j) : a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro e
  have e' := (BitVec.add_right_inj a).mp e
  have := congrArg BitVec.toNat e'
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact h this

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

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- A run to `NStop` that ends at the call's return is a run to `CallStop`. -/
theorem runTo_callStop_of_nstop {prog : Program} {t u v : State} {tr : List Effect}
    (h : RunTo prog (NStop t) u v tr) (hv : CallStop t v) : RunTo prog (CallStop t) u v tr := by
  induction h with
  | here _ => exact .here hv
  | step hc hs _ ih => exact .step (fun h => hc (Or.inl h)) hs (ih hv)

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

end Q793
end

section
/-!
# q771: `CRYPTO_get_thread_local(0)` after the first use, in lockstep
-/

open Arm64 ChachaPolyCt

namespace Q793

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

/-- All bytes of `[a, a + n)` are in `A`. -/
def InSet (A : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → A (a + BitVec.ofNat 64 i)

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

/-- `RunTo` without the condition on the last state. -/
inductive Path (prog : Program) (stop : State → Prop) : State → State → List Effect → Prop where
  | refl (s : State) : Path prog stop s s []
  | step {s₁ s₂ s₃ : State} {tr : List Effect}
      (hcont : ¬ stop s₁) (hstep : Step prog s₁ s₂) (hrest : Path prog stop s₂ s₃ tr) :
      Path prog stop s₁ s₃ (stepEffects prog s₁ s₂ ++ tr)

theorem Path.append {prog : Program} {stop : State → Prop} {s t u : State} {a b : List Effect}
    (h : Path prog stop s t a) (g : RunTo prog stop t u b) : RunTo prog stop s u (a ++ b) := by
  induction h with
  | refl _ => exact g
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step hc hs (ih g)

/-- q782: stops at `NStop` (StaysNested's stop), given `sp` at or below the entry `sp`. -/
def Reach (k : State → State) (s₀ S : Bool → State) (Q : (Bool → State) → Prop) : Prop :=
  (∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat) →
  ∃ tr S', (∀ b, Path (kernelProgram k) (NStop (s₀ b)) (S b) (S' b) tr) ∧ Clean tr ∧ Q S'

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem Reach.done (h : Q S) : Reach k s₀ S Q :=
  fun _ => ⟨[], S, fun _ => .refl _, fun _ h => (List.not_mem_nil h).elim, h⟩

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
  obtain ⟨tr, S', hr, hcl, hq⟩ := h (fun b => hspf b (hsb b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  refine ⟨(.pc pcv :: eff) ++ tr, S', fun b => ?_, ?_, hq⟩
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
  · intro e he'
    rw [List.cons_append, List.mem_cons, List.mem_append] at he'
    rcases he' with rfl | h | h
    · rfl
    · exact hc e h
    · exact hcl e h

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

/-- `m'` is `m` with the `k` bytes at `a` zeroed. -/
structure ZeroW (a : BitVec 64) (k : Nat) (m m' : Memory) : Prop where
  perm : ∀ x, m'.perm x = m.perm x
  vm : ∀ x, m'.vmMeta x = m.vmMeta x
  out : ∀ x, (∀ i, i < k → x ≠ a + BitVec.ofNat 64 i) → m'.read8 x = m.read8 x
  zero : ∀ i, i < k → m'.read8 (a + BitVec.ofNat 64 i) = 0#8

theorem ZeroW.rwN {a : BitVec 64} {k : Nat} {m m' : Memory} (h : ZeroW a k m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n :=
  fun i hi => isRw_congr ⟨h.perm _, h.vm _⟩ (hx i hi)

theorem ZeroW.append {a : BitVec 64} {k l : Nat} {m m1 m2 : Memory} (h : ZeroW a k m m1)
    (g : ZeroW (a + BitVec.ofNat 64 k) l m1 m2) : ZeroW a (k + l) m m2 := by
  have e : ∀ i, a + BitVec.ofNat 64 k + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (k + i) := by
    intro i; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x), ?_, ?_⟩
  · intro x hx
    rw [g.out x (fun i hi => by rw [e]; exact hx _ (by omega)),
      h.out x (fun i hi => hx _ (by omega))]
  · intro i hi
    by_cases c : ∃ j, j < l ∧ a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 k + BitVec.ofNat 64 j
    · obtain ⟨j, hj, ej⟩ := c
      rw [ej]; exact g.zero j hj
    · have c' : ∀ j, j < l → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 k + BitVec.ofNat 64 j :=
        fun j hj ej => c ⟨j, hj, ej⟩
      rw [g.out _ c']
      by_cases hik : i < k
      · exact h.zero i hik
      · refine absurd ?_ (c' (i - k) (by omega))
        rw [e]; congr 2; omega

theorem zeroW_w8 {m : Memory} {a : BitVec 64} (h : IsRw m a) : ZeroW a 1 m (m.write8 a 0#8) := by
  have ea : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  refine ⟨fun x => perm_write8 m a x _, fun x => vmMeta_write8 m a x _ h, ?_, ?_⟩
  · intro x hx
    rw [read8_write8, if_neg]
    have := hx 0 (by omega)
    rwa [ea] at this
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [ea, read8_write8, if_pos rfl]

theorem zeroW_next {m m1 : Memory} {a : BitVec 64} {n i : Nat} (w : ZeroW a i m m1)
    (h : RwN m a n) (hi : i < n) : ZeroW a (i + 1) m (m1.write8 (a + BitVec.ofNat 64 i) 0#8) :=
  w.append (zeroW_w8 (w.rwN h i hi))

theorem zeroW_nil (a : BitVec 64) (m : Memory) : ZeroW a 0 m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun i hi => by omega⟩

theorem zeroW_w64 {m : Memory} {a : BitVec 64} (h : RwN m a 8) : ZeroW a 8 m (m.write64 a 0#64) := by
  have e : ∀ k, (0#64 : BitVec 64).extractLsb' k 8 = 0#8 := fun k => by simp
  have e1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have e0 := zeroW_next (zeroW_nil a m) h (by omega : 0 < 8)
  unfold Mem.write64
  simp only [e]
  exact zeroW_next (zeroW_next (zeroW_next (zeroW_next (zeroW_next (zeroW_next (zeroW_next e0 h
    (by omega)) h (by omega)) h (by omega)) h (by omega)) h (by omega)) h (by omega)) h
    (by omega)

theorem rwN_off {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) (o k : Nat)
    (hk : o + k ≤ n) : RwN m (a + BitVec.ofNat 64 o) k := rwN_sub h o k hk

theorem zeroW_w128 {m : Memory} {a : BitVec 64} (h : RwN m a 16) :
    ZeroW a 16 m (m.write128 a 0#128) := by
  have e : ∀ k, (0#128 : BitVec 128).extractLsb' k 64 = 0#64 := fun k => by simp
  have h8 : RwN m a 8 := fun i hi => h i (by omega)
  have w := zeroW_w64 h8
  have w2 := zeroW_w64 (w.rwN (rwN_off h 8 8 (by omega)))
  unfold Mem.write128
  simp only [e]
  exact w.append w2

theorem zeroW_pair {m : Memory} {a : BitVec 64} (h : RwN m a 32) :
    ZeroW a 32 m ((m.write128 a 0#128).write128 (a + 16#64) 0#128) := by
  have h8 : RwN m a 16 := fun i hi => h i (by omega)
  have w := zeroW_w128 h8
  have w2 := zeroW_w128 (w.rwN (rwN_off h 16 16 (by omega)))
  exact w.append w2

theorem zeroW_zva {m : Memory} {a : BitVec 64} (h : RwN m a 64) :
    ZeroW a 64 m (simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 a m) := by
  have h16 : RwN m a 16 := fun i hi => h i (by omega)
  have w1 := zeroW_w128 h16
  have w2 := w1.append (zeroW_w128 (w1.rwN (rwN_off h 16 16 (by omega))))
  have w3 := w2.append (zeroW_w128 (w2.rwN (rwN_off h 32 16 (by omega))))
  have w4 := w3.append (zeroW_w128 (w3.rwN (rwN_off h 48 16 (by omega))))
  have e2 : a + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = a + BitVec.ofNat 64 32 := by
    rw [BitVec.add_assoc]; rfl
  have e3 : a + BitVec.ofNat 64 32 + BitVec.ofNat 64 16 = a + BitVec.ofNat 64 48 := by
    rw [BitVec.add_assoc]; rfl
  simp only [simdStoreRegs, Mem.writeSimdSized, SimdMemSize.bytes]
  rw [e2, e3]
  exact w4

/-! ## The wiped range -/

/-- `m'` is `m0` changed only inside `[p, p + N)`, with the offsets in `C` zeroed. -/
structure Zr (p : BitVec 64) (N : Nat) (C : Nat → Prop) (m0 m : Memory) : Prop where
  wrote : Wrote (InRange p N) m0 m
  zero : ∀ o, o < N → C o → m.read8 (p + BitVec.ofNat 64 o) = 0#8

theorem Zr.refl (p : BitVec 64) (N : Nat) (m : Memory) : Zr p N (fun _ => False) m m :=
  ⟨Wrote.refl _ _, fun _ _ h => h.elim⟩

theorem Zr.mono {p : BitVec 64} {N : Nat} {C D : Nat → Prop} {m0 m : Memory} (h : Zr p N C m0 m)
    (s : ∀ o, o < N → D o → C o) : Zr p N D m0 m :=
  ⟨h.wrote, fun o ho hd => h.zero o ho (s o ho hd)⟩

theorem Zr.rwN {p : BitVec 64} {N : Nat} {C : Nat → Prop} {m0 m : Memory} (h : Zr p N C m0 m)
    (h0 : RwN m0 p N) (o k : Nat) (hk : o + k ≤ N) : RwN m (p + BitVec.ofNat 64 o) k :=
  h.wrote.rwN (rwN_off h0 o k hk)

theorem add_ofNat_inj {a : BitVec 64} {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j) : i = j := by
  by_cases e : i = j
  · exact e
  · exact absurd h (add_ofNat_ne a hi hj e)

theorem Zr.write {p : BitVec 64} {N : Nat} {C : Nat → Prop} {m0 m m' : Memory} {o k : Nat}
    (h : Zr p N C m0 m) (z : ZeroW (p + BitVec.ofNat 64 o) k m m') (hk : o + k ≤ N)
    (hN : p.toNat + N < 2 ^ 64) :
    Zr p N (fun j => C j ∨ (o ≤ j ∧ j < o + k)) m0 m' := by
  have e : ∀ i, p + BitVec.ofNat 64 o + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (o + i) := by
    intro i; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨h.wrote.trans ⟨z.perm, z.vm, fun x hx => z.out x (fun i hi ei => hx ?_)⟩, ?_⟩
  · rw [ei, e]; exact inRange_add p N _ hN (by omega)
  · intro j hj hc
    by_cases c : o ≤ j ∧ j < o + k
    · have := z.zero (j - o) (by omega)
      rwa [e, show o + (j - o) = j by omega] at this
    · rcases hc with hc | hc
      · rw [z.out, h.zero j hj hc]
        intro i hi ei
        rw [e] at ei
        have := add_ofNat_inj (by omega) (by omega) ei
        exact c ⟨by omega, by omega⟩
      · exact absurd hc c

/-- Code is not writable, so a write set of writable bytes keeps it. -/
theorem _root_.Q793.Wrote.code {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (hA : ∀ x, A x → IsRw m x) (c : Code m) : Code m' := by
  intro i hi
  have hi' := c i hi
  have na : ¬ A (0x1001000#64 + BitVec.ofNat 64 i) := by
    intro a
    have := (hA _ a).1
    rw [hi'.1] at this
    exact absurd this (by decide)
  rw [h.perm, h.rd _ na]
  exact hi'

theorem rw_inRange {m : Memory} {p : BitVec 64} {N : Nat} (h : RwN m p N) (x : BitVec 64)
    (hx : InRange p N x) : IsRw m x := by
  unfold InRange at hx
  have := h (x.toNat - p.toNat) (by omega)
  have e : p + BitVec.ofNat 64 (x.toNat - p.toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_of p _ (by have := x.isLt; omega)]
    omega
  rwa [e] at this

theorem Zr.code {p : BitVec 64} {N : Nat} {C : Nat → Prop} {m0 m : Memory} (h : Zr p N C m0 m)
    (h0 : RwN m0 p N) (c : Code m0) : Code m :=
  h.wrote.code (rw_inRange h0) c

/-! ## States of the two runs -/

def St (S : Bool → State) (R : Bool → RegFile) (V : Bool → VRegFile) (P : Bool → PState)
    (pc : BitVec 64) (M : Bool → Memory) : Bool → State :=
  fun b => { S b with regs := R b, vregs := V b, pstate := P b, pc := pc, mem := M b }

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
variable {R : Bool → RegFile} {V : Bool → VRegFile} {P : Bool → PState} {M : Bool → Memory}

theorem goodSt (hg : Good S) (pc : BitVec 64) (hc : ∀ b, Code (M b)) : Good (St S R V P pc M) :=
  fun b => ⟨hc b, (hg b).2.1, (hg b).2.2⟩

/-! ## Register steps -/

/-- A DIT-covered register or control instruction without effects. -/
theorem stA (pcv : BitVec 64) (o : Nat) (i : Instr) (pc' : BitVec 64) (R' : Bool → RegFile)
    (V' : Bool → VRegFile) (P' : Bool → PState)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hc : ∀ b, Code (M b)) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (St S R V P pcv M b) = St S R' V' P' pc' M b)
    (h : Reach k s₀ (St S R' V' P' pc' M) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s₀ (St S R V P pcv M) Q :=
  stepA pcv o i (fun b _ => St S R' V' P' pc' M b) hdec ha ho h4 hi hcov hbase (goodSt hg _ hc)
    (fun _ => rfl) hra hx h hm

/-! ## Zero stores -/

/-- An instruction that zeroes `n` bytes at offset `o'` of the wiped range, in both runs. -/
theorem stZ (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (R' : Bool → RegFile)
    (W : Memory → Memory) (p : BitVec 64) (N o' n : Nat) {C D : Nat → Prop} {M0 : Bool → Memory}
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hc0 : ∀ b, Code (M0 b)) (h0 : ∀ b, RwN (M0 b) p N) (hz : ∀ b, Zr p N C (M0 b) (M b))
    (hk : o' + n ≤ N) (hN : p.toNat + N < 2 ^ 64)
    (hW : ∀ m : Memory, RwN m (p + BitVec.ofNat 64 o') n → ZeroW (p + BitVec.ofNat 64 o') n m (W m))
    (hD : ∀ j, j < N → D j → C j ∨ (o' ≤ j ∧ j < o' + n))
    (hx : ∀ b, Zr p N C (M0 b) (M b) → execInstPure i (St S R V P pcv M b)
      = St S R' V P (pcv + 4#64) (fun b => W (M b)) b)
    (he : ∀ b, Zr p N C (M0 b) (M b) → instEffects (St S R V P pcv M b)
      (St S R' V P (pcv + 4#64) (fun b => W (M b)) b) i = eff)
    (hcl : Clean eff)
    (h : ∀ M' : Bool → Memory, (∀ b, Zr p N D (M0 b) (M' b)) →
      Reach k s₀ (St S R' V P (pcv + 4#64) M') Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ (St S R V P pcv M) Q := by
  refine step pcv o i eff (fun b _ => St S R' V P (pcv + 4#64) (fun b => W (M b)) b) hdec ha ho h4 hi
    (goodSt hg _ (fun b => (hz b).code (h0 b) (hc0 b))) (fun _ => rfl) hra
    (fun b => hx b (hz b)) (fun b => he b (hz b)) hcl ?_ hm
  refine h (fun b => W (M b)) (fun b => ?_)
  exact ((hz b).write (hW (M b) ((hz b).rwN (h0 b) o' n hk)) hk hN).mono hD

end Q793.Ossl
end

section
/-!
# q771 (OPENSSL_free): the instructions of musl `memset` over `St`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Ossl

/-- The flags of `cmp x, y`. -/
def cmpPS (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

theorem addWC_res (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem cmpPS_c (x y : BitVec 64) : (cmpPS x y).c = decide (y.toNat ≤ x.toNat) := by
  show (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb = _
  have := x.isLt
  have := y.isLt
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat]
  rw [decide_eq_decide]
  omega

theorem cmpPS_z (x y : BitVec 64) : (cmpPS x y).z = decide (x.toNat = y.toNat) := by
  show ((AddWithCarry64 x (~~~y) true).1 == 0#64) = _
  rw [addWC_res]
  have := x.isLt
  have := y.isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

theorem hi_cmp (x y : BitVec 64) : ConditionHolds .HI (cmpPS x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, cmpPS_c, cmpPS_z]
  by_cases h : y.toNat < x.toNat
  · rw [decide_eq_true (by omega : y.toNat ≤ x.toNat),
      decide_eq_false (by omega : ¬ x.toNat = y.toNat), decide_eq_true h]
    rfl
  · rw [decide_eq_false h]
    by_cases e : x.toNat = y.toNat
    · rw [decide_eq_true e]; simp
    · rw [decide_eq_false (by omega : ¬ y.toNat ≤ x.toNat)]; rfl

theorem cs_cmp (x y : BitVec 64) : ConditionHolds .CS (cmpPS x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, cmpPS_c]

theorem ne_cmp (x y : BitVec 64) : ConditionHolds .NE (cmpPS x y) = !decide (x.toNat = y.toNat) := by
  simp only [ConditionHolds, cmpPS_z]

theorem bit_ofNat (N j : Nat) (hj : j < 64) :
    (BitVec.ofNat 64 N).getLsbD j = decide (N / 2 ^ j % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]

variable {S : Bool → State} {R : Bool → RegFile} {V : Bool → VRegFile} {P : Bool → PState}
variable {M : Bool → Memory} {b : Bool} {pc : BitVec 64}

theorem rr (n : BitVec 5) (hn : (n == 31#5) = false) :
    (St S R V P pc M b).readReg64 (.gpr n) = (R b).read n := by
  show (if (n == 31#5) = true then 0#64 else (R b).read n) = _
  rw [hn]; rfl

theorem wr (n : BitVec 5) (v : BitVec 64) (hn : (n == 31#5) = false) :
    (St S R V P pc M b).writeReg64 (.gpr n) v
      = St S (fun b => (R b).write n v) V P pc M b := by
  show ({ St S R V P pc M b with
    regs := if (n == 31#5) = true then (R b) else (R b).write n v } : State) = _
  rw [hn]; rfl

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem shift_zero (x : BitVec 64) : shiftVal .W64 x .LSL 0 = x := by
  show shift64 x .LSL 0 = x
  simp [shift64]

theorem as_subs (x y : BitVec 64) :
    evalAddSub .W64 .SUBS x y none = (x - y, some (cmpPS x y)) := by
  rw [← addWC_res]; rfl

theorem as_sub (x y : BitVec 64) : evalAddSub .W64 .SUB x y none = (x - y, none) := by
  rw [← addWC_res]; rfl

theorem as_add (x y : BitVec 64) : evalAddSub .W64 .ADD x y none = (x + y, none) := by
  rw [← addWC_add]; rfl

theorem ex_cmpImm (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (St S R V P pc M b)
      = St S R V (fun b => cmpPS ((R b).read n) (imm.zeroExtend 64)) (pc + 4#64) M b := by
  show execAddSubImm .W64 .SUBS .xzr (.gpr n) imm false (St S R V P pc M b) = _
  unfold execAddSubImm
  simp only [CpuState.readReg, rr n hn, as_subs, Bool.false_eq_true, if_false]
  rfl

theorem ex_subsImm (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (St S R V P pc M b)
      = St S (fun b => (R b).write d ((R b).read n - imm.zeroExtend 64)) V
          (fun b => cmpPS ((R b).read n) (imm.zeroExtend 64)) (pc + 4#64) M b := by
  show execAddSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false (St S R V P pc M b) = _
  unfold execAddSubImm
  simp only [CpuState.readReg, rr n hn, as_subs, Bool.false_eq_true, if_false,
    CpuState.writeReg, wr d _ hd]
  rfl

theorem ex_subImm (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (St S R V P pc M b)
      = St S (fun b => (R b).write d ((R b).read n - imm.zeroExtend 64)) V P (pc + 4#64) M b := by
  show execAddSubImm .W64 .SUB (.gpr d) (.gpr n) imm false (St S R V P pc M b) = _
  unfold execAddSubImm
  simp only [CpuState.readReg, rr n hn, as_sub, Bool.false_eq_true, if_false,
    CpuState.writeReg, wr d _ hd]
  rfl

theorem ex_addImm (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (St S R V P pc M b)
      = St S (fun b => (R b).write d ((R b).read n + imm.zeroExtend 64)) V P (pc + 4#64) M b := by
  show execAddSubImm .W64 .ADD (.gpr d) (.gpr n) imm false (St S R V P pc M b) = _
  unfold execAddSubImm
  simp only [CpuState.readReg, rr n hn, as_add, Bool.false_eq_true, if_false,
    CpuState.writeReg, wr d _ hd]
  rfl

theorem ex_addReg (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) (St S R V P pc M b)
      = St S (fun b => (R b).write d ((R b).read n + (R b).read m)) V P (pc + 4#64) M b := by
  show execAddSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0 (St S R V P pc M b) = _
  unfold execAddSubShift
  simp only [CpuState.readReg, rr n hn, rr m hm, shift_zero, as_add,
    CpuState.writeReg, wr d _ hd]
  rfl

theorem ex_subReg (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) (St S R V P pc M b)
      = St S (fun b => (R b).write d ((R b).read n - (R b).read m)) V P (pc + 4#64) M b := by
  show execAddSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0 (St S R V P pc M b) = _
  unfold execAddSubShift
  simp only [CpuState.readReg, rr n hn, rr m hm, shift_zero, as_sub,
    CpuState.writeReg, wr d _ hd]
  rfl

theorem ex_andImm (d n : BitVec 5) (mask : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (St S R V P pc M b)
      = St S (fun b => (R b).write d ((R b).read n &&& mask)) V P (pc + 4#64) M b := by
  show execLogicalImm .W64 .AND (.gpr d) (.gpr n) mask (St S R V P pc M b) = _
  have e : ∀ x ps, evalLogical .W64 .AND x mask ps = (x &&& mask, none) := fun _ _ => rfl
  unfold execLogicalImm
  simp only [CpuState.readReg, rr n hn, e, CpuState.writeReg, wr d _ hd]
  rfl

theorem ex_andImm32 (d n : BitVec 5) (mask : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (h0 : (R b).read n = 0#64) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (St S R V P pc M b)
      = St S (fun b => (R b).write d 0#64) V P (pc + 4#64) M b := by
  show execLogicalImm .W32 .AND (.gpr d) (.gpr n) mask (St S R V P pc M b) = _
  have e : ∀ ps, evalLogical .W32 .AND ((BitVec.setWidth 32 0#64).zeroExtend 64) mask ps
      = (0#64, none) := by
    intro ps
    have a : (BitVec.setWidth 32 0#64).zeroExtend 64 = 0#64 := rfl
    rw [a]
    simp [evalLogical]
  unfold execLogicalImm
  simp only [CpuState.readReg, CpuState.readReg32, rr n hn, h0, BitVec.truncate_eq_setWidth] at e ⊢
  rw [e]
  have z : (BitVec.setWidth 32 0#64).setWidth 64 = 0#64 := rfl
  simp only [CpuState.writeReg, BitVec.truncate_eq_setWidth, z, wr d _ hd]
  rfl

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) (St S R V P pc M b)
      = St S R V P (if ConditionHolds c (P b) then pc + off else pc + 4#64) M b := by
  show (if ConditionHolds c (P b) = true then (St S R V P pc M b).setPC (pc + off)
    else (St S R V P pc M b).advancePC) = _
  split <;> rfl

theorem ex_ret (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.ret (.gpr n)) (St S R V P pc M b) = St S R V P ((R b).read n) M b := by
  show (St S R V P pc M b).setPC ((St S R V P pc M b).readReg64 (.gpr n)) = _
  rw [rr n hn]; rfl

theorem ex_tbz (nz : Bool) (n : BitVec 5) (j : Nat) (off : BitVec 64) (hn : (n == 31#5) = false) :
    execInstPure (.tbz .W32 nz (.gpr n) j off) (St S R V P pc M b)
      = St S R V P (if ((R b).read n).getLsbD j == nz then pc + off else pc + 4#64) M b := by
  show (if (((St S R V P pc M b).readReg64 (.gpr n)).getLsbD j == nz) = true
    then (St S R V P pc M b).setPC (pc + off) else (St S R V P pc M b).advancePC) = _
  rw [rr n hn]
  split <;> rfl

theorem ex_nop : execInstPure .nop (St S R V P pc M b) = St S R V P (pc + 4#64) M b := rfl

/-! ## The stores -/

theorem canW {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) : m.canWrite a n = true :=
  canWrite_rw h

theorem ex_strQ (addr : AddrMode) (ea : BitVec 64)
    (hal : checkAddrSPAligned (St S R V P pc M b) addr = true)
    (hea : evalAddrMode (St S R V P pc M b) addr = (ea, none))
    (hv : (V b).read 0#5 = 0#128) (hw : RwN (M b) ea 16) :
    execInstPure (.strSimd .Q128 0#5 addr) (St S R V P pc M b)
      = St S R V P (pc + 4#64) (fun b => (M b).write128 ea 0#128) b := by
  have hm : (St S R V P pc M b).mem = M b := rfl
  have hv' : (St S R V P pc M b).readVReg128 0#5 = 0#128 := hv
  simp only [execInstPure, hal, hea, hm, hv', SimdMemSize.bytes, canW hw, Bool.not_true,
    Bool.false_eq_true, if_false, Mem.writeSimdSized]
  rfl

theorem eff_strQ (s s' : State) (addr : AddrMode) (ea : BitVec 64) (hdit : s.dit = true)
    (hal : checkAddrSPAligned s addr = true) (hea : (evalAddrMode s addr).1 = ea)
    (hw : s.mem.canWrite ea 16 = true) :
    instEffects s s' (.strSimd .Q128 0#5 addr) = [.memWrite ea 16] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hw, SimdMemSize.bytes, Bool.not_true, Bool.false_eq_true, if_false]

theorem ex_stpQ (addr : AddrMode) (ea : BitVec 64)
    (hal : checkAddrSPAligned (St S R V P pc M b) addr = true)
    (hea : evalAddrMode (St S R V P pc M b) addr = (ea, none))
    (hv : (V b).read 0#5 = 0#128) (hw1 : RwN (M b) ea 16) (hw2 : RwN (M b) (ea + 16#64) 16) :
    execInstPure (.stpSimd .Q128 0#5 0#5 addr) (St S R V P pc M b)
      = St S R V P (pc + 4#64) (fun b => ((M b).write128 ea 0#128).write128 (ea + 16#64) 0#128) b := by
  have hm : (St S R V P pc M b).mem = M b := rfl
  have hv' : (St S R V P pc M b).readVReg128 0#5 = 0#128 := hv
  simp only [execInstPure, hal, hea, hm, hv', SimdMemSize.bytes, canW hw1, canW hw2, Bool.not_true,
    Bool.and_self, Bool.false_eq_true, if_false, Mem.writeSimdSized]
  rfl

theorem eff_stpQ (s s' : State) (addr : AddrMode) (ea : BitVec 64) (hdit : s.dit = true)
    (hal : checkAddrSPAligned s addr = true) (hea : (evalAddrMode s addr).1 = ea)
    (hw1 : s.mem.canWrite ea 16 = true) (hw2 : s.mem.canWrite (ea + 16#64) 16 = true) :
    instEffects s s' (.stpSimd .Q128 0#5 0#5 addr)
      = [.memWrite ea 16, .memWrite (ea + 16#64) 16] := by
  have e : BitVec.ofNat 64 SimdMemSize.Q128.bytes = 16#64 := rfl
  have e' : SimdMemSize.Q128.bytes = 16 := rfl
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    e, e', hw1, hw2, Bool.not_true, Bool.and_self, Bool.false_eq_true, if_false]

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}
variable {p : BitVec 64} {N o' : Nat} {C D : Nat → Prop} {M0 : Bool → Memory}

/-- `str q0, [x, #off]`. -/
theorem stQ (pcv : BitVec 64) (o : Nat) (addr : AddrMode) (o' : Nat)
    (hdec : decode (word o) = some (.strSimd .Q128 0#5 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hc0 : ∀ b, Code (M0 b)) (h0 : ∀ b, RwN (M0 b) p N) (hz : ∀ b, Zr p N C (M0 b) (M b))
    (hk : o' + 16 ≤ N) (hN : p.toNat + N < 2 ^ 64)
    (hD : ∀ j, j < N → D j → C j ∨ (o' ≤ j ∧ j < o' + 16))
    (hv : ∀ b, (V b).read 0#5 = 0#128)
    (hal : ∀ b, checkAddrSPAligned (St S R V P pcv M b) addr = true)
    (hea : ∀ b, evalAddrMode (St S R V P pcv M b) addr = (p + BitVec.ofNat 64 o', none))
    (h : ∀ M' : Bool → Memory, (∀ b, Zr p N D (M0 b) (M' b)) →
      Reach k s₀ (St S R V P (pcv + 4#64) M') Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ (St S R V P pcv M) Q := by
  have hw : ∀ b, Zr p N C (M0 b) (M b) → RwN (M b) (p + BitVec.ofNat 64 o') 16 :=
    fun b z => z.rwN (h0 b) o' 16 hk
  refine stZ pcv o _ [.memWrite (p + BitVec.ofNat 64 o') 16] R
    (fun m => m.write128 (p + BitVec.ofNat 64 o') 0#128) p N o' 16 (C := C) (D := D) (M0 := M0)
    hdec ha ho h4 (by simp) hg hra hc0 h0 hz hk hN (fun m hm => zeroW_w128 hm) hD
    (fun b z => ex_strQ addr _ (hal b) (hea b) (hv b) (hw b z))
    (fun b z => eff_strQ _ _ addr _ (hg b).2.2 (hal b) (by rw [hea b]) (canW (hw b z)))
    (clean_write _ _) h hm

/-- `stp q0, q0, [x, #off]`. -/
theorem stPairQ (pcv : BitVec 64) (o : Nat) (addr : AddrMode) (o' : Nat)
    (hdec : decode (word o) = some (.stpSimd .Q128 0#5 0#5 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hc0 : ∀ b, Code (M0 b)) (h0 : ∀ b, RwN (M0 b) p N) (hz : ∀ b, Zr p N C (M0 b) (M b))
    (hk : o' + 32 ≤ N) (hN : p.toNat + N < 2 ^ 64)
    (hD : ∀ j, j < N → D j → C j ∨ (o' ≤ j ∧ j < o' + 32))
    (hv : ∀ b, (V b).read 0#5 = 0#128)
    (hal : ∀ b, checkAddrSPAligned (St S R V P pcv M b) addr = true)
    (hea : ∀ b, evalAddrMode (St S R V P pcv M b) addr = (p + BitVec.ofNat 64 o', none))
    (h : ∀ M' : Bool → Memory, (∀ b, Zr p N D (M0 b) (M' b)) →
      Reach k s₀ (St S R V P (pcv + 4#64) M') Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ (St S R V P pcv M) Q := by
  have e : p + BitVec.ofNat 64 o' + 16#64 = p + BitVec.ofNat 64 (o' + 16) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hw : ∀ b, Zr p N C (M0 b) (M b) → RwN (M b) (p + BitVec.ofNat 64 o') 32 :=
    fun b z => z.rwN (h0 b) o' 32 hk
  have hw1 : ∀ b, Zr p N C (M0 b) (M b) → RwN (M b) (p + BitVec.ofNat 64 o') 16 :=
    fun b z i hi => hw b z i (by omega)
  have hw2 : ∀ b, Zr p N C (M0 b) (M b) → RwN (M b) (p + BitVec.ofNat 64 o' + 16#64) 16 :=
    fun b z => rwN_off (hw b z) 16 16 (by omega)
  refine stZ pcv o _ [.memWrite (p + BitVec.ofNat 64 o') 16,
      .memWrite (p + BitVec.ofNat 64 o' + 16#64) 16] R
    (fun m => (m.write128 (p + BitVec.ofNat 64 o') 0#128).write128
      (p + BitVec.ofNat 64 o' + 16#64) 0#128) p N o' 32 (C := C) (D := D) (M0 := M0)
    hdec ha ho h4 (by simp) hg hra hc0 h0 hz hk hN (fun m hm => zeroW_pair hm) hD
    (fun b z => ex_stpQ addr _ (hal b) (hea b) (hv b) (hw1 b z) (hw2 b z))
    (fun b z => eff_stpQ _ _ addr _ (hg b).2.2 (hal b) (by rw [hea b]) (canW (hw1 b z))
      (canW (hw2 b z)))
    (clean_write2 _ _ _ _) h hm

/-- `str x1, [x, #off]` with `x1 = 0`. -/
theorem stX (pcv : BitVec 64) (o : Nat) (addr : AddrMode) (o' : Nat)
    (hdec : decode (word o) = some (.str .X64 (.gpr 1#5) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hc0 : ∀ b, Code (M0 b)) (h0 : ∀ b, RwN (M0 b) p N) (hz : ∀ b, Zr p N C (M0 b) (M b))
    (hk : o' + 8 ≤ N) (hN : p.toNat + N < 2 ^ 64)
    (hD : ∀ j, j < N → D j → C j ∨ (o' ≤ j ∧ j < o' + 8))
    (h1 : ∀ b, (R b).read 1#5 = 0#64)
    (hal : ∀ b, checkAddrSPAligned (St S R V P pcv M b) addr = true)
    (hea : ∀ b, evalAddrMode (St S R V P pcv M b) addr = (p + BitVec.ofNat 64 o', none))
    (h : ∀ M' : Bool → Memory, (∀ b, Zr p N D (M0 b) (M' b)) →
      Reach k s₀ (St S R V P (pcv + 4#64) M') Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ (St S R V P pcv M) Q := by
  have hw : ∀ b, Zr p N C (M0 b) (M b) → RwN (M b) (p + BitVec.ofNat 64 o') 8 :=
    fun b z => z.rwN (h0 b) o' 8 hk
  refine stZ pcv o _ [.memWrite (p + BitVec.ofNat 64 o') 8] R
    (fun m => m.write64 (p + BitVec.ofNat 64 o') 0#64) p N o' 8 (C := C) (D := D) (M0 := M0)
    hdec ha ho h4 (by simp) hg hra hc0 h0 hz hk hN (fun m hm => zeroW_w64 hm) hD
    (fun b z => ?_) (fun b z => ?_) (clean_write _ _) h hm
  · have hm : (St S R V P pcv M b).mem = M b := rfl
    have hv : (St S R V P pcv M b).readReg64 (.gpr 1#5) = 0#64 := h1 b
    simp only [execInstPure, execStr, hal b, hea b, hm, hv, MemWidth.bytes, canW (hw b z),
      Bool.not_true, Bool.false_eq_true, if_false, Mem.writeSized]
    rfl
  · have hm : (St S R V P pcv M b).mem = M b := rfl
    have hd : (St S R V P pcv M b).dit = true := (hg b).2.2
    simp only [instEffects, hd, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal b,
      hea b, hm, MemWidth.bytes, canW (hw b z), Bool.not_true, Bool.false_eq_true, if_false]

/-- `dc zva, x3` at a 64-aligned address. -/
theorem stZva (pcv : BitVec 64) (o : Nat) (o' : Nat)
    (hdec : decode (word o) = some (.dcZva (.gpr 3#5)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hc0 : ∀ b, Code (M0 b)) (h0 : ∀ b, RwN (M0 b) p N) (hz : ∀ b, Zr p N C (M0 b) (M b))
    (hk : o' + 64 ≤ N) (hN : p.toNat + N < 2 ^ 64)
    (hD : ∀ j, j < N → D j → C j ∨ (o' ≤ j ∧ j < o' + 64))
    (h3 : ∀ b, (R b).read 3#5 = p + BitVec.ofNat 64 o')
    (hal : (p + BitVec.ofNat 64 o') &&& ~~~63#64 = p + BitVec.ofNat 64 o')
    (h : ∀ M' : Bool → Memory, (∀ b, Zr p N D (M0 b) (M' b)) →
      Reach k s₀ (St S R V P (pcv + 4#64) M') Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ (St S R V P pcv M) Q := by
  have hw : ∀ b, Zr p N C (M0 b) (M b) → RwN (M b) (p + BitVec.ofNat 64 o') 64 :=
    fun b z => z.rwN (h0 b) o' 64 hk
  have hr : ∀ b, (St S R V P pcv M b).readReg64 (.gpr 3#5) = p + BitVec.ofNat 64 o' := h3
  refine stZ pcv o _ [.memWrite (p + BitVec.ofNat 64 o') 64, .nonDit [p + BitVec.ofNat 64 o']] R
    (fun m => simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 (p + BitVec.ofNat 64 o') m) p N o' 64
    (C := C) (D := D) (M0 := M0)
    hdec ha ho h4 (by simp) hg hra hc0 h0 hz hk hN (fun m hm => zeroW_zva hm) hD
    (fun b z => ?_) (fun b z => ?_) (fun e he => ?_) h hm
  · have hm : (St S R V P pcv M b).mem = M b := rfl
    simp only [execInstPure, hr b, hal, hm, canW (hw b z), Bool.not_true, Bool.false_eq_true,
      if_false]
    rfl
  · have hm : (St S R V P pcv M b).mem = M b := rfl
    simp only [instEffects, isDitCovered, Bool.and_false, Bool.false_eq_true, if_false,
      instEffectsBase, nonDitDataVals, hr b, hal, hm, canW (hw b z), if_true]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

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

theorem back (p : BitVec 64) (N j : Nat) (c : BitVec 64) (hc : c.toNat + j = 2 ^ 64) (hj : j ≤ N) :
    p + BitVec.ofNat 64 N + c = p + BitVec.ofNat 64 (N - j) := by
  have e : BitVec.ofNat 64 N + c = BitVec.ofNat 64 (N - j) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [BitVec.add_assoc, e]

theorem fwd (p : BitVec 64) (r m : Nat) (h : r ≤ m) :
    p - BitVec.ofNat 64 r + BitVec.ofNat 64 m = p + BitVec.ofNat 64 (m - r) := by
  have e : BitVec.ofNat 64 m = BitVec.ofNat 64 (m - r) + BitVec.ofNat 64 r := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [e, BitVec.add_comm (BitVec.ofNat 64 (m - r)), ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem and_hi (x mask : BitVec 64) (j : Nat) (hm : ∀ i, i < 64 → mask.getLsbD i = decide (j ≤ i)) :
    x &&& mask = x - BitVec.ofNat 64 (x.toNat % 2 ^ j) := by
  have e : x &&& mask = (x >>> j) <<< j := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : j ≤ i
    · rw [decide_eq_true h, decide_eq_true hi, decide_eq_false (by omega : ¬ i < j),
        show j + (i - j) = i by omega]
      simp
    · rw [decide_eq_false h, decide_eq_true (by omega : i < j)]
      simp
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have h1 : x.toNat % 2 ^ j ≤ x.toNat := Nat.mod_le _ _
  have h2 : x.toNat >>> j <<< j = x.toNat - x.toNat % 2 ^ j := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have := Nat.div_add_mod x.toNat (2 ^ j)
    rw [Nat.mul_comm] at this
    omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, h2,
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]; exact h1),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x.toNat % 2 ^ j) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem and16 (x : BitVec 64) :
    x &&& 0xfffffffffffffff0#64 = x - BitVec.ofNat 64 (x.toNat % 16) :=
  and_hi x _ 4 (by decide)

theorem and64 (x : BitVec 64) :
    x &&& 0xffffffffffffffc0#64 = x - BitVec.ofNat 64 (x.toNat % 64) :=
  and_hi x _ 6 (by decide)

theorem toNat_sub_ofNat (p : BitVec 64) (r : Nat) (h : r ≤ p.toNat) :
    (p - BitVec.ofNat 64 r).toNat = p.toNat - r := by
  have := p.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]; exact h), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem and64_16 (p : BitVec 64) :
    (p - BitVec.ofNat 64 (p.toNat % 16)) &&& 0xffffffffffffffc0#64
      = p - BitVec.ofNat 64 (p.toNat % 64) := by
  rw [and64, toNat_sub_ofNat p _ (Nat.mod_le _ _)]
  have e : p.toNat % 64 = p.toNat % 16 + (p.toNat - p.toNat % 16) % 64 := by omega
  rw [e, BitVec.ofNat_add]
  exact BitVec.sub_sub _ _ _

theorem aligned64 (p : BitVec 64) (m : Nat) (h : p.toNat % 64 ≤ m) (hm : m % 64 = 0)
    (hb : p.toNat + m < 2 ^ 64) :
    (p + BitVec.ofNat 64 (m - p.toNat % 64)) &&& ~~~63#64
      = p + BitVec.ofNat 64 (m - p.toNat % 64) := by
  have e : (p + BitVec.ofNat 64 (m - p.toNat % 64)).toNat % 64 = 0 := by
    rw [toNat_add_of _ _ (by omega)]
    omega
  rw [show ~~~63#64 = 0xffffffffffffffc0#64 from rfl, and64, e]
  simp

/-! ## Registers -/

/-- Only `x1`–`x5` differ. -/
def Keep (R0 R : Bool → RegFile) : Prop :=
  ∀ b (i : BitVec 5), i ≠ 1#5 → i ≠ 2#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 →
    (R b).read i = (R0 b).read i

theorem Keep.refl (R : Bool → RegFile) : Keep R R := fun _ _ _ _ _ _ _ => rfl

theorem Keep.write {R0 R : Bool → RegFile} (h : Keep R0 R) (d : BitVec 5) (v : Bool → BitVec 64)
    (hd : d = 1#5 ∨ d = 2#5 ∨ d = 3#5 ∨ d = 4#5 ∨ d = 5#5) :
    Keep R0 (fun b => (R b).write d (v b)) := by
  intro b i h1 h2 h3 h4 h5
  rw [rd_write, if_neg, h b i h1 h2 h3 h4 h5]
  rcases hd with e | e | e | e | e <;> subst e <;> assumption

theorem ne_ms {ra pc : BitVec 64} (h : ra.toNat < 0x100d800 ∨ 0x100d904 ≤ ra.toNat)
    (hp : 0x100d800 ≤ pc.toNat ∧ pc.toNat < 0x100d904) : pc ≠ ra := by
  intro e; rw [e] at hp; omega

variable {S : Bool → State} {R : Bool → RegFile} {V : Bool → VRegFile} {P : Bool → PState}
variable {M : Bool → Memory} {b : Bool} {pc : BitVec 64}
variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem eaOff {n : BitVec 5} {off x y : BitVec 64} (hn : (n == 31#5) = false)
    (h : (R b).read n = x) (e : x + off = y) :
    evalAddrMode (St S R V P pc M b) (.Offset (.gpr n) off) = (y, none) := by
  show ((St S R V P pc M b).readReg64 (.gpr n) + off, none) = (y, none)
  rw [rr n hn, h, e]

theorem eaUn {n : BitVec 5} {off x y : BitVec 64} (hn : (n == 31#5) = false)
    (h : (R b).read n = x) (e : x + off = y) :
    evalAddrMode (St S R V P pc M b) (.UnscaledOffset (.gpr n) off) = (y, none) := by
  show ((St S R V P pc M b).readReg64 (.gpr n) + off, none) = (y, none)
  rw [rr n hn, h, e]

/-- `stp q0, q0, [x3, #off]!`. -/
theorem stPairPre (pcv : BitVec 64) (o : Nat) (off ea : BitVec 64) (o' : Nat) (p : BitVec 64)
    (N : Nat) {C D : Nat → Prop} {M0 : Bool → Memory}
    (hdec : decode (word o) = some (.stpSimd .Q128 0#5 0#5 (.PreIndex (.gpr 3#5) off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hc0 : ∀ b, Code (M0 b)) (h0 : ∀ b, RwN (M0 b) p N) (hz : ∀ b, Zr p N C (M0 b) (M b))
    (hk : o' + 32 ≤ N) (hN : p.toNat + N < 2 ^ 64)
    (hD : ∀ j, j < N → D j → C j ∨ (o' ≤ j ∧ j < o' + 32))
    (hv : ∀ b, (V b).read 0#5 = 0#128)
    (hea : ∀ b, (R b).read 3#5 + off = ea) (hee : ea = p + BitVec.ofNat 64 o')
    (h : ∀ M' : Bool → Memory, (∀ b, Zr p N D (M0 b) (M' b)) →
      Reach k s₀ (St S (fun b => (R b).write 3#5 ea) V P (pcv + 4#64) M') Q)
    (hnm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ (St S R V P pcv M) Q := by
  have e : p + BitVec.ofNat 64 o' + 16#64 = p + BitVec.ofNat 64 (o' + 16) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  subst hee
  have hw : ∀ b, Zr p N C (M0 b) (M b) → RwN (M b) (p + BitVec.ofNat 64 o') 32 :=
    fun b z => z.rwN (h0 b) o' 32 hk
  have hw1 : ∀ b, Zr p N C (M0 b) (M b) → RwN (M b) (p + BitVec.ofNat 64 o') 16 :=
    fun b z i hi => hw b z i (by omega)
  have hw2 : ∀ b, Zr p N C (M0 b) (M b) → RwN (M b) (p + BitVec.ofNat 64 o' + 16#64) 16 :=
    fun b z => rwN_off (hw b z) 16 16 (by omega)
  have hae : ∀ b, evalAddrMode (St S R V P pcv M b) (.PreIndex (.gpr 3#5) off)
      = (p + BitVec.ofNat 64 o', some (.gpr 3#5, p + BitVec.ofNat 64 o')) := by
    intro b
    have : (St S R V P pcv M b).readReg64 (.gpr 3#5) + off = p + BitVec.ofNat 64 o' := hea b
    simp only [evalAddrMode, this]
  have hal : ∀ b, checkAddrSPAligned (St S R V P pcv M b) (.PreIndex (.gpr 3#5) off) = true :=
    fun _ => rfl
  refine stZ pcv o _ [.memWrite (p + BitVec.ofNat 64 o') 16,
      .memWrite (p + BitVec.ofNat 64 o' + 16#64) 16]
    (fun b => (R b).write 3#5 (p + BitVec.ofNat 64 o'))
    (fun m => (m.write128 (p + BitVec.ofNat 64 o') 0#128).write128
      (p + BitVec.ofNat 64 o' + 16#64) 0#128) p N o' 32 (C := C) (D := D) (M0 := M0)
    hdec ha ho h4 (by simp) hg hra hc0 h0 hz hk hN (fun m hm => zeroW_pair hm) hD
    (fun b z => ?_)
    (fun b z => eff_stpQ _ _ _ _ (hg b).2.2 (hal b) (by rw [hae b]) (canW (hw1 b z))
      (canW (hw2 b z)))
    (clean_write2 _ _ _ _) h hnm
  have hm : (St S R V P pcv M b).mem = M b := rfl
  have hv' : (St S R V P pcv M b).readVReg128 0#5 = 0#128 := hv b
  simp only [execInstPure, hal b, hae b, hm, hv', SimdMemSize.bytes, canW (hw1 b z),
    canW (hw2 b z), Bool.not_true, Bool.and_self, Bool.false_eq_true, if_false,
    Mem.writeSimdSized]
  rfl

/-! ## The `dc zva` loop -/

theorem zvaLoop (hg : Good S) (p : BitVec 64) (N : Nat) (hN : p.toNat + N ≤ 2 ^ 48)
    (hN1 : 160 ≤ N)
    (hra : ∀ b, ((s₀ b).regs.read 30).toNat < 0x100d800 ∨ 0x100d904 ≤ ((s₀ b).regs.read 30).toNat)
    (R0 : Bool → RegFile) {M0 : Bool → Memory} (hc0 : ∀ b, Code (M0 b))
    (hrw : ∀ b, RwN (M0 b) p N) (hv : ∀ b, (V b).read 0#5 = 0#128)
    (hQ : ∀ (R' : Bool → RegFile) (P' : Bool → PState) (M' : Bool → Memory) (Z : Nat),
      Keep R0 R' → (∀ b, (R' b).read 4#5 = p + BitVec.ofNat 64 N) → N ≤ Z + 64 →
      (∀ b, Zr p N (fun j => j < Z) (M0 b) (M' b)) →
      Reach k s₀ (St S R' V P' 0x100d8d0#64 M') Q) :
    ∀ X i (R : Bool → RegFile) (P : Bool → PState) (M : Bool → Memory),
      X + 64 * i + 128 = N + p.toNat % 64 → 0 < X → Keep R0 R →
      (∀ b, (R b).read 2#5 = BitVec.ofNat 64 X) →
      (∀ b, (R b).read 3#5 = p - BitVec.ofNat 64 (p.toNat % 64) + BitVec.ofNat 64 (64 * i)) →
      (∀ b, (R b).read 4#5 = p + BitVec.ofNat 64 N) →
      (∀ b, Zr p N (fun j => j < 64 * (i + 1) - p.toNat % 64) (M0 b) (M b)) →
      Reach k s₀ (St S R V P 0x100d8c0#64 M) Q := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
    intro i R P M hX hX0 hK h2 h3 h4 hz
    have hne : ∀ (pc : BitVec 64), 0x100d800 ≤ pc.toNat ∧ pc.toNat < 0x100d904 →
        ∀ b, pc ≠ (s₀ b).regs.read 30 := fun pc hp b => ne_ms (hra b) hp
    have hN' : p.toNat + N < 2 ^ 64 := by omega
    have hr : p.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
    have hz' : ∀ b, Code (M b) := fun b => (hz b).code (hrw b) (hc0 b)
    -- add x3, x3, #0x40
    refine stA 0x100d8c0#64 51392 _ 0x100d8c4#64
      (fun b => (R b).write 3#5 (p + BitVec.ofNat 64 (64 * (i + 1) - p.toNat % 64))) V P
      (show decode (word 51392) = some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x040#12 false)
        from rfl) rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hz'
      (hne _ (by decide)) (fun b => ?_) ?_
    · rw [ex_addImm 3#5 3#5 _ rfl rfl]
      have e : (R b).read 3#5 + (0x040#12).zeroExtend 64
          = p + BitVec.ofNat 64 (64 * (i + 1) - p.toNat % 64) := by
        rw [h3 b, show (0x040#12).zeroExtend 64 = BitVec.ofNat 64 64 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add, show 64 * i + 64 = 64 * (i + 1) by omega,
          fwd p _ _ (by omega)]
      simp only [St, e]
      rfl
    -- dc zva, x3
    refine stZva 0x100d8c4#64 51396 (64 * (i + 1) - p.toNat % 64) (p := p) (N := N)
      (C := fun j => j < 64 * (i + 1) - p.toNat % 64)
      (D := fun j => j < 64 * (i + 2) - p.toNat % 64) (M0 := M0) rfl rfl (by decide) (by decide)
      hg (hne _ (by decide)) hc0 hrw hz (by omega) hN' (fun j _ hj => by omega)
      (fun b => by rw [rd_write, if_pos rfl]) (aligned64 p _ (by omega) (by omega) (by omega)) ?_
    intro M1 hz1
    have hz1' : ∀ b, Code (M1 b) := fun b => (hz1 b).code (hrw b) (hc0 b)
    dsimp only [BitVec.reduceAdd]
    -- subs x2, x2, #0x40
    obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (R b).write 3#5
        (p + BitVec.ofNat 64 (64 * (i + 1) - p.toNat % 64)) := ⟨_, rfl⟩
    rw [← hR1]
    have h12 : ∀ b, (R1 b).read 2#5 = BitVec.ofNat 64 X := fun b => by
      rw [hR1]; simp only [rd_write]; rw [if_neg (by decide)]; exact h2 b
    refine stA 0x100d8c8#64 51400 _ 0x100d8cc#64
      (fun b => (R1 b).write 2#5 (BitVec.ofNat 64 X - 64#64)) V
      (fun _ => cmpPS (BitVec.ofNat 64 X) 64#64)
      (show decode (word 51400) = some (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 0x040#12 false)
        from rfl) rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hz1'
      (hne _ (by decide)) (fun b => ?_) ?_
    · rw [ex_subsImm 2#5 2#5 _ rfl rfl]
      simp only [St, h12 b]
      rfl
    have hK2 : Keep R0 (fun b => (R1 b).write 2#5 (BitVec.ofNat 64 X - 64#64)) := by
      rw [hR1]
      exact (hK.write 3#5 _ (by simp)).write 2#5 _ (by simp)
    have h23 : ∀ b, ((R1 b).write 2#5 (BitVec.ofNat 64 X - 64#64)).read 3#5
        = p - BitVec.ofNat 64 (p.toNat % 64) + BitVec.ofNat 64 (64 * (i + 1)) := fun b => by
      rw [rd_write, if_neg (by decide), hR1]
      simp only [rd_write, if_true]
      rw [fwd p _ _ (by omega)]
    have h24 : ∀ b, ((R1 b).write 2#5 (BitVec.ofNat 64 X - 64#64)).read 4#5
        = p + BitVec.ofNat 64 N := fun b => by
      rw [rd_write, if_neg (by decide), hR1]
      simp only [rd_write]
      rw [if_neg (by decide)]; exact h4 b
    have hXlt : X < 2 ^ 64 := by omega
    have hcond : ConditionHolds .HI (cmpPS (BitVec.ofNat 64 X) 64#64) = decide (64 < X) := by
      rw [hi_cmp, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hXlt]
    -- b.hi
    refine stA 0x100d8cc#64 51404 _ (if 64 < X then 0x100d8c0#64 else 0x100d8d0#64)
      (fun b => (R1 b).write 2#5 (BitVec.ofNat 64 X - 64#64)) V
      (fun _ => cmpPS (BitVec.ofNat 64 X) 64#64)
      (show decode (word 51404) = some (.bCond .HI 0xfffffffffffffff4#64) from rfl) rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hz1'
      (hne _ (by decide)) (fun b => ?_) ?_
    · rw [ex_bcond, hcond]
      by_cases c : 64 < X
      · rw [decide_eq_true c, if_pos rfl, if_pos c]; rfl
      · rw [decide_eq_false c, if_neg (by decide), if_neg c]; rfl
    by_cases c : 64 < X
    · rw [if_pos c]
      have e : BitVec.ofNat 64 X - 64#64 = BitVec.ofNat 64 (X - 64) :=
        (BitVec.ofNat_sub_ofNat_of_le X 64 (by decide) (by omega))
      refine ih (X - 64) (by omega) (i + 1) _ _ M1 (by omega) (by omega) hK2
        (fun b => by rw [rd_write, if_pos rfl, e]) h23 h24 hz1
    · rw [if_neg c]
      exact hQ _ _ M1 (64 * (i + 2) - p.toNat % 64) hK2 h24 (by omega) hz1

/-! ## The `stp` loop -/

theorem stpLoop (hg : Good S) (p : BitVec 64) (N : Nat) (hN : p.toNat + N ≤ 2 ^ 48)
    (hN1 : 96 < N)
    (hra : ∀ b, ((s₀ b).regs.read 30).toNat < 0x100d800 ∨ 0x100d904 ≤ ((s₀ b).regs.read 30).toNat)
    (R0 : Bool → RegFile) {M0 : Bool → Memory} (hc0 : ∀ b, Code (M0 b))
    (hrw : ∀ b, RwN (M0 b) p N) (hv : ∀ b, (V b).read 0#5 = 0#128)
    (hQ : ∀ (R' : Bool → RegFile) (P' : Bool → PState) (M' : Bool → Memory) (Z : Nat),
      Keep R0 R' → (∀ b, (R' b).read 4#5 = p + BitVec.ofNat 64 N) → N ≤ Z + 64 →
      (∀ b, Zr p N (fun j => j < Z) (M0 b) (M' b)) →
      Reach k s₀ (St S R' V P' 0x100d8f8#64 M') Q) :
    ∀ X i (R : Bool → RegFile) (P : Bool → PState) (M : Bool → Memory),
      X + 64 * i + 80 = N + p.toNat % 16 → 0 < X → Keep R0 R →
      (∀ b, (R b).read 2#5 = BitVec.ofNat 64 X) →
      (∀ b, (R b).read 3#5
        = p - BitVec.ofNat 64 (p.toNat % 16 + 16) + BitVec.ofNat 64 (64 * i)) →
      (∀ b, (R b).read 4#5 = p + BitVec.ofNat 64 N) →
      (∀ b, Zr p N (fun j => j < 64 * i + 16 - p.toNat % 16) (M0 b) (M b)) →
      Reach k s₀ (St S R V P 0x100d8e8#64 M) Q := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
    intro i R P M hX hX0 hK h2 h3 h4 hz
    have hne : ∀ (pc : BitVec 64), 0x100d800 ≤ pc.toNat ∧ pc.toNat < 0x100d904 →
        ∀ b, pc ≠ (s₀ b).regs.read 30 := fun pc hp b => ne_ms (hra b) hp
    have hN' : p.toNat + N < 2 ^ 64 := by omega
    have hr : p.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
    have x3off : ∀ c : Nat, p.toNat % 16 + 16 ≤ 64 * i + c →
        p - BitVec.ofNat 64 (p.toNat % 16 + 16) + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 c
          = p + BitVec.ofNat 64 (64 * i + c - (p.toNat % 16 + 16)) := by
      intro c hc
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, fwd p _ _ hc]
    -- stp q0, q0, [x3, #0x20]
    refine stPairQ 0x100d8e8#64 51432 (.Offset (.gpr 3#5) 0x20#64)
      (64 * i + 16 - p.toNat % 16) (p := p) (N := N)
      (C := fun j => j < 64 * i + 16 - p.toNat % 16)
      (D := fun j => j < 64 * i + 48 - p.toNat % 16) (M0 := M0) rfl rfl (by decide) (by decide)
      hg (hne _ (by decide)) hc0 hrw hz (by omega) hN' (fun j _ hj => by omega) hv
      (fun _ => rfl) (fun b => eaOff rfl (h3 b) (by
        rw [show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, x3off 32 (by omega)]
        congr 2; omega)) ?_
    intro M1 hz1
    dsimp only [BitVec.reduceAdd]
    -- stp q0, q0, [x3, #0x40]!
    refine stPairPre 0x100d8ec#64 51436 0x40#64
      (p - BitVec.ofNat 64 (p.toNat % 16 + 16) + BitVec.ofNat 64 (64 * (i + 1)))
      (64 * i + 48 - p.toNat % 16) p N
      (C := fun j => j < 64 * i + 48 - p.toNat % 16)
      (D := fun j => j < 64 * (i + 1) + 16 - p.toNat % 16) (M0 := M0) rfl rfl (by decide)
      (by decide) hg (hne _ (by decide)) hc0 hrw hz1 (by omega) hN' (fun j _ hj => by omega) hv
      (fun b => by
        rw [h3 b, show (0x40#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add, show 64 * i + 64 = 64 * (i + 1) by omega])
      (by rw [fwd p _ _ (by omega)]; congr 2; omega) ?_
    intro M2 hz2
    have hz2' : ∀ b, Code (M2 b) := fun b => (hz2 b).code (hrw b) (hc0 b)
    dsimp only [BitVec.reduceAdd]
    obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (R b).write 3#5
        (p - BitVec.ofNat 64 (p.toNat % 16 + 16) + BitVec.ofNat 64 (64 * (i + 1))) := ⟨_, rfl⟩
    rw [← hR1]
    have h12 : ∀ b, (R1 b).read 2#5 = BitVec.ofNat 64 X := fun b => by
      rw [hR1]; simp only [rd_write]; rw [if_neg (by decide)]; exact h2 b
    -- subs x2, x2, #0x40
    refine stA 0x100d8f0#64 51440 _ 0x100d8f4#64
      (fun b => (R1 b).write 2#5 (BitVec.ofNat 64 X - 64#64)) V
      (fun _ => cmpPS (BitVec.ofNat 64 X) 64#64)
      (show decode (word 51440) = some (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 0x040#12 false)
        from rfl) rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hz2'
      (hne _ (by decide)) (fun b => ?_) ?_
    · rw [ex_subsImm 2#5 2#5 _ rfl rfl]
      simp only [St, h12 b]
      rfl
    have hK2 : Keep R0 (fun b => (R1 b).write 2#5 (BitVec.ofNat 64 X - 64#64)) := by
      rw [hR1]
      exact (hK.write 3#5 _ (by simp)).write 2#5 _ (by simp)
    have h23 : ∀ b, ((R1 b).write 2#5 (BitVec.ofNat 64 X - 64#64)).read 3#5
        = p - BitVec.ofNat 64 (p.toNat % 16 + 16) + BitVec.ofNat 64 (64 * (i + 1)) := fun b => by
      rw [rd_write, if_neg (by decide), hR1]
      simp only [rd_write, if_true]
    have h24 : ∀ b, ((R1 b).write 2#5 (BitVec.ofNat 64 X - 64#64)).read 4#5
        = p + BitVec.ofNat 64 N := fun b => by
      rw [rd_write, if_neg (by decide), hR1]
      simp only [rd_write]
      rw [if_neg (by decide)]; exact h4 b
    have hXlt : X < 2 ^ 64 := by omega
    have hcond : ConditionHolds .HI (cmpPS (BitVec.ofNat 64 X) 64#64) = decide (64 < X) := by
      rw [hi_cmp, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hXlt]
    refine stA 0x100d8f4#64 51444 _ (if 64 < X then 0x100d8e8#64 else 0x100d8f8#64)
      (fun b => (R1 b).write 2#5 (BitVec.ofNat 64 X - 64#64)) V
      (fun _ => cmpPS (BitVec.ofNat 64 X) 64#64)
      (show decode (word 51444) = some (.bCond .HI 0xfffffffffffffff4#64) from rfl) rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hz2'
      (hne _ (by decide)) (fun b => ?_) ?_
    · rw [ex_bcond, hcond]
      by_cases c : 64 < X
      · rw [decide_eq_true c, if_pos rfl, if_pos c]; rfl
      · rw [decide_eq_false c, if_neg (by decide), if_neg c]; rfl
    by_cases c : 64 < X
    · rw [if_pos c]
      have e : BitVec.ofNat 64 X - 64#64 = BitVec.ofNat 64 (X - 64) :=
        (BitVec.ofNat_sub_ofNat_of_le X 64 (by decide) (by omega))
      refine ih (X - 64) (by omega) (i + 1) _ _ M2 (by omega) (by omega) hK2
        (fun b => by rw [rd_write, if_pos rfl, e]) h23 h24 hz2
    · rw [if_neg c]
      exact hQ _ _ M2 (64 * (i + 1) + 16 - p.toNat % 16) hK2 h24 (by omega) hz2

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

theorem lanes_zero : mapSimdLanes true 8 0#128 (fun _ => 0#128) = 0#128 := by decide +kernel

/-- `dup v0.16b, w1` with `w1 = 0`. -/
theorem ex_dup0 (h : (R b).read 1#5 = 0#64) :
    execInstPure (.simdInsDup true false 0x01#5 0x1#4 0x01#5 0x00#5) (St S R V P pc M b)
      = St S R (fun b => (V b).write 0#5 0#128) P (pc + 4#64) M b := by
  have e : (St S R V P pc M b).readReg64 (Reg.fromZRBits 0x01#5) = 0#64 := by
    show (St S R V P pc M b).readReg64 (.gpr 1#5) = 0#64
    rw [rr 1#5 rfl, h]
  have z : (BitVec.zeroExtend 128 (0#64)) &&& ((1#128 <<< 8) - 1#128) = 0#128 := by decide
  show ((St S R V P pc M b).writeVReg128 0x00#5 (mapSimdLanes true 8 0#128 (fun _ =>
    (((St S R V P pc M b).readReg64 (Reg.fromZRBits 0x01#5)).zeroExtend 128)
      &&& ((1#128 <<< 8) - 1#128)))).advancePC = _
  rw [e, z, lanes_zero]
  rfl

theorem lane0 : (getSimdLane 0#128 64 0).truncate 64 = 0#64 := by decide

/-- `mov x1, v0.d[0]` with `v0 = 0`. -/
theorem ex_umov0 (h : (V b).read 0#5 = 0#128) :
    execInstPure (.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x01#5) (St S R V P pc M b)
      = St S (fun b => (R b).write 1#5 0#64) V P (pc + 4#64) M b := by
  have e : (St S R V P pc M b).readVReg128 0x00#5 = 0#128 := h
  show ((St S R V P pc M b).writeReg .W64 (.gpr 1#5)
    ((getSimdLane ((St S R V P pc M b).readVReg128 0x00#5) 64 0).truncate 64)).advancePC = _
  rw [e, lane0]
  simp only [CpuState.writeReg, wr 1#5 _ rfl]
  rfl

/-- The flags after `ccmp w1, #0, #0, hs` with `w1 = 0`. -/
def ccPS (p : PState) : PState :=
  if ConditionHolds .CS p then (AddWithCarry32 0#32 (~~~0#32) true).2 else PState.ofBits4 0#4

theorem ex_ccmp0 (h : (R b).read 1#5 = 0#64) :
    execInstPure (.condCompareImm .W32 true (.gpr 1#5) 0x00#5 0x0#4 .CS) (St S R V P pc M b)
      = St S R V (fun b => ccPS (P b)) (pc + 4#64) M b := by
  have e : (St S R V P pc M b).readReg .W32 (.gpr 1#5) = 0#64 := by
    show (BitVec.truncate 32 ((St S R V P pc M b).readReg64 (.gpr 1#5))).zeroExtend 64 = 0#64
    rw [rr 1#5 rfl, h]; rfl
  have a : evalAddSub .W32 .SUBS 0#64 ((0x00#5 : BitVec 5).zeroExtend 64) none
      = ((AddWithCarry32 0#32 (~~~0#32) true).1.zeroExtend 64,
          some (AddWithCarry32 0#32 (~~~0#32) true).2) := rfl
  show execCondCompare .W32 true true (.gpr 1#5) ((0x00#5 : BitVec 5).zeroExtend 64) .xzr 0x0#4 .CS
    (St S R V P pc M b) = _
  unfold execCondCompare
  show _ = St S R V (fun _ => ccPS (P b)) (pc + 4#64) M b
  have hp : (St S R V P pc M b).pstate = P b := rfl
  simp only [hp, e, a, if_true]
  unfold ccPS
  by_cases c : ConditionHolds .CS (P b) = true
  · simp only [if_pos c]; rfl
  · simp only [if_neg c]; rfl

theorem ccPS_ne (x y : BitVec 64) :
    ConditionHolds .NE (ccPS (cmpPS x y)) = !decide (y.toNat ≤ x.toNat) := by
  unfold ccPS
  rw [cs_cmp]
  by_cases h : y.toNat ≤ x.toNat
  · rw [decide_eq_true h, if_pos rfl]; rfl
  · rw [decide_eq_false h, if_neg (by decide)]; rfl

/-- `mrs x5, DCZID_EL0`. -/
theorem stMrs (pcv : BitVec 64) (o : Nat) (hdec : decode (word o) = some (.sysReg true 0x5807#15 (.gpr 5#5)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hc : ∀ b, Code (M b)) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h : Reach k s₀ (St S (fun b => (R b).write 5#5 4#64) V P (pcv + 4#64) M) Q)
    (hnm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ (St S R V P pcv M) Q := by
  have hx : ∀ b, execInstPure (.sysReg true 0x5807#15 (.gpr 5#5)) (St S R V P pcv M b)
      = St S (fun b => (R b).write 5#5 4#64) V P (pcv + 4#64) M b := by
    intro b
    show ((St S R V P pcv M b).writeReg64 (.gpr 5#5) 4#64).advancePC = _
    rw [wr 5#5 _ rfl]; rfl
  refine step pcv o _ [.nonDit [4#64]] (fun b _ => St S (fun b => (R b).write 5#5 4#64) V P
    (pcv + 4#64) M b) hdec ha ho h4 (by simp) (goodSt hg _ hc) (fun _ => rfl) hra hx (fun b => ?_)
    (clean_nonDit _) h hnm
  have e : (St S (fun b => (R b).write 5#5 4#64) V P (pcv + 4#64) M b).readReg64 (.gpr 5#5)
      = 4#64 := by
    rw [rr 5#5 rfl]
    show ((R b).write 5#5 4#64).read 5#5 = 4#64
    rw [rd_write, if_pos rfl]
  simp only [instEffects, isDitCovered, Bool.and_false, Bool.false_eq_true, if_false,
    instEffectsBase, nonDitDataVals, if_true, e]
  rfl

theorem memset_exec (hg : Good S) (p : BitVec 64) (N : Nat) (h8 : 8 ≤ N)
    (hN : p.toNat + N ≤ 2 ^ 48)
    (hra : ∀ b, ((s₀ b).regs.read 30).toNat < 0x100d800 ∨ 0x100d904 ≤ ((s₀ b).regs.read 30).toNat)
    (ret : BitVec 64) (R0 : Bool → RegFile) {M0 : Bool → Memory}
    (h0 : ∀ b, (R0 b).read 0#5 = p) (h1 : ∀ b, (R0 b).read 1#5 = 0#64)
    (h2 : ∀ b, (R0 b).read 2#5 = BitVec.ofNat 64 N) (h30 : ∀ b, (R0 b).read 30#5 = ret)
    (hc0 : ∀ b, Code (M0 b)) (hrw : ∀ b, RwN (M0 b) p N)
    (hQ : ∀ (R' : Bool → RegFile) (V' : Bool → VRegFile) (P' : Bool → PState)
      (M' : Bool → Memory), Keep R0 R' → (∀ b i, i ≠ 0#5 → (V' b).read i = (V b).read i) →
      (∀ b, Zr p N (fun _ => True) (M0 b) (M' b)) → Reach k s₀ (St S R' V' P' ret M') Q) :
    Reach k s₀ (St S R0 V P 0x100d800#64 M0) Q := by
  have hne : ∀ (pc : BitVec 64), 0x100d800 ≤ pc.toNat ∧ pc.toNat < 0x100d904 →
      ∀ b, pc ≠ (s₀ b).regs.read 30 := fun pc hp b => ne_ms (hra b) hp
  have hN' : p.toNat + N < 2 ^ 64 := by omega
  have hNlt : N < 2 ^ 64 := by omega
  have hNnat : (BitVec.ofNat 64 N).toNat = N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNlt]
  have p0 : p + 0x0#64 = p + BitVec.ofNat 64 0 := rfl
  obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → VRegFile, V1 = fun b => (V b).write 0#5 0#128 := ⟨_, rfl⟩
  have hv : ∀ b, (V1 b).read 0#5 = 0#128 := fun b => by
    rw [hV1]; simp [VRegFile.write, VRegFile.read]
  have hVk : ∀ b i, i ≠ 0#5 → (V1 b).read i = (V b).read i := fun b i hi => by
    rw [hV1]; show ((V b).write 0#5 0#128).read i = (V b).read i; exact if_neg hi
  have z0 : ∀ b, Zr p N (fun _ => False) (M0 b) (M0 b) := fun b => Zr.refl _ _ _
  -- the exits
  have fin : ∀ (R' : Bool → RegFile) (P' : Bool → PState) (M' : Bool → Memory) (C : Nat → Prop)
      (pcv : BitVec 64) (o : Nat), decode (word o) = some (.ret (.gpr 30#5)) →
      pcv = BitVec.ofNat 64 (0x1001000 + o) → o + 4 ≤ 0xe000 → o % 4 = 0 →
      0x100d800 ≤ pcv.toNat ∧ pcv.toNat < 0x100d904 → Keep R0 R' →
      (∀ b, Zr p N C (M0 b) (M' b)) → (∀ j, j < N → C j) →
      Reach k s₀ (St S R' V1 P' pcv M') Q := by
    intro R' P' M' C pcv o hdec ha ho h4 hp hK hz hC
    refine stA pcv o _ ret R' V1 P' hdec ha ho h4 (by simp) rfl (fun _ _ => rfl) hg
      (fun b => (hz b).code (hrw b) (hc0 b)) (hne _ hp) (fun b => ?_) ?_ (by unfold InMain; omega)
    · rw [ex_ret 30#5 rfl, hK b 30#5 (by decide) (by decide) (by decide) (by decide) (by decide),
        h30 b]
    exact hQ R' V1 P' M' hK hVk (fun b => (hz b).mono (fun j hj _ => hC j hj))
  -- dup v0.16b, w1
  refine stA 0x100d800#64 51200 _ 0x100d804#64 R0 V1 P
    (show decode (word 51200) = some (.simdInsDup true false 0x01#5 0x1#4 0x01#5 0x00#5) from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hc0 (hne _ (by decide))
    (fun b => by rw [hV1]; exact ex_dup0 (h1 b)) ?_
  -- add x4, x0, x2
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile,
    R1 = fun b => (R0 b).write 4#5 (p + BitVec.ofNat 64 N) := ⟨_, rfl⟩
  refine stA 0x100d804#64 51204 _ 0x100d808#64 R1 V1 P
    (show decode (word 51204) = some (.addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 2#5) .LSL 0)
      from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hc0 (hne _ (by decide))
    (fun b => by rw [ex_addReg 4#5 0#5 2#5 rfl rfl rfl, hR1]; simp only [St, h0 b, h2 b]; rfl) ?_
  have K1 : Keep R0 R1 := by rw [hR1]; exact (Keep.refl R0).write 4#5 _ (by simp)
  have r10 : ∀ b, (R1 b).read 0#5 = p := fun b => by
    rw [hR1]; simp only [rd_write]; rw [if_neg (by decide)]; exact h0 b
  have r11 : ∀ b, (R1 b).read 1#5 = 0#64 := fun b => by
    rw [hR1]; simp only [rd_write]; rw [if_neg (by decide)]; exact h1 b
  have r12 : ∀ b, (R1 b).read 2#5 = BitVec.ofNat 64 N := fun b => by
    rw [hR1]; simp only [rd_write]; rw [if_neg (by decide)]; exact h2 b
  have r14 : ∀ b, (R1 b).read 4#5 = p + BitVec.ofNat 64 N := fun b => by
    rw [hR1]; simp only [rd_write, if_true]
  -- cmp x2, #0x60
  refine stA 0x100d808#64 51208 _ 0x100d80c#64 R1 V1
    (fun _ => cmpPS (BitVec.ofNat 64 N) 0x60#64)
    (show decode (word 51208) = some (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x060#12 false) from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hc0 (hne _ (by decide))
    (fun b => by rw [ex_cmpImm 2#5 _ rfl]; simp only [St, r12 b]; rfl) ?_
  -- b.hi
  have c60 : ConditionHolds .HI (cmpPS (BitVec.ofNat 64 N) 0x60#64) = decide (96 < N) := by
    rw [hi_cmp, hNnat]; rfl
  refine stA 0x100d80c#64 51212 _ (if 96 < N then 0x100d880#64 else 0x100d810#64) R1 V1
    (fun _ => cmpPS (BitVec.ofNat 64 N) 0x60#64)
    (show decode (word 51212) = some (.bCond .HI 0x74#64) from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hc0 (hne _ (by decide))
    (fun b => by
      rw [ex_bcond, c60]
      by_cases c : 96 < N
      · rw [decide_eq_true c, if_pos rfl, if_pos c]; rfl
      · rw [decide_eq_false c, if_neg (by decide), if_neg c]; rfl) ?_
  by_cases c96 : 96 < N
  rotate_left
  · rw [if_neg c96]
    -- cmp x2, #0x10 ; b.hs
    refine stA 0x100d810#64 51216 _ 0x100d814#64 R1 V1
      (fun _ => cmpPS (BitVec.ofNat 64 N) 0x10#64)
      (show decode (word 51216) = some (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x010#12 false) from rfl)
      rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hc0 (hne _ (by decide))
      (fun b => by rw [ex_cmpImm 2#5 _ rfl]; simp only [St, r12 b]; rfl) ?_
    have c10 : ConditionHolds .CS (cmpPS (BitVec.ofNat 64 N) 0x10#64) = decide (16 ≤ N) := by
      rw [cs_cmp, hNnat]; rfl
    refine stA 0x100d814#64 51220 _ (if 16 ≤ N then 0x100d854#64 else 0x100d818#64) R1 V1
      (fun _ => cmpPS (BitVec.ofNat 64 N) 0x10#64)
      (show decode (word 51220) = some (.bCond .CS 0x40#64) from rfl)
      rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hc0 (hne _ (by decide))
      (fun b => by
        rw [ex_bcond, c10]
        by_cases c : 16 ≤ N
        · rw [decide_eq_true c, if_pos rfl, if_pos c]; rfl
        · rw [decide_eq_false c, if_neg (by decide), if_neg c]; rfl) ?_
    by_cases c16 : 16 ≤ N
    rotate_left
    · rw [if_neg c16]
      -- 8 ≤ N < 16
      obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => (R1 b).write 1#5 0#64 := ⟨_, rfl⟩
      refine stA 0x100d818#64 51224 _ 0x100d81c#64 R2 V1
        (fun _ => cmpPS (BitVec.ofNat 64 N) 0x10#64)
        (show decode (word 51224) = some (.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x01#5) from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hc0 (hne _ (by decide))
        (fun b => by rw [hR2]; exact ex_umov0 (hv b)) ?_
      have K2 : Keep R0 R2 := by rw [hR2]; exact K1.write 1#5 _ (by simp)
      have r20 : ∀ b, (R2 b).read 0#5 = p := fun b => by
        rw [hR2]; simp only [rd_write]; rw [if_neg (by decide)]; exact r10 b
      have r21 : ∀ b, (R2 b).read 1#5 = 0#64 := fun b => by
        rw [hR2]; simp only [rd_write, if_true]
      have r22 : ∀ b, (R2 b).read 2#5 = BitVec.ofNat 64 N := fun b => by
        rw [hR2]; simp only [rd_write]; rw [if_neg (by decide)]; exact r12 b
      have r24 : ∀ b, (R2 b).read 4#5 = p + BitVec.ofNat 64 N := fun b => by
        rw [hR2]; simp only [rd_write]; rw [if_neg (by decide)]; exact r14 b
      have bit3 : (BitVec.ofNat 64 N).getLsbD 3 = true := by
        rw [bit_ofNat N 3 (by omega), decide_eq_true_iff]
        omega
      refine stA 0x100d81c#64 51228 _ 0x100d820#64 R2 V1
        (fun _ => cmpPS (BitVec.ofNat 64 N) 0x10#64)
        (show decode (word 51228) = some (.tbz .W32 false (.gpr 2#5) 3 0x14#64) from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hc0 (hne _ (by decide))
        (fun b => by rw [ex_tbz false 2#5 3 _ rfl, r22 b, bit3]; rfl) ?_
      refine stX 0x100d820#64 51232 (.Offset (.gpr 0#5) 0x0#64) 0 (p := p) (N := N)
        (C := fun _ => False) (D := fun j => j < 8) (M0 := M0) rfl rfl (by decide) (by decide)
        hg (hne _ (by decide)) hc0 hrw z0 (by omega) hN' (fun j _ hj => by omega) r21
        (fun _ => rfl) (fun b => eaOff rfl (r20 b) p0) ?_
      intro M1 z1
      dsimp only [BitVec.reduceAdd]
      refine stX 0x100d824#64 51236 (.UnscaledOffset (.gpr 4#5) 0xfffffffffffffff8#64) (N - 8)
        (p := p) (N := N) (C := fun j => j < 8) (D := fun _ => True) (M0 := M0) rfl rfl (by decide)
        (by decide) hg (hne _ (by decide)) hc0 hrw z1 (by omega) hN' (fun j hj _ => by omega) r21
        (fun _ => rfl) (fun b => eaUn rfl (r24 b) (back p N 8 _ (by decide) h8)) ?_
      intro M2 z2
      dsimp only [BitVec.reduceAdd]
      exact fin R2 _ M2 _ 0x100d828#64 51240 rfl rfl (by decide) (by decide) (by decide) K2 z2
        (fun _ _ => trivial)
    · rw [if_pos c16]
      refine stQ 0x100d854#64 51284 (.Offset (.gpr 0#5) 0x0#64) 0 (p := p) (N := N)
        (C := fun _ => False) (D := fun j => j < 16) (M0 := M0) rfl rfl (by decide) (by decide)
        hg (hne _ (by decide)) hc0 hrw z0 (by omega) hN' (fun j _ hj => by omega) hv
        (fun _ => rfl) (fun b => eaOff rfl (r10 b) p0) ?_
      intro M1 z1
      dsimp only [BitVec.reduceAdd]
      have bit6 : (BitVec.ofNat 64 N).getLsbD 6 = decide (64 ≤ N) := by
        rw [bit_ofNat N 6 (by omega), decide_eq_decide]
        omega
      refine stA 0x100d858#64 51288 _ (if 64 ≤ N then 0x100d870#64 else 0x100d85c#64) R1 V1
        (fun _ => cmpPS (BitVec.ofNat 64 N) 0x10#64)
        (show decode (word 51288) = some (.tbz .W32 true (.gpr 2#5) 6 0x18#64) from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg
        (fun b => (z1 b).code (hrw b) (hc0 b)) (hne _ (by decide))
        (fun b => by
          rw [ex_tbz true 2#5 6 _ rfl, r12 b, bit6]
          by_cases c : 64 ≤ N
          · rw [decide_eq_true c, if_pos c]; rfl
          · rw [decide_eq_false c, if_neg c]; rfl) ?_
      by_cases c64 : 64 ≤ N
      · rw [if_pos c64]
        refine stQ 0x100d870#64 51312 (.Offset (.gpr 0#5) 0x10#64) 16 (p := p) (N := N)
          (C := fun j => j < 16) (D := fun j => j < 32) (M0 := M0) rfl rfl (by decide) (by decide)
          hg (hne _ (by decide)) hc0 hrw z1 (by omega) hN' (fun j _ hj => by omega) hv
          (fun _ => rfl) (fun b => eaOff rfl (r10 b) rfl) ?_
        intro M2 z2
        dsimp only [BitVec.reduceAdd]
        refine stPairQ 0x100d874#64 51316 (.Offset (.gpr 0#5) 0x20#64) 32 (p := p) (N := N)
          (C := fun j => j < 32) (D := fun j => j < 64) (M0 := M0) rfl rfl (by decide) (by decide)
          hg (hne _ (by decide)) hc0 hrw z2 (by omega) hN' (fun j _ hj => by omega) hv
          (fun _ => rfl) (fun b => eaOff rfl (r10 b) rfl) ?_
        intro M3 z3
        dsimp only [BitVec.reduceAdd]
        refine stPairQ 0x100d878#64 51320 (.Offset (.gpr 4#5) 0xffffffffffffffe0#64) (N - 32)
          (p := p) (N := N) (C := fun j => j < 64) (D := fun _ => True) (M0 := M0) rfl rfl
          (by decide) (by decide) hg (hne _ (by decide)) hc0 hrw z3 (by omega) hN'
          (fun j hj _ => by omega) hv (fun _ => rfl)
          (fun b => eaOff rfl (r14 b) (back p N 32 _ (by decide) (by omega))) ?_
        intro M4 z4
        dsimp only [BitVec.reduceAdd]
        exact fin R1 _ M4 _ 0x100d87c#64 51324 rfl rfl (by decide) (by decide) (by decide) K1 z4
          (fun _ _ => trivial)
      · rw [if_neg c64]
        refine stQ 0x100d85c#64 51292 (.UnscaledOffset (.gpr 4#5) 0xfffffffffffffff0#64) (N - 16)
          (p := p) (N := N) (C := fun j => j < 16) (D := fun j => j < 16 ∨ N - 16 ≤ j) (M0 := M0)
          rfl rfl (by decide) (by decide) hg (hne _ (by decide)) hc0 hrw z1 (by omega) hN'
          (fun j hj h => by omega) hv (fun _ => rfl)
          (fun b => eaUn rfl (r14 b) (back p N 16 _ (by decide) c16)) ?_
        intro M2 z2
        dsimp only [BitVec.reduceAdd]
        have bit5 : (BitVec.ofNat 64 N).getLsbD 5 = decide (32 ≤ N) := by
          rw [bit_ofNat N 5 (by omega), decide_eq_decide]
          omega
        refine stA 0x100d860#64 51296 _ (if 32 ≤ N then 0x100d864#64 else 0x100d86c#64) R1 V1
          (fun _ => cmpPS (BitVec.ofNat 64 N) 0x10#64)
          (show decode (word 51296) = some (.tbz .W32 false (.gpr 2#5) 5 0xc#64) from rfl)
          rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg
          (fun b => (z2 b).code (hrw b) (hc0 b)) (hne _ (by decide))
          (fun b => by
            rw [ex_tbz false 2#5 5 _ rfl, r12 b, bit5]
            by_cases c : 32 ≤ N
            · rw [decide_eq_true c, if_pos c]; rfl
            · rw [decide_eq_false c, if_neg c]; rfl) ?_
        by_cases c32 : 32 ≤ N
        · rw [if_pos c32]
          refine stQ 0x100d864#64 51300 (.Offset (.gpr 0#5) 0x10#64) 16 (p := p) (N := N)
            (C := fun j => j < 16 ∨ N - 16 ≤ j) (D := fun j => j < 32 ∨ N - 16 ≤ j) (M0 := M0)
            rfl rfl (by decide) (by decide) hg (hne _ (by decide)) hc0 hrw z2 (by omega) hN'
            (fun j _ h => by omega) hv (fun _ => rfl) (fun b => eaOff rfl (r10 b) rfl) ?_
          intro M3 z3
          dsimp only [BitVec.reduceAdd]
          refine stQ 0x100d868#64 51304 (.UnscaledOffset (.gpr 4#5) 0xffffffffffffffe0#64) (N - 32)
            (p := p) (N := N) (C := fun j => j < 32 ∨ N - 16 ≤ j) (D := fun _ => True) (M0 := M0)
            rfl rfl (by decide) (by decide) hg (hne _ (by decide)) hc0 hrw z3 (by omega) hN'
            (fun j hj _ => by omega) hv (fun _ => rfl)
            (fun b => eaUn rfl (r14 b) (back p N 32 _ (by decide) c32)) ?_
          intro M4 z4
          dsimp only [BitVec.reduceAdd]
          exact fin R1 _ M4 _ 0x100d86c#64 51308 rfl rfl (by decide) (by decide) (by decide) K1 z4
            (fun _ _ => trivial)
        · rw [if_neg c32]
          exact fin R1 _ M2 _ 0x100d86c#64 51308 rfl rfl (by decide) (by decide) (by decide) K1 z2
            (fun j hj => by omega)
  · rw [if_pos c96]
    have hr : p.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
    have hr' : p.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
    obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => (R1 b).write 1#5 0#64 := ⟨_, rfl⟩
    refine stA 0x100d880#64 51328 _ 0x100d884#64 R2 V1
      (fun _ => cmpPS (BitVec.ofNat 64 N) 0x60#64)
      (show decode (word 51328)
        = some (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x000000ff000000ff#64) from rfl)
      rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hc0 (hne _ (by decide))
      (fun b => by rw [ex_andImm32 1#5 1#5 _ rfl rfl (r11 b), hR2]; rfl) ?_
    obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile,
      R3 = fun b => (R2 b).write 3#5 (p - BitVec.ofNat 64 (p.toNat % 16)) := ⟨_, rfl⟩
    have K2 : Keep R0 R2 := by rw [hR2]; exact K1.write 1#5 _ (by simp)
    have r20 : ∀ b, (R2 b).read 0#5 = p := fun b => by
      rw [hR2]; simp only [rd_write]; rw [if_neg (by decide)]; exact r10 b
    refine stA 0x100d884#64 51332 _ 0x100d888#64 R3 V1
      (fun _ => cmpPS (BitVec.ofNat 64 N) 0x60#64)
      (show decode (word 51332)
        = some (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 0#5) 0xfffffffffffffff0#64) from rfl)
      rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hc0 (hne _ (by decide))
      (fun b => by rw [ex_andImm 3#5 0#5 _ rfl rfl, hR3]; simp only [St, r20 b, and16]; rfl) ?_
    have K3 : Keep R0 R3 := by rw [hR3]; exact K2.write 3#5 _ (by simp)
    have r30 : ∀ b, (R3 b).read 0#5 = p := fun b => by
      rw [hR3]; simp only [rd_write]; rw [if_neg (by decide)]; exact r20 b
    have r31 : ∀ b, (R3 b).read 1#5 = 0#64 := fun b => by
      rw [hR3, hR2]; simp (config := { decide := true }) only [rd_write, if_true, if_false]
    have r32 : ∀ b, (R3 b).read 2#5 = BitVec.ofNat 64 N := fun b => by
      rw [hR3, hR2]; simp only [rd_write]; rw [if_neg (by decide), if_neg (by decide)]; exact r12 b
    have r33 : ∀ b, (R3 b).read 3#5 = p - BitVec.ofNat 64 (p.toNat % 16) := fun b => by
      rw [hR3]; simp only [rd_write, if_true]
    have r34 : ∀ b, (R3 b).read 4#5 = p + BitVec.ofNat 64 N := fun b => by
      rw [hR3, hR2]; simp only [rd_write]; rw [if_neg (by decide), if_neg (by decide)]; exact r14 b
    refine stQ 0x100d888#64 51336 (.Offset (.gpr 0#5) 0x0#64) 0 (p := p) (N := N)
      (C := fun _ => False) (D := fun j => j < 16) (M0 := M0) rfl rfl (by decide) (by decide)
      hg (hne _ (by decide)) hc0 hrw z0 (by omega) hN' (fun j _ hj => by omega) hv
      (fun _ => rfl) (fun b => eaOff rfl (r30 b) p0) ?_
    intro M1 z1
    dsimp only [BitVec.reduceAdd]
    have z1c : ∀ b, Code (M1 b) := fun b => (z1 b).code (hrw b) (hc0 b)
    refine stA 0x100d88c#64 51340 _ 0x100d890#64 R3 V1
      (fun _ => cmpPS (BitVec.ofNat 64 N) 0xa0#64)
      (show decode (word 51340) = some (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x0a0#12 false) from rfl)
      rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z1c (hne _ (by decide))
      (fun b => by rw [ex_cmpImm 2#5 _ rfl]; simp only [St, r32 b]; rfl) ?_
    refine stA 0x100d890#64 51344 _ 0x100d894#64 R3 V1
      (fun _ => ccPS (cmpPS (BitVec.ofNat 64 N) 0xa0#64))
      (show decode (word 51344)
        = some (.condCompareImm .W32 true (.gpr 1#5) 0x00#5 0x0#4 .CS) from rfl)
      rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z1c (hne _ (by decide))
      (fun b => by rw [ex_ccmp0 (r31 b)]; rfl) ?_
    have cne : ConditionHolds .NE (ccPS (cmpPS (BitVec.ofNat 64 N) 0xa0#64))
        = !decide (160 ≤ N) := by
      rw [ccPS_ne, hNnat]; rfl
    refine stA 0x100d894#64 51348 _ (if 160 ≤ N then 0x100d898#64 else 0x100d8dc#64) R3 V1
      (fun _ => ccPS (cmpPS (BitVec.ofNat 64 N) 0xa0#64))
      (show decode (word 51348) = some (.bCond .NE 0x48#64) from rfl)
      rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z1c (hne _ (by decide))
      (fun b => by
        rw [ex_bcond, cne]
        by_cases c : 160 ≤ N
        · rw [decide_eq_true c, if_pos c]; rfl
        · rw [decide_eq_false c, if_neg c]; rfl) ?_
    by_cases c160 : 160 ≤ N
    · rw [if_pos c160]
      refine stMrs 0x100d898#64 51352 rfl rfl (by decide) (by decide) hg z1c (hne _ (by decide)) ?_
      dsimp only [BitVec.reduceAdd]
      obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile, R4 = fun b => (R3 b).write 5#5 4#64 := ⟨_, rfl⟩
      rw [← hR4]
      have K4 : Keep R0 R4 := by rw [hR4]; exact K3.write 5#5 _ (by simp)
      have r45 : ∀ b, (R4 b).read 5#5 = 4#64 := fun b => by
        rw [hR4]; simp only [rd_write, if_true]
      refine stA 0x100d89c#64 51356 _ 0x100d8a0#64 R4 V1
        (fun _ => ccPS (cmpPS (BitVec.ofNat 64 N) 0xa0#64))
        (show decode (word 51356)
          = some (.logicalImm .W64 .AND (.gpr 5#5) (.gpr 5#5) 0x1f#64) from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z1c (hne _ (by decide))
        (fun b => by
          rw [ex_andImm 5#5 5#5 _ rfl rfl]
          have e : (R4 b).write 5#5 ((R4 b).read 5#5 &&& 0x1f#64) = R4 b := by
            have : (R4 b).read 5#5 &&& 0x1f#64 = 4#64 := by rw [r45 b]; rfl
            simp only [this]
            rw [hR4]
            show (⟨_⟩ : RegFile) = ⟨_⟩
            congr 1
            funext i
            show (if i = 5#5 then 4#64 else ((R3 b).write 5#5 4#64).read i)
              = ((R3 b).write 5#5 4#64).read i
            by_cases hi : i = 5#5
            · rw [if_pos hi, rd_write, if_pos hi]
            · rw [if_neg hi]
          simp only [St]
          rw [e]
          rfl) ?_
      refine stA 0x100d8a0#64 51360 _ 0x100d8a4#64 R4 V1 (fun _ => cmpPS 4#64 4#64)
        (show decode (word 51360) = some (.addSubImm .W64 .SUBS .xzr (.gpr 5#5) 0x004#12 false) from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z1c (hne _ (by decide))
        (fun b => by rw [ex_cmpImm 5#5 _ rfl]; simp only [St, r45 b]; rfl) ?_
      refine stA 0x100d8a4#64 51364 _ 0x100d8a8#64 R4 V1 (fun _ => cmpPS 4#64 4#64)
        (show decode (word 51364) = some (.bCond .NE 0x38#64) from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z1c (hne _ (by decide))
        (fun b => by rw [ex_bcond, ne_cmp]; rfl) ?_
      have r40 : ∀ b, (R4 b).read 0#5 = p := fun b => by
        rw [hR4]; simp only [rd_write]; rw [if_neg (by decide)]; exact r30 b
      have r43 : ∀ b, (R4 b).read 3#5 = p - BitVec.ofNat 64 (p.toNat % 16) := fun b => by
        rw [hR4]; simp only [rd_write]; rw [if_neg (by decide)]; exact r33 b
      have r44 : ∀ b, (R4 b).read 4#5 = p + BitVec.ofNat 64 N := fun b => by
        rw [hR4]; simp only [rd_write]; rw [if_neg (by decide)]; exact r34 b
      refine stQ 0x100d8a8#64 51368 (.Offset (.gpr 3#5) 0x10#64) (16 - p.toNat % 16)
        (p := p) (N := N) (C := fun j => j < 16)
        (D := fun j => j < 32 - p.toNat % 16) (M0 := M0) rfl rfl (by decide) (by decide)
        hg (hne _ (by decide)) hc0 hrw z1 (by omega) hN' (fun j _ hj => by omega) hv
        (fun _ => rfl) (fun b => eaOff rfl (r43 b) (by
          rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, fwd p _ _ (by omega)])) ?_
      intro M2 z2
      dsimp only [BitVec.reduceAdd]
      refine stPairQ 0x100d8ac#64 51372 (.Offset (.gpr 3#5) 0x20#64) (32 - p.toNat % 16)
        (p := p) (N := N) (C := fun j => j < 32 - p.toNat % 16)
        (D := fun j => j < 64 * (0 + 1) - p.toNat % 64) (M0 := M0) rfl rfl (by decide) (by decide)
        hg (hne _ (by decide)) hc0 hrw z2 (by omega) hN' (fun j _ hj => by omega) hv
        (fun _ => rfl) (fun b => eaOff rfl (r43 b) (by
          rw [show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, fwd p _ _ (by omega)])) ?_
      intro M3 z3
      dsimp only [BitVec.reduceAdd]
      have z3c : ∀ b, Code (M3 b) := fun b => (z3 b).code (hrw b) (hc0 b)
      obtain ⟨R5, hR5⟩ : ∃ R5 : Bool → RegFile,
        R5 = fun b => (R4 b).write 3#5 (p - BitVec.ofNat 64 (p.toNat % 64)) := ⟨_, rfl⟩
      refine stA 0x100d8b0#64 51376 _ 0x100d8b4#64 R5 V1 (fun _ => cmpPS 4#64 4#64)
        (show decode (word 51376)
          = some (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 0xffffffffffffffc0#64) from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z3c (hne _ (by decide))
        (fun b => by
          rw [ex_andImm 3#5 3#5 _ rfl rfl, hR5]; simp only [St, r43 b, and64_16]; rfl) ?_
      have r53 : ∀ b, (R5 b).read 3#5 = p - BitVec.ofNat 64 (p.toNat % 64) := fun b => by
        rw [hR5]; simp only [rd_write, if_true]
      have r54 : ∀ b, (R5 b).read 4#5 = p + BitVec.ofNat 64 N := fun b => by
        rw [hR5]; simp only [rd_write]; rw [if_neg (by decide)]; exact r44 b
      obtain ⟨R6, hR6⟩ : ∃ R6 : Bool → RegFile,
        R6 = fun b => (R5 b).write 2#5 (BitVec.ofNat 64 (N + p.toNat % 64)) := ⟨_, rfl⟩
      refine stA 0x100d8b4#64 51380 _ 0x100d8b8#64 R6 V1 (fun _ => cmpPS 4#64 4#64)
        (show decode (word 51380)
          = some (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 4#5) (.gpr 3#5) .LSL 0) from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z3c (hne _ (by decide))
        (fun b => by
          rw [ex_subReg 2#5 4#5 3#5 rfl rfl rfl, hR6]
          have e : p + BitVec.ofNat 64 N - (p - BitVec.ofNat 64 (p.toNat % 64))
              = BitVec.ofNat 64 (N + p.toNat % 64) := by
            rw [BitVec.ofNat_add]
            generalize BitVec.ofNat 64 N = x
            generalize BitVec.ofNat 64 (p.toNat % 64) = y
            bv_omega
          simp only [St, r54 b, r53 b, e]
          rfl) ?_
      have r62 : ∀ b, (R6 b).read 2#5 = BitVec.ofNat 64 (N + p.toNat % 64) := fun b => by
        rw [hR6]; simp only [rd_write, if_true]
      obtain ⟨R7, hR7⟩ : ∃ R7 : Bool → RegFile,
        R7 = fun b => (R6 b).write 2#5 (BitVec.ofNat 64 (N + p.toNat % 64 - 128)) := ⟨_, rfl⟩
      refine stA 0x100d8b8#64 51384 _ 0x100d8bc#64 R7 V1 (fun _ => cmpPS 4#64 4#64)
        (show decode (word 51384) = some (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x080#12 false)
          from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z3c (hne _ (by decide))
        (fun b => by
          rw [ex_subImm 2#5 2#5 _ rfl rfl, hR7]
          have e : BitVec.ofNat 64 (N + p.toNat % 64) - (0x080#12).zeroExtend 64
              = BitVec.ofNat 64 (N + p.toNat % 64 - 128) :=
            BitVec.ofNat_sub_ofNat_of_le _ 128 (by decide) (by omega)
          simp only [St, r62 b, e]
          rfl) ?_
      refine stA 0x100d8bc#64 51388 _ 0x100d8c0#64 R7 V1 (fun _ => cmpPS 4#64 4#64)
        (show decode (word 51388) = some .nop from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z3c (hne _ (by decide))
        (fun b => by rw [ex_nop]; rfl) ?_
      have K7 : Keep R0 R7 := by
        rw [hR7, hR6, hR5]
        exact ((K4.write 3#5 _ (by simp)).write 2#5 _ (by simp)).write 2#5 _ (by simp)
      refine zvaLoop hg p N hN c160 hra R0 hc0 hrw hv ?_ (N + p.toNat % 64 - 128) 0 R7 _ M3
        (by omega) (by omega) K7 (fun b => by rw [hR7]; simp only [rd_write, if_true])
        (fun b => by
          rw [hR7, hR6]; simp only [rd_write]; rw [if_neg (by decide), if_neg (by decide), r53 b]
          exact (BitVec.add_zero _).symm)
        (fun b => by
          rw [hR7, hR6]; simp only [rd_write]; rw [if_neg (by decide), if_neg (by decide)]
          exact r54 b) z3
      intro R' P' M' Z hK h4 hZ z
      refine stPairQ 0x100d8d0#64 51408 (.Offset (.gpr 4#5) 0xffffffffffffffc0#64) (N - 64)
        (p := p) (N := N) (C := fun j => j < Z) (D := fun j => j < N - 32) (M0 := M0) rfl rfl
        (by decide) (by decide) hg (hne _ (by decide)) hc0 hrw z (by omega) hN'
        (fun j _ h => by omega) hv (fun _ => rfl)
        (fun b => eaOff rfl (h4 b) (back p N 64 _ (by decide) (by omega))) ?_
      intro M4 z4
      dsimp only [BitVec.reduceAdd]
      refine stPairQ 0x100d8d4#64 51412 (.Offset (.gpr 4#5) 0xffffffffffffffe0#64) (N - 32)
        (p := p) (N := N) (C := fun j => j < N - 32) (D := fun _ => True) (M0 := M0) rfl rfl
        (by decide) (by decide) hg (hne _ (by decide)) hc0 hrw z4 (by omega) hN'
        (fun j hj _ => by omega) hv (fun _ => rfl)
        (fun b => eaOff rfl (h4 b) (back p N 32 _ (by decide) (by omega))) ?_
      intro M5 z5
      dsimp only [BitVec.reduceAdd]
      exact fin R' _ M5 _ 0x100d8d8#64 51416 rfl rfl (by decide) (by decide) (by decide) hK z5
        (fun _ _ => trivial)
    · rw [if_neg c160]
      obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile,
        R4 = fun b => (R3 b).write 2#5 (BitVec.ofNat 64 (N + p.toNat % 16)) := ⟨_, rfl⟩
      refine stA 0x100d8dc#64 51420 _ 0x100d8e0#64 R4 V1
        (fun _ => ccPS (cmpPS (BitVec.ofNat 64 N) 0xa0#64))
        (show decode (word 51420)
          = some (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 4#5) (.gpr 3#5) .LSL 0) from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z1c (hne _ (by decide))
        (fun b => by
          rw [ex_subReg 2#5 4#5 3#5 rfl rfl rfl, hR4]
          have e : p + BitVec.ofNat 64 N - (p - BitVec.ofNat 64 (p.toNat % 16))
              = BitVec.ofNat 64 (N + p.toNat % 16) := by
            rw [BitVec.ofNat_add]
            generalize BitVec.ofNat 64 N = x
            generalize BitVec.ofNat 64 (p.toNat % 16) = y
            bv_omega
          simp only [St, r34 b, r33 b, e]
          rfl) ?_
      have r43 : ∀ b, (R4 b).read 3#5 = p - BitVec.ofNat 64 (p.toNat % 16) := fun b => by
        rw [hR4]; simp only [rd_write]; rw [if_neg (by decide)]; exact r33 b
      obtain ⟨R5, hR5⟩ : ∃ R5 : Bool → RegFile,
        R5 = fun b => (R4 b).write 3#5 (p - BitVec.ofNat 64 (p.toNat % 16 + 16)) := ⟨_, rfl⟩
      refine stA 0x100d8e0#64 51424 _ 0x100d8e4#64 R5 V1
        (fun _ => ccPS (cmpPS (BitVec.ofNat 64 N) 0xa0#64))
        (show decode (word 51424) = some (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 0x010#12 false)
          from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z1c (hne _ (by decide))
        (fun b => by
          rw [ex_subImm 3#5 3#5 _ rfl rfl, hR5]
          have e : p - BitVec.ofNat 64 (p.toNat % 16) - (0x010#12).zeroExtend 64
              = p - BitVec.ofNat 64 (p.toNat % 16 + 16) := by
            rw [BitVec.ofNat_add, show (0x010#12).zeroExtend 64 = BitVec.ofNat 64 16 from rfl]
            exact BitVec.sub_sub _ _ _
          simp only [St, r43 b, e]
          rfl) ?_
      have r52 : ∀ b, (R5 b).read 2#5 = BitVec.ofNat 64 (N + p.toNat % 16) := fun b => by
        rw [hR5, hR4]; simp (config := { decide := true }) only [rd_write, if_true, if_false]
      obtain ⟨R6, hR6⟩ : ∃ R6 : Bool → RegFile,
        R6 = fun b => (R5 b).write 2#5 (BitVec.ofNat 64 (N + p.toNat % 16 - 80)) := ⟨_, rfl⟩
      refine stA 0x100d8e4#64 51428 _ 0x100d8e8#64 R6 V1
        (fun _ => ccPS (cmpPS (BitVec.ofNat 64 N) 0xa0#64))
        (show decode (word 51428) = some (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x050#12 false)
          from rfl)
        rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg z1c (hne _ (by decide))
        (fun b => by
          rw [ex_subImm 2#5 2#5 _ rfl rfl, hR6]
          have e : BitVec.ofNat 64 (N + p.toNat % 16) - (0x050#12).zeroExtend 64
              = BitVec.ofNat 64 (N + p.toNat % 16 - 80) :=
            BitVec.ofNat_sub_ofNat_of_le _ 80 (by decide) (by omega)
          simp only [St, r52 b, e]
          rfl) ?_
      have K6 : Keep R0 R6 := by
        rw [hR6, hR5, hR4]
        exact ((K3.write 2#5 _ (by simp)).write 3#5 _ (by simp)).write 2#5 _ (by simp)
      refine stpLoop hg p N hN c96 hra R0 hc0 hrw hv ?_ (N + p.toNat % 16 - 80) 0 R6 _ M1
        (by omega) (by omega) K6 (fun b => by rw [hR6]; simp only [rd_write, if_true])
        (fun b => by
          rw [hR6, hR5]; simp (config := { decide := true }) only [rd_write, if_true, if_false]
          exact (BitVec.add_zero _).symm)
        (fun b => by
          rw [hR6, hR5, hR4]; simp only [rd_write]
          rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
          exact r34 b)
        (fun b => (z1 b).mono (fun j _ h => by omega))
      intro R' P' M' Z hK h4 hZ z
      refine stPairQ 0x100d8f8#64 51448 (.Offset (.gpr 4#5) 0xffffffffffffffc0#64) (N - 64)
        (p := p) (N := N) (C := fun j => j < Z) (D := fun j => j < N - 32) (M0 := M0) rfl rfl
        (by decide) (by decide) hg (hne _ (by decide)) hc0 hrw z (by omega) hN'
        (fun j _ h => by omega) hv (fun _ => rfl)
        (fun b => eaOff rfl (h4 b) (back p N 64 _ (by decide) (by omega))) ?_
      intro M4 z4
      dsimp only [BitVec.reduceAdd]
      refine stPairQ 0x100d8fc#64 51452 (.Offset (.gpr 4#5) 0xffffffffffffffe0#64) (N - 32)
        (p := p) (N := N) (C := fun j => j < N - 32) (D := fun _ => True) (M0 := M0) rfl rfl
        (by decide) (by decide) hg (hne _ (by decide)) hc0 hrw z4 (by omega) hN'
        (fun j hj _ => by omega) hv (fun _ => rfl)
        (fun b => eaOff rfl (h4 b) (back p N 32 _ (by decide) (by omega))) ?_
      intro M5 z5
      dsimp only [BitVec.reduceAdd]
      exact fin R' _ M5 _ 0x100d900#64 51456 rfl rfl (by decide) (by decide) (by decide) hK z5
        (fun _ _ => trivial)

end Q793.Ossl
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

/-- Every frozen segment of the image lies inside the static image. -/
theorem frozenSeg_image : ∀ r ∈ scriptImg.segments, r.perm.frozen = true →
    ∀ i, i < r.bytes.length → InImage (r.start + BitVec.ofNat 64 i) := by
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

theorem returnSites_ossl_all : (returnSites osslFreeAddr).all (fun ra => decide
    ((ra.toNat < 0x100d800 ∨ 0x100d904 ≤ ra.toNat) ∧
    (ra.toNat < 0x1006198 ∨ 0x10061ec ≤ ra.toNat) ∧ ra ≠ 0x100b318#64 ∧
    ra ∈ returnSites freeAddr)) = true := by decide +kernel

theorem returnSites_ossl (ra : BitVec 64) (h : ra ∈ returnSites osslFreeAddr) :
    (ra.toNat < 0x100d800 ∨ 0x100d904 ≤ ra.toNat) ∧
    (ra.toNat < 0x1006198 ∨ 0x10061ec ≤ ra.toNat) ∧ ra ≠ 0x100b318#64 ∧
    ra ∈ returnSites freeAddr :=
  of_decide_eq_true (List.all_eq_true.mp returnSites_ossl_all ra h)

theorem ne_pre {ra pc : BitVec 64} (h : ra.toNat < 0x1006198 ∨ 0x10061ec ≤ ra.toNat)
    (hp : 0x1006198 ≤ pc.toNat ∧ pc.toNat < 0x10061ec) : pc ≠ ra := by
  intro e; rw [e] at hp; omega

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

theorem ctTraceEquiv_prefix {p a b : List Effect} (hp : Clean p) (h : ctTraceEquiv a b) :
    ctTraceEquiv (p ++ a) (p ++ b) := by
  obtain ⟨t, ht, e⟩ := ctTraceEquiv_of_clean hp
  obtain ⟨u, ha, hb⟩ := h
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ht ha, app _ _ _ _ e hb⟩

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

theorem apart_nat' (b : BitVec 64) (o k o' n : Nat) (h : o + k ≤ o' ∨ o' + n ≤ o)
    (ho : o + k < 2 ^ 32) (ho' : o' + n < 2 ^ 32) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') n := by
  intro i hi
  unfold Off
  have e : b + BitVec.ofNat 64 o + BitVec.ofNat 64 i - (b + BitVec.ofNat 64 o')
      = BitVec.ofNat 64 (o + i) - BitVec.ofNat 64 o' := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The three words the prologue saves. -/
def saveM (m : Memory) (spa fp ra x19 : BitVec 64) : Memory :=
  ((m.write64 spa fp).write64 (spa + 8#64) ra).write64 (spa + 16#64) x19

theorem saveM_wrote {A : BitVec 64 → Prop} {m : Memory} {spa : BitVec 64} (fp ra x19 : BitVec 64)
    (hA : InSet A spa 32) (h : RwN m spa 32) : Wrote A m (saveM m spa fp ra x19) := by
  have sub : ∀ o, o + 8 ≤ 32 → InSet A (spa + BitVec.ofNat 64 o) 8 ∧
      RwN m (spa + BitVec.ofNat 64 o) 8 := by
    intro o ho
    refine ⟨fun i hi => ?_, rwN_off h o 8 ho⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA _ (by omega)
  have s0 := sub 0 (by omega)
  rw [show spa + BitVec.ofNat 64 0 = spa from BitVec.add_zero _] at s0
  have s8 := sub 8 (by omega)
  have s16 := sub 16 (by omega)
  have w1 : Wrote A m (m.write64 spa fp) := Wrote.w64 _ s0.1 s0.2
  have w2 := w1.trans (Wrote.w64 ra s8.1 (w1.rwN s8.2))
  exact w2.trans (Wrote.w64 x19 s16.1 (w2.rwN s16.2))

theorem saveM_code {m : Memory} {spa : BitVec 64} (fp ra x19 : BitVec 64) (c : Code m)
    (h : RwN m spa 32) : Code (saveM m spa fp ra x19) := by
  have h0 : RwN m spa 8 := fun i hi => h i (by omega)
  have h8 : RwN m (spa + 8#64) 8 := rwN_off h 8 8 (by omega)
  have h16 : RwN m (spa + 16#64) 8 := rwN_off h 16 8 (by omega)
  exact code_write64 _ (code_write64 _ (code_write64 _ c h0) (rwN_write64 _ _ h8))
    (rwN_write64 _ _ (rwN_write64 _ _ h16))

theorem saveM_read (m : Memory) (spa fp ra x19 : BitVec 64) :
    (saveM m spa fp ra x19).read64 spa = fp ∧
    (saveM m spa fp ra x19).read64 (spa + 8#64) = ra ∧
    (saveM m spa fp ra x19).read64 (spa + 16#64) = x19 := by
  have a : ∀ o o', o + 8 ≤ o' ∨ o' + 8 ≤ o → o < 100 → o' < 100 →
      Apart (spa + BitVec.ofNat 64 o) 8 (spa + BitVec.ofNat 64 o') 8 :=
    fun o o' h h1 h2 => apart_nat' spa o 8 o' 8 h (by omega) (by omega)
  have e0 : spa + BitVec.ofNat 64 0 = spa := BitVec.add_zero _
  have a08 := a 0 8 (by omega) (by omega) (by omega)
  have a016 := a 0 16 (by omega) (by omega) (by omega)
  have a816 := a 8 16 (by omega) (by omega) (by omega)
  rw [e0] at a08 a016
  unfold saveM
  refine ⟨?_, ?_, read64_write64_same _ _ _⟩
  · rw [read64_write64_apart _ _ _ _ a016, read64_write64_apart _ _ _ _ a08, read64_write64_same]
  · rw [read64_write64_apart _ _ _ _ a816, read64_write64_same]

theorem aligned_add (sp c : BitVec 64) (h : sp.toNat % 16 = 0) (hc : c.toNat % 16 = 0) :
    ((sp + c) &&& 0xf#64 == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add,
    show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The stack frame `[sp - 32, sp)` lies in the stack range. -/
theorem frame_in (lo sp : BitVec 64) (h : lo.toNat + 32 ≤ sp.toNat) :
    InSet (stackBelow lo sp) (sp - 32#64) 32 := by
  intro i hi
  have e : (sp - 32#64).toNat = sp.toNat - 32 := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, toNat_sub_ofNat sp 32 (by omega)]
  have := sp.isLt
  unfold stackBelow
  rw [toNat_add_of _ i (by omega), e]
  omega

variable {k : State → State} {Q : (Bool → State) → Prop}

/-- `stp x29, x30, [sp, #-32]!; str x19, [sp, #16]; mov x29, sp`. -/
theorem prologue (S : Bool → State) (hg : Good S)
    (hpc : ∀ b, (S b).pc = 0x1006198#64) (hal : ∀ b, (S b).sp.toNat % 16 = 0)
    (sp : BitVec 64) (hsp : ∀ b, (S b).sp = sp) (h32 : 32 ≤ sp.toNat)
    (hrw : ∀ b, RwN (S b).mem (sp - 32#64) 32)
    (hra : ∀ b, ((S b).regs.read 30).toNat < 0x1006198 ∨ 0x10061ec ≤ ((S b).regs.read 30).toNat)
    (h : Reach k S (fun b => { S b with
      regs := (S b).regs.write 29#5 (sp - 32#64),
      mem := saveM (S b).mem (sp - 32#64) ((S b).regs.read 29#5) ((S b).regs.read 30#5)
        ((S b).regs.read 19#5),
      sp := sp - 32#64, pc := 0x10061a4#64 }) Q) :
    Reach k S S Q := by
  have hne : ∀ (pc : BitVec 64), 0x1006198 ≤ pc.toNat ∧ pc.toNat < 0x10061ec →
      ∀ b, pc ≠ (S b).regs.read 30 := fun pc hp b => ne_pre (hra b) hp
  have hsp16 : sp.toNat % 16 = 0 := by have := hal false; rwa [hsp] at this
  have e32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by bv_omega
  have al2 : ((sp - 32#64) &&& 0xf#64 == 0#64) = true := by
    rw [← e32]; exact aligned_add _ _ hsp16 rfl
  have w0 : ∀ b, RwN (S b).mem (sp - 32#64) 8 := fun b i hi => hrw b i (by omega)
  have w8 : ∀ b, RwN (S b).mem (sp - 32#64 + 8#64) 8 := fun b => rwN_off (hrw b) 8 8 (by omega)
  have w16 : ∀ b, RwN (S b).mem (sp - 32#64 + 16#64) 8 := fun b => rwN_off (hrw b) 16 8 (by omega)
  refine stepStpPre 0x1006198#64 20888 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64 sp
    (fun b => (S b).regs.read 29#5) (fun b => (S b).regs.read 30#5) rfl rfl (by decide) (by decide)
    hg hpc (hne _ (by decide)) hsp (fun b => ?_) (fun b => by rw [e32]; exact w0 b)
    (fun b => by rw [e32]; exact w8 b) (fun _ => rfl) (fun _ => rfl) ?_ (by bv_omega)
  · show ((S b).sp &&& 0xf#64 == 0#64) = true
    rw [hsp b]; simpa using aligned_add sp 0#64 hsp16 rfl
  simp only [e32]
  dsimp only [BitVec.reduceAdd]
  have c1 : ∀ b, Code (((S b).mem.write64 (sp - 32#64) ((S b).regs.read 29#5)).write64
      (sp - 32#64 + 8#64) ((S b).regs.read 30#5)) := fun b =>
    code_write64 _ (code_write64 _ (hg b).1 (w0 b)) (rwN_write64 _ _ (w8 b))
  have hg1 : Good (fun b => { S b with
      mem := ((S b).mem.write64 (sp - 32#64) ((S b).regs.read 29#5)).write64
        (sp - 32#64 + 8#64) ((S b).regs.read 30#5),
      sp := sp - 32#64, pc := 0x100619c#64 }) :=
    fun b => ⟨c1 b, (hg b).2.1, (hg b).2.2⟩
  refine stepStr 0x100619c#64 20892 .X64 (.gpr 19#5) (.Offset .sp 0x10#64) (sp - 32#64 + 16#64)
    (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide) hg1 (fun _ => rfl)
    (hne _ (by decide)) (fun _ => al2) (fun _ => rfl)
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (w16 b))) (fun _ => rfl) ?_
  have hg2 : Good (fun b => { S b with
      mem := saveM (S b).mem (sp - 32#64) ((S b).regs.read 29#5) ((S b).regs.read 30#5)
        ((S b).regs.read 19#5),
      sp := sp - 32#64, pc := 0x10061a0#64 }) :=
    fun b => ⟨saveM_code _ _ _ (hg b).1 (hrw b), (hg b).2.1, (hg b).2.2⟩
  refine stepA 0x10061a0#64 20896 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun b _ => { S b with
      regs := (S b).regs.write 29#5 (sp - 32#64),
      mem := saveM (S b).mem (sp - 32#64) ((S b).regs.read 29#5) ((S b).regs.read 30#5)
        ((S b).regs.read 19#5),
      sp := sp - 32#64, pc := 0x10061a4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg2 (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) h
  show execAddSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false _ = _
  unfold execAddSubImm
  have r : ∀ s : State, s.readReg .W64 .sp = s.sp := fun _ => rfl
  simp only [r, as_add, Bool.false_eq_true, if_false]
  have z : sp - 32#64 + (0#12).zeroExtend 64 = sp - 32#64 := BitVec.add_zero _
  rw [z]
  rfl

/-- `ldr x19, [sp, #16]; ldp x29, x30, [sp], #32`. -/
theorem epilogue (S₀ T : Bool → State) (hg : Good T) (o : Nat) (pcv : BitVec 64)
    (hd1 : decode (word o) = some (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 0x10#64)))
    (hd2 : decode (word (o + 4))
      = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 8 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpc : ∀ b, (T b).pc = pcv)
    (hne1 : ∀ b, pcv ≠ (S₀ b).regs.read 30) (hne2 : ∀ b, pcv + 4#64 ≠ (S₀ b).regs.read 30)
    (spa : BitVec 64) (hsp : ∀ b, (T b).sp = spa) (hal : spa.toNat % 16 = 0)
    (hrw : ∀ b, RwN (T b).mem spa 32)
    (hup : ∀ b, (spa + 0x20#64).toNat ≤ (S₀ b).sp.toNat)
    (hmn1 : ¬ InMain pcv) (hmn2 : ¬ InMain (pcv + 4#64))
    (fp ra x19 : Bool → BitVec 64)
    (h1 : ∀ b, (T b).mem.read64 spa = fp b)
    (h2 : ∀ b, (T b).mem.read64 (spa + 8#64) = ra b)
    (h3 : ∀ b, (T b).mem.read64 (spa + 16#64) = x19 b)
    (h : Reach k S₀ (fun b => { T b with
      regs := (((T b).regs.write 19#5 (x19 b)).write 29#5 (fp b)).write 30#5 (ra b),
      sp := spa + 0x20#64, pc := pcv + 4#64 + 4#64 }) Q) :
    Reach k S₀ T Q := by
  have al : (spa &&& 0xf#64 == 0#64) = true := by
    simpa using aligned_add spa 0#64 hal rfl
  have alT : ∀ b, (T b).spAligned = true := fun b => by
    show ((T b).sp &&& 0xf#64 == 0#64) = true
    rw [hsp b]; exact al
  refine stepLdr pcv o .W64 .X64 19#5 (.Offset .sp 0x10#64) (spa + 16#64) x19 hd1 ha (by omega) h4
    rfl hg hpc hne1 alT (fun b => ?_) (fun b => rwN_off (hrw b) 16 8 (by omega))
    (fun b => h3 b) ?_ hmn1
  · show ((T b).sp + 16#64, none) = (spa + 16#64, none)
    rw [hsp b]
  refine stepLdpPost (pcv + 4#64) (o + 4) 29#5 30#5 0x20#64 spa fp ra hd2
    (by rw [ha]; apply BitVec.eq_of_toNat_eq; simp; omega) (by omega) (by omega) rfl rfl
    (fun b => ⟨(hg b).1, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) hne2 hsp (fun b => alT b)
    (fun b i hi => hrw b i (by omega)) (fun b => rwN_off (hrw b) 8 8 (by omega)) h1 h2 h hup hmn2

/-! ## `OPENSSL_free(NULL)` -/

theorem ossl_free_null (k : State → State)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) Inv) (env : HeapEnv) :
    CtCall (kernelProgram k) osslFreeAddr
      (fun p s => OsslCallPre Inv env p s ∧ s.regs.read 0 = 0#64)
      (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
      (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
        Inv env p.L p.R p.b p.n p.t s) := by
  unfold CtCall
  refine Q793.ctCallOut_of_nruns k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨-, hdit1, hal1, hra1, ⟨hcp1, hhk1, hhs, hlo1, -, hstk1⟩, h01⟩ := h1
  obtain ⟨-, hdit2, -, hra2, ⟨hcp2, -, -, hlo2, -, hstk2⟩, h02⟩ := h2
  obtain ⟨hinv1, hsec1, hs0, hs30, hlob1, hst1⟩ := hcp1
  obtain ⟨hinv2, -, -, -, -, hst2⟩ := hcp2
  have hlow' := hlow
  obtain ⟨lreg, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hlow
  obtain ⟨S, hS⟩ : ∃ S : Bool → State, S = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have S1 : S false = s1 := by rw [hS]; rfl
  have S2 : S true = s2 := by rw [hS]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (S b) := by
    intro P a c b; cases b
    · rw [S1]; exact a
    · rw [S2]; exact c
  have good : Good S := by
    intro b; cases b
    · rw [S1]; exact ⟨code_of_loaded hi1, hrun1, hdit1⟩
    · rw [S2]; exact ⟨code_of_loaded hi2, lst ▸ hrun1, hdit2⟩
  obtain ⟨spa, hspa⟩ : ∃ spa, spa = s1.sp - 32#64 := ⟨_, rfl⟩
  have hlo : p.stackLo.toNat + 32 ≤ s1.sp.toNat := by unfold osslStackNeed heapStackNeed at hlo1; omega
  have hfr : InSet (stackBelow p.stackLo s1.sp) spa 32 := hspa ▸ frame_in _ _ hlo
  have hstk : ∀ b a, stackBelow p.stackLo s1.sp a → IsRw (S b).mem a := by
    intro b a ha
    refine both (P := fun s => s.sp = s1.sp → IsRw s.mem a) (fun _ => (hstk1 a ha).1)
      (fun e => (hstk2 a (e ▸ ha)).1) b ?_
    exact both (P := fun s => s.sp = s1.sp) rfl lsp.symm b
  have hrw : ∀ b, RwN (S b).mem spa 32 := fun b i hi => hstk b _ (hfr i hi)
  have hra : ∀ b, ((S b).regs.read 30).toNat < 0x1006198 ∨ 0x10061ec ≤ ((S b).regs.read 30).toNat :=
    both (P := fun s => (s.regs.read 30).toNat < 0x1006198 ∨ 0x10061ec ≤ (s.regs.read 30).toNat)
      (returnSites_ossl _ hra1).2.1 (returnSites_ossl _ hra2).2.1
  have hsp : ∀ b, (S b).sp = s1.sp := both (P := fun s => s.sp = s1.sp) rfl lsp.symm
  have hspa16 : spa.toNat % 16 = 0 := by
    rw [hspa, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
      toNat_sub_ofNat _ 32 (by omega)]
    omega
  have h0 : ∀ b, (S b).regs.read 0#5 = 0#64 := both (P := fun s => s.regs.read 0#5 = 0#64) h01 h02
  -- the final states
  obtain ⟨M, hM⟩ : ∃ M : Bool → Memory, M = fun b => saveM (S b).mem spa ((S b).regs.read 29#5)
      ((S b).regs.read 30#5) ((S b).regs.read 19#5) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Bool → State, U = fun b => { S b with
      regs := ((((S b).regs.write 29#5 spa).write 19#5 ((S b).regs.read 19#5)).write 29#5
        ((S b).regs.read 29#5)).write 30#5 ((S b).regs.read 30#5),
      mem := M b, pc := (S b).regs.read 30#5 } := ⟨_, rfl⟩
  have run : Reach k S S (fun T => T = U) := by
    refine prologue S good (both (P := fun s => s.pc = 0x1006198#64) hpc1 (lpc ▸ hpc1))
      (fun b => by rw [hsp b]; exact hal1) s1.sp hsp (by omega) (fun b => hspa ▸ hrw b) hra ?_
    rw [← hspa]
    have gA : ∀ (pc : BitVec 64) (R : Bool → RegFile), Good (fun b => { S b with
        regs := R b, mem := M b, sp := spa, pc := pc }) := fun pc R b =>
      ⟨by rw [hM]; exact saveM_code _ _ _ (good b).1 (hrw b), (good b).2.1, (good b).2.2⟩
    have e : ∀ b, saveM (S b).mem spa ((S b).regs.read 29#5) ((S b).regs.read 30#5)
        ((S b).regs.read 19#5) = M b := fun b => by rw [hM]
    simp only [e]
    have hne : ∀ (pc : BitVec 64), 0x1006198 ≤ pc.toNat ∧ pc.toNat < 0x10061ec →
        ∀ b, pc ≠ (S b).regs.read 30 := fun pc hp b => ne_pre (hra b) hp
    -- cbz x0
    refine stepA 0x10061a4#64 20900 (.cbz .W64 false (.gpr 0#5) 0x14#64)
      (fun b _ => { S b with
        regs := (S b).regs.write 29#5 spa, mem := M b, sp := spa, pc := 0x10061b8#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (gA _ _) (fun _ => rfl)
      (hne _ (by decide)) (fun b => ?_) ?_
    · have : ((S b).regs.write 29#5 spa).read 0#5 = 0#64 := by
        rw [rd_write, if_neg (by decide)]; exact h0 b
      simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, this]
    have rd := fun b => saveM_read (S b).mem spa ((S b).regs.read 29#5) ((S b).regs.read 30#5)
      ((S b).regs.read 19#5)
    refine epilogue S _ (gA _ _) 20920 0x10061b8#64 rfl rfl rfl (by decide) (by decide)
      (fun _ => rfl) (hne _ (by decide)) (hne _ (by decide)) spa (fun _ => rfl) hspa16
      (fun b => by
        show RwN (M b) spa 32
        rw [hM]
        exact (saveM_wrote (A := fun _ => True) _ _ _ (fun _ _ => trivial) (hrw b)).rwN (hrw b))
      (fun b => Nat.le_of_eq (by rw [hsp b, hspa, BitVec.sub_add_cancel])) (by unfold InMain; decide) (by unfold InMain; decide)
      (fun b => (S b).regs.read 29#5) (fun b => (S b).regs.read 30#5)
      (fun b => (S b).regs.read 19#5)
      (fun b => by rw [hM]; exact (rd b).1) (fun b => by rw [hM]; exact (rd b).2.1)
      (fun b => by rw [hM]; exact (rd b).2.2) ?_
    dsimp only [BitVec.reduceAdd]
    -- ret
    refine stepA 0x10061c0#64 20928 (.ret (.gpr 30#5)) (fun b _ => U b) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨by rw [hM]; exact saveM_code _ _ _ (good b).1 (hrw b), (good b).2.1,
        (good b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) (Reach.done rfl)
      (hspf := fun b _ => by rw [hU]; exact Nat.le_refl _)
    have esp : spa + 32#64 = (S b).sp := by rw [hsp b, hspa, BitVec.sub_add_cancel]
    simp only [execInstPure, CpuState.readReg64, CpuState.setPC, hU, esp,
      show ((30#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
    congr 1
  obtain ⟨tr, T, hruns, hclean, hT⟩ := run (fun _ => Nat.le_refl _)
  subst hT
  have stop : ∀ b, CallStop (S b) (T b) := by
    intro b
    rw [hU]
    exact Or.inl ⟨(good b).2.1, rfl, rfl⟩
  have rr : ∀ b, RunTo (kernelProgram k) (Q793.NStop (S b)) (S b) (T b) (tr ++ []) :=
    fun b => (hruns b).append (.here (Or.inl (stop b)))
  have r1 := rr false
  have r2 := rr true
  rw [S1] at r1
  rw [S2] at r2
  have wr : ∀ b, Wrote (stackBelow p.stackLo s1.sp) (S b).mem (T b).mem := by
    intro b
    have : (T b).mem = M b := by rw [hU]
    rw [this, hM]
    exact saveM_wrote _ _ _ hfr (hrw b)
  have noimg : ∀ a, stackBelow p.stackLo s1.sp a → ¬ InImage a := fun a ha => (hstk1 a ha).2
  have iml : ∀ b, ImageLoaded (S b) → ImageLoaded (T b) := by
    intro b hi
    refine imageLoaded_wrote hi (wr b) (fun a ha g => noimg a ha (got_image g)) ?_
    intro r hr hfr' i hlt ha
    have a1 := (hi.1 r hr hfr' i hlt).1
    rw [(hstk b _ ha).1] at a1
    rw [← Option.some.inj a1] at hfr'
    exact absurd hfr' (by decide)
  have post : ∀ b (s : State), S b = s → ImageLoaded s → Inv env p.L p.R p.b p.n p.t s →
      s.sp = s1.sp →
      (∀ a, stackBelow p.stackLo s1.sp a → env.others a) →
      ImageLoaded (T b) ∧ (EnvKept s (T b) ∧ (T b).dit = s.dit ∧
        HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s (T b) ∧
        Inv env p.L p.R p.b p.n p.t (T b)) := by
    intro b s e hi hinv hsps hoth
    subst e
    have w := wr b
    have f : (T b).vregs = (S b).vregs ∧ (T b).tpidrEl0 = (S b).tpidrEl0 ∧ (T b).os = (S b).os ∧
        (T b).sp = (S b).sp ∧ (T b).pc = (S b).regs.read 30#5 ∧ (T b).dit = (S b).dit ∧
        (T b).status = (S b).status := by
      rw [hU]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨fv, ftp, fos, fsp, fpc, fdit, fst⟩ := f
    have fr : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 →
        (T b).regs.read i = (S b).regs.read i := by
      intro i h19 h29
      have n30 : i ≠ 30#5 := by intro e; rw [e] at h29; exact absurd h29 (by decide)
      rw [hU]
      simp only [rd_write]
      rw [if_neg n30]
      by_cases c : i = 29#5
      · rw [if_pos c, c]
      rw [if_neg c]
      by_cases c' : i = 19#5
      · rw [if_pos c', c']
      rw [if_neg c', if_neg c]
    refine ⟨iml b hi, envKept_of_wrote w noimg ftp, fdit,
      ⟨⟨fst.trans (good b).2.1, fpc, fsp, fr, fun i _ _ => by rw [fv]⟩,
      ?_, fun a _ => ⟨w.perm a, w.vm a⟩, by rw [fos], by rw [fos], by rw [fos], by rw [fos],
      by rw [fos], by rw [fos], by rw [fos]⟩, ?_⟩
    · intro a ha
      refine ⟨w.perm a, w.vm a, w.rd a (fun h => ha (Or.inr (Or.inr (Or.inl ?_))))⟩
      rw [hsps]; exact h
    · refine hH.frame env p.L p.R p.b p.n p.t (S b) (T b) hinv
        ⟨fun a => ⟨w.perm a, w.vm a⟩, fun a _ ho _ => w.rd a (fun h => ho (hoth a h)), by rw [fos],
          by rw [fos], ?_, ftp⟩
      unfold CpuState.physMemAvail
      first | rw [fos] | skip
  have p1 := post false s1 S1 hi1 hinv1 rfl (fun a h => hst1 a h)
  have p2 := post true s2 S2 hi2 hinv2 lsp.symm (fun a h => hst1 a h)
  have c1 := stop false
  have c2 := stop true
  rw [S1] at c1
  rw [S2] at c2
  refine ⟨T false, T true, tr ++ [], tr ++ [], r1, r2, c1, c2,
    ctTraceEquiv_of_clean (by rw [List.append_nil]; exact hclean), p1.1, p2.1, (), ?_,
    p1.2, p2.2⟩
  -- low equivalence
  have f : ∀ b, (T b).vregs = (S b).vregs ∧ (T b).pstate = (S b).pstate ∧
      (T b).tpidrEl0 = (S b).tpidrEl0 ∧ (T b).os = (S b).os ∧ (T b).sp = (S b).sp ∧
      (T b).pc = (S b).regs.read 30#5 ∧ (T b).dit = (S b).dit ∧ (T b).status = (S b).status ∧
      (T b).fpsr = (S b).fpsr ∧ (T b).exclFails = (S b).exclFails := by
    intro b
    rw [hU]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f1 := f false
  have f2 := f true
  rw [S1] at f1
  rw [S2] at f2
  obtain ⟨v1, ps1, tp1, os1, sp1, pc1, d1, st1, fp1, ex1⟩ := f1
  obtain ⟨v2, ps2, tp2, os2, sp2, pc2, d2, st2, fp2, ex2⟩ := f2
  have w1 := wr false
  have w2 := wr true
  rw [S1] at w1
  rw [S2] at w2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hn : ¬ p.sec.regs i := fun h => hi (Or.inl h)
    have e := lreg i hn
    have e30 := lreg 30#5 hs30
    have e29 : (T false).regs.read i = (S false).regs.read i ∨
        (i = 29#5 ∨ i = 19#5 ∨ i = 30#5) := by
      by_cases c : i = 29#5
      · exact Or.inr (Or.inl c)
      by_cases c' : i = 19#5
      · exact Or.inr (Or.inr (Or.inl c'))
      by_cases c'' : i = 30#5
      · exact Or.inr (Or.inr (Or.inr c''))
      left; rw [hU]; simp only [rd_write]; rw [if_neg c'', if_neg c, if_neg c', if_neg c]
    have gen : ∀ b, (T b).regs.read i = (S b).regs.read i := by
      intro b
      rw [hU]
      simp only [rd_write]
      by_cases c'' : i = 30#5
      · rw [if_pos c'', c'']
      rw [if_neg c'']
      by_cases c : i = 29#5
      · rw [if_pos c, c]
      rw [if_neg c]
      by_cases c' : i = 19#5
      · rw [if_pos c', c']
      rw [if_neg c', if_neg c]
    rw [gen false, gen true, S1, S2]
    exact e
  · intro i hi
    rw [v1, v2]
    exact lvl i (fun h => hi (Or.inl h))
  · exact fun i hi => absurd trivial hi
  · exact fun h => absurd trivial h
  · intro a; rw [w1.perm a, w2.perm a]; exact lperm a
  · intro a; rw [w1.vm a, w2.vm a]; exact lvm a
  · intro a ha
    have ha' : ¬ (p.sec.mem a ∨ stackBelow p.stackLo s1.sp a) := ha
    rw [w1.rd a (fun h => ha' (Or.inr h)), w2.rd a (fun h => ha' (Or.inr h))]
    exact lmem a (fun h => ha' (Or.inl h))
  · rw [sp1, sp2]; exact lsp
  · rw [pc1, pc2]; exact lreg 30#5 hs30
  · rw [tp1, tp2]; exact ltp
  · rw [fp1, fp2]; exact lfpsr
  · rw [d1, d2]; exact ldit
  · rw [ex1, ex2]; exact lexcl
  · rw [st1, st2]; exact lst
  · rw [os1, os2]; exact los

end Q793.Ossl
end

section
/-!
# q771: `OPENSSL_free(u)` of a block — wipe, then tail call into `HeapOk_v2.free`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Ossl

variable {S : Bool → State} {R : Bool → RegFile} {V : Bool → VRegFile} {P : Bool → PState}
variable {M : Bool → Memory} {b : Bool} {pc : BitVec 64}

/-- `mov xd, xm`. -/
theorem ex_mov (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) (St S R V P pc M b)
      = St S (fun b => (R b).write d ((R b).read m)) V P (pc + 4#64) M b := by
  show execLogicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0 (St S R V P pc M b) = _
  have e : ∀ x ps, evalLogical .W64 .ORR 0#64 x ps = (x, none) := by
    intro x ps; simp [evalLogical]
  have z : (St S R V P pc M b).readReg .W64 .xzr = 0#64 := rfl
  unfold execLogicalShift
  simp only [z]
  simp only [CpuState.readReg, rr m hm, shift_zero, e, CpuState.writeReg, wr d _ hd]
  rfl

/-- `mov w1, wzr`. -/
theorem ex_movz1 :
    execInstPure (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0) (St S R V P pc M b)
      = St S (fun b => (R b).write 1#5 0#64) V P (pc + 4#64) M b := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, St, CpuState.readReg,
    CpuState.readReg32, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC]

theorem ex_addsImm (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADDS (.gpr d) (.gpr n) imm false) (St S R V P pc M b)
      = St S (fun b => (R b).write d ((R b).read n + imm.zeroExtend 64)) V
          (fun b => (AddWithCarry64 ((R b).read n) (imm.zeroExtend 64) false).2) (pc + 4#64) M b := by
  show execAddSubImm .W64 .ADDS (.gpr d) (.gpr n) imm false (St S R V P pc M b) = _
  have e : ∀ x y, evalAddSub .W64 .ADDS x y none = (x + y, some (AddWithCarry64 x y false).2) := by
    intro x y; rw [← addWC_add]; rfl
  unfold execAddSubImm
  simp only [CpuState.readReg, rr n hn, e, Bool.false_eq_true, if_false,
    CpuState.writeReg, wr d _ hd]
  rfl

theorem read64_zero (m : Memory) (a : BitVec 64)
    (h : ∀ i, i < 8 → m.read8 (a + BitVec.ofNat 64 i) = 0#8) : m.read64 a = 0#64 := by
  show (m.read8 (a + BitVec.ofNat 64 7) ++ m.read8 (a + BitVec.ofNat 64 6) ++
    m.read8 (a + BitVec.ofNat 64 5) ++ m.read8 (a + BitVec.ofNat 64 4) ++
    m.read8 (a + BitVec.ofNat 64 3) ++ m.read8 (a + BitVec.ofNat 64 2) ++
    m.read8 (a + BitVec.ofNat 64 1) ++ m.read8 (a + BitVec.ofNat 64 0)) = 0#64
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  rfl

variable {k : State → State} {Q : (Bool → State) → Prop}

/-- What the two runs of `OPENSSL_free(u)` have in common at the tail call. -/
structure AtFree (S : Bool → State) (u : BitVec 64) (N : Nat) (U : Bool → State) : Prop where
  pc : ∀ b, (U b).pc = 0x100b318#64
  sp : ∀ b, (U b).sp = (S b).sp
  rest : ∀ b, (U b).tpidrEl0 = (S b).tpidrEl0 ∧ (U b).status = (S b).status ∧
    (U b).dit = (S b).dit ∧ (U b).os = (S b).os ∧ (U b).fpsr = (S b).fpsr ∧
    (U b).exclFails = (S b).exclFails
  mem : ∀ b, Zr (u - 8#64) N (fun _ => True)
    (saveM (S b).mem ((S b).sp - 32#64) ((S b).regs.read 29#5) ((S b).regs.read 30#5)
      ((S b).regs.read 19#5)) (U b).mem
  vregs : ∀ b i, i ≠ 0#5 → (U b).vregs.read i = (S b).vregs.read i
  x0 : ∀ b, (U b).regs.read 0#5 = u - 8#64
  keep : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 →
    i ≠ 8#5 → (U b).regs.read i = (S b).regs.read i

theorem free_exec (S : Bool → State) (hg : Good S)
    (hpc : ∀ b, (S b).pc = 0x1006198#64) (sp u : BitVec 64) (req : Nat)
    (hal : sp.toNat % 16 = 0) (hsp : ∀ b, (S b).sp = sp) (h32 : 32 ≤ sp.toNat)
    (hrw : ∀ b, RwN (S b).mem (sp - 32#64) 32)
    (hra : ∀ ra, (∃ b, ra = (S b).regs.read 30#5) →
      (ra.toNat < 0x100d800 ∨ 0x100d904 ≤ ra.toNat) ∧
      (ra.toNat < 0x1006198 ∨ 0x10061ec ≤ ra.toNat))
    (h0 : ∀ b, (S b).regs.read 0#5 = u) (hu : u ≠ 0#64)
    (hN : (u - 8#64).toNat + (req + 8) ≤ 2 ^ 48)
    (hblk : ∀ b, RwN (S b).mem (u - 8#64) (req + 8))
    (A : BitVec 64 → Prop) (hfr : InSet A (sp - 32#64) 32)
    (hAblk : ∀ a, A a → ¬ InRange (u - 8#64) (req + 8) a)
    (hAgot : ∀ a, A a → ¬ InRange 0x100fe38#64 8 a)
    (hlen : ∀ b, (S b).mem.read64 (u - 8#64) = BitVec.ofNat 64 req)
    (hgot : ∀ b, RwN (S b).mem 0x100fe38#64 8)
    (hhook : ∀ b i, i < 8 → (S b).mem.read8 (0x100fe38#64 + BitVec.ofNat 64 i) = 0#8)
    (h : ∀ U, AtFree S u (req + 8) U → Reach k S U Q) :
    Reach k S S Q := by
  have hraA : ∀ b, ((S b).regs.read 30#5).toNat < 0x100d800 ∨
      0x100d904 ≤ ((S b).regs.read 30#5).toNat := fun b => (hra _ ⟨b, rfl⟩).1
  have hraB : ∀ b, ((S b).regs.read 30).toNat < 0x1006198 ∨
      0x10061ec ≤ ((S b).regs.read 30).toNat := fun b => (hra _ ⟨b, rfl⟩).2
  have hne : ∀ (pc : BitVec 64), 0x1006198 ≤ pc.toNat ∧ pc.toNat < 0x10061ec →
      ∀ b, pc ≠ (S b).regs.read 30 := fun pc hp b => ne_pre (hraB b) hp
  refine prologue S hg hpc (fun b => by rw [hsp b]; exact hal) sp hsp (by omega) hrw hraB ?_
  obtain ⟨spa, hspa⟩ : ∃ spa, spa = sp - 32#64 := ⟨_, rfl⟩
  rw [← hspa]
  obtain ⟨T, hT⟩ : ∃ T : Bool → State, T = fun b => { S b with sp := spa } := ⟨_, rfl⟩
  obtain ⟨M0, hM⟩ : ∃ M : Bool → Memory, M = fun b => saveM (S b).mem spa ((S b).regs.read 29#5)
      ((S b).regs.read 30#5) ((S b).regs.read 19#5) := ⟨_, rfl⟩
  have hrw' : ∀ b, RwN (S b).mem spa 32 := fun b => hspa ▸ hrw b
  have w0 : ∀ b, Wrote A (S b).mem (M0 b) := by
    intro b
    rw [hM]
    exact saveM_wrote _ _ _ (hspa ▸ hfr) (hrw' b)
  have hc0 : ∀ b, Code (M0 b) := fun b => by rw [hM]; exact saveM_code _ _ _ (hg b).1 (hrw' b)
  have hN64 : req + 8 < 2 ^ 64 := by omega
  have p8 : (u - 8#64) + BitVec.ofNat 64 0 = u - 8#64 := BitVec.add_zero _
  have hblk0 : ∀ b, RwN (M0 b) (u - 8#64) (req + 8) := fun b => (w0 b).rwN (hblk b)
  have hgot0 : ∀ b, RwN (M0 b) 0x100fe38#64 8 := fun b => (w0 b).rwN (hgot b)
  have hpre0 : ∀ b, (M0 b).read64 (u - 8#64) = BitVec.ofNat 64 req := by
    intro b
    rw [← hlen b]
    refine read64_congr (P := InRange (u - 8#64) (req + 8))
      (fun a ha => (w0 b).rd a (fun hA => hAblk a hA ha)) _ (fun i hi => ?_)
    exact inRange_add _ _ i (by omega) (by omega)
  have h8 : ∀ b, (M0 b).read64 0x100fe38#64 = 0#64 := by
    intro b
    refine read64_zero _ _ (fun i hi => ?_)
    rw [(w0 b).rd _ (fun hA => hAgot _ hA (inRange_add _ 8 i (by decide) hi))]
    exact hhook b i hi
  have goodT : ∀ (pc : BitVec 64) (R : Bool → RegFile), Good (fun b => { T b with
      regs := R b, mem := M0 b, pc := pc }) := fun pc R b => by
    rw [hT]; exact ⟨hc0 b, (hg b).2.1, (hg b).2.2⟩
  have gT : Good T := fun b => by rw [hT]; exact hg b
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (S b).regs.write 29#5 spa := ⟨_, rfl⟩
  suffices hh : Reach k S (St T R1 (fun b => (S b).vregs) (fun b => (S b).pstate) 0x10061a4#64 M0) Q by
    rw [hR1, hM, hT] at hh
    exact hh
  have r10 : ∀ b, (R1 b).read 0#5 = u := fun b => by
    rw [hR1]; simp only [rd_write]
    simp (config := { decide := true }) only [if_false]
    exact h0 b
  -- cbz x0
  refine stA 0x10061a4#64 20900 _ 0x10061a8#64 R1 (fun b => (S b).vregs) (fun b => (S b).pstate)
    (show decode (word 20900) = some (.cbz .W64 false (.gpr 0#5) 0x14#64) from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => ?_) ?_
  · have e : (St T R1 (fun b => (S b).vregs) (fun b => (S b).pstate) 0x10061a4#64 M0 b).readReg
        .W64 (.gpr 0#5) = u := by
      show (St T R1 _ _ _ M0 b).readReg64 (.gpr 0#5) = u
      rw [rr 0#5 rfl, r10 b]
    have e' : (u == 0#64) = false := beq_eq_false_iff_ne.mpr hu
    simp only [execInstPure, e, e', Bool.false_eq_true, if_false]
    rfl
  -- adrp x8
  obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => (R1 b).write 8#5 0x100f000#64 :=
    ⟨_, rfl⟩
  refine stA 0x10061a8#64 20904 _ 0x10061ac#64 R2 (fun b => (S b).vregs) (fun b => (S b).pstate)
    (show decode (word 20904) = some (.adr true (.gpr 8#5) 0x9000#64) from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by
      rw [exec_adrp _ 8#5 0x9000#64 0x10061a8#64 0x100f000#64 rfl rfl (by decide), hR2]
      rfl) ?_
  have r28 : ∀ b, (R2 b).read 8#5 = 0x100f000#64 := fun b => by
    rw [hR2]; simp only [rd_write, if_true]
  have r20 : ∀ b, (R2 b).read 0#5 = u := fun b => by
    rw [hR2]; simp only [rd_write]
    simp (config := { decide := true }) only [if_false]
    exact r10 b
  -- ldr x8, [x8, #0xe38]
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b => (R2 b).write 8#5 0#64 := ⟨_, rfl⟩
  refine stepLdr 0x10061ac#64 20908 .W64 .X64 8#5 (.Offset (.gpr 8#5) 0xe38#64) 0x100fe38#64
    (fun _ => 0#64) rfl rfl (by decide) (by decide) rfl
    (goodSt gT _ hc0) (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) hgot0
    (fun b => h8 b) ?_
  · exact (eaOff (n := 8#5) rfl (r28 b) rfl)
  show Reach k S (St T (fun b => (R2 b).write 8#5 0#64) (fun b => (S b).vregs)
    (fun b => (S b).pstate) 0x10061b0#64 M0) Q
  rw [← hR3]
  have r38 : ∀ b, (R3 b).read 8#5 = 0#64 := fun b => by
    rw [hR3]; simp only [rd_write, if_true]
  have r30 : ∀ b, (R3 b).read 0#5 = u := fun b => by
    rw [hR3]; simp only [rd_write]
    simp (config := { decide := true }) only [if_false]
    exact r20 b
  -- cbz x8
  refine stA 0x10061b0#64 20912 _ 0x10061c4#64 R3 (fun b => (S b).vregs) (fun b => (S b).pstate)
    (show decode (word 20912) = some (.cbz .W64 false (.gpr 8#5) 0x14#64) from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => ?_) ?_
  · have e : (St T R3 (fun b => (S b).vregs) (fun b => (S b).pstate) 0x10061b0#64 M0 b).readReg
        .W64 (.gpr 8#5) = 0#64 := by
      show (St T R3 _ _ _ M0 b).readReg64 (.gpr 8#5) = 0#64
      rw [rr 8#5 rfl, r38 b]
    simp only [execInstPure, e]
    rfl
  -- ldr x8, [x0, #-8]!
  obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile,
    R4 = fun b => ((R3 b).write 0#5 (u - 8#64)).write 8#5 (BitVec.ofNat 64 req) := ⟨_, rfl⟩
  have hcr : ∀ b, (M0 b).canRead (u - 8#64) 8 = true :=
    fun b => canRead_rw (fun i hi => hblk0 b i (by omega))
  have hea : ∀ b, evalAddrMode (St T R3 (fun b => (S b).vregs) (fun b => (S b).pstate)
      0x10061c4#64 M0 b) (.PreIndex (.gpr 0#5) 0xfffffffffffffff8#64)
      = (u - 8#64, some (.gpr 0#5, u - 8#64)) := by
    intro b
    have : (St T R3 (fun b => (S b).vregs) (fun b => (S b).pstate)
        0x10061c4#64 M0 b).readReg64 (.gpr 0#5) + 0xfffffffffffffff8#64 = u - 8#64 := by
      rw [rr 0#5 rfl, r30 b, BitVec.sub_eq_add_neg]; rfl
    simp only [evalAddrMode, this]
  refine step 0x10061c4#64 20932 (.ldr .W64 .X64 false (.gpr 8#5)
      (.PreIndex (.gpr 0#5) 0xfffffffffffffff8#64)) [.memRead (u - 8#64) 8]
    (fun b _ => St T R4 (fun b => (S b).vregs) (fun b => (S b).pstate) 0x10061c8#64 M0 b)
    rfl rfl (by decide) (by decide) (by simp) (goodSt gT _ hc0) (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · have hm : (St T R3 (fun b => (S b).vregs) (fun b => (S b).pstate) 0x10061c4#64 M0 b).mem
        = M0 b := rfl
    have hal' : checkAddrSPAligned (St T R3 (fun b => (S b).vregs) (fun b => (S b).pstate)
        0x10061c4#64 M0 b) (.PreIndex (.gpr 0#5) 0xfffffffffffffff8#64) = true := rfl
    have hv : (M0 b).readSized .X64 false (u - 8#64) = BitVec.ofNat 64 req := hpre0 b
    show execLdr .W64 .X64 false (.gpr 8#5) (.PreIndex (.gpr 0#5) 0xfffffffffffffff8#64) _ = _
    unfold execLdr
    simp only [hal', hea b, hm, MemWidth.bytes, hcr b, hv, Bool.not_true, Bool.false_eq_true,
      if_false, wr 0#5 _ rfl, CpuState.writeReg, wr 8#5 _ rfl]
    rw [hR4]; rfl
  · have hd : (St T R3 (fun b => (S b).vregs) (fun b => (S b).pstate) 0x10061c4#64 M0 b).dit
        = true := (gT b).2.2
    exact eff_ldr _ _ .W64 .X64 _ _ (u - 8#64) hd rfl (by rw [hea b]) (hcr b)
  have r48 : ∀ b, (R4 b).read 8#5 = BitVec.ofNat 64 req := fun b => by
    rw [hR4]; simp only [rd_write, if_true]
  have r40 : ∀ b, (R4 b).read 0#5 = u - 8#64 := fun b => by
    rw [hR4]; simp only [rd_write]
    simp (config := { decide := true }) only [if_true, if_false]
  -- adds x2, x8, #8
  obtain ⟨R5, hR5⟩ : ∃ R5 : Bool → RegFile,
    R5 = fun b => (R4 b).write 2#5 (BitVec.ofNat 64 (req + 8)) := ⟨_, rfl⟩
  obtain ⟨fl, hfl⟩ : ∃ fl : PState, fl = (AddWithCarry64 (BitVec.ofNat 64 req) 8#64 false).2 :=
    ⟨_, rfl⟩
  refine stA 0x10061c8#64 20936 _ 0x10061cc#64 R5 (fun b => (S b).vregs) (fun _ => fl)
    (show decode (word 20936) = some (.addSubImm .W64 .ADDS (.gpr 2#5) (.gpr 8#5) 0x008#12 false)
      from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by
      rw [ex_addsImm 2#5 8#5 _ rfl rfl, hR5, hfl]
      have z : (0x008#12).zeroExtend 64 = 8#64 := rfl
      have z' : BitVec.ofNat 64 req + 8#64 = BitVec.ofNat 64 (req + 8) := by
        rw [BitVec.ofNat_add]
      simp only [St, r48 b, z, z']
      rfl) ?_
  have hz : ConditionHolds .EQ fl = false := by
    have : fl.z = ((BitVec.ofNat 64 req + 8#64) == 0#64) := by
      rw [hfl, ← addWC_add]; rfl
    show fl.z = false
    rw [this, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  -- b.eq
  refine stA 0x10061cc#64 20940 _ 0x10061d0#64 R5 (fun b => (S b).vregs) (fun _ => fl)
    (show decode (word 20940) = some (.bCond .EQ 0x14#64) from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by rw [ex_bcond, hz]; rfl) ?_
  -- mov w1, wzr
  obtain ⟨R6, hR6⟩ : ∃ R6 : Bool → RegFile, R6 = fun b => (R5 b).write 1#5 0#64 := ⟨_, rfl⟩
  refine stA 0x10061d0#64 20944 _ 0x10061d4#64 R6 (fun b => (S b).vregs) (fun _ => fl)
    (show decode (word 20944) = some (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
      from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by rw [ex_movz1, hR6]; rfl) ?_
  have r60 : ∀ b, (R6 b).read 0#5 = u - 8#64 := fun b => by
    rw [hR6, hR5]; simp only [rd_write]
    simp (config := { decide := true }) only [if_false]
    exact r40 b
  -- mov x19, x0
  obtain ⟨R7, hR7⟩ : ∃ R7 : Bool → RegFile, R7 = fun b => (R6 b).write 19#5 (u - 8#64) :=
    ⟨_, rfl⟩
  refine stA 0x10061d4#64 20948 _ 0x10061d8#64 R7 (fun b => (S b).vregs) (fun _ => fl)
    (show decode (word 20948) = some (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
      from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by rw [ex_mov 19#5 0#5 rfl rfl, hR7]; simp only [St, r60 b]; rfl) ?_
  -- bl memset
  obtain ⟨R8, hR8⟩ : ∃ R8 : Bool → RegFile, R8 = fun b => (R7 b).write 30#5 0x10061dc#64 :=
    ⟨_, rfl⟩
  refine stA 0x10061d8#64 20952 _ 0x100d800#64 R8 (fun b => (S b).vregs) (fun _ => fl)
    (show decode (word 20952) = some (.bl 0x7628#64) from rfl)
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by
      show ((St T R7 (fun b => (S b).vregs) (fun _ => fl) 0x10061d8#64 M0 b).writeReg64 (.gpr 30#5)
        0x10061dc#64).setPC 0x100d800#64 = _
      rw [wr 30#5 _ rfl, hR8]; rfl) ?_
  have r80 : ∀ b, (R8 b).read 0#5 = u - 8#64 := fun b => by
    rw [hR8, hR7]; simp only [rd_write]
    simp (config := { decide := true }) only [if_false]
    exact r60 b
  have r81 : ∀ b, (R8 b).read 1#5 = 0#64 := fun b => by
    rw [hR8, hR7, hR6]; simp only [rd_write]
    simp (config := { decide := true }) only [if_true, if_false]
  have r82 : ∀ b, (R8 b).read 2#5 = BitVec.ofNat 64 (req + 8) := fun b => by
    rw [hR8, hR7, hR6, hR5]; simp only [rd_write]
    simp (config := { decide := true }) only [if_true, if_false]
  have r830 : ∀ b, (R8 b).read 30#5 = 0x10061dc#64 := fun b => by
    rw [hR8]; simp only [rd_write, if_true]
  have r819 : ∀ b, (R8 b).read 19#5 = u - 8#64 := fun b => by
    rw [hR8, hR7]; simp only [rd_write]
    simp (config := { decide := true }) only [if_true, if_false]
  have keep8 : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 8#5 → i ≠ 19#5 → i ≠ 29#5 →
      i ≠ 30#5 → (R8 b).read i = (S b).regs.read i := by
    intro b i n0 n1 n2 n8 n19 n29 n30
    rw [hR8, hR7, hR6, hR5, hR4, hR3, hR2, hR1]
    simp only [rd_write, if_neg n0, if_neg n1, if_neg n2, if_neg n8, if_neg n19, if_neg n29,
      if_neg n30]
  refine memset_exec (S := T) (s₀ := S) gT (u - 8#64) (req + 8) (by omega) hN hraA 0x10061dc#64 R8
    (M0 := M0) r80 r81 r82 r830 hc0 hblk0 ?_
  intro R' V' P' M' hK hV hZ
  have hz' : ∀ b, Code (M' b) := fun b => (hZ b).code (hblk0 b) (hc0 b)
  have k19 : ∀ b, (R' b).read 19#5 = u - 8#64 := fun b => by
    rw [hK b 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r819 b
  -- mov x0, x19
  obtain ⟨R9, hR9⟩ : ∃ R9 : Bool → RegFile, R9 = fun b => (R' b).write 0#5 (u - 8#64) := ⟨_, rfl⟩
  refine stA 0x10061dc#64 20956 _ 0x10061e0#64 R9 V' P'
    (show decode (word 20956) = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)
      from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hz' (hne _ (by decide))
    (fun b => by rw [ex_mov 0#5 19#5 rfl rfl, hR9]; simp only [St, k19 b]; rfl) ?_
  -- epilogue
  have stk : ∀ b, RwN (M' b) spa 32 := fun b =>
    (hZ b).wrote.rwN ((w0 b).rwN (hrw' b))
  have rd : ∀ b o, o + 8 ≤ 32 → (M' b).read64 (spa + BitVec.ofNat 64 o)
      = (M0 b).read64 (spa + BitVec.ofNat 64 o) := by
    intro b o ho
    refine read64_congr (P := A) (fun a ha => (hZ b).wrote.rd a (hAblk a ha)) _ (fun i hi => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hspa ▸ hfr) _ (by omega)
  have e00 : spa + BitVec.ofNat 64 0 = spa := BitVec.add_zero _
  have sv := fun b => saveM_read (S b).mem spa ((S b).regs.read 29#5) ((S b).regs.read 30#5)
    ((S b).regs.read 19#5)
  have hspa16 : spa.toNat % 16 = 0 := by
    have : spa = sp + 0xffffffffffffffe0#64 := by rw [hspa]; bv_omega
    rw [this, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  refine epilogue S (St T R9 V' P' 0x10061e0#64 M') (goodSt gT _ hz') 20960 0x10061e0#64 rfl rfl
    rfl (by decide) (by decide) (fun _ => rfl) (hne _ (by decide)) (hne _ (by decide)) spa
    (fun b => by rw [hT]; rfl) hspa16 stk
    (fun b => Nat.le_of_eq (by rw [hsp b, hspa, BitVec.sub_add_cancel])) (by unfold InMain; decide) (by unfold InMain; decide)
    (fun b => (S b).regs.read 29#5) (fun b => (S b).regs.read 30#5)
    (fun b => (S b).regs.read 19#5)
    (fun b => by
      show (M' b).read64 spa = _
      have := rd b 0 (by omega)
      rw [e00] at this
      rw [this, hM]; exact (sv b).1)
    (fun b => by
      show (M' b).read64 (spa + 8#64) = _
      rw [rd b 8 (by omega), hM]; exact (sv b).2.1)
    (fun b => by
      show (M' b).read64 (spa + 16#64) = _
      rw [rd b 16 (by omega), hM]; exact (sv b).2.2) ?_
  dsimp only [BitVec.reduceAdd]
  -- b free
  obtain ⟨U, hU⟩ : ∃ U : Bool → State, U = fun b => { S b with
      regs := (((R9 b).write 19#5 ((S b).regs.read 19#5)).write 29#5
        ((S b).regs.read 29#5)).write 30#5 ((S b).regs.read 30#5),
      vregs := V' b, pstate := P' b, mem := M' b, pc := 0x100b318#64 } := ⟨_, rfl⟩
  have esp : ∀ b, spa + 32#64 = (S b).sp := fun b => by rw [hsp b, hspa, BitVec.sub_add_cancel]
  refine stepA 0x10061e8#64 20968 (.b 0x5130#64) (fun b _ => U b) rfl rfl (by decide) (by decide)
    (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [hT]; exact ⟨hz' b, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) (h U ?_)
    (hspf := fun b _ => by rw [hU]; exact Nat.le_refl _)
  · simp only [execInstPure, CpuState.setPC, hU, hT, St, esp b]
    rfl
  have ur : ∀ b (i : BitVec 5), i ≠ 19#5 → i ≠ 29#5 → i ≠ 30#5 → (U b).regs.read i
      = (R9 b).read i := by
    intro b i n19 n29 n30
    rw [hU]
    simp only [rd_write, if_neg n19, if_neg n29, if_neg n30]
  refine ⟨fun b => by rw [hU], fun b => by rw [hU], fun b => by
    rw [hU]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun b => ?_, fun b i hi => ?_, fun b => ?_,
    fun b i n0 n1 n2 n3 n4 n5 n8 => ?_⟩
  · have e : (U b).mem = M' b := by rw [hU]
    have em : saveM (S b).mem ((S b).sp - 32#64) ((S b).regs.read 29#5) ((S b).regs.read 30#5)
        ((S b).regs.read 19#5) = M0 b := by rw [hM, hsp b, hspa]
    rw [e, em]; exact hZ b
  · have e : (U b).vregs = V' b := by rw [hU]
    rw [e]; exact hV b i hi
  · rw [ur b _ (by decide) (by decide) (by decide), hR9]
    simp only [rd_write, if_true]
  · by_cases c30 : i = 30#5
    · rw [hU, c30]; simp only [rd_write, if_true]
    by_cases c29 : i = 29#5
    · rw [hU, c29]; simp only [rd_write]
      simp (config := { decide := true }) only [if_true, if_false]
    by_cases c19 : i = 19#5
    · rw [hU, c19]; simp only [rd_write]
      simp (config := { decide := true }) only [if_true, if_false]
    rw [ur b i c19 c29 c30, hR9]
    simp only [rd_write, if_neg n0]
    rw [hK b i n1 n2 n3 n4 n5]
    exact keep8 b i n0 n1 n2 n8 c19 c29 c30

end Q793.Ossl
end

section
/-!
# q771: `OsslOk.free` from `HeapOk_v2` — the contract, and the tail call into `free`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Ossl

theorem ossl_free (k : State → State)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) Inv) (env : HeapEnv) :
    CtCall (kernelProgram k) osslFreeAddr
      (fun p s => OsslCallPre Inv env p s ∧
        OsslBlock p.L p.idx s (s.regs.read 0) p.req ∧
        ∀ a, OsslPrefix (s.regs.read 0) a → ¬ p.sec.mem a)
      (fun p => p.sec)
      (fun p s₀ _ => (heapSecOut p s₀).minusMem
        (fun a => ∃ e, blockAt p.L p.idx = some e ∧ InRange e.1 e.2 a))
      (fun p s₀ s => ∃ e, blockAt p.L p.idx = some e ∧
        HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
        Inv env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
          (p.t + mapByteCost e.2) s) := by
  unfold CtCall
  refine Q793.ctCallOut_of_nruns k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨henv1, hdit1, hal1, hra1, ⟨hcp1, hhk1, hhs, hlo1, hle1, hstk1⟩, hbl1, hpre1⟩ := h1
  obtain ⟨henv2, hdit2, -, hra2, ⟨hcp2, hhk2, -, -, -, hstk2⟩, hbl2, -⟩ := h2
  obtain ⟨hinv1, hsec1, hs0, hs30, hlob1, hst1⟩ := hcp1
  obtain ⟨hinv2, -, -, -, -, hst2⟩ := hcp2
  have hlow' := hlow
  obtain ⟨lreg, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hlow
  obtain ⟨S, hS⟩ : ∃ S : Bool → State, S = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have S1 : S false = s1 := by rw [hS]; rfl
  have S2 : S true = s2 := by rw [hS]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (S b) := by
    intro P a c b; cases b
    · rw [S1]; exact a
    · rw [S2]; exact c
  have good : Good S := by
    intro b; cases b
    · rw [S1]; exact ⟨code_of_loaded hi1, hrun1, hdit1⟩
    · rw [S2]; exact ⟨code_of_loaded hi2, lst ▸ hrun1, hdit2⟩
  -- the block
  obtain ⟨u, hu⟩ : ∃ u, u = s1.regs.read 0#5 := ⟨_, rfl⟩
  have hu1 : s1.regs.read 0#5 = u := hu.symm
  have hu2 : s2.regs.read 0#5 = u := (lreg 0#5 hs0).symm.trans hu1
  have b1 : blockAt p.L p.idx = some (u - 8#64, p.req + 8) := by rw [hu]; exact hbl1.1
  have mem : (u - 8#64, p.req + 8) ∈ p.L := List.mem_of_getElem? b1
  have live1 := (hH.live env p.L p.R p.b p.n p.t s1 hinv1).2 _ mem
  have live2 := (hH.live env p.L p.R p.b p.n p.t s2 hinv2).2 _ mem
  simp only [] at live1 live2
  have hN := live1.1
  have inL : ∀ a, InRange (u - 8#64) (p.req + 8) a → InLive p.L a := fun a h => ⟨_, mem, h⟩
  have unz : u ≠ 0#64 := by
    intro e
    rw [e] at hN
    have : (0#64 - 8#64 : BitVec 64).toNat = 2 ^ 64 - 8 := by decide
    omega
  have hlo : p.stackLo.toNat + 32 ≤ s1.sp.toNat := by
    unfold osslStackNeed heapStackNeed at hlo1; omega
  obtain ⟨A, hA⟩ : ∃ A : BitVec 64 → Prop, A = stackBelow p.stackLo s1.sp := ⟨_, rfl⟩
  have hfr : InSet A (s1.sp - 32#64) 32 := hA ▸ frame_in _ _ hlo
  have hAo : ∀ a, A a → env.others a := fun a h => hst1 a (hA ▸ h)
  have hAimg : ∀ a, A a → ¬ InImage a := fun a h => (hstk1 a (hA ▸ h)).2
  have hAblk : ∀ a, A a → ¬ InRange (u - 8#64) (p.req + 8) a :=
    fun a h c => (live1.2 a c).2.1 (hAo a h)
  have hgotIn : ∀ a, InRange 0x100fe38#64 8 a → InGot a ∧ OsslHookBytes a := by
    intro a h
    unfold InRange at h
    have e : (0x100fe38#64 : BitVec 64).toNat = 0x100fe38 := rfl
    rw [e] at h
    refine ⟨?_, ?_⟩
    · show 0x100fe10 ≤ a.toNat ∧ a.toNat < 0x100fe10 + 0x68
      omega
    · show 0x100fe30 ≤ a.toNat ∧ a.toNat < 0x100fe30 + 16
      omega
  have hAgot : ∀ a, A a → ¬ InRange 0x100fe38#64 8 a :=
    fun a h c => hAimg a h (got_image (hgotIn a c).1)
  have hAstk : ∀ b a, A a → IsRw (S b).mem a := by
    intro b a ha
    cases b
    · rw [S1]; exact (hstk1 a (hA ▸ ha)).1
    · rw [S2]; exact (hstk2 a (by rw [← lsp, ← hA]; exact ha)).1
  have hrw : ∀ b, RwN (S b).mem (s1.sp - 32#64) 32 := fun b i hi => hAstk b _ (hfr i hi)
  have hblk : ∀ b, RwN (S b).mem (u - 8#64) (p.req + 8) := by
    intro b i hi
    have r : InRange (u - 8#64) (p.req + 8) (u - 8#64 + BitVec.ofNat 64 i) :=
      inRange_add _ _ i (by omega) hi
    cases b
    · rw [S1]; exact (live1.2 _ r).1
    · rw [S2]; exact (live2.2 _ r).1
  have hlen : ∀ b, (S b).mem.read64 (u - 8#64) = BitVec.ofNat 64 p.req := by
    have go : ∀ s : State, readLe s.mem (u - 8#64) 8 = p.req →
        s.mem.read64 (u - 8#64) = BitVec.ofNat 64 p.req := by
      intro s h
      rw [← readLe_read64] at h
      rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact both (P := fun s => s.mem.read64 (u - 8#64) = BitVec.ofNat 64 p.req)
      (go s1 (hu ▸ hbl1.2)) (go s2 (hu2 ▸ hbl2.2))
  have hgot : ∀ b, RwN (S b).mem 0x100fe38#64 8 := by
    have go : ∀ s : State, ImageLoaded s → RwN s.mem 0x100fe38#64 8 := by
      intro s hi i hlt
      have h := hi.2 (0x28 + i) (by show 0x28 + i < 0x68; omega)
      have e : gotAddr + BitVec.ofNat 64 (0x28 + i) = 0x100fe38#64 + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
      rw [e] at h
      exact ⟨h.1, h.2.1⟩
    exact both (P := fun s => RwN s.mem 0x100fe38#64 8) (go s1 hi1) (go s2 hi2)
  have hhook : ∀ b i, i < 8 → (S b).mem.read8 (0x100fe38#64 + BitVec.ofNat 64 i) = 0#8 := by
    have go : ∀ s : State, OsslHooksOff s → ∀ i, i < 8 →
        s.mem.read8 (0x100fe38#64 + BitVec.ofNat 64 i) = 0#8 :=
      fun s h i hi => (h _ (hgotIn _ (inRange_add _ 8 i (by decide) hi)).2).2
    exact both (P := fun s => ∀ i, i < 8 → s.mem.read8 (0x100fe38#64 + BitVec.ofNat 64 i) = 0#8)
      (go s1 hhk1) (go s2 hhk2)
  have hsp : ∀ b, (S b).sp = s1.sp := both (P := fun s => s.sp = s1.sp) rfl lsp.symm
  have hraS : ∀ ra, (∃ b, ra = (S b).regs.read 30#5) → ra ∈ returnSites osslFreeAddr := by
    rintro ra ⟨b, rfl⟩
    exact both (P := fun s => s.regs.read 30#5 ∈ returnSites osslFreeAddr) hra1 hra2 b
  have run : Reach k S S (AtFree S u (p.req + 8)) :=
    free_exec S good (both (P := fun s => s.pc = 0x1006198#64) hpc1 (lpc ▸ hpc1)) s1.sp u p.req
      hal1 hsp (by unfold osslStackNeed heapStackNeed at hlo1; omega) hrw
      (fun ra h => ⟨(returnSites_ossl _ (hraS _ h)).1, (returnSites_ossl _ (hraS _ h)).2.1⟩)
      (both (P := fun s => s.regs.read 0#5 = u) hu1 hu2) unz hN hblk A hfr hAblk hAgot hlen hgot
      hhook (fun U hU => Reach.done hU)
  obtain ⟨tr, T, hpath, hclean, hat⟩ := run (fun _ => Nat.le_refl _)
  -- the callee's public parameter
  obtain ⟨sec', hsec'⟩ : ∃ sec' : Secrets, sec' =
      { regs := fun i => p.sec.regs i ∨ (i.toNat ≤ 18 ∧ ¬ i = 0#5),
        vlo := fun i => p.sec.vlo i ∨ i = 0#5,
        vhi := fun i => p.sec.vhi i ∨ i = 0#5,
        flags := True,
        mem := fun a => (p.sec.mem a ∨ A a) ∧ ¬ InRange (u - 8#64) (p.req + 8) a } := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : HeapArgs, p' = { p with sec := sec' } := ⟨_, rfl⟩
  have ra30 : ∀ b, (T b).regs.read 30 = (S b).regs.read 30 := fun b =>
    hat.keep b 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have raS : ∀ b, (S b).regs.read 30#5 ∈ returnSites osslFreeAddr := fun b => hraS _ ⟨b, rfl⟩
  -- the writes up to the tail call
  have wr : ∀ b, Wrote (fun a => A a ∨ InRange (u - 8#64) (p.req + 8) a) (S b).mem (T b).mem := by
    intro b
    have w1 := saveM_wrote (A := A) ((S b).regs.read 29#5) ((S b).regs.read 30#5)
      ((S b).regs.read 19#5) hfr (hrw b)
    have w2 := (hat.mem b).wrote
    rw [hsp b] at w2
    exact (w1.mono (fun _ h => Or.inl h)).trans (w2.mono (fun _ h => Or.inr h))
  have zero : ∀ b a, InRange (u - 8#64) (p.req + 8) a → (T b).mem.read8 a = 0#8 := by
    intro b a ha
    unfold InRange at ha
    have := (hat.mem b).zero (a.toNat - (u - 8#64).toNat) (by omega) trivial
    have e : u - 8#64 + BitVec.ofNat 64 (a.toNat - (u - 8#64).toNat) = a := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_of _ _ (by have := a.isLt; omega)]
      omega
    rwa [e] at this
  have iml : ∀ b, ImageLoaded (S b) → (∀ a, A a → ¬ InGot a) → ImageLoaded (T b) := by
    intro b hi hres
    have blk : ∀ a, InRange (u - 8#64) (p.req + 8) a → ¬ InImage a ∧ IsRw (S b).mem a := by
      intro a h
      refine ⟨(live1.2 a h).2.2, ?_⟩
      exact rw_inRange (hblk b) a h
    refine imageLoaded_wrote hi (wr b) (fun a ha g => ?_) ?_
    · rcases ha with ha | ha
      · exact hres a ha g
      · refine (blk a ha).1 ?_
        unfold InGot gotAddr gotLen at g
        show 0x1000000 ≤ a.toNat ∧ a.toNat < 0x1000000 + 0x12000
        have e : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
        rw [e] at g
        omega
    · intro r hr hfr' i hlt ha
      rcases ha with ha | ha
      · have a1 := (hi.1 r hr hfr' i hlt).1
        rw [(hAstk b _ ha).1] at a1
        rw [← Option.some.inj a1] at hfr'
        exact absurd hfr' (by decide)
      · exact (blk _ ha).1 (frozenSeg_image r hr hfr' i hlt)
  have hgotA : ∀ a, A a → ¬ InGot a := fun a h g => hAimg a h (got_image g)
  have iT : ∀ b, ImageLoaded (T b) := by
    intro b
    refine iml b ?_ hgotA
    exact both (P := ImageLoaded) hi1 hi2 b
  -- the callee's precondition
  have preT : ∀ b (s : State), S b = s → Inv env p.L p.R p.b p.n p.t s →
      (∀ a, A a → IsRw s.mem a) → EnvOk s →
      (∀ e, e = (u - 8#64, p.req + 8) → blockAt p.L p.idx = some e) →
      s.dit = true → s.sp = s1.sp → s1.sp.toNat % 16 = 0 →
      EnvOk (T b) ∧
      (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧ (T b).regs.read 30 ∈ returnSites freeAddr ∧
        (HeapCallPre Inv env p' (T b) ∧
          ∃ e, blockAt p'.L p'.idx = some e ∧ (T b).regs.read 0 = e.1 ∧
            ∀ a, InRange e.1 e.2 a → ¬ p'.sec.mem a) := by
    intro b s e hinv hres henv hbl hd hsps hal
    subst e
    have r := hat.rest b
    have w := wr b
    have hspT : (T b).sp = s1.sp := (hat.sp b).trans hsps
    have img : ∀ a, InVmlock a → InImage a := fun a ha => by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢; omega
    refine ⟨⟨r.1.trans henv.1, fun a ha => isRw_congr ⟨w.perm a, w.vm a⟩ (henv.2.1 a ha),
      fun a ha => (w.rd a (fun h' => by
        rcases h' with h' | h'
        · exact hAimg a h' (img a ha)
        · exact (live1.2 a h').2.2 (img a ha))).trans (henv.2.2 a ha)⟩,
      r.2.2.1.trans hd, by rw [hspT]; exact hal, ?_, ?_⟩
    · show (T b).regs.read 30 ∈ returnSites freeAddr
      rw [ra30 b]
      exact (returnSites_ossl _ (raS b)).2.2.2
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (u - 8#64, p.req + 8), ?_, hat.x0 b, ?_⟩
    · rw [hp']
      refine hH.frame env p.L p.R p.b p.n p.t (S b) (T b) hinv
        ⟨fun a => ⟨w.perm a, w.vm a⟩, fun a hl ho _ => w.rd a (fun h => ?_), by rw [r.2.2.2.1],
          by rw [r.2.2.2.1], ?_, r.1⟩
      · rcases h with h | h
        · exact ho (hAo a h)
        · exact hl (inL a h)
      unfold CpuState.physMemAvail
      first | rw [r.2.2.2.1] | skip
    · intro a ha
      rw [hp', hsec'] at ha
      rcases ha.1 with h | h
      · rw [hp']; exact hsec1 a h
      · exact Or.inr (hAo a h)
    · rw [hp', hsec']
      rintro (h | h)
      · exact hs0 h
      · exact h.2 rfl
    · rw [hp', hsec']
      rintro (h | h)
      · exact hs30 h
      · exact absurd h.1 (by decide)
    · rw [hp']
      unfold StackOk
      rw [hspT]
      refine ⟨?_, hle1, fun a ha => ?_⟩
      · show p.stackLo.toNat + heapStackNeed ≤ s1.sp.toNat
        unfold osslStackNeed heapStackNeed at hlo1; unfold heapStackNeed; omega
      exact ⟨isRw_congr ⟨w.perm a, w.vm a⟩ (hres a (hA ▸ ha)), hAimg a (hA ▸ ha)⟩
    · intro a ha
      rw [hp', hspT] at ha
      exact hAo a (hA ▸ ha)
    · rw [hp']; exact hbl _ rfl
    · intro a ha hs
      rw [hp', hsec'] at hs
      exact hs.2 ha
  have pre1 := preT false s1 S1 hinv1 (fun a h => (hstk1 a (hA ▸ h)).1) henv1
    (fun e he => he ▸ b1) hdit1 rfl hal1
  have pre2 := preT true s2 S2 hinv2 (fun a h => (hstk2 a (by rw [← lsp, ← hA]; exact h)).1)
    henv2 (fun e he => he ▸ b1) hdit2 lsp.symm hal1
  have stT : ∀ b, (T b).status = .Running := fun b => (hat.rest b).2.1.trans (good b).2.1
  have ns : ∀ b, ¬ CallStop (T b) (T b) := by
    intro b h
    rcases h with ⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩
    · rw [hat.pc b, ra30 b] at h
      exact (returnSites_ossl _ (raS b)).2.2.1 h.symm
    · rw [stT b] at h; cases h
    · rw [stT b] at h; cases h
  have kp : ∀ b (i : BitVec 5), ¬ (i.toNat ≤ 18 ∧ ¬ i = 0#5) → i ≠ 0#5 →
      (T b).regs.read i = (S b).regs.read i := by
    intro b i h h0
    have ne : ∀ j : BitVec 5, j.toNat ≤ 18 → j ≠ 0#5 → i ≠ j := by
      intro j hj hj0 e
      exact h (e ▸ ⟨hj, hj0⟩)
    exact hat.keep b i h0 (ne _ (by decide) (by decide)) (ne _ (by decide) (by decide))
      (ne _ (by decide) (by decide)) (ne _ (by decide) (by decide))
      (ne _ (by decide) (by decide)) (ne _ (by decide) (by decide))
  have lowT : LowEq p'.sec (T false) (T true) := by
    rw [hp', hsec']
    have r1 := hat.rest false
    have r2 := hat.rest true
    rw [S1] at r1
    rw [S2] at r2
    have w1 := wr false
    have w2 := wr true
    rw [S1] at w1
    rw [S2] at w2
    refine ⟨?_, ?_, ?_, fun h => absurd trivial h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h0 : i = 0#5
      · rw [h0, hat.x0 false, hat.x0 true]
      have hi' : ¬ (i.toNat ≤ 18 ∧ ¬ i = 0#5) := fun h => hi (Or.inr h)
      rw [kp false i hi' h0, kp true i hi' h0, S1, S2]
      exact lreg i (fun h => hi (Or.inl h))
    · intro i hi
      rw [hat.vregs false i (fun h => hi (Or.inr h)), hat.vregs true i (fun h => hi (Or.inr h)),
        S1, S2]
      exact lvl i (fun h => hi (Or.inl h))
    · intro i hi
      rw [hat.vregs false i (fun h => hi (Or.inr h)), hat.vregs true i (fun h => hi (Or.inr h)),
        S1, S2]
      exact lvh i (fun h => hi (Or.inl h))
    · intro a; rw [w1.perm a, w2.perm a]; exact lperm a
    · intro a; rw [w1.vm a, w2.vm a]; exact lvm a
    · intro a ha
      by_cases c : InRange (u - 8#64) (p.req + 8) a
      · rw [zero false a c, zero true a c]
      have ha' : ¬ (p.sec.mem a ∨ A a) := fun h => ha ⟨h, c⟩
      rw [w1.rd a (fun h => h.elim (fun h => ha' (Or.inr h)) c),
        w2.rd a (fun h => h.elim (fun h => ha' (Or.inr h)) c)]
      exact lmem a (fun h => ha' (Or.inl h))
    · rw [hat.sp false, hat.sp true, S1, S2]; exact lsp
    · rw [hat.pc false, hat.pc true]
    · rw [r1.1, r2.1]; exact ltp
    · rw [r1.2.2.2.2.1, r2.2.2.2.2.1]; exact lfpsr
    · rw [r1.2.2.1, r2.2.2.1]; exact ldit
    · rw [r1.2.2.2.2.2, r2.2.2.2.2.2]; exact lexcl
    · rw [r1.2.1, r2.2.1]; exact lst
    · rw [r1.2.2.2.1, r2.2.2.2.1]; exact los
  -- the callee
  have hf := hH.free env
  unfold CtCall Arm64Ct.CtCall Arm64Ct.CtCallOut at hf
  have f12 := hf.1 p' (T false) (T true) (hat.pc false) (stT false) (iT false) (iT true) (ns false)
    (ns true) pre1 pre2 lowT
  have refl2 : LowEq p'.sec (T true) (T true) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have f22 := hf.1 p' (T true) (T true) (hat.pc true) (stT true) (iT true) (iT true) (ns true)
    (ns true) pre2 pre2 refl2
  obtain ⟨t1, a1, q1⟩ := runTo_of_reaches f12.1
  obtain ⟨t2, a2, q2⟩ := runTo_of_reaches f22.1
  obtain ⟨ct, im1, im2, w, low, post1, post2⟩ := f12.2 t1 t2 a1 a2 q1 q2
  -- the caller's runs
  have stopEq : ∀ b, CallStop (T b) = CallStop (S b) := by
    intro b
    funext s
    unfold CallStop
    rw [ra30 b, hat.sp b]
  have n1 : RunTo (kernelProgram k) (Q793.NStop (T false)) (T false) t1 a1 :=
    hf.2 p' (T false) (hat.pc false) (stT false) (iT false) (ns false) pre1 t1 a1 q1
  have n2 : RunTo (kernelProgram k) (Q793.NStop (T true)) (T true) t2 a2 :=
    hf.2 p' (T true) (hat.pc true) (stT true) (iT true) (ns true) pre2 t2 a2 q2
  have nEq : ∀ b, Q793.NStop (T b) = Q793.NStop (S b) := by
    intro b
    funext s
    unfold Q793.NStop
    rw [stopEq b, hat.sp b]
  rw [stopEq false] at q1
  rw [stopEq true] at q2
  rw [nEq false] at n1
  rw [nEq true] at n2
  have c1 := Q793.runTo_stop q1
  have c2 := Q793.runTo_stop q2
  rw [S1] at c1
  rw [S2] at c2
  have r1 := (hpath false).append n1
  have r2 := (hpath true).append n2
  rw [S1] at r1
  rw [S2] at r2
  -- the postcondition, moved from the tail call to the entry
  have post : ∀ b (s : State), S b = s → ∀ t' : State,
      ((EnvKept (T b) t' ∧ t'.dit = (T b).dit ∧ ∃ e, blockAt p'.L p'.idx = some e ∧
        HeapCallPost env p'.L p'.stackLo (InRange e.1 e.2) (InRange e.1 e.2) (T b) t' ∧
        Inv env (p'.L.eraseIdx p'.idx) p'.R (p'.b + freePhysRefund e.2) (p'.n + mapCountCost e.2)
          (p'.t + mapByteCost e.2) t') : Prop) →
      EnvKept s t' ∧ t'.dit = s.dit ∧ ∃ e, blockAt p.L p.idx = some e ∧
        HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s t' ∧
        Inv env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
          (p.t + mapByteCost e.2) t' := by
    intro b s es t' ⟨hek, hd, e, he, hcp, hinv'⟩
    subst es
    rw [hp'] at he hcp hinv'
    simp only [] at he hcp hinv'
    have ee : e = (u - 8#64, p.req + 8) := Option.some.inj (he.symm.trans b1)
    have r := hat.rest b
    have w := wr b
    have hek0 : EnvKept (S b) (T b) := envKept_of_wrote w (fun a h => h.elim (hAimg a)
      (fun h => (live1.2 a h).2.2)) r.1
    refine ⟨envKept_trans' hek0 hek, hd.trans r.2.2.1, e, he, ?_, hinv'⟩
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, mf, pk, c2, c3, c4, c5, c6, c7, c8⟩ := hcp
    have hsT : (T b).sp = (S b).sp := hat.sp b
    have keepv : ∀ i : BitVec 5, i ≠ 0#5 → (T b).vregs.read i = (S b).vregs.read i :=
      fun i hi => hat.vregs b i hi
    refine ⟨⟨a1, a2.trans (ra30 b), a3.trans hsT, fun i h19 h29 => ?_, fun i h8 h15 => ?_⟩,
      fun a ha => ?_, fun a ha => ?_, c2.trans (by rw [r.2.2.2.1]),
      c3.trans (by rw [r.2.2.2.1]), c4.trans (by rw [r.2.2.2.1]), c5.trans (by rw [r.2.2.2.1]),
      c6.trans (by rw [r.2.2.2.1]), c7.trans (by rw [r.2.2.2.1]), c8.trans (by rw [r.2.2.2.1])⟩
    · rw [a4 i h19 h29]
      refine kp b i (fun h => by omega) (fun e => ?_)
      rw [e] at h19; exact absurd h19 (by decide)
    · rw [a5 i h8 h15, keepv i (fun e => by rw [e] at h8; exact absurd h8 (by decide))]
    · have hfp : ¬ HeapCallFp env p.L p.stackLo (T b) (InRange e.1 e.2) a := by
        intro h
        apply ha
        unfold HeapCallFp at h ⊢
        rwa [hsT] at h
      have m := mf a hfp
      have na : ¬ (A a ∨ InRange (u - 8#64) (p.req + 8) a) := by
        rintro (h | h)
        · refine ha (Or.inr (Or.inr (Or.inl ?_)))
          rw [hsp b, ← hA]; exact h
        · refine ha (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
          rw [ee]; exact h
      exact ⟨m.1.trans (w.perm a), m.2.1.trans (w.vm a), m.2.2.trans (w.rd a na)⟩
    · have m := pk a ha
      exact ⟨m.1.trans (w.perm a), m.2.trans (w.vm a)⟩
  have p1 := post false s1 S1 t1 post1
  have p2 := post true s2 S2 t2 post2
  refine ⟨t1, t2, tr ++ a1, tr ++ a2, r1, r2, c1, c2, ctTraceEquiv_prefix hclean ct, im1, im2, (), ?_,
    p1, p2⟩
  -- the secret places at the return
  refine lowEq_mono low ?_
  have blkEq : ∀ a, (∃ e, blockAt p.L p.idx = some e ∧ InRange e.1 e.2 a) →
      InRange (u - 8#64) (p.req + 8) a := by
    rintro a ⟨e, he, h⟩
    rw [Option.some.inj (he.symm.trans b1)] at h
    exact h
  have eT : (T false).sp = s1.sp := by rw [hat.sp false, S1]
  rw [hp', hsec']
  refine ⟨fun i h => ?_, fun i h => ?_, fun _ _ => trivial, fun _ => trivial, fun a h => ?_⟩
  · show p.sec.regs i ∨ (i.toNat ≤ 18 ∧ ¬ i = 0#5)
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
  · show p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15)
    rcases h with (h | h) | h
    · exact Or.inl h
    · right; rw [h]; decide
    · exact Or.inr h
  · show (p.sec.mem a ∨ stackBelow p.stackLo s1.sp a) ∧
      ¬ ∃ e, blockAt p.L p.idx = some e ∧ InRange e.1 e.2 a
    rcases h with ⟨h, hn⟩ | h
    · exact ⟨hA ▸ h, fun c => hn (blkEq a c)⟩
    · have h' : A a := by rw [hA]; change stackBelow p.stackLo (T false).sp a at h; rwa [eT] at h
      exact ⟨Or.inr (hA ▸ h'), fun c => hAblk a h' (blkEq a c)⟩

end Q793.Ossl
end

section
/-!
# q771/q782: `OsslOk.malloc` from `HeapOk_v2`

On the session-13 bundles the stack window is off the image (`StackOk`), and
`HeapOk_v2.malloc`'s `StaysNested` conjunct lets the inner `malloc` call compose (`Q793.nstop_compose`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q793.Ossl

variable {S : Bool → State} {R : Bool → RegFile} {V : Bool → VRegFile} {P : Bool → PState}
variable {M : Bool → Memory} {b : Bool} {pc : BitVec 64}

/-- `cmn x, #imm`. -/
theorem ex_cmnImm (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr n) imm false) (St S R V P pc M b)
      = St S R V (fun b => (AddWithCarry64 ((R b).read n) (imm.zeroExtend 64) false).2)
          (pc + 4#64) M b := by
  show execAddSubImm .W64 .ADDS .xzr (.gpr n) imm false (St S R V P pc M b) = _
  have e : ∀ x y, evalAddSub .W64 .ADDS x y none = (x + y, some (AddWithCarry64 x y false).2) := by
    intro x y; rw [← addWC_add]; rfl
  unfold execAddSubImm
  simp only [CpuState.readReg, rr n hn, e, Bool.false_eq_true, if_false]
  rfl

theorem cmn_hi (x : BitVec 64) (h : x.toNat + 9 ≤ 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 x 9#64 false).2 = false := by
  have hc : (AddWithCarry64 x 9#64 false).2.c = decide (x.toNat + 9 = 2 ^ 64) := by
    show (0#65 + ((9#64 : BitVec 64).zeroExtend 65 + x.zeroExtend 65)).msb = _
    have := x.isLt
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    rw [decide_eq_decide]
    omega
  have hz : (AddWithCarry64 x 9#64 false).2.z = decide (x.toNat + 9 = 2 ^ 64) := by
    show ((AddWithCarry64 x 9#64 false).1 == 0#64) = _
    rw [addWC_add, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  show ((AddWithCarry64 x 9#64 false).2.c && !(AddWithCarry64 x 9#64 false).2.z) = false
  rw [hc, hz, Bool.and_not_self]

theorem ctTraceEquiv_suffix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (a ++ c) (b ++ c) := by
  obtain ⟨t, ht, e⟩ := ctTraceEquiv_of_clean hc
  obtain ⟨u, ha, hb⟩ := h
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨u ++ t, app _ _ _ _ ha ht, app _ _ _ _ hb e⟩

theorem returnSites_om_all : (returnSites osslMallocAddr).all (fun ra => decide
    ((ra.toNat < 0x1006120 ∨ 0x1006198 ≤ ra.toNat))) = true := by decide +kernel

theorem returnSites_om (ra : BitVec 64) (h : ra ∈ returnSites osslMallocAddr) :
    ra.toNat < 0x1006120 ∨ 0x1006198 ≤ ra.toNat :=
  of_decide_eq_true (List.all_eq_true.mp returnSites_om_all ra h)

theorem site_malloc : (0x1006160#64 : BitVec 64) ∈ returnSites mallocAddr := by decide +kernel

theorem ne_om {ra pc : BitVec 64} (h : ra.toNat < 0x1006120 ∨ 0x1006198 ≤ ra.toNat)
    (hp : 0x1006120 ≤ pc.toNat ∧ pc.toNat < 0x1006198) : pc ≠ ra := by
  intro e; rw [e] at hp; omega

variable {k : State → State} {Q : (Bool → State) → Prop}

/-- The two runs of `OPENSSL_malloc` at its `bl malloc`. -/
structure AtMalloc (S : Bool → State) (n : Nat) (T : Bool → State) : Prop where
  pc : ∀ b, (T b).pc = 0x100b31c#64
  sp : ∀ b, (T b).sp = (S b).sp - 32#64
  rest : ∀ b, (T b).tpidrEl0 = (S b).tpidrEl0 ∧ (T b).status = (S b).status ∧
    (T b).dit = (S b).dit ∧ (T b).os = (S b).os ∧ (T b).fpsr = (S b).fpsr ∧
    (T b).exclFails = (S b).exclFails ∧ (T b).vregs = (S b).vregs
  mem : ∀ b, (T b).mem = saveM (S b).mem ((S b).sp - 32#64) ((S b).regs.read 29#5)
    ((S b).regs.read 30#5) ((S b).regs.read 19#5)
  x0 : ∀ b, (T b).regs.read 0#5 = BitVec.ofNat 64 (n + 8)
  x19 : ∀ b, (T b).regs.read 19#5 = BitVec.ofNat 64 n
  x29 : ∀ b, (T b).regs.read 29#5 = (S b).sp - 32#64
  x30 : ∀ b, (T b).regs.read 30#5 = 0x1006160#64
  x8 : ∀ b, (T b).regs.read 8#5 = 0#64
  keep : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 8#5 → i ≠ 19#5 → i ≠ 29#5 → i ≠ 30#5 →
    (T b).regs.read i = (S b).regs.read i

theorem malloc_pre_exec (S : Bool → State) (hg : Good S)
    (hpc : ∀ b, (S b).pc = 0x1006120#64) (sp : BitVec 64) (n : Nat)
    (hal : sp.toNat % 16 = 0) (hsp : ∀ b, (S b).sp = sp) (h32 : 32 ≤ sp.toNat)
    (hrw : ∀ b, RwN (S b).mem (sp - 32#64) 32)
    (hra : ∀ b, ((S b).regs.read 30).toNat < 0x1006120 ∨ 0x1006198 ≤ ((S b).regs.read 30).toNat)
    (h0 : ∀ b, (S b).regs.read 0#5 = BitVec.ofNat 64 n) (hn : n + 8 < 2 ^ 64)
    (A : BitVec 64 → Prop) (hfr : InSet A (sp - 32#64) 32)
    (hAgot : ∀ a, A a → ¬ InRange 0x100fe30#64 8 a)
    (hgot : ∀ b, RwN (S b).mem 0x100fe30#64 8)
    (hhook : ∀ b i, i < 8 → (S b).mem.read8 (0x100fe30#64 + BitVec.ofNat 64 i) = 0#8)
    (h : ∀ T, AtMalloc S n T → Reach k S T Q) :
    Reach k S S Q := by
  have hne : ∀ (pc : BitVec 64), 0x1006120 ≤ pc.toNat ∧ pc.toNat < 0x1006198 →
      ∀ b, pc ≠ (S b).regs.read 30 := fun pc hp b => ne_om (hra b) hp
  have hsp16 : sp.toNat % 16 = 0 := hal
  have e32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by bv_omega
  have al2 : ((sp - 32#64) &&& 0xf#64 == 0#64) = true := by
    rw [← e32]; exact aligned_add _ _ hsp16 rfl
  have w0 : ∀ b, RwN (S b).mem (sp - 32#64) 8 := fun b i hi => hrw b i (by omega)
  have w8 : ∀ b, RwN (S b).mem (sp - 32#64 + 8#64) 8 := fun b => rwN_off (hrw b) 8 8 (by omega)
  have w16 : ∀ b, RwN (S b).mem (sp - 32#64 + 16#64) 8 := fun b => rwN_off (hrw b) 16 8 (by omega)
  refine stepStpPre 0x1006120#64 20768 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64 sp
    (fun b => (S b).regs.read 29#5) (fun b => (S b).regs.read 30#5) rfl rfl (by decide) (by decide)
    hg hpc (hne _ (by decide)) hsp (fun b => ?_) (fun b => by rw [e32]; exact w0 b)
    (fun b => by rw [e32]; exact w8 b) (fun _ => rfl) (fun _ => rfl) ?_ (by bv_omega)
  · show ((S b).sp &&& 0xf#64 == 0#64) = true
    rw [hsp b]; simpa using aligned_add sp 0#64 hsp16 rfl
  simp only [e32]
  dsimp only [BitVec.reduceAdd]
  have c1 : ∀ b, Code (((S b).mem.write64 (sp - 32#64) ((S b).regs.read 29#5)).write64
      (sp - 32#64 + 8#64) ((S b).regs.read 30#5)) := fun b =>
    code_write64 _ (code_write64 _ (hg b).1 (w0 b)) (rwN_write64 _ _ (w8 b))
  have hg1 : Good (fun b => { S b with
      mem := ((S b).mem.write64 (sp - 32#64) ((S b).regs.read 29#5)).write64
        (sp - 32#64 + 8#64) ((S b).regs.read 30#5),
      sp := sp - 32#64, pc := 0x1006124#64 }) :=
    fun b => ⟨c1 b, (hg b).2.1, (hg b).2.2⟩
  refine stepStr 0x1006124#64 20772 .X64 (.gpr 19#5) (.Offset .sp 0x10#64) (sp - 32#64 + 16#64)
    (fun b => (S b).regs.read 19#5) rfl rfl (by decide) (by decide) hg1 (fun _ => rfl)
    (hne _ (by decide)) (fun _ => al2) (fun _ => rfl)
    (fun b => rwN_write64 _ _ (rwN_write64 _ _ (w16 b))) (fun _ => rfl) ?_
  obtain ⟨T, hT⟩ : ∃ T : Bool → State, T = fun b => { S b with sp := sp - 32#64 } := ⟨_, rfl⟩
  obtain ⟨M0, hM⟩ : ∃ M : Bool → Memory, M = fun b => saveM (S b).mem (sp - 32#64)
      ((S b).regs.read 29#5) ((S b).regs.read 30#5) ((S b).regs.read 19#5) := ⟨_, rfl⟩
  suffices hh : Reach k S (St T (fun b => (S b).regs) (fun b => (S b).vregs)
      (fun b => (S b).pstate) 0x1006128#64 M0) Q by
    rw [hM, hT] at hh
    exact hh
  have w : ∀ b, Wrote A (S b).mem (M0 b) := by
    intro b
    rw [hM]
    exact saveM_wrote _ _ _ hfr (hrw b)
  have hc0 : ∀ b, Code (M0 b) := fun b => by rw [hM]; exact saveM_code _ _ _ (hg b).1 (hrw b)
  have hgot0 : ∀ b, RwN (M0 b) 0x100fe30#64 8 := fun b => (w b).rwN (hgot b)
  have h8 : ∀ b, (M0 b).read64 0x100fe30#64 = 0#64 := by
    intro b
    refine read64_zero _ _ (fun i hi => ?_)
    rw [(w b).rd _ (fun hA => hAgot _ hA (inRange_add _ 8 i (by decide) hi))]
    exact hhook b i hi
  have gT : Good T := fun b => by rw [hT]; exact hg b
  -- adrp x8
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (S b).regs.write 8#5 0x100f000#64 :=
    ⟨_, rfl⟩
  refine stA 0x1006128#64 20776 _ 0x100612c#64 R1 (fun b => (S b).vregs) (fun b => (S b).pstate)
    (show decode (word 20776) = some (.adr true (.gpr 8#5) 0x9000#64) from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by
      rw [exec_adrp _ 8#5 0x9000#64 0x1006128#64 0x100f000#64 rfl rfl (by decide), hR1]
      rfl) ?_
  have r10 : ∀ b, (R1 b).read 0#5 = BitVec.ofNat 64 n := fun b => by
    rw [hR1]; simp only [rd_write]
    simp (config := { decide := true }) only [if_false]
    exact h0 b
  -- mov x19, x0
  obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => (R1 b).write 19#5 (BitVec.ofNat 64 n) :=
    ⟨_, rfl⟩
  refine stA 0x100612c#64 20780 _ 0x1006130#64 R2 (fun b => (S b).vregs) (fun b => (S b).pstate)
    (show decode (word 20780) = some (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
      from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by rw [ex_mov 19#5 0#5 rfl rfl, hR2]; simp only [St, r10 b]; rfl) ?_
  have r28 : ∀ b, (R2 b).read 8#5 = 0x100f000#64 := fun b => by
    rw [hR2, hR1]; simp only [rd_write]
    simp (config := { decide := true }) only [if_true, if_false]
  -- ldr x8, [x8, #0xe30]
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b => (R2 b).write 8#5 0#64 := ⟨_, rfl⟩
  refine stepLdr 0x1006130#64 20784 .W64 .X64 8#5 (.Offset (.gpr 8#5) 0xe30#64) 0x100fe30#64
    (fun _ => 0#64) rfl rfl (by decide) (by decide) rfl
    (goodSt gT _ hc0) (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) hgot0
    (fun b => h8 b) ?_
  · exact (eaOff (n := 8#5) rfl (r28 b) rfl)
  show Reach k S (St T (fun b => (R2 b).write 8#5 0#64) (fun b => (S b).vregs)
    (fun b => (S b).pstate) 0x1006134#64 M0) Q
  rw [← hR3]
  -- mov x29, sp
  obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile, R4 = fun b => (R3 b).write 29#5 (sp - 32#64) :=
    ⟨_, rfl⟩
  refine stA 0x1006134#64 20788 _ 0x1006138#64 R4 (fun b => (S b).vregs) (fun b => (S b).pstate)
    (show decode (word 20788) = some (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by
      show execAddSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false _ = _
      unfold execAddSubImm
      have r : ∀ s : State, s.readReg .W64 .sp = s.sp := fun _ => rfl
      have tsp : (St T R3 (fun b => (S b).vregs) (fun b => (S b).pstate) 0x1006134#64 M0 b).sp
          = sp - 32#64 := by rw [hT]; rfl
      have z : sp - 32#64 + (0#12).zeroExtend 64 = sp - 32#64 := BitVec.add_zero _
      simp only [r, tsp, as_add, Bool.false_eq_true, if_false, z, CpuState.writeReg,
        wr 29#5 _ rfl]
      rw [hR4]; rfl) ?_
  have r48 : ∀ b, (R4 b).read 8#5 = 0#64 := fun b => by
    rw [hR4, hR3]; simp only [rd_write]
    simp (config := { decide := true }) only [if_true, if_false]
  -- cbz x8
  refine stA 0x1006138#64 20792 _ 0x1006150#64 R4 (fun b => (S b).vregs) (fun b => (S b).pstate)
    (show decode (word 20792) = some (.cbz .W64 false (.gpr 8#5) 0x18#64) from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => ?_) ?_
  · have e : (St T R4 (fun b => (S b).vregs) (fun b => (S b).pstate) 0x1006138#64 M0 b).readReg
        .W64 (.gpr 8#5) = 0#64 := by
      show (St T R4 _ _ _ M0 b).readReg64 (.gpr 8#5) = 0#64
      rw [rr 8#5 rfl, r48 b]
    simp only [execInstPure, e]
    rfl
  have r419 : ∀ b, (R4 b).read 19#5 = BitVec.ofNat 64 n := fun b => by
    rw [hR4, hR3, hR2]; simp only [rd_write]
    simp (config := { decide := true }) only [if_true, if_false]
  -- cmn x19, #9
  obtain ⟨fl, hfl⟩ : ∃ fl : PState, fl = (AddWithCarry64 (BitVec.ofNat 64 n) 9#64 false).2 :=
    ⟨_, rfl⟩
  refine stA 0x1006150#64 20816 _ 0x1006154#64 R4 (fun b => (S b).vregs) (fun _ => fl)
    (show decode (word 20816) = some (.addSubImm .W64 .ADDS .xzr (.gpr 19#5) 0x009#12 false)
      from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by
      rw [ex_cmnImm 19#5 _ rfl, hfl]
      have z : (0x009#12).zeroExtend 64 = 9#64 := rfl
      simp only [St, r419 b, z]
      rfl) ?_
  have hhi : ConditionHolds .HI fl = false := by
    rw [hfl]
    refine cmn_hi _ ?_
    rw [BitVec.toNat_ofNat]; omega
  -- b.hi
  refine stA 0x1006154#64 20820 _ 0x1006158#64 R4 (fun b => (S b).vregs) (fun _ => fl)
    (show decode (word 20820) = some (.bCond .HI 0x18#64) from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by rw [ex_bcond, hhi]; rfl) ?_
  -- add x0, x19, #8
  obtain ⟨R5, hR5⟩ : ∃ R5 : Bool → RegFile,
    R5 = fun b => (R4 b).write 0#5 (BitVec.ofNat 64 (n + 8)) := ⟨_, rfl⟩
  refine stA 0x1006158#64 20824 _ 0x100615c#64 R5 (fun b => (S b).vregs) (fun _ => fl)
    (show decode (word 20824) = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0x008#12 false)
      from rfl)
    rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by
      rw [ex_addImm 0#5 19#5 _ rfl rfl, hR5]
      have z : (0x008#12).zeroExtend 64 = 8#64 := rfl
      have z' : BitVec.ofNat 64 n + 8#64 = BitVec.ofNat 64 (n + 8) := by rw [BitVec.ofNat_add]
      simp only [St, r419 b, z, z']
      rfl) ?_
  -- bl malloc
  obtain ⟨R6, hR6⟩ : ∃ R6 : Bool → RegFile, R6 = fun b => (R5 b).write 30#5 0x1006160#64 :=
    ⟨_, rfl⟩
  refine stA 0x100615c#64 20828 _ 0x100b31c#64 R6 (fun b => (S b).vregs) (fun _ => fl)
    (show decode (word 20828) = some (.bl 0x51c0#64) from rfl)
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) gT hc0 (hne _ (by decide))
    (fun b => by
      show ((St T R5 (fun b => (S b).vregs) (fun _ => fl) 0x100615c#64 M0 b).writeReg64 (.gpr 30#5)
        0x1006160#64).setPC 0x100b31c#64 = _
      rw [wr 30#5 _ rfl, hR6]; rfl) ?_
  refine h _ ⟨fun _ => rfl, fun b => by rw [hT, hsp b]; rfl, fun b => by
    rw [hT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun b => by
    show M0 b = _
    rw [hM, hsp b], fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b i n0 n8 n19 n29 n30 => ?_⟩
  · show (R6 b).read 0#5 = _
    rw [hR6, hR5]; simp only [rd_write]
    simp (config := { decide := true }) only [if_true, if_false]
  · show (R6 b).read 19#5 = _
    rw [hR6, hR5]; simp only [rd_write]
    simp (config := { decide := true }) only [if_false]
    exact r419 b
  · show (R6 b).read 29#5 = _
    rw [hR6, hR5, hR4, hsp b]; simp only [rd_write]
    simp (config := { decide := true }) only [if_true, if_false]
  · show (R6 b).read 30#5 = _
    rw [hR6]; simp only [rd_write, if_true]
  · show (R6 b).read 8#5 = _
    rw [hR6, hR5]; simp only [rd_write]
    simp (config := { decide := true }) only [if_false]
    exact r48 b
  · show (R6 b).read i = _
    rw [hR6, hR5, hR4, hR3, hR2, hR1]
    simp only [rd_write, if_neg n0, if_neg n8, if_neg n19, if_neg n29, if_neg n30]

/-- From the return of `malloc`: `cbz x0; str x19, [x0], #8; b; ldr x19; ldp; ret`. -/
theorem malloc_post_exec (s₀ T : Bool → State) (hg : Good T)
    (hpc : ∀ b, (T b).pc = 0x1006160#64)
    (hra : ∀ b, ((s₀ b).regs.read 30).toNat < 0x1006120 ∨ 0x1006198 ≤ ((s₀ b).regs.read 30).toNat)
    (ptr nv spa : BitVec 64) (hp0 : ptr ≠ 0#64)
    (h0 : ∀ b, (T b).regs.read 0#5 = ptr) (h19 : ∀ b, (T b).regs.read 19#5 = nv)
    (hsp : ∀ b, (T b).sp = spa) (hal : spa.toNat % 16 = 0)
    (hblk : ∀ b, RwN (T b).mem ptr 8) (hstk : ∀ b, RwN (T b).mem spa 32)
    (hap : ∀ i, i < 32 → Off (spa + BitVec.ofNat 64 i) ptr 8)
    (fp ra x19 : Bool → BitVec 64)
    (h1 : ∀ b, (T b).mem.read64 spa = fp b)
    (h2 : ∀ b, (T b).mem.read64 (spa + 8#64) = ra b)
    (h3 : ∀ b, (T b).mem.read64 (spa + 16#64) = x19 b)
    (hret : ∀ b, ra b = (s₀ b).regs.read 30)
    (hspa : ∀ b, spa + 32#64 = (s₀ b).sp)
    (h : ∀ U : Bool → State, (∀ b, U b = { T b with
        regs := (((((T b).regs.write 0#5 (ptr + 8#64)).write 19#5 (x19 b)).write 29#5
          (fp b)).write 30#5 (ra b)),
        mem := (T b).mem.write64 ptr nv, sp := spa + 32#64, pc := ra b }) → Q U) :
    Reach k s₀ T Q := by
  have hne : ∀ (pc : BitVec 64), 0x1006120 ≤ pc.toNat ∧ pc.toNat < 0x1006198 →
      ∀ b, pc ≠ (s₀ b).regs.read 30 := fun pc hp b => ne_om (hra b) hp
  -- cbz x0
  refine stepA 0x1006160#64 20832 (.cbz .W64 false (.gpr 0#5) 0xc#64)
    (fun b _ => { T b with pc := 0x1006164#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc (hne _ (by decide))
    (fun b => ?_) ?_
  · have e : (T b).readReg .W64 (.gpr 0#5) = ptr := h0 b
    have e' : (ptr == 0#64) = false := beq_eq_false_iff_ne.mpr hp0
    simp only [execInstPure, e, e', Bool.false_eq_true, if_false, CpuState.advancePC, hpc b]
    rfl
  -- str x19, [x0], #8
  obtain ⟨T2, hT2⟩ : ∃ T2 : Bool → State, T2 = fun b => { T b with
      regs := (T b).regs.write 0#5 (ptr + 8#64), mem := (T b).mem.write64 ptr nv,
      pc := 0x1006168#64 } := ⟨_, rfl⟩
  have hea : ∀ b, evalAddrMode ({ T b with pc := 0x1006164#64 } : State)
      (.PostIndex (.gpr 0#5) 0x8#64) = (ptr, some (.gpr 0#5, ptr + 8#64)) := by
    intro b
    have e : ({ T b with pc := 0x1006164#64 } : State).readReg64 (.gpr 0#5) = ptr := h0 b
    simp only [evalAddrMode, e]
  have g1 : Good (fun b => ({ T b with pc := 0x1006164#64 } : State)) := fun b =>
    ⟨(hg b).1, (hg b).2.1, (hg b).2.2⟩
  have cw : ∀ b, (T b).mem.canWrite ptr 8 = true := fun b => canW (hblk b)
  refine step 0x1006164#64 20836 (.str .X64 (.gpr 19#5) (.PostIndex (.gpr 0#5) 0x8#64))
    [.memWrite ptr 8] (fun b _ => T2 b) rfl rfl (by decide) (by decide) (by simp) g1
    (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) (fun b => ?_) (clean_write _ _) ?_
    (hspf := fun b h => by rw [hT2]; exact h)
  · have hm : ({ T b with pc := 0x1006164#64 } : State).mem = (T b).mem := rfl
    have hv : ({ T b with pc := 0x1006164#64 } : State).readReg64 (.gpr 19#5) = nv := h19 b
    have hal' : checkAddrSPAligned ({ T b with pc := 0x1006164#64 } : State)
        (.PostIndex (.gpr 0#5) 0x8#64) = true := rfl
    simp only [execInstPure, execStr, hal', hea b, hm, hv, MemWidth.bytes, cw b, Bool.not_true,
      Bool.false_eq_true, if_false, Mem.writeSized]
    rw [hT2]; rfl
  · have hd : ({ T b with pc := 0x1006164#64 } : State).dit = true := (hg b).2.2
    have hm : ({ T b with pc := 0x1006164#64 } : State).mem = (T b).mem := rfl
    have hal' : checkAddrSPAligned ({ T b with pc := 0x1006164#64 } : State)
        (.PostIndex (.gpr 0#5) 0x8#64) = true := rfl
    simp only [instEffects, hd, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal',
      hea b, hm, MemWidth.bytes, cw b, Bool.not_true, Bool.false_eq_true, if_false]
    have hd' : (T b).dit = true := (hg b).2.2
    simp only [hd', if_true, nonDitDataVals]
  have w : ∀ b, Wrote (InRange ptr 8 ∘ id) (T b).mem ((T b).mem) := fun b => Wrote.refl _ _
  have g2 : Good T2 := fun b => by
    rw [hT2]
    exact ⟨code_write64 _ (hg b).1 (hblk b), (hg b).2.1, (hg b).2.2⟩
  have hstk2 : ∀ b, RwN (T2 b).mem spa 32 := fun b => by
    rw [hT2]; exact rwN_write64 _ _ (hstk b)
  have rd : ∀ b o, o + 8 ≤ 32 → (T2 b).mem.read64 (spa + BitVec.ofNat 64 o)
      = (T b).mem.read64 (spa + BitVec.ofNat 64 o) := by
    intro b o ho
    have e : (T2 b).mem = (T b).mem.write64 ptr nv := by rw [hT2]
    rw [e]
    refine read64_write64_apart _ _ _ _ (fun i hi => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hap _ (by omega)
  have e00 : spa + BitVec.ofNat 64 0 = spa := BitVec.add_zero _
  -- b
  obtain ⟨T3, hT3⟩ : ∃ T3 : Bool → State, T3 = fun b => { T2 b with pc := 0x100618c#64 } :=
    ⟨_, rfl⟩
  refine stepA 0x1006168#64 20840 (.b 0x24#64) (fun b _ => T3 b) rfl rfl (by decide) (by decide)
    (by decide) rfl (fun _ _ => rfl) g2 (fun b => by rw [hT2]) (hne _ (by decide))
    (fun b => by rw [hT3, hT2]; rfl) ?_ (hspf := fun b h => by rw [hT3]; exact h)
  have g3 : Good T3 := fun b => by
    rw [hT3]; exact ⟨(g2 b).1, (g2 b).2.1, (g2 b).2.2⟩
  have m3 : ∀ b, (T3 b).mem = (T2 b).mem := fun b => by rw [hT3]
  -- epilogue
  refine epilogue s₀ T3 g3 20876 0x100618c#64 rfl rfl rfl (by decide) (by decide)
    (fun b => by rw [hT3]) (hne _ (by decide)) (hne _ (by decide)) spa
    (fun b => by rw [hT3, hT2]; exact hsp b) hal (fun b => by rw [m3]; exact hstk2 b)
    (fun b => Nat.le_of_eq (by rw [hspa b])) (by unfold InMain; decide) (by unfold InMain; decide) fp ra x19
    (fun b => by
      have := rd b 0 (by omega)
      rw [e00] at this
      rw [m3, this]; exact h1 b)
    (fun b => by rw [m3]; exact (rd b 8 (by omega)).trans (h2 b))
    (fun b => by rw [m3]; exact (rd b 16 (by omega)).trans (h3 b)) ?_
  dsimp only [BitVec.reduceAdd]
  obtain ⟨U, hU⟩ : ∃ U : Bool → State, U = fun b => { T b with
      regs := (((((T b).regs.write 0#5 (ptr + 8#64)).write 19#5 (x19 b)).write 29#5
        (fp b)).write 30#5 (ra b)),
      mem := (T b).mem.write64 ptr nv, sp := spa + 32#64, pc := ra b } := ⟨_, rfl⟩
  have g4 : Good (fun b => { T3 b with
      regs := (((T3 b).regs.write 19#5 (x19 b)).write 29#5 (fp b)).write 30#5 (ra b),
      sp := spa + 32#64, pc := 0x1006194#64 }) := fun b =>
    ⟨(g3 b).1, (g3 b).2.1, (g3 b).2.2⟩
  refine stepA 0x1006194#64 20884 (.ret (.gpr 30#5)) (fun b _ => U b) rfl rfl (by decide)
    (by decide) (by decide) rfl (fun _ _ => rfl) g4 (fun _ => rfl) (hne _ (by decide))
    (fun b => ?_) (Reach.done (h U (fun b => by rw [hU])))
    (hspf := fun b _ => by rw [hU]; exact Nat.le_of_eq (by rw [hspa b]))
  have e : ((((T3 b).regs.write 19#5 (x19 b)).write 29#5 (fp b)).write 30#5 (ra b)).read 30#5
      = ra b := by simp only [rd_write, if_true]
  simp only [execInstPure, CpuState.readReg64, CpuState.setPC, e,
    show ((30#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
  rw [hU, hT3, hT2]

theorem ossl_malloc (k : State → State)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) Inv) (env : HeapEnv) :
    CtCall (kernelProgram k) osslMallocAddr
      (fun p s => OsslCallPre Inv env p s ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
        p.req + 8 < 2 ^ 64 ∧ p.req + 8 ≤ p.R ∧ mallocPhysCost (p.req + 8) ≤ p.b ∧
        mapCountCost (p.req + 8) ≤ p.n ∧ mapByteCost (p.req + 8) ≤ p.t)
      (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
      (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
        let u := s.regs.read 0
        FreshBlock env.others p.L s.mem (u - 8#64) (p.req + 8) ∧
        readLe s.mem (u - 8#64) 8 = p.req ∧
        Inv env (p.L ++ [(u - 8#64, p.req + 8)]) p.R (p.b - mallocPhysCost (p.req + 8))
          (p.n - mapCountCost (p.req + 8)) (p.t - mapByteCost (p.req + 8)) s) := by
  unfold CtCall
  refine Q793.ctCallOut_of_nruns k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨henv1, hdit1, hal1, hra1, ⟨hcp1, hhk1, hhs, hlo1, hle1, hstk1⟩, h01, hn, hR, hb, hnn, ht⟩ := h1
  obtain ⟨henv2, hdit2, -, hra2, ⟨hcp2, hhk2, -, -, -, hstk2⟩, h02, -⟩ := h2
  obtain ⟨hinv1, hsec1, hs0, hs30, hlob1, hst1⟩ := hcp1
  obtain ⟨hinv2, -, -, -, -, hst2⟩ := hcp2
  have hlow' := hlow
  obtain ⟨lreg, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hlow
  obtain ⟨S, hS⟩ : ∃ S : Bool → State, S = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have S1 : S false = s1 := by rw [hS]; rfl
  have S2 : S true = s2 := by rw [hS]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (S b) := by
    intro P a c b; cases b
    · rw [S1]; exact a
    · rw [S2]; exact c
  have good : Good S := by
    intro b; cases b
    · rw [S1]; exact ⟨code_of_loaded hi1, hrun1, hdit1⟩
    · rw [S2]; exact ⟨code_of_loaded hi2, lst ▸ hrun1, hdit2⟩
  have hlo : p.stackLo.toNat + 32 ≤ s1.sp.toNat := by
    unfold osslStackNeed heapStackNeed at hlo1; omega
  obtain ⟨A, hA⟩ : ∃ A : BitVec 64 → Prop, A = stackBelow p.stackLo s1.sp := ⟨_, rfl⟩
  have hfr : InSet A (s1.sp - 32#64) 32 := hA ▸ frame_in _ _ hlo
  have hAo : ∀ a, A a → env.others a := fun a h => hst1 a (hA ▸ h)
  have hAimg : ∀ a, A a → ¬ InImage a := fun a h => (hstk1 a (hA ▸ h)).2
  have hgotIn : ∀ a, InRange 0x100fe30#64 8 a → InGot a ∧ OsslHookBytes a := by
    intro a h
    unfold InRange at h
    have e : (0x100fe30#64 : BitVec 64).toNat = 0x100fe30 := rfl
    rw [e] at h
    refine ⟨?_, ?_⟩
    · show 0x100fe10 ≤ a.toNat ∧ a.toNat < 0x100fe10 + 0x68
      omega
    · show 0x100fe30 ≤ a.toNat ∧ a.toNat < 0x100fe30 + 16
      omega
  have hAgot : ∀ a, A a → ¬ InRange 0x100fe30#64 8 a :=
    fun a h c => hAimg a h (got_image (hgotIn a c).1)
  have hAstk : ∀ b a, A a → IsRw (S b).mem a := by
    intro b a ha
    cases b
    · rw [S1]; exact (hstk1 a (hA ▸ ha)).1
    · rw [S2]; exact (hstk2 a (by rw [← lsp, ← hA]; exact ha)).1
  have hrw : ∀ b, RwN (S b).mem (s1.sp - 32#64) 32 := fun b i hi => hAstk b _ (hfr i hi)
  have hgot : ∀ b, RwN (S b).mem 0x100fe30#64 8 := by
    have go : ∀ s : State, ImageLoaded s → RwN s.mem 0x100fe30#64 8 := by
      intro s hi i hlt
      have h := hi.2 (0x20 + i) (by show 0x20 + i < 0x68; omega)
      have e : gotAddr + BitVec.ofNat 64 (0x20 + i) = 0x100fe30#64 + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
      rw [e] at h
      exact ⟨h.1, h.2.1⟩
    exact both (P := fun s => RwN s.mem 0x100fe30#64 8) (go s1 hi1) (go s2 hi2)
  have hhook : ∀ b i, i < 8 → (S b).mem.read8 (0x100fe30#64 + BitVec.ofNat 64 i) = 0#8 := by
    have go : ∀ s : State, OsslHooksOff s → ∀ i, i < 8 →
        s.mem.read8 (0x100fe30#64 + BitVec.ofNat 64 i) = 0#8 :=
      fun s h i hi => (h _ (hgotIn _ (inRange_add _ 8 i (by decide) hi)).2).2
    exact both (P := fun s => ∀ i, i < 8 → s.mem.read8 (0x100fe30#64 + BitVec.ofNat 64 i) = 0#8)
      (go s1 hhk1) (go s2 hhk2)
  have hsp : ∀ b, (S b).sp = s1.sp := both (P := fun s => s.sp = s1.sp) rfl lsp.symm
  have raS : ∀ b, (S b).regs.read 30 ∈ returnSites osslMallocAddr :=
    both (P := fun s => s.regs.read 30 ∈ returnSites osslMallocAddr) hra1 hra2
  have hraB : ∀ b, ((S b).regs.read 30).toNat < 0x1006120 ∨ 0x1006198 ≤ ((S b).regs.read 30).toNat :=
    fun b => returnSites_om _ (raS b)
  -- up to `bl malloc`
  have run : Reach k S S (AtMalloc S p.req) :=
    malloc_pre_exec S good (both (P := fun s => s.pc = 0x1006120#64) hpc1 (lpc ▸ hpc1)) s1.sp p.req
      hal1 hsp (by unfold osslStackNeed heapStackNeed at hlo1; omega) hrw hraB
      (both (P := fun s => s.regs.read 0#5 = BitVec.ofNat 64 p.req) h01 h02) hn A hfr hAgot hgot
      hhook (fun T hT => Reach.done hT)
  obtain ⟨tr, T, hpath, hclean, hat⟩ := run (fun _ => Nat.le_refl _)
  have w : ∀ b, Wrote A (S b).mem (T b).mem := by
    intro b
    rw [hat.mem b, hsp b]
    exact saveM_wrote _ _ _ hfr (hrw b)
  have iT : ∀ b, ImageLoaded (T b) := by
    intro b
    have hi : ImageLoaded (S b) := both (P := ImageLoaded) hi1 hi2 b
    refine imageLoaded_wrote hi (w b) (fun a ha g => hAimg a ha (got_image g)) ?_
    intro r hr hfr' i hlt ha
    have a1 := (hi.1 r hr hfr' i hlt).1
    rw [(hAstk b _ ha).1] at a1
    rw [← Option.some.inj a1] at hfr'
    exact absurd hfr' (by decide)
  obtain ⟨sec', hsec'⟩ : ∃ sec' : Secrets, sec' =
      { regs := p.sec.regs, vlo := p.sec.vlo, vhi := p.sec.vhi, flags := True,
        mem := fun a => p.sec.mem a ∨ A a } := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : HeapArgs, p' = { p with sec := sec', req := p.req + 8 } := ⟨_, rfl⟩
  have spN : (s1.sp - 32#64).toNat = s1.sp.toNat - 32 :=
    toNat_sub_ofNat s1.sp 32 (by omega)
  have belowA : ∀ a, stackBelow p.stackLo (s1.sp - 32#64) a → A a := by
    intro a h
    rw [hA]
    unfold stackBelow at h ⊢
    omega
  have preT : ∀ b (s : State), S b = s → Inv env p.L p.R p.b p.n p.t s →
      (∀ a, A a → IsRw s.mem a) → EnvOk s →
      s.dit = true → s.sp = s1.sp →
      EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧ (T b).regs.read 30 ∈ returnSites mallocAddr ∧
        (HeapCallPre Inv env p' (T b) ∧ (T b).regs.read 0 = BitVec.ofNat 64 p'.req ∧
          1 ≤ p'.req ∧ p'.req ≤ p'.R ∧ mallocPhysCost p'.req ≤ p'.b ∧
          mapCountCost p'.req ≤ p'.n ∧ mapByteCost p'.req ≤ p'.t) := by
    intro b s e hinv hres henv hd hsps
    subst e
    have r := hat.rest b
    have wb := w b
    have hspT : (T b).sp = s1.sp - 32#64 := by rw [hat.sp b, hsps]
    refine ⟨envOk_of_kept henv (envKept_of_wrote wb hAimg r.1),
      r.2.2.1.trans hd, by rw [hspT, spN]; omega, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      by rw [hp']; exact hat.x0 b, by rw [hp']; show 1 ≤ p.req + 8; omega, by rw [hp']; exact hR,
      by rw [hp']; exact hb, by rw [hp']; exact hnn, by rw [hp']; exact ht⟩
    · show (T b).regs.read 30#5 ∈ returnSites mallocAddr
      rw [hat.x30 b]; exact site_malloc
    · rw [hp']
      refine hH.frame env p.L p.R p.b p.n p.t (S b) (T b) hinv
        ⟨fun a => ⟨wb.perm a, wb.vm a⟩, fun a _ ho _ => wb.rd a (fun h => ho (hAo a h)),
          by rw [r.2.2.2.1], by rw [r.2.2.2.1], ?_, r.1⟩
      unfold CpuState.physMemAvail
      first | rw [r.2.2.2.1] | skip
    · intro a ha
      rw [hp', hsec'] at ha
      rw [hp']
      rcases ha with h | h
      · exact hsec1 a h
      · exact Or.inr (hAo a h)
    · rw [hp', hsec']; exact hs0
    · rw [hp', hsec']; exact hs30
    · rw [hp']
      unfold StackOk
      rw [hspT, spN]
      refine ⟨?_, by omega, fun a ha => ?_⟩
      · show p.stackLo.toNat + heapStackNeed ≤ s1.sp.toNat - 32
        unfold osslStackNeed heapStackNeed at hlo1; unfold heapStackNeed; omega
      · exact ⟨isRw_congr ⟨wb.perm a, wb.vm a⟩ (hres a (belowA a ha)), hAimg a (belowA a ha)⟩
    · intro a ha
      rw [hp', hspT] at ha
      exact hAo a (belowA a ha)
  have pre1 := preT false s1 S1 hinv1 (fun a h => (hstk1 a (hA ▸ h)).1) henv1 hdit1 rfl
  have pre2 := preT true s2 S2 hinv2 (fun a h => (hstk2 a (by rw [← lsp, ← hA]; exact h)).1)
    henv2 hdit2 lsp.symm
  have stT : ∀ b, (T b).status = .Running := fun b => (hat.rest b).2.1.trans (good b).2.1
  have ns : ∀ b, ¬ CallStop (T b) (T b) := by
    intro b h
    rcases h with ⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩
    · rw [hat.pc b] at h
      have e : (T b).regs.read 30 = 0x1006160#64 := hat.x30 b
      rw [e] at h; exact absurd h (by decide)
    · rw [stT b] at h; cases h
    · rw [stT b] at h; cases h
  have lowT : LowEq p'.sec (T false) (T true) := by
    rw [hp', hsec']
    have r1 := hat.rest false
    have r2 := hat.rest true
    rw [S1] at r1
    rw [S2] at r2
    have w1 := w false
    have w2 := w true
    rw [S1] at w1
    rw [S2] at w2
    refine ⟨?_, ?_, ?_, fun h => absurd trivial h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases c0 : i = 0#5
      · rw [c0, hat.x0 false, hat.x0 true]
      by_cases c8 : i = 8#5
      · rw [c8, hat.x8 false, hat.x8 true]
      by_cases c19 : i = 19#5
      · rw [c19, hat.x19 false, hat.x19 true]
      by_cases c29 : i = 29#5
      · rw [c29, hat.x29 false, hat.x29 true, hsp false, hsp true]
      by_cases c30 : i = 30#5
      · rw [c30, hat.x30 false, hat.x30 true]
      rw [hat.keep false i c0 c8 c19 c29 c30, hat.keep true i c0 c8 c19 c29 c30, S1, S2]
      exact lreg i hi
    · intro i hi
      rw [r1.2.2.2.2.2.2, r2.2.2.2.2.2.2]
      exact lvl i hi
    · intro i hi
      rw [r1.2.2.2.2.2.2, r2.2.2.2.2.2.2]
      exact lvh i hi
    · intro a; rw [w1.perm a, w2.perm a]; exact lperm a
    · intro a; rw [w1.vm a, w2.vm a]; exact lvm a
    · intro a ha
      have ha' : ¬ (p.sec.mem a ∨ A a) := ha
      rw [w1.rd a (fun h => ha' (Or.inr h)), w2.rd a (fun h => ha' (Or.inr h))]
      exact lmem a (fun h => ha' (Or.inl h))
    · rw [hat.sp false, hat.sp true, S1, S2, lsp]
    · rw [hat.pc false, hat.pc true]
    · rw [r1.1, r2.1]; exact ltp
    · rw [r1.2.2.2.2.1, r2.2.2.2.2.1]; exact lfpsr
    · rw [r1.2.2.1, r2.2.2.1]; exact ldit
    · rw [r1.2.2.2.2.2.1, r2.2.2.2.2.2.1]; exact lexcl
    · rw [r1.2.1, r2.2.1]; exact lst
    · rw [r1.2.2.2.1, r2.2.2.2.1]; exact los
  -- the callee
  have hf := hH.malloc env
  unfold CtCall Arm64Ct.CtCall Arm64Ct.CtCallOut at hf
  have f12 := hf.1 p' (T false) (T true) (hat.pc false) (stT false) (iT false) (iT true) (ns false)
    (ns true) pre1 pre2 lowT
  have refl2 : LowEq p'.sec (T true) (T true) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have f22 := hf.1 p' (T true) (T true) (hat.pc true) (stT true) (iT true) (iT true) (ns true)
    (ns true) pre2 pre2 refl2
  obtain ⟨t1, a1, q1⟩ := runTo_of_reaches f12.1
  obtain ⟨t2, a2, q2⟩ := runTo_of_reaches f22.1
  obtain ⟨ct, im1, im2, wo, low, post1, post2⟩ := f12.2 t1 t2 a1 a2 q1 q2
  obtain ⟨hek1, hd1, hcp1, hfresh1, hinvA1⟩ := post1
  obtain ⟨hek2, hd2, hcp2, hfresh2, hinvA2⟩ := post2
  obtain ⟨V, hV⟩ : ∃ V : Bool → State, V = fun b => bif b then t2 else t1 := ⟨_, rfl⟩
  have V1 : V false = t1 := by rw [hV]; rfl
  have V2 : V true = t2 := by rw [hV]; rfl
  have lowr := low.1
  have ptrEq : t2.regs.read 0 = t1.regs.read 0 := by
    refine (lowr 0#5 ?_).symm
    show ¬ (p'.sec.regs 0#5 ∨ ((0#5 : BitVec 5).toNat ≤ 18 ∧ ¬ (0#5 : BitVec 5) = 0#5))
    rw [hp', hsec']
    rintro (h | h)
    · exact hs0 h
    · exact h.2 rfl
  obtain ⟨ptr, hptr⟩ : ∃ ptr, ptr = t1.regs.read 0 := ⟨_, rfl⟩
  rw [← hptr] at hfresh1 hinvA1
  rw [ptrEq, ← hptr] at hfresh2 hinvA2
  have hfr1 : FreshBlock env.others p.L t1.mem ptr (p.req + 8) := by rw [hp'] at hfresh1; exact hfresh1
  have hfr2 : FreshBlock env.others p.L t2.mem ptr (p.req + 8) := by rw [hp'] at hfresh2; exact hfresh2
  have p48 : ptr.toNat + (p.req + 8) ≤ 2 ^ 48 := hfr1.2.2.2.1
  -- the state of both runs at the return of `malloc`
  have V_ : ∀ b, HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) (T b) (V b) ∧
      (V b).dit = (T b).dit ∧ ImageLoaded (V b) ∧ FreshBlock env.others p.L (V b).mem ptr (p.req + 8)
      ∧ (V b).regs.read 0 = ptr ∧ EnvKept (T b) (V b) := by
    intro b
    cases b
    · rw [V1]
      rw [hp'] at hcp1
      exact ⟨hcp1, hd1, im1, hfr1, hptr.symm, hek1⟩
    · rw [V2]
      rw [hp'] at hcp2
      exact ⟨hcp2, hd2, im2, hfr2, ptrEq.trans hptr.symm, hek2⟩
  have gV : Good V := fun b =>
    ⟨code_of_loaded (V_ b).2.2.1, (V_ b).1.1.1, (V_ b).2.1.trans ((hat.rest b).2.2.1.trans
      (good b).2.2)⟩
  have spV : ∀ b, (V b).sp = s1.sp - 32#64 := fun b => by
    rw [(V_ b).1.1.2.2.1, hat.sp b, hsp b]
  -- the frame survives the call
  have keepFr : ∀ b i, i < 32 → (V b).mem.read8 (s1.sp - 32#64 + BitVec.ofNat 64 i)
        = (T b).mem.read8 (s1.sp - 32#64 + BitVec.ofNat 64 i) ∧
      IsRw (V b).mem (s1.sp - 32#64 + BitVec.ofNat 64 i) := by
    intro b i hi
    have hin := hfr i hi
    have nfp : ¬ HeapCallFp env p.L p.stackLo (T b) (fun _ => False)
        (s1.sp - 32#64 + BitVec.ofNat 64 i) := by
      rintro (h | h | h | h | h)
      · exact h.2.1 (hAo _ hin)
      · exact hAimg _ hin (heapStatic_image' h)
      · have hh := h.2
        rw [hat.sp b, hsp b, toNat_add_of _ _ (by have := s1.sp.isLt; omega)] at hh
        omega
      · exact hAimg _ hin (errno_image' h)
      · exact h
    have m := (V_ b).1.2.1 _ nfp
    have k := (V_ b).1.2.2.1 _ (Or.inl (hAo _ hin))
    refine ⟨m.2.2, isRw_congr k ?_⟩
    exact isRw_congr ⟨(w b).perm _, (w b).vm _⟩ (hAstk b _ hin)
  have rdFr : ∀ b o, o + 8 ≤ 32 → (V b).mem.read64 (s1.sp - 32#64 + BitVec.ofNat 64 o)
      = (T b).mem.read64 (s1.sp - 32#64 + BitVec.ofNat 64 o) := by
    intro b o ho
    refine read64_congr (P := fun a => (V b).mem.read8 a = (T b).mem.read8 a) (fun _ h => h) _
      (fun i hi => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (keepFr b _ (by omega)).1
  have e00 : s1.sp - 32#64 + BitVec.ofNat 64 0 = s1.sp - 32#64 := BitVec.add_zero _
  have sv := fun b => saveM_read (S b).mem (s1.sp - 32#64) ((S b).regs.read 29#5)
    ((S b).regs.read 30#5) ((S b).regs.read 19#5)
  have mT : ∀ b, (T b).mem = saveM (S b).mem (s1.sp - 32#64) ((S b).regs.read 29#5)
      ((S b).regs.read 30#5) ((S b).regs.read 19#5) := fun b => by rw [hat.mem b, hsp b]
  -- the rest of the two runs
  have hblkV : ∀ b, RwN (V b).mem ptr 8 := fun b i hi =>
    ((V_ b).2.2.2.1.2.2.2.2 _ (inRange_add ptr (p.req + 8) i (by omega) (by omega))).1
  have run2 : Reach k S V (fun U => ∀ b, U b = { V b with
      regs := (((((V b).regs.write 0#5 (ptr + 8#64)).write 19#5 ((S b).regs.read 19#5)).write 29#5
        ((S b).regs.read 29#5)).write 30#5 ((S b).regs.read 30#5)),
      mem := (V b).mem.write64 ptr (BitVec.ofNat 64 p.req), sp := s1.sp - 32#64 + 32#64,
      pc := (S b).regs.read 30#5 }) := by
    refine malloc_post_exec S V gV (fun b => ?_) hraB ptr (BitVec.ofNat 64 p.req) (s1.sp - 32#64)
      hfr1.1 (fun b => (V_ b).2.2.2.2.1) (fun b => ?_) spV (by rw [spN]; omega) hblkV
      (fun b i hi => (keepFr b i hi).2) (fun i hi => ?_)
      (fun b => (S b).regs.read 29#5) (fun b => (S b).regs.read 30#5)
      (fun b => (S b).regs.read 19#5) (fun b => ?_) (fun b => ?_) (fun b => ?_)
      (fun _ => rfl) (fun b => by rw [hsp b, BitVec.sub_add_cancel]) (fun U h => h)
    · have e : (T b).regs.read 30 = 0x1006160#64 := hat.x30 b
      rw [(V_ b).1.1.2.1, e]
    · rw [(V_ b).1.1.2.2.2.1 19#5 (by decide) (by decide), hat.x19 b]
    · have hin := hfr i hi
      unfold Off
      refine Nat.le_of_not_lt (fun c => ?_)
      have hr : InRange ptr (p.req + 8) (s1.sp - 32#64 + BitVec.ofNat 64 i) := by
        have e := inRange_add ptr (p.req + 8)
          ((s1.sp - 32#64 + BitVec.ofNat 64 i - ptr).toNat) (by omega) (by omega)
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
          BitVec.sub_add_cancel] at e
      exact (hfr1.2.2.2.2 _ hr).2.2.1 (hAo _ hin)
    · have h := rdFr b 0 (by omega)
      rw [e00] at h
      rw [h, mT b]; exact (sv b).1
    · exact (rdFr b 8 (by omega)).trans ((congrArg (fun m => Mem.read64 m _) (mT b)).trans
        (sv b).2.1)
    · exact (rdFr b 16 (by omega)).trans ((congrArg (fun m => Mem.read64 m _) (mT b)).trans
        (sv b).2.2)
  obtain ⟨tr2, U, hpath2, hclean2, hU⟩ := run2 (fun b => by rw [spV b, hsp b, spN]; omega)
  have esp : s1.sp - 32#64 + 32#64 = s1.sp := BitVec.sub_add_cancel _ _
  have stop : ∀ b, CallStop (S b) (U b) := by
    intro b
    rw [hU b]
    exact Or.inl ⟨(gV b).2.1, rfl, by show s1.sp - 32#64 + 32#64 = (S b).sp; rw [esp, hsp b]⟩
  -- assemble the whole run of each side
  have whole : ∀ b (t' : State) (a : List Effect), V b = t' →
      RunTo (kernelProgram k) (CallStop (T b)) (T b) t' a →
      RunTo (kernelProgram k) (Q793.NStop (S b)) (S b) (U b) (tr ++ (a ++ tr2)) := by
    intro b t' a e q
    subst e
    have nest : RunTo (kernelProgram k) (Q793.NStop (T b)) (T b) (V b) a := by
      cases b
      · exact hf.2 p' (T false) (hat.pc false) (stT false) (iT false) (ns false) pre1 _ _ q
      · exact hf.2 p' (T true) (hat.pc true) (stT true) (iT true) (ns true) pre2 _ _ q
    refine (hpath b).append (Q793.nstop_compose nest ?_ ?_)
    · rw [hat.sp b, hsp b, spN]; omega
    · have := (hpath2 b).append (.here (Or.inl (stop b)))
      rwa [List.append_nil] at this
  have r1 := whole false t1 a1 V1 q1
  have r2 := whole true t2 a2 V2 q2
  rw [S1] at r1
  rw [S2] at r2
  have mU : ∀ b, (U b).mem = (V b).mem.write64 ptr (BitVec.ofNat 64 p.req) := fun b => by rw [hU b]
  have wU : ∀ b, Wrote (InRange ptr (p.req + 8)) (V b).mem (U b).mem := by
    intro b
    rw [mU b]
    refine Wrote.w64 _ (fun i hi => inRange_add _ _ i (by omega) (by omega)) (hblkV b)
  have x0U : ∀ b, (U b).regs.read 0 = ptr + 8#64 := by
    intro b
    rw [hU b]
    show ((((((V b).regs.write 0#5 (ptr + 8#64)).write 19#5 ((S b).regs.read 19#5)).write 29#5
        ((S b).regs.read 29#5)).write 30#5 ((S b).regs.read 30#5))).read 0#5 = _
    simp only [rd_write]
    simp (config := { decide := true }) only [if_true, if_false]
  have iU : ∀ b, ImageLoaded (U b) := by
    intro b
    refine imageLoaded_wrote (V_ b).2.2.1 (wU b) (fun a ha g => ?_) ?_
    · refine ((V_ b).2.2.2.1.2.2.2.2 a ha).2.2.2 ?_
      unfold InGot gotAddr gotLen at g
      show 0x1000000 ≤ a.toNat ∧ a.toNat < 0x1000000 + 0x12000
      have e : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
      rw [e] at g
      omega
    · intro r hr hfr' i hlt ha
      exact ((V_ b).2.2.2.1.2.2.2.2 _ ha).2.2.2 (frozenSeg_image r hr hfr' i hlt)
  have nU : (BitVec.ofNat 64 p.req).toNat = p.req := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have post : ∀ b (s : State), S b = s → s.sp = s1.sp →
      Inv env (p.L ++ [(ptr, p.req + 8)]) p.R (p.b - mallocPhysCost (p.req + 8))
        (p.n - mapCountCost (p.req + 8)) (p.t - mapByteCost (p.req + 8)) (V b) →
      EnvKept s (U b) ∧
      (U b).dit = s.dit ∧ HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s (U b) ∧
        (let u := (U b).regs.read 0
        FreshBlock env.others p.L (U b).mem (u - 8#64) (p.req + 8) ∧
        readLe (U b).mem (u - 8#64) 8 = p.req ∧
        Inv env (p.L ++ [(u - 8#64, p.req + 8)]) p.R (p.b - mallocPhysCost (p.req + 8))
          (p.n - mapCountCost (p.req + 8)) (p.t - mapByteCost (p.req + 8)) (U b)) := by
    intro b s es hsps hinv
    subst es
    have r := hat.rest b
    have wb := w b
    have wu := wU b
    have fb := (V_ b).2.2.2.1
    obtain ⟨⟨a1', a2', a3', a4', a5'⟩, mf, pk, c2, c3, c4, c5, c6, c7, c8⟩ := (V_ b).1
    have f : (U b).vregs = (V b).vregs ∧ (U b).tpidrEl0 = (V b).tpidrEl0 ∧ (U b).os = (V b).os ∧
        (U b).sp = s1.sp ∧ (U b).pc = (S b).regs.read 30#5 ∧ (U b).dit = (V b).dit ∧
        (U b).status = (V b).status := by
      rw [hU b]; exact ⟨rfl, rfl, rfl, esp, rfl, rfl, rfl⟩
    obtain ⟨fv, ftp, fos, fsp, fpc, fdit, fst⟩ := f
    have gen : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 19#5 → i ≠ 29#5 → i ≠ 30#5 →
        (U b).regs.read i = (V b).regs.read i := by
      intro i n0 n19 n29 n30
      rw [hU b]
      simp only [rd_write, if_neg n0, if_neg n19, if_neg n29, if_neg n30]
    have fr : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 →
        (U b).regs.read i = (S b).regs.read i := by
      intro i h19 h29
      have ne : ∀ j : BitVec 5, (j.toNat < 19 ∨ 29 < j.toNat) → i ≠ j := by
        intro j hj e; rw [e] at h19 h29; omega
      by_cases c : i = 29#5
      · rw [hU b, c]; simp only [rd_write]
        simp (config := { decide := true }) only [if_true, if_false]
      by_cases c' : i = 19#5
      · rw [hU b, c']; simp only [rd_write]
        simp (config := { decide := true }) only [if_true, if_false]
      rw [gen i (ne _ (by decide)) c' c (ne _ (by decide)), a4' i h19 h29,
        hat.keep b i (ne _ (by decide)) (ne _ (by decide)) c' c (ne _ (by decide))]
    have eu : (U b).regs.read 0 - 8#64 = ptr := by rw [x0U b, BitVec.add_sub_cancel]
    have ek1 : EnvKept (S b) (T b) := envKept_of_wrote wb hAimg r.1
    have ek3 : EnvKept (V b) (U b) := envKept_of_wrote wu (fun a h => (fb.2.2.2.2 a h).2.2.2) ftp
    refine ⟨envKept_trans' (envKept_trans' ek1 (V_ b).2.2.2.2.2) ek3,
      fdit.trans ((V_ b).2.1.trans r.2.2.1), ⟨⟨fst.trans (gV b).2.1, fpc, fsp.trans hsps.symm,
      fr, fun i h8 h15 => ?_⟩, fun a ha => ?_, fun a ha => ?_,
      by rw [fos]; exact c2.trans (by rw [r.2.2.2.1]),
      by rw [fos]; exact c3.trans (by rw [r.2.2.2.1]),
      by rw [fos]; exact c4.trans (by rw [r.2.2.2.1]),
      by rw [fos]; exact c5.trans (by rw [r.2.2.2.1]),
      by rw [fos]; exact c6.trans (by rw [r.2.2.2.1]),
      by rw [fos]; exact c7.trans (by rw [r.2.2.2.1]),
      by rw [fos]; exact c8.trans (by rw [r.2.2.2.1])⟩, ?_⟩
    · rw [fv, a5' i h8 h15, r.2.2.2.2.2.2]
    · have na : ¬ A a := fun h => ha (Or.inr (Or.inr (Or.inl (by rw [hsps, ← hA]; exact h))))
      have nb : ¬ InRange ptr (p.req + 8) a := fun h =>
        ha (Or.inl ⟨(fb.2.2.2.2 a h).2.1, (fb.2.2.2.2 a h).2.2.1, (fb.2.2.2.2 a h).2.2.2⟩)
      have hfp : ¬ HeapCallFp env p.L p.stackLo (T b) (fun _ => False) a := by
        rintro (h | h | h | h | h)
        · exact ha (Or.inl h)
        · exact ha (Or.inr (Or.inl h))
        · rw [hat.sp b, hsp b] at h
          exact na (belowA a h)
        · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact h
      have m := mf a hfp
      exact ⟨(wu.perm a).trans (m.1.trans (wb.perm a)), (wu.vm a).trans (m.2.1.trans (wb.vm a)),
        (wu.rd a nb).trans (m.2.2.trans (wb.rd a na))⟩
    · have m := pk a ha
      exact ⟨(wu.perm a).trans (m.1.trans (wb.perm a)), (wu.vm a).trans (m.2.trans (wb.vm a))⟩
    · show FreshBlock env.others p.L (U b).mem ((U b).regs.read 0 - 8#64) (p.req + 8) ∧
        readLe (U b).mem ((U b).regs.read 0 - 8#64) 8 = p.req ∧
        Inv env (p.L ++ [((U b).regs.read 0 - 8#64, p.req + 8)]) p.R
          (p.b - mallocPhysCost (p.req + 8)) (p.n - mapCountCost (p.req + 8))
          (p.t - mapByteCost (p.req + 8)) (U b)
      rw [eu]
      refine ⟨⟨fb.1, fb.2.1, fb.2.2.1, fb.2.2.2.1, fun a ha => ⟨wu.isRw (fb.2.2.2.2 a ha).1,
        (fb.2.2.2.2 a ha).2⟩⟩, ?_, ?_⟩
      · rw [← readLe_read64, mU b, read64_write64_same, nU]
      · refine hH.frame env _ _ _ _ _ (V b) (U b) hinv
          ⟨fun a => ⟨wu.perm a, wu.vm a⟩, fun a hl _ _ => wu.rd a (fun h => hl ?_), by rw [fos],
            by rw [fos], ?_, ftp⟩
        · exact ⟨(ptr, p.req + 8), List.mem_append_right _ (List.mem_singleton.mpr rfl), h⟩
        unfold CpuState.physMemAvail
        first | rw [fos] | skip
  have iv1 : Inv env (p.L ++ [(ptr, p.req + 8)]) p.R (p.b - mallocPhysCost (p.req + 8))
      (p.n - mapCountCost (p.req + 8)) (p.t - mapByteCost (p.req + 8)) (V false) := by
    rw [V1]; rw [hp'] at hinvA1; exact hinvA1
  have iv2 : Inv env (p.L ++ [(ptr, p.req + 8)]) p.R (p.b - mallocPhysCost (p.req + 8))
      (p.n - mapCountCost (p.req + 8)) (p.t - mapByteCost (p.req + 8)) (V true) := by
    rw [V2]; rw [hp'] at hinvA2; exact hinvA2
  have p1 := post false s1 S1 rfl iv1
  have p2 := post true s2 S2 lsp.symm iv2
  have c1 := stop false
  have c2 := stop true
  rw [S1] at c1
  rw [S2] at c2
  refine ⟨U false, U true, tr ++ (a1 ++ tr2), tr ++ (a2 ++ tr2), r1, r2, c1, c2,
    ctTraceEquiv_prefix hclean (ctTraceEquiv_suffix hclean2 ct), iU false, iU true, (), ?_,
    p1, p2⟩
  -- low equivalence at the return
  have lowV : LowEq (heapSecOut p' (T false)) (V false) (V true) := by rw [V1, V2]; exact low
  obtain ⟨vreg, vvl, vvh, vfl, vperm, vvm, vmem, vsp, vpc, vtp, vfp, vdit, vex, vst, vos⟩ := lowV
  have ff : ∀ b, (U b).vregs = (V b).vregs ∧ (U b).pstate = (V b).pstate ∧
      (U b).tpidrEl0 = (V b).tpidrEl0 ∧ (U b).os = (V b).os ∧ (U b).sp = s1.sp - 32#64 + 32#64 ∧
      (U b).pc = (S b).regs.read 30#5 ∧ (U b).dit = (V b).dit ∧ (U b).status = (V b).status ∧
      (U b).fpsr = (V b).fpsr ∧ (U b).exclFails = (V b).exclFails := by
    intro b
    rw [hU b]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨v1, ps1, tp1, os1, sp1, pc1, d1, st1, fp1, ex1⟩ := ff false
  obtain ⟨v2, ps2, tp2, os2, sp2, pc2, d2, st2, fp2, ex2⟩ := ff true
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : ¬ (p.sec.regs i ∨ (i.toNat ≤ 18 ∧ ¬ i = 0#5)) := hi
    by_cases c0 : i = 0#5
    · have a := x0U false
      have c := x0U true
      change (U false).regs.read 0#5 = _ at a
      change (U true).regs.read 0#5 = _ at c
      rw [c0, a, c]
    have orig : ∀ j : BitVec 5, j = 19#5 ∨ j = 29#5 ∨ j = 30#5 →
        ∀ b, (U b).regs.read j = (S b).regs.read j := by
      intro j hj b
      rw [hU b]
      rcases hj with e | e | e <;> subst e <;> simp only [rd_write] <;>
        simp (config := { decide := true }) only [if_true, if_false]
    by_cases c : i = 19#5 ∨ i = 29#5 ∨ i = 30#5
    · rw [orig i c false, orig i c true, S1, S2]
      exact lreg i (fun h => hi' (Or.inl h))
    have n19 : i ≠ 19#5 := fun e => c (Or.inl e)
    have n29 : i ≠ 29#5 := fun e => c (Or.inr (Or.inl e))
    have n30 : i ≠ 30#5 := fun e => c (Or.inr (Or.inr e))
    have gen : ∀ b, (U b).regs.read i = (V b).regs.read i := by
      intro b
      rw [hU b]
      simp only [rd_write, if_neg c0, if_neg n19, if_neg n29, if_neg n30]
    rw [gen false, gen true]
    refine vreg i ?_
    show ¬ (p'.sec.regs i ∨ (i.toNat ≤ 18 ∧ ¬ i = 0#5))
    rw [hp', hsec']; exact hi'
  · intro i hi
    rw [v1, v2]
    refine vvl i ?_
    show ¬ (p'.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15))
    rw [hp', hsec']; exact hi
  · exact fun i hi => absurd trivial hi
  · exact fun h => absurd trivial h
  · intro a; rw [(wU false).perm a, (wU true).perm a]; exact vperm a
  · intro a; rw [(wU false).vm a, (wU true).vm a]; exact vvm a
  · intro a ha
    have ha' : ¬ (p.sec.mem a ∨ stackBelow p.stackLo s1.sp a) := ha
    rw [mU false, mU true]
    refine same_w64 _ _ (vmem a ?_)
    show ¬ (p'.sec.mem a ∨ stackBelow p'.stackLo (T false).sp a)
    rw [hp', hsec', hat.sp false, hsp false]
    rintro ((h | h) | h)
    · exact ha' (Or.inl h)
    · exact ha' (Or.inr (hA ▸ h))
    · exact ha' (Or.inr (hA ▸ belowA a h))
  · rw [sp1, sp2]
  · rw [pc1, pc2]; rw [S1, S2]; exact lreg 30#5 hs30
  · rw [tp1, tp2]; exact vtp
  · rw [fp1, fp2]; exact vfp
  · rw [d1, d2]; exact vdit
  · rw [ex1, ex2]; exact vex
  · rw [st1, st2]; exact vst
  · rw [os1, os2]; exact vos

/-- M6: the three fields of `OsslOk` from `HeapOk_v2`. -/
theorem osslOk_of_heapOk_v2' (k : State → State)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (hH : HeapOk_v2 (kernelProgram k) Inv) : OsslOk (kernelProgram k) Inv :=
  ⟨fun env => ossl_malloc k Inv hH env, fun env => ossl_free_null k Inv hH env,
    fun env => ossl_free k Inv hH env⟩

end Q793.Ossl
end

section
open ChachaPolyCt

theorem Q793.Ossl.osslOk_of_heapOk_v2 :
    ∀ k, KernelOk k → ∀ HInv, HeapOk_v2 (kernelProgram k) HInv → OsslOk (kernelProgram k) HInv :=
  fun k _ HInv hH => Q793.Ossl.osslOk_of_heapOk_v2' k HInv hH
end

open ChachaPolyCt in
theorem solution :
    ∀ k, KernelOk k → ∀ HInv, HeapOk_v2 (kernelProgram k) HInv → OsslOk (kernelProgram k) HInv :=
  Q793.Ossl.osslOk_of_heapOk_v2
