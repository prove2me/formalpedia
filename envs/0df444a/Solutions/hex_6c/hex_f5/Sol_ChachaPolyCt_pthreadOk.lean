-- Prove2me | solution 1 for ChachaPolyCt.pthreadOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T18:25:37.360942+00:00
-- url     : https://prove2.me/submissions/7f2cad8a-355b-4964-9bf9-6d1c6cd4e454

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Std.Tactic.BVDecide
import Definitions.hex_15.hex_15.Def_ChachaPolyCt_Pthread

section
section
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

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

end Q772

namespace Q772

theorem rwN_sub {m : Memory} {x : BitVec 64} {n : Nat} (h : RwN m x n) (o k : Nat)
    (hk : o + k ≤ n) : RwN m (x + BitVec.ofNat 64 o) k := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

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

/-- `StaysNested`'s stop: a return, a stack pointer above the entry one, or a pc in `main`. -/
def NStop (t u : State) : Prop := CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- A run to the call's stop that is also a run to `NStop`. -/
def Runs (k : State → State) (t s s' : State) (tr : List Effect) : Prop :=
  RunTo (kernelProgram k) (CallStop t) s s' tr ∧ RunTo (kernelProgram k) (NStop t) s s' tr

/-- Given that the current stack pointers are at most the entry ones, both runs reach `Q`. -/
def Reach (k : State → State) (s₀ S : Bool → State) (Q : (Bool → State) → Prop) : Prop :=
  (∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat) →
  ∃ tr S', (∀ b, Runs k (s₀ b) (S b) (S' b) tr) ∧ Clean tr ∧ Q S'

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem Reach.done (hs : ∀ b, CallStop (s₀ b) (S b)) (h : Q S) : Reach k s₀ S Q :=
  fun _ => ⟨[], S, fun b => ⟨.here (hs b), .here (Or.inl (hs b))⟩,
    fun _ h => (List.not_mem_nil h).elim, h⟩

theorem not_inMain_of (o : Nat) (pcv : BitVec 64) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) : ¬ InMain pcv := by
  subst ha
  unfold InMain
  rw [BitVec.toNat_ofNat]
  omega

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  intro hS
  obtain ⟨tr, S', hr, hcl, hq⟩ := h (fun b => hspf b (hS b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho.1 h4, hdec]
  refine ⟨(.pc pcv :: eff) ++ tr, S', fun b => ?_, ?_, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    have ncs : ¬ CallStop (s₀ b) (S b) := by
      rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
      · rw [hpc b] at h1; exact hra b h1
      · rw [(hg b).2.1] at h1; cases h1
      · rw [(hg b).2.1] at h1; cases h1
    refine ⟨.step ncs hstep (hr b).1, .step ?_ hstep (hr b).2⟩
    rintro (h1 | h1 | h1)
    · exact ncs h1
    · exact absurd (hS b) (Nat.not_le.mpr h1)
    · rw [hpc b] at h1; exact not_inMain_of o pcv ha ho h1
  · intro e he'
    rw [List.cons_append, List.mem_cons, List.mem_append] at he'
    rcases he' with rfl | h | h
    · rfl
    · exact hc e h
    · exact hcl e h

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

/-- A DIT-covered instruction without effects of its own. -/
theorem stepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  refine step pcv o i [] f hdec ha ho h4 hi hg hpc hra hx (fun b => ?_) clean_nil h hspf
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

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
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (canRead_rw (hr b)) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (canRead_rw (hr b))

theorem stepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : Reach k s₀ (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b),
      pc := pcv + 4#64 }) Q) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write _ _) h
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

/-- `ldp x_d1, x_d2` of two doublewords, without write-back. -/
theorem stepLdp (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      pc := pcv + 4#64 }) Q) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => { s with regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h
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
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw1 : ∀ b, RwN (S b).mem ea 8) (hw2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b), pc := pcv + 4#64 }) Q) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b),
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h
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
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hw1 : ∀ b, RwN (S b).mem (sp + off) 8) (hw2 : ∀ b, RwN (S b).mem (sp + off + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (sp + off).toNat ≤ (s₀ b).sp.toNat) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite (sp + off) 8, .memWrite (sp + off + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h (fun b hb => hspf b hb)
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
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hr1 : ∀ b, RwN (S b).mem sp 8) (hr2 : ∀ b, RwN (S b).mem (sp + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 sp = v1 b) (hv2 : ∀ b, (S b).mem.read64 (sp + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (sp + off).toNat ≤ (s₀ b).sp.toNat) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead sp 8, .memRead (sp + 8#64) 8]
    (fun b s => { s with
      regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), sp := sp + off,
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h (fun b hb => hspf b hb)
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

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both conjuncts of `CtCallOut` from lockstep runs that are also runs to `NStop`. -/
theorem ctCall_of_runs (k : State → State) {entry : BitVec 64}
    {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ → Pre p s₁ → Pre p s₂ → LowEq (secIn p) s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, Runs k s₁ s₁ s₁' tr₁ ∧ Runs k s₂ s₂ s₂' tr₂ ∧ ctTraceEquiv tr₁ tr₂ ∧
        ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧ Post p w s₁ s₁' ∧ Post p w s₂ s₂') :
    CtRun (kernelProgram k) entry CallStop Pre secIn secOut Post ∧
    ∀ p s, s.pc = entry → s.status = .Running → ImageLoaded s → ¬ CallStop s s → Pre p s →
      StaysNested (kernelProgram k) s := by
  refine ⟨ctRun_of_runs k (fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_), ?_⟩
  · obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, rest⟩ := H p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨s₁', s₂', tr₁, tr₂, r1.1, r2.1, rest⟩
  · intro p s h1 h2 h3 h5 h7 v tr hv
    obtain ⟨s', -, tr', -, r1, -⟩ :=
      H p s s h1 h2 h3 h3 h5 h5 h7 h7 (lowEq_refl _ s)
    obtain ⟨e1, e2⟩ := runTo_det k r1.1 hv
    subst e1; subst e2
    exact r1.2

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

/-- A DIT-covered instruction without effects of its own, the next states given. -/
theorem stepI (pcv : BitVec 64) (o : Nat) (i : Instr) (T : Bool → State)
    (hdec : decode (word o) = some i) (hg : Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (h : Reach k s₀ T Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (T b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ S Q :=
  stepA pcv o i (fun b _ => T b) hdec ha ho h4 hi hcov hbase hg hpc hra hx h hspf

/-! ## What a leaf call keeps -/

theorem read_write (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

theorem hi_write (rf : RegFile) (i : BitVec 5) (v : BitVec 64) (j : BitVec 5) (hj : 18 < j.toNat)
    (hi : i.toNat ≤ 18) : (rf.write i v).read j = rf.read j := by
  rw [read_write, if_neg (by rintro rfl; omega)]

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
# q790: the pthread contracts (M4), common part

`pth_call` reduces a `PlainCall` with `pthSecOut` to a lockstep run (`Q772.Reach`) of the two
entry states to final states satisfying `Fin` (what a pthread call keeps) and the contract's own
postcondition. The executor is q772's (`Solutions/Q772/Exec.lean`).
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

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

theorem imageLoaded_of {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hg : ∀ x, A x → ¬ InGot x) (hrw : ∀ x, A x → IsRw s.mem x) :
    ImageLoaded s' := by
  refine imageLoaded_wrote h w hg (fun r hr hfr i hi ha => ?_)
  have hp := (h.1 r hr hfr i hi).1
  rw [(hrw _ ha).1] at hp
  have e : r.perm = Perm.rw := (Option.some.inj hp).symm
  rw [e] at hfr
  exact absurd hfr (by decide)

theorem frozen_img : ∀ a, FrozenStatic a → InImage a := by
  intro a h; simp only [InRange, FrozenStatic, InGot, InVmlock, vmlockAddr, InThreadDesc, InErrno, InImage,
    gotAddr, gotLen, libcAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *; omega

/-- What a pthread call keeps, from the entry states `E` to the final states `T`. -/
structure Fin (sec : Secrets) (stackLo : BitVec 64) (sh : PlainShape) (E T : Bool → State) :
    Prop where
  status : ∀ b, (T b).status = .Running
  pc : ∀ b, (T b).pc = (E b).regs.read 30
  sp : ∀ b, (T b).sp = (E b).sp
  regs : ∀ b (i : BitVec 5), 18 < i.toNat → (T b).regs.read i = (E b).regs.read i
  vregs : ∀ b, (T b).vregs = (E b).vregs
  tp : ∀ b, (T b).tpidrEl0 = (E b).tpidrEl0
  fpsr : ∀ b, (T b).fpsr = (E b).fpsr
  dit : ∀ b, (T b).dit = (E b).dit
  os : ∀ b, (T b).os = (E b).os
  excl : (T false).exclFails = (T true).exclFails
  mem : ∀ b, Wrote (fun a => PlainOut sh a ∨ stackBelow stackLo (E b).sp a) (E b).mem (T b).mem
  out : ∀ a, PlainOut sh a → ¬ sec.mem a → (T false).mem.read8 a = (T true).mem.read8 a
  x0 : (T false).regs.read 0 = (T true).regs.read 0

/-- The closing step: `LowEq` of the secrets after the call, and for both runs `EnvKept`, `dit`,
`PlainPost` and `ImageLoaded`. -/
theorem close {p : PlainArgs PthArgs} {sh : PlainShape} {E T : Bool → State}
    (hl : LowEq p.sec (E false) (E true)) (hpre : ∀ b, PlainPre p.sec p.stackLo sh (E b))
    (himg : ∀ b, ImageLoaded (E b)) (hf : Fin p.sec p.stackLo sh E T) :
    LowEq (pthSecOut p (E false)) (T false) (T true) ∧
      ∀ b, ImageLoaded (T b) ∧ EnvKept (E b) (T b) ∧ (T b).dit = (E b).dit ∧
        PlainPost p.stackLo sh (E b) (T b) := by
  obtain ⟨lreg, lvl, lvh, -, lperm, lvm, lmem, lsp, -, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hl
  have h30 : (E false).regs.read 30 = (E true).regs.read 30 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hpre false
    exact lreg 30 h
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => ?_, fun a => ?_, fun a => ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun b => ?_⟩
  · simp only [pthSecOut, Secrets.afterCall] at hi
    by_cases h18 : i.toNat ≤ 18
    · have hp : i = 0#5 := Classical.byContradiction fun h => hi (Or.inr ⟨h18, h⟩)
      rw [hp]; exact hf.x0
    · rw [hf.regs false i (by omega), hf.regs true i (by omega)]
      exact lreg i (fun h => hi (Or.inl h))
  · simp only [pthSecOut, Secrets.afterCall] at hi
    rw [hf.vregs false, hf.vregs true]
    exact lvl i (fun h => hi (Or.inl h))
  · exact (hi trivial).elim
  · exact (h trivial).elim
  · rw [(hf.mem false).perm, (hf.mem true).perm]; exact lperm a
  · rw [(hf.mem false).vm, (hf.mem true).vm]; exact lvm a
  · simp only [pthSecOut, Secrets.afterCall] at ha
    have hs : ¬ p.sec.mem a := fun h => ha (Or.inl h)
    have hb : ¬ stackBelow p.stackLo (E false).sp a := fun h => ha (Or.inr h)
    by_cases ho : PlainOut sh a
    · exact hf.out a ho hs
    · rw [(hf.mem false).rd a (by rintro (h | h); exact ho h; exact hb h),
        (hf.mem true).rd a (by rintro (h | h); exact ho h; exact hb (lsp ▸ h))]
      exact lmem a hs
  · rw [hf.sp, hf.sp]; exact lsp
  · rw [hf.pc, hf.pc]; exact h30
  · rw [hf.tp, hf.tp]; exact ltp
  · rw [hf.fpsr, hf.fpsr]; exact lfpsr
  · rw [hf.dit, hf.dit]; exact ldit
  · exact hf.excl
  · rw [hf.status, hf.status]
  · rw [hf.os, hf.os]; exact los
  · obtain ⟨-, -, -, -, -, -, -, -, hrw, -, hfz, hst⟩ := hpre b
    have nfz : ∀ a, PlainOut sh a ∨ stackBelow p.stackLo (E b).sp a → ¬ FrozenStatic a := by
      rintro a (⟨y, hy, hx⟩ | hx) hz
      · exact hfz y hy a hx hz
      · exact (hst.2.2 a hx).2 (frozen_img a hz)
    refine ⟨imageLoaded_of (himg b) (hf.mem b) (fun x hx hg => nfz x hx (Or.inl hg)) ?_,
      ⟨hf.tp b, fun a _ => ⟨(hf.mem b).perm a, (hf.mem b).vm a⟩,
        fun a ha => (hf.mem b).rd a (fun h => nfz a h ha)⟩, hf.dit b, ?_⟩
    · rintro x (⟨y, hy, hx⟩ | hx)
      · exact hrw y hy x hx
      · exact (hst.2.2 x hx).1
    · refine ⟨⟨hf.status b, hf.pc b, hf.sp b, fun i h _ => hf.regs b i (by omega),
          fun i _ _ => by rw [hf.vregs b]⟩,
        fun a ha => ⟨(hf.mem b).perm a, (hf.mem b).vm a, (hf.mem b).rd a ha⟩,
        fun a _ => ⟨(hf.mem b).perm a, (hf.mem b).vm a⟩, hf.os b, hf.tp b, hf.dit b⟩

/-- A pthread contract from a lockstep run of the two entry states. -/
theorem pth_call {k : State → State} {entry : BitVec 64} {sh : PlainArgs PthArgs → PlainShape}
    {pre : PlainArgs PthArgs → State → Prop} {post : PlainArgs PthArgs → State → State → Prop}
    (H : ∀ (p : PlainArgs PthArgs) (E : Bool → State), (∀ b, (E b).pc = entry) → Good E →
      (∀ b, ImageLoaded (E b)) →
      (∀ b, EnvOk (E b) ∧ (E b).sp.toNat % 16 = 0 ∧ (E b).regs.read 30 ∈ returnSites entry ∧
        PlainPre p.sec p.stackLo (sh p) (E b) ∧ pre p (E b)) →
      LowEq p.sec (E false) (E true) →
      Reach k E E (fun T => Fin p.sec p.stackLo (sh p) E T ∧ ∀ b, post p (E b) (T b))) :
    PlainCall (kernelProgram k) entry sh pre pthSecOut post := by
  unfold PlainCall CtCall
  refine ctCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hev1, hdit1, hsp1, hra1, hpre1, hq1⟩ := h1
  obtain ⟨hev2, hdit2, hsp2, hra2, hpre2, hq2⟩ := h2
  let E : Bool → State := fun b => bif b then s2 else s1
  have E1 : E false = s1 := rfl
  have E2 : E true = s2 := rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (E b) := by
    intro P a c b; cases b
    · exact a
    · exact c
  have hrun2 : s2.status = .Running := by
    have := hlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [← this]; exact hrun1
  have hpc2 : s2.pc = entry := by
    have := hlow.2.2.2.2.2.2.2.2.1; rw [← this]; exact hpc1
  have himg : ∀ b, ImageLoaded (E b) := @both (fun s => ImageLoaded s) hi1 hi2
  have hpre : ∀ b, PlainPre p.sec p.stackLo (sh p) (E b) := @both _ hpre1 hpre2
  have gE : Good E := @both (fun s => Code s.mem ∧ s.status = .Running ∧ s.dit = true)
    ⟨code_of_loaded hi1, hrun1, hdit1⟩ ⟨code_of_loaded hi2, hrun2, hdit2⟩
  obtain ⟨tr, T, hr, hcl, hfin, hpost⟩ := H p E (@both (fun s => s.pc = entry) hpc1 hpc2) gE himg
    (@both (fun s => EnvOk s ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites entry ∧
        PlainPre p.sec p.stackLo (sh p) s ∧ pre p s) ⟨hev1, hsp1, hra1, hpre1, hq1⟩
      ⟨hev2, hsp2, hra2, hpre2, hq2⟩) hlow (fun _ => Nat.le_refl _)
  obtain ⟨c1, c2⟩ := close (p := p) hlow hpre himg hfin
  obtain ⟨i1, k1, d1, q1⟩ := c2 false
  obtain ⟨i2, k2, d2, q2⟩ := c2 true
  exact ⟨T false, T true, tr, tr, hr false, hr true, ctTraceEquiv_of_clean hcl, i1, i2, (), c1,
    ⟨k1, d1, q1, hpost false⟩, ⟨k2, d2, q2, hpost true⟩⟩

/-! ## Steps -/

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- One instruction with the given effects and next states. -/
theorem stepE (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (word o) = some i) (hg : Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Clean eff)
    (h : Reach k s₀ T Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (T b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ S Q :=
  step pcv o i eff (fun b _ => T b) hdec ha ho h4 hi hg hpc hra hx he hc h hspf

theorem canRead_of {m : Memory} : ∀ {a : BitVec 64} {n : Nat},
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  intro a n
  induction n generalizing a with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have h0 := h 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    have hr := ih (a := a + 1#64) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc a, BitVec.add_comm (BitVec.ofNat 64 i),
        ← BitVec.add_assoc] at this)
    obtain ⟨⟨p, hp, hpr⟩, hm⟩ := h0
    unfold Mem.canRead at hr ⊢
    simp only [Mem.allPerm, Mem.allMetaReadable, hp, hpr, hm, Bool.true_and]
    simp only [Bool.and_eq_true] at hr ⊢
    exact hr

theorem clean_nonDit' (l : List (BitVec 64)) : Clean [.nonDit l] := by
  intro e h; simp at h; subst h; rfl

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

end Q790

end
end

section
section
/-! # q790: `pthread_once` on a done control word (`PthreadOk.onceDone`) -/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

theorem returnSites_once : returnSites pthreadOnceAddr = [0x10066e8#64, 0x100678c#64] := by
  decide +kernel

/-- The bytes `[a, a + n)` of a no-wrap buffer. -/
theorem inBuf_add {x : BitVec 64} {n i : Nat} (h : x.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    InBuf (x, n) (x + BitVec.ofNat 64 i) := by
  show x.toNat ≤ _ ∧ _ < x.toNat + n
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem onceDoneOk (k : State → State) :
    PlainCall (kernelProgram k) pthreadOnceAddr (pthShape 2 [])
      (fun p s => PubIn p s (p.arg.a0, 4) ∧ readLe s.mem p.arg.a0 4 = 2)
      pthSecOut (fun _ _ s => retInt s = 0#32) := by
  refine pth_call fun p E hpc gE himg hpre hlow => ?_
  have hx0 : ∀ b, (E b).regs.read 0#5 = p.arg.a0 := fun b =>
    (hpre b).2.2.2.1.1.1 0 (by simp [pthShape]) (by omega)
  have hrd : ∀ b i, i < 4 → IsReadable (E b).mem (p.arg.a0 + BitVec.ofNat 64 i) := fun b i hi =>
    ((hpre b).2.2.2.2.1.1.2 _ (inBuf_add (hpre b).2.2.2.2.1.1.1 hi)).1
  have h32 : ∀ b, (E b).mem.read32 p.arg.a0 = 2#32 := fun b => by
    have := (hpre b).2.2.2.2.2
    rw [readLe_4] at this
    exact BitVec.eq_of_toNat_eq this
  have hra : ∀ b, (E b).regs.read 30 = 0x10066e8#64 ∨ (E b).regs.read 30 = 0x100678c#64 := by
    intro b
    have := (hpre b).2.2.1
    rw [returnSites_once] at this
    simpa using this
  have ra : ∀ pcv : BitVec 64, pcv ≠ 0x10066e8#64 → pcv ≠ 0x100678c#64 →
      ∀ b, pcv ≠ (E b).regs.read 30 := by
    intro pcv h1 h2 b; rcases hra b with h | h <;> rw [h] <;> assumption
  -- ldr w2, [x0]
  let T1 : Bool → State := fun b => { E b with regs := (E b).regs.write 2#5 2#64, pc := 0x100e634#64 }
  refine stepE 0x100e630#64 0xd630 (.ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64))
    [.memRead p.arg.a0 4] T1 rfl gE hpc (ra _ (by decide) (by decide)) (fun b => ?_) (fun b => ?_)
    (clean_read _ _) ?_
  · have hea : evalAddrMode (E b) (.Offset (.gpr 0#5) 0#64) = (p.arg.a0, none) := by
      simp [evalAddrMode, CpuState.readReg64, hx0 b]
    rw [exec_ldr (E b) .W32 .W32 2#5 _ p.arg.a0 2#64 rfl rfl hea (canRead_of (hrd b))
      (by simp [ldVal, Mem.readSized, h32 b]), hpc b]
    rfl
  · exact eff_ldr _ _ _ _ _ _ p.arg.a0 (gE b).2.2 rfl
      (by simp [evalAddrMode, CpuState.readReg64, hx0 b]) (canRead_of (hrd b))
  have g1 : Good T1 := fun b => gE b
  -- cmp w2, #2
  let T2 : Bool → State := fun b => { T1 b with pstate := { z := true, c := true }, pc := 0x100e638#64 }
  refine stepI 0x100e634#64 0xd634 (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false) T2 rfl g1
    (fun b => rfl) (ra _ (by decide) (by decide)) (fun b => ?_) ?_
  · have h : (T1 b).regs.read 2#5 = 2#64 := by simp [T1, read_write]
    simp [T2, execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, h, evalAddSub, CpuState.writeReg, CpuState.writeReg64,
      CpuState.setPState, CpuState.advancePC]
    exact ⟨rfl, by decide⟩
  have g2 : Good T2 := fun b => gE b
  -- b.eq 0x100e640
  let T3 : Bool → State := fun b => { T2 b with pc := 0x100e640#64 }
  refine stepI 0x100e638#64 0xd638 (.bCond .EQ 8#64) T3 rfl g2 (fun b => rfl)
    (ra _ (by decide) (by decide)) (fun b => ?_) ?_
  · have hc : ConditionHolds .EQ (T2 b).pstate = true := rfl
    simp only [execInstPure, hc, if_true, CpuState.setPC]
    rfl
  have g3 : Good T3 := fun b => gE b
  -- dmb ish
  let T4 : Bool → State := fun b => { T3 b with pc := 0x100e644#64 }
  refine stepI 0x100e640#64 0xd640 (.barrier 0xb#4 0x5#3) T4 rfl g3 (fun b => rfl)
    (ra _ (by decide) (by decide)) (fun b => ?_) ?_
  · simp only [execInstPure, CpuState.advancePC]; rfl
  have g4 : Good T4 := fun b => gE b
  -- mov w0, #0
  let T5 : Bool → State := fun b => { T4 b with regs := (T4 b).regs.write 0#5 0#64, pc := 0x100e648#64 }
  refine stepI 0x100e644#64 0xd644 (.moveWide .W32 .MOVZ (.gpr 0#5) 0#16 0) T5 rfl g4 (fun b => rfl)
    (ra _ (by decide) (by decide)) (fun b => ?_) ?_
  · simp [T5, execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
    rfl
  have g5 : Good T5 := fun b => gE b
  have r30 : ∀ b, (T5 b).regs.read 30#5 = (E b).regs.read 30 := fun b => by
    simp [T5, T4, T3, T2, T1, read_write]
  -- ret
  let T6 : Bool → State := fun b => { T5 b with pc := (E b).regs.read 30 }
  refine stepI 0x100e648#64 0xd648 (.ret (.gpr 30#5)) T6 rfl g5 (fun b => rfl)
    (ra _ (by decide) (by decide)) (fun b => ?_) ?_
  · have h : (T5 b).readReg64 (.gpr 30#5) = (E b).regs.read 30 := r30 b
    simp only [execInstPure, h, CpuState.setPC]
    rfl
  refine Reach.done (fun b => Or.inl ⟨(gE b).2.1, rfl, rfl⟩) ⟨?_, fun b => ?_⟩
  · refine ⟨fun b => (gE b).2.1, fun b => rfl, fun b => rfl, fun b i hi => ?_, fun b => rfl,
      fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, hlow.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun b => Wrote.refl _ _, fun a ha => ?_, ?_⟩
    · show ((((E b).regs.write 2#5 2#64).write 0#5 0#64).read i) = _
      rw [hi_write _ _ _ _ hi (by decide), hi_write _ _ _ _ hi (by decide)]
    · obtain ⟨x, hx, -⟩ := ha; simp [pthShape] at hx
    · show ((((E false).regs.write 2#5 2#64).write 0#5 0#64).read 0#5) =
        ((((E true).regs.write 2#5 2#64).write 0#5 0#64).read 0#5)
      simp [read_write]
  · show (((((E b).regs.write 2#5 2#64).write 0#5 0#64).read 0#5).setWidth 32) = 0#32
    simp [read_write]

end Q790

end
end

section
section
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The parts of the machine state the Poly1305 code changes (besides the program counter). -/
structure Vw where
  r : BitVec 5 → BitVec 64
  sp : BitVec 64
  ps : PState
  m : Memory
  v : BitVec 5 → BitVec 128

def setR (V : Vw) (d : BitVec 5) (x : BitVec 64) : Vw :=
  ⟨fun i => if i = d then x else V.r i, V.sp, V.ps, V.m, V.v⟩
def setM (V : Vw) (m : Memory) : Vw := ⟨V.r, V.sp, V.ps, m, V.v⟩
def setVr (V : Vw) (d : BitVec 5) (x : BitVec 128) : Vw :=
  ⟨V.r, V.sp, V.ps, V.m, fun i => if i = d then x else V.v i⟩

def set (r : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun i => if i = d then x else r i

/-! ## Register instructions

Each is stated as a new value of one register. -/

def lo32 (x : BitVec 64) : BitVec 32 := x.truncate 32
def zx (x : BitVec 32) : BitVec 64 := x.zeroExtend 64

theorem lo32_zx (x : BitVec 32) : lo32 (zx x) = x := by
  unfold lo32 zx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem toNat_zx (x : BitVec 32) : (zx x).toNat = x.toNat := by
  unfold zx
  rw [BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem toNat_lo32 (x : BitVec 64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
  unfold lo32
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]

theorem addc32 (a b : BitVec 32) : (AddWithCarry32 a b false).1 = a + b := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem addc64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem subc32 (a b : BitVec 32) : (AddWithCarry32 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  omega

theorem subc64 (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  omega

section
variable (E : State) (V : Vw) (pc pc' : BitVec 64) (d n m : BitVec 5)

variable (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
  (hpc : pc' = pc + 4#64)
include hd hn hpc

include hm

omit hn

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

@[simp] theorem setR_r (V : Vw) (d x) : (setR V d x).r = set V.r d x := rfl
@[simp] theorem setR_m (V : Vw) (d x) : (setR V d x).m = V.m := rfl
@[simp] theorem setR_v (V : Vw) (d x) : (setR V d x).v = V.v := rfl
@[simp] theorem setR_sp (V : Vw) (d x) : (setR V d x).sp = V.sp := rfl
@[simp] theorem setM_r (V : Vw) (m) : (setM V m).r = V.r := rfl
@[simp] theorem setM_m (V : Vw) (m) : (setM V m).m = m := rfl
@[simp] theorem setM_v (V : Vw) (m) : (setM V m).v = V.v := rfl
@[simp] theorem setM_sp (V : Vw) (m) : (setM V m).sp = V.sp := rfl
@[simp] theorem setVr_r (V : Vw) (d x) : (setVr V d x).r = V.r := rfl
@[simp] theorem setVr_m (V : Vw) (d x) : (setVr V d x).m = V.m := rfl

end Q772.Poly

end
end

section
section
/-!
# q790: symbolic execution in a canonical state form, with the store-exclusive schedule

`mk E V pc`: the entry state `E` with registers, stack pointer, flags, memory and the
store-exclusive schedule from `V`. The fixed fields (vector registers, `TPIDR_EL0`, `FPSR`, `DIT`,
status, OS state) stay those of `E`.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

structure Vx where
  r : BitVec 5 → BitVec 64
  sp : BitVec 64
  ps : PState
  m : Memory
  x : List Bool

def mk (E : State) (V : Vx) (pc : BitVec 64) : State :=
  { E with regs := ⟨V.r⟩, sp := V.sp, pc := pc, pstate := V.ps, mem := V.m, exclFails := V.x }

def setR (V : Vx) (d : BitVec 5) (x : BitVec 64) : Vx :=
  ⟨fun i => if i = d then x else V.r i, V.sp, V.ps, V.m, V.x⟩
def setM (V : Vx) (m : Memory) : Vx := ⟨V.r, V.sp, V.ps, m, V.x⟩
def setF (V : Vx) (ps : PState) : Vx := ⟨V.r, V.sp, ps, V.m, V.x⟩
def setS (V : Vx) (sp : BitVec 64) : Vx := ⟨V.r, sp, V.ps, V.m, V.x⟩
def setX (V : Vx) (x : List Bool) : Vx := ⟨V.r, V.sp, V.ps, V.m, x⟩

@[simp] theorem setR_r (V : Vx) (d : BitVec 5) (x : BitVec 64) (i : BitVec 5) :
    (setR V d x).r i = if i = d then x else V.r i := rfl
@[simp] theorem setR_sp (V : Vx) (d : BitVec 5) (x : BitVec 64) : (setR V d x).sp = V.sp := rfl
@[simp] theorem setR_ps (V : Vx) (d : BitVec 5) (x : BitVec 64) : (setR V d x).ps = V.ps := rfl
@[simp] theorem setR_m (V : Vx) (d : BitVec 5) (x : BitVec 64) : (setR V d x).m = V.m := rfl
@[simp] theorem setR_x (V : Vx) (d : BitVec 5) (x : BitVec 64) : (setR V d x).x = V.x := rfl
@[simp] theorem setM_r (V : Vx) (m : Memory) : (setM V m).r = V.r := rfl
@[simp] theorem setM_sp (V : Vx) (m : Memory) : (setM V m).sp = V.sp := rfl
@[simp] theorem setM_ps (V : Vx) (m : Memory) : (setM V m).ps = V.ps := rfl
@[simp] theorem setM_m (V : Vx) (m : Memory) : (setM V m).m = m := rfl
@[simp] theorem setM_x (V : Vx) (m : Memory) : (setM V m).x = V.x := rfl
@[simp] theorem setF_r (V : Vx) (p : PState) : (setF V p).r = V.r := rfl
@[simp] theorem setF_sp (V : Vx) (p : PState) : (setF V p).sp = V.sp := rfl
@[simp] theorem setF_ps (V : Vx) (p : PState) : (setF V p).ps = p := rfl
@[simp] theorem setF_m (V : Vx) (p : PState) : (setF V p).m = V.m := rfl
@[simp] theorem setF_x (V : Vx) (p : PState) : (setF V p).x = V.x := rfl
@[simp] theorem setS_r (V : Vx) (p : BitVec 64) : (setS V p).r = V.r := rfl
@[simp] theorem setS_sp (V : Vx) (p : BitVec 64) : (setS V p).sp = p := rfl
@[simp] theorem setS_ps (V : Vx) (p : BitVec 64) : (setS V p).ps = V.ps := rfl
@[simp] theorem setS_m (V : Vx) (p : BitVec 64) : (setS V p).m = V.m := rfl
@[simp] theorem setS_x (V : Vx) (p : BitVec 64) : (setS V p).x = V.x := rfl
@[simp] theorem setX_r (V : Vx) (p : List Bool) : (setX V p).r = V.r := rfl
@[simp] theorem setX_sp (V : Vx) (p : List Bool) : (setX V p).sp = V.sp := rfl
@[simp] theorem setX_ps (V : Vx) (p : List Bool) : (setX V p).ps = V.ps := rfl
@[simp] theorem setX_m (V : Vx) (p : List Bool) : (setX V p).m = V.m := rfl
@[simp] theorem setX_x (V : Vx) (p : List Bool) : (setX V p).x = p := rfl

/-- The entry states' fixed facts. -/
structure Run (E : Bool → State) : Prop where
  status : ∀ b, (E b).status = .Running
  dit : ∀ b, (E b).dit = true

/-- The return address of the outer call lies outside `[lo, hi)`. -/
def RaOut (s₀ : Bool → State) (lo hi : Nat) : Prop :=
  ∀ b, ((s₀ b).regs.read 30).toNat < lo ∨ hi ≤ ((s₀ b).regs.read 30).toNat

theorem RaOut.ne {s₀ : Bool → State} {lo hi : Nat} (h : RaOut s₀ lo hi) (pcv : BitVec 64)
    (h1 : lo ≤ pcv.toNat) (h2 : pcv.toNat < hi) : ∀ b, pcv ≠ (s₀ b).regs.read 30 := by
  intro b e
  rw [e] at h1 h2
  rcases h b with h | h <;> omega

theorem RaOut.mono {s₀ : Bool → State} {lo hi lo' hi' : Nat} (h : RaOut s₀ lo hi)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : RaOut s₀ lo' hi' := by
  intro b; rcases h b with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem good_mk {E : Bool → State} (hR : Run E) {V : Bool → Vx} (hc : ∀ b, Code (V b).m)
    (pc : BitVec 64) : Good (fun b => mk (E b) (V b) pc) :=
  fun b => ⟨hc b, hR.status b, hR.dit b⟩

theorem kstep {E : Bool → State} (hR : Run E) {V : Bool → Vx} (W : Bool → Vx)
    (pcv pc' : BitVec 64) (i : Instr) (eff : List Effect) {lo hi : Nat} (hra : RaOut s₀ lo hi)
    (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some i)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (he : ∀ b, instEffects (mk (E b) (V b) pcv) (mk (E b) (W b) pc') i = eff)
    (hcl : Clean eff)
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q :=
  step (S := fun b => mk (E b) (V b) pcv) pcv _ i eff (fun b _ => mk (E b) (W b) pc') hdec ha ho
    h4 hi (good_mk hR hc pcv) (fun _ => rfl) (hra.ne pcv hlo hhi) hx he hcl h hspf

/-- An instruction without effects of its own (registers, flags, control flow). -/
theorem kpure {E : Bool → State} (hR : Run E) {V : Bool → Vx} (W : Bool → Vx)
    (pcv pc' : BitVec 64) (i : Instr) {lo hi : Nat} (hra : RaOut s₀ lo hi)
    (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some i)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kstep hR W pcv pc' i [] hra hc hdec hx (fun b => ?_) clean_nil h hspf hlo hhi ha ho h4 hi
  unfold instEffects
  rw [show (mk (E b) (V b) pcv).dit = true from hR.dit b, hcov]
  exact hbase _ _

/-! ## Register reads and writes -/

section
variable (E : State) (V : Vx) (pc pc' : BitVec 64) (d n m : BitVec 5)

theorem r64 (h : (n == 31#5) = false) : (mk E V pc).readReg64 (.gpr n) = V.r n := by
  simp only [CpuState.readReg64, h, Bool.false_eq_true, if_false]
  rfl

theorem rW64 (h : (n == 31#5) = false) : (mk E V pc).readReg .W64 (.gpr n) = V.r n :=
  r64 E V pc n h

theorem rW32 (h : (n == 31#5) = false) :
    (mk E V pc).readReg .W32 (.gpr n) = Poly.zx (Poly.lo32 (V.r n)) := by
  simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h, Bool.false_eq_true,
    if_false]
  rfl

theorem w32 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W32 (.gpr d) x).advancePC
      = mk E (setR V d (Poly.zx (Poly.lo32 x))) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

theorem w64 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W64 (.gpr d) x).advancePC = mk E (setR V d x) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

end

/-! ## Addresses -/

section
variable (E : State) (V : Vx) (pc : BitVec 64) (n m : BitVec 5) (off : BitVec 64)

theorem ea_off (hn : (n == 31#5) = false) :
    evalAddrMode (mk E V pc) (.Offset (.gpr n) off) = (V.r n + off, none) := by
  simp only [evalAddrMode, r64 E V pc n hn]

theorem ea_uoff (hn : (n == 31#5) = false) :
    evalAddrMode (mk E V pc) (.UnscaledOffset (.gpr n) off) = (V.r n + off, none) := by
  simp only [evalAddrMode, r64 E V pc n hn]

theorem ea_sp : evalAddrMode (mk E V pc) (.Offset .sp off) = (V.sp + off, none) := rfl

theorem ea_reg3 (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    evalAddrMode (mk E V pc) (.RegOffset (.gpr n) (.gpr m) .UXTX 3) = (V.r n + (V.r m <<< 3), none) := by
  simp only [evalAddrMode, r64 E V pc n hn, r64 E V pc m hm, extendVal]

theorem al_gpr (a : AddrMode) (h : ∃ r, a.baseReg = .gpr r) : checkAddrSPAligned (mk E V pc) a = true := by
  obtain ⟨r, hr⟩ := h
  simp only [checkAddrSPAligned, hr, checkRegSPAligned]

theorem al_sp (a : AddrMode) (h : a.baseReg = .sp) (hs : (V.sp &&& 0b1111#64) = 0#64) :
    checkAddrSPAligned (mk E V pc) a = true := by
  simp only [checkAddrSPAligned, h, checkRegSPAligned, CpuState.spAligned]
  show ((V.sp &&& 0b1111#64) == 0#64) = true
  rw [hs]; rfl

end

/-! ## Loads and stores -/

theorem kldr {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea : BitVec 64) (v : Bool → BitVec 64) {lo hi : Nat} (hra : RaOut s₀ lo hi)
    (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.ldr w sz false (.gpr d) addr))
    (hd : (d == 31#5) = false)
    (hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) addr = true)
    (hea : ∀ b, evalAddrMode (mk (E b) (V b) pcv) addr = (ea, none))
    (hr : ∀ b, (V b).m.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((V b).m.readSized sz false ea) = v b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (V b) d (v b)) pc') Q)
    (hpc : pc' = pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kstep hR _ pcv pc' _ [.memRead ea sz.bytes] hra hc hdec (fun b => ?_) (fun b => ?_)
    (clean_read _ _) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  · rw [exec_ldr (mk (E b) (V b) pcv) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc]
    rfl
  · exact eff_ldr _ _ w sz _ addr ea (hR.dit b) (hal b) (by rw [hea b]) (hr b)

theorem kstr {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (v : Bool → BitVec 64) {lo hi : Nat} (hra : RaOut s₀ lo hi)
    (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.str sz rt addr))
    (hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) addr = true)
    (hea : ∀ b, evalAddrMode (mk (E b) (V b) pcv) addr = (ea, none))
    (hw : ∀ b, RwN (V b).m ea sz.bytes)
    (hv : ∀ b, (mk (E b) (V b) pcv).readReg64 rt = v b)
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) ((V b).m.writeSized sz ea (v b))) pc') Q)
    (hpc : pc' = pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have cw : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea sz.bytes = true := fun b => canWrite_rw (hw b)
  refine kstep hR _ pcv pc' _ [.memWrite ea sz.bytes] hra hc hdec (fun b => ?_) (fun b => ?_)
    (clean_write _ _) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  · simp only [execInstPure, execStr, hal b, hea b, cw b, Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hea b, cw b, Bool.not_true,
      Bool.false_eq_true, if_false]

/-- `ldp x_d1, x_d2` without write-back. -/
theorem kldp {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (d1 d2 : BitVec 5) (addr : AddrMode)
    (ea : BitVec 64) (v1 v2 : Bool → BitVec 64) {lo hi : Nat} (hra : RaOut s₀ lo hi)
    (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) addr = true)
    (hea : ∀ b, evalAddrMode (mk (E b) (V b) pcv) addr = (ea, none))
    (hr1 : ∀ b, RwN (V b).m ea 8) (hr2 : ∀ b, RwN (V b).m (ea + 8#64) 8)
    (hv1 : ∀ b, (V b).m.read64 ea = v1 b) (hv2 : ∀ b, (V b).m.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) pc') Q)
    (hpc : pc' = pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 8 = true := fun b => canRead_rw (hr1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (ea + 8#64) 8 = true := fun b => canRead_rw (hr2 b)
  have v1' : ∀ b, (mk (E b) (V b) pcv).mem.read64 ea = v1 b := hv1
  have v2' : ∀ b, (mk (E b) (V b) pcv).mem.read64 (ea + 8#64) = v2 b := hv2
  refine kstep hR _ pcv pc' _ [.memRead ea 8, .memRead (ea + 8#64) 8] hra hc hdec (fun b => ?_)
    (fun b => ?_) (clean_read2 _ _ _ _) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, v1' b, v2' b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hea b, pairMemWidth, MemWidth.bytes,
      c1 b, c2 b, Bool.not_true, Bool.false_eq_true, if_false,
      Bool.and_self]

/-- `stp` of two doublewords without write-back. -/
theorem kstp {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (r1 r2 : Reg) (addr : AddrMode)
    (ea : BitVec 64) (v1 v2 : Bool → BitVec 64) {lo hi : Nat} (hra : RaOut s₀ lo hi)
    (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.stp .W64 r1 r2 addr))
    (hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) addr = true)
    (hea : ∀ b, evalAddrMode (mk (E b) (V b) pcv) addr = (ea, none))
    (hw1 : ∀ b, RwN (V b).m ea 8) (hw2 : ∀ b, RwN (V b).m (ea + 8#64) 8)
    (hv1 : ∀ b, (mk (E b) (V b) pcv).readReg64 r1 = v1 b)
    (hv2 : ∀ b, (mk (E b) (V b) pcv).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => mk (E b)
      (setM (V b) (((V b).m.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b))) pc') Q)
    (hpc : pc' = pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 8 = true := fun b => canWrite_rw (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (ea + 8#64) 8 = true :=
    fun b => canWrite_rw (hw2 b)
  refine kstep hR _ pcv pc' _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] hra hc hdec
    (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  · simp only [execInstPure, execStp, hal b, hea b, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSized, hv1 b, hv2 b, CpuState.setMem, CpuState.advancePC, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hea b, pairMemWidth, MemWidth.bytes,
      c1 b, c2 b, Bool.not_true, Bool.false_eq_true, if_false,
      Bool.and_self]

/-- `stp r1, r2, [sp, #off]!`. -/
theorem kstpPre {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (r1 r2 : Reg) (off SP : BitVec 64)
    (v1 v2 : Bool → BitVec 64) {lo hi : Nat} (hra : RaOut s₀ lo hi)
    (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.stp .W64 r1 r2 (.PreIndex .sp off)))
    (hsp : ∀ b, (V b).sp = SP) (hal : (SP &&& 0b1111#64) = 0#64)
    (hw1 : ∀ b, RwN (V b).m (SP + off) 8) (hw2 : ∀ b, RwN (V b).m (SP + off + 8#64) 8)
    (hv1 : ∀ b, (mk (E b) (V b) pcv).readReg64 r1 = v1 b)
    (hv2 : ∀ b, (mk (E b) (V b) pcv).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => mk (E b)
      (setS (setM (V b) (((V b).m.write64 (SP + off) (v1 b)).write64 (SP + off + 8#64) (v2 b)))
        (SP + off)) pc') Q)
    (hspf : ∀ b, SP.toNat ≤ (s₀ b).sp.toNat → (SP + off).toNat ≤ (s₀ b).sp.toNat)
    (hpc : pc' = pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have al : ∀ b, (mk (E b) (V b) pcv).spAligned = true := by
    intro b
    show (((V b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b, hal]; rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (SP + off) 8 = true :=
    fun b => canWrite_rw (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (SP + off + 8#64) 8 = true :=
    fun b => canWrite_rw (hw2 b)
  refine kstep hR _ pcv pc' _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8] hra hc hdec
    (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h
    (fun b hb => hspf b (by rw [← hsp b]; exact hb)) hlo hhi ha ho h4 (by simp)
  · have e : evalAddrMode (mk (E b) (V b) pcv) (.PreIndex .sp off) = (SP + off, some (.sp, SP + off)) := by
      simp only [evalAddrMode, CpuState.readReg64]; rw [← hsp b]; rfl
    simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      al b, e, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSized, hv1 b, hv2 b, CpuState.setMem, CpuState.advancePC, CpuState.writeReg64, hpc]
    rfl
  · have e : (evalAddrMode (mk (E b) (V b) pcv) (.PreIndex .sp off)).1 = SP + off := by
      simp only [evalAddrMode, CpuState.readReg64]; rw [← hsp b]; rfl
    simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, al b, e, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `ldp x_d1, x_d2, [sp], #off`. -/
theorem kldpPost {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (d1 d2 : BitVec 5) (off SP : BitVec 64)
    (v1 v2 : Bool → BitVec 64) {lo hi : Nat} (hra : RaOut s₀ lo hi)
    (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex .sp off)))
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hsp : ∀ b, (V b).sp = SP) (hal : (SP &&& 0b1111#64) = 0#64)
    (hr1 : ∀ b, RwN (V b).m SP 8) (hr2 : ∀ b, RwN (V b).m (SP + 8#64) 8)
    (hv1 : ∀ b, (V b).m.read64 SP = v1 b) (hv2 : ∀ b, (V b).m.read64 (SP + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b)
      (setS (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) (SP + off)) pc') Q)
    (hspf : ∀ b, SP.toNat ≤ (s₀ b).sp.toNat → (SP + off).toNat ≤ (s₀ b).sp.toNat)
    (hpc : pc' = pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have al : ∀ b, (mk (E b) (V b) pcv).spAligned = true := by
    intro b
    show (((V b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b, hal]; rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead SP 8 = true := fun b => canRead_rw (hr1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (SP + 8#64) 8 = true :=
    fun b => canRead_rw (hr2 b)
  have v1' : ∀ b, (mk (E b) (V b) pcv).mem.read64 SP = v1 b := hv1
  have v2' : ∀ b, (mk (E b) (V b) pcv).mem.read64 (SP + 8#64) = v2 b := hv2
  refine kstep hR _ pcv pc' _ [.memRead SP 8, .memRead (SP + 8#64) 8] hra hc hdec
    (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h
    (fun b hb => hspf b (by rw [← hsp b]; exact hb)) hlo hhi ha ho h4 (by simp)
  · have e : evalAddrMode (mk (E b) (V b) pcv) (.PostIndex .sp off) = (SP, some (.sp, SP + off)) := by
      simp only [evalAddrMode, CpuState.readReg64]; rw [← hsp b]; rfl
    simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      al b, e, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, v1' b, v2' b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc]
    rfl
  · have e : (evalAddrMode (mk (E b) (V b) pcv) (.PostIndex .sp off)).1 = SP := by
      simp only [evalAddrMode, CpuState.readReg64]; rw [← hsp b]; rfl
    simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, al b, e, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-! ## Exclusive accesses -/

theorem kldxr {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (acq : Bool) (n t : BitVec 5) (ea : BitVec 64) (v : Bool → BitVec 64)
    {lo hi : Nat} (hra : RaOut s₀ lo hi) (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.ldxr .W32 acq (.gpr n) (.gpr t)))
    (hn : (n == 31#5) = false) (ht : (t == 31#5) = false)
    (hea : ∀ b, (V b).r n = ea) (hal : (ea &&& 0b11#64) = 0#64)
    (hr : ∀ b, RwN (V b).m ea 4)
    (hv : ∀ b, Poly.zx ((V b).m.read32 ea) = v b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (V b) t (v b)) pc') Q)
    (hpc : pc' = pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have rd : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr n) = ea := fun b => (r64 _ _ _ n hn).trans (hea b)
  have cr : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 4 = true := fun b => canRead_rw (hr b)
  have al : MemWidth.isAligned .W32 ea = true := by
    show ((ea &&& 0b11#64) == 0#64) = true
    rw [hal]; rfl
  refine kstep hR _ pcv pc' _ [.memRead ea 4] hra hc hdec (fun b => ?_) (fun b => ?_)
    (clean_read _ _) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  · simp only [execInstPure, checkRegSPAligned, rd b, al, cr b, MemWidth.bytes, Bool.not_true,
      Bool.false_eq_true, if_false]
    rw [w32 (E b) (V b) pcv pc' t _ ht hpc, ← hv b,
      show (mk (E b) (V b) pcv).mem.readSized .W32 false ea = Poly.zx ((V b).m.read32 ea) from rfl,
      Poly.lo32_zx]
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkRegSPAligned, rd b, al, cr b, MemWidth.bytes,
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem kstxr {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (rel : Bool) (rs n t : BitVec 5) (ea : BitVec 64) (v : Bool → BitVec 64)
    {lo hi : Nat} (hra : RaOut s₀ lo hi) (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.stxr .W32 rel (.gpr rs) (.gpr n) (.gpr t)))
    (hn : (n == 31#5) = false) (hrs : (rs == 31#5) = false)
    (hea : ∀ b, (V b).r n = ea) (hal : (ea &&& 0b11#64) = 0#64)
    (hw : ∀ b, RwN (V b).m ea 4)
    (hv : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr t) = v b)
    (hx : (V false).x = (V true).x)
    (hf : (V false).x.headD false = true →
      Reach k s₀ (fun b => mk (E b) (setX (setR (V b) rs 1#64) (V b).x.tail) pc') Q)
    (hs : (V false).x.headD false = false →
      Reach k s₀ (fun b => mk (E b) (setX (setM (setR (V b) rs 0#64)
        ((V b).m.write32 ea ((v b).truncate 32))) (V b).x.tail) pc') Q)
    (hpc : pc' = pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have rd : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr n) = ea := fun b => (r64 _ _ _ n hn).trans (hea b)
  have cw : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 4 = true := fun b => canWrite_rw (hw b)
  have al : MemWidth.isAligned .W32 ea = true := by
    show ((ea &&& 0b11#64) == 0#64) = true
    rw [hal]; rfl
  have he : ∀ b, (V b).x.headD false = (V false).x.headD false := by
    intro b; cases b
    · rfl
    · rw [hx]
  have eff : ∀ b (s' : State), instEffects (mk (E b) (V b) pcv) s' (.stxr .W32 rel (.gpr rs) (.gpr n) (.gpr t)) = [.memWrite ea 4] := by
    intro b s'
    simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkRegSPAligned, rd b, al, cw b, MemWidth.bytes,
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]
  cases hb : (V false).x.headD false
  · refine kstep hR _ pcv pc' _ [.memWrite ea 4] hra hc hdec (fun b => ?_) (fun b => eff b _)
      (clean_write _ _) (hs hb) (fun b h => h) hlo hhi ha ho h4 (by simp)
    have e : CpuState.exclWillFail (mk (E b) (V b) pcv) = false := by
      show (V b).x.headD false = false
      rw [he b, hb]
    simp only [execInstPure, checkRegSPAligned, rd b, al, cw b, MemWidth.bytes, Bool.not_true,
      Bool.false_eq_true, if_false, e, hv b]
    simp only [CpuState.writeReg, CpuState.writeReg64, hrs, Bool.false_eq_true, if_false,
      CpuState.advancePC, CpuState.setMem, CpuState.stepExclOracle, Mem.writeSized, hpc]
    rfl
  · refine kstep hR _ pcv pc' _ [.memWrite ea 4] hra hc hdec (fun b => ?_) (fun b => eff b _)
      (clean_write _ _) (hf hb) (fun b h => h) hlo hhi ha ho h4 (by simp)
    have e : CpuState.exclWillFail (mk (E b) (V b) pcv) = true := by
      show (V b).x.headD false = true
      rw [he b, hb]
    simp only [execInstPure, checkRegSPAligned, rd b, al, cw b, MemWidth.bytes, Bool.not_true,
      Bool.false_eq_true, if_false, e, if_true]
    simp only [CpuState.writeReg, CpuState.writeReg64, hrs, Bool.false_eq_true, if_false,
      CpuState.advancePC, CpuState.stepExclOracle, hpc]
    rfl

/-! ## Control flow -/

theorem kcbz {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (w : Width) (nz : Bool) (t : BitVec 5) (off : BitVec 64)
    (val : Bool → BitVec 64) (z : Bool)
    {lo hi : Nat} (hra : RaOut s₀ lo hi) (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.cbz w nz (.gpr t) off))
    (hv : ∀ b, (mk (E b) (V b) pcv).readReg w (.gpr t) = val b)
    (hz : ∀ b, (val b == 0#64) = z)
    (h : Reach k s₀ (fun b => mk (E b) (V b) pc') Q)
    (hpc : pc' = if (if nz then !z else z) then pcv + off else pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kpure hR _ pcv pc' _ hra hc hdec (fun b => ?_) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  simp only [execInstPure, hv b, hz b]
  subst hpc
  cases nz <;> cases z <;> rfl

theorem kbcond {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (cond : CondCode) (off : BitVec 64) (c : Bool)
    {lo hi : Nat} (hra : RaOut s₀ lo hi) (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.bCond cond off))
    (hcond : ∀ b, ConditionHolds cond (V b).ps = c)
    (h : Reach k s₀ (fun b => mk (E b) (V b) pc') Q)
    (hpc : pc' = if c then pcv + off else pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kpure hR _ pcv pc' _ hra hc hdec (fun b => ?_) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  have e : ConditionHolds cond (mk (E b) (V b) pcv).pstate = c := hcond b
  simp only [execInstPure, e]
  subst hpc
  cases c <;> rfl

theorem kb {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (off : BitVec 64)
    {lo hi : Nat} (hra : RaOut s₀ lo hi) (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.b off))
    (h : Reach k s₀ (fun b => mk (E b) (V b) pc') Q)
    (hpc : pc' = pcv + off := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kpure hR _ pcv pc' _ hra hc hdec (fun b => ?_) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  subst hpc; rfl

theorem knop {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64)
    {lo hi : Nat} (hra : RaOut s₀ lo hi) (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some .nop)
    (h : Reach k s₀ (fun b => mk (E b) (V b) pc') Q)
    (hpc : pc' = pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kpure hR _ pcv pc' _ hra hc hdec (fun b => ?_) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  subst hpc; rfl

theorem kbl {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (off : BitVec 64)
    {lo hi : Nat} (hra : RaOut s₀ lo hi) (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.bl off))
    (h : Reach k s₀ (fun b => mk (E b) (setR (V b) 30 (pcv + 4#64)) pc') Q)
    (hpc : pc' = pcv + off := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kpure hR _ pcv pc' _ hra hc hdec (fun b => ?_) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  subst hpc; rfl

theorem kblr {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (n : BitVec 5)
    {lo hi : Nat} (hra : RaOut s₀ lo hi) (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.blr (.gpr n)))
    (hn : (n == 31#5) = false) (ht : ∀ b, (V b).r n = pc')
    (h : Reach k s₀ (fun b => mk (E b) (setR (V b) 30 (pcv + 4#64)) pc') Q)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kpure hR _ pcv pc' _ hra hc hdec (fun b => ?_) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  simp only [execInstPure, r64 _ _ _ n hn, ht b]
  rfl

theorem kret {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (n : BitVec 5)
    {lo hi : Nat} (hra : RaOut s₀ lo hi) (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.ret (.gpr n)) ∨
      decode (word (pcv.toNat - 0x1001000)) = some (.br (.gpr n)))
    (hn : (n == 31#5) = false) (ht : ∀ b, (V b).r n = pc')
    (h : Reach k s₀ (fun b => mk (E b) (V b) pc') Q)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  rcases hdec with hdec | hdec
  · refine kpure hR _ pcv pc' _ hra hc hdec (fun b => ?_) h (fun b h => h) hlo hhi ha ho h4 (by simp)
    simp only [execInstPure, r64 _ _ _ n hn, ht b]
    rfl
  · refine kpure hR _ pcv pc' _ hra hc hdec (fun b => ?_) h (fun b h => h) hlo hhi ha ho h4 (by simp)
    simp only [execInstPure, r64 _ _ _ n hn, ht b]
    rfl

theorem kmrs {E : Bool → State} (hR : Run E) {V : Bool → Vx}
    (pcv pc' : BitVec 64) (d : BitVec 5) (tp : BitVec 64)
    {lo hi : Nat} (hra : RaOut s₀ lo hi) (hc : ∀ b, Code (V b).m)
    (hdec : decode (word (pcv.toNat - 0x1001000)) = some (.sysReg true 0x5e82#15 (.gpr d)))
    (hd : (d == 31#5) = false) (htp : ∀ b, (E b).tpidrEl0 = tp)
    (h : Reach k s₀ (fun b => mk (E b) (setR (V b) d tp) pc') Q)
    (hpc : pc' = pcv + 4#64 := by decide)
    (hlo : lo ≤ pcv.toNat := by decide) (hhi : pcv.toNat < hi := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + (pcv.toNat - 0x1001000)) := by decide)
    (ho : (pcv.toNat - 0x1001000) + 4 ≤ 0xe000 ∧
      ((pcv.toNat - 0x1001000) + 4 ≤ 0x704 ∨ 0x197c ≤ (pcv.toNat - 0x1001000)) := by decide)
    (h4 : (pcv.toNat - 0x1001000) % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kstep hR _ pcv pc' _ [.nonDit [tp]] hra hc hdec (fun b => ?_) (fun b => ?_)
    (clean_nonDit' _) h (fun b h => h) hlo hhi ha ho h4 (by simp)
  · rw [← htp b]
    simp only [execInstPure, show ((0x5e82#15 : BitVec 15) == 0x5e82#15) = true from rfl, if_true,
      CpuState.writeReg64, hd, Bool.false_eq_true, if_false, CpuState.advancePC, hpc]
    rfl
  · have e : (mk (E b) (setR (V b) d tp) pc').readReg64 (.gpr d) = tp := by
      rw [r64 _ _ _ d hd]; simp
    simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_false, Bool.false_eq_true, if_false, instEffectsBase, nonDitDataVals, if_true, e]
    rfl

/-! ## Register instructions -/

section
variable (E : State) (V : Vx) (pc pc' : BitVec 64) (d n m : BitVec 5)
variable (hd : (d == 31#5) = false) (hpc : pc' = pc + 4#64)
include hd hpc

theorem ex_mov64 (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setR V d (V.r m)) pc' := by
  have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
    show V.r m <<< (0 % 64) = V.r m
    simp
  simp only [execInstPure, execLogicalShift, CpuState.readReg, r64 E V pc m hm, s, evalLogical]
  rw [show (CpuState.readReg64 (mk E V pc) .xzr) = 0#64 from rfl, BitVec.zero_or]
  exact w64 E V pc pc' d _ hd hpc

theorem ex_mov32 (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setR V d (Poly.zx (Poly.lo32 (V.r m)))) pc' := by
  have z : CpuState.readReg (mk E V pc) .W32 .xzr = 0#64 := rfl
  have s : shiftVal .W32 (Poly.zx (Poly.lo32 (V.r m))) .LSL 0 = Poly.zx (Poly.lo32 (V.r m)) := by
    show Poly.zx (shift32 (Poly.lo32 (Poly.zx (Poly.lo32 (V.r m)))) .LSL 0) = _
    rw [Poly.lo32_zx]
    simp [shift32]
  simp only [execInstPure, execLogicalShift, rW32 E V pc m hm, evalLogical, Bool.false_eq_true,
    if_false, z, s, BitVec.zero_or]
  rw [w32 E V pc pc' d _ hd hpc]
  show mk E (setR V d (Poly.zx (Poly.lo32 (Poly.zx (Poly.lo32 (Poly.zx (Poly.lo32 (V.r m)))))))) pc' = _
  rw [Poly.lo32_zx, Poly.lo32_zx]

theorem ex_addsp (imm : BitVec 12) (v : BitVec 64) (hv : V.sp + imm.zeroExtend 64 = v) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mk E V pc)
      = mk E (setR V d v) pc' := by
  simp only [execInstPure, execAddSubImm, evalAddSub, Bool.false_eq_true, if_false, Poly.addc64]
  rw [← hv]
  exact w64 E V pc pc' d _ hd hpc

theorem ex_addi64 (hn : (n == 31#5) = false) (imm : BitVec 12) (v : BitVec 64)
    (hv : V.r n + imm.zeroExtend 64 = v) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d v) pc' := by
  simp only [execInstPure, execAddSubImm, rW64 E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, Poly.addc64]
  rw [← hv]
  exact w64 E V pc pc' d _ hd hpc

theorem ex_addi32 (hn : (n == 31#5) = false) (imm : BitVec 12) (v : BitVec 64)
    (hv : Poly.zx (Poly.lo32 (V.r n) + Poly.lo32 (imm.zeroExtend 64)) = v) :
    execInstPure (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d v) pc' := by
  simp only [execInstPure, execAddSubImm, rW32 E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, Poly.addc32]
  rw [w32 E V pc pc' d _ hd hpc, ← hv]
  show mk E (setR V d (Poly.zx (Poly.lo32 (Poly.zx (Poly.lo32 (Poly.zx (Poly.lo32 (V.r n))) + Poly.lo32 (imm.zeroExtend 64)))))) pc' = _
  rw [Poly.lo32_zx, Poly.lo32_zx]

theorem ex_subi32 (hn : (n == 31#5) = false) (imm : BitVec 12) (v : BitVec 64)
    (hv : Poly.zx (Poly.lo32 (V.r n) - Poly.lo32 (imm.zeroExtend 64)) = v) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d v) pc' := by
  simp only [execInstPure, execAddSubImm, rW32 E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true]
  rw [w32 E V pc pc' d _ hd hpc, ← hv]
  show mk E (setR V d (Poly.zx (Poly.lo32 (Poly.zx (AddWithCarry32 (Poly.lo32 (Poly.zx (Poly.lo32 (V.r n)))) (~~~ (Poly.lo32 (imm.zeroExtend 64))) true).1)))) pc' = _
  rw [Poly.lo32_zx, Poly.lo32_zx, Poly.subc32]

theorem ex_andi32 (hn : (n == 31#5) = false) (mask : BitVec 64) (v : BitVec 64)
    (hv : Poly.zx (Poly.lo32 (V.r n) &&& Poly.lo32 mask) = v) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mk E V pc)
      = mk E (setR V d v) pc' := by
  simp only [execInstPure, execLogicalImm, rW32 E V pc n hn, evalLogical, Bool.false_eq_true,
    if_false]
  rw [w32 E V pc pc' d _ hd hpc, ← hv]
  refine congrArg (fun x => mk E (setR V d (Poly.zx x)) pc') ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Poly.lo32, Poly.zx, hi, BitVec.getLsbD_setWidth]

theorem ex_movz32 (imm : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hv : (((imm.zeroExtend 64) <<< hw).truncate 32).zeroExtend 64 = v) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm hw) (mk E V pc) = mk E (setR V d v) pc' := by
  subst hpc
  simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, hd,
    Bool.false_eq_true, if_false, CpuState.advancePC]
  rw [← hv]; rfl

theorem ex_movz64 (imm : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hv : (imm.zeroExtend 64) <<< hw = v) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm hw) (mk E V pc) = mk E (setR V d v) pc' := by
  subst hpc
  simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, hd,
    Bool.false_eq_true, if_false, CpuState.advancePC]
  rw [← hv]; rfl

theorem ex_movn32 (imm : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hv : ((~~~((imm.zeroExtend 64) <<< hw)).truncate 32).zeroExtend 64 = v) :
    execInstPure (.moveWide .W32 .MOVN (.gpr d) imm hw) (mk E V pc) = mk E (setR V d v) pc' := by
  subst hpc
  simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, hd,
    Bool.false_eq_true, if_false, CpuState.advancePC]
  rw [← hv]; rfl

theorem ex_adr (page : Bool) (off v : BitVec 64)
    (hv : (if page then pc &&& 0xfffffffffffff000#64 else pc) + off = v) :
    execInstPure (.adr page (.gpr d) off) (mk E V pc) = mk E (setR V d v) pc' := by
  subst hpc
  simp only [execInstPure, CpuState.writeReg64, hd, Bool.false_eq_true, if_false,
    CpuState.advancePC]
  rw [← hv]; rfl

theorem ex_csel64 (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) (cond : CondCode)
    (v : BitVec 64) (hv : (if ConditionHolds cond V.ps then V.r n else V.r m) = v) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) cond) (mk E V pc)
      = mk E (setR V d v) pc' := by
  simp only [execInstPure, execCondSelect, rW64 E V pc n hn, rW64 E V pc m hm]
  rw [w64 E V pc pc' d _ hd hpc, ← hv]
  rfl

end

section
variable (E : State) (V : Vx) (pc pc' : BitVec 64) (d n m : BitVec 5)
variable (hpc : pc' = pc + 4#64)
include hpc

theorem ex_cmpi64 (hn : (n == 31#5) = false) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mk E V pc)
      = mk E (setF V (AddWithCarry64 (V.r n) (~~~(imm.zeroExtend 64)) true).2) pc' := by
  subst hpc
  simp only [execInstPure, execAddSubImm, rW64 E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true]
  rfl

theorem ex_cmpi32 (hn : (n == 31#5) = false) (imm : BitVec 12) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mk E V pc)
      = mk E (setF V (AddWithCarry32 (Poly.lo32 (V.r n)) (~~~(Poly.lo32 (imm.zeroExtend 64))) true).2) pc' := by
  subst hpc
  simp only [execInstPure, execAddSubImm, rW32 E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true]
  show mk E (setF V (AddWithCarry32 (Poly.lo32 (Poly.zx (Poly.lo32 (V.r n)))) (~~~(Poly.lo32 (imm.zeroExtend 64))) true).2) _ = _
  rw [Poly.lo32_zx]
  rfl

theorem ex_cmpr32 (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setF V (AddWithCarry32 (Poly.lo32 (V.r n)) (~~~(Poly.lo32 (V.r m))) true).2) pc' := by
  subst hpc
  have s : shiftVal .W32 (Poly.zx (Poly.lo32 (V.r m))) .LSL 0 = Poly.zx (Poly.lo32 (V.r m)) := by
    show Poly.zx (shift32 (Poly.lo32 (Poly.zx (Poly.lo32 (V.r m)))) .LSL 0) = _
    rw [Poly.lo32_zx]
    simp [shift32]
  simp only [execInstPure, execAddSubShift, rW32 E V pc n hn, rW32 E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false, if_true]
  show mk E (setF V (AddWithCarry32 (Poly.lo32 (Poly.zx (Poly.lo32 (V.r n))))
    (~~~(Poly.lo32 (Poly.zx (Poly.lo32 (V.r m))))) true).2) _ = _
  rw [Poly.lo32_zx, Poly.lo32_zx]
  rfl

theorem ex_ccmpi32 (hn : (n == 31#5) = false) (imm5 : BitVec 5) (nzcv : BitVec 4) (cond : CondCode)
    (ps : PState)
    (hps : (if ConditionHolds cond V.ps then
      (AddWithCarry32 (Poly.lo32 (V.r n)) (~~~(Poly.lo32 (imm5.zeroExtend 64))) true).2
      else PState.ofBits4 nzcv) = ps) :
    execInstPure (.condCompareImm .W32 true (.gpr n) imm5 nzcv cond) (mk E V pc)
      = mk E (setF V ps) pc' := by
  subst hpc
  subst hps
  simp only [execInstPure, execCondCompare]
  cases h : ConditionHolds cond V.ps
  · have h' : ConditionHolds cond (mk E V pc).pstate = false := h
    simp only [h', Bool.false_eq_true, if_false]
    rfl
  · have h' : ConditionHolds cond (mk E V pc).pstate = true := h
    simp only [h', if_true, rW32 E V pc n hn, evalAddSub, if_true]
    show mk E (setF V (AddWithCarry32 (Poly.lo32 (Poly.zx (Poly.lo32 (V.r n)))) (~~~(Poly.lo32 (imm5.zeroExtend 64))) true).2) _ = _
    rw [Poly.lo32_zx]
    rfl

end

/-! ## Normal forms -/

theorem setR_setR_same (V : Vx) (d : BitVec 5) (x y : BitVec 64) :
    setR (setR V d x) d y = setR V d y := by
  unfold setR; congr 1; funext i; by_cases h : i = d <;> simp [h]

theorem setR_setX (V : Vx) (d : BitVec 5) (x : BitVec 64) (l : List Bool) :
    setR (setX V l) d x = setX (setR V d x) l := rfl
theorem setM_setX (V : Vx) (m : Memory) (l : List Bool) :
    setM (setX V l) m = setX (setM V m) l := rfl
theorem setX_setX (V : Vx) (l l' : List Bool) : setX (setX V l) l' = setX V l' := rfl

theorem reach_congr {S S' : Bool → State} (e : S = S') (h : Reach k s₀ S Q) : Reach k s₀ S' Q :=
  e ▸ h

/-- `n` bytes below `sp`. -/
def Below (sp : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := sp.toNat ≤ a.toNat + n ∧ a.toNat < sp.toNat

theorem apart_toNat {x a : BitVec 64} {k n : Nat} (hx : x.toNat + k ≤ 2 ^ 64)
    (ha : a.toNat + n ≤ 2 ^ 64) (h : x.toNat + k ≤ a.toNat ∨ a.toNat + n ≤ x.toNat) :
    Apart x k a n := by
  intro i hi
  unfold Off
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt; have := a.isLt
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := x.toNat + i) (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := x.toNat + i) (by omega)]
    omega

theorem inset_toNat {A : BitVec 64 → Prop} {x : BitVec 64} {n : Nat} (hx : x.toNat + n ≤ 2 ^ 64)
    (h : ∀ a : BitVec 64, x.toNat ≤ a.toNat → a.toNat < x.toNat + n → A a) : InSet A x n := by
  intro i hi
  apply h <;> rw [toNat_add_of x i (by omega)] <;> omega

theorem rwN_of {m : Memory} {x : BitVec 64} {n : Nat} (hx : x.toNat + n ≤ 2 ^ 64)
    (h : ∀ a : BitVec 64, x.toNat ≤ a.toNat → a.toNat < x.toNat + n → IsRw m a) : RwN m x n :=
  inset_toNat (A := IsRw m) hx h

/-- Writes on both sides of a `Wrote`. -/
theorem _root_.Q772.Wrote.write8_both {A : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m') (a : BitVec 64)
    (v : BitVec 8) (h : IsRw m a) : Wrote A (m.write8 a v) (m'.write8 a v) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · rw [perm_write8, perm_write8]; exact w.perm x
  · rw [vmMeta_write8 _ _ _ _ (w.isRw h), vmMeta_write8 _ _ _ _ h]; exact w.vm x
  · rw [read8_write8, read8_write8]; split
    · rfl
    · exact w.rd x hx

theorem _root_.Q772.Wrote.write32_both {A : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m') (a : BitVec 64)
    (v : BitVec 32) (h : RwN m a 4) : Wrote A (m.write32 a v) (m'.write32 a v) := by
  unfold Mem.write32
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  exact (((w.write8_both _ _ h0).write8_both _ _ (isRw_write8 _ _ _ _ h1)).write8_both _ _
    (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ h2))).write8_both _ _
    (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ h3)))

theorem _root_.Q772.Wrote.write64_both {A : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m') (a : BitVec 64)
    (v : BitVec 64) (h : RwN m a 8) : Wrote A (m.write64 a v) (m'.write64 a v) := by
  unfold Mem.write64
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := h
  have h0 := k 0 (by omega)
  exact (((((((w.write8_both _ _ h0).write8_both _ _ (isRw_write8 _ _ _ _ (k 1 (by omega)))).write8_both _ _
    (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega))))).write8_both _ _
    (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega)))))).write8_both _ _
    (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 4 (by omega))))))).write8_both _ _
    (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (k 5 (by omega)))))))).write8_both _ _
    (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 6 (by omega))))))))).write8_both _ _
    (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 7 (by omega)))))))))

theorem al16' (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 0b1111#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem al4' (x : BitVec 64) (h : x.toNat % 4 = 0) : (x &&& 0b11#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 2 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

section
variable (E : State) (V : Vx) (pc pc' : BitVec 64) (d n : BitVec 5)
variable (hd : (d == 31#5) = false) (hpc : pc' = pc + 4#64)
include hd hpc

theorem ex_csel32z (hn : (n == 31#5) = false) (cond : CondCode) (v : BitVec 64)
    (hv : Poly.zx (Poly.lo32 (if ConditionHolds cond V.ps then Poly.zx (Poly.lo32 (V.r n)) else 0#64)) = v) :
    execInstPure (.condSelect .W32 .CSEL (.gpr d) (.gpr n) .xzr cond) (mk E V pc)
      = mk E (setR V d v) pc' := by
  simp only [execInstPure, execCondSelect, rW32 E V pc n hn]
  rw [w32 E V pc pc' d _ hd hpc, ← hv]
  rfl

theorem ex_csinc32zz (cond : CondCode) (v : BitVec 64)
    (hv : Poly.zx (Poly.lo32 (if ConditionHolds cond V.ps then 0#64 else 0#64 + 1#64)) = v) :
    execInstPure (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr cond) (mk E V pc)
      = mk E (setR V d v) pc' := by
  simp only [execInstPure, execCondSelect]
  rw [w32 E V pc pc' d _ hd hpc, ← hv]
  rfl

end

theorem setR_setF (V : Vx) (d : BitVec 5) (x : BitVec 64) (p : PState) :
    setR (setF V p) d x = setF (setR V d x) p := rfl
theorem setF_setF (V : Vx) (p q : PState) : setF (setF V p) q = setF V q := rfl

theorem ex_cmpi32p (E : State) (V : Vx) (pc pc' : BitVec 64) (n : BitVec 5) (hpc : pc' = pc + 4#64)
    (hn : (n == 31#5) = false) (imm : BitVec 12) (ps : PState)
    (hps : (AddWithCarry32 (Poly.lo32 (V.r n)) (~~~(Poly.lo32 (imm.zeroExtend 64))) true).2 = ps) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mk E V pc) = mk E (setF V ps) pc' := by
  rw [ex_cmpi32 E V pc pc' n hpc hn imm, hps]

theorem ex_cmpr32p (E : State) (V : Vx) (pc pc' : BitVec 64) (n m : BitVec 5) (hpc : pc' = pc + 4#64)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) (ps : PState)
    (hps : (AddWithCarry32 (Poly.lo32 (V.r n)) (~~~(Poly.lo32 (V.r m))) true).2 = ps) :
    execInstPure (.addSubShift .W32 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setF V ps) pc' := by
  rw [ex_cmpr32 E V pc pc' n m hpc hn hm, hps]

end Q790

end
end

section
section
/-!
# q790: `pthread_rwlock_wrlock` and `pthread_rwlock_unlock` of a free `key_lock`, as segments
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- One round of `pthread_rwlock_trywrlock`'s retry loop at `0x100e8c4` on a free lock word. -/
theorem tryBody {E : Bool → State} (hR : Run E) (L : BitVec 64)
    (hra : RaOut s₀ 0x100e8c4 0x100e8d4) (hL : (L &&& 3#64) = 0#64)
    (V : Bool → Vx) (hx : (V false).x = (V true).x) (hc : ∀ b, Code (V b).m)
    (h1 : ∀ b, (V b).r 1#5 = L) (h2 : ∀ b, (V b).r 2#5 = 0x7fffffff#64) (hw : ∀ b, RwN (V b).m L 4)
    (h0 : ∀ b, (V b).m.read32 L = 0#32)
    (hf : (V false).x.headD false = true →
      Reach k s₀ (fun b => mk (E b) (setX (setR (V b) 0 1#64) (V b).x.tail) 0x100e8c4#64) Q)
    (hs : (V false).x.headD false = false →
      Reach k s₀ (fun b => mk (E b)
        (setX (setM (setR (V b) 0 0#64) ((V b).m.write32 L 0x7fffffff#32)) (V b).x.tail) 0x100e8d4#64) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100e8c4#64) Q := by
  refine kldxr hR 0x100e8c4#64 0x100e8c8#64 true 1 0 L (fun _ => 0#64) hra hc rfl rfl rfl h1 hL hw
    (fun b => by rw [h0 b]; rfl) ?_
  refine kcbz hR 0x100e8c8#64 0x100e8cc#64 .W32 true 0 0x10#64 (fun _ => 0#64) true hra hc rfl
    (fun b => by rw [rW32 _ _ _ 0 rfl]; simp; rfl) (fun b => rfl) ?_
  refine kstxr hR 0x100e8cc#64 0x100e8d0#64 true 0 1 2 L (fun _ => 0x7fffffff#64) hra hc rfl rfl rfl
    (fun b => by simp [h1 b]) hL (fun b => hw b) (fun b => by rw [r64 _ _ _ 2 rfl]; simp [h2 b])
    hx (fun h => ?_) (fun h => ?_)
  · refine kcbz hR 0x100e8d0#64 0x100e8c4#64 .W32 true 0 0xfffffffffffffff4#64 (fun _ => 1#64) false
      hra hc rfl (fun b => by rw [rW32 _ _ _ 0 rfl]; simp; rfl) (fun b => rfl) ?_
    refine reach_congr ?_ (hf h)
    funext b; simp only [setR_setR_same]; rfl
  · refine kcbz hR 0x100e8d0#64 0x100e8d4#64 .W32 true 0 0xfffffffffffffff4#64 (fun _ => 0#64) true
      hra (fun b => code_write32 _ (hc b) (hw b)) rfl (fun b => by rw [rW32 _ _ _ 0 rfl]; simp; rfl)
      (fun b => rfl) ?_
    refine reach_congr ?_ (hs h)
    funext b; simp only [setR_setR_same]; rfl

/-- `pthread_rwlock_trywrlock`'s retry loop at `0x100e8c4` on a free lock word. -/
theorem tryLoop {E : Bool → State} (hR : Run E) (L : BitVec 64)
    (hra : RaOut s₀ 0x100e8c4 0x100e8d4) (hL : (L &&& 3#64) = 0#64) :
    ∀ (l : List Bool) (V : Bool → Vx), (∀ b, (V b).x = l) → (∀ b, Code (V b).m) →
      (∀ b, (V b).r 1#5 = L) → (∀ b, (V b).r 2#5 = 0x7fffffff#64) → (∀ b, RwN (V b).m L 4) →
      (∀ b, (V b).m.read32 L = 0#32) →
      (∀ l' : List Bool, Reach k s₀ (fun b => mk (E b)
        (setX (setM (setR (V b) 0 0#64) ((V b).m.write32 L 0x7fffffff#32)) l') 0x100e8d4#64) Q) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x100e8c4#64) Q := by
  intro l
  induction l with
  | nil =>
    intro V hl hc h1 h2 hw h0 K
    refine tryBody hR L hra hL V (by rw [hl, hl]) hc h1 h2 hw h0 (fun h => ?_) (fun _ => ?_)
    · rw [hl] at h; cases h
    · refine reach_congr ?_ (K [])
      funext b; simp [hl b]
  | cons a t ih =>
    intro V hl hc h1 h2 hw h0 K
    refine tryBody hR L hra hL V (by rw [hl, hl]) hc h1 h2 hw h0 (fun h => ?_) (fun _ => ?_)
    · refine ih _ (fun b => by simp [hl b]) hc (fun b => by simp [h1 b]) (fun b => by simp [h2 b])
        hw h0 (fun l' => ?_)
      refine reach_congr ?_ (K l')
      funext b; simp only [setR_setX, setM_setX, setX_setX, setR_setR_same, setX_m, setR_m]
    · refine reach_congr ?_ (K t)
      funext b; simp [hl b]

theorem sp30 (SP : BitVec 64) : SP + 0xffffffffffffffd0#64 + 0x30#64 = SP := by
  rw [BitVec.add_assoc, show (0xffffffffffffffd0#64 + 0x30#64 : BitVec 64) = 0#64 by decide,
    BitVec.add_zero]

theorem rwN_below {m : Memory} {SP a : BitVec 64} {N n : Nat}
    (hstk : ∀ x, Below SP N x → IsRw m x) (h1 : SP.toNat ≤ a.toNat + N) (h2 : a.toNat + n ≤ SP.toNat) :
    RwN m a n :=
  rwN_of (by have := SP.isLt; omega) fun x hx1 hx2 => hstk x ⟨by omega, by omega⟩

theorem inset_below {SP a : BitVec 64} {N n : Nat} (h1 : SP.toNat ≤ a.toNat + N)
    (h2 : a.toNat + n ≤ SP.toNat) : InSet (Below SP N) a n :=
  inset_toNat (by have := SP.isLt; omega) fun x hx1 hx2 => ⟨by omega, by omega⟩

/-- `pthread_rwlock_wrlock(L)` of a free lock (word 0) from `0x100e7e0` to its return `ret`. -/
theorem wrlockSeg {E : Bool → State} (hR : Run E) {V : Bool → Vx} (L SP ret : BitVec 64)
    (hra : RaOut s₀ 0x100e7e0 0x100e8e4) (hc : ∀ b, Code (V b).m)
    (hx0 : ∀ b, (V b).r 0#5 = L) (h30 : ∀ b, (V b).r 30#5 = ret)
    (hsp : ∀ b, (V b).sp = SP) (hal : SP.toNat % 16 = 0) (hsp30 : 0x30 ≤ SP.toNat)
    (hstk : ∀ b a, Below SP 0x30 a → IsRw (V b).m a)
    (hL : L.toNat % 4 = 0) (hLn : L.toNat + 4 ≤ 2 ^ 64)
    (hLs : L.toNat + 4 ≤ SP.toNat - 0x30 ∨ SP.toNat ≤ L.toNat)
    (hLw : ∀ b, RwN (V b).m L 4) (hL0 : ∀ b, (V b).m.read32 L = 0#32)
    (hxx : (V false).x = (V true).x)
    (K : ∀ W : Bool → Vx, (∀ b, (W b).sp = SP) →
      (∀ b (i : BitVec 5), 18 < i.toNat → (W b).r i = (V b).r i) →
      (∀ b, Wrote (Below SP 0x30) ((V b).m.write32 L 0x7fffffff#32) (W b).m) →
      (W false).x = (W true).x → (∀ b, Code (W b).m) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100e7e0#64) Q := by
  intro hS
  have hS' : ∀ b, SP.toNat ≤ (s₀ b).sp.toNat := fun b => by
    have := hS b; rw [show (mk (E b) (V b) 0x100e7e0#64).sp = SP from hsp b] at this; exact this
  refine (?_ : Reach k s₀ _ Q) hS
  have hSPlt := SP.isLt
  -- the frame
  obtain ⟨S1, hS1⟩ : ∃ S1 : BitVec 64, S1 = SP + 0xffffffffffffffd0#64 := ⟨_, rfl⟩
  have tS1 : S1.toNat = SP.toNat - 0x30 := by
    rw [hS1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have fr : ∀ b (a : BitVec 64) (n : Nat), S1.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat →
      RwN (V b).m a n := fun b a n h1 h2 => rwN_below (hstk b) (by omega) h2
  have fi : ∀ (a : BitVec 64) (n : Nat), S1.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat →
      InSet (Below SP 0x30) a n := fun a n h1 h2 => inset_below (by omega) h2
  have t8 : (S1 + 8#64).toNat = S1.toNat + 8 := toNat_add_of S1 8 (by omega)
  have t10 : (S1 + 0x10#64).toNat = S1.toNat + 0x10 := toNat_add_of S1 0x10 (by omega)
  have t18 : (S1 + 0x10#64 + 8#64).toNat = S1.toNat + 0x18 := by
    rw [toNat_add_of _ 8 (by omega), t10]
  have t20 : (S1 + 0x20#64).toNat = S1.toNat + 0x20 := toNat_add_of S1 0x20 (by omega)
  -- mov x1, #0; b
  refine kpure hR _ 0x100e7e0#64 0x100e7e4#64 _ hra hc rfl
    (fun b => ex_movz64 _ _ _ _ 1#5 rfl (by decide) 0#16 0 0#64 (by decide)) ?_
  refine kb hR 0x100e7e4#64 0x100e7e8#64 4#64 hra hc rfl ?_
  -- stp x29, x30, [sp, #-0x30]!
  refine kstpPre hR 0x100e7e8#64 0x100e7ec#64 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffd0#64 SP
    (fun b => (V b).r 29#5) (fun _ => ret) hra hc rfl hsp (al16' _ hal)
    (fun b => by rw [← hS1]; exact fr b _ 8 (by omega) (by omega))
    (fun b => by rw [← hS1]; exact fr b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 29#5 rfl]; simp)
    (fun b => by rw [r64 _ _ _ 30#5 rfl]; simp [h30 b]) ?_
    (fun b h => by rw [← hS1, tS1]; omega)
  rw [← hS1]
  simp only [setR_m]
  obtain ⟨M1, hM1⟩ : ∃ M1 : Bool → Memory, M1 = fun b =>
      ((V b).m.write64 S1 ((V b).r 29#5)).write64 (S1 + 8#64) ret := ⟨_, rfl⟩
  have eM1 : ∀ b, ((V b).m.write64 S1 ((V b).r 29#5)).write64 (S1 + 8#64) ret = M1 b := by
    intro b; rw [hM1]
  simp only [eM1]
  have rw1 : ∀ b a n, S1.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat → RwN (M1 b) a n := by
    intro b a n h1 h2; rw [hM1]; exact rwN_write64 _ _ (rwN_write64 _ _ (fr b a n h1 h2))
  have c1 : ∀ b, Code (M1 b) := by
    intro b; rw [hM1]
    exact code_write64 _ (code_write64 _ (hc b) (fr b _ 8 (by omega) (by omega)))
      (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))
  -- mov x29, sp
  refine kpure hR _ 0x100e7ec#64 0x100e7f0#64 _ hra c1 rfl
    (fun b => ex_addsp _ _ _ _ 29#5 rfl (by decide) 0#12 S1 (by simp)) ?_
  -- stp x19, x20, [sp, #0x10]
  refine kstp hR 0x100e7f0#64 0x100e7f4#64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)
    (S1 + 0x10#64) (fun b => (V b).r 19#5) (fun b => (V b).r 20#5) hra c1 rfl
    (fun b => al_sp _ _ _ _ rfl (al16' S1 (by omega))) (fun b => ea_sp _ _ _ _)
    (fun b => rw1 b _ 8 (by omega) (by omega)) (fun b => rw1 b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 19#5 rfl]; simp) (fun b => by rw [r64 _ _ _ 20#5 rfl]; simp) ?_
  simp only [setR_m, setS_m, setM_m]
  obtain ⟨M2, hM2⟩ : ∃ M2 : Bool → Memory, M2 = fun b =>
      ((M1 b).write64 (S1 + 0x10#64) ((V b).r 19#5)).write64 (S1 + 0x10#64 + 8#64) ((V b).r 20#5) :=
    ⟨_, rfl⟩
  have eM2 : ∀ b, ((M1 b).write64 (S1 + 0x10#64) ((V b).r 19#5)).write64 (S1 + 0x10#64 + 8#64)
      ((V b).r 20#5) = M2 b := by
    intro b; rw [hM2]
  simp only [eM2]
  have rw2 : ∀ b a n, S1.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat → RwN (M2 b) a n := by
    intro b a n h1 h2; rw [hM2]; exact rwN_write64 _ _ (rwN_write64 _ _ (rw1 b a n h1 h2))
  have c2 : ∀ b, Code (M2 b) := by
    intro b; rw [hM2]
    exact code_write64 _ (code_write64 _ (c1 b) (rw1 b _ 8 (by omega) (by omega)))
      (rwN_write64 _ _ (rw1 b _ 8 (by omega) (by omega)))
  -- mov x20, x0
  refine kpure hR _ 0x100e7f4#64 0x100e7f8#64 _ hra c2 rfl
    (fun b => ex_mov64 _ _ _ _ 20#5 0#5 rfl (by decide) rfl) ?_
  -- str x21, [sp, #0x20]
  refine kstr hR 0x100e7f8#64 0x100e7fc#64 .X64 (.gpr 21#5) (.Offset .sp 0x20#64) (S1 + 0x20#64)
    (fun b => (V b).r 21#5) hra c2 rfl (fun b => al_sp _ _ _ _ rfl (al16' S1 (by omega)))
    (fun b => ea_sp _ _ _ _) (fun b => rw2 b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 21#5 rfl]; simp) ?_
  simp only [setR_m, setM_m]
  obtain ⟨M3, hM3⟩ : ∃ M3 : Bool → Memory, M3 = fun b =>
      (M2 b).writeSized .X64 (S1 + 0x20#64) ((V b).r 21#5) := ⟨_, rfl⟩
  have eM3 : ∀ b, (M2 b).writeSized .X64 (S1 + 0x20#64) ((V b).r 21#5) = M3 b := by
    intro b; rw [hM3]
  simp only [eM3]
  have rw3 : ∀ b a n, S1.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat → RwN (M3 b) a n := by
    intro b a n h1 h2; rw [hM3]; exact rwN_write64 _ _ (rw2 b a n h1 h2)
  have c3 : ∀ b, Code (M3 b) := by
    intro b; rw [hM3]
    exact code_write64 _ (c2 b) (rw2 b _ 8 (by omega) (by omega))
  -- mov x21, x1; bl trywrlock; mov x1, x0; mov w2, #0x7fffffff
  refine kpure hR _ 0x100e7fc#64 0x100e800#64 _ hra c3 rfl
    (fun b => ex_mov64 _ _ _ _ 21#5 1#5 rfl (by decide) rfl) ?_
  refine kbl hR 0x100e800#64 0x100e8bc#64 0xbc#64 hra c3 rfl ?_
  refine kpure hR _ 0x100e8bc#64 0x100e8c0#64 _ hra c3 rfl
    (fun b => ex_mov64 _ _ _ _ 1#5 0#5 rfl (by decide) rfl) ?_
  refine kpure hR _ 0x100e8c0#64 0x100e8c4#64 _ hra c3 rfl
    (fun b => ex_movn32 _ _ _ _ 2#5 rfl (by decide) 0x8000#16 16 0x7fffffff#64 (by decide)) ?_
  have tL : ∀ (x : BitVec 64), S1.toNat ≤ x.toNat → x.toNat + 8 ≤ SP.toNat → Apart x 8 L 4 ∧ Apart L 4 x 8 :=
    fun x h1 h2 => ⟨apart_toNat (by omega) hLn (by omega), apart_toNat hLn (by omega) (by omega)⟩
  have dM1 : ∀ b, M1 b = ((V b).m.write64 S1 ((V b).r 29#5)).write64 (S1 + 8#64) ret := by
    intro b; rw [hM1]
  have dM2 : ∀ b, M2 b = ((M1 b).write64 (S1 + 0x10#64) ((V b).r 19#5)).write64
      (S1 + 0x10#64 + 8#64) ((V b).r 20#5) := by
    intro b; rw [hM2]
  have dM3 : ∀ b, M3 b = (M2 b).write64 (S1 + 0x20#64) ((V b).r 21#5) := by
    intro b; rw [hM3]; rfl
  have rwL : ∀ b, RwN (M3 b) L 4 := by
    intro b; rw [dM3, dM2, dM1]
    exact rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (hLw b)))))
  have rL : ∀ b, (M3 b).read32 L = 0#32 := by
    intro b
    rw [dM3, read32_write64_apart _ _ _ _ (tL _ (by omega) (by omega)).2, dM2,
      read32_write64_apart _ _ _ _ (tL _ (by omega) (by omega)).2,
      read32_write64_apart _ _ _ _ (tL _ (by omega) (by omega)).2, dM1,
      read32_write64_apart _ _ _ _ (tL _ (by omega) (by omega)).2,
      read32_write64_apart _ _ _ _ (tL _ (by omega) (by omega)).2, hL0 b]
  refine tryLoop hR L (hra.mono (by decide) (by decide)) (al4' L hL) (V false).x _
    (fun b => by cases b; rfl; exact hxx.symm) c3 (fun b => by simp [hx0 b]) (fun b => by simp)
    rwL rL (fun l' => ?_)
  simp only [setR_m, setM_m]
  obtain ⟨M4, hM4⟩ : ∃ M4 : Bool → Memory, M4 = fun b => (M3 b).write32 L 0x7fffffff#32 := ⟨_, rfl⟩
  have eM4 : ∀ b, (M3 b).write32 L 0x7fffffff#32 = M4 b := by intro b; rw [hM4]
  simp only [eM4]
  have c4 : ∀ b, Code (M4 b) := fun b => by rw [← eM4]; exact code_write32 _ (c3 b) (rwL b)
  -- b; ret
  refine kb hR 0x100e8d4#64 0x100e8e0#64 0xc#64 hra c4 rfl ?_
  refine kret hR 0x100e8e0#64 0x100e804#64 30#5 hra c4 (Or.inl rfl) rfl (fun b => by simp) ?_
  -- cmp w0, #0x10; b.ne
  refine kpure hR _ 0x100e804#64 0x100e808#64 _ hra c4 rfl
    (fun b => ex_cmpi32 _ _ _ _ 0#5 (by decide) rfl 0x10#12) ?_
  refine kbcond hR 0x100e808#64 0x100e8ac#64 .NE 0xa4#64 true hra c4 rfl (fun b => by simp; decide) ?_
  -- the epilogue
  have dM4 : ∀ b, M4 b = (M3 b).write32 L 0x7fffffff#32 := fun b => (eM4 b).symm
  have rw4 : ∀ b a n, S1.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat → RwN (M4 b) a n := by
    intro b a n h1 h2; rw [dM4]; exact rwN_write32 _ _ (rw3 b a n h1 h2)
  refine kldp hR 0x100e8ac#64 0x100e8b0#64 19#5 20#5 (.Offset .sp 0x10#64) (S1 + 0x10#64)
    (fun b => (V b).r 19#5) (fun b => (V b).r 20#5) hra c4 rfl rfl rfl
    (fun b => al_sp _ _ _ _ rfl (al16' S1 (by omega))) (fun b => ea_sp _ _ _ _)
    (fun b => rw4 b _ 8 (by omega) (by omega)) (fun b => rw4 b _ 8 (by omega) (by omega))
    (fun b => by
      simp only [setF_m, setX_m, setM_m, setR_m, setS_m]
      rw [dM4, read64_write32_apart _ _ _ _ (tL _ (by omega) (by omega)).1, dM3,
        read64_write64_apart _ _ _ _ (apart_toNat (by omega) (by omega) (by omega)), dM2,
        read64_write64_apart _ _ _ _ (apart_toNat (by omega) (by omega) (by omega)),
        read64_write64_same])
    (fun b => by
      simp only [setF_m, setX_m, setM_m, setR_m, setS_m]
      rw [dM4, read64_write32_apart _ _ _ _ (tL _ (by omega) (by omega)).1, dM3,
        read64_write64_apart _ _ _ _ (apart_toNat (by omega) (by omega) (by omega)), dM2,
        read64_write64_same]) ?_
  refine kldr hR 0x100e8b0#64 0x100e8b4#64 .W64 .X64 21#5 (.Offset .sp 0x20#64) (S1 + 0x20#64)
    (fun b => (V b).r 21#5) hra c4 rfl rfl
    (fun b => al_sp _ _ _ _ rfl (al16' S1 (by omega))) (fun b => ea_sp _ _ _ _)
    (fun b => canRead_rw (rw4 b _ 8 (by omega) (by omega)))
    (fun b => by
      show (M4 b).read64 (S1 + 0x20#64) = _
      rw [dM4, read64_write32_apart _ _ _ _ (tL _ (by omega) (by omega)).1, dM3,
        read64_write64_same]) ?_
  refine kldpPost hR 0x100e8b4#64 0x100e8b8#64 29#5 30#5 0x30#64 S1
    (fun b => (V b).r 29#5) (fun _ => ret) hra c4 rfl rfl rfl (fun b => rfl) (al16' S1 (by omega))
    (fun b => rw4 b _ 8 (by omega) (by omega)) (fun b => rw4 b _ 8 (by omega) (by omega))
    (fun b => by
      simp only [setF_m, setX_m, setM_m, setR_m, setS_m]
      rw [dM4, read64_write32_apart _ _ _ _ (tL _ (by omega) (by omega)).1, dM3,
        read64_write64_apart _ _ _ _ (apart_toNat (by omega) (by omega) (by omega)), dM2,
        read64_write64_apart _ _ _ _ (apart_toNat (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (apart_toNat (by omega) (by omega) (by omega)), dM1,
        read64_write64_apart _ _ _ _ (apart_toNat (by omega) (by omega) (by omega)),
        read64_write64_same])
    (fun b => by
      simp only [setF_m, setX_m, setM_m, setR_m, setS_m]
      rw [dM4, read64_write32_apart _ _ _ _ (tL _ (by omega) (by omega)).1, dM3,
        read64_write64_apart _ _ _ _ (apart_toNat (by omega) (by omega) (by omega)), dM2,
        read64_write64_apart _ _ _ _ (apart_toNat (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (apart_toNat (by omega) (by omega) (by omega)), dM1,
        read64_write64_same]) ?_
    (fun b _ => by rw [hS1, sp30]; exact hS' b)
  refine kret hR 0x100e8b8#64 ret 30#5 hra c4 (Or.inl rfl) rfl (fun b => by simp) ?_
  refine K _ (fun b => by show S1 + 0x30#64 = SP; rw [hS1, sp30]) (fun b i hi => ?_) (fun b => ?_) rfl c4
  · simp only [setS_r, setR_r, setF_r, setX_r, setM_r]
    have n1 : i ≠ 1#5 := by rintro rfl; simp at hi
    have n2 : i ≠ 2#5 := by rintro rfl; simp at hi
    have n0 : i ≠ 0#5 := by rintro rfl; simp at hi
    simp only [n0, n1, n2, if_false]
    by_cases e30 : i = 30#5
    · subst e30; simp [h30 b]
    by_cases e29 : i = 29#5
    · subst e29; simp
    by_cases e21 : i = 21#5
    · subst e21; simp
    by_cases e20 : i = 20#5
    · subst e20; simp
    by_cases e19 : i = 19#5
    · subst e19; simp
    simp [e19, e20, e21, e29, e30, n0, n1, n2]
  · simp only [setS_m, setR_m, setF_m, setX_m, setM_m]
    have w1 : Wrote (Below SP 0x30) (V b).m (M3 b) := by
      have a1 := Wrote.w64 (A := Below SP 0x30) ((V b).r 29#5) (fi S1 8 (by omega) (by omega))
        (fr b S1 8 (by omega) (by omega))
      have a2 := a1.trans (Wrote.w64 ret (fi (S1 + 8#64) 8 (by omega) (by omega))
        (a1.rwN (fr b _ 8 (by omega) (by omega))))
      have a3 := a2.trans (Wrote.w64 ((V b).r 19#5) (fi (S1 + 0x10#64) 8 (by omega) (by omega))
        (a2.rwN (fr b _ 8 (by omega) (by omega))))
      have a4 := a3.trans (Wrote.w64 ((V b).r 20#5) (fi (S1 + 0x10#64 + 8#64) 8 (by omega) (by omega))
        (a3.rwN (fr b _ 8 (by omega) (by omega))))
      have a5 := a4.trans (Wrote.w64 ((V b).r 21#5) (fi (S1 + 0x20#64) 8 (by omega) (by omega))
        (a4.rwN (fr b _ 8 (by omega) (by omega))))
      rw [dM3, dM2, dM1]; exact a5
    rw [dM4]
    exact w1.write32_both L _ (hLw b)

theorem setF_setX (V : Vx) (l : List Bool) (p : PState) : setF (setX V l) p = setX (setF V p) l := rfl

/-- The flags of `cmp w, w` on equal words. -/
def psEq : PState := (AddWithCarry32 0x7fffffff#32 (~~~0x7fffffff#32) true).2

/-- One round of `pthread_rwlock_unlock`'s retry loop at `0x100e77c` (lock word `0x7fffffff`). -/
theorem unBody {E : Bool → State} (hR : Run E) (L : BitVec 64)
    (hra : RaOut s₀ 0x100e74c 0x100e7e0) (hL : L.toNat % 4 = 0)
    (V : Bool → Vx) (hx : (V false).x = (V true).x) (hc : ∀ b, Code (V b).m)
    (h3 : ∀ b, (V b).r 3#5 = L) (h4 : ∀ b, (V b).r 4#5 = 0x7fffffff#64) (h1 : ∀ b, (V b).r 1#5 = 0#64)
    (hw : ∀ b, RwN (V b).m L 4) (h0 : ∀ b, (V b).m.read32 L = 0x7fffffff#32)
    (hf : (V false).x.headD false = true →
      Reach k s₀ (fun b => mk (E b) (setX (setR (setF (V b) psEq) 0 1#64) (V b).x.tail) 0x100e77c#64) Q)
    (hs : (V false).x.headD false = false →
      Reach k s₀ (fun b => mk (E b)
        (setX (setM (setR (setF (V b) psEq) 0 0#64) ((V b).m.write32 L 0#32)) (V b).x.tail) 0x100e790#64) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100e77c#64) Q := by
  refine kldxr hR 0x100e77c#64 0x100e780#64 true 3 0 L (fun _ => 0x7fffffff#64) hra hc rfl rfl rfl h3
    (al4' L hL) hw (fun b => by rw [h0 b]; rfl) ?_
  refine kpure hR (fun b => setF (setR (V b) 0 0x7fffffff#64) psEq) 0x100e780#64 0x100e784#64 _ hra hc rfl
    (fun b => ex_cmpr32p _ _ _ _ 4#5 0#5 (by decide) rfl rfl psEq (by simp [h4 b]; rfl)) ?_
  refine kbcond hR 0x100e784#64 0x100e788#64 .NE 0xffffffffffffffd8#64 false hra hc rfl
    (fun b => by show ConditionHolds .NE psEq = false; decide) ?_
  refine kstxr hR 0x100e788#64 0x100e78c#64 true 0 3 1 L (fun _ => 0#64) hra hc rfl rfl rfl
    (fun b => by simp [h3 b]) (al4' L hL) (fun b => hw b) (fun b => by rw [r64 _ _ _ 1 rfl]; simp [h1 b])
    hx (fun h => ?_) (fun h => ?_)
  · refine kcbz hR 0x100e78c#64 0x100e77c#64 .W32 true 0 0xfffffffffffffff0#64 (fun _ => 1#64) false
      hra hc rfl (fun b => by rw [rW32 _ _ _ 0 rfl]; simp; rfl) (fun b => rfl) ?_
    refine reach_congr ?_ (hf h)
    funext b; simp only [setR_setR_same, setR_setF]; rfl
  · refine kcbz hR 0x100e78c#64 0x100e790#64 .W32 true 0 0xfffffffffffffff0#64 (fun _ => 0#64) true
      hra (fun b => code_write32 _ (hc b) (hw b)) rfl (fun b => by rw [rW32 _ _ _ 0 rfl]; simp; rfl)
      (fun b => rfl) ?_
    refine reach_congr ?_ (hs h)
    funext b; simp only [setR_setR_same, setR_setF]; rfl

theorem unLoop {E : Bool → State} (hR : Run E) (L : BitVec 64)
    (hra : RaOut s₀ 0x100e74c 0x100e7e0) (hL : L.toNat % 4 = 0) :
    ∀ (l : List Bool) (V : Bool → Vx), (∀ b, (V b).x = l) → (∀ b, Code (V b).m) →
      (∀ b, (V b).r 3#5 = L) → (∀ b, (V b).r 4#5 = 0x7fffffff#64) → (∀ b, (V b).r 1#5 = 0#64) →
      (∀ b, RwN (V b).m L 4) → (∀ b, (V b).m.read32 L = 0x7fffffff#32) →
      (∀ l' : List Bool, Reach k s₀ (fun b => mk (E b)
        (setX (setM (setR (setF (V b) psEq) 0 0#64) ((V b).m.write32 L 0#32)) l') 0x100e790#64) Q) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x100e77c#64) Q := by
  intro l
  induction l with
  | nil =>
    intro V hl hc h3 h4 h1 hw h0 K
    refine unBody hR L hra hL V (by rw [hl, hl]) hc h3 h4 h1 hw h0 (fun h => ?_) (fun _ => ?_)
    · rw [hl] at h; cases h
    · refine reach_congr ?_ (K [])
      funext b; simp [hl b]
  | cons a t ih =>
    intro V hl hc h3 h4 h1 hw h0 K
    refine unBody hR L hra hL V (by rw [hl, hl]) hc h3 h4 h1 hw h0 (fun h => ?_) (fun _ => ?_)
    · refine ih _ (fun b => by simp [hl b]) hc (fun b => by simp [h3 b]) (fun b => by simp [h4 b])
        (fun b => by simp [h1 b]) hw h0 (fun l' => ?_)
      refine reach_congr ?_ (K l')
      funext b
      simp only [setR_setX, setM_setX, setX_setX, setR_setR_same, setX_m, setR_m, setF_m, setR_setF,
        setF_setF, setF_setX]
    · refine reach_congr ?_ (K t)
      funext b; simp [hl b]

/-- `pthread_rwlock_unlock(L)` of a write-locked lock (word `0x7fffffff`, no waiters) from
`0x100e74c` to its return `ret`: the word becomes 0, no system call. -/
theorem unlockSeg {E : Bool → State} (hR : Run E) {V : Bool → Vx} (L ret : BitVec 64)
    (hra : RaOut s₀ 0x100e74c 0x100e7e0) (hc : ∀ b, Code (V b).m)
    (hx0 : ∀ b, (V b).r 0#5 = L) (h30 : ∀ b, (V b).r 30#5 = ret)
    (hL : L.toNat % 4 = 0) (hLw : ∀ b, RwN (V b).m L 12)
    (h0 : ∀ b, (V b).m.read32 L = 0x7fffffff#32) (h4 : ∀ b, (V b).m.read32 (L + 4#64) = 0#32)
    (hxx : (V false).x = (V true).x)
    (K : ∀ W : Bool → Vx, (∀ b, (W b).sp = (V b).sp) →
      (∀ b (i : BitVec 5), 18 < i.toNat → (W b).r i = (V b).r i) →
      (∀ b, (W b).m = (V b).m.write32 L 0#32) → (W false).x = (W true).x →
      (∀ b, Code (W b).m) → (∀ b, (W b).r 0#5 = 0#64) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100e74c#64) Q := by
  have hw4 : ∀ b, RwN (V b).m L 4 := fun b => by
    have := rwN_sub (hLw b) 0 4 (by omega); rwa [BitVec.add_zero] at this
  refine kldr hR 0x100e74c#64 0x100e750#64 .W32 .W32 7#5 (.Offset (.gpr 0#5) 8#64) (L + 8#64)
    (fun b => ldVal .W32 ((V b).m.readSized .W32 false (L + 8#64))) hra hc rfl rfl
    (fun b => al_gpr _ _ _ _ ⟨0, rfl⟩) (fun b => by rw [ea_off _ _ _ _ _ rfl, hx0 b])
    (fun b => canRead_rw (rwN_sub (hLw b) 8 4 (by omega))) (fun b => rfl) ?_
  refine kpure hR _ 0x100e750#64 0x100e754#64 _ hra hc rfl
    (fun b => ex_mov64 _ _ _ _ 3#5 0#5 rfl (by decide) rfl) ?_
  refine kpure hR _ 0x100e754#64 0x100e758#64 _ hra hc rfl
    (fun b => ex_movn32 _ _ _ _ 5#5 rfl (by decide) 0x8000#16 16 0x7fffffff#64 (by decide)) ?_
  refine kb hR 0x100e758#64 0x100e760#64 8#64 hra hc rfl ?_
  refine kldr hR 0x100e760#64 0x100e764#64 .W32 .W32 4#5 (.Offset (.gpr 3#5) 0#64) L
    (fun b => 0x7fffffff#64) hra hc rfl rfl
    (fun b => al_gpr _ _ _ _ ⟨3, rfl⟩) (fun b => by rw [ea_off _ _ _ _ _ rfl]; simp [hx0 b])
    (fun b => canRead_rw (hw4 b)) (fun b => by simp [ldVal, Mem.readSized, h0 b]) ?_
  refine kldr hR 0x100e764#64 0x100e768#64 .W32 .W32 6#5 (.Offset (.gpr 3#5) 4#64) (L + 4#64)
    (fun b => 0#64) hra hc rfl rfl
    (fun b => al_gpr _ _ _ _ ⟨3, rfl⟩) (fun b => by rw [ea_off _ _ _ _ _ rfl]; simp [hx0 b])
    (fun b => canRead_rw (rwN_sub (hLw b) 4 4 (by omega)))
    (fun b => by simp [ldVal, Mem.readSized, h4 b]) ?_
  refine kpure hR _ 0x100e768#64 0x100e76c#64 _ hra hc rfl
    (fun b => ex_andi32 _ _ _ _ 2#5 4#5 rfl (by decide) rfl _ 0x7fffffff#64 (by simp; decide)) ?_
  refine kpure hR _ 0x100e76c#64 0x100e770#64 _ hra hc rfl
    (fun b => ex_subi32 _ _ _ _ 1#5 4#5 rfl (by decide) rfl 1#12 0x7ffffffe#64 (by simp; decide)) ?_
  refine kpure hR _ 0x100e770#64 0x100e774#64 _ hra hc rfl
    (fun b => ex_cmpr32p _ _ _ _ 2#5 5#5 (by decide) rfl rfl psEq (by simp; rfl)) ?_
  refine kpure hR _ 0x100e774#64 0x100e778#64 _ hra hc rfl
    (fun b => ex_ccmpi32 _ _ _ _ 2#5 (by decide) rfl 1#5 4#4 .NE (PState.ofBits4 4#4)
      (by simp only [setF_ps, show ConditionHolds .NE psEq = false by decide, Bool.false_eq_true,
        if_false])) ?_
  refine kpure hR _ 0x100e778#64 0x100e77c#64 _ hra hc rfl
    (fun b => ex_csel32z _ _ _ _ 1#5 1#5 rfl (by decide) rfl .NE 0#64
      (by simp only [setF_ps, setR_ps, show ConditionHolds .NE (PState.ofBits4 4#4) = false by decide,
        Bool.false_eq_true, if_false]; rfl)) ?_
  refine unLoop hR L hra hL (V false).x _ (fun b => by cases b; rfl; exact hxx.symm) hc
    (fun b => by simp [hx0 b]) (fun b => by simp) (fun b => by simp) hw4 h0 (fun l' => ?_)
  have hc' : ∀ b, Code ((V b).m.write32 L 0#32) := fun b => code_write32 _ (hc b) (hw4 b)
  refine kcbz hR 0x100e790#64 0x100e79c#64 .W32 false 1#5 0xc#64 (fun _ => 0#64) true hra hc' rfl
    (fun b => by rw [rW32 _ _ _ 1#5 rfl]; simp; rfl) (fun b => rfl) ?_
  refine kpure hR _ 0x100e79c#64 0x100e7a0#64 _ hra hc' rfl
    (fun b => ex_cmpi32p _ _ _ _ 6#5 (by decide) rfl 0#12 (AddWithCarry32 0#32 (~~~0#32) true).2
      (by simp; rfl)) ?_
  refine kpure hR _ 0x100e7a0#64 0x100e7a4#64 _ hra hc' rfl
    (fun b => ex_ccmpi32 _ _ _ _ 4#5 (by decide) rfl 0#5 1#4 .EQ
      (AddWithCarry32 0x7fffffff#32 (~~~0#32) true).2
      (by simp only [setF_ps, show ConditionHolds .EQ (AddWithCarry32 0#32 (~~~0#32) true).2 = true
            by decide, if_true]; simp; rfl)) ?_
  refine kbcond hR 0x100e7a4#64 0x100e794#64 .GE 0xfffffffffffffff0#64 true hra hc' rfl
    (fun b => by show ConditionHolds .GE (AddWithCarry32 0x7fffffff#32 (~~~0#32) true).2 = true; decide) ?_
  refine kpure hR _ 0x100e794#64 0x100e798#64 _ hra hc' rfl
    (fun b => ex_movz32 _ _ _ _ 0#5 rfl (by decide) 0#16 0 0#64 (by decide)) ?_
  refine kret hR 0x100e798#64 ret 30#5 hra hc' (Or.inl rfl) rfl (fun b => by simp [h30 b]) ?_
  refine K _ (fun b => rfl) (fun b i hi => ?_) (fun b => rfl) rfl hc' (fun b => by simp)
  have ne : ∀ j : BitVec 5, j.toNat ≤ 18 → i ≠ j := by rintro j hj rfl; omega
  simp [ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide), ne 3#5 (by decide),
    ne 4#5 (by decide), ne 5#5 (by decide), ne 6#5 (by decide), ne 7#5 (by decide)]

end Q790

end
end

section
section
/-!
# q790: `pthread_key_create`'s search loop (`0x100dcb0`)
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem lo32_ofNat (j : Nat) (h : j < 2 ^ 32) : Poly.lo32 (BitVec.ofNat 64 j) = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq
  rw [Poly.toNat_lo32, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem zxlo (j : Nat) (h : j < 2 ^ 32) : Poly.zx (Poly.lo32 (BitVec.ofNat 64 j)) = BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  rw [Poly.toNat_zx, Poly.toNat_lo32, BitVec.toNat_ofNat]
  omega

theorem shl3 (j : Nat) (h : j < 2 ^ 61) : BitVec.ofNat 64 j <<< 3 = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem add1 (j : Nat) (h : j + 1 < 2 ^ 32) :
    Poly.zx (Poly.lo32 (BitVec.ofNat 64 j) + Poly.lo32 ((1#12).zeroExtend 64)) = BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [Poly.toNat_zx, BitVec.toNat_add, Poly.toNat_lo32, Poly.toNat_lo32, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp
  omega

theorem and7f (j : Nat) (h : j < 2 ^ 32) :
    Poly.zx (Poly.lo32 (BitVec.ofNat 64 j) &&& Poly.lo32 0x0000007f0000007f#64) = BitVec.ofNat 64 (j % 128) := by
  rw [lo32_ofNat j h, show Poly.lo32 0x0000007f0000007f#64 = BitVec.ofNat 32 (2 ^ 7 - 1) by decide]
  apply BitVec.eq_of_toNat_eq
  rw [Poly.toNat_zx, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 2 ^ 7 - 1) (by decide), Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem z_sub32 (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  have e : (AddWithCarry32 x (~~~y) true).2.z = ((AddWithCarry32 x (~~~y) true).1 == 0#32) := rfl
  rw [e, Poly.subc32]
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0#32 := by
      intro h'
      apply h
      have e2 := congrArg BitVec.toNat h'
      rw [BitVec.toNat_sub] at e2
      apply BitVec.eq_of_toNat_eq
      have := x.isLt; have := y.isLt
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at e2
      omega
    simp [h, this]

/-- `V` agrees with `V0` except in `x2`–`x5` and the flags. -/
def LL (V0 V : Vx) : Prop :=
  V.sp = V0.sp ∧ V.m = V0.m ∧ V.x = V0.x ∧
    ∀ i : BitVec 5, i ≠ 2#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 → V.r i = V0.r i

theorem LL.refl (V : Vx) : LL V V := ⟨rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩

/-- The key search from step `i` on. -/
def ffrom (K : List Nat) (nk i : Nat) : Option Nat :=
  ((List.range' i (128 - i)).map fun t => (nk + t) % 128).find? fun j => K.getD j 0 = 0

theorem ffrom_step (K : List Nat) (nk i : Nat) (h : i < 128) :
    ffrom K nk i = if K.getD ((nk + i) % 128) 0 = 0 then some ((nk + i) % 128)
      else ffrom K nk (i + 1) := by
  unfold ffrom
  rw [show 128 - i = (128 - (i + 1)) + 1 by omega, List.range'_succ]
  rw [List.map_cons, List.find?_cons]
  by_cases e : K.getD ((nk + i) % 128) 0 = 0
  · simp only [e, decide_true, if_true]
  · simp only [e, decide_false, if_false]

theorem ffrom_end (K : List Nat) (nk : Nat) : ffrom K nk 128 = none := by
  simp [ffrom]

theorem ffrom_zero (K : List Nat) (nk : Nat) : ffrom K nk 0 = firstFreeKey K nk := by
  simp [ffrom, firstFreeKey, List.range_eq_range']

theorem ffrom_lt (K : List Nat) (nk i j : Nat) (h : ffrom K nk i = some j) : j < 128 := by
  unfold ffrom at h
  obtain ⟨t, _, ht⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  rw [← ht]; omega

/-- `pthread_key_create`'s search loop at `0x100dcb0`: from `(nk + i) % 128` on, cyclically. -/
theorem keyLoop {E : Bool → State} (hR : Run E) (hra : RaOut s₀ 0x100dc5c 0x100e8e4)
    (V0 : Bool → Vx) (K : List Nat) (nk : Nat) (hnk : nk < 128) (hc : ∀ b, Code (V0 b).m)
    (h6 : ∀ b, (V0 b).r 6#5 = keysAddr) (h7 : ∀ b, (V0 b).r 7#5 = BitVec.ofNat 64 nk)
    (hkr : ∀ b, RwN (V0 b).m keysAddr 1024)
    (hk : ∀ b j, j < 128 → ((V0 b).m.read64 (keysAddr + BitVec.ofNat 64 (8 * j))).toNat = K.getD j 0)
    (Kf : ∀ (j : Nat) (W : Bool → Vx), ffrom K nk 0 = some j → (∀ b, LL (V0 b) (W b)) →
      (∀ b, (W b).r 2#5 = BitVec.ofNat 64 j) → (∀ b, (W b).r 3#5 = BitVec.ofNat 64 j) →
      Reach k s₀ (fun b => mk (E b) (W b) 0x100dcec#64) Q)
    (Kn : ∀ W : Bool → Vx, ffrom K nk 0 = none → (∀ b, LL (V0 b) (W b)) →
      Reach k s₀ (fun b => mk (E b) (W b) 0x100dccc#64) Q) :
    ∀ (n i : Nat) (V : Bool → Vx), i + n = 128 → i < 128 → ffrom K nk 0 = ffrom K nk i →
      (∀ b, LL (V0 b) (V b)) → (∀ b, (V b).r 2#5 = BitVec.ofNat 64 ((nk + i) % 128)) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x100dcb0#64) Q := by
  intro n
  induction n with
  | zero =>
    intro i V hi hi' _ _ _
    omega
  | succ n ih =>
    intro i V hi _ hf hL h2
    obtain ⟨j, hj⟩ : ∃ j, j = (nk + i) % 128 := ⟨_, rfl⟩
    rw [← hj] at h2
    have hj128 : j < 128 := by omega
    have hcV : ∀ b, Code (V b).m := fun b => by rw [(hL b).2.1]; exact hc b
    have h6V : ∀ b, (V b).r 6#5 = keysAddr := fun b => by
      rw [(hL b).2.2.2 6#5 (by decide) (by decide) (by decide) (by decide)]; exact h6 b
    have h7V : ∀ b, (V b).r 7#5 = BitVec.ofNat 64 nk := fun b => by
      rw [(hL b).2.2.2 7#5 (by decide) (by decide) (by decide) (by decide)]; exact h7 b
    -- mov w3, w2
    refine kpure hR (fun b => setR (V b) 3#5 (BitVec.ofNat 64 j)) 0x100dcb0#64 0x100dcb4#64 _ hra hcV rfl
      (fun b => (ex_mov32 (E b) (V b) 0x100dcb0#64 0x100dcb4#64 3#5 2#5 rfl (by decide) rfl).trans (by rw [h2 b, zxlo j (by omega)])) ?_
    -- add w5, w2, #1
    refine kpure hR (fun b => setR (setR (V b) 3#5 (BitVec.ofNat 64 j)) 5#5 (BitVec.ofNat 64 (j + 1)))
      0x100dcb4#64 0x100dcb8#64 _ hra hcV rfl
      (fun b => ex_addi32 _ _ _ _ 5#5 2#5 rfl (by decide) rfl 1#12 (BitVec.ofNat 64 (j + 1)) (by simp [h2 b]; exact add1 j (by omega))) ?_
    -- ldr x4, [x6, x3, lsl #3]
    have tk : keysAddr.toNat = 0x1011a18 := rfl
    have e8 : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := by
      rw [BitVec.toNat_ofNat]; omega
    have tkj : (keysAddr + BitVec.ofNat 64 (8 * j)).toNat = 0x1011a18 + 8 * j := by
      rw [BitVec.toNat_add, e8, tk]; omega
    refine kldr hR 0x100dcb8#64 0x100dcbc#64 .W64 .X64 4#5 (.RegOffset (.gpr 6#5) (.gpr 3#5) .UXTX 3)
      (keysAddr + BitVec.ofNat 64 (8 * j)) (fun b => (V0 b).m.read64 (keysAddr + BitVec.ofNat 64 (8 * j)))
      hra hcV rfl rfl (fun b => al_gpr _ _ _ _ ⟨6#5, rfl⟩)
      (fun b => by rw [ea_reg3 _ _ _ _ _ rfl rfl]; simp [h6V b, shl3 j (by omega)])
      (fun b => canRead_rw (by
        have := rwN_sub (hkr b) (8 * j) 8 (by omega)
        simp only [setR_m, (hL b).2.1]
        exact this))
      (fun b => by simp only [setR_m, (hL b).2.1]; rfl) ?_
    by_cases hz : K.getD j 0 = 0
    · -- found
      refine kcbz hR 0x100dcbc#64 0x100dcec#64 .W64 false 4#5 0x30#64
        (fun b => (V0 b).m.read64 (keysAddr + BitVec.ofNat 64 (8 * j))) true hra hcV rfl
        (fun b => by rw [rW64 _ _ _ 4#5 rfl]; simp)
        (fun b => by
          have := hk b j hj128
          rw [hz] at this
          have e0 : (V0 b).m.read64 (keysAddr + BitVec.ofNat 64 (8 * j)) = 0#64 :=
            BitVec.eq_of_toNat_eq (by rw [this]; rfl)
          simp [e0]) ?_
      have hfj : ffrom K nk 0 = some j := by
        rw [hf, ffrom_step K nk i (by omega), ← hj, if_pos hz]
      refine Kf j _ hfj (fun b => ⟨(hL b).1, (hL b).2.1, (hL b).2.2.1, fun i a2 a3 a4 a5 => ?_⟩)
        (fun b => by simp [h2 b]) (fun b => by simp)
      simp [a2, a3, a4, a5, (hL b).2.2.2 i a2 a3 a4 a5]
    · refine kcbz hR 0x100dcbc#64 0x100dcc0#64 .W64 false 4#5 0x30#64
        (fun b => (V0 b).m.read64 (keysAddr + BitVec.ofNat 64 (8 * j))) false hra hcV rfl
        (fun b => by rw [rW64 _ _ _ 4#5 rfl]; simp)
        (fun b => by
          have := hk b j hj128
          simp only [beq_eq_false_iff_ne]
          intro e; rw [e] at this; exact hz (by rw [← this]; rfl)) ?_
      have hfn : ffrom K nk 0 = ffrom K nk (i + 1) := by
        rw [hf, ffrom_step K nk i (by omega), ← hj, if_neg hz]
      obtain ⟨j', hj'⟩ : ∃ j', j' = (j + 1) % 128 := ⟨_, rfl⟩
      -- and w2, w5, #0x7f
      refine kpure hR (fun b => setR (setR (setR (setR (V b) 3#5 (BitVec.ofNat 64 j)) 5#5
          (BitVec.ofNat 64 (j + 1))) 4#5 ((V0 b).m.read64 (keysAddr + BitVec.ofNat 64 (8 * j)))) 2#5
          (BitVec.ofNat 64 j'))
        0x100dcc0#64 0x100dcc4#64 _ hra hcV rfl
        (fun b => ex_andi32 _ _ _ _ 2#5 5#5 rfl (by decide) rfl _ _
          (by simp; rw [hj']; exact and7f (j + 1) (by omega))) ?_
      -- cmp w7, w2
      refine kpure hR _ 0x100dcc4#64 0x100dcc8#64 _ hra hcV rfl
        (fun b => ex_cmpr32p _ _ _ _ 7#5 2#5 rfl (by decide) (by decide)
          (AddWithCarry32 (BitVec.ofNat 32 nk) (~~~(BitVec.ofNat 32 j')) true).2
          (by simp [h7V b, lo32_ofNat nk (by omega), lo32_ofNat j' (by omega)])) ?_
      by_cases hend : i + 1 = 128
      · -- back at `next_key`: all taken
        have hjn : j' = nk := by omega
        refine kbcond hR 0x100dcc8#64 0x100dccc#64 .NE 0xffffffffffffffe8#64 false hra hcV rfl
          (fun b => by simp [ConditionHolds, z_sub32, hjn]) ?_
        refine Kn _ (by rw [hfn, hend, ffrom_end]) (fun b => ⟨(hL b).1, (hL b).2.1, (hL b).2.2.1,
          fun i a2 a3 a4 a5 => ?_⟩)
        simp [a2, a3, a4, a5, (hL b).2.2.2 i a2 a3 a4 a5]
      · have hjn : BitVec.ofNat 32 nk ≠ BitVec.ofNat 32 j' := by
          intro e
          have := congrArg BitVec.toNat e
          simp only [BitVec.toNat_ofNat] at this
          omega
        refine kbcond hR 0x100dcc8#64 0x100dcb0#64 .NE 0xffffffffffffffe8#64 true hra hcV rfl
          (fun b => by simp [ConditionHolds, z_sub32, hjn]) ?_
        refine ih (i + 1) _ (by omega) (by omega) (by rw [hfn]) (fun b => ⟨(hL b).1, (hL b).2.1, (hL b).2.2.1,
          fun i a2 a3 a4 a5 => ?_⟩) (fun b => by simp; rw [hj', hj]; congr 1; omega)
        simp [a2, a3, a4, a5, (hL b).2.2.2 i a2 a3 a4 a5]

end Q790

end
end

section
section
/-!
# q790: `pthread_key_create` (`0x100dc5c`) as a segment

Its frame (`0x30` bytes below the entry `sp`) and that of `pthread_rwlock_wrlock` below it make
the `0x60` stack bytes it may write.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem isRw_write32 {m : Memory} {x : BitVec 64} (a : BitVec 64) (v : BitVec 32) (h : IsRw m x) :
    IsRw (m.write32 a v) x := by
  unfold Mem.write32
  exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ h)))

theorem isRw_write64 {m : Memory} {x : BitVec 64} (a : BitVec 64) (v : BitVec 64) (h : IsRw m x) :
    IsRw (m.write64 a v) x := by
  unfold Mem.write64
  exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
    (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ h)))))))

/-- The stack pointer at `pthread_key_create`'s entry and after its prologue. -/
structure SPok (SP S1 : BitVec 64) : Prop where
  al : SP.toNat % 16 = 0
  ge : 0x60 ≤ SP.toNat
  s1 : S1 = SP + 0xffffffffffffffd0#64

theorem SPok.t {SP S1 : BitVec 64} (h : SPok SP S1) : S1.toNat + 0x30 = SP.toNat := by
  rw [h.s1, BitVec.toNat_add, BitVec.toNat_ofNat]; have := h.ge; omega

theorem SPok.back {SP S1 : BitVec 64} (h : SPok SP S1) : S1 + 0x30#64 = SP := by
  rw [h.s1, sp30]

/-- An address range off the `0x60` stack bytes below `SP`. -/
def OffStk (SP a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ SP.toNat - 0x60 ∨ SP.toNat ≤ a.toNat)

theorem OffStk.not_below {SP a : BitVec 64} {n : Nat} (h : OffStk SP a n) (hS : 0x60 ≤ SP.toNat) :
    ∀ i, i < n → ¬ Below SP 0x60 (a + BitVec.ofNat 64 i) := by
  intro i hi ⟨h1, h2⟩
  rw [toNat_add_of a i (by have := h.1; omega)] at h1 h2
  rcases h.2 with h | h <;> omega

theorem wr_r32 {SP a : BitVec 64} {Mx m : Memory} (w : Wrote (Below SP 0x60) Mx m) (h : OffStk SP a 4)
    (hS : 0x60 ≤ SP.toNat) : m.read32 a = Mx.read32 a :=
  read32_congr (P := fun x => ¬ Below SP 0x60 x) w.rd a (h.not_below hS)

theorem wr_r64 {SP a : BitVec 64} {Mx m : Memory} (w : Wrote (Below SP 0x60) Mx m) (h : OffStk SP a 8)
    (hS : 0x60 ≤ SP.toNat) : m.read64 a = Mx.read64 a :=
  read64_congr (P := fun x => ¬ Below SP 0x60 x) w.rd a (h.not_below hS)

/-- `pthread_key_create`'s frame: the memory `m` is `Mx` but for the `0x60` stack bytes, and the
saved registers of `R` sit in the frame at `S1`. -/
structure Fr (SP S1 : BitVec 64) (R : BitVec 5 → BitVec 64) (Mx m : Memory) : Prop where
  wr : Wrote (Below SP 0x60) Mx m
  rw : ∀ a, Below SP 0x60 a → IsRw m a
  code : Code m
  f0 : m.read64 S1 = R 29#5
  f8 : m.read64 (S1 + 8#64) = R 30#5
  f10 : m.read64 (S1 + 0x10#64) = R 19#5
  f18 : m.read64 (S1 + 0x10#64 + 8#64) = R 20#5
  f20 : m.read64 (S1 + 0x20#64) = R 21#5

section
variable {SP S1 : BitVec 64} {R : BitVec 5 → BitVec 64} {Mx m : Memory}

theorem Fr.slots (ok : SPok SP S1) (a : BitVec 64) (n : Nat) (h : OffStk SP a n) :
    Apart S1 8 a n ∧ Apart (S1 + 8#64) 8 a n ∧ Apart (S1 + 0x10#64) 8 a n ∧
      Apart (S1 + 0x10#64 + 8#64) 8 a n ∧ Apart (S1 + 0x20#64) 8 a n := by
  have t := ok.t; have g := ok.ge; have h1 := h.1; have h2 := h.2
  have t8 : (S1 + 8#64).toNat = S1.toNat + 8 := toNat_add_of S1 8 (by omega)
  have t10 : (S1 + 0x10#64).toNat = S1.toNat + 0x10 := toNat_add_of S1 0x10 (by omega)
  have t18 : (S1 + 0x10#64 + 8#64).toNat = S1.toNat + 0x18 := by
    rw [toNat_add_of _ 8 (by omega), t10]
  have t20 : (S1 + 0x20#64).toNat = S1.toNat + 0x20 := toNat_add_of S1 0x20 (by omega)
  refine ⟨apart_toNat (by omega) h1 (by omega), apart_toNat (by omega) h1 (by omega),
    apart_toNat (by omega) h1 (by omega), apart_toNat (by omega) h1 (by omega),
    apart_toNat (by omega) h1 (by omega)⟩

theorem Fr.w32 (f : Fr SP S1 R Mx m) (ok : SPok SP S1) (a : BitVec 64) (v : BitVec 32)
    (h : OffStk SP a 4) (hr : RwN Mx a 4) : Fr SP S1 R (Mx.write32 a v) (m.write32 a v) := by
  obtain ⟨s0, s8, s10, s18, s20⟩ := Fr.slots ok a 4 h
  exact ⟨f.wr.write32_both a v hr, fun x hx => isRw_write32 _ _ (f.rw x hx),
    code_write32 _ f.code (f.wr.rwN hr),
    by rw [read64_write32_apart _ _ _ _ s0, f.f0], by rw [read64_write32_apart _ _ _ _ s8, f.f8],
    by rw [read64_write32_apart _ _ _ _ s10, f.f10], by rw [read64_write32_apart _ _ _ _ s18, f.f18],
    by rw [read64_write32_apart _ _ _ _ s20, f.f20]⟩

theorem Fr.w64 (f : Fr SP S1 R Mx m) (ok : SPok SP S1) (a : BitVec 64) (v : BitVec 64)
    (h : OffStk SP a 8) (hr : RwN Mx a 8) : Fr SP S1 R (Mx.write64 a v) (m.write64 a v) := by
  obtain ⟨s0, s8, s10, s18, s20⟩ := Fr.slots ok a 8 h
  exact ⟨f.wr.write64_both a v hr, fun x hx => isRw_write64 _ _ (f.rw x hx),
    code_write64 _ f.code (f.wr.rwN hr),
    by rw [read64_write64_apart _ _ _ _ s0, f.f0], by rw [read64_write64_apart _ _ _ _ s8, f.f8],
    by rw [read64_write64_apart _ _ _ _ s10, f.f10], by rw [read64_write64_apart _ _ _ _ s18, f.f18],
    by rw [read64_write64_apart _ _ _ _ s20, f.f20]⟩

/-- After `pthread_rwlock_wrlock`, whose frame lies below `S1`. -/
theorem Fr.below {m' : Memory} (f : Fr SP S1 R Mx m) (ok : SPok SP S1) (a : BitVec 64) (v : BitVec 32)
    (h : OffStk SP a 4) (hr : RwN Mx a 4) (w : Wrote (Below S1 0x30) (m.write32 a v) m')
    (hc : Code m') : Fr SP S1 R (Mx.write32 a v) m' := by
  have f' := f.w32 ok a v h hr
  have t := ok.t
  have sub : ∀ x, Below S1 0x30 x → Below SP 0x60 x := fun x ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  have keep : ∀ (o : BitVec 64), S1.toNat + o.toNat + 8 ≤ SP.toNat → (S1 + o).toNat = S1.toNat + o.toNat →
      m'.read64 (S1 + o) = (m.write32 a v).read64 (S1 + o) := by
    intro o h1 h2
    refine read64_congr (P := fun x => ¬ Below S1 0x30 x) w.rd _ fun i hi ⟨b1, b2⟩ => ?_
    rw [toNat_add_of _ i (by omega), h2] at b2
    omega
  have t8 : (S1 + 8#64).toNat = S1.toNat + 8 := toNat_add_of S1 8 (by omega)
  have t10 : (S1 + 0x10#64).toNat = S1.toNat + 0x10 := toNat_add_of S1 0x10 (by omega)
  have t18 : (S1 + 0x18#64).toNat = S1.toNat + 0x18 := toNat_add_of S1 0x18 (by omega)
  have t20 : (S1 + 0x20#64).toNat = S1.toNat + 0x20 := toNat_add_of S1 0x20 (by omega)
  have e18 : S1 + 0x10#64 + 8#64 = S1 + 0x18#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨f'.wr.trans (w.mono sub), fun x hx => w.isRw (f'.rw x hx), hc, ?_, ?_, ?_, ?_, ?_⟩
  · have := keep 0#64 (by simp; omega) (by simp)
    rw [BitVec.add_zero] at this; rw [this]; exact f'.f0
  · rw [keep 8#64 (by simp; omega) t8]; exact f'.f8
  · rw [keep 0x10#64 (by simp; omega) t10]; exact f'.f10
  · rw [e18, keep 0x18#64 (by simp; omega) t18, ← e18]; exact f'.f18
  · rw [keep 0x20#64 (by simp; omega) t20]; exact f'.f20

end

/-- What `pthread_key_create` leaves: `sp` back at `SP`, `x19`–`x30` those of `R`, memory `Mf`
but for the `0x60` stack bytes, `x0 = r0`. -/
def KOut (k : State → State) (s₀ : Bool → State) (Q : (Bool → State) → Prop) (E : Bool → State)
    (SP ret : BitVec 64) (R : Bool → BitVec 5 → BitVec 64) (Mf : Bool → Memory) (r0 : BitVec 64) : Prop :=
  ∀ W : Bool → Vx, (∀ b, (W b).sp = SP) → (∀ b (i : BitVec 5), 18 < i.toNat → (W b).r i = R b i) →
    (∀ b, Wrote (Below SP 0x60) (Mf b) (W b).m) → (W false).x = (W true).x → (∀ b, Code (W b).m) →
    (∀ b, (W b).r 0#5 = r0) → Reach k s₀ (fun b => mk (E b) (W b) ret) Q

/-- The registers `x22`–`x28` (and `x31`) are those of `R`. -/
def Hi (V : Vx) (R : BitVec 5 → BitVec 64) : Prop :=
  ∀ i : BitVec 5, 21 < i.toNat → i ≠ 29#5 → i ≠ 30#5 → V.r i = R i

/-- The epilogue at `0x100dd04`. -/
theorem kcEpi {E : Bool → State} (hR : Run E) {V : Bool → Vx} {SP S1 ret r0 : BitVec 64}
    {R : Bool → BitVec 5 → BitVec 64} {Mx : Bool → Memory}
    (hra : RaOut s₀ 0x100dc5c 0x100e8e4) (ok : SPok SP S1) (hS' : ∀ b, SP.toNat ≤ (s₀ b).sp.toNat)
    (hsp : ∀ b, (V b).sp = S1) (hf : ∀ b, Fr SP S1 (R b) (Mx b) (V b).m)
    (hhi : ∀ b, Hi (V b) (R b)) (hret : ∀ b, R b 30#5 = ret) (hx : (V false).x = (V true).x)
    (h0 : ∀ b, (V b).r 0#5 = r0)
    (K : KOut k s₀ Q E SP ret R Mx r0) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100dd04#64) Q := by
  have t := ok.t; have g := ok.ge; have al := ok.al
  have fr : ∀ b (a : BitVec 64) (n : Nat), S1.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat →
      RwN (V b).m a n := fun b a n h1 h2 => rwN_below (hf b).rw (by omega) h2
  have t8 : (S1 + 8#64).toNat = S1.toNat + 8 := toNat_add_of S1 8 (by omega)
  have t10 : (S1 + 0x10#64).toNat = S1.toNat + 0x10 := toNat_add_of S1 0x10 (by omega)
  have t18 : (S1 + 0x10#64 + 8#64).toNat = S1.toNat + 0x18 := by
    rw [toNat_add_of _ 8 (by omega), t10]
  have t20 : (S1 + 0x20#64).toNat = S1.toNat + 0x20 := toNat_add_of S1 0x20 (by omega)
  have a1 : (S1 &&& 0b1111#64) = 0#64 := al16' S1 (by omega)
  have hsp' : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64 := fun b => by rw [hsp b]; exact a1
  refine kldp hR 0x100dd04#64 0x100dd08#64 19#5 20#5 (.Offset .sp 0x10#64) (S1 + 0x10#64)
    (fun b => R b 19#5) (fun b => R b 20#5) hra (fun b => (hf b).code) rfl rfl rfl
    (fun b => al_sp _ _ _ _ rfl (hsp' b)) (fun b => by rw [ea_sp, hsp b])
    (fun b => fr b _ 8 (by omega) (by omega)) (fun b => fr b _ 8 (by omega) (by omega))
    (fun b => (hf b).f10) (fun b => (hf b).f18) ?_
  refine kldr hR 0x100dd08#64 0x100dd0c#64 .W64 .X64 21#5 (.Offset .sp 0x20#64) (S1 + 0x20#64)
    (fun b => R b 21#5) hra (fun b => (hf b).code) rfl rfl
    (fun b => al_sp _ _ _ _ rfl (hsp' b)) (fun b => by rw [ea_sp]; simp [hsp b])
    (fun b => canRead_rw (fr b _ 8 (by omega) (by omega)))
    (fun b => by show ((V b).m.read64 (S1 + 0x20#64)) = _; exact (hf b).f20) ?_
  refine kldpPost hR 0x100dd0c#64 0x100dd10#64 29#5 30#5 0x30#64 S1
    (fun b => R b 29#5) (fun _ => ret) hra (fun b => (hf b).code) rfl rfl rfl (fun b => by simp [hsp b])
    a1 (fun b => fr b _ 8 (by omega) (by omega)) (fun b => fr b _ 8 (by omega) (by omega))
    (fun b => (hf b).f0) (fun b => by rw [← hret b]; exact (hf b).f8) ?_
    (fun b _ => by rw [ok.back]; exact hS' b)
  refine kret hR 0x100dd10#64 ret 30#5 hra (fun b => (hf b).code) (Or.inl rfl) rfl (fun b => by simp) ?_
  refine K _ (fun b => by simp [ok.back]) (fun b i hi => ?_) (fun b => (hf b).wr) hx (fun b => (hf b).code)
    (fun b => by simp [h0 b])
  simp only [setS_r, setR_r]
  by_cases e30 : i = 30#5
  · subst e30; simp [hret b]
  by_cases e29 : i = 29#5
  · subst e29; simp
  by_cases e21 : i = 21#5
  · subst e21; simp
  by_cases e20 : i = 20#5
  · subst e20; simp
  by_cases e19 : i = 19#5
  · subst e19; simp
  simp only [e19, e20, e21, e29, e30, if_false]
  refine hhi b i ?_ e29 e30
  have : i.toNat ≠ 19 := fun h => e19 (BitVec.eq_of_toNat_eq h)
  have : i.toNat ≠ 20 := fun h => e20 (BitVec.eq_of_toNat_eq h)
  have : i.toNat ≠ 21 := fun h => e21 (BitVec.eq_of_toNat_eq h)
  omega

theorem OffStk.sub {SP a : BitVec 64} {n : Nat} (h : OffStk SP a n) (o k : Nat) (hk : o + k ≤ n)
    (hk0 : 0 < k := by decide) :
    OffStk SP (a + BitVec.ofNat 64 o) k := by
  have h1 := h.1
  rw [OffStk, toNat_add_of a o (by omega)]
  rcases h.2 with h | h
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr (by omega)⟩

theorem OffStk.zero {SP a : BitVec 64} {n : Nat} (h : OffStk SP a n) (k : Nat) (hk : k ≤ n)
    (hk0 : 0 < k := by decide) :
    OffStk SP a k := by
  have := h.sub 0 k (by omega) hk0; rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem rwN_zero {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) (k : Nat) (hk : k ≤ n) :
    RwN m a k := by
  have := rwN_sub h 0 k (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem trunc_ofNat (j : Nat) (h : j < 2 ^ 32) : (BitVec.ofNat 64 j).truncate 32 = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate]
  try omega

theorem ws32 (m : Memory) (a : BitVec 64) (j : Nat) (h : j < 2 ^ 32) :
    m.writeSized .W32 a (BitVec.ofNat 64 j) = m.write32 a (BitVec.ofNat 32 j) := by
  simp only [Mem.writeSized, trunc_ofNat j h]

theorem ws64 (m : Memory) (a v : BitVec 64) : m.writeSized .X64 a v = m.write64 a v := rfl

theorem hi_setR {V : Vx} {R : BitVec 5 → BitVec 64} (h : Hi V R) (d : BitVec 5) (x : BitVec 64)
    (hd : d.toNat ≤ 21 ∨ d = 29#5 ∨ d = 30#5) : Hi (setR V d x) R := by
  intro i h1 h2 h3
  simp only [setR_r]
  rw [if_neg]; exact h i h1 h2 h3
  rintro rfl
  rcases hd with hd | hd | hd
  · omega
  · exact h2 hd
  · exact h3 hd

/-- The key cell is off the key machinery. -/
def OffKeys (a : BitVec 64) (n : Nat) : Prop := a.toNat + n ≤ 0x10119e0 ∨ 0x1011e1c ≤ a.toNat

/-- The found path from `0x100dcec`: store the key, `next_key` and the destructor, unlock,
return 0. -/
theorem kcFound {E : Bool → State} (hR : Run E) {V : Bool → Vx} {SP S1 ret : BitVec 64}
    {R : Bool → BitVec 5 → BitVec 64} {Mx : Bool → Memory} (K0 d : BitVec 64) (j : Nat) (hj : j < 128)
    (hra : RaOut s₀ 0x100dc5c 0x100e8e4) (ok : SPok SP S1) (hS' : ∀ b, SP.toNat ≤ (s₀ b).sp.toNat)
    (hsp : ∀ b, (V b).sp = S1) (hf : ∀ b, Fr SP S1 (R b) (Mx b) (V b).m)
    (hhi : ∀ b, Hi (V b) (R b)) (hret : ∀ b, R b 30#5 = ret) (hx : (V false).x = (V true).x)
    (h1 : ∀ b, (V b).r 1#5 = 0x1011000#64) (h2 : ∀ b, (V b).r 2#5 = BitVec.ofNat 64 j)
    (h3 : ∀ b, (V b).r 3#5 = BitVec.ofNat 64 j) (h6 : ∀ b, (V b).r 6#5 = keysAddr)
    (h19 : ∀ b, (V b).r 19#5 = d) (h20 : ∀ b, (V b).r 20#5 = K0) (h21 : ∀ b, (V b).r 21#5 = 0x1011000#64)
    (hK0 : OffStk SP K0 4) (hK0k : OffKeys K0 4) (hLst : OffStk SP keyLockAddr 12)
    (hNst : OffStk SP nextKeyAddr 4) (hkst : OffStk SP keysAddr 1024)
    (hrK0 : ∀ b, RwN (Mx b) K0 4) (hrL : ∀ b, RwN (Mx b) keyLockAddr 12)
    (hrN : ∀ b, RwN (Mx b) nextKeyAddr 4) (hrk : ∀ b, RwN (Mx b) keysAddr 1024)
    (hL0 : ∀ b, (Mx b).read32 keyLockAddr = 0x7fffffff#32)
    (hL4 : ∀ b, (Mx b).read32 (keyLockAddr + 4#64) = 0#32)
    (K : KOut k s₀ Q E SP ret R (fun b => ((((Mx b).write32 K0 (BitVec.ofNat 32 j)).write32 nextKeyAddr
      (BitVec.ofNat 32 j)).write64 (keysAddr + BitVec.ofNat 64 (8 * j)) d).write32 keyLockAddr 0#32) 0#64) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100dcec#64) Q := by
  have hc : ∀ b, Code (V b).m := fun b => (hf b).code
  have hkj : OffStk SP (keysAddr + BitVec.ofNat 64 (8 * j)) 8 := hkst.sub (8 * j) 8 (by omega)
  have tk : keysAddr.toNat = 0x1011a18 := rfl
  have tkj : (keysAddr + BitVec.ofNat 64 (8 * j)).toNat = 0x1011a18 + 8 * j := by
    rw [toNat_add_of _ _ (by rw [tk]; omega), tk]
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have tL4 : (keyLockAddr + 4#64).toNat = 0x10119e4 := rfl
  -- str w2, [x20]
  refine kstr hR 0x100dcec#64 0x100dcf0#64 .W32 (.gpr 2#5) (.Offset (.gpr 20#5) 0#64) K0
    (fun _ => BitVec.ofNat 64 j) hra hc rfl (fun b => al_gpr _ _ _ _ ⟨20#5, rfl⟩)
    (fun b => by rw [ea_off _ _ _ _ _ rfl]; simp [h20 b]) (fun b => (hf b).wr.rwN (hrK0 b))
    (fun b => by rw [r64 _ _ _ 2#5 rfl]; simp [h2 b]) ?_
  simp only [ws32 _ _ j (by omega)]
  have f1 := fun b => (hf b).w32 ok K0 (BitVec.ofNat 32 j) hK0 (hrK0 b)
  -- add x0, x21, #0x9e0
  refine kpure hR _ 0x100dcf0#64 0x100dcf4#64 _ hra (fun b => (f1 b).code) rfl
    (fun b => ex_addi64 _ _ _ _ 0#5 21#5 rfl (by decide) rfl 0x9e0#12 keyLockAddr (by simp [h21 b]; rfl)) ?_
  -- str w2, [x1, #0xe18]
  refine kstr hR 0x100dcf4#64 0x100dcf8#64 .W32 (.gpr 2#5) (.Offset (.gpr 1#5) 0xe18#64) nextKeyAddr
    (fun _ => BitVec.ofNat 64 j) hra (fun b => (f1 b).code) rfl (fun b => al_gpr _ _ _ _ ⟨1#5, rfl⟩)
    (fun b => by rw [ea_off _ _ _ _ _ rfl]; simp [h1 b]; rfl)
    (fun b => (f1 b).wr.rwN (rwN_write32 _ _ (hrN b)))
    (fun b => by rw [r64 _ _ _ 2#5 rfl]; simp [h2 b]) ?_
  simp only [setR_m, setM_m, ws32 _ _ j (by omega)]
  have f2 := fun b => (f1 b).w32 ok nextKeyAddr (BitVec.ofNat 32 j) hNst (rwN_write32 _ _ (hrN b))
  -- str x19, [x6, x3, lsl #3]
  refine kstr hR 0x100dcf8#64 0x100dcfc#64 .X64 (.gpr 19#5) (.RegOffset (.gpr 6#5) (.gpr 3#5) .UXTX 3)
    (keysAddr + BitVec.ofNat 64 (8 * j)) (fun _ => d) hra (fun b => (f2 b).code) rfl
    (fun b => al_gpr _ _ _ _ ⟨6#5, rfl⟩)
    (fun b => by rw [ea_reg3 _ _ _ _ _ rfl rfl]; simp [h6 b, h3 b, shl3 j (by omega)])
    (fun b => (f2 b).wr.rwN (rwN_write32 _ _ (rwN_write32 _ _ (rwN_sub (hrk b) (8 * j) 8 (by omega)))))
    (fun b => by rw [r64 _ _ _ 19#5 rfl]; simp [h19 b]) ?_
  simp only [setR_m, setM_m, ws64]
  have f3 := fun b => (f2 b).w64 ok _ d hkj (rwN_write32 _ _ (rwN_write32 _ _ (rwN_sub (hrk b) (8 * j) 8 (by omega))))
  -- bl pthread_rwlock_unlock
  refine kbl hR 0x100dcfc#64 0x100e74c#64 0xa50#64 hra (fun b => (f3 b).code) rfl ?_
  have rL : ∀ b, RwN ((((Mx b).write32 K0 (BitVec.ofNat 32 j)).write32 nextKeyAddr (BitVec.ofNat 32 j)).write64
      (keysAddr + BitVec.ofNat 64 (8 * j)) d) keyLockAddr 12 := fun b =>
    rwN_write64 _ _ (rwN_write32 _ _ (rwN_write32 _ _ (hrL b)))
  refine unlockSeg hR keyLockAddr 0x100dd00#64 (hra.mono (by decide) (by decide))
    (fun b => (f3 b).code) (fun b => by simp) (fun b => by simp) (by rw [tL])
    (fun b => (f3 b).wr.rwN (rL b))
    (fun b => by
      simp only [setR_m, setM_m]
      rw [wr_r32 (f3 b).wr (hLst.zero 4 (by omega)) ok.ge,
        read32_write64_apart _ _ _ _ (apart_toNat (by rw [tL]; omega) (by rw [tkj]; omega) (by rw [tL, tkj]; omega)),
        read32_write32_apart _ _ _ _ (apart_toNat (by rw [tL]; omega) (by rw [tN]; omega) (by rw [tL, tN]; omega)),
        read32_write32_apart _ _ _ _ (apart_toNat (by rw [tL]; omega) hK0.1 (by rw [tL]; rcases hK0k with h | h <;> omega)),
        hL0 b])
    (fun b => by
      simp only [setR_m, setM_m]
      rw [wr_r32 (f3 b).wr (by
          have := hLst.sub 4 4 (by omega); exact this) ok.ge,
        read32_write64_apart _ _ _ _ (apart_toNat (by rw [tL4]; omega) (by rw [tkj]; omega) (by rw [tL4, tkj]; omega)),
        read32_write32_apart _ _ _ _ (apart_toNat (by rw [tL4]; omega) (by rw [tN]; omega) (by rw [tL4, tN]; omega)),
        read32_write32_apart _ _ _ _ (apart_toNat (by rw [tL4]; omega) hK0.1 (by rw [tL4]; rcases hK0k with h | h <;> omega)),
        hL4 b])
    (by simpa using hx) (fun W hWs hWr hWm hWx hWc hW0 => ?_)
  have f4 : ∀ b, Fr SP S1 (R b) _ (W b).m := fun b => by
    rw [hWm b]; simp only [setR_m, setM_m]
    exact (f3 b).w32 ok keyLockAddr 0#32 (hLst.zero 4 (by omega)) (rwN_zero (rL b) 4 (by omega))
  have hiW : ∀ b, Hi (W b) (R b) := fun b i i1 i2 i3 => by
    have n30 : ¬ (i = 30) := fun h => i3 (h.trans rfl)
    have n0 : ¬ (i = 0#5) := by rintro rfl; simp at i1
    rw [hWr b i (by omega)]; simp only [setR_r, n30, n0, if_false, setM_r]; exact hhi b i i1 i2 i3
  -- mov w0, #0
  refine kpure hR (fun b => setR (W b) 0#5 0#64) 0x100dd00#64 0x100dd04#64 _ hra (fun b => (f4 b).code) rfl
    (fun b => ex_movz32 _ _ _ _ 0#5 rfl (by decide) 0#16 0 0#64 (by decide)) ?_
  exact kcEpi hR hra ok hS' (fun b => by simp [hWs b, hsp b]) f4
    (fun b => hi_setR (hiW b) 0#5 0#64 (Or.inl (by decide))) hret hWx (fun b => by simp) K

/-- The path from `0x100dccc` when all keys are taken: unlock, return `EAGAIN`. -/
theorem kcNone {E : Bool → State} (hR : Run E) {V : Bool → Vx} {SP S1 ret : BitVec 64}
    {R : Bool → BitVec 5 → BitVec 64} {Mx : Bool → Memory}
    (hra : RaOut s₀ 0x100dc5c 0x100e8e4) (ok : SPok SP S1) (hS' : ∀ b, SP.toNat ≤ (s₀ b).sp.toNat)
    (hsp : ∀ b, (V b).sp = S1) (hf : ∀ b, Fr SP S1 (R b) (Mx b) (V b).m)
    (hhi : ∀ b, Hi (V b) (R b)) (hret : ∀ b, R b 30#5 = ret) (hx : (V false).x = (V true).x)
    (h21 : ∀ b, (V b).r 21#5 = 0x1011000#64) (hLst : OffStk SP keyLockAddr 12)
    (hrL : ∀ b, RwN (Mx b) keyLockAddr 12)
    (hL0 : ∀ b, (Mx b).read32 keyLockAddr = 0x7fffffff#32)
    (hL4 : ∀ b, (Mx b).read32 (keyLockAddr + 4#64) = 0#32)
    (K : KOut k s₀ Q E SP ret R (fun b => (Mx b).write32 keyLockAddr 0#32) 11#64) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100dccc#64) Q := by
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  refine kpure hR _ 0x100dccc#64 0x100dcd0#64 _ hra (fun b => (hf b).code) rfl
    (fun b => ex_addi64 _ _ _ _ 0#5 21#5 rfl (by decide) rfl 0x9e0#12 keyLockAddr (by simp [h21 b]; rfl)) ?_
  refine kbl hR 0x100dcd0#64 0x100e74c#64 0xa7c#64 hra (fun b => (hf b).code) rfl ?_
  refine unlockSeg hR keyLockAddr 0x100dcd4#64 (hra.mono (by decide) (by decide))
    (fun b => (hf b).code) (fun b => by simp) (fun b => by simp) (by rw [tL])
    (fun b => (hf b).wr.rwN (hrL b))
    (fun b => by
      simp only [setR_m]
      rw [wr_r32 (hf b).wr (hLst.zero 4 (by omega)) ok.ge, hL0 b])
    (fun b => by
      simp only [setR_m]
      rw [wr_r32 (hf b).wr (hLst.sub 4 4 (by omega)) ok.ge, hL4 b])
    (by simpa using hx) (fun W hWs hWr hWm hWx hWc hW0 => ?_)
  have f4 : ∀ b, Fr SP S1 (R b) _ (W b).m := fun b => by
    rw [hWm b]; simp only [setR_m]
    exact (hf b).w32 ok keyLockAddr 0#32 (hLst.zero 4 (by omega)) (rwN_zero (hrL b) 4 (by omega))
  have hiW : ∀ b, Hi (W b) (R b) := fun b i i1 i2 i3 => by
    have n30 : ¬ (i = 30) := fun h => i3 (h.trans rfl)
    have n0 : ¬ (i = 0#5) := by rintro rfl; simp at i1
    rw [hWr b i (by omega)]; simp only [setR_r, n30, n0, if_false]; exact hhi b i i1 i2 i3
  refine kpure hR (fun b => setR (W b) 0#5 11#64) 0x100dcd4#64 0x100dcd8#64 _ hra (fun b => (f4 b).code) rfl
    (fun b => ex_movz32 _ _ _ _ 0#5 rfl (by decide) 0xb#16 0 11#64 (by decide)) ?_
  refine kb hR 0x100dcd8#64 0x100dd04#64 0x2c#64 hra (fun b => (f4 b).code) rfl ?_
  exact kcEpi hR hra ok hS' (fun b => by simp [hWs b, hsp b]) f4
    (fun b => hi_setR (hiW b) 0#5 11#64 (Or.inl (by decide))) hret hWx (fun b => by simp) K

theorem z_sub64 (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  have e : (AddWithCarry64 x (~~~y) true).2.z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [e, Poly.subc64]
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0#64 := by
      intro h'
      apply h
      have e2 := congrArg BitVec.toNat h'
      rw [BitVec.toNat_sub] at e2
      apply BitVec.eq_of_toNat_eq
      have := x.isLt; have := y.isLt
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at e2
      omega
    simp [h, this]

/-- The key found or not: the memory after the search. -/
def kcFoundMem (m : Memory) (K0 d : BitVec 64) (j : Nat) : Memory :=
  (((m.write32 K0 (BitVec.ofNat 32 j)).write32 nextKeyAddr (BitVec.ofNat 32 j)).write64
    (keysAddr + BitVec.ofNat 64 (8 * j)) d).write32 keyLockAddr 0#32

/-- The middle part from `0x100dc80`: pick the destructor, lock `key_lock`, search. -/
theorem kcMid {E : Bool → State} (hR : Run E) {V : Bool → Vx} {SP S1 ret : BitVec 64}
    {R : Bool → BitVec 5 → BitVec 64} {Mx : Bool → Memory} (K0 D : BitVec 64) (Ks : List Nat) (nk : Nat)
    (hnk : nk < 128)
    (hra : RaOut s₀ 0x100dc5c 0x100e8e4) (ok : SPok SP S1) (hS' : ∀ b, SP.toNat ≤ (s₀ b).sp.toNat)
    (hsp : ∀ b, (V b).sp = S1) (hf : ∀ b, Fr SP S1 (R b) (Mx b) (V b).m)
    (hhi : ∀ b, Hi (V b) (R b)) (hret : ∀ b, R b 30#5 = ret) (hx : (V false).x = (V true).x)
    (h19 : ∀ b, (V b).r 19#5 = D) (h20 : ∀ b, (V b).r 20#5 = K0)
    (hK0 : OffStk SP K0 4) (hK0k : OffKeys K0 4) (hLst : OffStk SP keyLockAddr 12)
    (hNst : OffStk SP nextKeyAddr 4) (hkst : OffStk SP keysAddr 1024)
    (hrK0 : ∀ b, RwN (Mx b) K0 4) (hrL : ∀ b, RwN (Mx b) keyLockAddr 12)
    (hrN : ∀ b, RwN (Mx b) nextKeyAddr 4) (hrk : ∀ b, RwN (Mx b) keysAddr 1024)
    (hL0 : ∀ b, (Mx b).read32 keyLockAddr = 0#32)
    (hL4 : ∀ b, (Mx b).read32 (keyLockAddr + 4#64) = 0#32)
    (hN : ∀ b, (Mx b).read32 nextKeyAddr = BitVec.ofNat 32 nk)
    (hks : ∀ b j, j < 128 → ((Mx b).read64 (keysAddr + BitVec.ofNat 64 (8 * j))).toNat = Ks.getD j 0)
    (Kf : ∀ j, ffrom Ks nk 0 = some j → KOut k s₀ Q E SP ret R
      (fun b => kcFoundMem ((Mx b).write32 keyLockAddr 0x7fffffff#32) K0
        (if D = 0#64 then nodtorAddr else D) j) 0#64)
    (Kn : ffrom Ks nk 0 = none → KOut k s₀ Q E SP ret R
      (fun b => ((Mx b).write32 keyLockAddr 0x7fffffff#32).write32 keyLockAddr 0#32) 11#64) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100dc80#64) Q := by
  have hc : ∀ b, Code (V b).m := fun b => (hf b).code
  have t := ok.t; have g := ok.ge
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have tL4 : (keyLockAddr + 4#64).toNat = 0x10119e4 := rfl
  have tk : keysAddr.toNat = 0x1011a18 := rfl
  obtain ⟨d, hd⟩ : ∃ d, d = (if D = 0#64 then nodtorAddr else D) := ⟨_, rfl⟩
  -- cmp x19, #0; nop; adr x0, nodtor; adrp x21; csel x19, x0, x19, eq
  refine kpure hR _ 0x100dc80#64 0x100dc84#64 _ hra hc rfl
    (fun b => ex_cmpi64 _ _ _ _ 19#5 rfl rfl 0#12) ?_
  refine knop hR 0x100dc84#64 0x100dc88#64 hra hc rfl ?_
  refine kpure hR _ 0x100dc88#64 0x100dc8c#64 _ hra hc rfl
    (fun b => ex_adr _ _ _ _ 0#5 rfl (by decide) false _ nodtorAddr (by decide)) ?_
  refine kpure hR _ 0x100dc8c#64 0x100dc90#64 _ hra hc rfl
    (fun b => ex_adr _ _ _ _ 21#5 rfl (by decide) true _ 0x1011000#64 (by decide)) ?_
  refine kpure hR _ 0x100dc90#64 0x100dc94#64 _ hra hc rfl
    (fun b => ex_csel64 _ _ _ _ 19#5 0#5 19#5 rfl (by decide) rfl rfl .EQ d (by
      simp only [setR_r, setF_r, setR_ps, setF_ps, ConditionHolds, z_sub64, h19 b, hd]
      by_cases e : D = 0#64 <;> simp [e])) ?_
  -- add x0, x21, #0x9e0; bl pthread_rwlock_wrlock
  refine kpure hR _ 0x100dc94#64 0x100dc98#64 _ hra hc rfl
    (fun b => ex_addi64 _ _ _ _ 0#5 21#5 rfl (by decide) rfl 0x9e0#12 keyLockAddr (by simp; rfl)) ?_
  refine kbl hR 0x100dc98#64 0x100e7e0#64 0xb48#64 hra hc rfl ?_
  have hS1al : S1.toNat % 16 = 0 := by have := ok.al; omega
  refine wrlockSeg hR keyLockAddr S1 0x100dc9c#64 (hra.mono (by decide) (by decide)) hc
    (fun b => by simp) (fun b => by simp) (fun b => by simp [hsp b]) hS1al (by omega)
    (fun b a ha => (hf b).rw a ⟨by have := ha.1; omega, by have := ha.2; omega⟩)
    (by rw [tL]) (by rw [tL]; omega) (by rw [tL]; rcases hLst.2 with h | h <;> omega)
    (fun b => by simp only [setR_m, setF_m]; exact (hf b).wr.rwN (rwN_zero (hrL b) 4 (by omega)))
    (fun b => by simp only [setR_m, setF_m]; rw [wr_r32 (hf b).wr (hLst.zero 4 (by omega)) ok.ge, hL0 b])
    (by simpa using hx) (fun W hWs hWr hWm hWx hWc => ?_)
  have f1 : ∀ b, Fr SP S1 (R b) ((Mx b).write32 keyLockAddr 0x7fffffff#32) (W b).m := fun b =>
    (hf b).below ok keyLockAddr _ (hLst.zero 4 (by omega)) (rwN_zero (hrL b) 4 (by omega))
      (by have := hWm b; simpa using this) (hWc b)
  have tkj : ∀ j, j < 128 → (keysAddr + BitVec.ofNat 64 (8 * j)).toNat = 0x1011a18 + 8 * j := fun j hj => by
    rw [toNat_add_of _ _ (by rw [tk]; omega), tk]
  -- adrp x1; nop; adr x6, keys; ldr w7, [x1, #0xe18]; mov w2, w7
  refine kpure hR (fun b => setR (W b) 1#5 0x1011000#64) 0x100dc9c#64 0x100dca0#64 _ hra hWc rfl
    (fun b => ex_adr _ _ _ _ 1#5 rfl (by decide) true _ 0x1011000#64 (by decide)) ?_
  refine knop hR 0x100dca0#64 0x100dca4#64 hra hWc rfl ?_
  refine kpure hR (fun b => setR (setR (W b) 1#5 0x1011000#64) 6#5 keysAddr) 0x100dca4#64 0x100dca8#64 _
    hra hWc rfl (fun b => ex_adr _ _ _ _ 6#5 rfl (by decide) false _ keysAddr (by decide)) ?_
  refine kldr hR 0x100dca8#64 0x100dcac#64 .W32 .W32 7#5 (.Offset (.gpr 1#5) 0xe18#64) nextKeyAddr
    (fun _ => BitVec.ofNat 64 nk) hra hWc rfl rfl (fun b => al_gpr _ _ _ _ ⟨1#5, rfl⟩)
    (fun b => by rw [ea_off _ _ _ _ _ rfl]; simp; rfl)
    (fun b => canRead_rw ((f1 b).wr.rwN (rwN_write32 _ _ (hrN b))))
    (fun b => by
      have e : (W b).m.read32 nextKeyAddr = BitVec.ofNat 32 nk := by
        rw [wr_r32 (f1 b).wr hNst ok.ge, read32_write32_apart _ _ _ _
          (apart_toNat (by rw [tN]; omega) (by rw [tL]; omega) (by rw [tL, tN]; omega)), hN b]
      simp only [setR_m, ldVal, Mem.readSized, e]
      apply BitVec.eq_of_toNat_eq
      simp
      omega) ?_
  refine kpure hR (fun b => setR (setR (setR (setR (W b) 1#5 0x1011000#64) 6#5 keysAddr) 7#5
      (BitVec.ofNat 64 nk)) 2#5 (BitVec.ofNat 64 ((nk + 0) % 128))) 0x100dcac#64 0x100dcb0#64 _ hra hWc rfl
    (fun b => (ex_mov32 (E b) _ 0x100dcac#64 0x100dcb0#64 2#5 7#5 rfl (by decide) rfl).trans (by
      simp only [setR_r, show (7#5 : BitVec 5) = 7#5 from rfl, if_true]
      rw [zxlo nk (by omega), show (nk + 0) % 128 = nk by omega])) ?_
  have hi0 : ∀ b, Hi (setR (setR (setR (setR (W b) 1#5 0x1011000#64) 6#5 keysAddr) 7#5
      (BitVec.ofNat 64 nk)) 2#5 (BitVec.ofNat 64 ((nk + 0) % 128))) (R b) := by
    intro b i i1 i2 i3
    have a0 : ¬ i = 0#5 := by rintro rfl; simp at i1
    have a1 : ¬ i = 1#5 := by rintro rfl; simp at i1
    have a2 : ¬ i = 2#5 := by rintro rfl; simp at i1
    have a6 : ¬ i = 6#5 := by rintro rfl; simp at i1
    have a7 : ¬ i = 7#5 := by rintro rfl; simp at i1
    have a19 : ¬ i = 19#5 := by rintro rfl; simp at i1
    have a21 : ¬ i = 21#5 := by rintro rfl; simp at i1
    have a30 : ¬ i = 30 := fun h => i3 (h.trans rfl)
    simp only [setR_r, a1, a2, a6, a7, if_false]
    rw [hWr b i (by omega)]
    simp only [setR_r, setF_r, a0, a19, a21, a30, if_false]
    exact hhi b i i1 i2 i3
  have rW : ∀ b (i : BitVec 5), 18 < i.toNat → i ≠ 30 → (W b).r i = (V b).r i ∨ i = 19#5 ∨ i = 21#5 := by
    intro b i i1 i2
    by_cases a19 : i = 19#5
    · exact Or.inr (Or.inl a19)
    by_cases a21 : i = 21#5
    · exact Or.inr (Or.inr a21)
    have a0 : ¬ i = 0#5 := by rintro rfl; simp at i1
    left
    rw [hWr b i i1]
    simp only [setR_r, setF_r, a0, a19, a21, i2, if_false]
  have w19 : ∀ b, (W b).r 19#5 = d := fun b => by rw [hWr b 19#5 (by decide)]; simp
  have w20 : ∀ b, (W b).r 20#5 = K0 := fun b => by rw [hWr b 20#5 (by decide)]; simp [h20 b]
  have w21 : ∀ b, (W b).r 21#5 = 0x1011000#64 := fun b => by rw [hWr b 21#5 (by decide)]; simp
  have rLx : ∀ b, (W b).m = (setR (setR (setR (setR (W b) 1#5 0x1011000#64) 6#5 keysAddr) 7#5
      (BitVec.ofNat 64 nk)) 2#5 (BitVec.ofNat 64 ((nk + 0) % 128))).m := fun b => rfl
  have hL0' : ∀ b, ((Mx b).write32 keyLockAddr 0x7fffffff#32).read32 keyLockAddr = 0x7fffffff#32 :=
    fun b => read32_write32_same _ _ _
  have hL4' : ∀ b, ((Mx b).write32 keyLockAddr 0x7fffffff#32).read32 (keyLockAddr + 4#64) = 0#32 :=
    fun b => by
      rw [read32_write32_apart _ _ _ _ (apart_toNat (by rw [tL4]; omega) (by rw [tL]; omega)
        (by rw [tL, tL4]; omega)), hL4 b]
  refine keyLoop hR hra (fun b => setR (setR (setR (setR (W b) 1#5 0x1011000#64) 6#5 keysAddr) 7#5
      (BitVec.ofNat 64 nk)) 2#5 (BitVec.ofNat 64 ((nk + 0) % 128))) Ks nk hnk (fun b => hWc b) (fun b => by simp) (fun b => by simp)
    (fun b => (f1 b).wr.rwN (rwN_write32 _ _ (hrk b)))
    (fun b j hj => by
      simp only [setR_m]
      rw [wr_r64 (f1 b).wr (hkst.sub (8 * j) 8 (by omega)) ok.ge, read64_write32_apart _ _ _ _
        (apart_toNat (by rw [tkj j hj]; omega) (by rw [tL]; omega) (by rw [tL, tkj j hj]; omega)),
        hks b j hj])
    (fun j W2 hfj hLL h2 h3 => ?_) (fun W2 hfn hLL => ?_) 128 0 _ (by omega) (by omega) rfl
    (fun b => LL.refl _) (fun b => by simp)
  · have hj := ffrom_lt _ _ _ _ hfj
    refine kcFound hR K0 d j hj hra ok hS' (fun b => by rw [(hLL b).1]; simp [hWs b])
      (fun b => by rw [(hLL b).2.1]; exact f1 b)
      (fun b i i1 i2 i3 => by
        rw [(hLL b).2.2.2 i (by rintro rfl; simp at i1) (by rintro rfl; simp at i1)
          (by rintro rfl; simp at i1) (by rintro rfl; simp at i1)]
        exact hi0 b i i1 i2 i3)
      hret (by rw [(hLL false).2.2.1, (hLL true).2.2.1]; simpa using hWx)
      (fun b => by rw [(hLL b).2.2.2 1#5 (by decide) (by decide) (by decide) (by decide)]; simp)
      h2 h3
      (fun b => by rw [(hLL b).2.2.2 6#5 (by decide) (by decide) (by decide) (by decide)]; simp)
      (fun b => by rw [(hLL b).2.2.2 19#5 (by decide) (by decide) (by decide) (by decide)]; simp [w19 b])
      (fun b => by rw [(hLL b).2.2.2 20#5 (by decide) (by decide) (by decide) (by decide)]; simp [w20 b])
      (fun b => by rw [(hLL b).2.2.2 21#5 (by decide) (by decide) (by decide) (by decide)]; simp [w21 b])
      hK0 hK0k hLst hNst hkst (fun b => rwN_write32 _ _ (hrK0 b)) (fun b => rwN_write32 _ _ (hrL b))
      (fun b => rwN_write32 _ _ (hrN b)) (fun b => rwN_write32 _ _ (hrk b)) hL0' hL4' ?_
    subst hd
    exact Kf j hfj
  · refine kcNone hR hra ok hS' (fun b => by rw [(hLL b).1]; simp [hWs b])
      (fun b => by rw [(hLL b).2.1]; exact f1 b)
      (fun b i i1 i2 i3 => by
        rw [(hLL b).2.2.2 i (by rintro rfl; simp at i1) (by rintro rfl; simp at i1)
          (by rintro rfl; simp at i1) (by rintro rfl; simp at i1)]
        exact hi0 b i i1 i2 i3)
      hret (by rw [(hLL false).2.2.1, (hLL true).2.2.1]; simpa using hWx)
      (fun b => by rw [(hLL b).2.2.2 21#5 (by decide) (by decide) (by decide) (by decide)]; simp [w21 b])
      hLst (fun b => rwN_write32 _ _ (hrL b)) hL0' hL4' (Kn hfn)

/-- The prologue's frame. -/
def frMem (m : Memory) (S1 : BitVec 64) (R : BitVec 5 → BitVec 64) : Memory :=
  ((((m.write64 S1 (R 29#5)).write64 (S1 + 8#64) (R 30#5)).write64 (S1 + 0x10#64) (R 19#5)).write64
    (S1 + 0x10#64 + 8#64) (R 20#5)).write64 (S1 + 0x20#64) (R 21#5)

theorem Fr.init {SP S1 : BitVec 64} (ok : SPok SP S1) (m : Memory) (R : BitVec 5 → BitVec 64)
    (hc : Code m) (hstk : ∀ a, Below SP 0x60 a → IsRw m a) : Fr SP S1 R m (frMem m S1 R) := by
  have t := ok.t; have g := ok.ge
  have fr : ∀ (a : BitVec 64) (n : Nat), S1.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat → RwN m a n :=
    fun a n h1 h2 => rwN_below hstk (by omega) h2
  have fi : ∀ (a : BitVec 64) (n : Nat), S1.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat →
      InSet (Below SP 0x60) a n := fun a n h1 h2 => inset_below (by omega) h2
  have t8 : (S1 + 8#64).toNat = S1.toNat + 8 := toNat_add_of S1 8 (by omega)
  have t10 : (S1 + 0x10#64).toNat = S1.toNat + 0x10 := toNat_add_of S1 0x10 (by omega)
  have t18 : (S1 + 0x10#64 + 8#64).toNat = S1.toNat + 0x18 := by
    rw [toNat_add_of _ 8 (by omega), t10]
  have t20 : (S1 + 0x20#64).toNat = S1.toNat + 0x20 := toNat_add_of S1 0x20 (by omega)
  have a1 := Wrote.w64 (A := Below SP 0x60) (R 29#5) (fi S1 8 (by omega) (by omega)) (fr S1 8 (by omega) (by omega))
  have a2 := a1.trans (Wrote.w64 (R 30#5) (fi (S1 + 8#64) 8 (by omega) (by omega))
    (a1.rwN (fr _ 8 (by omega) (by omega))))
  have a3 := a2.trans (Wrote.w64 (R 19#5) (fi (S1 + 0x10#64) 8 (by omega) (by omega))
    (a2.rwN (fr _ 8 (by omega) (by omega))))
  have a4 := a3.trans (Wrote.w64 (R 20#5) (fi (S1 + 0x10#64 + 8#64) 8 (by omega) (by omega))
    (a3.rwN (fr _ 8 (by omega) (by omega))))
  have a5 := a4.trans (Wrote.w64 (R 21#5) (fi (S1 + 0x20#64) 8 (by omega) (by omega))
    (a4.rwN (fr _ 8 (by omega) (by omega))))
  have ap : ∀ (x y : BitVec 64), x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat → S1.toNat ≤ x.toNat →
      x.toNat + 8 ≤ SP.toNat → S1.toNat ≤ y.toNat → y.toNat + 8 ≤ SP.toNat → Apart x 8 y 8 :=
    fun x y h _ h2 _ h4 => apart_toNat (by omega) (by omega) h
  refine ⟨a5, fun a ha => isRw_write64 _ _ (isRw_write64 _ _ (isRw_write64 _ _ (isRw_write64 _ _
    (isRw_write64 _ _ (hstk a ha))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold frMem
    exact code_write64 _ (code_write64 _ (code_write64 _ (code_write64 _ (code_write64 _ hc
      (fr _ 8 (by omega) (by omega))) (rwN_write64 _ _ (fr _ 8 (by omega) (by omega))))
      (rwN_write64 _ _ (rwN_write64 _ _ (fr _ 8 (by omega) (by omega)))))
      (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (fr _ 8 (by omega) (by omega))))))
      (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (fr _ 8 (by omega) (by omega))))))
  · unfold frMem
    rw [read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),
      read64_write64_same]
  · unfold frMem
    rw [read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),
      read64_write64_same]
  · unfold frMem
    rw [read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),
      read64_write64_same]
  · unfold frMem
    rw [read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),
      read64_write64_same]
  · unfold frMem
    rw [read64_write64_same]

/-- `pthread_key_create`'s memory effect off the stack, from `m`: `tsd` set if null, `key_lock`
taken, the key stored (if found), `key_lock` released. -/
def kcMem (m : Memory) (TA K0 D : BitVec 64) (r : Option Nat) : Memory :=
  match r with
  | some j => kcFoundMem (((if m.read64 TA = 0#64 then m.write64 TA muslTsdAddr else m)).write32
      keyLockAddr 0x7fffffff#32) K0 (if D = 0#64 then nodtorAddr else D) j
  | none => ((if m.read64 TA = 0#64 then m.write64 TA muslTsdAddr else m).write32 keyLockAddr
      0x7fffffff#32).write32 keyLockAddr 0#32

theorem ldv64 (m : Memory) (a : BitVec 64) : ldVal .W64 (m.readSized .X64 false a) = m.read64 a := rfl

theorem tsd_ea (tp : BitVec 64) : tp + 0xffffffffffffffa8#64 = tsdPtrAddr tp := by
  unfold tsdPtrAddr
  rw [BitVec.sub_eq_add_neg, show -88#64 = (0xffffffffffffffa8#64 : BitVec 64) by decide]

/-- `pthread_key_create(K0, D)` from its entry to its return `ret`, with the thread pointer `tp`,
the `tsd` word `tv`, `next_key = nk` and the destructor words `Ks`. -/
theorem kcSeg {E : Bool → State} (hR : Run E) {V : Bool → Vx} (SP ret K0 D tp tv : BitVec 64)
    (Ks : List Nat) (nk : Nat) (hnk : nk < 128)
    (hra : RaOut s₀ 0x100dc5c 0x100e8e4) (hsp : ∀ b, (V b).sp = SP) (hal : SP.toNat % 16 = 0)
    (hge : 0x60 ≤ SP.toNat) (hstk : ∀ b a, Below SP 0x60 a → IsRw (V b).m a)
    (hc : ∀ b, Code (V b).m) (hx : (V false).x = (V true).x)
    (h0 : ∀ b, (V b).r 0#5 = K0) (h1 : ∀ b, (V b).r 1#5 = D) (h30 : ∀ b, (V b).r 30#5 = ret)
    (htp : ∀ b, (E b).tpidrEl0 = tp)
    (hTA : OffStk SP (tsdPtrAddr tp) 8) (hTAk : OffKeys (tsdPtrAddr tp) 8)
    (hTAK0 : K0.toNat + 4 ≤ (tsdPtrAddr tp).toNat ∨ (tsdPtrAddr tp).toNat + 8 ≤ K0.toNat)
    (hrTA : ∀ b, RwN (V b).m (tsdPtrAddr tp) 8) (htv : ∀ b, (V b).m.read64 (tsdPtrAddr tp) = tv)
    (hK0 : OffStk SP K0 4) (hK0k : OffKeys K0 4) (hLst : OffStk SP keyLockAddr 12)
    (hNst : OffStk SP nextKeyAddr 4) (hkst : OffStk SP keysAddr 1024)
    (hrK0 : ∀ b, RwN (V b).m K0 4) (hrL : ∀ b, RwN (V b).m keyLockAddr 12)
    (hrN : ∀ b, RwN (V b).m nextKeyAddr 4) (hrk : ∀ b, RwN (V b).m keysAddr 1024)
    (hL0 : ∀ b, (V b).m.read32 keyLockAddr = 0#32)
    (hL4 : ∀ b, (V b).m.read32 (keyLockAddr + 4#64) = 0#32)
    (hN : ∀ b, (V b).m.read32 nextKeyAddr = BitVec.ofNat 32 nk)
    (hks : ∀ b j, j < 128 → ((V b).m.read64 (keysAddr + BitVec.ofNat 64 (8 * j))).toNat = Ks.getD j 0)
    (K : KOut k s₀ Q E SP ret (fun b => (V b).r)
      (fun b => kcMem (V b).m (tsdPtrAddr tp) K0 D (ffrom Ks nk 0))
      (if (ffrom Ks nk 0).isSome then 0#64 else 11#64)) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100dc5c#64) Q := by
  unfold KOut at K
  intro hS
  have hS' : ∀ b, SP.toNat ≤ (s₀ b).sp.toNat := fun b => by
    have := hS b; rw [show (mk (E b) (V b) 0x100dc5c#64).sp = SP from hsp b] at this; exact this
  refine (?_ : Reach k s₀ _ Q) hS
  obtain ⟨S1, hS1⟩ : ∃ S1 : BitVec 64, S1 = SP + 0xffffffffffffffd0#64 := ⟨_, rfl⟩
  have ok : SPok SP S1 := ⟨hal, hge, hS1⟩
  have t := ok.t
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have tL4 : (keyLockAddr + 4#64).toNat = 0x10119e4 := rfl
  have tk : keysAddr.toNat = 0x1011a18 := rfl
  have fr : ∀ b (a : BitVec 64) (n : Nat), S1.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat →
      RwN (V b).m a n := fun b a n h1 h2 => rwN_below (hstk b) (by omega) h2
  have t8 : (S1 + 8#64).toNat = S1.toNat + 8 := toNat_add_of S1 8 (by omega)
  have t10 : (S1 + 0x10#64).toNat = S1.toNat + 0x10 := toNat_add_of S1 0x10 (by omega)
  have t18 : (S1 + 0x10#64 + 8#64).toNat = S1.toNat + 0x18 := by
    rw [toNat_add_of _ 8 (by omega), t10]
  have t20 : (S1 + 0x20#64).toNat = S1.toNat + 0x20 := toNat_add_of S1 0x20 (by omega)
  have a1 : (S1 &&& 0b1111#64) = 0#64 := al16' S1 (by omega)
  have f0 := fun b => Fr.init ok (V b).m (V b).r (hc b) (hstk b)
  -- stp x29, x30, [sp, #-0x30]!
  refine kstpPre hR 0x100dc5c#64 0x100dc60#64 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffd0#64 SP
    (fun b => (V b).r 29#5) (fun b => (V b).r 30#5) hra hc rfl hsp (al16' _ hal)
    (fun b => by rw [← hS1]; exact fr b _ 8 (by omega) (by omega))
    (fun b => by rw [← hS1]; exact fr b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 29#5 rfl]) (fun b => by rw [r64 _ _ _ 30#5 rfl]) ?_
    (fun b h => by rw [← hS1]; omega)
  rw [← hS1]
  have rw1 : ∀ b a n, S1.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat →
      RwN (((V b).m.write64 S1 ((V b).r 29#5)).write64 (S1 + 8#64) ((V b).r 30#5)) a n :=
    fun b a n h1 h2 => rwN_write64 _ _ (rwN_write64 _ _ (fr b a n h1 h2))
  have c1 : ∀ b, Code (((V b).m.write64 S1 ((V b).r 29#5)).write64 (S1 + 8#64) ((V b).r 30#5)) :=
    fun b => code_write64 _ (code_write64 _ (hc b) (fr b _ 8 (by omega) (by omega)))
      (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))
  -- mrs x2, tpidr_el0; mov x29, sp
  refine kmrs hR 0x100dc60#64 0x100dc64#64 2#5 tp hra c1 rfl rfl htp ?_
  refine kpure hR _ 0x100dc64#64 0x100dc68#64 _ hra c1 rfl
    (fun b => ex_addsp _ _ _ _ 29#5 rfl (by decide) 0#12 S1 (by simp)) ?_
  -- stp x19, x20, [sp, #0x10]
  refine kstp hR 0x100dc68#64 0x100dc6c#64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)
    (S1 + 0x10#64) (fun b => (V b).r 19#5) (fun b => (V b).r 20#5) hra c1 rfl
    (fun b => al_sp _ _ _ _ rfl a1) (fun b => ea_sp _ _ _ _)
    (fun b => rw1 b _ 8 (by omega) (by omega)) (fun b => rw1 b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 19#5 rfl]; simp) (fun b => by rw [r64 _ _ _ 20#5 rfl]; simp) ?_
  simp only [setR_m, setS_m, setM_m]
  have c2 : ∀ b, Code (((((V b).m.write64 S1 ((V b).r 29#5)).write64 (S1 + 8#64) ((V b).r 30#5)).write64
      (S1 + 0x10#64) ((V b).r 19#5)).write64 (S1 + 0x10#64 + 8#64) ((V b).r 20#5)) :=
    fun b => code_write64 _ (code_write64 _ (c1 b) (rw1 b _ 8 (by omega) (by omega)))
      (rwN_write64 _ _ (rw1 b _ 8 (by omega) (by omega)))
  -- mov x20, x0; mov x19, x1
  refine kpure hR _ 0x100dc6c#64 0x100dc70#64 _ hra c2 rfl
    (fun b => ex_mov64 _ _ _ _ 20#5 0#5 rfl (by decide) rfl) ?_
  refine kpure hR _ 0x100dc70#64 0x100dc74#64 _ hra c2 rfl
    (fun b => ex_mov64 _ _ _ _ 19#5 1#5 rfl (by decide) rfl) ?_
  -- str x21, [sp, #0x20]
  refine kstr hR 0x100dc74#64 0x100dc78#64 .X64 (.gpr 21#5) (.Offset .sp 0x20#64) (S1 + 0x20#64)
    (fun b => (V b).r 21#5) hra c2 rfl (fun b => al_sp _ _ _ _ rfl a1)
    (fun b => ea_sp _ _ _ _) (fun b => rwN_write64 _ _ (rwN_write64 _ _ (rw1 b _ 8 (by omega) (by omega))))
    (fun b => by rw [r64 _ _ _ 21#5 rfl]; simp) ?_
  simp only [setR_m, setM_m, ws64]
  -- ldr x3, [x2, #-0x58]
  refine kldr hR 0x100dc78#64 0x100dc7c#64 .W64 .X64 3#5 (.UnscaledOffset (.gpr 2#5) 0xffffffffffffffa8#64)
    (tsdPtrAddr tp) (fun _ => tv) hra (fun b => (f0 b).code) rfl rfl (fun b => al_gpr _ _ _ _ ⟨2#5, rfl⟩)
    (fun b => by rw [ea_uoff _ _ _ _ _ rfl]; simp [tsd_ea])
    (fun b => canRead_rw ((f0 b).wr.rwN (hrTA b)))
    (fun b => by rw [ldv64]; exact (wr_r64 (f0 b).wr hTA ok.ge).trans (htv b)) ?_
  have hi : ∀ (i : BitVec 5), 21 < i.toNat → i ≠ 29#5 → i ≠ 30#5 →
      ¬ i = 0#5 ∧ ¬ i = 2#5 ∧ ¬ i = 3#5 ∧ ¬ i = 19#5 ∧ ¬ i = 20#5 ∧ ¬ i = 29#5 := by
    intro i i1 i2 _
    refine ⟨?_, ?_, ?_, ?_, ?_, i2⟩ <;> (rintro rfl; simp at i1)
  have tTA := hTA.1
  have aTA : ∀ (a : BitVec 64) (n : Nat), a.toNat + n ≤ 2 ^ 64 → 0x10119e0 ≤ a.toNat →
      a.toNat + n ≤ 0x1011e1c → Apart a n (tsdPtrAddr tp) 8 := fun a n h1 h2 h3 =>
    apart_toNat h1 tTA (by rcases hTAk with h | h <;> omega)
  have tkj : ∀ j, j < 128 → (keysAddr + BitVec.ofNat 64 (8 * j)).toNat = 0x1011a18 + 8 * j := fun j hj => by
    rw [toNat_add_of _ _ (by rw [tk]; omega), tk]
  by_cases htz : tv = 0#64
  · refine kcbz hR 0x100dc7c#64 0x100dcdc#64 .W64 false 3#5 0x60#64 (fun _ => tv) true hra
      (fun b => (f0 b).code) rfl (fun b => by rw [rW64 _ _ _ 3#5 rfl]; simp) (fun b => by simp [htz]) ?_
    refine knop hR 0x100dcdc#64 0x100dce0#64 hra (fun b => (f0 b).code) rfl ?_
    refine kpure hR _ 0x100dce0#64 0x100dce4#64 _ hra (fun b => (f0 b).code) rfl
      (fun b => ex_adr _ _ _ _ 0#5 rfl (by decide) false _ muslTsdAddr (by decide)) ?_
    refine kstr hR 0x100dce4#64 0x100dce8#64 .X64 (.gpr 0#5) (.UnscaledOffset (.gpr 2#5) 0xffffffffffffffa8#64)
      (tsdPtrAddr tp) (fun _ => muslTsdAddr) hra (fun b => (f0 b).code) rfl
      (fun b => al_gpr _ _ _ _ ⟨2#5, rfl⟩) (fun b => by rw [ea_uoff _ _ _ _ _ rfl]; simp [tsd_ea])
      (fun b => (f0 b).wr.rwN (hrTA b)) (fun b => by rw [r64 _ _ _ 0#5 rfl]; simp) ?_
    simp only [setR_m, setM_m, ws64]
    have f1 := fun b => (f0 b).w64 ok (tsdPtrAddr tp) muslTsdAddr hTA (hrTA b)
    refine kb hR 0x100dce8#64 0x100dc80#64 0xffffffffffffff98#64 hra (fun b => (f1 b).code) rfl ?_
    refine kcMid hR K0 D Ks nk hnk hra ok hS' (fun b => by simp) f1
      (fun b i i1 i2 i3 => by
        obtain ⟨a0, a2, a3, a19, a20, a29⟩ := hi i i1 i2 i3
        simp [a0, a2, a3, a19, a20, a29])
      h30 (by simpa using hx) (fun b => by simp [h1 b]) (fun b => by simp [h0 b])
      hK0 hK0k hLst hNst hkst (fun b => rwN_write64 _ _ (hrK0 b)) (fun b => rwN_write64 _ _ (hrL b))
      (fun b => rwN_write64 _ _ (hrN b)) (fun b => rwN_write64 _ _ (hrk b))
      (fun b => by rw [read32_write64_apart _ _ _ _ (aTA _ _ (by rw [tL]; omega) (by rw [tL]; omega)
        (by rw [tL]; omega)), hL0 b])
      (fun b => by rw [read32_write64_apart _ _ _ _ (aTA _ _ (by rw [tL4]; omega) (by rw [tL4]; omega)
        (by rw [tL4]; omega)), hL4 b])
      (fun b => by rw [read32_write64_apart _ _ _ _ (aTA _ _ (by rw [tN]; omega) (by rw [tN]; omega)
        (by rw [tN]; omega)), hN b])
      (fun b j hj => by rw [read64_write64_apart _ _ _ _ (aTA _ _ (by rw [tkj j hj]; omega)
        (by rw [tkj j hj]; omega) (by rw [tkj j hj]; omega)), hks b j hj])
      (fun j hfj => ?_) (fun hfn => ?_)
    · intro W ka kb kc kd ke f
      refine K W ka kb (fun b => ?_) kd ke (fun b => by rw [f b, hfj]; rfl)
      have := kc b
      simp only [hfj, kcMem, htv b, htz, if_true]
      exact this
    · intro W ka kb kc kd ke f
      refine K W ka kb (fun b => ?_) kd ke (fun b => by rw [f b, hfn]; rfl)
      have := kc b
      simp only [hfn, kcMem, htv b, htz, if_true]
      exact this
  · refine kcbz hR 0x100dc7c#64 0x100dc80#64 .W64 false 3#5 0x60#64 (fun _ => tv) false hra
      (fun b => (f0 b).code) rfl (fun b => by rw [rW64 _ _ _ 3#5 rfl]; simp) (fun b => by simp [htz]) ?_
    refine kcMid hR K0 D Ks nk hnk hra ok hS' (fun b => by simp) f0
      (fun b i i1 i2 i3 => by
        obtain ⟨a0, a2, a3, a19, a20, a29⟩ := hi i i1 i2 i3
        simp [a2, a3, a19, a20, a29])
      h30 (by simpa using hx) (fun b => by simp [h1 b]) (fun b => by simp [h0 b])
      hK0 hK0k hLst hNst hkst hrK0 hrL hrN hrk hL0 hL4 hN hks (fun j hfj => ?_) (fun hfn => ?_)
    · intro W ka kb kc kd ke f
      refine K W ka kb (fun b => ?_) kd ke (fun b => by rw [f b, hfj]; rfl)
      have := kc b
      simp only [hfj, kcMem, htv b, htz, if_false]
      exact this
    · intro W ka kb kc kd ke f
      refine K W ka kb (fun b => ?_) kd ke (fun b => by rw [f b, hfn]; rfl)
      have := kc b
      simp only [hfn, kcMem, htv b, htz, if_false]
      exact this

end Q790

end
end

section
section
/-!
# q790: what `pthread_key_create`'s memory effect `kcMem` reads back as (`KeyEffect`)
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

theorem off_toNat {x a : BitVec 64} {n : Nat} (ha : a.toNat + n ≤ 2 ^ 64)
    (h : x.toNat < a.toNat ∨ a.toNat + n ≤ x.toNat) : Off x a n := by
  unfold Off
  rw [BitVec.toNat_sub]
  have := x.isLt; have := a.isLt
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - a.toNat + x.toNat = (x.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem inR_add {x : BitVec 64} {n i : Nat} (h : x.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    InRange x n (x + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [toNat_add_of x i (by omega)]
  omega

theorem lock_w0 (m : Memory) (i : Nat) (hi : i < 4) :
    (m.write32 keyLockAddr 0#32).read8 (keyLockAddr + BitVec.ofNat 64 i) = 0#8 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [Mem.write32, read8_write8, keyLockAddr]

/-- The tsd word after the optional store. -/
def tsdM (m : Memory) (TA : BitVec 64) : Memory :=
  if m.read64 TA = 0#64 then m.write64 TA muslTsdAddr else m

section
variable (m : Memory) (TA : BitVec 64) (hTA : TA.toNat + 8 ≤ 2 ^ 64)
include hTA

theorem tsdM_r32 (x : BitVec 64) (hx : x.toNat + 4 ≤ 2 ^ 64)
    (h : x.toNat + 4 ≤ TA.toNat ∨ TA.toNat + 8 ≤ x.toNat) : (tsdM m TA).read32 x = m.read32 x := by
  unfold tsdM; split
  · exact read32_write64_apart _ _ _ _ (apart_toNat hx hTA h)
  · rfl

theorem tsdM_r64 (x : BitVec 64) (hx : x.toNat + 8 ≤ 2 ^ 64)
    (h : x.toNat + 8 ≤ TA.toNat ∨ TA.toNat + 8 ≤ x.toNat) : (tsdM m TA).read64 x = m.read64 x := by
  unfold tsdM; split
  · exact read64_write64_apart _ _ _ _ (apart_toNat hx hTA h)
  · rfl

theorem tsdM_r8 (x : BitVec 64) (h : x.toNat < TA.toNat ∨ TA.toNat + 8 ≤ x.toNat) :
    (tsdM m TA).read8 x = m.read8 x := by
  unfold tsdM; split
  · exact read8_write64_off _ _ _ _ (off_toNat hTA h)
  · rfl

theorem tsdM_TA : (tsdM m TA).read64 TA = if m.read64 TA = 0#64 then muslTsdAddr else m.read64 TA := by
  unfold tsdM; split
  · exact read64_write64_same _ _ _
  · rfl

end

theorem kcMem_eq (m : Memory) (TA K0 D : BitVec 64) (r : Option Nat) :
    kcMem m TA K0 D r = match r with
      | some j => kcFoundMem ((tsdM m TA).write32 keyLockAddr 0x7fffffff#32) K0
          (if D = 0#64 then nodtorAddr else D) j
      | none => ((tsdM m TA).write32 keyLockAddr 0x7fffffff#32).write32 keyLockAddr 0#32 := by
  cases r <;> rfl

/-- The key cell `K0` and the tsd word `TA`: no wrap, off the key machinery, apart. -/
structure KGeo (TA K0 : BitVec 64) : Prop where
  ta : TA.toNat + 8 ≤ 2 ^ 64
  k0 : K0.toNat + 4 ≤ 2 ^ 64
  tak : OffKeys TA 8
  k0k : OffKeys K0 4
  tak0 : K0.toNat + 4 ≤ TA.toNat ∨ TA.toNat + 8 ≤ K0.toNat

theorem tkj (j : Nat) (hj : j < 128) : (keysAddr + BitVec.ofNat 64 (8 * j)).toNat = 0x1011a18 + 8 * j := by
  rw [toNat_add_of _ _ (by show 0x1011a18 + 8 * j < 2 ^ 64; omega)]; rfl

section
variable {TA K0 : BitVec 64} (g : KGeo TA K0) (m : Memory) (D : BitVec 64)
include g

theorem kc_tsd (r : Option Nat) (hr : ∀ j, r = some j → j < 128) :
    (kcMem m TA K0 D r).read64 TA = if m.read64 TA = 0#64 then muslTsdAddr else m.read64 TA := by
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have ta := g.ta; have tak := g.tak; unfold OffKeys at tak
  rw [kcMem_eq]
  cases r with
  | none =>
    simp only
    rw [read64_write32_apart _ _ _ _ (apart_toNat ta (by rw [tL]; omega) (by rw [tL]; omega)),
      read64_write32_apart _ _ _ _ (apart_toNat ta (by rw [tL]; omega) (by rw [tL]; omega)),
      tsdM_TA _ _ ta]
  | some j =>
    have hj := hr j rfl
    simp only [kcFoundMem]
    have k0 := g.k0; have tak0 := g.tak0
    rw [read64_write32_apart _ _ _ _ (apart_toNat ta (by rw [tL]; omega) (by rw [tL]; omega)),
      read64_write64_apart _ _ _ _ (apart_toNat ta (by rw [tkj j hj]; omega) (by rw [tkj j hj]; omega)),
      read64_write32_apart _ _ _ _ (apart_toNat ta (by rw [tN]; omega) (by rw [tN]; omega)),
      read64_write32_apart _ _ _ _ (apart_toNat ta k0 (by omega)),
      read64_write32_apart _ _ _ _ (apart_toNat ta (by rw [tL]; omega) (by rw [tL]; omega)),
      tsdM_TA _ _ ta]

theorem kc_lock (r : Option Nat) (hr : ∀ j, r = some j → j < 128)
    (hz : ∀ i < 56, m.read8 (keyLockAddr + BitVec.ofNat 64 i) = 0#8) :
    ∀ i < 56, (kcMem m TA K0 D r).read8 (keyLockAddr + BitVec.ofNat 64 i) = 0#8 := by
  intro i hi
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have ti : (keyLockAddr + BitVec.ofNat 64 i).toNat = 0x10119e0 + i := by
    rw [toNat_add_of _ _ (by rw [tL]; omega), tL]
  have ta := g.ta; have tak := g.tak; unfold OffKeys at tak
  have k0 := g.k0; have k0k := g.k0k; unfold OffKeys at k0k
  by_cases h4 : i < 4
  · rw [kcMem_eq]; cases r with
    | none => exact lock_w0 _ i h4
    | some j => exact lock_w0 _ i h4
  have base : (tsdM m TA).read8 (keyLockAddr + BitVec.ofNat 64 i) = 0#8 := by
    rw [tsdM_r8 _ _ ta _ (by rw [ti]; omega), hz i hi]
  have offL : Off (keyLockAddr + BitVec.ofNat 64 i) keyLockAddr 4 :=
    off_toNat (by rw [tL]; omega) (by rw [ti, tL]; omega)
  rw [kcMem_eq]
  cases r with
  | none =>
    simp only
    rw [read8_write32_off _ _ _ _ offL, read8_write32_off _ _ _ _ offL, base]
  | some j =>
    have hj := hr j rfl
    simp only [kcFoundMem]
    rw [read8_write32_off _ _ _ _ offL,
      read8_write64_off _ _ _ _ (off_toNat (by rw [tkj j hj]; omega) (by rw [ti, tkj j hj]; omega)),
      read8_write32_off _ _ _ _ (off_toNat (by rw [tN]; omega) (by rw [ti, tN]; omega)),
      read8_write32_off _ _ _ _ (off_toNat k0 (by rw [ti]; omega)),
      read8_write32_off _ _ _ _ offL, base]

theorem kc_found (j : Nat) (hj : j < 128) :
    (kcMem m TA K0 D (some j)).read32 K0 = BitVec.ofNat 32 j ∧
    (kcMem m TA K0 D (some j)).read32 nextKeyAddr = BitVec.ofNat 32 j ∧
    ∀ i < 128, (kcMem m TA K0 D (some j)).read64 (keysAddr + BitVec.ofNat 64 (8 * i)) =
      if i = j then (if D = 0#64 then nodtorAddr else D) else m.read64 (keysAddr + BitVec.ofNat 64 (8 * i)) := by
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have ta := g.ta; have tak := g.tak; unfold OffKeys at tak
  have k0 := g.k0; have k0k := g.k0k; unfold OffKeys at k0k
  rw [kcMem_eq]; simp only [kcFoundMem]
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [read32_write32_apart _ _ _ _ (apart_toNat k0 (by rw [tL]; omega) (by rw [tL]; omega)),
      read32_write64_apart _ _ _ _ (apart_toNat k0 (by rw [tkj j hj]; omega) (by rw [tkj j hj]; omega)),
      read32_write32_apart _ _ _ _ (apart_toNat k0 (by rw [tN]; omega) (by rw [tN]; omega)),
      read32_write32_same]
  · rw [read32_write32_apart _ _ _ _ (apart_toNat (by rw [tN]; omega) (by rw [tL]; omega) (by rw [tL, tN]; omega)),
      read32_write64_apart _ _ _ _ (apart_toNat (by rw [tN]; omega) (by rw [tkj j hj]; omega)
        (by rw [tkj j hj, tN]; omega)),
      read32_write32_same]
  · rw [read64_write32_apart _ _ _ _ (apart_toNat (by rw [tkj i hi]; omega) (by rw [tL]; omega)
        (by rw [tL, tkj i hi]; omega))]
    by_cases e : i = j
    · subst e; rw [read64_write64_same, if_pos rfl]
    · rw [read64_write64_apart _ _ _ _ (apart_toNat (by rw [tkj i hi]; omega) (by rw [tkj j hj]; omega)
          (by rw [tkj i hi, tkj j hj]; omega)),
        read64_write32_apart _ _ _ _ (apart_toNat (by rw [tkj i hi]; omega) (by rw [tN]; omega)
          (by rw [tkj i hi, tN]; omega)),
        read64_write32_apart _ _ _ _ (apart_toNat (by rw [tkj i hi]; omega) k0
          (by rw [tkj i hi]; omega)),
        read64_write32_apart _ _ _ _ (apart_toNat (by rw [tkj i hi]; omega) (by rw [tL]; omega)
          (by rw [tL, tkj i hi]; omega)),
        tsdM_r64 _ _ ta _ (by rw [tkj i hi]; omega) (by rw [tkj i hi]; omega), if_neg e]

theorem kc_none :
    (kcMem m TA K0 D none).read32 nextKeyAddr = m.read32 nextKeyAddr ∧
    ∀ i < 128, (kcMem m TA K0 D none).read64 (keysAddr + BitVec.ofNat 64 (8 * i)) =
      m.read64 (keysAddr + BitVec.ofNat 64 (8 * i)) := by
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have ta := g.ta; have tak := g.tak; unfold OffKeys at tak
  rw [kcMem_eq]; simp only
  refine ⟨?_, fun i hi => ?_⟩
  · rw [read32_write32_apart _ _ _ _ (apart_toNat (by rw [tN]; omega) (by rw [tL]; omega) (by rw [tL, tN]; omega)),
      read32_write32_apart _ _ _ _ (apart_toNat (by rw [tN]; omega) (by rw [tL]; omega) (by rw [tL, tN]; omega)),
      tsdM_r32 _ _ ta _ (by rw [tN]; omega) (by rw [tN]; omega)]
  · rw [read64_write32_apart _ _ _ _ (apart_toNat (by rw [tkj i hi]; omega) (by rw [tL]; omega)
        (by rw [tL, tkj i hi]; omega)),
      read64_write32_apart _ _ _ _ (apart_toNat (by rw [tkj i hi]; omega) (by rw [tL]; omega)
        (by rw [tL, tkj i hi]; omega)),
      tsdM_r64 _ _ ta _ (by rw [tkj i hi]; omega) (by rw [tkj i hi]; omega)]

end

theorem inR_of {x a : BitVec 64} {n : Nat} (h1 : x.toNat ≤ a.toNat) (h2 : a.toNat < x.toNat + n) :
    InRange x n a := ⟨h1, h2⟩

theorem ffk_lt {K : List Nat} {nk j : Nat} (h : firstFreeKey K nk = some j) : j < 128 :=
  ffrom_lt K nk 0 j (by rw [ffrom_zero]; exact h)

theorem keysOf_length (m : Memory) : (keysOf m).length = 128 := by simp [keysOf]

theorem keysOf_get (m : Memory) (i : Nat) (h : i < (keysOf m).length) :
    (keysOf m)[i] = (m.read64 (keysAddr + BitVec.ofNat 64 (8 * i))).toNat := by
  simp [keysOf, readLe_8]

/-- `KeyEffect` from the memory `kcMem` on the key machinery, the tsd word and the key cell. -/
theorem keyEffect_of {TA K0 D : BitVec 64} (g : KGeo TA K0) {s₀ s : State}
    (htp : tsdPtrAddr s.tpidrEl0 = TA)
    (hz : ∀ i < 56, s₀.mem.read8 (keyLockAddr + BitVec.ofNat 64 i) = 0#8)
    (htv : readLe s₀.mem TA 8 = 0 ∨ readLe s₀.mem TA 8 = muslTsdAddr.toNat)
    (hag : ∀ a, (KeyBytes a ∨ InRange TA 8 a ∨ InRange K0 4 a) → s.mem.read8 a =
      (kcMem s₀.mem TA K0 D (firstFreeKey (keysOf s₀.mem) (readLe s₀.mem nextKeyAddr 4))).read8 a) :
    KeyEffect K0 D s₀ s := by
  have hr : ∀ j, firstFreeKey (keysOf s₀.mem) (readLe s₀.mem nextKeyAddr 4) = some j → j < 128 :=
    fun j h => ffk_lt h
  unfold KeyEffect
  simp only []
  generalize firstFreeKey (keysOf s₀.mem) (readLe s₀.mem nextKeyAddr 4) = r at hag hr ⊢
  have ta := g.ta; have k0 := g.k0
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have tk : keysAddr.toNat = 0x1011a18 := rfl
  have kN : ∀ i, i < 4 → KeyBytes (nextKeyAddr + BitVec.ofNat 64 i) ∨
      InRange TA 8 (nextKeyAddr + BitVec.ofNat 64 i) ∨ InRange K0 4 (nextKeyAddr + BitVec.ofNat 64 i) :=
    fun i hi => Or.inl (Or.inr (Or.inl (inR_add (by rw [tN]; omega) hi)))
  have kk : ∀ j, j < 128 → ∀ i, i < 8 → KeyBytes (keysAddr + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) ∨
      InRange TA 8 (keysAddr + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) ∨
      InRange K0 4 (keysAddr + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
    intro j hj i hi
    refine Or.inl (Or.inl (inR_of ?_ ?_)) <;> rw [toNat_add_of _ _ (by rw [tkj j hj]; omega), tkj j hj, tk] <;>
      omega
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · rw [htp, readLe_8, read64_congr hag TA (fun i hi => Or.inr (Or.inl (inR_add ta hi))),
      kc_tsd g _ _ r hr]
    rw [readLe_8] at htv
    split
    · rfl
    · rename_i h0
      rcases htv with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) h0
      · exact h
  · rw [hag _ (Or.inl (Or.inr (Or.inr (inR_add (by rw [tL]; omega) hi))))]
    exact kc_lock g _ _ r hr hz i hi
  · cases r with
    | some j =>
      have hj := hr j rfl
      obtain ⟨f1, f2, f3⟩ := kc_found g s₀.mem D j hj
      refine ⟨?_, ?_, ?_⟩
      · rw [readLe_4, read32_congr hag K0 (fun i hi => Or.inr (Or.inr (inR_add k0 hi))), f1]
        simp; omega
      · rw [readLe_4, read32_congr hag nextKeyAddr kN, f2]
        simp; omega
      · apply List.ext_getElem (by simp [keysOf_length])
        intro i h1 h2
        have hi : i < 128 := by rw [keysOf_length] at h1; exact h1
        rw [List.getElem_set, keysOf_get, keysOf_get, read64_congr hag _ (kk i hi), f3 i hi]
        by_cases e : i = j
        · subst e; simp
        · simp [e, Ne.symm e]
    | none =>
      obtain ⟨f1, f2⟩ := kc_none g s₀.mem D
      refine ⟨?_, ?_⟩
      · rw [readLe_4, readLe_4, read32_congr hag nextKeyAddr kN, f1]
      · apply List.ext_getElem (by simp [keysOf_length])
        intro i h1 h2
        have hi : i < 128 := by rw [keysOf_length] at h1; exact h1
        rw [keysOf_get, keysOf_get, read64_congr hag _ (kk i hi), f2 i hi]

theorem r8_w32 {m1 m2 : Memory} {a : BitVec 64} (h : m1.read8 a = m2.read8 a) (x : BitVec 64)
    (v : BitVec 32) : (m1.write32 x v).read8 a = (m2.write32 x v).read8 a := by
  unfold Mem.write32
  simp only [read8_write8]
  repeat' split
  all_goals first | rfl | exact h

theorem r8_w64 {m1 m2 : Memory} {a : BitVec 64} (h : m1.read8 a = m2.read8 a) (x : BitVec 64)
    (v : BitVec 64) : (m1.write64 x v).read8 a = (m2.write64 x v).read8 a := by
  unfold Mem.write64
  simp only [read8_write8]
  repeat' split
  all_goals first | rfl | exact h

/-- Two memories that agree at `a` and in the tsd word agree at `a` after `kcMem`. -/
theorem kcMem_r8 {m1 m2 : Memory} {a : BitVec 64} (TA K0 D : BitVec 64) (r : Option Nat)
    (h : m1.read8 a = m2.read8 a) (ht : m1.read64 TA = m2.read64 TA) :
    (kcMem m1 TA K0 D r).read8 a = (kcMem m2 TA K0 D r).read8 a := by
  have h0 : (tsdM m1 TA).read8 a = (tsdM m2 TA).read8 a := by
    unfold tsdM; rw [ht]; split
    · exact r8_w64 h _ _
    · exact h
  rw [kcMem_eq, kcMem_eq]
  cases r with
  | none => exact r8_w32 (r8_w32 h0 _ _) _ _
  | some j =>
    simp only [kcFoundMem]
    exact r8_w32 (r8_w64 (r8_w32 (r8_w32 (r8_w32 h0 _ _) _ _) _ _) _ _) _ _

theorem rwN_tsdM {m : Memory} {x : BitVec 64} {n : Nat} (TA : BitVec 64) (h : RwN m x n) :
    RwN (tsdM m TA) x n := by
  unfold tsdM; split
  · exact rwN_write64 _ _ h
  · exact h

/-- `kcMem` writes only the tsd word, `key_lock`, the key cell, `next_key` and one `keys` entry. -/
theorem wrote_kcMem {A : BitVec 64 → Prop} (m : Memory) (TA K0 D : BitVec 64) (r : Option Nat)
    (hr : ∀ j, r = some j → j < 128)
    (aT : InSet A TA 8) (aL : InSet A keyLockAddr 4) (aK : InSet A K0 4) (aN : InSet A nextKeyAddr 4)
    (ak : ∀ j, j < 128 → InSet A (keysAddr + BitVec.ofNat 64 (8 * j)) 8)
    (rT : RwN m TA 8) (rL : RwN m keyLockAddr 4) (rK : RwN m K0 4) (rN : RwN m nextKeyAddr 4)
    (rk : RwN m keysAddr 1024) : Wrote A m (kcMem m TA K0 D r) := by
  have w0 : Wrote A m (tsdM m TA) := by
    unfold tsdM; split
    · exact Wrote.w64 _ aT rT
    · exact Wrote.refl _ _
  have w1 := w0.trans (Wrote.w32 0x7fffffff#32 aL (rwN_tsdM TA rL))
  rw [kcMem_eq]
  cases r with
  | none =>
    exact w1.trans (Wrote.w32 0#32 aL (rwN_write32 _ _ (rwN_tsdM TA rL)))
  | some j =>
    have hj := hr j rfl
    simp only [kcFoundMem]
    have w2 := w1.trans (Wrote.w32 (BitVec.ofNat 32 j) aK (rwN_write32 _ _ (rwN_tsdM TA rK)))
    have w3 := w2.trans (Wrote.w32 (BitVec.ofNat 32 j) aN
      (rwN_write32 _ _ (rwN_write32 _ _ (rwN_tsdM TA rN))))
    have w4 := w3.trans (Wrote.w64 (if D = 0#64 then nodtorAddr else D) (ak j hj)
      (rwN_write32 _ _ (rwN_write32 _ _ (rwN_write32 _ _ (rwN_tsdM TA (rwN_sub rk (8 * j) 8 (by omega)))))))
    exact w4.trans (Wrote.w32 0#32 aL (rwN_write64 _ _ (rwN_write32 _ _ (rwN_write32 _ _
      (rwN_write32 _ _ (rwN_tsdM TA rL))))))

/-! ## From the contracts' preconditions -/

/-- Two ranges with no common byte are apart. -/
theorem inter_of {x y : BitVec 64} {n k : Nat} (hx : x.toNat + n ≤ 2 ^ 64) (hn : 0 < n) (hk : 0 < k)
    (hy : y.toNat + k ≤ 2 ^ 64) (h : ∀ a, InRange x n a → ¬ InRange y k a) :
    x.toNat + n ≤ y.toNat ∨ y.toNat + k ≤ x.toNat := by
  by_cases h1 : x.toNat + n ≤ y.toNat
  · exact Or.inl h1
  by_cases h2 : y.toNat + k ≤ x.toNat
  · exact Or.inr h2
  exfalso
  have := x.isLt; have := y.isLt
  let t := max x.toNat y.toNat
  have ht : (BitVec.ofNat 64 t).toNat = t := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine h (BitVec.ofNat 64 t) ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> rw [ht] <;> omega

theorem offStk_of {lo SP x : BitVec 64} {n : Nat} (hn : x.toNat + n ≤ 2 ^ 64) (hn0 : 0 < n)
    (hlo : lo.toNat + 0x60 ≤ SP.toNat) (h : ∀ a, InRange x n a → ¬ stackBelow lo SP a) :
    OffStk SP x n := by
  have e : (BitVec.ofNat 64 (SP.toNat - 0x60)).toNat = SP.toNat - 0x60 := by
    rw [BitVec.toNat_ofNat]; have := SP.isLt; exact Nat.mod_eq_of_lt (by omega)
  have := inter_of (y := BitVec.ofNat 64 (SP.toNat - 0x60)) (k := 0x60) hn hn0 (by decide)
    (by rw [e]; have := SP.isLt; omega) (fun a ha hb => h a ha (by
      obtain ⟨b1, b2⟩ := hb; rw [e] at b1 b2; exact ⟨by omega, by omega⟩))
  rw [e] at this
  exact ⟨hn, by omega⟩

theorem offKeys_of {x : BitVec 64} {n : Nat} (hn : x.toNat + n ≤ 2 ^ 64) (hn0 : 0 < n)
    (h : ∀ a, InRange x n a → ¬ KeyBytes a) : OffKeys x n := by
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have := inter_of (y := keyLockAddr) (k := 0x43c) hn hn0 (by decide) (by rw [tL]; omega)
    (fun a ha hb => h a ha (by
      obtain ⟨b1, b2⟩ := hb
      rw [tL] at b1 b2
      unfold KeyBytes
      by_cases c1 : a.toNat < 0x1011a18
      · exact Or.inr (Or.inr ⟨by rw [tL]; omega, by rw [tL]; omega⟩)
      by_cases c2 : a.toNat < 0x1011e18
      · exact Or.inl ⟨by show 0x1011a18 ≤ _; omega, by show _ < 0x1011a18 + 1024; omega⟩
      · exact Or.inr (Or.inl ⟨by show 0x1011e18 ≤ _; omega, by show _ < 0x1011e18 + 4; omega⟩)))
  rw [tL] at this
  unfold OffKeys; omega

theorem read32_zero_of {m : Memory} {a : BitVec 64} (h : ∀ i < 4, m.read8 (a + BitVec.ofNat 64 i) = 0#8) :
    m.read32 a = 0#32 := by
  unfold Mem.read32
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [] at h0 h1 h2 h3 ⊢
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, h0, h1, h2, h3]
  rfl

theorem lock_r32 {m : Memory} (hz : ∀ i < 56, m.read8 (keyLockAddr + BitVec.ofNat 64 i) = 0#8) :
    m.read32 keyLockAddr = 0#32 ∧ m.read32 (keyLockAddr + 4#64) = 0#32 := by
  refine ⟨read32_zero_of fun i hi => hz i (by omega), read32_zero_of fun i hi => ?_⟩
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (4 + i) by
    rw [BitVec.ofNat_add]]
  exact hz (4 + i) (by omega)

theorem keysOf_congr {m1 m2 : Memory} (h : ∀ a, InRange keysAddr 1024 a → m1.read8 a = m2.read8 a) :
    keysOf m1 = keysOf m2 := by
  apply List.ext_getElem (by simp [keysOf_length])
  intro i h1 h2
  have hi : i < 128 := by rw [keysOf_length] at h1; exact h1
  have tk : keysAddr.toNat = 0x1011a18 := rfl
  rw [keysOf_get, keysOf_get, read64_congr (P := InRange keysAddr 1024) h _ fun t ht => ?_]
  refine inR_of ?_ ?_ <;> rw [toNat_add_of _ _ (by rw [tkj i hi]; omega), tkj i hi, tk] <;> omega

theorem keysOf_getD (m : Memory) (j : Nat) (hj : j < 128) :
    (keysOf m).getD j 0 = (m.read64 (keysAddr + BitVec.ofNat 64 (8 * j))).toNat := by
  simp [keysOf, readLe_8, hj]

/-- The bytes of an output buffer `x ∈ outs` of a `pthShape`. -/
theorem out_inSet {outs : List Buf} {p : PlainArgs PthArgs} {A : BitVec 64 → Prop} {x : Buf}
    (hx : x ∈ outs) (hb : x.1.toNat + x.2 ≤ 2 ^ 64) (a : BitVec 64) (o n : Nat) (hon : o + n ≤ x.2)
    (ha : a = x.1 + BitVec.ofNat 64 o) (hA : ∀ y, PlainOut (pthShape 2 outs p) y → A y) : InSet A a n := by
  intro i hi
  refine hA _ ⟨x, hx, ?_⟩
  subst ha
  have e : x.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i = x.1 + BitVec.ofNat 64 (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  exact inR_add hb (by omega)

/-- `kcMem` on both sides of a `Wrote` off its writes. -/
theorem kcMem_wrote_both {A : BitVec 64 → Prop} {m1 m2 : Memory} (w : Wrote A m1 m2)
    (TA K0 D : BitVec 64) (r : Option Nat) (hr : ∀ j, r = some j → j < 128)
    (ht : m1.read64 TA = m2.read64 TA)
    (rT : RwN m1 TA 8) (rL : RwN m1 keyLockAddr 4) (rK : RwN m1 K0 4) (rN : RwN m1 nextKeyAddr 4)
    (rk : RwN m1 keysAddr 1024) : Wrote A (kcMem m1 TA K0 D r) (kcMem m2 TA K0 D r) := by
  have w0 : Wrote A (tsdM m1 TA) (tsdM m2 TA) := by
    unfold tsdM; rw [ht]; split
    · exact w.write64_both _ _ (by rw [← ht] at *; exact rT)
    · exact w
  have w1 := w0.write32_both keyLockAddr 0x7fffffff#32 (rwN_tsdM TA rL)
  rw [kcMem_eq, kcMem_eq]
  cases r with
  | none => exact w1.write32_both _ _ (rwN_write32 _ _ (rwN_tsdM TA rL))
  | some j =>
    have hj := hr j rfl
    simp only [kcFoundMem]
    exact ((((w1.write32_both K0 _ (rwN_write32 _ _ (rwN_tsdM TA rK))).write32_both nextKeyAddr _
      (rwN_write32 _ _ (rwN_write32 _ _ (rwN_tsdM TA rN)))).write64_both _ _
      (rwN_write32 _ _ (rwN_write32 _ _ (rwN_write32 _ _ (rwN_tsdM TA (rwN_sub rk (8 * j) 8 (by omega)))))))).write32_both
      keyLockAddr _ (rwN_write64 _ _ (rwN_write32 _ _ (rwN_write32 _ _ (rwN_write32 _ _ (rwN_tsdM TA rL)))))

/-- The bytes `kcMem` may write. -/
def KcSet (TA K0 : BitVec 64) (a : BitVec 64) : Prop := KeyBytes a ∨ InRange TA 8 a ∨ InRange K0 4 a

theorem wrote_kcSet (m : Memory) {TA K0 : BitVec 64} (g : KGeo TA K0) (D : BitVec 64) (r : Option Nat)
    (hr : ∀ j, r = some j → j < 128)
    (rT : RwN m TA 8) (rL : RwN m keyLockAddr 4) (rK : RwN m K0 4) (rN : RwN m nextKeyAddr 4)
    (rk : RwN m keysAddr 1024) : Wrote (KcSet TA K0) m (kcMem m TA K0 D r) := by
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have tk : keysAddr.toNat = 0x1011a18 := rfl
  refine wrote_kcMem m TA K0 D r hr (fun i hi => Or.inr (Or.inl (inR_add g.ta hi)))
    (fun i hi => Or.inl (Or.inr (Or.inr (inR_add (by rw [tL]; omega) (by omega)))))
    (fun i hi => Or.inr (Or.inr (inR_add g.k0 hi)))
    (fun i hi => Or.inl (Or.inr (Or.inl (inR_add (by rw [tN]; omega) hi))))
    (fun j hj i hi => Or.inl (Or.inl (inR_of ?_ ?_))) rT rL rK rN rk <;>
    rw [toNat_add_of _ _ (by rw [tkj j hj]; omega), tkj j hj, tk] <;> omega

end Q790

end
end

section
section
/-!
# q790: `thread_local_init` (`0x1006724`) as a segment, for `PthreadOk.onceInit`
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- A range off the `N` stack bytes below `SP`. -/
def OffS (SP : BitVec 64) (N : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ SP.toNat - N ∨ SP.toNat ≤ a.toNat)

theorem OffS.stk {SP S a : BitVec 64} {N n d : Nat} (h : OffS SP N a n) (hS : S.toNat + d = SP.toNat)
    (hd : d + 0x60 ≤ N) : OffStk S a n :=
  ⟨h.1, by rcases h.2 with h | h <;> omega⟩

theorem OffS.mono {SP S a : BitVec 64} {N N' n d : Nat} (h : OffS SP N a n) (hS : S.toNat + d = SP.toNat)
    (hd : d + N' ≤ N) : OffS S N' a n :=
  ⟨h.1, by rcases h.2 with h | h <;> omega⟩

theorem OffS.sub {SP a : BitVec 64} {N n : Nat} (h : OffS SP N a n) (k : Nat) (hk : k ≤ n) : OffS SP N a k :=
  ⟨by have := h.1; omega, by rcases h.2 with h | h <;> omega⟩

theorem OffS.inner {SP a : BitVec 64} {N n : Nat} (h : OffS SP N a n) (x : BitVec 64) (k : Nat)
    (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat + k ≤ a.toNat + n) : OffS SP N x k :=
  ⟨by have := h.1; omega, by rcases h.2 with h | h <;> omega⟩

theorem OffS.not_below {SP a x : BitVec 64} {N n : Nat} (h : OffS SP N a n) (hx : InRange a n x) :
    ¬ Below SP N x := by
  intro ⟨b1, b2⟩; obtain ⟨i1, i2⟩ := hx; rcases h.2 with h | h <;> omega

theorem OffS.apart {SP a x : BitVec 64} {N n k : Nat} (h : OffS SP N a n) (hN : N ≤ SP.toNat)
    (h1 : SP.toNat ≤ x.toNat + N) (h2 : x.toNat + k ≤ SP.toNat) : Apart x k a n :=
  apart_toNat (by have := SP.isLt; omega) h.1 (by rcases h.2 with h | h <;> omega)

/-- The key machinery as `pthread_key_create` needs it in `m`. -/
structure KPre (TA K0 : BitVec 64) (Ks : List Nat) (nk : Nat) (tv : BitVec 64) (m : Memory) : Prop where
  rT : RwN m TA 8
  rL : RwN m keyLockAddr 12
  rK : RwN m K0 4
  rN : RwN m nextKeyAddr 4
  rk : RwN m keysAddr 1024
  tv : m.read64 TA = tv
  L0 : m.read32 keyLockAddr = 0#32
  L4 : m.read32 (keyLockAddr + 4#64) = 0#32
  N : m.read32 nextKeyAddr = BitVec.ofNat 32 nk
  ks : ∀ j, j < 128 → (m.read64 (keysAddr + BitVec.ofNat 64 (8 * j))).toNat = Ks.getD j 0

theorem KPre.wrote {TA K0 : BitVec 64} {Ks : List Nat} {nk : Nat} {tv : BitVec 64} {m m' : Memory}
    {A : BitVec 64 → Prop} (h : KPre TA K0 Ks nk tv m) (g : KGeo TA K0) (w : Wrote A m m')
    (hA : ∀ a, A a → ¬ KcSet TA K0 a) : KPre TA K0 Ks nk tv m' := by
  have rd : ∀ a, KcSet TA K0 a → m'.read8 a = m.read8 a := fun a ha => w.rd a (fun h => hA a h ha)
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have tk : keysAddr.toNat = 0x1011a18 := rfl
  have tL4 : (keyLockAddr + 4#64).toNat = 0x10119e4 := rfl
  refine ⟨w.rwN h.rT, w.rwN h.rL, w.rwN h.rK, w.rwN h.rN, w.rwN h.rk, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [read64_congr rd TA (fun i hi => Or.inr (Or.inl (inR_add g.ta hi)))]; exact h.tv
  · rw [read32_congr rd _ (fun i hi => Or.inl (Or.inr (Or.inr (inR_add (by rw [tL]; omega) (by omega)))))]
    exact h.L0
  · rw [read32_congr rd _ (fun i hi => Or.inl (Or.inr (Or.inr (inR_of
      (by rw [toNat_add_of _ _ (by rw [tL4]; omega), tL4, tL]; omega)
      (by rw [toNat_add_of _ _ (by rw [tL4]; omega), tL4, tL]; omega)))))]
    exact h.L4
  · rw [read32_congr rd _ (fun i hi => Or.inl (Or.inr (Or.inl (inR_add (by rw [tN]; omega) hi))))]
    exact h.N
  · rw [read64_congr rd _ (fun i hi => Or.inl (Or.inl (inR_of
      (by rw [toNat_add_of _ _ (by rw [tkj j hj]; omega), tkj j hj, tk]; omega)
      (by rw [toNat_add_of _ _ (by rw [tkj j hj]; omega), tkj j hj, tk]; omega))))]
    exact h.ks j hj

/-- The bytes of `kcMem` are off the `N` stack bytes below `SP`. -/
theorem kcSet_off {SP TA K0 : BitVec 64} {N : Nat} (hT : OffS SP N TA 8) (hK : OffS SP N K0 4)
    (hKB : OffS SP N keyLockAddr 0x43c) : ∀ a, Below SP N a → ¬ KcSet TA K0 a := by
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  rintro a hb ((h | h | h) | h | h)
  · exact hKB.not_below (inR_of (by have := h.1; rw [tL]; exact Nat.le_trans (by decide) this)
      (by have := h.2; rw [tL]; exact Nat.lt_of_lt_of_le this (by decide))) hb
  · exact hKB.not_below (inR_of (by have := h.1; rw [tL]; exact Nat.le_trans (by decide) this)
      (by have := h.2; rw [tL]; exact Nat.lt_of_lt_of_le this (by decide))) hb
  · exact hKB.not_below (inR_of (by have := h.1; rw [tL]; exact Nat.le_trans (by decide) this)
      (by have := h.2; rw [tL]; exact Nat.lt_of_lt_of_le this (by decide))) hb
  · exact hT.not_below h hb
  · exact hK.not_below h hb

theorem trunc_if (c : Bool) : (if c = true then 1#64 else 0#64).truncate 32 = if c = true then 1#32 else 0#32 := by
  cases c <;> rfl

theorem tlKey_geo (TA : BitVec 64) (hT : TA.toNat + 8 ≤ 2 ^ 64) (hk : OffKeys TA 8)
    (h : 0x101102c ≤ TA.toNat ∨ TA.toNat + 8 ≤ 0x1011028) : KGeo TA tlKeyAddr :=
  ⟨hT, by decide, hk, Or.inl (by decide), by
    show 0x1011028 + 4 ≤ TA.toNat ∨ TA.toNat + 8 ≤ 0x1011028; omega⟩

/-- The memory after `thread_local_init`: the key created into `g_thread_local_key`, and
`g_thread_local_key_created` set. -/
def tlMem (m : Memory) (TA : BitVec 64) (r : Option Nat) : Memory :=
  (kcMem m TA tlKeyAddr tlDestructorAddr r).write32 tlKeyCreatedAddr (if r.isSome then 1#32 else 0#32)

/-- `thread_local_init()` from `0x1006724` to its return `ret`. -/
theorem tlInitSeg {E : Bool → State} (hR : Run E) {V : Bool → Vx} (SPt ret tp tv : BitVec 64)
    (Ks : List Nat) (nk : Nat) (hnk : nk < 128)
    (hra1 : RaOut s₀ 0x100dc5c 0x100e8e4) (hra2 : RaOut s₀ 0x1006724 0x1006758)
    (hsp : ∀ b, (V b).sp = SPt) (hal : SPt.toNat % 16 = 0) (hge : 0x70 ≤ SPt.toNat)
    (hstk : ∀ b a, Below SPt 0x70 a → IsRw (V b).m a)
    (hc : ∀ b, Code (V b).m) (hx : (V false).x = (V true).x) (h30 : ∀ b, (V b).r 30#5 = ret)
    (htp : ∀ b, (E b).tpidrEl0 = tp) (g : KGeo (tsdPtrAddr tp) tlKeyAddr)
    (hTA : OffS SPt 0x70 (tsdPtrAddr tp) 8) (hK0 : OffS SPt 0x70 tlKeyAddr 4)
    (hKB : OffS SPt 0x70 keyLockAddr 0x43c) (hKC : OffS SPt 0x70 tlKeyCreatedAddr 4)
    (hrKC : ∀ b, RwN (V b).m tlKeyCreatedAddr 4)
    (hp : ∀ b, KPre (tsdPtrAddr tp) tlKeyAddr Ks nk tv (V b).m)
    (K : ∀ W : Bool → Vx, (∀ b, (W b).sp = SPt) →
      (∀ b (i : BitVec 5), 18 < i.toNat → (W b).r i = (V b).r i) →
      (∀ b, Wrote (Below SPt 0x70) (tlMem (V b).m (tsdPtrAddr tp) (ffrom Ks nk 0)) (W b).m) →
      (W false).x = (W true).x → (∀ b, Code (W b).m) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x1006724#64) Q := by
  intro hS
  have hS' : ∀ b, SPt.toNat ≤ (s₀ b).sp.toNat := fun b => by
    have := hS b; rw [show (mk (E b) (V b) 0x1006724#64).sp = SPt from hsp b] at this; exact this
  refine (?_ : Reach k s₀ _ Q) hS
  obtain ⟨S3, hS3⟩ : ∃ S3 : BitVec 64, S3 = SPt + 0xfffffffffffffff0#64 := ⟨_, rfl⟩
  have t3 : S3.toNat + 0x10 = SPt.toNat := by
    rw [hS3, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have b3 : S3 + 0x10#64 = SPt := by
    rw [hS3, BitVec.add_assoc, show (0xfffffffffffffff0#64 + 0x10#64 : BitVec 64) = 0#64 by decide,
      BitVec.add_zero]
  have t8 : (S3 + 8#64).toNat = S3.toNat + 8 := toNat_add_of S3 8 (by omega)
  have fr : ∀ b (a : BitVec 64) (n : Nat), S3.toNat ≤ a.toNat → a.toNat + n ≤ SPt.toNat →
      RwN (V b).m a n := fun b a n h1 h2 => rwN_below (hstk b) (by omega) h2
  have fi : ∀ (a : BitVec 64) (n : Nat), S3.toNat ≤ a.toNat → a.toNat + n ≤ SPt.toNat →
      InSet (Below SPt 0x70) a n := fun a n h1 h2 => inset_below (by omega) h2
  have koff := kcSet_off hTA hK0 hKB
  -- stp x29, x30, [sp, #-0x10]!
  refine kstpPre hR 0x1006724#64 0x1006728#64 (.gpr 29#5) (.gpr 30#5) 0xfffffffffffffff0#64 SPt
    (fun b => (V b).r 29#5) (fun b => (V b).r 30#5) hra2 hc rfl hsp (al16' _ hal)
    (fun b => by rw [← hS3]; exact fr b _ 8 (by omega) (by omega))
    (fun b => by rw [← hS3]; exact fr b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 29#5 rfl]) (fun b => by rw [r64 _ _ _ 30#5 rfl]) ?_
    (fun b h => by rw [← hS3]; omega)
  rw [← hS3]
  obtain ⟨M1, hM1⟩ : ∃ M1 : Bool → Memory, M1 = fun b =>
      ((V b).m.write64 S3 ((V b).r 29#5)).write64 (S3 + 8#64) ((V b).r 30#5) := ⟨_, rfl⟩
  have dM1 : ∀ b, M1 b = ((V b).m.write64 S3 ((V b).r 29#5)).write64 (S3 + 8#64) ((V b).r 30#5) :=
    fun b => by rw [hM1]
  have eM1 : ∀ b, ((V b).m.write64 S3 ((V b).r 29#5)).write64 (S3 + 8#64) ((V b).r 30#5) = M1 b :=
    fun b => (dM1 b).symm
  simp only [eM1]
  have w1 : ∀ b, Wrote (Below SPt 0x70) (V b).m (M1 b) := fun b => by
    rw [dM1]
    have a1 := Wrote.w64 (A := Below SPt 0x70) ((V b).r 29#5) (fi S3 8 (by omega) (by omega))
      (fr b S3 8 (by omega) (by omega))
    exact a1.trans (Wrote.w64 _ (fi _ 8 (by omega) (by omega)) (a1.rwN (fr b _ 8 (by omega) (by omega))))
  have c1 : ∀ b, Code (M1 b) := fun b => by
    rw [dM1]
    exact code_write64 _ (code_write64 _ (hc b) (fr b _ 8 (by omega) (by omega)))
      (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))
  have p1 : ∀ b, KPre (tsdPtrAddr tp) tlKeyAddr Ks nk tv (M1 b) := fun b =>
    (hp b).wrote g (w1 b) koff
  have r1 : ∀ b, (M1 b).read64 S3 = (V b).r 29#5 := fun b => by
    rw [dM1, read64_write64_apart _ _ _ _ (apart_toNat (by omega) (by omega) (by omega)),
      read64_write64_same]
  have r2 : ∀ b, (M1 b).read64 (S3 + 8#64) = (V b).r 30#5 := fun b => by
    rw [dM1, read64_write64_same]
  -- nop; adr x0, g_thread_local_key; nop; adr x1, thread_local_destructor; mov x29, sp
  refine knop hR 0x1006728#64 0x100672c#64 hra2 c1 rfl ?_
  refine kpure hR _ 0x100672c#64 0x1006730#64 _ hra2 c1 rfl
    (fun b => ex_adr _ _ _ _ 0#5 rfl (by decide) false _ tlKeyAddr (by decide)) ?_
  refine knop hR 0x1006730#64 0x1006734#64 hra2 c1 rfl ?_
  refine kpure hR _ 0x1006734#64 0x1006738#64 _ hra2 c1 rfl
    (fun b => ex_adr _ _ _ _ 1#5 rfl (by decide) false _ tlDestructorAddr (by decide)) ?_
  refine kpure hR _ 0x1006738#64 0x100673c#64 _ hra2 c1 rfl
    (fun b => ex_addsp _ _ _ _ 29#5 rfl (by decide) 0#12 S3 (by simp)) ?_
  refine kbl hR 0x100673c#64 0x100dc5c#64 0x7520#64 hra2 c1 rfl ?_
  have hS3' : ∀ b, S3.toNat ≤ (s₀ b).sp.toNat := fun b => by have := hS' b; omega
  refine kcSeg hR S3 0x1006740#64 tlKeyAddr tlDestructorAddr tp tv Ks nk hnk hra1 (fun b => by simp)
    (by omega) (by omega)
    (fun b a ha => by
      simp only [setR_m, setM_m, setS_m, setF_m]
      exact (w1 b).isRw (hstk b a ⟨by have := ha.1; omega, by have := ha.2; omega⟩))
    c1 (by simpa using hx) (fun b => by simp) (fun b => by simp) (fun b => by simp) htp
    (hTA.stk t3 (by omega)) g.tak g.tak0 (fun b => (p1 b).rT) (fun b => (p1 b).tv)
    (hK0.stk t3 (by omega)) g.k0k ((hKB.sub 12 (by omega)).stk t3 (by omega))
    ((hKB.inner nextKeyAddr 4 (by decide) (by decide)).stk t3 (by omega))
    ((hKB.inner keysAddr 1024 (by decide) (by decide)).stk t3 (by omega))
    (fun b => (p1 b).rK) (fun b => (p1 b).rL) (fun b => (p1 b).rN) (fun b => (p1 b).rk)
    (fun b => (p1 b).L0) (fun b => (p1 b).L4) (fun b => (p1 b).N) (fun b => (p1 b).ks) ?_
  intro W hWs hWr hWm hWx hWc hW0
  have hr : ∀ j, ffrom Ks nk 0 = some j → j < 128 := fun j h => ffrom_lt _ _ _ _ h
  have wk : ∀ b, Wrote (KcSet (tsdPtrAddr tp) tlKeyAddr) (M1 b)
      (kcMem (M1 b) (tsdPtrAddr tp) tlKeyAddr tlDestructorAddr (ffrom Ks nk 0)) := fun b =>
    wrote_kcSet (M1 b) g tlDestructorAddr _ hr (p1 b).rT (rwN_zero (p1 b).rL 4 (by omega)) (p1 b).rK
      (p1 b).rN (p1 b).rk
  have rKC : ∀ b, RwN (W b).m tlKeyCreatedAddr 4 := fun b =>
    (hWm b).rwN ((wk b).rwN ((w1 b).rwN (hrKC b)))
  -- cmp w0, #0; adrp x8; cset w9, eq
  refine kpure hR _ 0x1006740#64 0x1006744#64 _ hra2 hWc rfl
    (fun b => ex_cmpi32 _ _ _ _ 0#5 rfl rfl 0#12) ?_
  refine kpure hR _ 0x1006744#64 0x1006748#64 _ hra2 hWc rfl
    (fun b => ex_adr _ _ _ _ 8#5 rfl (by decide) true _ 0x1011000#64 (by decide)) ?_
  refine kpure hR _ 0x1006748#64 0x100674c#64 _ hra2 hWc rfl
    (fun b => ex_csinc32zz _ _ _ _ 9#5 rfl (by decide) .NE
      (if (ffrom Ks nk 0).isSome then 1#64 else 0#64) (by
        simp only [setR_ps, setF_ps, ConditionHolds, z_sub32, hW0 b]
        cases (ffrom Ks nk 0).isSome <;> decide)) ?_
  -- str w9, [x8, #0x24]
  refine kstr hR 0x100674c#64 0x1006750#64 .W32 (.gpr 9#5) (.Offset (.gpr 8#5) 0x24#64) tlKeyCreatedAddr
    (fun _ => if (ffrom Ks nk 0).isSome then 1#64 else 0#64) hra2 hWc rfl
    (fun b => al_gpr _ _ _ _ ⟨8#5, rfl⟩) (fun b => by rw [ea_off _ _ _ _ _ rfl]; simp; rfl)
    (fun b => rKC b) (fun b => by rw [r64 _ _ _ 9#5 rfl]; simp) ?_
  simp only [setR_m, setF_m, Mem.writeSized, trunc_if]
  have tKC : tlKeyCreatedAddr.toNat = 0x1011024 := rfl
  have rd : ∀ b (x : BitVec 64), S3.toNat ≤ x.toNat → x.toNat + 8 ≤ SPt.toNat →
      ((W b).m.write32 tlKeyCreatedAddr (if (ffrom Ks nk 0).isSome then 1#32 else 0#32)).read64 x =
        (M1 b).read64 x := by
    intro b x h1 h2
    rw [read64_write32_apart _ _ _ _ (hKC.apart (by omega) (by omega) h2)]
    have e1 := read64_congr (P := fun y => ¬ Below S3 0x60 y) (hWm b).rd x (fun i hi ⟨b1, b2⟩ => by
      rw [toNat_add_of _ _ (by omega)] at b2; omega)
    have e2 := read64_congr (P := fun y => ¬ KcSet (tsdPtrAddr tp) tlKeyAddr y) (wk b).rd x (fun i hi => koff _
      ⟨by rw [toNat_add_of _ _ (by omega)]; omega, by rw [toNat_add_of _ _ (by omega)]; omega⟩)
    exact e1.trans e2
  have c2 : ∀ b, Code ((W b).m.write32 tlKeyCreatedAddr (if (ffrom Ks nk 0).isSome then 1#32 else 0#32)) :=
    fun b => code_write32 _ (hWc b) (rKC b)
  have rS : ∀ b (x : BitVec 64), S3.toNat ≤ x.toNat → x.toNat + 8 ≤ SPt.toNat →
      RwN ((W b).m.write32 tlKeyCreatedAddr (if (ffrom Ks nk 0).isSome then 1#32 else 0#32)) x 8 :=
    fun b x h1 h2 => rwN_write32 _ _ ((hWm b).rwN ((wk b).rwN ((w1 b).rwN (fr b x 8 h1 h2))))
  -- ldp x29, x30, [sp], #0x10; ret
  refine kldpPost hR 0x1006750#64 0x1006754#64 29#5 30#5 0x10#64 S3 (fun b => (V b).r 29#5)
    (fun b => (V b).r 30#5) hra2 c2 rfl rfl rfl (fun b => by simp [hWs b]) (al16' S3 (by omega))
    (fun b => rS b S3 (by omega) (by omega)) (fun b => rS b _ (by omega) (by omega))
    (fun b => (rd b S3 (by omega) (by omega)).trans (r1 b))
    (fun b => (rd b _ (by omega) (by omega)).trans (r2 b)) ?_ (fun b _ => by rw [b3]; exact hS' b)
  refine kret hR 0x1006754#64 ret 30#5 hra2 c2 (Or.inl rfl) rfl (fun b => by simp [h30 b]) ?_
  refine K _ (fun b => by simp [b3]) (fun b i hi => ?_) (fun b => ?_) hWx c2
  · simp only [setS_r, setR_r]
    by_cases e30 : i = 30#5
    · subst e30; simp
    by_cases e29 : i = 29#5
    · subst e29; simp
    have a8 : ¬ i = 8#5 := by rintro rfl; simp at hi
    have a9 : ¬ i = 9#5 := by rintro rfl; simp at hi
    have a0 : ¬ i = 0#5 := by rintro rfl; simp at hi
    have a1 : ¬ i = 1#5 := by rintro rfl; simp at hi
    have a30 : ¬ i = 30 := fun h => e30 (h.trans rfl)
    simp only [e29, e30, a8, a9, if_false, setM_r, setF_r, setR_r]
    rw [hWr b i hi]
    simp only [setR_r, setS_r, setM_r, a0, a1, e29, a30, if_false]
  · simp only [setS_m, setR_m, setM_m]
    have a := kcMem_wrote_both (w1 b) (tsdPtrAddr tp) tlKeyAddr tlDestructorAddr (ffrom Ks nk 0) hr
      ((hp b).tv.trans (p1 b).tv.symm) (hp b).rT (rwN_zero (hp b).rL 4 (by omega)) (hp b).rK (hp b).rN (hp b).rk
    have a' := a.trans ((hWm b).mono fun x hx => ⟨by have := hx.1; omega, by have := hx.2; omega⟩)
    exact a'.write32_both tlKeyCreatedAddr _ ((wrote_kcSet (V b).m g tlDestructorAddr _ hr (hp b).rT
      (rwN_zero (hp b).rL 4 (by omega)) (hp b).rK (hp b).rN (hp b).rk).rwN (hrKC b))

theorem readLe_4_of_8 {m : Memory} {a : BitVec 64} (h : readLe m a 8 = 0) : readLe m a 4 = 0 := by
  unfold readLe readLe readLe readLe readLe readLe readLe readLe readLe at h
  unfold readLe readLe readLe readLe readLe
  omega

theorem offS_of {lo SP x : BitVec 64} {N n : Nat} (hn : x.toNat + n ≤ 2 ^ 64) (hn0 : 0 < n) (hN0 : 0 < N)
    (hlo : lo.toNat + N ≤ SP.toNat) (h : ∀ a, InRange x n a → ¬ stackBelow lo SP a) :
    OffS SP N x n := by
  have e : (BitVec.ofNat 64 (SP.toNat - N)).toNat = SP.toNat - N := by
    rw [BitVec.toNat_ofNat]; have := SP.isLt; exact Nat.mod_eq_of_lt (by omega)
  have := inter_of (y := BitVec.ofNat 64 (SP.toNat - N)) (k := N) hn hn0 hN0
    (by rw [e]; have := SP.isLt; omega) (fun a ha hb => h a ha (by
      obtain ⟨b1, b2⟩ := hb; rw [e] at b1 b2; exact ⟨by omega, by omega⟩))
  rw [e] at this
  exact ⟨hn, by omega⟩

/-- One round of `__pthread_once_full`'s first loop at `0x100e548` (`*ctl`: 0 → 1). -/
theorem onceBody1 {E : Bool → State} (hR : Run E) (C : BitVec 64)
    (hra : RaOut s₀ 0x100dc5c 0x100e8e4) (hC : (C &&& 3#64) = 0#64)
    (V : Bool → Vx) (hx : (V false).x = (V true).x) (hc : ∀ b, Code (V b).m)
    (h19 : ∀ b, (V b).r 19#5 = C) (h20 : ∀ b, (V b).r 20#5 = 1#64) (hw : ∀ b, RwN (V b).m C 4)
    (h0 : ∀ b, (V b).m.read32 C = 0#32)
    (hf : (V false).x.headD false = true →
      Reach k s₀ (fun b => mk (E b) (setX (setR (V b) 0#5 1#64) (V b).x.tail) 0x100e548#64) Q)
    (hs : (V false).x.headD false = false →
      Reach k s₀ (fun b => mk (E b)
        (setX (setM (setR (V b) 0#5 0#64) ((V b).m.write32 C 1#32)) (V b).x.tail) 0x100e558#64) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100e548#64) Q := by
  refine kldxr hR 0x100e548#64 0x100e54c#64 true 19#5 0#5 C (fun _ => 0#64) hra hc rfl rfl rfl h19 hC hw
    (fun b => by rw [h0 b]; rfl) ?_
  refine kcbz hR 0x100e54c#64 0x100e550#64 .W32 true 0#5 0x60#64 (fun _ => 0#64) true hra hc rfl
    (fun b => by rw [rW32 _ _ _ 0#5 rfl]; simp; rfl) (fun b => rfl) ?_
  refine kstxr hR 0x100e550#64 0x100e554#64 true 0#5 19#5 20#5 C (fun _ => 1#64) hra hc rfl rfl rfl
    (fun b => by simp [h19 b]) hC (fun b => hw b) (fun b => by rw [r64 _ _ _ 20#5 rfl]; simp [h20 b])
    hx (fun h => ?_) (fun h => ?_)
  · refine kcbz hR 0x100e554#64 0x100e548#64 .W32 true 0#5 0xfffffffffffffff4#64 (fun _ => 1#64) false
      hra hc rfl (fun b => by rw [rW32 _ _ _ 0#5 rfl]; simp; rfl) (fun b => rfl) ?_
    refine reach_congr ?_ (hf h)
    funext b; simp only [setR_setR_same]; rfl
  · refine kcbz hR 0x100e554#64 0x100e558#64 .W32 true 0#5 0xfffffffffffffff4#64 (fun _ => 0#64) true
      hra (fun b => code_write32 _ (hc b) (hw b)) rfl (fun b => by rw [rW32 _ _ _ 0#5 rfl]; simp; rfl)
      (fun b => rfl) ?_
    refine reach_congr ?_ (hs h)
    funext b; simp only [setR_setR_same]; rfl

theorem onceLoop1 {E : Bool → State} (hR : Run E) (C : BitVec 64)
    (hra : RaOut s₀ 0x100dc5c 0x100e8e4) (hC : (C &&& 3#64) = 0#64) :
    ∀ (l : List Bool) (V : Bool → Vx), (∀ b, (V b).x = l) → (∀ b, Code (V b).m) →
      (∀ b, (V b).r 19#5 = C) → (∀ b, (V b).r 20#5 = 1#64) → (∀ b, RwN (V b).m C 4) →
      (∀ b, (V b).m.read32 C = 0#32) →
      (∀ l' : List Bool, Reach k s₀ (fun b => mk (E b)
        (setX (setM (setR (V b) 0#5 0#64) ((V b).m.write32 C 1#32)) l') 0x100e558#64) Q) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x100e548#64) Q := by
  intro l
  induction l with
  | nil =>
    intro V hl hc h1 h2 hw h0 K
    refine onceBody1 hR C hra hC V (by rw [hl, hl]) hc h1 h2 hw h0 (fun h => ?_) (fun _ => ?_)
    · rw [hl] at h; cases h
    · refine reach_congr ?_ (K [])
      funext b; simp [hl b]
  | cons a t ih =>
    intro V hl hc h1 h2 hw h0 K
    refine onceBody1 hR C hra hC V (by rw [hl, hl]) hc h1 h2 hw h0 (fun h => ?_) (fun _ => ?_)
    · refine ih _ (fun b => by simp [hl b]) hc (fun b => by simp [h1 b]) (fun b => by simp [h2 b])
        hw h0 (fun l' => ?_)
      refine reach_congr ?_ (K l')
      funext b; simp only [setR_setX, setM_setX, setX_setX, setR_setR_same, setX_m, setR_m]
    · refine reach_congr ?_ (K t)
      funext b; simp [hl b]

theorem rr21 (V : Vx) (x y z : BitVec 64) :
    setR (setR (setR (setR V 2#5 x) 1#5 y) 2#5 x) 1#5 z = setR (setR V 2#5 x) 1#5 z := by
  simp only [setR]
  congr 1
  funext i
  by_cases h1 : i = 1#5 <;> by_cases h2 : i = 2#5 <;> simp [h1, h2]

/-- One round of `__pthread_once_full`'s second loop at `0x100e584` (`*ctl`: 1 → 2). -/
theorem onceBody2 {E : Bool → State} (hR : Run E) (C : BitVec 64)
    (hra : RaOut s₀ 0x100dc5c 0x100e8e4) (hC : (C &&& 3#64) = 0#64)
    (V : Bool → Vx) (hx : (V false).x = (V true).x) (hc : ∀ b, Code (V b).m)
    (h19 : ∀ b, (V b).r 19#5 = C) (h0 : ∀ b, (V b).r 0#5 = 2#64) (hw : ∀ b, RwN (V b).m C 4)
    (h1 : ∀ b, (V b).m.read32 C = 1#32)
    (hf : (V false).x.headD false = true →
      Reach k s₀ (fun b => mk (E b) (setX (setR (setR (V b) 2#5 1#64) 1#5 1#64) (V b).x.tail) 0x100e584#64) Q)
    (hs : (V false).x.headD false = false →
      Reach k s₀ (fun b => mk (E b)
        (setX (setM (setR (setR (V b) 2#5 1#64) 1#5 0#64) ((V b).m.write32 C 2#32)) (V b).x.tail)
          0x100e590#64) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100e584#64) Q := by
  refine kldxr hR 0x100e584#64 0x100e588#64 true 19#5 2#5 C (fun _ => 1#64) hra hc rfl rfl rfl h19 hC hw
    (fun b => by rw [h1 b]; rfl) ?_
  refine kstxr hR 0x100e588#64 0x100e58c#64 true 1#5 19#5 0#5 C (fun _ => 2#64) hra hc rfl rfl rfl
    (fun b => by simp [h19 b]) hC (fun b => hw b) (fun b => by rw [r64 _ _ _ 0#5 rfl]; simp [h0 b])
    (by simpa using hx) (fun h => ?_) (fun h => ?_)
  · refine kcbz hR 0x100e58c#64 0x100e584#64 .W32 true 1#5 0xfffffffffffffff8#64 (fun _ => 1#64) false
      hra hc rfl (fun b => by rw [rW32 _ _ _ 1#5 rfl]; simp; rfl) (fun b => rfl) ?_
    exact hf h
  · refine kcbz hR 0x100e58c#64 0x100e590#64 .W32 true 1#5 0xfffffffffffffff8#64 (fun _ => 0#64) true
      hra (fun b => code_write32 _ (hc b) (hw b)) rfl (fun b => by rw [rW32 _ _ _ 1#5 rfl]; simp; rfl)
      (fun b => rfl) ?_
    exact hs h

theorem onceLoop2 {E : Bool → State} (hR : Run E) (C : BitVec 64)
    (hra : RaOut s₀ 0x100dc5c 0x100e8e4) (hC : (C &&& 3#64) = 0#64) :
    ∀ (l : List Bool) (V : Bool → Vx), (∀ b, (V b).x = l) → (∀ b, Code (V b).m) →
      (∀ b, (V b).r 19#5 = C) → (∀ b, (V b).r 0#5 = 2#64) → (∀ b, RwN (V b).m C 4) →
      (∀ b, (V b).m.read32 C = 1#32) →
      (∀ l' : List Bool, Reach k s₀ (fun b => mk (E b)
        (setX (setM (setR (setR (V b) 2#5 1#64) 1#5 0#64) ((V b).m.write32 C 2#32)) l') 0x100e590#64) Q) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x100e584#64) Q := by
  intro l
  induction l with
  | nil =>
    intro V hl hc h1 h2 hw h0 K
    refine onceBody2 hR C hra hC V (by rw [hl, hl]) hc h1 h2 hw h0 (fun h => ?_) (fun _ => ?_)
    · rw [hl] at h; cases h
    · refine reach_congr ?_ (K [])
      funext b; simp [hl b]
  | cons a t ih =>
    intro V hl hc h1 h2 hw h0 K
    refine onceBody2 hR C hra hC V (by rw [hl, hl]) hc h1 h2 hw h0 (fun h => ?_) (fun _ => ?_)
    · refine ih _ (fun b => by simp [hl b]) hc (fun b => by simp [h1 b]) (fun b => by simp [h2 b])
        hw h0 (fun l' => ?_)
      refine reach_congr ?_ (K l')
      funext b; simp only [setR_setX, setM_setX, setX_setX, setX_m, setR_m, rr21]
    · refine reach_congr ?_ (K t)
      funext b; simp [hl b]

end Q790

end
end

section
section
/-!
# q790: `__pthread_once_full`'s frame, and its part after `thread_local_init` returns
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The stack pointer at `pthread_once`'s entry and after `__pthread_once_full`'s prologue. -/
structure SPo (SP S2 : BitVec 64) : Prop where
  al : SP.toNat % 16 = 0
  ge : 0xc0 ≤ SP.toNat
  s2 : S2 = SP + 0xffffffffffffffb0#64

theorem SPo.t {SP S2 : BitVec 64} (h : SPo SP S2) : S2.toNat + 0x50 = SP.toNat := by
  rw [h.s2, BitVec.toNat_add, BitVec.toNat_ofNat]; have := h.ge; omega

theorem SPo.back {SP S2 : BitVec 64} (h : SPo SP S2) : S2 + 0x50#64 = SP := by
  rw [h.s2, BitVec.add_assoc, show (0xffffffffffffffb0#64 + 0x50#64 : BitVec 64) = 0#64 by decide,
    BitVec.add_zero]

/-- `__pthread_once_full`'s frame: `m` is `Mx` but for the `0xc0` stack bytes below `SP`, and the
saved registers of `R` sit at `S2`. -/
structure FrO (SP S2 : BitVec 64) (R : BitVec 5 → BitVec 64) (Mx m : Memory) : Prop where
  wr : Wrote (Below SP 0xc0) Mx m
  rw : ∀ a, Below SP 0xc0 a → IsRw m a
  code : Code m
  f0 : m.read64 S2 = R 29#5
  f8 : m.read64 (S2 + 8#64) = R 30#5
  f10 : m.read64 (S2 + 0x10#64) = R 19#5
  f18 : m.read64 (S2 + 0x10#64 + 8#64) = R 20#5
  f20 : m.read64 (S2 + 0x20#64) = R 21#5
  f28 : m.read64 (S2 + 0x20#64 + 8#64) = R 22#5

theorem FrO.keep {SP S2 : BitVec 64} {R : BitVec 5 → BitVec 64} {Mx Mx' m m' : Memory}
    {A : BitVec 64 → Prop} (f : FrO SP S2 R Mx m) (ok : SPo SP S2) (w : Wrote A m m')
    (hA : ∀ x, A x → x.toNat < S2.toNat ∨ S2.toNat + 0x30 ≤ x.toNat)
    (wr : Wrote (Below SP 0xc0) Mx' m') (hc : Code m') : FrO SP S2 R Mx' m' := by
  have t := ok.t
  have keep : ∀ (o : BitVec 64), o.toNat + 8 ≤ 0x30 → (S2 + o).toNat = S2.toNat + o.toNat →
      m'.read64 (S2 + o) = m.read64 (S2 + o) := by
    intro o h1 h2
    refine read64_congr (P := fun x => ¬ A x) w.rd _ fun i hi ha => ?_
    have := hA _ ha
    rw [toNat_add_of _ i (by omega), h2] at this
    omega
  have e18 : S2 + 0x10#64 + 8#64 = S2 + 0x18#64 := by rw [BitVec.add_assoc]; rfl
  have e28 : S2 + 0x20#64 + 8#64 = S2 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨wr, fun a ha => w.isRw (f.rw a ha), hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := keep 0#64 (by decide) (by simp)
    rw [BitVec.add_zero] at this; rw [this]; exact f.f0
  · rw [keep 8#64 (by decide) (toNat_add_of S2 8 (by omega))]; exact f.f8
  · rw [keep 0x10#64 (by decide) (toNat_add_of S2 0x10 (by omega))]; exact f.f10
  · rw [e18, keep 0x18#64 (by decide) (toNat_add_of S2 0x18 (by omega)), ← e18]; exact f.f18
  · rw [keep 0x20#64 (by decide) (toNat_add_of S2 0x20 (by omega))]; exact f.f20
  · rw [e28, keep 0x28#64 (by decide) (toNat_add_of S2 0x28 (by omega)), ← e28]; exact f.f28

/-- From `0x100e574` (`thread_local_init` returned): `_pthread_cleanup_pop(cb, 0)`, `*ctl` 1 → 2,
return 0. -/
theorem onceTail {E : Bool → State} (hR : Run E) {V : Bool → Vx} {SP S2 : BitVec 64}
    {R : Bool → BitVec 5 → BitVec 64} {Mx : Bool → Memory} (C ret : BitVec 64)
    (hra : RaOut s₀ 0x100dc5c 0x100e8e4) (ok : SPo SP S2) (hS' : ∀ b, SP.toNat ≤ (s₀ b).sp.toNat)
    (hsp : ∀ b, (V b).sp = S2) (hf : ∀ b, FrO SP S2 (R b) (Mx b) (V b).m)
    (hhi : ∀ b (i : BitVec 5), 22 < i.toNat → i ≠ 29#5 → i ≠ 30#5 → (V b).r i = R b i)
    (hret : ∀ b, R b 30#5 = ret) (hx : (V false).x = (V true).x)
    (h19 : ∀ b, (V b).r 19#5 = C) (h20 : ∀ b, (V b).r 20#5 = S2 + 0x38#64) (h29 : ∀ b, (V b).r 29#5 = S2)
    (hC : OffS SP 0xc0 C 4) (hCa : C.toNat % 4 = 0) (hrC : ∀ b, RwN (Mx b) C 4)
    (hC1 : ∀ b, (Mx b).read32 C = 1#32)
    (K : ∀ W : Bool → Vx, (∀ b, (W b).sp = SP) →
      (∀ b (i : BitVec 5), 18 < i.toNat → (W b).r i = R b i) →
      (∀ b, Wrote (Below SP 0xc0) ((Mx b).write32 C 2#32) (W b).m) → (W false).x = (W true).x →
      (∀ b, Code (W b).m) → (∀ b, (W b).r 0#5 = 0#64) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100e574#64) Q := by
  have t := ok.t; have g := ok.ge; have al := ok.al
  have hc : ∀ b, Code (V b).m := fun b => (hf b).code
  obtain ⟨S4, hS4⟩ : ∃ S4 : BitVec 64, S4 = S2 + 0xffffffffffffffe0#64 := ⟨_, rfl⟩
  have t4 : S4.toNat + 0x20 = S2.toNat := by
    rw [hS4, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have b4 : S4 + 0x20#64 = S2 := by
    rw [hS4, BitVec.add_assoc, show (0xffffffffffffffe0#64 + 0x20#64 : BitVec 64) = 0#64 by decide,
      BitVec.add_zero]
  have t8 : (S4 + 8#64).toNat = S4.toNat + 8 := toNat_add_of S4 8 (by omega)
  have t10 : (S4 + 0x10#64).toNat = S4.toNat + 0x10 := toNat_add_of S4 0x10 (by omega)
  have t18 : (S4 + 0x10#64 + 8#64).toNat = S4.toNat + 0x18 := by
    rw [toNat_add_of _ 8 (by omega), t10]
  have fr : ∀ b (a : BitVec 64) (n : Nat), S4.toNat ≤ a.toNat → a.toNat + n ≤ S2.toNat →
      RwN (V b).m a n := fun b a n h1 h2 => rwN_below (hf b).rw (by omega) (by omega)
  have fi : ∀ (a : BitVec 64) (n : Nat), S4.toNat ≤ a.toNat → a.toNat + n ≤ S2.toNat →
      InSet (Below SP 0xc0) a n := fun a n h1 h2 => inset_below (by omega) (by omega)
  have fi2 : ∀ (a : BitVec 64) (n : Nat), S4.toNat ≤ a.toNat → a.toNat + n ≤ S2.toNat →
      InSet (fun x => Below S2 0x20 x ∨ ChachaPolyCt.InRange C 4 x) a n := fun a n h1 h2 =>
    fun i hi => Or.inl (inset_below (N := 0x20) (by omega) h2 i hi)
  have a4 : (S4 &&& 0b1111#64) = 0#64 := al16' S4 (by have := ok.al; omega)
  have hS2' : ∀ b, S4.toNat ≤ (s₀ b).sp.toNat := fun b => by have := hS' b; omega
  -- mov x0, x20; mov w1, #0; bl _pthread_cleanup_pop
  refine kpure hR _ 0x100e574#64 0x100e578#64 _ hra hc rfl
    (fun b => ex_mov64 _ _ _ _ 0#5 20#5 rfl (by decide) rfl) ?_
  refine kpure hR _ 0x100e578#64 0x100e57c#64 _ hra hc rfl
    (fun b => ex_movz32 _ _ _ _ 1#5 rfl (by decide) 0#16 0 0#64 (by decide)) ?_
  refine kbl hR 0x100e57c#64 0x100e658#64 0xdc#64 hra hc rfl ?_
  -- stp x29, x30, [sp, #-0x20]!
  refine kstpPre hR 0x100e658#64 0x100e65c#64 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64 S2
    (fun _ => S2) (fun _ => 0x100e580#64) hra hc rfl (fun b => by simp [hsp b]) (al16' _ (by omega))
    (fun b => by rw [← hS4]; exact fr b _ 8 (by omega) (by omega))
    (fun b => by rw [← hS4]; exact fr b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 29#5 rfl]; simp [h29 b]) (fun b => by rw [r64 _ _ _ 30#5 rfl]; simp) ?_
    (fun b _ => by rw [← hS4]; exact hS2' b)
  rw [← hS4]
  simp only [setR_m]
  obtain ⟨M1, hM1⟩ : ∃ M1 : Bool → Memory, M1 = fun b =>
      ((V b).m.write64 S4 S2).write64 (S4 + 8#64) 0x100e580#64 := ⟨_, rfl⟩
  have dM1 : ∀ b, M1 b = ((V b).m.write64 S4 S2).write64 (S4 + 8#64) 0x100e580#64 := fun b => by rw [hM1]
  simp only [← dM1]
  have rw1 : ∀ b a n, S4.toNat ≤ a.toNat → a.toNat + n ≤ S2.toNat → RwN (M1 b) a n := by
    intro b a n h1 h2; rw [dM1]; exact rwN_write64 _ _ (rwN_write64 _ _ (fr b a n h1 h2))
  have c1 : ∀ b, Code (M1 b) := fun b => by
    rw [dM1]
    exact code_write64 _ (code_write64 _ (hc b) (fr b _ 8 (by omega) (by omega)))
      (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))
  -- mov x29, sp; stp x19, x20, [sp, #0x10]
  refine kpure hR _ 0x100e65c#64 0x100e660#64 _ hra c1 rfl
    (fun b => ex_addsp _ _ _ _ 29#5 rfl (by decide) 0#12 S4 (by simp)) ?_
  refine kstp hR 0x100e660#64 0x100e664#64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)
    (S4 + 0x10#64) (fun _ => C) (fun _ => S2 + 0x38#64) hra c1 rfl
    (fun b => al_sp _ _ _ _ rfl a4) (fun b => ea_sp _ _ _ _)
    (fun b => rw1 b _ 8 (by omega) (by omega)) (fun b => rw1 b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 19#5 rfl]; simp [h19 b]) (fun b => by rw [r64 _ _ _ 20#5 rfl]; simp [h20 b]) ?_
  simp only [setR_m, setS_m, setM_m]
  obtain ⟨M2, hM2⟩ : ∃ M2 : Bool → Memory, M2 = fun b =>
      ((M1 b).write64 (S4 + 0x10#64) C).write64 (S4 + 0x10#64 + 8#64) (S2 + 0x38#64) := ⟨_, rfl⟩
  have dM2 : ∀ b, M2 b = ((M1 b).write64 (S4 + 0x10#64) C).write64 (S4 + 0x10#64 + 8#64) (S2 + 0x38#64) :=
    fun b => by rw [hM2]
  simp only [← dM2]
  have rw2 : ∀ b a n, S4.toNat ≤ a.toNat → a.toNat + n ≤ S2.toNat → RwN (M2 b) a n := by
    intro b a n h1 h2; rw [dM2]; exact rwN_write64 _ _ (rwN_write64 _ _ (rw1 b a n h1 h2))
  have c2 : ∀ b, Code (M2 b) := fun b => by
    rw [dM2]
    exact code_write64 _ (code_write64 _ (c1 b) (rw1 b _ 8 (by omega) (by omega)))
      (rwN_write64 _ _ (rw1 b _ 8 (by omega) (by omega)))
  -- mov w20, w1; mov x19, x0; bl dummy; ret; cbz w20
  refine kpure hR _ 0x100e664#64 0x100e668#64 _ hra c2 rfl
    (fun b => ex_mov32 _ _ _ _ 20#5 1#5 rfl (by decide) rfl) ?_
  refine kpure hR _ 0x100e668#64 0x100e66c#64 _ hra c2 rfl
    (fun b => ex_mov64 _ _ _ _ 19#5 0#5 rfl (by decide) rfl) ?_
  refine kbl hR 0x100e66c#64 0x100e64c#64 0xffffffffffffffe0#64 hra c2 rfl ?_
  refine kret hR 0x100e64c#64 0x100e670#64 30#5 hra c2 (Or.inl rfl) rfl (fun b => by simp) ?_
  refine kcbz hR 0x100e670#64 0x100e688#64 .W32 false 20#5 0x18#64 (fun _ => 0#64) true hra c2 rfl
    (fun b => by rw [rW32 _ _ _ 20#5 rfl]; simp; rfl) (fun b => rfl) ?_
  -- ldp x19, x20, [sp, #0x10]; ldp x29, x30, [sp], #0x20; ret
  have ap : ∀ (x y : BitVec 64), x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat → x.toNat + 8 ≤ 2 ^ 64 →
      y.toNat + 8 ≤ 2 ^ 64 → Apart x 8 y 8 := fun x y h h1 h2 => apart_toNat h1 h2 h
  refine kldp hR 0x100e688#64 0x100e68c#64 19#5 20#5 (.Offset .sp 0x10#64) (S4 + 0x10#64)
    (fun _ => C) (fun _ => S2 + 0x38#64) hra c2 rfl rfl rfl
    (fun b => al_sp _ _ _ _ rfl a4) (fun b => ea_sp _ _ _ _)
    (fun b => rw2 b _ 8 (by omega) (by omega)) (fun b => rw2 b _ 8 (by omega) (by omega))
    (fun b => by
      simp only [setR_m, setS_m, setM_m, dM2]
      rw [read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)), read64_write64_same])
    (fun b => by simp only [setR_m, setS_m, setM_m, dM2]; rw [read64_write64_same]) ?_
  refine kldpPost hR 0x100e68c#64 0x100e690#64 29#5 30#5 0x20#64 S4
    (fun _ => S2) (fun _ => 0x100e580#64) hra c2 rfl rfl rfl (fun b => by simp) a4
    (fun b => rw2 b _ 8 (by omega) (by omega)) (fun b => rw2 b _ 8 (by omega) (by omega))
    (fun b => by
      simp only [setR_m, setS_m, setM_m, dM2]
      rw [read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)), dM1,
        read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)), read64_write64_same])
    (fun b => by
      simp only [setR_m, setS_m, setM_m, dM2]
      rw [read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)), dM1, read64_write64_same])
    ?_ (fun b _ => by rw [b4]; have := hS' b; omega)
  refine kret hR 0x100e690#64 0x100e580#64 30#5 hra c2 (Or.inl rfl) rfl (fun b => by simp) ?_
  rw [b4]
  -- memory facts for the rest
  have hrCV : ∀ b, RwN (V b).m C 4 := fun b => (hf b).wr.rwN (hrC b)
  have rC2 : ∀ b, RwN (M2 b) C 4 := fun b => by
    rw [dM2, dM1]
    exact rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (hrCV b))))
  have wst : ∀ {A : BitVec 64 → Prop} {m m' : Memory} (a : BitVec 64) (v : BitVec 64),
      Wrote A m m' → InSet A a 8 → RwN m' a 8 → Wrote A m (m'.write64 a v) :=
    fun a v w hA h => w.trans (Wrote.w64 v hA h)
  have wM2 : ∀ b, Wrote (Below SP 0xc0) (Mx b) (M2 b) := fun b => by
    rw [dM2, dM1]
    exact wst _ _ (wst _ _ (wst _ _ (wst _ _ (hf b).wr (fi _ 8 (by omega) (by omega))
      (fr b _ 8 (by omega) (by omega))) (fi _ 8 (by omega) (by omega))
      (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))) (fi _ 8 (by omega) (by omega))
      (rwN_write64 _ _ (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))))
      (fi _ 8 (by omega) (by omega))
      (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))))
  have wA2 : ∀ b, Wrote (fun x => Below S2 0x20 x ∨ ChachaPolyCt.InRange C 4 x) (V b).m (M2 b) := fun b => by
    rw [dM2, dM1]
    exact wst _ _ (wst _ _ (wst _ _ (wst _ _ (Wrote.refl _ _) (fi2 _ 8 (by omega) (by omega))
      (fr b _ 8 (by omega) (by omega))) (fi2 _ 8 (by omega) (by omega))
      (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))) (fi2 _ 8 (by omega) (by omega))
      (rwN_write64 _ _ (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))))
      (fi2 _ 8 (by omega) (by omega))
      (rwN_write64 _ _ (rwN_write64 _ _ (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))))
  have r32C : ∀ b, (M2 b).read32 C = 1#32 := fun b => by
    rw [read32_congr (P := fun x => ¬ Below SP 0xc0 x) (wM2 b).rd C
      (fun i hi => hC.not_below (inR_add hC.1 hi)), hC1 b]
  have c3 : ∀ b, Code ((M2 b).write32 C 2#32) := fun b => code_write32 _ (c2 b) (rC2 b)
  have f3 : ∀ b, FrO SP S2 (R b) ((Mx b).write32 C 2#32) ((M2 b).write32 C 2#32) := fun b =>
    FrO.keep (hf b) ok ((wA2 b).trans (Wrote.w32 2#32 (fun i hi => Or.inr (inR_add hC.1 hi)) (rC2 b)))
      (fun x hx => by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · rcases hC.2 with h | h <;> omega)
      ((wM2 b).write32_both C 2#32 (hrC b)) (c3 b)
  have a2 : (S2 &&& 0b1111#64) = 0#64 := al16' S2 (by omega)
  have u10 : (S2 + 0x10#64).toNat = S2.toNat + 0x10 := toNat_add_of S2 0x10 (by omega)
  have u18 : (S2 + 0x10#64 + 8#64).toNat = S2.toNat + 0x18 := by rw [toNat_add_of _ 8 (by omega), u10]
  have u20 : (S2 + 0x20#64).toNat = S2.toNat + 0x20 := toNat_add_of S2 0x20 (by omega)
  have u28 : (S2 + 0x20#64 + 8#64).toNat = S2.toNat + 0x28 := by rw [toNat_add_of _ 8 (by omega), u20]
  have u8 : (S2 + 8#64).toNat = S2.toNat + 8 := toNat_add_of S2 8 (by omega)
  -- mov w0, #2; the ctl 1 → 2 loop; cmp w2, #3; b.eq; mov w0, #0
  refine kpure hR _ 0x100e580#64 0x100e584#64 _ hra c2 rfl
    (fun b => ex_movz32 _ _ _ _ 0#5 rfl (by decide) 2#16 0 2#64 (by decide)) ?_
  refine onceLoop2 hR C hra (al4' C hCa) (V false).x _ (fun b => by cases b; rfl; exact hx.symm)
    (fun b => c2 b) (fun b => by simp) (fun b => by simp) (fun b => rC2 b) (fun b => r32C b)
    (fun l' => ?_)
  refine kpure hR _ 0x100e590#64 0x100e594#64 _ hra c3 rfl
    (fun b => ex_cmpi32 _ _ _ _ 2#5 (by decide) rfl 3#12) ?_
  refine kbcond hR 0x100e594#64 0x100e598#64 .EQ 0x68#64 false hra c3 rfl (fun b => by simp; decide) ?_
  refine kpure hR _ 0x100e598#64 0x100e59c#64 _ hra c3 rfl
    (fun b => ex_movz32 _ _ _ _ 0#5 rfl (by decide) 0#16 0 0#64 (by decide)) ?_
  -- ldp x19, x20, [sp, #0x10]; ldp x21, x22, [sp, #0x20]; ldp x29, x30, [sp], #0x50; ret
  have rw3 : ∀ b a n, S2.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat → RwN ((M2 b).write32 C 2#32) a n :=
    fun b a n h1 h2 => rwN_below (f3 b).rw (by omega) (by omega)
  refine kldp hR 0x100e59c#64 0x100e5a0#64 19#5 20#5 (.Offset .sp 0x10#64) (S2 + 0x10#64)
    (fun b => R b 19#5) (fun b => R b 20#5) hra c3 rfl rfl rfl
    (fun b => al_sp _ _ _ _ rfl a2) (fun b => ea_sp _ _ _ _)
    (fun b => rw3 b _ 8 (by omega) (by omega)) (fun b => rw3 b _ 8 (by omega) (by omega))
    (fun b => (f3 b).f10) (fun b => (f3 b).f18) ?_
  refine kldp hR 0x100e5a0#64 0x100e5a4#64 21#5 22#5 (.Offset .sp 0x20#64) (S2 + 0x20#64)
    (fun b => R b 21#5) (fun b => R b 22#5) hra c3 rfl rfl rfl
    (fun b => al_sp _ _ _ _ rfl a2) (fun b => ea_sp _ _ _ _)
    (fun b => rw3 b _ 8 (by omega) (by omega)) (fun b => rw3 b _ 8 (by omega) (by omega))
    (fun b => (f3 b).f20) (fun b => (f3 b).f28) ?_
  refine kldpPost hR 0x100e5a4#64 0x100e5a8#64 29#5 30#5 0x50#64 S2
    (fun b => R b 29#5) (fun b => R b 30#5) hra c3 rfl rfl rfl (fun b => by simp) a2
    (fun b => rw3 b _ 8 (by omega) (by omega))
    (fun b => rw3 b _ 8 (by omega) (by omega))
    (fun b => (f3 b).f0) (fun b => (f3 b).f8) ?_ (fun b _ => by rw [ok.back]; exact hS' b)
  rw [ok.back]
  refine kret hR 0x100e5a8#64 ret 30#5 hra c3 (Or.inl rfl) rfl (fun b => by simp [hret b]) ?_
  have key : ∀ i : BitVec 5, 18 < i.toNat → i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨
      i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 ∨ i = 31#5 := by
    decide
  refine K _ (fun b => by simp) (fun b i hi => ?_) (fun b => (f3 b).wr) rfl (fun b => c3 b)
    (fun b => by simp)
  rcases key i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (simp; done)
    | (simp; exact hhi b _ (by decide) (by decide) (by decide))


theorem hi_cases : ∀ i : BitVec 5, 18 < i.toNat → i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨
    i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 ∨ i = 31#5 := by
  decide

theorem rwN_four {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) (hn : 4 ≤ n) : RwN m a 4 :=
  fun i hi => h i (by omega)

/-- `tlMem` writes only `kcMem`'s bytes and `g_thread_local_key_created`. -/
theorem wrote_tlMem {m : Memory} {TA : BitVec 64} {Ks : List Nat} {nk : Nat} {tv : BitVec 64}
    (hp : KPre TA tlKeyAddr Ks nk tv m) (g : KGeo TA tlKeyAddr) (r : Option Nat)
    (hr : ∀ j, r = some j → j < 128) (hrKC : RwN m tlKeyCreatedAddr 4) :
    Wrote (fun x => KcSet TA tlKeyAddr x ∨ ChachaPolyCt.InRange tlKeyCreatedAddr 4 x) m (tlMem m TA r) := by
  have w := wrote_kcSet m g tlDestructorAddr r hr hp.rT (rwN_four hp.rL (by omega)) hp.rK hp.rN hp.rk
  unfold tlMem
  exact (w.mono fun x h => Or.inl h).trans
    (Wrote.w32 _ (fun i hi => Or.inr (inR_add (by decide) hi)) (w.rwN hrKC))

/-- `tlMem` on both sides of a `Wrote` off its writes. -/
theorem tlMem_both {A : BitVec 64 → Prop} {m1 m2 : Memory} (w : Wrote A m1 m2) {TA : BitVec 64}
    {Ks : List Nat} {nk : Nat} {tv : BitVec 64}
    (hp1 : KPre TA tlKeyAddr Ks nk tv m1) (hp2 : KPre TA tlKeyAddr Ks nk tv m2) (g : KGeo TA tlKeyAddr)
    (r : Option Nat) (hr : ∀ j, r = some j → j < 128) (hrKC : RwN m1 tlKeyCreatedAddr 4) :
    Wrote A (tlMem m1 TA r) (tlMem m2 TA r) := by
  have w1 := wrote_kcSet m1 g tlDestructorAddr r hr hp1.rT (rwN_four hp1.rL (by omega)) hp1.rK hp1.rN hp1.rk
  unfold tlMem
  exact (kcMem_wrote_both w TA tlKeyAddr tlDestructorAddr r hr (hp1.tv.trans hp2.tv.symm) hp1.rT
    (rwN_four hp1.rL (by omega)) hp1.rK hp1.rN hp1.rk).write32_both _ _ (w1.rwN hrKC)

/-- From `0x100e558` (`*ctl` claimed): push the cleanup record, call `thread_local_init`, then
`onceTail`. -/
theorem onceMid {E : Bool → State} (hR : Run E) {V : Bool → Vx} {SP S2 : BitVec 64}
    {R : Bool → BitVec 5 → BitVec 64} {Mx : Bool → Memory} (C ret tp tv : BitVec 64)
    (Ks : List Nat) (nk : Nat) (hnk : nk < 128)
    (hra1 : RaOut s₀ 0x100dc5c 0x100e8e4) (hra2 : RaOut s₀ 0x1006724 0x1006758)
    (ok : SPo SP S2) (hS' : ∀ b, SP.toNat ≤ (s₀ b).sp.toNat)
    (hsp : ∀ b, (V b).sp = S2) (hf : ∀ b, FrO SP S2 (R b) (Mx b) (V b).m)
    (hhi : ∀ b (i : BitVec 5), 22 < i.toNat → i ≠ 29#5 → i ≠ 30#5 → (V b).r i = R b i)
    (hret : ∀ b, R b 30#5 = ret) (hx : (V false).x = (V true).x)
    (h19 : ∀ b, (V b).r 19#5 = C) (h22 : ∀ b, (V b).r 22#5 = 0x1006724#64)
    (h29 : ∀ b, (V b).r 29#5 = S2)
    (htp : ∀ b, (E b).tpidrEl0 = tp) (g : KGeo (tsdPtrAddr tp) tlKeyAddr)
    (hTA : OffS SP 0xc0 (tsdPtrAddr tp) 8) (hK0 : OffS SP 0xc0 tlKeyAddr 4)
    (hKB : OffS SP 0xc0 keyLockAddr 0x43c) (hKC : OffS SP 0xc0 tlKeyCreatedAddr 4)
    (hC : OffS SP 0xc0 C 4) (hCa : C.toNat % 4 = 0)
    (hCk : ∀ a, ChachaPolyCt.InRange C 4 a →
      ¬ (KcSet (tsdPtrAddr tp) tlKeyAddr a ∨ ChachaPolyCt.InRange tlKeyCreatedAddr 4 a))
    (hrC : ∀ b, RwN (Mx b) C 4) (hC1 : ∀ b, (Mx b).read32 C = 1#32)
    (hrKC : ∀ b, RwN (Mx b) tlKeyCreatedAddr 4)
    (hp : ∀ b, KPre (tsdPtrAddr tp) tlKeyAddr Ks nk tv (Mx b))
    (K : ∀ W : Bool → Vx, (∀ b, (W b).sp = SP) →
      (∀ b (i : BitVec 5), 18 < i.toNat → (W b).r i = R b i) →
      (∀ b, Wrote (Below SP 0xc0)
        ((tlMem (Mx b) (tsdPtrAddr tp) (ffrom Ks nk 0)).write32 C 2#32) (W b).m) →
      (W false).x = (W true).x → (∀ b, Code (W b).m) → (∀ b, (W b).r 0#5 = 0#64) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100e558#64) Q := by
  have t := ok.t; have g0 := ok.ge; have al := ok.al
  have hc : ∀ b, Code (V b).m := fun b => (hf b).code
  have u38 : (S2 + 0x38#64).toNat = S2.toNat + 0x38 := toNat_add_of S2 0x38 (by omega)
  have u40 : (S2 + 0x38#64 + 8#64).toNat = S2.toNat + 0x40 := by
    rw [toNat_add_of _ 8 (by omega), u38]
  have fr : ∀ b (a : BitVec 64) (n : Nat), S2.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat →
      RwN (V b).m a n := fun b a n h1 h2 => rwN_below (hf b).rw (by omega) h2
  -- add x20, sp, #0x38; mov x2, x19; mov x0, x20; nop; adr x1, cleanup; bl _pthread_cleanup_push
  refine kpure hR _ 0x100e558#64 0x100e55c#64 _ hra1 hc rfl
    (fun b => ex_addsp _ _ _ _ 20#5 rfl (by decide) 0x38#12 (S2 + 0x38#64) (by rw [hsp b]; rfl)) ?_
  refine kpure hR _ 0x100e55c#64 0x100e560#64 _ hra1 hc rfl
    (fun b => ex_mov64 _ _ _ _ 2#5 19#5 rfl (by decide) rfl) ?_
  refine kpure hR _ 0x100e560#64 0x100e564#64 _ hra1 hc rfl
    (fun b => ex_mov64 _ _ _ _ 0#5 20#5 rfl (by decide) rfl) ?_
  refine knop hR 0x100e564#64 0x100e568#64 hra1 hc rfl ?_
  refine kpure hR _ 0x100e568#64 0x100e56c#64 _ hra1 hc rfl
    (fun b => ex_adr _ _ _ _ 1#5 rfl (by decide) false 0xffffffffffffff74#64 0x100e4dc#64 (by decide)) ?_
  refine kbl hR 0x100e56c#64 0x100e650#64 0xe4#64 hra1 hc rfl ?_
  -- stp x1, x2, [x0]; b; ret
  refine kstp hR 0x100e650#64 0x100e654#64 (.gpr 1#5) (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)
    (S2 + 0x38#64) (fun _ => 0x100e4dc#64) (fun _ => C) hra1 hc rfl (fun b => al_gpr _ _ _ _ ⟨_, rfl⟩)
    (fun b => by rw [ea_off (hn := (rfl : (0#5 == 31#5) = false))]; simp)
    (fun b => fr b _ 8 (by omega) (by omega)) (fun b => fr b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 1#5 rfl]; simp) (fun b => by rw [r64 _ _ _ 2#5 rfl]; simp [h19 b]) ?_
  obtain ⟨M1, hM1⟩ : ∃ M1 : Bool → Memory, M1 = fun b =>
      ((V b).m.write64 (S2 + 0x38#64) 0x100e4dc#64).write64 (S2 + 0x38#64 + 8#64) C := ⟨_, rfl⟩
  have eM1 : ∀ b, ((V b).m.write64 (S2 + 0x38#64) 0x100e4dc#64).write64 (S2 + 0x38#64 + 8#64) C = M1 b :=
    fun b => by rw [hM1]
  simp only [setR_m, eM1]
  have c1 : ∀ b, Code (M1 b) := fun b => by
    rw [← eM1]
    exact code_write64 _ (code_write64 _ (hc b) (fr b _ 8 (by omega) (by omega)))
      (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))
  have w1 : ∀ b, Wrote (Below SP 0x20) (V b).m (M1 b) := fun b => by
    rw [← eM1]
    exact (Wrote.w64 _ (inset_below (by omega) (by omega)) (fr b _ 8 (by omega) (by omega))).trans
      (Wrote.w64 _ (inset_below (by omega) (by omega)) (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega))))
  have f1 : ∀ b, FrO SP S2 (R b) (Mx b) (M1 b) := fun b =>
    FrO.keep (hf b) ok (w1 b) (fun x hx => Or.inr (by unfold Below at hx; omega))
      ((hf b).wr.trans ((w1 b).mono fun x hx => by unfold Below at *; omega)) (c1 b)
  refine kb hR 0x100e654#64 0x100e64c#64 0xfffffffffffffff8#64 hra1 c1 rfl ?_
  refine kret hR 0x100e64c#64 0x100e570#64 30#5 hra1 c1 (Or.inl rfl) rfl (fun b => by simp) ?_
  -- blr x22: thread_local_init
  refine kblr hR 0x100e570#64 0x1006724#64 22#5 hra1 c1 rfl rfl (fun b => by simp [h22 b]) ?_
  have hr : ∀ j, ffrom Ks nk 0 = some j → j < 128 := fun j h => ffrom_lt Ks nk 0 j h
  have hp1 : ∀ b, KPre (tsdPtrAddr tp) tlKeyAddr Ks nk tv (M1 b) := fun b =>
    (hp b).wrote g (f1 b).wr (kcSet_off hTA hK0 hKB)
  have hrKC1 : ∀ b, RwN (M1 b) tlKeyCreatedAddr 4 := fun b => (f1 b).wr.rwN (hrKC b)
  have mo : ∀ {a : BitVec 64} {n : Nat}, OffS SP 0xc0 a n → OffS S2 0x70 a n := fun h => h.mono t (by omega)
  refine tlInitSeg hR S2 0x100e574#64 tp tv Ks nk hnk hra1 hra2 (fun b => by simp [hsp b])
    (by omega) (by omega) (fun b a h => (f1 b).rw a (by unfold Below at *; omega)) c1 hx
    (fun b => by simp) htp g (mo hTA) (mo hK0) (mo hKB) (mo hKC) hrKC1 hp1
    (fun W hW hWr hWm hWx hWc => ?_)
  -- after thread_local_init
  have wT : ∀ b, Wrote (fun x => KcSet (tsdPtrAddr tp) tlKeyAddr x ∨ ChachaPolyCt.InRange tlKeyCreatedAddr 4 x)
      (Mx b) (tlMem (Mx b) (tsdPtrAddr tp) (ffrom Ks nk 0)) := fun b =>
    wrote_tlMem (hp b) g _ hr (hrKC b)
  have fT : ∀ b, FrO SP S2 (R b) (tlMem (Mx b) (tsdPtrAddr tp) (ffrom Ks nk 0)) (W b).m := fun b =>
    FrO.keep (f1 b) ok
      (((wrote_tlMem (hp1 b) g _ hr (hrKC1 b)).mono fun x h => Or.inl h).trans
        ((hWm b).mono fun x h => Or.inr h))
      (fun x hx => by
        rcases hx with (h | h) | h
        · have := kcSet_off hTA hK0 hKB x
          exact Decidable.byContradiction fun hh => this ⟨by omega, by omega⟩ h
        · have := hKC.not_below h
          exact Decidable.byContradiction fun hh => this ⟨by omega, by omega⟩
        · unfold Below at h; omega)
      ((tlMem_both (f1 b).wr (hp b) (hp1 b) g _ hr (hrKC b)).trans
        ((hWm b).mono fun x hx => by unfold Below at *; omega)) (hWc b)
  refine onceTail hR C ret hra1 ok hS' hW fT (fun b i h1 h2 h3 => ?_) hret hWx
    (fun b => by rw [hWr b 19#5 (by decide)]; simp [h19 b])
    (fun b => by rw [hWr b 20#5 (by decide)]; simp)
    (fun b => by rw [hWr b 29#5 (by decide)]; simp [h29 b]) hC hCa
    (fun b => (wT b).rwN (hrC b))
    (fun b => by
      rw [read32_congr (P := fun x => ¬ (KcSet (tsdPtrAddr tp) tlKeyAddr x ∨
        ChachaPolyCt.InRange tlKeyCreatedAddr 4 x)) (wT b).rd C
        (fun i hi => hCk _ (inR_add hC.1 hi)), hC1 b]) K
  rw [hWr b i (by omega)]
  rcases hi_cases i (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert h1 h2 h3; decide)
    | (simp; exact hhi b _ (by decide) (by decide) (by decide))

end Q790

end
end

section
section
/-!
# q790: `pthread_once` on a fresh control word, from its entry to its return
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- `__pthread_once_full`'s prologue stores make its frame. -/
theorem frO_init {SP S2 : BitVec 64} (ok : SPo SP S2) {m : Memory} (R : BitVec 5 → BitVec 64)
    (hrw : ∀ a, Below SP 0xc0 a → IsRw m a) (hc : Code m) :
    FrO SP S2 R m ((((((m.write64 S2 (R 29#5)).write64 (S2 + 8#64) (R 30#5)).write64 (S2 + 0x10#64)
      (R 19#5)).write64 (S2 + 0x10#64 + 8#64) (R 20#5)).write64 (S2 + 0x20#64) (R 21#5)).write64
      (S2 + 0x20#64 + 8#64) (R 22#5)) := by
  have t := ok.t; have g0 := ok.ge
  have u8 : (S2 + 8#64).toNat = S2.toNat + 8 := toNat_add_of S2 8 (by omega)
  have u10 : (S2 + 0x10#64).toNat = S2.toNat + 0x10 := toNat_add_of S2 0x10 (by omega)
  have u18 : (S2 + 0x10#64 + 8#64).toNat = S2.toNat + 0x18 := by rw [toNat_add_of _ 8 (by omega), u10]
  have u20 : (S2 + 0x20#64).toNat = S2.toNat + 0x20 := toNat_add_of S2 0x20 (by omega)
  have u28 : (S2 + 0x20#64 + 8#64).toNat = S2.toNat + 0x28 := by rw [toNat_add_of _ 8 (by omega), u20]
  have fr : ∀ (m' : Memory) (a : BitVec 64), (∀ x, Below SP 0xc0 x → IsRw m' x) →
      S2.toNat ≤ a.toNat → a.toNat + 8 ≤ SP.toNat → RwN m' a 8 :=
    fun m' a h h1 h2 => rwN_below h (by omega) h2
  have fi : ∀ (a : BitVec 64), S2.toNat ≤ a.toNat → a.toNat + 8 ≤ SP.toNat → InSet (Below SP 0xc0) a 8 :=
    fun a h1 h2 => inset_below (by omega) h2
  have step : ∀ (m1 m2 : Memory) (a v : BitVec 64), Wrote (Below SP 0xc0) m m1 → Code m1 →
      m2 = m1.write64 a v → S2.toNat ≤ a.toNat → a.toNat + 8 ≤ SP.toNat →
      Wrote (Below SP 0xc0) m m2 ∧ Code m2 := by
    intro m1 m2 a v w c e h1 h2
    have r : RwN m1 a 8 := fr m1 a (fun x hx => w.isRw (hrw x hx)) h1 h2
    subst e
    exact ⟨w.trans (Wrote.w64 v (fi a h1 h2) r), code_write64 _ c r⟩
  obtain ⟨w1, c1⟩ := step _ _ S2 (R 29#5) (Wrote.refl _ _) hc rfl (by omega) (by omega)
  obtain ⟨w2, c2⟩ := step _ _ (S2 + 8#64) (R 30#5) w1 c1 rfl (by omega) (by omega)
  obtain ⟨w3, c3⟩ := step _ _ (S2 + 0x10#64) (R 19#5) w2 c2 rfl (by omega) (by omega)
  obtain ⟨w4, c4⟩ := step _ _ (S2 + 0x10#64 + 8#64) (R 20#5) w3 c3 rfl (by omega) (by omega)
  obtain ⟨w5, c5⟩ := step _ _ (S2 + 0x20#64) (R 21#5) w4 c4 rfl (by omega) (by omega)
  obtain ⟨w6, c6⟩ := step _ _ (S2 + 0x20#64 + 8#64) (R 22#5) w5 c5 rfl (by omega) (by omega)
  have ap : ∀ (x y : BitVec 64), x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat → x.toNat + 8 ≤ 2 ^ 64 →
      y.toNat + 8 ≤ 2 ^ 64 → Apart x 8 y 8 := fun x y h h1 h2 => apart_toNat h1 h2 h
  refine ⟨w6, fun a ha => w6.isRw (hrw a ha), c6, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat (first
      | rw [read64_write64_same]
      | rw [read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega))])


/-- `pthread_once(C, thread_local_init)` with `*C = 0`, from `0x100e630` to its return `ret`. -/
theorem onceFull {E : Bool → State} (hR : Run E) {V : Bool → Vx} {SP S2 : BitVec 64}
    (C ret tp tv : BitVec 64) (Ks : List Nat) (nk : Nat) (hnk : nk < 128)
    (hra1 : RaOut s₀ 0x100dc5c 0x100e8e4) (hra2 : RaOut s₀ 0x1006724 0x1006758)
    (ok : SPo SP S2) (hS' : ∀ b, SP.toNat ≤ (s₀ b).sp.toNat)
    (hsp : ∀ b, (V b).sp = SP) (hstk : ∀ b a, Below SP 0xc0 a → IsRw (V b).m a)
    (hc : ∀ b, Code (V b).m) (hx : (V false).x = (V true).x)
    (h0 : ∀ b, (V b).r 0#5 = C) (h1 : ∀ b, (V b).r 1#5 = 0x1006724#64) (hret : ∀ b, (V b).r 30#5 = ret)
    (htp : ∀ b, (E b).tpidrEl0 = tp) (g : KGeo (tsdPtrAddr tp) tlKeyAddr)
    (hTA : OffS SP 0xc0 (tsdPtrAddr tp) 8) (hK0 : OffS SP 0xc0 tlKeyAddr 4)
    (hKB : OffS SP 0xc0 keyLockAddr 0x43c) (hKC : OffS SP 0xc0 tlKeyCreatedAddr 4)
    (hC : OffS SP 0xc0 C 4) (hCa : C.toNat % 4 = 0)
    (hCk : ∀ a, ChachaPolyCt.InRange C 4 a →
      ¬ (KcSet (tsdPtrAddr tp) tlKeyAddr a ∨ ChachaPolyCt.InRange tlKeyCreatedAddr 4 a))
    (hrC : ∀ b, RwN (V b).m C 4) (hC0 : ∀ b, (V b).m.read32 C = 0#32)
    (hrKC : ∀ b, RwN (V b).m tlKeyCreatedAddr 4)
    (hp : ∀ b, KPre (tsdPtrAddr tp) tlKeyAddr Ks nk tv (V b).m)
    (K : ∀ W : Bool → Vx, (∀ b, (W b).sp = SP) →
      (∀ b (i : BitVec 5), 18 < i.toNat → (W b).r i = (V b).r i) →
      (∀ b, Wrote (Below SP 0xc0)
        ((tlMem ((V b).m.write32 C 1#32) (tsdPtrAddr tp) (ffrom Ks nk 0)).write32 C 2#32) (W b).m) →
      (W false).x = (W true).x → (∀ b, Code (W b).m) → (∀ b, (W b).r 0#5 = 0#64) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100e630#64) Q := by
  have t := ok.t; have g0 := ok.ge; have al := ok.al
  have hS2 : SP + 0xffffffffffffffb0#64 = S2 := ok.s2.symm
  have a0 : (SP &&& 0b1111#64) = 0#64 := al16' SP al
  have a2 : (S2 &&& 0b1111#64) = 0#64 := al16' S2 (by omega)
  have u8 : (S2 + 8#64).toNat = S2.toNat + 8 := toNat_add_of S2 8 (by omega)
  have u10 : (S2 + 0x10#64).toNat = S2.toNat + 0x10 := toNat_add_of S2 0x10 (by omega)
  have u18 : (S2 + 0x10#64 + 8#64).toNat = S2.toNat + 0x18 := by rw [toNat_add_of _ 8 (by omega), u10]
  have u20 : (S2 + 0x20#64).toNat = S2.toNat + 0x20 := toNat_add_of S2 0x20 (by omega)
  have u28 : (S2 + 0x20#64 + 8#64).toNat = S2.toNat + 0x28 := by rw [toNat_add_of _ 8 (by omega), u20]
  have fr : ∀ b (a : BitVec 64) (n : Nat), S2.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat →
      RwN (V b).m a n := fun b a n h1 h2 => rwN_below (hstk b) (by omega) h2
  have fi : ∀ (a : BitVec 64) (n : Nat), S2.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat →
      InSet (Below SP 0xc0) a n := fun a n h1 h2 => inset_below (by omega) h2
  -- ldr w2, [x0]; cmp w2, #2; b.eq; b __pthread_once_full
  refine kldr hR 0x100e630#64 0x100e634#64 .W32 .W32 2#5 (.Offset (.gpr 0#5) 0#64) C (fun _ => 0#64)
    hra1 hc rfl rfl (fun b => al_gpr _ _ _ _ ⟨0, rfl⟩) (fun b => by rw [ea_off _ _ _ _ _ rfl]; simp [h0 b])
    (fun b => canRead_rw (hrC b)) (fun b => by simp [ldVal, Mem.readSized, hC0 b]) ?_
  refine kpure hR _ 0x100e634#64 0x100e638#64 _ hra1 hc rfl
    (fun b => ex_cmpi32 _ _ _ _ 2#5 (by decide) rfl 2#12) ?_
  refine kbcond hR 0x100e638#64 0x100e63c#64 .EQ 8#64 false hra1 hc rfl (fun b => by simp; decide) ?_
  refine kb hR 0x100e63c#64 0x100e528#64 0xfffffffffffffeec#64 hra1 hc rfl ?_
  -- stp x29, x30, [sp, #-0x50]!; mov x29, sp
  refine kstpPre hR 0x100e528#64 0x100e52c#64 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffb0#64 SP
    (fun b => (V b).r 29#5) (fun b => (V b).r 30#5) hra1 hc rfl (fun b => by simp [hsp b]) a0
    (fun b => by rw [hS2]; exact fr b _ 8 (by omega) (by omega))
    (fun b => by rw [hS2]; exact fr b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 29#5 rfl]; simp) (fun b => by rw [r64 _ _ _ 30#5 rfl]; simp) ?_
    (fun b _ => by rw [hS2]; have := hS' b; omega)
  rw [hS2]
  simp only [setR_m, setF_m]
  obtain ⟨P1, hP1⟩ : ∃ P1 : Bool → Memory, P1 = fun b =>
      ((V b).m.write64 S2 ((V b).r 29#5)).write64 (S2 + 8#64) ((V b).r 30#5) := ⟨_, rfl⟩
  have eP1 : ∀ b, ((V b).m.write64 S2 ((V b).r 29#5)).write64 (S2 + 8#64) ((V b).r 30#5) = P1 b :=
    fun b => by rw [hP1]
  simp only [eP1]
  have r1 : ∀ b (a : BitVec 64) (n : Nat), S2.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat → RwN (P1 b) a n :=
    fun b a n h1 h2 => by rw [← eP1]; exact rwN_write64 _ _ (rwN_write64 _ _ (fr b a n h1 h2))
  have c1 : ∀ b, Code (P1 b) := fun b => by
    rw [← eP1]
    exact code_write64 _ (code_write64 _ (hc b) (fr b _ 8 (by omega) (by omega)))
      (rwN_write64 _ _ (fr b _ 8 (by omega) (by omega)))
  refine kpure hR _ 0x100e52c#64 0x100e530#64 _ hra1 c1 rfl
    (fun b => ex_addsp _ _ _ _ 29#5 rfl (by decide) 0#12 S2 (by simp)) ?_
  -- stp x19, x20, [sp, #0x10]; mov x19, x0; mov w20, #1
  refine kstp hR 0x100e530#64 0x100e534#64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)
    (S2 + 0x10#64) (fun b => (V b).r 19#5) (fun b => (V b).r 20#5) hra1 c1 rfl
    (fun b => al_sp _ _ _ _ rfl a2) (fun b => ea_sp _ _ _ _)
    (fun b => r1 b _ 8 (by omega) (by omega)) (fun b => r1 b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 19#5 rfl]; simp) (fun b => by rw [r64 _ _ _ 20#5 rfl]; simp) ?_
  simp only [setR_m, setS_m, setM_m]
  obtain ⟨P2, hP2⟩ : ∃ P2 : Bool → Memory, P2 = fun b =>
      ((P1 b).write64 (S2 + 0x10#64) ((V b).r 19#5)).write64 (S2 + 0x10#64 + 8#64) ((V b).r 20#5) :=
    ⟨_, rfl⟩
  have eP2 : ∀ b, ((P1 b).write64 (S2 + 0x10#64) ((V b).r 19#5)).write64 (S2 + 0x10#64 + 8#64)
      ((V b).r 20#5) = P2 b := fun b => by rw [hP2]
  simp only [eP2]
  have r2 : ∀ b (a : BitVec 64) (n : Nat), S2.toNat ≤ a.toNat → a.toNat + n ≤ SP.toNat → RwN (P2 b) a n :=
    fun b a n h1 h2 => by rw [← eP2]; exact rwN_write64 _ _ (rwN_write64 _ _ (r1 b a n h1 h2))
  have c2 : ∀ b, Code (P2 b) := fun b => by
    rw [← eP2]
    exact code_write64 _ (code_write64 _ (c1 b) (r1 b _ 8 (by omega) (by omega)))
      (rwN_write64 _ _ (r1 b _ 8 (by omega) (by omega)))
  refine kpure hR _ 0x100e534#64 0x100e538#64 _ hra1 c2 rfl
    (fun b => ex_mov64 _ _ _ _ 19#5 0#5 rfl (by decide) rfl) ?_
  refine kpure hR _ 0x100e538#64 0x100e53c#64 _ hra1 c2 rfl
    (fun b => ex_movz32 _ _ _ _ 20#5 rfl (by decide) 1#16 0 1#64 (by decide)) ?_
  -- stp x21, x22, [sp, #0x20]; mov x22, x1; mov w21, #3
  refine kstp hR 0x100e53c#64 0x100e540#64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)
    (S2 + 0x20#64) (fun b => (V b).r 21#5) (fun b => (V b).r 22#5) hra1 c2 rfl
    (fun b => al_sp _ _ _ _ rfl a2) (fun b => ea_sp _ _ _ _)
    (fun b => r2 b _ 8 (by omega) (by omega)) (fun b => r2 b _ 8 (by omega) (by omega))
    (fun b => by rw [r64 _ _ _ 21#5 rfl]; simp) (fun b => by rw [r64 _ _ _ 22#5 rfl]; simp) ?_
  simp only [setR_m, setS_m, setM_m]
  have f3 := fun b => frO_init ok (V b).r (hstk b) (hc b)
  obtain ⟨P3, hP3⟩ : ∃ P3 : Bool → Memory, P3 = fun b =>
      ((P2 b).write64 (S2 + 0x20#64) ((V b).r 21#5)).write64 (S2 + 0x20#64 + 8#64) ((V b).r 22#5) :=
    ⟨_, rfl⟩
  have eP3 : ∀ b, ((P2 b).write64 (S2 + 0x20#64) ((V b).r 21#5)).write64 (S2 + 0x20#64 + 8#64)
      ((V b).r 22#5) = P3 b := fun b => by rw [hP3]
  simp only [eP3]
  have fP : ∀ b, FrO SP S2 (V b).r (V b).m (P3 b) := fun b => by
    rw [← eP3, ← eP2, ← eP1]; exact f3 b
  refine kpure hR _ 0x100e540#64 0x100e544#64 _ hra1 (fun b => (fP b).code) rfl
    (fun b => ex_mov64 _ _ _ _ 22#5 1#5 rfl (by decide) rfl) ?_
  refine kpure hR _ 0x100e544#64 0x100e548#64 _ hra1 (fun b => (fP b).code) rfl
    (fun b => ex_movz32 _ _ _ _ 21#5 rfl (by decide) 3#16 0 3#64 (by decide)) ?_
  -- claim `*C`: 0 → 1
  have nbC : ∀ i, i < 4 → ¬ Below SP 0xc0 (C + BitVec.ofNat 64 i) := fun i hi =>
    hC.not_below (inR_add hC.1 hi)
  have rC3 : ∀ b, RwN (P3 b) C 4 := fun b => (fP b).wr.rwN (hrC b)
  refine onceLoop1 hR C hra1 (al4' C hCa) (V false).x _ (fun b => by cases b; rfl; exact hx.symm)
    (fun b => (fP b).code) (fun b => by simp [h0 b]) (fun b => by simp) (fun b => rC3 b)
    (fun b => by
      show (P3 b).read32 C = 0#32
      rw [read32_congr (P := fun x => ¬ Below SP 0xc0 x) (fP b).wr.rd C nbC, hC0 b])
    (fun l' => ?_)
  have hA : ∀ a, ChachaPolyCt.InRange C 4 a → ¬ KcSet (tsdPtrAddr tp) tlKeyAddr a :=
    fun a h h' => hCk a h (Or.inl h')
  have wC : ∀ b, Wrote (ChachaPolyCt.InRange C 4) (V b).m ((V b).m.write32 C 1#32) := fun b =>
    Wrote.w32 _ (fun i hi => inR_add hC.1 hi) (hrC b)
  have fM : ∀ b, FrO SP S2 (V b).r ((V b).m.write32 C 1#32) ((P3 b).write32 C 1#32) := fun b =>
    FrO.keep (fP b) ok (Wrote.w32 _ (fun i hi => inR_add hC.1 hi) (rC3 b))
      (fun x hx => by
        have := hC.not_below hx
        exact Decidable.byContradiction fun hh => this ⟨by omega, by omega⟩)
      ((fP b).wr.write32_both C 1#32 (hrC b)) (code_write32 _ (fP b).code (rC3 b))
  have key := hi_cases
  refine onceMid hR C ret tp tv Ks nk hnk hra1 hra2 ok hS' (fun b => by simp) fM
    (fun b i h1 h2 h3 => ?_) hret (by rfl) (fun b => by simp [h0 b]) (fun b => by simp [h1 b])
    (fun b => by simp) htp g hTA hK0 hKB hKC hC hCa hCk (fun b => rwN_write32 _ _ (hrC b))
    (fun b => read32_write32_same _ _ _) (fun b => rwN_write32 _ _ (hrKC b))
    (fun b => (hp b).wrote g (wC b) hA) K
  rcases key i (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert h1 h2 h3; decide)
    | simp

end Q790

end
end

section
section
/-! # q790: `pthread_key_create` (`PthreadOk.keyCreate`) -/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

theorem returnSites_kc : returnSites keyCreateAddr = [0x1006740#64] := by
  decide +kernel

/-- A state in the canonical form. -/
def vx0 (s : State) : Vx := ⟨s.regs.regs, s.sp, s.pstate, s.mem, s.exclFails⟩

theorem keyCreateOk (k : State → State) :
    PlainCall (kernelProgram k) keyCreateAddr
      (fun p => pthShape 2 ((p.arg.a0, 4) :: keyOuts p.arg.tp) p)
      (fun p s => s.tpidrEl0 = p.arg.tp ∧ KeysReady p.sec s ∧
        (∀ a, InRange p.arg.a0 4 a → ¬ KeyBytes a ∧ ¬ p.sec.mem a ∧
          ¬ InRange (tsdPtrAddr p.arg.tp) 8 a))
      pthSecOut
      (fun p s₀ s => KeyCreated p.arg.a0 p.arg.a1 s₀ s) := by
  refine pth_call fun p E hpc gE himg hpre hlow => ?_
  obtain ⟨lreg, -, -, -, -, -, lmem, lsp, -, -, -, -, lexcl, -, -⟩ := hlow
  have hR : Run E := ⟨fun b => (gE b).2.1, fun b => (gE b).2.2⟩
  have hP := fun b => (hpre b).2.2.2.1
  have hq := fun b => (hpre b).2.2.2.2
  obtain ⟨TA, hTA⟩ : ∃ TA, TA = tsdPtrAddr p.arg.tp := ⟨_, rfl⟩
  obtain ⟨SP, hSP⟩ : ∃ SP, SP = (E false).sp := ⟨_, rfl⟩
  obtain ⟨ret, hret⟩ : ∃ ret, ret = (E false).regs.read 30 := ⟨_, rfl⟩
  have hsp : ∀ b, (E b).sp = SP := by intro b; cases b; exact hSP.symm; rw [hSP]; exact lsp.symm
  have h30 : ∀ b, (E b).regs.read 30 = ret := by
    intro b; cases b
    · exact hret.symm
    · rw [hret]; exact (lreg 30 (hP false).2.2.2.2.2.1).symm
  have htp : ∀ b, (E b).tpidrEl0 = p.arg.tp := fun b => (hq b).1
  have hk : ∀ b, KeysReady p.sec (E b) := fun b => (hq b).2.1
  have hk1 : ∀ b a, KeyBytes a ∨ InRange TA 8 a → IsRw (E b).mem a ∧ ¬ p.sec.mem a := fun b a ha =>
    (hk b).1 a (by rw [htp b, ← hTA]; exact ha)
  have hst : ∀ b, StackOk p.stackLo 1024 (E b) := fun b => (hP b).2.2.2.2.2.2.2.2.2.2.2
  have hbnd : ∀ x ∈ (p.arg.a0, 4) :: keyOuts p.arg.tp, x.1.toNat + x.2 ≤ 2 ^ 64 := fun x hx =>
    ((hP false).2.2.2.2.2.2.1 x (by simpa [pthShape] using hx)).2
  have hrwo : ∀ b, ∀ x ∈ (p.arg.a0, 4) :: keyOuts p.arg.tp, ∀ a, InBuf x a → IsRw (E b).mem a :=
    fun b x hx => (hP b).2.2.2.2.2.2.2.2.1 x (by simpa [pthShape] using hx)
  have hns : ∀ b, ∀ x ∈ (p.arg.a0, 4) :: keyOuts p.arg.tp, ∀ a, InBuf x a →
      ¬ stackBelow p.stackLo (E b).sp a :=
    fun b x hx => (hP b).2.2.2.2.2.2.2.2.2.1 x (by simpa [pthShape] using hx)
  have mK0 : (p.arg.a0, 4) ∈ (p.arg.a0, 4) :: keyOuts p.arg.tp := by simp
  have mk' : (keysAddr, 1024) ∈ (p.arg.a0, 4) :: keyOuts p.arg.tp := by simp [keyOuts]
  have mN : (nextKeyAddr, 4) ∈ (p.arg.a0, 4) :: keyOuts p.arg.tp := by simp [keyOuts]
  have mL : (keyLockAddr, 56) ∈ (p.arg.a0, 4) :: keyOuts p.arg.tp := by simp [keyOuts]
  have mT : (TA, 8) ∈ (p.arg.a0, 4) :: keyOuts p.arg.tp := by simp [keyOuts, hTA]
  have bK0 := hbnd _ mK0; have bT := hbnd _ mT
  simp only at bK0 bT
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have tk : keysAddr.toNat = 0x1011a18 := rfl
  -- the stack
  have hal : SP.toNat % 16 = 0 := by rw [← hsp false]; exact (hpre false).2.1
  have hlo : p.stackLo.toNat + 1024 ≤ SP.toNat := by rw [← hsp false]; exact (hst false).1
  have hbs : ∀ b a, Below SP 0x60 a → stackBelow p.stackLo (E b).sp a := fun b a ha => by
    rw [hsp b]; exact ⟨by have := ha.1; omega, ha.2⟩
  have hstk : ∀ b a, Below SP 0x60 a → IsRw (E b).mem a := fun b a ha => ((hst b).2.2 a (hbs b a ha)).1
  have ost : ∀ x ∈ (p.arg.a0, 4) :: keyOuts p.arg.tp, 0 < x.2 → OffStk SP x.1 x.2 := fun x hx h0 =>
    offStk_of (lo := p.stackLo) (hbnd x hx) h0 (by omega) (fun a ha => by rw [← hsp false]; exact hns false x hx a ha)
  -- the key machinery agrees in the two runs
  have hsame : ∀ b a, KeyBytes a ∨ InRange TA 8 a → (E b).mem.read8 a = (E false).mem.read8 a := by
    intro b a ha; cases b
    · rfl
    · exact (lmem a (hk1 false a ha).2).symm
  have kNK : ∀ i, i < 4 → KeyBytes (nextKeyAddr + BitVec.ofNat 64 i) ∨
      InRange TA 8 (nextKeyAddr + BitVec.ofNat 64 i) :=
    fun i hi => Or.inl (Or.inr (Or.inl (inR_add (by rw [tN]; omega) hi)))
  have kks : ∀ j, j < 128 → ∀ i, i < 8 → KeyBytes (keysAddr + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) ∨
      InRange TA 8 (keysAddr + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
    intro j hj i hi
    refine Or.inl (Or.inl (inR_of ?_ ?_)) <;> rw [toNat_add_of _ _ (by rw [tkj j hj]; omega), tkj j hj, tk] <;>
      omega
  obtain ⟨Ks, hKs⟩ : ∃ Ks, Ks = keysOf (E false).mem := ⟨_, rfl⟩
  obtain ⟨nk, hnk'⟩ : ∃ nk, nk = readLe (E false).mem nextKeyAddr 4 := ⟨_, rfl⟩
  obtain ⟨tv, htv'⟩ : ∃ tv, tv = (E false).mem.read64 TA := ⟨_, rfl⟩
  have hnk : nk < 128 := by rw [hnk']; exact (hk false).2.2.2.1
  have hff : ∀ b, firstFreeKey (keysOf (E b).mem) (readLe (E b).mem nextKeyAddr 4) = ffrom Ks nk 0 := by
    intro b
    rw [ffrom_zero, hKs, hnk', keysOf_congr (m2 := (E false).mem) (fun a ha => hsame b a (Or.inl (Or.inl ha))),
      readLe_4, readLe_4, read32_congr (fun a ha => hsame b a ha) nextKeyAddr kNK]
  have htv : ∀ b, (E b).mem.read64 TA = tv := fun b => by
    rw [htv', read64_congr (fun a ha => hsame b a ha) TA (fun i hi => Or.inr (inR_add bT hi))]
  have hN : ∀ b, (E b).mem.read32 nextKeyAddr = BitVec.ofNat 32 nk := fun b => by
    rw [read32_congr (fun a ha => hsame b a ha) nextKeyAddr kNK, hnk', readLe_4]
    apply BitVec.eq_of_toNat_eq; simp
  have hks : ∀ b j, j < 128 → ((E b).mem.read64 (keysAddr + BitVec.ofNat 64 (8 * j))).toNat = Ks.getD j 0 :=
    fun b j hj => by
      rw [hKs, keysOf_getD _ j hj, read64_congr (fun a ha => hsame b a ha) _ (kks j hj)]
  have hz : ∀ b, ∀ i < 56, (E b).mem.read8 (keyLockAddr + BitVec.ofNat 64 i) = 0#8 := fun b => (hk b).2.2.1
  -- geometry
  have g : KGeo TA p.arg.a0 := ⟨bT, bK0,
    offKeys_of bT (by decide) (fun a ha => (hk false).2.1 a (by rw [htp false, ← hTA]; exact ha)),
    offKeys_of bK0 (by decide) (fun a ha => ((hq false).2.2 a ha).1),
    inter_of bK0 (by decide) (by decide) bT (fun a ha => by rw [hTA]; exact ((hq false).2.2 a ha).2.2)⟩
  have rwo : ∀ b x, x ∈ (p.arg.a0, 4) :: keyOuts p.arg.tp → RwN (E b).mem x.1 x.2 := fun b x hx i hi =>
    hrwo b x hx _ (inR_add (hbnd x hx) hi)
  have hra : RaOut E 0x100dc5c 0x100e8e4 := fun b => by
    have := (hpre b).2.2.1
    rw [returnSites_kc] at this
    simp only [List.mem_singleton] at this
    rw [this]; left; decide
  refine reach_congr (S := fun b => mk (E b) (vx0 (E b)) 0x100dc5c#64)
    (funext fun b => by rw [show (0x100dc5c#64 : BitVec 64) = (E b).pc from (hpc b).symm]; rfl) ?_
  refine kcSeg hR SP ret p.arg.a0 p.arg.a1 p.arg.tp tv Ks nk hnk hra hsp hal (by omega) hstk
    (fun b => (gE b).1) lexcl
    (fun b => (hP b).1.1 0 (by simp [pthShape]) (by omega))
    (fun b => (hP b).1.1 1 (by simp [pthShape]) (by omega)) h30 htp
    (by rw [← hTA]; exact ost _ mT (by simp)) (by rw [← hTA]; exact g.tak)
    (by rw [← hTA]; exact g.tak0) (fun b => by rw [← hTA]; exact rwo b _ mT)
    (fun b => by rw [← hTA]; exact htv b)
    (ost _ mK0 (by simp)) g.k0k ((ost _ mL (by simp)).zero 12 (by omega)) (ost _ mN (by simp))
    (ost _ mk' (by simp)) (fun b => rwo b _ mK0) (fun b => rwN_zero (rwo b _ mL) 12 (by omega))
    (fun b => rwo b _ mN) (fun b => rwo b _ mk') (fun b => (lock_r32 (hz b)).1)
    (fun b => (lock_r32 (hz b)).2) hN hks ?_
  intro W hWs hWr hWm hWx hWc hW0
  rw [← hTA] at hWm
  -- the outputs
  have hout : ∀ a, (KeyBytes a ∨ InRange TA 8 a ∨ InRange p.arg.a0 4 a) →
      PlainOut (pthShape 2 ((p.arg.a0, 4) :: keyOuts p.arg.tp) p) a := by
    rintro a ((h | h | h) | h | h)
    · exact ⟨_, mk', h⟩
    · exact ⟨_, mN, h⟩
    · exact ⟨_, mL, h⟩
    · exact ⟨_, mT, h⟩
    · exact ⟨_, mK0, h⟩
  have nb : ∀ (b : Bool) a, PlainOut (pthShape 2 ((p.arg.a0, 4) :: keyOuts p.arg.tp) p) a → ¬ Below SP 0x60 a := by
    rintro b a ⟨x, hx, hxa⟩ hb
    exact hns b x hx a hxa (hbs b a hb)
  refine Reach.done (fun b => Or.inl ⟨(gE b).2.1, (h30 b).symm, (hWs b).trans (hsp b).symm⟩) ⟨?_, fun b => ?_⟩
  · refine ⟨fun b => (gE b).2.1, fun b => (h30 b).symm, fun b => (hWs b).trans (hsp b).symm,
      fun b i hi => hWr b i hi, fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl,
      hWx, fun b => ?_, fun a ha hs => ?_, ?_⟩
    · have aA : ∀ (x : Buf) (o n : Nat) (a : BitVec 64), x ∈ (p.arg.a0, 4) :: keyOuts p.arg.tp →
          o + n ≤ x.2 → a = x.1 + BitVec.ofNat 64 o →
          InSet (fun a => PlainOut (pthShape 2 ((p.arg.a0, 4) :: keyOuts p.arg.tp) p) a ∨
            stackBelow p.stackLo (E b).sp a) a n :=
        fun x o n a hx hon ha => out_inSet hx (hbnd x hx) a o n hon ha (fun y hy => Or.inl hy)
      refine (wrote_kcMem (E b).mem TA p.arg.a0 p.arg.a1 (ffrom Ks nk 0) (fun j h => ffrom_lt _ _ _ _ h)
        (aA _ 0 8 _ mT (by simp) (by simp)) (aA _ 0 4 _ mL (by simp) (by simp))
        (aA _ 0 4 _ mK0 (by simp) (by simp)) (aA _ 0 4 _ mN (by simp) (by simp))
        (fun j hj => aA _ (8 * j) 8 _ mk' (by simp; omega) rfl)
        (rwo b _ mT) (rwN_zero (rwo b _ mL) 4 (by omega)) (rwo b _ mK0) (rwo b _ mN) (rwo b _ mk')).trans
        ((hWm b).mono fun a ha => Or.inr (hbs b a ha))
    · show (W false).m.read8 a = (W true).m.read8 a
      rw [(hWm false).rd a (nb false a ha), (hWm true).rd a (nb true a ha)]
      exact kcMem_r8 _ _ _ _ (lmem a hs) ((htv false).trans (htv true).symm)
    · show (W false).r 0#5 = (W true).r 0#5
      rw [hW0, hW0]
  · refine ⟨keyEffect_of g (s₀ := E b) (s := mk (E b) (W b) ret)
      (by show tsdPtrAddr (E b).tpidrEl0 = TA; rw [htp b, hTA]) (hz b)
      (by have := (hk b).2.2.2.2; rw [htp b, ← hTA] at this; exact this) (fun a ha => ?_), ?_⟩
    · show (W b).m.read8 a = _
      rw [hff b]
      exact (hWm b).rd a (nb b a (hout a ha))
    · show ((W b).r 0#5).setWidth 32 = _
      rw [hW0 b, hff b]
      split <;> rfl

end Q790

end
end

section
section
/-! # q790: `pthread_once` running `thread_local_init` (`PthreadOk.onceInit`) -/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

theorem onceInitOk (k : State → State) :
    PlainCall (kernelProgram k) pthreadOnceAddr
      (fun p => pthShape 2 ((tlOnceAddr, 12) :: keyOuts p.arg.tp) p)
      (fun p s => s.tpidrEl0 = p.arg.tp ∧ p.arg.a0 = tlOnceAddr ∧ p.arg.a1 = tlInitAddr ∧
        PubBytes p.sec s (tlOnceAddr, 12) ∧ readLe s.mem tlOnceAddr 8 = 0 ∧
        (∀ a, InRange tlOnceAddr 12 a → IsRw s.mem a ∧ ¬ InRange (tsdPtrAddr p.arg.tp) 8 a) ∧
        KeysReady p.sec s)
      pthSecOut
      (fun _ s₀ s => retInt s = 0#32 ∧ readLe s.mem tlOnceAddr 4 = 2 ∧
        KeyEffect tlKeyAddr tlDestructorAddr s₀ s ∧
        readLe s.mem tlKeyCreatedAddr 4 =
          (if (firstFreeKey (keysOf s₀.mem) (readLe s₀.mem nextKeyAddr 4)).isSome then 1 else 0)) := by
  refine pth_call fun p E hpc gE himg hpre hlow => ?_
  obtain ⟨lreg, -, -, -, -, -, lmem, lsp, -, -, -, -, lexcl, -, -⟩ := hlow
  have hR : Run E := ⟨fun b => (gE b).2.1, fun b => (gE b).2.2⟩
  have hP := fun b => (hpre b).2.2.2.1
  have hq := fun b => (hpre b).2.2.2.2
  obtain ⟨TA, hTA⟩ : ∃ TA, TA = tsdPtrAddr p.arg.tp := ⟨_, rfl⟩
  obtain ⟨SP, hSP⟩ : ∃ SP, SP = (E false).sp := ⟨_, rfl⟩
  obtain ⟨ret, hret⟩ : ∃ ret, ret = (E false).regs.read 30 := ⟨_, rfl⟩
  have hsp : ∀ b, (E b).sp = SP := by intro b; cases b; exact hSP.symm; rw [hSP]; exact lsp.symm
  have h30 : ∀ b, (E b).regs.read 30 = ret := by
    intro b; cases b
    · exact hret.symm
    · rw [hret]; exact (lreg 30 (hP false).2.2.2.2.2.1).symm
  have htp : ∀ b, (E b).tpidrEl0 = p.arg.tp := fun b => (hq b).1
  have ha0 : p.arg.a0 = tlOnceAddr := (hq false).2.1
  have ha1 : p.arg.a1 = tlInitAddr := (hq false).2.2.1
  have hk : ∀ b, KeysReady p.sec (E b) := fun b => (hq b).2.2.2.2.2.2
  have hO : ∀ a, InRange tlOnceAddr 12 a → ¬ InRange TA 8 a := fun a ha => by
    rw [hTA]; exact ((hq false).2.2.2.2.2.1 a ha).2
  have hk1 : ∀ b a, KeyBytes a ∨ InRange TA 8 a → IsRw (E b).mem a ∧ ¬ p.sec.mem a := fun b a ha =>
    (hk b).1 a (by rw [htp b, ← hTA]; exact ha)
  have hst : ∀ b, StackOk p.stackLo 1024 (E b) := fun b => (hP b).2.2.2.2.2.2.2.2.2.2.2
  have hbnd : ∀ x ∈ (tlOnceAddr, 12) :: keyOuts p.arg.tp, x.1.toNat + x.2 ≤ 2 ^ 64 := fun x hx =>
    ((hP false).2.2.2.2.2.2.1 x (by simpa [pthShape] using hx)).2
  have hrwo : ∀ b, ∀ x ∈ (tlOnceAddr, 12) :: keyOuts p.arg.tp, ∀ a, InBuf x a → IsRw (E b).mem a :=
    fun b x hx => (hP b).2.2.2.2.2.2.2.2.1 x (by simpa [pthShape] using hx)
  have hns : ∀ b, ∀ x ∈ (tlOnceAddr, 12) :: keyOuts p.arg.tp, ∀ a, InBuf x a →
      ¬ stackBelow p.stackLo (E b).sp a :=
    fun b x hx => (hP b).2.2.2.2.2.2.2.2.2.1 x (by simpa [pthShape] using hx)
  have mO : (tlOnceAddr, 12) ∈ (tlOnceAddr, 12) :: keyOuts p.arg.tp := by simp
  have mk' : (keysAddr, 1024) ∈ (tlOnceAddr, 12) :: keyOuts p.arg.tp := by simp [keyOuts]
  have mN : (nextKeyAddr, 4) ∈ (tlOnceAddr, 12) :: keyOuts p.arg.tp := by simp [keyOuts]
  have mL : (keyLockAddr, 56) ∈ (tlOnceAddr, 12) :: keyOuts p.arg.tp := by simp [keyOuts]
  have mT : (TA, 8) ∈ (tlOnceAddr, 12) :: keyOuts p.arg.tp := by simp [keyOuts, hTA]
  have bT := hbnd _ mT
  simp only at bT
  have tL : keyLockAddr.toNat = 0x10119e0 := rfl
  have tN : nextKeyAddr.toNat = 0x1011e18 := rfl
  have tk : keysAddr.toNat = 0x1011a18 := rfl
  have tO : tlOnceAddr.toNat = 0x1011020 := rfl
  have tKC : tlKeyCreatedAddr.toNat = 0x1011024 := rfl
  have tK : tlKeyAddr.toNat = 0x1011028 := rfl
  -- the stack
  have hal : SP.toNat % 16 = 0 := by rw [← hsp false]; exact (hpre false).2.1
  have hlo : p.stackLo.toNat + 1024 ≤ SP.toNat := by rw [← hsp false]; exact (hst false).1
  have hbs : ∀ b a, Below SP 0xc0 a → stackBelow p.stackLo (E b).sp a := fun b a ha => by
    rw [hsp b]; exact ⟨by have := ha.1; omega, ha.2⟩
  have hstk : ∀ b a, Below SP 0xc0 a → IsRw (E b).mem a := fun b a ha => ((hst b).2.2 a (hbs b a ha)).1
  have ost : ∀ x ∈ (tlOnceAddr, 12) :: keyOuts p.arg.tp, 0 < x.2 → OffS SP 0xc0 x.1 x.2 := fun x hx h0 =>
    offS_of (lo := p.stackLo) (hbnd x hx) h0 (by omega) (by omega)
      (fun a ha => by rw [← hsp false]; exact hns false x hx a ha)
  have oO := ost _ mO (by simp); have oT := ost _ mT (by simp)
  have oL := ost _ mL (by simp); have oN := ost _ mN (by simp); have ok' := ost _ mk' (by simp)
  simp only at oO oT oL oN ok'
  have hKB : OffS SP 0xc0 keyLockAddr 0x43c := by
    refine ⟨by rw [tL]; omega, ?_⟩
    have e1 := oL.2; have e2 := ok'.2; have e3 := oN.2
    rw [tL] at e1 ⊢; rw [tk] at e2; rw [tN] at e3
    omega
  have hC : OffS SP 0xc0 tlOnceAddr 4 := oO.sub 4 (by omega)
  have hKC : OffS SP 0xc0 tlKeyCreatedAddr 4 := oO.inner _ 4 (by rw [tO, tKC]; omega) (by rw [tO, tKC]; omega)
  have hK0 : OffS SP 0xc0 tlKeyAddr 4 := oO.inner _ 4 (by rw [tO, tK]; omega) (by rw [tO, tK]; omega)
  -- the key machinery agrees in the two runs
  have hsame : ∀ b a, KeyBytes a ∨ InRange TA 8 a → (E b).mem.read8 a = (E false).mem.read8 a := by
    intro b a ha; cases b
    · rfl
    · exact (lmem a (hk1 false a ha).2).symm
  have kNK : ∀ i, i < 4 → KeyBytes (nextKeyAddr + BitVec.ofNat 64 i) ∨
      InRange TA 8 (nextKeyAddr + BitVec.ofNat 64 i) :=
    fun i hi => Or.inl (Or.inr (Or.inl (inR_add (by rw [tN]; omega) hi)))
  have kks : ∀ j, j < 128 → ∀ i, i < 8 → KeyBytes (keysAddr + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) ∨
      InRange TA 8 (keysAddr + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
    intro j hj i hi
    refine Or.inl (Or.inl (inR_of ?_ ?_)) <;> rw [toNat_add_of _ _ (by rw [tkj j hj]; omega), tkj j hj, tk] <;>
      omega
  obtain ⟨Ks, hKs⟩ : ∃ Ks, Ks = keysOf (E false).mem := ⟨_, rfl⟩
  obtain ⟨nk, hnk'⟩ : ∃ nk, nk = readLe (E false).mem nextKeyAddr 4 := ⟨_, rfl⟩
  obtain ⟨tv, htv'⟩ : ∃ tv, tv = (E false).mem.read64 TA := ⟨_, rfl⟩
  have hnk : nk < 128 := by rw [hnk']; exact (hk false).2.2.2.1
  have hff : ∀ b, firstFreeKey (keysOf (E b).mem) (readLe (E b).mem nextKeyAddr 4) = ffrom Ks nk 0 := by
    intro b
    rw [ffrom_zero, hKs, hnk', keysOf_congr (m2 := (E false).mem) (fun a ha => hsame b a (Or.inl (Or.inl ha))),
      readLe_4, readLe_4, read32_congr (fun a ha => hsame b a ha) nextKeyAddr kNK]
  have htv : ∀ b, (E b).mem.read64 TA = tv := fun b => by
    rw [htv', read64_congr (fun a ha => hsame b a ha) TA (fun i hi => Or.inr (inR_add bT hi))]
  have hN : ∀ b, (E b).mem.read32 nextKeyAddr = BitVec.ofNat 32 nk := fun b => by
    rw [read32_congr (fun a ha => hsame b a ha) nextKeyAddr kNK, hnk', readLe_4]
    apply BitVec.eq_of_toNat_eq; simp
  have hks : ∀ b j, j < 128 → ((E b).mem.read64 (keysAddr + BitVec.ofNat 64 (8 * j))).toNat = Ks.getD j 0 :=
    fun b j hj => by
      rw [hKs, keysOf_getD _ j hj, read64_congr (fun a ha => hsame b a ha) _ (kks j hj)]
  have hz : ∀ b, ∀ i < 56, (E b).mem.read8 (keyLockAddr + BitVec.ofNat 64 i) = 0#8 := fun b => (hk b).2.2.1
  -- geometry
  have hOT : tlOnceAddr.toNat + 12 ≤ TA.toNat ∨ TA.toNat + 8 ≤ tlOnceAddr.toNat :=
    inter_of (by rw [tO]; omega) (by decide) (by decide) bT hO
  have g : KGeo TA tlKeyAddr := tlKey_geo TA bT
    (offKeys_of bT (by decide) (fun a ha => (hk false).2.1 a (by rw [htp false, ← hTA]; exact ha)))
    (by rw [tO] at hOT; omega)
  have rwo : ∀ b x, x ∈ (tlOnceAddr, 12) :: keyOuts p.arg.tp → RwN (E b).mem x.1 x.2 := fun b x hx i hi =>
    hrwo b x hx _ (inR_add (hbnd x hx) hi)
  have hCk : ∀ a, InRange tlOnceAddr 4 a → ¬ (KcSet TA tlKeyAddr a ∨ InRange tlKeyCreatedAddr 4 a) := by
    intro a ha h
    have hO12 : InRange tlOnceAddr 12 a := ⟨ha.1, by have := ha.2; omega⟩
    obtain ⟨a1, a2⟩ := ha
    rw [tO] at a1 a2
    rcases h with ((h | h | h) | h | h) | h
    · have := h.1; rw [tk] at this; omega
    · have := h.1; rw [tN] at this; omega
    · have := h.1; rw [tL] at this; omega
    · exact hO a hO12 h
    · have := h.1; rw [tK] at this; omega
    · have := h.1; rw [tKC] at this; omega
  have hrC : ∀ b, RwN (E b).mem tlOnceAddr 4 := fun b => rwN_zero (rwo b _ mO) 4 (by omega)
  have hrKC : ∀ b, RwN (E b).mem tlKeyCreatedAddr 4 := fun b => by
    have := rwN_sub (rwo b _ mO) 4 4 (by simp)
    exact this
  have hrK : ∀ b, RwN (E b).mem tlKeyAddr 4 := fun b => by
    have := rwN_sub (rwo b _ mO) 8 4 (by simp)
    exact this
  have hC0 : ∀ b, (E b).mem.read32 tlOnceAddr = 0#32 := fun b => by
    have := readLe_4_of_8 (hq b).2.2.2.2.1
    rw [readLe_4] at this
    exact BitVec.eq_of_toNat_eq this
  have hp : ∀ b, KPre TA tlKeyAddr Ks nk tv (E b).mem := fun b =>
    ⟨rwo b _ mT, rwN_zero (rwo b _ mL) 12 (by omega), hrK b, rwo b _ mN, rwo b _ mk', htv b,
      (lock_r32 (hz b)).1, (lock_r32 (hz b)).2, hN b, hks b⟩
  have hra1 : RaOut E 0x100dc5c 0x100e8e4 := fun b => by
    have := (hpre b).2.2.1
    rw [returnSites_once] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h <;> rw [h] <;> decide
  have hra2 : RaOut E 0x1006724 0x1006758 := fun b => by
    have := (hpre b).2.2.1
    rw [returnSites_once] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h <;> rw [h] <;> decide
  have ok : SPo SP (SP + 0xffffffffffffffb0#64) := ⟨hal, by omega, rfl⟩
  refine reach_congr (S := fun b => mk (E b) (vx0 (E b)) 0x100e630#64)
    (funext fun b => by rw [show (0x100e630#64 : BitVec 64) = (E b).pc from (hpc b).symm]; rfl) ?_
  rw [hTA] at g hp hCk oT
  refine onceFull hR tlOnceAddr ret p.arg.tp tv Ks nk hnk hra1 hra2 ok (fun b => by rw [hsp b]; exact Nat.le_refl _)
    hsp hstk (fun b => (gE b).1) lexcl
    (fun b => by rw [← ha0]; exact (hP b).1.1 0 (by simp [pthShape]) (by omega))
    (fun b => by
      rw [show (0x1006724#64 : BitVec 64) = p.arg.a1 by rw [ha1]; rfl]
      exact (hP b).1.1 1 (by simp [pthShape]) (by omega)) h30 htp g oT hK0 hKB hKC hC
    (by rw [tO]) hCk hrC hC0 hrKC hp ?_
  intro W hWs hWr hWm hWx hWc hW0
  rw [← hTA] at hWm g hp hCk
  replace hWm : ∀ b, Wrote (Below SP 0xc0)
      ((tlMem ((E b).mem.write32 tlOnceAddr 1#32) TA (ffrom Ks nk 0)).write32 tlOnceAddr 2#32) (W b).m :=
    hWm
  have hr : ∀ j, ffrom Ks nk 0 = some j → j < 128 := fun j h => ffrom_lt Ks nk 0 j h
  have hA : ∀ a, InRange tlOnceAddr 4 a → ¬ KcSet TA tlKeyAddr a := fun a h h' => hCk a h (Or.inl h')
  have wC : ∀ b, Wrote (InRange tlOnceAddr 4) (E b).mem ((E b).mem.write32 tlOnceAddr 1#32) := fun b =>
    Wrote.w32 _ (fun i hi => inR_add hC.1 hi) (hrC b)
  have hp1 : ∀ b, KPre TA tlKeyAddr Ks nk tv ((E b).mem.write32 tlOnceAddr 1#32) := fun b =>
    (hp b).wrote g (wC b) hA
  have wT : ∀ b, Wrote (fun x => KcSet TA tlKeyAddr x ∨ InRange tlKeyCreatedAddr 4 x)
      ((E b).mem.write32 tlOnceAddr 1#32) (tlMem ((E b).mem.write32 tlOnceAddr 1#32) TA (ffrom Ks nk 0)) :=
    fun b => wrote_tlMem (hp1 b) g _ hr (rwN_write32 _ _ (hrKC b))
  have rT : ∀ b, RwN (tlMem ((E b).mem.write32 tlOnceAddr 1#32) TA (ffrom Ks nk 0)) tlOnceAddr 4 :=
    fun b => (wT b).rwN (rwN_write32 _ _ (hrC b))
  have wC2 : ∀ b, Wrote (InRange tlOnceAddr 4) (tlMem ((E b).mem.write32 tlOnceAddr 1#32) TA (ffrom Ks nk 0))
      ((tlMem ((E b).mem.write32 tlOnceAddr 1#32) TA (ffrom Ks nk 0)).write32 tlOnceAddr 2#32) := fun b =>
    Wrote.w32 _ (fun i hi => inR_add hC.1 hi) (rT b)
  -- the outputs
  have inO : ∀ a, tlOnceAddr.toNat ≤ a.toNat → a.toNat < tlOnceAddr.toNat + 12 →
      PlainOut (pthShape 2 ((tlOnceAddr, 12) :: keyOuts p.arg.tp) p) a := fun a h1 h2 =>
    ⟨_, mO, show tlOnceAddr.toNat ≤ a.toNat ∧ a.toNat < tlOnceAddr.toNat + 12 from ⟨h1, h2⟩⟩
  have hout : ∀ a, (KcSet TA tlKeyAddr a ∨ InRange tlKeyCreatedAddr 4 a ∨ InRange tlOnceAddr 4 a) →
      PlainOut (pthShape 2 ((tlOnceAddr, 12) :: keyOuts p.arg.tp) p) a := by
    rintro a (((h | h | h) | h | h) | h | h)
    · exact ⟨_, mk', h⟩
    · exact ⟨_, mN, h⟩
    · exact ⟨_, mL, h⟩
    · exact ⟨_, mT, h⟩
    · obtain ⟨h1, h2⟩ := h; rw [tK] at h1 h2; exact inO a (by rw [tO]; omega) (by rw [tO]; omega)
    · obtain ⟨h1, h2⟩ := h; rw [tKC] at h1 h2; exact inO a (by rw [tO]; omega) (by rw [tO]; omega)
    · obtain ⟨h1, h2⟩ := h; exact inO a h1 (by omega)
  have nb : ∀ (b : Bool) a, PlainOut (pthShape 2 ((tlOnceAddr, 12) :: keyOuts p.arg.tp) p) a →
      ¬ Below SP 0xc0 a := by
    rintro b a ⟨x, hx, hxa⟩ hb
    exact hns b x hx a hxa (hbs b a hb)
  have hKCa : ∀ a, KcSet TA tlKeyAddr a → a.toNat < tlKeyCreatedAddr.toNat ∨ tlKeyCreatedAddr.toNat + 4 ≤ a.toNat := by
    rintro a ((h | h | h) | h | h)
    · have := h.1; rw [tk] at this; rw [tKC]; omega
    · have := h.1; rw [tN] at this; rw [tKC]; omega
    · have := h.1; rw [tL] at this; rw [tKC]; omega
    · have := h.1; have := h.2; rw [tO] at hOT; rw [tKC]; omega
    · have := h.1; rw [tK] at this; rw [tKC]; omega
  refine Reach.done (fun b => Or.inl ⟨(gE b).2.1, (h30 b).symm, (hWs b).trans (hsp b).symm⟩) ⟨?_, fun b => ?_⟩
  · refine ⟨fun b => (gE b).2.1, fun b => (h30 b).symm, fun b => (hWs b).trans (hsp b).symm,
      fun b i hi => hWr b i hi, fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl,
      hWx, fun b => ?_, fun a ha hs => ?_, ?_⟩
    · exact (((wC b).mono fun a h => Or.inl (hout a (Or.inr (Or.inr h)))).trans
        (((wT b).mono fun a h => Or.inl (hout a (by
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)))).trans
        (((wC2 b).mono fun a h => Or.inl (hout a (Or.inr (Or.inr h)))).trans
        ((hWm b).mono fun a ha => Or.inr (hbs b a ha)))))
    · show (W false).m.read8 a = (W true).m.read8 a
      rw [(hWm false).rd a (nb false a ha), (hWm true).rd a (nb true a ha)]
      unfold tlMem
      exact r8_w32 (r8_w32 (kcMem_r8 _ _ _ _ (r8_w32 (lmem a hs) _ _)
        ((hp1 false).tv.trans (hp1 true).tv.symm)) _ _) _ _
    · show (W false).r 0#5 = (W true).r 0#5
      rw [hW0, hW0]
  · refine ⟨?_, ?_, keyEffect_of g (s₀ := E b) (s := mk (E b) (W b) ret)
      (by show tsdPtrAddr (E b).tpidrEl0 = TA; rw [htp b, hTA]) (hz b)
      (by have := (hk b).2.2.2.2; rw [htp b, ← hTA] at this; exact this) (fun a ha => ?_), ?_⟩
    · show ((W b).r 0#5).setWidth 32 = 0#32
      rw [hW0 b]; rfl
    · show readLe (W b).m tlOnceAddr 4 = 2
      rw [readLe_4, read32_congr (P := fun x => ¬ Below SP 0xc0 x) (hWm b).rd tlOnceAddr
        (fun i hi => hC.not_below (inR_add hC.1 hi)), read32_write32_same]
      rfl
    · show (W b).m.read8 a = _
      rw [hff b, (hWm b).rd a (nb b a (hout a (Or.inl ha))),
        (wC2 b).rd a (fun h => hCk a h (Or.inl ha))]
      unfold tlMem
      rw [read8_write32_off _ _ _ _ (off_toNat (by rw [tKC]; omega) (hKCa a ha))]
      exact kcMem_r8 _ _ _ _ ((wC b).rd a (fun h => hCk a h (Or.inl ha))) ((hp1 b).tv.trans (htv b).symm)
    · show readLe (W b).m tlKeyCreatedAddr 4 = _
      rw [readLe_4, read32_congr (P := fun x => ¬ Below SP 0xc0 x) (hWm b).rd _
        (fun i hi => hKC.not_below (inR_add hKC.1 hi)),
        read32_write32_apart _ _ _ _ (apart_toNat (by rw [tKC]; omega) (by rw [tO]; omega)
          (by rw [tKC, tO]; omega)), hff b]
      unfold tlMem
      rw [read32_write32_same]
      split <;> rfl

end Q790

end
end

section
section
/-!
# q790: helpers for `getSpecific`, `setSpecific`, `mutexLock`, `mutexUnlock`

Public loads (equal in both runs), the bytes of a no-wrap buffer, and exclusive loads and stores
in the lockstep framework of q772 (`Reach`).
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

/-- The bytes `[x, x + n)` of a no-wrap buffer. -/
theorem mb_inBuf {x : BitVec 64} {n i : Nat} (h : x.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    InBuf (x, n) (x + BitVec.ofNat 64 i) := by
  show x.toNat ≤ _ ∧ _ < x.toNat + n
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- A public doubleword reads the same in two `LowEq` states. -/
theorem mb_pub64 {S : Secrets} {s₁ s₂ : State} (hl : LowEq S s₁ s₂) (a : BitVec 64)
    (h : ∀ i, i < 8 → ¬ S.mem (a + BitVec.ofNat 64 i)) : s₁.mem.read64 a = s₂.mem.read64 a :=
  (read64_congr (m := s₂.mem) (m' := s₁.mem) (P := fun y => ¬ S.mem y)
    (fun y hy => hl.2.2.2.2.2.2.1 y hy) a h)

theorem mb_pub32 {S : Secrets} {s₁ s₂ : State} (hl : LowEq S s₁ s₂) (a : BitVec 64)
    (h : ∀ i, i < 4 → ¬ S.mem (a + BitVec.ofNat 64 i)) : s₁.mem.read32 a = s₂.mem.read32 a :=
  (read32_congr (m := s₂.mem) (m' := s₁.mem) (P := fun y => ¬ S.mem y)
    (fun y hy => hl.2.2.2.2.2.2.1 y hy) a h)

/-- `PubBytes` gives readable bytes. -/
theorem mb_pubRead {sec : Secrets} {s : State} {x : BitVec 64} {n : Nat} (h : PubBytes sec s (x, n)) :
    ∀ i, i < n → IsReadable s.mem (x + BitVec.ofNat 64 i) :=
  fun _ hi => (h.2 _ (mb_inBuf h.1 hi)).1

theorem mb_pubSec {sec : Secrets} {s : State} {x : BitVec 64} {n : Nat} (h : PubBytes sec s (x, n)) :
    ∀ i, i < n → ¬ sec.mem (x + BitVec.ofNat 64 i) :=
  fun _ hi => (h.2 _ (mb_inBuf h.1 hi)).2

theorem mb_ofNat_readLe8 (m : Memory) (a : BitVec 64) :
    BitVec.ofNat 64 (readLe m a 8) = m.read64 a := by
  rw [readLe_8]; simp

/-- `uxtw #3` of a key below 128. -/
theorem mb_uxtw3 (a : BitVec 64) (h : a.toNat < 128) :
    extendVal .W64 a .UXTW 3 = BitVec.ofNat 64 (8 * a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [extendVal, BitVec.toNat_shiftLeft]
  omega

theorem mb_uxtx3 (a : BitVec 64) :
    extendVal .W64 a .UXTX 3 = BitVec.ofNat 64 (8 * a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [extendVal, BitVec.toNat_shiftLeft]
  omega


/-- The flags of `cmp a, b`. -/
def mbCmp (a b : BitVec 64) : PState := (AddWithCarry64 a (~~~b) true).2

theorem mb_subc64 (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  omega

theorem mbCmp_z (a b : BitVec 64) : (mbCmp a b).z = decide (a = b) := by
  show ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [mb_subc64]
  by_cases h : a = b
  · subst h; simp
  · have : a - b ≠ 0#64 := fun e => h (by bv_omega)
    simp [h, this]

theorem mb_read8_write64_ne (m : Memory) (a x v : BitVec 64)
    (h : ∀ i, i < 8 → x ≠ a + BitVec.ofNat 64 i) : (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (h 7 (by omega)), if_neg (h 6 (by omega)), if_neg (h 5 (by omega)),
    if_neg (h 4 (by omega)), if_neg (h 3 (by omega)), if_neg (h 2 (by omega)),
    if_neg (h 1 (by omega)), if_neg (h 0 (by omega))]

theorem mb_read8_write64_congr {m1 m2 : Memory} {x : BitVec 64} (a v : BitVec 64)
    (h : m1.read8 x = m2.read8 x) : (m1.write64 a v).read8 x = (m2.write64 a v).read8 x := by
  unfold Mem.write64
  simp only [read8_write8, h]

theorem mb_read8_write8_congr {m1 m2 : Memory} {x : BitVec 64} (a : BitVec 64) (v : BitVec 8)
    (h : m1.read8 x = m2.read8 x) : (m1.write8 a v).read8 x = (m2.write8 a v).read8 x := by
  simp only [read8_write8, h]

theorem mb_read32_write32_congr {m1 m2 : Memory} {x : BitVec 64} (a : BitVec 64) (v : BitVec 32)
    (h : m1.read8 x = m2.read8 x) : (m1.write32 a v).read8 x = (m2.write32 a v).read8 x := by
  unfold Mem.write32
  simp only [read8_write8, h]


theorem readReg64_gpr (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    s.readReg64 (.gpr n) = s.regs.read n := by
  simp [CpuState.readReg64, hn]

theorem exec_orrImm32 (s : State) (d n : BitVec 5) (mask v : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false)
    (hv : ((s.regs.read n).setWidth 32).setWidth 64 ||| (mask.setWidth 32).setWidth 64 = v) :
    execInstPure (.logicalImm .W32 .ORR (.gpr d) (.gpr n) mask) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn]

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.setWidth 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_cmpr (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := mbCmp (s.regs.read n) (s.regs.read m), pc := s.pc + 4#64 } := by
  have e : shiftVal .W64 (s.regs.read m) .LSL 0 = s.regs.read m := by
    show s.regs.read m <<< (0 % 64) = s.regs.read m
    exact BitVec.shiftLeft_zero _
  simp only [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg64, hn, hm,
    Bool.false_eq_true, if_false, e, evalAddSub, if_true]
  rfl


/-! ## More instructions -/

theorem exec_addImm64 (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.setWidth 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, AddWithCarry64, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have := imm.isLt; have := (s.regs.read n).isLt
  omega

theorem exec_tstImm64 (s : State) (n : BitVec 5) (mask : BitVec 64) (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .ANDS .xzr (.gpr n) mask) s
      = { s with
          pstate := { n := (s.regs.read n &&& mask).msb, z := (s.regs.read n &&& mask) == 0#64,
                      c := false, v := false }
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.setPState, CpuState.advancePC, hn]

theorem exec_cbnz32 (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false) :
    execInstPure (.cbz .W32 true (.gpr n) off) s
      = { s with pc := if (s.regs.read n).setWidth 32 = 0#32 then s.pc + 4#64 else s.pc + off } := by
  by_cases h : (s.regs.read n).setWidth 32 = 0#32
  · simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hn, h,
      CpuState.advancePC]
  · have h' : ¬ BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.read n)) = 0#64 := by
      intro e; apply h; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat e
      simp at this ⊢; omega
    simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hn, h, h',
      CpuState.setPC]

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- `mrs x_d, TPIDR_EL0`, the thread pointer `tpAddr` in both runs. -/
theorem stepMrsTp (pcv : BitVec 64) (o : Nat) (d : BitVec 5) (T : Bool → State)
    (hdec : decode (word o) = some (.sysReg true 0x5e82#15 (.gpr d))) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (htp : ∀ b, (S b).tpidrEl0 = tpAddr)
    (hT : ∀ b, T b = { S b with regs := (S b).regs.write d tpAddr, pc := pcv + 4#64 })
    (h : Reach k s₀ T Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide)
    (h4 : o % 4 = 0 := by decide) : Reach k s₀ S Q := by
  refine stepE pcv o _ [.nonDit [tpAddr]] T hdec hg hpc hra (fun b => ?_) (fun b => ?_)
    (clean_nonDit' _) h ha ho h4 (by simp) (fun b hb => by rw [hT b]; exact hb)
  · rw [hT b]
    simp [execInstPure, CpuState.writeReg64, CpuState.advancePC, htp b, hpc b, hd]
  · rw [hT b]
    simp [instEffects, isDitCovered, instEffectsBase, nonDitDataVals, CpuState.readReg64,
      read_write, hd]

/-- A load from readable (possibly read-only) bytes. -/
theorem stepLdrR (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64) (T : Bool → State)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr)) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (hT : ∀ b, T b = { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 })
    (h : Reach k s₀ T Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide)
    (h4 : o % 4 = 0 := by decide) : Reach k s₀ S Q := by
  refine stepE pcv o _ [.memRead ea sz.bytes] T hdec hg hpc hra (fun b => ?_) (fun b => ?_)
    (clean_read _ _) h ha ho h4 (by simp) (fun b hb => by rw [hT b]; exact hb)
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hT b, hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)


/-! ## Exclusive loads and stores (after q782's `Solutions/Q771/Excl.lean`) -/

/-- Induction over the store-exclusive oracle. -/
theorem reach_excl' {I : List Bool → (Bool → State) → Prop}
    (hstep : ∀ l S, I l S → (∀ x t, l = x :: t → ∀ S', I t S' → Reach k s₀ S' Q) →
      Reach k s₀ S Q) :
    ∀ l S, I l S → Reach k s₀ S Q := by
  intro l
  induction l with
  | nil => intro S h; exact hstep [] S h (fun x t e => by cases e)
  | cons x t ih =>
    intro S h
    exact hstep _ S h (fun x' t' e S' h' => by cases e; exact ih S' h')

/-- `ldxr`/`ldaxr` of 32 bits from a general register's address. -/
theorem stepLdxr32 (pcv : BitVec 64) (o : Nat) (acq : Bool) (n d : BitVec 5) (ea : BitVec 64)
    (v : Bool → BitVec 64) (T : Bool → State)
    (hdec : decode (word o) = some (.ldxr .W32 acq (.gpr n) (.gpr d))) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : ∀ b, (S b).readReg64 (.gpr n) = ea) (hal : MemWidth.W32.isAligned ea = true)
    (hr : ∀ b, RwN (S b).mem ea 4)
    (hv : ∀ b, (((S b).mem.read32 ea).setWidth 64) = v b)
    (hT : ∀ b, T b = { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 })
    (h : Reach k s₀ T Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide)
    (h4 : o % 4 = 0 := by decide) : Reach k s₀ S Q := by
  refine stepE pcv o _ [.memRead ea 4] T hdec hg hpc hra (fun b => ?_) (fun b => ?_)
    (clean_read _ _) h ha ho h4 (by simp) (fun b hb => by rw [hT b]; exact hb)
  · rw [hT b, ← hv b]
    have e : ((((S b).mem.read32 ea).setWidth 64).setWidth 32).setWidth 64
        = ((S b).mem.read32 ea).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq; simp
    simp [execInstPure, checkRegSPAligned, hn b, hal, canRead_rw (hr b), Mem.readSized, e,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkRegSPAligned, hn b, hal, canRead_rw (hr b), Bool.not_true, Bool.false_eq_true,
      if_false, MemWidth.bytes]

/-- `stxr`/`stlxr` of 32 bits that succeeds (the oracle's head is `false` or it is empty). -/
theorem stepStxr32Ok (pcv : BitVec 64) (o : Nat) (rel : Bool) (rs n t : BitVec 5) (ea : BitVec 64)
    (v : Bool → BitVec 64) (T : Bool → State)
    (hdec : decode (word o) = some (.stxr .W32 rel (.gpr rs) (.gpr n) (.gpr t)))
    (hs : (rs == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : ∀ b, (S b).readReg64 (.gpr n) = ea) (hal : MemWidth.W32.isAligned ea = true)
    (hw : ∀ b, RwN (S b).mem ea 4)
    (hv : ∀ b, (S b).readReg64 (.gpr t) = v b)
    (hf : ∀ b, (S b).exclFails.headD false = false)
    (hT : ∀ b, T b = { S b with
      exclFails := (S b).exclFails.tail,
      mem := (S b).mem.writeSized .W32 ea (v b),
      regs := (S b).regs.write rs 0#64, pc := pcv + 4#64 })
    (h : Reach k s₀ T Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide)
    (h4 : o % 4 = 0 := by decide) : Reach k s₀ S Q := by
  refine stepE pcv o _ [.memWrite ea 4] T hdec hg hpc hra (fun b => ?_) (fun b => ?_)
    (clean_write _ _) h ha ho h4 (by simp) (fun b hb => by rw [hT b]; exact hb)
  · have hf' : (S b).exclFails.head?.getD false = false := by
      rw [← hf b]; cases (S b).exclFails <;> rfl
    rw [hT b]
    simp [execInstPure, checkRegSPAligned, hn b, hal, canWrite_rw (hw b), hv b,
      CpuState.exclWillFail, hf b, hf', CpuState.stepExclOracle, CpuState.setMem,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hs, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkRegSPAligned, hn b, hal, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true,
      if_false, MemWidth.bytes]

/-- `stxr`/`stlxr` of 32 bits that fails spuriously (the oracle's head is `true`). -/
theorem stepStxr32Fail (pcv : BitVec 64) (o : Nat) (rel : Bool) (rs n t : BitVec 5) (ea : BitVec 64)
    (T : Bool → State)
    (hdec : decode (word o) = some (.stxr .W32 rel (.gpr rs) (.gpr n) (.gpr t)))
    (hs : (rs == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : ∀ b, (S b).readReg64 (.gpr n) = ea) (hal : MemWidth.W32.isAligned ea = true)
    (hw : ∀ b, RwN (S b).mem ea 4)
    (hf : ∀ b, (S b).exclFails.headD false = true)
    (hT : ∀ b, T b = { S b with
      exclFails := (S b).exclFails.tail,
      regs := (S b).regs.write rs 1#64, pc := pcv + 4#64 })
    (h : Reach k s₀ T Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide)
    (h4 : o % 4 = 0 := by decide) : Reach k s₀ S Q := by
  refine stepE pcv o _ [.memWrite ea 4] T hdec hg hpc hra (fun b => ?_) (fun b => ?_)
    (clean_write _ _) h ha ho h4 (by simp) (fun b hb => by rw [hT b]; exact hb)
  · have hf' : (S b).exclFails.head?.getD false = true := by
      rw [← hf b]; cases (S b).exclFails <;> rfl
    rw [hT b]
    simp [execInstPure, checkRegSPAligned, hn b, hal, canWrite_rw (hw b),
      CpuState.exclWillFail, hf b, hf', CpuState.stepExclOracle,
      CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hs, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkRegSPAligned, hn b, hal, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true,
      if_false, MemWidth.bytes]

/-! ## What the calls keep, besides memory and the store-exclusive oracle -/

structure Fx (E T : State) : Prop where
  regs : ∀ i : BitVec 5, 18 < i.toNat → T.regs.read i = E.regs.read i
  sp : T.sp = E.sp
  vregs : T.vregs = E.vregs
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  os : T.os = E.os

theorem Fx.refl (E : State) : Fx E E := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Fx.upd {E T : State} (h : Fx E T) (r : RegFile) (pc : BitVec 64) (ps : PState) (m : Memory)
    (ex : List Bool) (hr : ∀ j : BitVec 5, 18 < j.toNat → r.read j = T.regs.read j) :
    Fx E { T with regs := r, pc := pc, pstate := ps, mem := m, exclFails := ex } :=
  ⟨fun j hj => (hr j hj).trans (h.regs j hj), h.sp, h.vregs, h.status, h.tp, h.fpsr, h.dit, h.os⟩


/-! ## Stack frames -/

theorem mb_reach_congr {S' : Bool → State} (h : ∀ b, S b = S' b) (h' : Reach k s₀ S' Q) :
    Reach k s₀ S Q := by
  have : S = S' := funext h
  subst this; exact h'

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Code m) (w : Wrote A m m')
    (hA : ∀ x, A x → IsRw m x) : Code m' := by
  intro i hi
  obtain ⟨h1, h2⟩ := hc i hi
  refine ⟨(w.perm _).trans h1, ?_⟩
  rw [w.rd _ (fun ha => by have := (hA _ ha).1; rw [h1] at this; cases this)]
  exact h2

theorem mb_apart_nat (b : BitVec 64) (o k o' n : Nat) (h : o + k ≤ o' ∨ o' + n ≤ o)
    (ho : o + k < 2 ^ 32) (ho' : o' + n < 2 ^ 32) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') n := by
  intro i hi
  unfold Off
  have e : b + BitVec.ofNat 64 o + BitVec.ofNat 64 i - (b + BitVec.ofNat 64 o')
      = BitVec.ofNat 64 (o + i) - BitVec.ofNat 64 o' := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem mb_readable_congr {m m' : Memory} {a : BitVec 64}
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) :
    IsReadable m' a := by
  obtain ⟨⟨q, hq, hr⟩, hx⟩ := h
  refine ⟨⟨q, hp.trans hq, hr⟩, ?_⟩
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp hq
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;>
    rw [h1] at hx hp hv hq <;> rw [h2] at hp hv <;> simp at hp hv hq ⊢
  all_goals simp_all

/-- The 8-byte slot `i` of a frame at `sp` (slot 0 is `sp` itself). -/
def slot (sp : BitVec 64) : Nat → BitVec 64
  | 0 => sp
  | i + 1 => sp + BitVec.ofNat 64 (8 * (i + 1))

theorem slot_eq (sp : BitVec 64) (i : Nat) : slot sp i = sp + BitVec.ofNat 64 (8 * i) := by
  cases i with
  | zero => exact (BitVec.add_zero _).symm
  | succ i => rfl

theorem slot_succ (sp : BitVec 64) (i : Nat) : slot sp i + 8#64 = slot sp (i + 1) := by
  rw [slot_eq, slot_eq, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_add]
  congr 2

/-- Memory `m` with the first `n` slots of the frame at `sp` written with `v`. -/
def mfr (m : Memory) (sp : BitVec 64) (v : Nat → BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => (mfr m sp v n).write64 (slot sp n) (v n)

theorem mfr_wrote {A : BitVec 64 → Prop} (m : Memory) (sp : BitVec 64) (v : Nat → BitVec 64)
    (n : Nat) (hA : ∀ i, i < n → InSet A (slot sp i) 8) (hr : ∀ i, i < n → RwN m (slot sp i) 8) :
    Wrote A m (mfr m sp v n) := by
  induction n with
  | zero => exact Wrote.refl _ _
  | succ n ih =>
    have w := ih (fun i hi => hA i (by omega)) (fun i hi => hr i (by omega))
    exact w.trans (Wrote.w64 _ (hA n (by omega)) (w.rwN (hr n (by omega))))

theorem mfr_read (m : Memory) (sp : BitVec 64) (v : Nat → BitVec 64) (n : Nat) (hn : n ≤ 64) :
    ∀ j, j < n → (mfr m sp v n).read64 (slot sp j) = v j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    show ((mfr m sp v n).write64 (slot sp n) (v n)).read64 (slot sp j) = v j
    by_cases e : j = n
    · subst e; exact read64_write64_same _ _ _
    · have ap := mb_apart_nat sp (8 * j) 8 (8 * n) 8 (by omega) (by omega) (by omega)
      rw [← slot_eq, ← slot_eq] at ap
      rw [read64_write64_apart (mfr m sp v n) (slot sp n) (slot sp j) (v n) ap]
      exact ih (by omega) j (by omega)

end Q790

end
end

section
section
/-! # q790: `pthread_getspecific` (`PthreadOk.getSpecific`) -/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

theorem returnSites_getSpecific : returnSites getSpecificAddr = [0x1006704#64, 0x10067a8#64] := by
  decide +kernel

theorem getSpecificOk (k : State → State) :
    PlainCall (kernelProgram k) getSpecificAddr (pthShape 1 [])
      (fun p s => s.tpidrEl0 = p.arg.tp ∧ p.arg.a0.toNat < 128 ∧
        PubIn p s (tsdPtrAddr p.arg.tp, 8) ∧
        PubIn p s (BitVec.ofNat 64 (readLe s.mem (tsdPtrAddr p.arg.tp) 8) +
          BitVec.ofNat 64 (8 * p.arg.a0.toNat), 8))
      pthSecOut
      (fun p s₀ s => (s.regs.read 0).toNat =
        readLe s₀.mem (BitVec.ofNat 64 (readLe s₀.mem (tsdPtrAddr p.arg.tp) 8) +
          BitVec.ofNat 64 (8 * p.arg.a0.toNat)) 8) := by
  refine pth_call fun p E hpc gE himg hpre hlow => ?_
  have hx0 : ∀ b, (E b).regs.read 0#5 = p.arg.a0 := fun b =>
    (hpre b).2.2.2.1.1.1 0 (by simp [pthShape]) (by omega)
  have htp : ∀ b, (E b).tpidrEl0 = tpAddr := fun b => (hpre b).1.1
  have hptp : p.arg.tp = tpAddr := ((hpre false).2.2.2.2.1).symm.trans (htp false)
  have ha0 : p.arg.a0.toNat < 128 := (hpre false).2.2.2.2.2.1
  have htsd : tsdPtrAddr p.arg.tp = 0x10110f8#64 := by rw [hptp]; rfl
  have P1 : ∀ b, PubBytes p.sec (E b) (0x10110f8#64, 8) := fun b => by
    have := (hpre b).2.2.2.2.2.2.1.1; rwa [htsd] at this
  let t : BitVec 64 := (E false).mem.read64 0x10110f8#64
  have ht : ∀ b, (E b).mem.read64 0x10110f8#64 = t := by
    intro b; cases b
    · rfl
    · exact (mb_pub64 hlow _ (mb_pubSec (P1 false))).symm
  have hA : ∀ b, BitVec.ofNat 64 (readLe (E b).mem (tsdPtrAddr p.arg.tp) 8) +
      BitVec.ofNat 64 (8 * p.arg.a0.toNat) = t + BitVec.ofNat 64 (8 * p.arg.a0.toNat) := by
    intro b; rw [htsd, mb_ofNat_readLe8, ht b]
  have P2 : ∀ b, PubBytes p.sec (E b) (t + BitVec.ofNat 64 (8 * p.arg.a0.toNat), 8) := fun b => by
    have := (hpre b).2.2.2.2.2.2.2.1; rwa [hA b] at this
  let ea : BitVec 64 := t + BitVec.ofNat 64 (8 * p.arg.a0.toNat)
  let w : BitVec 64 := (E false).mem.read64 ea
  have hw : ∀ b, (E b).mem.read64 ea = w := by
    intro b; cases b
    · rfl
    · exact (mb_pub64 hlow _ (mb_pubSec (P2 false))).symm
  have hra : ∀ b, (E b).regs.read 30 = 0x1006704#64 ∨ (E b).regs.read 30 = 0x10067a8#64 := by
    intro b
    have := (hpre b).2.2.1
    rw [returnSites_getSpecific] at this
    simpa using this
  have ra : ∀ pcv : BitVec 64, pcv ≠ 0x1006704#64 → pcv ≠ 0x10067a8#64 →
      ∀ b, pcv ≠ (E b).regs.read 30 := by
    intro pcv h1 h2 b; rcases hra b with h | h <;> rw [h] <;> assumption
  -- mrs x1, TPIDR_EL0
  let T1 : Bool → State := fun b => { E b with regs := (E b).regs.write 1#5 tpAddr, pc := 0x100dc4c#64 }
  refine stepE 0x100dc48#64 0xcc48 (.sysReg true 0x5e82#15 (.gpr 1#5)) [.nonDit [tpAddr]] T1 rfl gE hpc
    (ra _ (by decide) (by decide)) (fun b => ?_) (fun b => ?_) (clean_nonDit' _) ?_
  · simp [T1, execInstPure, CpuState.writeReg64, CpuState.advancePC, htp b, hpc b]; rfl
  · simp [T1, instEffects, isDitCovered, instEffectsBase, nonDitDataVals, CpuState.readReg64,
      read_write]
  have g1 : Good T1 := fun b => gE b
  -- ldur x1, [x1, #-0x58]
  let T2 : Bool → State := fun b => { T1 b with regs := (T1 b).regs.write 1#5 t, pc := 0x100dc50#64 }
  have hea1 : ∀ b, evalAddrMode (T1 b) (.UnscaledOffset (.gpr 1#5) 0xffffffffffffffa8#64)
      = (0x10110f8#64, none) := fun b => by
    simp [T1, evalAddrMode, CpuState.readReg64, read_write]; decide
  refine stepE 0x100dc4c#64 0xcc4c (.ldr .W64 .X64 false (.gpr 1#5)
      (.UnscaledOffset (.gpr 1#5) 0xffffffffffffffa8#64))
    [.memRead 0x10110f8#64 8] T2 rfl g1 (fun b => rfl) (ra _ (by decide) (by decide))
    (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldr (T1 b) .W64 .X64 1#5 _ 0x10110f8#64 t rfl rfl (hea1 b)
      (canRead_of (mb_pubRead (P1 b))) (by simp [ldVal, Mem.readSized, T1, ht b])]
    rfl
  · exact eff_ldr _ _ _ _ _ _ _ (gE b).2.2 rfl (by rw [hea1 b]) (canRead_of (mb_pubRead (P1 b)))
  have g2 : Good T2 := fun b => gE b
  -- ldr x0, [x1, w0, uxtw #3]
  let T3 : Bool → State := fun b => { T2 b with regs := (T2 b).regs.write 0#5 w, pc := 0x100dc54#64 }
  have hea2 : ∀ b, evalAddrMode (T2 b) (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTW 3) = (ea, none) :=
    fun b => by
      have h0 : (T2 b).regs.read 0#5 = p.arg.a0 := by simp [T2, T1, read_write, hx0 b]
      have h1 : (T2 b).regs.read 1#5 = t := by simp [T2, read_write]
      simp only [evalAddrMode, CpuState.readReg64, h0, h1]
      simp
      exact congrArg (t + ·) (mb_uxtw3 _ ha0)
  refine stepE 0x100dc50#64 0xcc50 (.ldr .W64 .X64 false (.gpr 0#5)
      (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTW 3))
    [.memRead ea 8] T3 rfl g2 (fun b => rfl) (ra _ (by decide) (by decide))
    (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldr (T2 b) .W64 .X64 0#5 _ ea w rfl rfl (hea2 b)
      (canRead_of (mb_pubRead (P2 b))) (by simp [ldVal, Mem.readSized, T2, T1, hw b])]
    rfl
  · exact eff_ldr _ _ _ _ _ _ _ (gE b).2.2 rfl (by rw [hea2 b]) (canRead_of (mb_pubRead (P2 b)))
  have g3 : Good T3 := fun b => gE b
  -- ret
  let T4 : Bool → State := fun b => { T3 b with pc := (E b).regs.read 30 }
  refine stepI 0x100dc54#64 0xcc54 (.ret (.gpr 30#5)) T4 rfl g3 (fun b => rfl)
    (ra _ (by decide) (by decide)) (fun b => ?_) ?_
  · have h : (T3 b).readReg64 (.gpr 30#5) = (E b).regs.read 30 := by
      simp [T3, T2, T1, CpuState.readReg64, read_write]
    simp only [execInstPure, h, CpuState.setPC]
    rfl
  have rr : ∀ b, (T4 b).regs = (((E b).regs.write 1#5 tpAddr).write 1#5 t).write 0#5 w := fun b => rfl
  refine Reach.done (fun b => Or.inl ⟨(gE b).2.1, rfl, rfl⟩) ⟨?_, fun b => ?_⟩
  · refine ⟨fun b => (gE b).2.1, fun b => rfl, fun b => rfl, fun b i hi => ?_, fun b => rfl,
      fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, hlow.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun b => Wrote.refl _ _, fun a ha => ?_, ?_⟩
    · rw [rr, hi_write _ _ _ _ hi (by decide), hi_write _ _ _ _ hi (by decide),
        hi_write _ _ _ _ hi (by decide)]
    · obtain ⟨x, hx, -⟩ := ha; simp [pthShape] at hx
    · rw [rr, rr]; simp [read_write]
  · show ((T4 b).regs.read 0).toNat = _
    rw [rr, hA b, readLe_8, hw b]
    simp [read_write]

end Q790

end
end

section
section
/-! # q790: `pthread_setspecific` (`PthreadOk.setSpecific`) -/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

theorem returnSites_setSpecific : returnSites setSpecificAddr = [0x1006804#64] := by
  decide +kernel

theorem setSpecificOk (k : State → State) :
    PlainCall (kernelProgram k) setSpecificAddr
      (fun p => pthShape 2 [(tsdWord p.arg.tsd p.arg.a0, 8), (tsdUsedAddr p.arg.tp, 1)] p)
      (fun p s => s.tpidrEl0 = p.arg.tp ∧ p.arg.a0.toNat < 128 ∧
        readLe s.mem (tsdPtrAddr p.arg.tp) 8 = p.arg.tsd.toNat ∧
        PubIn p s (tsdPtrAddr p.arg.tp, 8) ∧
        PubBytes p.sec s (tsdWord p.arg.tsd p.arg.a0, 8) ∧
        PubBytes p.sec s (tsdUsedAddr p.arg.tp, 1) ∧
        (∀ a, InRange (tsdWord p.arg.tsd p.arg.a0) 8 a →
          ¬ InRange (tsdPtrAddr p.arg.tp) 8 a ∧ ¬ InRange (tsdUsedAddr p.arg.tp) 1 a) ∧
        (∀ a, InRange (tsdUsedAddr p.arg.tp) 1 a → ¬ InRange (tsdPtrAddr p.arg.tp) 8 a))
      (fun p s₀ => pthSecOut p s₀)
      (fun p s₀ s => retInt s = 0#32 ∧ readLe s.mem (tsdWord p.arg.tsd p.arg.a0) 8 = p.arg.a1.toNat ∧
        s.mem.read8 (tsdUsedAddr p.arg.tp) =
          (if readLe s₀.mem (tsdWord p.arg.tsd p.arg.a0) 8 = p.arg.a1.toNat
           then s₀.mem.read8 (tsdUsedAddr p.arg.tp)
           else s₀.mem.read8 (tsdUsedAddr p.arg.tp) ||| 1#8)) := by
  refine pth_call fun p E hpc gE himg hpre hlow => ?_
  have hx0 : ∀ b, (E b).regs.read 0#5 = p.arg.a0 := fun b =>
    (hpre b).2.2.2.1.1.1 0 (by simp [pthShape]) (by omega)
  have hx1 : ∀ b, (E b).regs.read 1#5 = p.arg.a1 := fun b =>
    (hpre b).2.2.2.1.1.1 1 (by simp [pthShape]) (by omega)
  have htp : ∀ b, (E b).tpidrEl0 = tpAddr := fun b => (hpre b).1.1
  have hptp : p.arg.tp = tpAddr := ((hpre false).2.2.2.2.1).symm.trans (htp false)
  have ha0 : p.arg.a0.toNat < 128 := (hpre false).2.2.2.2.2.1
  have htsd : tsdPtrAddr p.arg.tp = 0x10110f8#64 := by rw [hptp]; rfl
  have hU : tsdUsedAddr p.arg.tp = 0x10110ba#64 := by rw [hptp]; rfl
  let W : BitVec 64 := tsdWord p.arg.tsd p.arg.a0
  let U : BitVec 64 := tsdUsedAddr p.arg.tp
  have P1 : ∀ b, PubBytes p.sec (E b) (0x10110f8#64, 8) := fun b => by
    have := (hpre b).2.2.2.2.2.2.2.1.1; rwa [htsd] at this
  have hT : ∀ b, (E b).mem.read64 0x10110f8#64 = p.arg.tsd := fun b => by
    have := (hpre b).2.2.2.2.2.2.1
    rw [htsd, readLe_8] at this
    exact BitVec.eq_of_toNat_eq this
  have PW : ∀ b, PubBytes p.sec (E b) (W, 8) := fun b => (hpre b).2.2.2.2.2.2.2.2.1
  have PU : ∀ b, PubBytes p.sec (E b) (U, 1) := fun b => (hpre b).2.2.2.2.2.2.2.2.2.1
  have dW : ∀ a, InRange W 8 a → ¬ InRange (tsdPtrAddr p.arg.tp) 8 a ∧ ¬ InRange U 1 a :=
    (hpre false).2.2.2.2.2.2.2.2.2.2.1
  have nwW : W.toNat + 8 ≤ 2 ^ 64 := ((hpre false).2.2.2.1.2.2.2.2.2.2.1 (W, 8) (by simp [pthShape, W])).2
  have rwW : ∀ b, RwN (E b).mem W 8 := fun b i hi =>
    (hpre b).2.2.2.1.2.2.2.2.2.2.2.2.1 (W, 8) (by simp [pthShape, W]) _ (mb_inBuf nwW hi)
  have rwU : ∀ b, IsRw (E b).mem U := fun b => by
    have := (hpre b).2.2.2.1.2.2.2.2.2.2.2.2.1 (U, 1) (by simp [pthShape, U]) U
      (by show U.toNat ≤ U.toNat ∧ U.toNat < U.toNat + 1; omega)
    exact this
  -- U is not a byte of W
  have UW : ∀ i, i < 8 → U ≠ W + BitVec.ofNat 64 i := by
    intro i hi e
    have h1 : ¬ InRange U 1 (W + BitVec.ofNat 64 i) := (dW _ (mb_inBuf nwW hi)).2
    rw [← e] at h1
    exact h1 ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  let v4 : BitVec 64 := (E false).mem.read64 W
  have hv4 : ∀ b, (E b).mem.read64 W = v4 := by
    intro b; cases b
    · rfl
    · exact (mb_pub64 hlow _ (mb_pubSec (PW false))).symm
  let u : BitVec 8 := (E false).mem.read8 U
  have hu : ∀ b, (E b).mem.read8 U = u := by
    intro b; cases b
    · rfl
    · have := mb_pubSec (PU false) 0 (by omega)
      rw [show U + BitVec.ofNat 64 0 = U from BitVec.add_zero _] at this
      exact (hlow.2.2.2.2.2.2.1 U this).symm
  have hra : ∀ b, (E b).regs.read 30 = 0x1006804#64 := by
    intro b
    have := (hpre b).2.2.1
    rw [returnSites_setSpecific] at this
    simpa using this
  have ra : ∀ pcv : BitVec 64, pcv ≠ 0x1006804#64 → ∀ b, pcv ≠ (E b).regs.read 30 := by
    intro pcv h1 b; rw [hra b]; exact h1
  -- mrs x2, TPIDR_EL0
  let T1 : Bool → State := fun b => { E b with regs := (E b).regs.write 2#5 tpAddr, pc := 0x100e91c#64 }
  refine stepMrsTp 0x100e918#64 0xd918 2#5 T1 rfl rfl gE hpc (ra _ (by decide)) htp
    (fun b => rfl) ?_
  have g1 : Good T1 := fun b => gE b
  -- ldur x3, [x2, #-0x58]
  let T2 : Bool → State := fun b => { T1 b with regs := (T1 b).regs.write 3#5 p.arg.tsd, pc := 0x100e920#64 }
  refine stepLdrR 0x100e91c#64 0xd91c .W64 .X64 3#5 (.UnscaledOffset (.gpr 2#5) 0xffffffffffffffa8#64)
    0x10110f8#64 (fun _ => p.arg.tsd) T2 rfl rfl g1 (fun b => rfl) (ra _ (by decide)) (fun b => rfl)
    (fun b => ?_) (fun b => canRead_of (mb_pubRead (P1 b))) (fun b => ?_) (fun b => rfl) ?_
  · simp [T1, evalAddrMode, CpuState.readReg64, read_write]; decide
  · simp [ldVal, Mem.readSized, T1, hT b]
  have g2 : Good T2 := fun b => gE b
  -- mov w0, w0
  let T3 : Bool → State := fun b => { T2 b with regs := (T2 b).regs.write 0#5 p.arg.a0, pc := 0x100e924#64 }
  refine stepI 0x100e920#64 0xd920 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 0#5) .LSL 0) T3 rfl g2
    (fun b => rfl) (ra _ (by decide)) (fun b => ?_) ?_
  · have h0 : (T2 b).regs.read 0#5 = p.arg.a0 := by simp [T2, T1, read_write, hx0 b]
    have e : BitVec.setWidth 64 (BitVec.setWidth 32 p.arg.a0) = p.arg.a0 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    simp [T3, execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg,
      CpuState.readReg32, CpuState.readReg64, h0, CpuState.writeReg, CpuState.writeReg64,
      CpuState.advancePC, e]
    rfl
  have g3 : Good T3 := fun b => gE b
  -- ldr x4, [x3, x0, lsl #3]
  have hea3 : ∀ b, evalAddrMode (T3 b) (.RegOffset (.gpr 3#5) (.gpr 0#5) .UXTX 3) = (W, none) :=
    fun b => by
      simp only [evalAddrMode, CpuState.readReg64, T3, T2, read_write]
      simp
      exact congrArg (p.arg.tsd + ·) (mb_uxtx3 _)
  let T4 : Bool → State := fun b => { T3 b with regs := (T3 b).regs.write 4#5 v4, pc := 0x100e924#64 + 4#64 }
  refine stepLdr 0x100e924#64 0xd924 .W64 .X64 4#5 (.RegOffset (.gpr 3#5) (.gpr 0#5) .UXTX 3) W
    (fun _ => v4) rfl rfl (by decide) (by decide) rfl g3 (fun b => rfl) (ra _ (by decide))
    (fun b => rfl) hea3 (fun b => rwW b) (fun b => by simp [ldVal, Mem.readSized, T3, T2, T1, hv4 b]) ?_
  have g4 : Good T4 := fun b => gE b
  -- cmp x4, x1
  let T5 : Bool → State := fun b => { T4 b with pstate := mbCmp v4 p.arg.a1, pc := 0x100e92c#64 }
  refine stepI 0x100e928#64 0xd928 (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 1#5) .LSL 0) T5 rfl g4
    (fun b => rfl) (ra _ (by decide)) (fun b => ?_) ?_
  · have h4 : (T4 b).regs.read 4#5 = v4 := by simp [T4, read_write]
    have h1 : (T4 b).regs.read 1#5 = p.arg.a1 := by simp [T4, T3, T2, T1, read_write, hx1 b]
    rw [exec_cmpr _ 4#5 1#5 rfl rfl, h4, h1]
    rfl
  have g5 : Good T5 := fun b => gE b
  have r30 : ∀ b, (T5 b).regs.read 30#5 = (E b).regs.read 30 := fun b => by
    simp [T5, T4, T3, T2, T1, read_write]
  have rr5 : ∀ b, (T5 b).regs = (((((E b).regs.write 2#5 tpAddr).write 3#5 p.arg.tsd).write 0#5
      p.arg.a0).write 4#5 v4) := fun b => rfl
  have x15 : ∀ b, (T5 b).regs.read 1#5 = p.arg.a1 := fun b => by
    rw [rr5]; simp [read_write, hx1 b]
  have x25 : ∀ b, (T5 b).regs.read 2#5 = tpAddr := fun b => by
    rw [rr5]; simp [read_write]
  by_cases heq : v4 = p.arg.a1
  · -- b.eq taken
    have hc : ∀ b, ConditionHolds .EQ (T5 b).pstate = true := fun b => by
      show (mbCmp v4 p.arg.a1).z = true; rw [mbCmp_z]; simp [heq]
    let T6 : Bool → State := fun b => { T5 b with pc := 0x100e940#64 }
    refine stepI 0x100e92c#64 0xd92c (.bCond .EQ 0x14#64) T6 rfl g5 (fun b => rfl)
      (ra _ (by decide)) (fun b => ?_) ?_
    · simp only [execInstPure, hc b, if_true, CpuState.setPC]; rfl
    have g6 : Good T6 := fun b => gE b
    let T7 : Bool → State := fun b => { T6 b with regs := (T6 b).regs.write 0#5 0#64, pc := 0x100e944#64 }
    refine stepI 0x100e940#64 0xd940 (.moveWide .W32 .MOVZ (.gpr 0#5) 0#16 0) T7 rfl g6 (fun b => rfl)
      (ra _ (by decide)) (fun b => ?_) ?_
    · rw [exec_movz32 _ 0#5 0#16 rfl]; rfl
    have g7 : Good T7 := fun b => gE b
    let T8 : Bool → State := fun b => { T7 b with pc := (E b).regs.read 30 }
    refine stepI 0x100e944#64 0xd944 (.ret (.gpr 30#5)) T8 rfl g7 (fun b => rfl)
      (ra _ (by decide)) (fun b => ?_) ?_
    · have h : (T7 b).readReg64 (.gpr 30#5) = (E b).regs.read 30 := by
        simp [T7, T6, CpuState.readReg64, read_write, r30 b]
      simp only [execInstPure, h, CpuState.setPC]
      rfl
    have rr : ∀ b, (T8 b).regs = (T5 b).regs.write 0#5 0#64 := fun b => rfl
    refine Reach.done (fun b => Or.inl ⟨(gE b).2.1, rfl, rfl⟩) ⟨?_, fun b => ?_⟩
    · refine ⟨fun b => (gE b).2.1, fun b => rfl, fun b => rfl, fun b i hi => ?_, fun b => rfl,
        fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, hlow.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun b => Wrote.refl _ _, fun a _ hs => hlow.2.2.2.2.2.2.1 a hs, ?_⟩
      · rw [rr, rr5]
        repeat rw [hi_write _ _ _ _ hi (by decide)]
      · rw [rr, rr]; simp [read_write]
    · refine ⟨?_, ?_, ?_⟩
      · show ((T8 b).regs.read 0#5).setWidth 32 = 0#32
        rw [rr]; simp [read_write]
      · show readLe (E b).mem W 8 = _
        rw [readLe_8, hv4 b, heq]
      · show (E b).mem.read8 U = _
        rw [if_pos (by rw [readLe_8, hv4 b, heq])]
  · -- b.eq not taken
    have hc : ∀ b, ConditionHolds .EQ (T5 b).pstate = false := fun b => by
      show (mbCmp v4 p.arg.a1).z = false; rw [mbCmp_z]; simp [heq]
    let T6 : Bool → State := fun b => { T5 b with pc := 0x100e930#64 }
    refine stepI 0x100e92c#64 0xd92c (.bCond .EQ 0x14#64) T6 rfl g5 (fun b => rfl)
      (ra _ (by decide)) (fun b => ?_) ?_
    · simp only [execInstPure, hc b, Bool.false_eq_true, if_false, CpuState.advancePC]; rfl
    have g6 : Good T6 := fun b => gE b
    -- str x1, [x3, x0, lsl #3]
    have hea6 : ∀ b, evalAddrMode (T6 b) (.RegOffset (.gpr 3#5) (.gpr 0#5) .UXTX 3) = (W, none) :=
      fun b => hea3 b
    let T7 : Bool → State := fun b => { T6 b with
      mem := (T6 b).mem.writeSized .X64 W p.arg.a1, pc := 0x100e930#64 + 4#64 }
    refine stepStr 0x100e930#64 0xd930 .X64 (.gpr 1#5) (.RegOffset (.gpr 3#5) (.gpr 0#5) .UXTX 3) W
      (fun _ => p.arg.a1) rfl rfl (by decide) (by decide) g6 (fun b => rfl) (ra _ (by decide))
      (fun b => rfl) hea6 (fun b => rwW b)
      (fun b => by rw [readReg64_gpr _ _ rfl]; exact x15 b) ?_
    have m7 : ∀ b, (T7 b).mem = (E b).mem.write64 W p.arg.a1 := fun b => rfl
    have g7 : Good T7 := fun b => ⟨by rw [m7]; exact code_write64 _ (gE b).1 (rwW b), (gE b).2.1,
      (gE b).2.2⟩
    have rwU1 : ∀ b, RwN (E b).mem U 1 := fun b j hj => by
      obtain rfl : j = 0 := by omega
      rw [show U + BitVec.ofNat 64 0 = U from BitVec.add_zero _]; exact rwU b
    have rwU7 : ∀ b, RwN (T7 b).mem U 1 := fun b => by
      rw [m7]; exact rwN_write64 W p.arg.a1 (rwU1 b)
    have u7 : ∀ b, (T7 b).mem.read8 U = u := fun b => by
      rw [m7, mb_read8_write64_ne _ _ _ _ UW, hu b]
    -- ldurb w0, [x2, #-0x96]
    have hea7 : ∀ b, evalAddrMode (T7 b) (.UnscaledOffset (.gpr 2#5) 0xffffffffffffff6a#64)
        = (U, none) := fun b => by
      show ((T5 b).readReg64 (.gpr 2#5) + 0xffffffffffffff6a#64, none) = (U, none)
      rw [readReg64_gpr _ _ rfl, x25 b, show U = 0x10110ba#64 from hU]; rfl
    let T8 : Bool → State := fun b => { T7 b with
      regs := (T7 b).regs.write 0#5 (u.setWidth 64), pc := 0x100e934#64 + 4#64 }
    refine stepLdr 0x100e934#64 0xd934 .W32 .B8 0#5 (.UnscaledOffset (.gpr 2#5) 0xffffffffffffff6a#64) U
      (fun _ => u.setWidth 64) rfl rfl (by decide) (by decide) rfl g7 (fun b => rfl)
      (ra _ (by decide)) (fun b => rfl) hea7 rwU7 (fun b => ?_) ?_
    · show ldVal .W32 (((T7 b).mem.read8 U).zeroExtend 64) = _
      rw [u7 b]
      apply BitVec.eq_of_toNat_eq
      simp [ldVal]
    have g8 : Good T8 := fun b => g7 b
    -- orr w0, w0, #1
    let T9 : Bool → State := fun b => { T8 b with
      regs := (T8 b).regs.write 0#5 ((u ||| 1#8).setWidth 64), pc := 0x100e93c#64 }
    refine stepI 0x100e938#64 0xd938 (.logicalImm .W32 .ORR (.gpr 0#5) (.gpr 0#5) 0x100000001#64) T9 rfl g8
      (fun b => rfl) (ra _ (by decide)) (fun b => ?_) ?_
    · have h0 : (T8 b).regs.read 0#5 = u.setWidth 64 := by simp [T8, read_write]
      rw [exec_orrImm32 _ 0#5 0#5 _ ((u ||| 1#8).setWidth 64) rfl rfl (by
        rw [h0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_or, BitVec.getLsbD_setWidth])]
      rfl
    have g9 : Good T9 := fun b => g7 b
    -- sturb w0, [x2, #-0x96]
    let T10 : Bool → State := fun b => { T9 b with
      mem := (T9 b).mem.writeSized .B8 U ((u ||| 1#8).setWidth 64), pc := 0x100e93c#64 + 4#64 }
    refine stepStr 0x100e93c#64 0xd93c .B8 (.gpr 0#5) (.UnscaledOffset (.gpr 2#5) 0xffffffffffffff6a#64) U
      (fun _ => (u ||| 1#8).setWidth 64) rfl rfl (by decide) (by decide) g9 (fun b => rfl)
      (ra _ (by decide)) (fun b => rfl) (fun b => hea7 b) (fun b => rwU7 b)
      (fun b => by simp [CpuState.readReg64, T9, read_write]) ?_
    have tr8 : ((u ||| 1#8).setWidth 64).truncate 8 = u ||| 1#8 := by simp
    have m10 : ∀ b, (T10 b).mem = ((E b).mem.write64 W p.arg.a1).write8 U (u ||| 1#8) := fun b => by
      show ((E b).mem.write64 W p.arg.a1).write8 U (((u ||| 1#8).setWidth 64).truncate 8) = _
      rw [tr8]
    have g10 : Good T10 := fun b => ⟨by
      rw [m10]
      exact code_write8 _ (g7 b).1 (by
        have := rwU7 b 0 (by omega)
        rwa [show U + BitVec.ofNat 64 0 = U from BitVec.add_zero _] at this),
      (gE b).2.1, (gE b).2.2⟩
    -- mov w0, #0
    let T11 : Bool → State := fun b => { T10 b with regs := (T10 b).regs.write 0#5 0#64, pc := 0x100e944#64 }
    refine stepI 0x100e940#64 0xd940 (.moveWide .W32 .MOVZ (.gpr 0#5) 0#16 0) T11 rfl g10 (fun b => rfl)
      (ra _ (by decide)) (fun b => ?_) ?_
    · rw [exec_movz32 _ 0#5 0#16 rfl]; rfl
    have g11 : Good T11 := fun b => g10 b
    let T12 : Bool → State := fun b => { T11 b with pc := (E b).regs.read 30 }
    refine stepI 0x100e944#64 0xd944 (.ret (.gpr 30#5)) T12 rfl g11 (fun b => rfl)
      (ra _ (by decide)) (fun b => ?_) ?_
    · have h : (T11 b).readReg64 (.gpr 30#5) = (E b).regs.read 30 := by
        simp [T11, T10, T9, T8, T7, T6, CpuState.readReg64, read_write, r30 b]
      simp only [execInstPure, h, CpuState.setPC]
      rfl
    have rr : ∀ b, (T12 b).regs = (((T5 b).regs.write 0#5 (u.setWidth 64)).write 0#5
        ((u ||| 1#8).setWidth 64)).write 0#5 0#64 := fun b => rfl
    have m12 : ∀ b, (T12 b).mem = ((E b).mem.write64 W p.arg.a1).write8 U (u ||| 1#8) := m10
    let A : BitVec 64 → Prop := fun a =>
      PlainOut (pthShape 2 [(tsdWord p.arg.tsd p.arg.a0, 8), (tsdUsedAddr p.arg.tp, 1)] p) a ∨
        stackBelow p.stackLo (E false).sp a
    refine Reach.done (fun b => Or.inl ⟨(gE b).2.1, rfl, rfl⟩) ⟨?_, fun b => ?_⟩
    · refine ⟨fun b => (gE b).2.1, fun b => rfl, fun b => rfl, fun b i hi => ?_, fun b => rfl,
        fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, hlow.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun b => ?_, fun a _ hs => ?_, ?_⟩
      · rw [rr, rr5]
        repeat rw [hi_write _ _ _ _ hi (by decide)]
      · rw [m12]
        have w1 := Wrote.w64 (A := fun a => PlainOut (pthShape 2 [(tsdWord p.arg.tsd p.arg.a0, 8),
            (tsdUsedAddr p.arg.tp, 1)] p) a ∨ stackBelow p.stackLo (E b).sp a) (m := (E b).mem)
          p.arg.a1 (fun i hi => Or.inl ⟨(W, 8), by simp [pthShape, W], mb_inBuf nwW hi⟩) (rwW b)
        exact w1.trans (Wrote.w8 _ (Or.inl ⟨(U, 1), by simp [pthShape, U],
          ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩) (w1.isRw (rwU b)))
      · rw [m12, m12]
        exact mb_read8_write8_congr _ _ (mb_read8_write64_congr _ _ (hlow.2.2.2.2.2.2.1 a hs))
      · rw [rr, rr]; simp [read_write]
    · refine ⟨?_, ?_, ?_⟩
      · show ((T12 b).regs.read 0#5).setWidth 32 = 0#32
        rw [rr]; simp [read_write]
      · show readLe (T12 b).mem W 8 = _
        rw [readLe_8, m12]
        have : (((E b).mem.write64 W p.arg.a1).write8 U (u ||| 1#8)).read64 W =
            ((E b).mem.write64 W p.arg.a1).read64 W :=
          read64_congr (P := fun y => y ≠ U) (fun y hy => by rw [read8_write8, if_neg hy]) W
            (fun i hi e => UW i hi e.symm)
        rw [this, read64_write64_same]
      · show (T12 b).mem.read8 U = _
        have hne : ¬ readLe (E b).mem W 8 = p.arg.a1.toNat := by
          rw [readLe_8, hv4 b]; exact fun e => heq (BitVec.eq_of_toNat_eq e)
        rw [if_neg hne, m12, read8_write8, if_pos rfl, hu b]

end Q790

end
end

section
section
/-! # q790: `pthread_mutex_lock` of a free normal mutex (`PthreadOk.mutexLock`) -/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

theorem returnSites_mutexLock : returnSites mutexLockAddr = [0x10067bc#64, 0x100685c#64] := by
  decide +kernel

theorem aligned4 (a : BitVec 64) (h : a.toNat % 4 = 0) : MemWidth.W32.isAligned a = true := by
  have e : a &&& 3#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using h
  simp [MemWidth.isAligned, e]

/-- The lock loop's head (`0x100dd28`): memory as at entry, `x1` the lock word, `x3 = 16`, the
store-exclusive oracle `l` in both runs. -/
structure LockInv (E : Bool → State) (a : BitVec 64) (l : List Bool) (S : Bool → State) : Prop where
  good : Good S
  pc : ∀ b, (S b).pc = 0x100dd28#64
  mem : ∀ b, (S b).mem = (E b).mem
  excl : ∀ b, (S b).exclFails = l
  x1 : ∀ b, (S b).regs.read 1#5 = a + 4#64
  x3 : ∀ b, (S b).regs.read 3#5 = 16#64
  fx : ∀ b, Fx (E b) (S b)

theorem mutexLockOk (k : State → State) :
    PlainCall (kernelProgram k) mutexLockAddr (fun p => pthShape 1 [(p.arg.a0 + 4#64, 4)] p)
      (fun p s => p.arg.a0.toNat % 4 = 0 ∧ PubIn p s (p.arg.a0, 40) ∧
        (readLe s.mem p.arg.a0 4) % 16 = 0 ∧ readLe s.mem (p.arg.a0 + 4#64) 4 = 0)
      pthSecOut
      (fun p _ s => retInt s = 0#32 ∧ readLe s.mem (p.arg.a0 + 4#64) 4 = 16) := by
  refine pth_call fun p E hpc gE himg hpre hlow => ?_
  have hx0 : ∀ b, (E b).regs.read 0#5 = p.arg.a0 := fun b =>
    (hpre b).2.2.2.1.1.1 0 (by simp [pthShape]) (by omega)
  have hal : p.arg.a0.toNat % 4 = 0 := (hpre false).2.2.2.2.1
  have P40 : ∀ b, PubBytes p.sec (E b) (p.arg.a0, 40) := fun b => (hpre b).2.2.2.2.2.1.1
  have nwO : (p.arg.a0 + 4#64).toNat + 4 ≤ 2 ^ 64 :=
    ((hpre false).2.2.2.1.2.2.2.2.2.2.1 (p.arg.a0 + 4#64, 4) (by simp [pthShape])).2
  have rwO : ∀ b, RwN (E b).mem (p.arg.a0 + 4#64) 4 := fun b i hi =>
    (hpre b).2.2.2.1.2.2.2.2.2.2.2.2.1 _ (by simp [pthShape]) _ (mb_inBuf nwO hi)
  have lock0 : ∀ b, (E b).mem.read32 (p.arg.a0 + 4#64) = 0#32 := fun b => by
    have := (hpre b).2.2.2.2.2.2.2
    rw [readLe_4] at this
    exact BitVec.eq_of_toNat_eq this
  have alO : MemWidth.W32.isAligned (p.arg.a0 + 4#64) = true := by
    apply aligned4
    have := (P40 false).1
    rw [BitVec.toNat_add]; simp; omega
  let v0 : BitVec 32 := (E false).mem.read32 p.arg.a0
  have hv0 : ∀ b, (E b).mem.read32 p.arg.a0 = v0 := by
    intro b; cases b
    · rfl
    · exact (mb_pub32 hlow _ (fun i hi => mb_pubSec (P40 false) i (by omega))).symm
  have v0m : v0.toNat % 16 = 0 := by
    have := (hpre false).2.2.2.2.2.2.1
    rwa [readLe_4] at this
  have hra : ∀ b, (E b).regs.read 30 = 0x10067bc#64 ∨ (E b).regs.read 30 = 0x100685c#64 := by
    intro b
    have := (hpre b).2.2.1
    rw [returnSites_mutexLock] at this
    simpa using this
  have ra : ∀ pcv : BitVec 64, pcv ≠ 0x10067bc#64 → pcv ≠ 0x100685c#64 →
      ∀ b, pcv ≠ (E b).regs.read 30 := by
    intro pcv h1 h2 b; rcases hra b with h | h <;> rw [h] <;> assumption
  -- the lock loop, by induction on the store-exclusive oracle
  have loop : ∀ l S, LockInv E p.arg.a0 l S →
      Reach k E S (fun T => Fin p.sec p.stackLo (pthShape 1 [(p.arg.a0 + 4#64, 4)] p) E T ∧
        ∀ b, retInt (T b) = 0#32 ∧ readLe (T b).mem (p.arg.a0 + 4#64) 4 = 16) := by
    refine reach_excl' fun l S hI ih => ?_
    -- ldaxr w2, [x1]
    let T1 : Bool → State := fun b => { S b with regs := (S b).regs.write 2#5 0#64, pc := 0x100dd28#64 + 4#64 }
    refine stepLdxr32 0x100dd28#64 0xcd28 true 1#5 2#5 (p.arg.a0 + 4#64) (fun _ => 0#64) T1 rfl rfl
      hI.good hI.pc (ra _ (by decide) (by decide)) (fun b => by rw [readReg64_gpr _ _ rfl, hI.x1 b])
      alO (fun b => by rw [hI.mem b]; exact rwO b) (fun b => by rw [hI.mem b, lock0 b]; rfl)
      (fun b => rfl) ?_
    have g1 : Good T1 := fun b => hI.good b
    -- cbnz w2 (not taken)
    let T2 : Bool → State := fun b => { T1 b with pc := 0x100dd30#64 }
    refine stepI 0x100dd2c#64 0xcd2c (.cbz .W32 true (.gpr 2#5) 0x14#64) T2 rfl g1 (fun b => rfl)
      (ra _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_cbnz32 _ _ _ rfl]
      have : ((T1 b).regs.read 2#5).setWidth 32 = 0#32 := by simp [T1, read_write]
      rw [if_pos this]; rfl
    have g2 : Good T2 := fun b => hI.good b
    have x1' : ∀ b, (T2 b).readReg64 (.gpr 1#5) = p.arg.a0 + 4#64 := fun b => by
      rw [readReg64_gpr _ _ rfl]; simp [T2, T1, read_write, hI.x1 b]
    cases hf : l.headD false
    · -- stlxr succeeds
      let T3 : Bool → State := fun b => { T2 b with
        exclFails := (T2 b).exclFails.tail,
        mem := (T2 b).mem.writeSized .W32 (p.arg.a0 + 4#64) 16#64,
        regs := (T2 b).regs.write 2#5 0#64, pc := 0x100dd30#64 + 4#64 }
      refine stepStxr32Ok 0x100dd30#64 0xcd30 true 2#5 1#5 3#5 (p.arg.a0 + 4#64) (fun _ => 16#64) T3
        rfl rfl g2 (fun b => rfl) (ra _ (by decide) (by decide)) x1' alO
        (fun b => by show RwN (S b).mem _ 4; rw [hI.mem b]; exact rwO b)
        (fun b => by rw [readReg64_gpr _ _ rfl]; simp [T2, T1, read_write, hI.x3 b])
        (fun b => by show (S b).exclFails.headD false = false; rw [hI.excl b]; exact hf)
        (fun b => rfl) ?_
      have m3 : ∀ b, (T3 b).mem = (E b).mem.write32 (p.arg.a0 + 4#64) 16#32 := fun b => by
        show (S b).mem.write32 _ _ = _; rw [hI.mem b]; rfl
      have g3 : Good T3 := fun b => ⟨by rw [m3]; exact code_write32 _ (gE b).1 (rwO b),
        (hI.good b).2.1, (hI.good b).2.2⟩
      -- cbnz w2 (not taken)
      let T4 : Bool → State := fun b => { T3 b with pc := 0x100dd38#64 }
      refine stepI 0x100dd34#64 0xcd34 (.cbz .W32 true (.gpr 2#5) 0xfffffffffffffff4#64) T4 rfl g3
        (fun b => rfl) (ra _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [exec_cbnz32 _ _ _ rfl]
        have : ((T3 b).regs.read 2#5).setWidth 32 = 0#32 := by simp [T3, read_write]
        rw [if_pos this]; rfl
      have g4 : Good T4 := fun b => g3 b
      -- mov w0, #0
      let T5 : Bool → State := fun b => { T4 b with regs := (T4 b).regs.write 0#5 0#64, pc := 0x100dd3c#64 }
      refine stepI 0x100dd38#64 0xcd38 (.moveWide .W32 .MOVZ (.gpr 0#5) 0#16 0) T5 rfl g4 (fun b => rfl)
        (ra _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [exec_movz32 _ 0#5 0#16 rfl]; rfl
      have g5 : Good T5 := fun b => g3 b
      have rr5 : ∀ b, (T5 b).regs = ((((S b).regs.write 2#5 0#64).write 2#5 0#64).write 0#5 0#64) :=
        fun b => rfl
      have hi5 : ∀ b (i : BitVec 5), 18 < i.toNat → (T5 b).regs.read i = (E b).regs.read i := by
        intro b i hi
        rw [rr5, hi_write _ _ _ _ hi (by decide), hi_write _ _ _ _ hi (by decide),
          hi_write _ _ _ _ hi (by decide)]
        exact (hI.fx b).regs i hi
      -- ret
      let T6 : Bool → State := fun b => { T5 b with pc := (E b).regs.read 30 }
      refine stepI 0x100dd3c#64 0xcd3c (.ret (.gpr 30#5)) T6 rfl g5 (fun b => rfl)
        (ra _ (by decide) (by decide)) (fun b => ?_) ?_
      · have h : (T5 b).readReg64 (.gpr 30#5) = (E b).regs.read 30 := by
          rw [readReg64_gpr _ _ rfl]; exact hi5 b 30 (by decide)
        simp only [execInstPure, h, CpuState.setPC]
        rfl
      have m6 : ∀ b, (T6 b).mem = (E b).mem.write32 (p.arg.a0 + 4#64) 16#32 := m3
      refine Reach.done (fun b => Or.inl ⟨(hI.good b).2.1, rfl, (hI.fx b).sp⟩) ⟨?_, fun b => ?_⟩
      · refine ⟨fun b => (hI.good b).2.1, fun b => rfl, fun b => (hI.fx b).sp, fun b i hi => hi5 b i hi,
          fun b => (hI.fx b).vregs, fun b => (hI.fx b).tp, fun b => (hI.fx b).fpsr,
          fun b => (hI.fx b).dit, fun b => (hI.fx b).os, ?_, fun b => ?_, fun a _ hs => ?_, ?_⟩
        · show (S false).exclFails.tail = (S true).exclFails.tail
          rw [hI.excl, hI.excl]
        · rw [m6]
          exact Wrote.w32 _ (fun i hi => Or.inl ⟨_, by simp [pthShape], mb_inBuf nwO hi⟩) (rwO b)
        · rw [m6, m6]
          exact mb_read32_write32_congr _ _ (hlow.2.2.2.2.2.2.1 a hs)
        · show ((T5 false).regs.read 0#5) = (T5 true).regs.read 0#5
          rw [rr5, rr5]; simp [read_write]
      · refine ⟨?_, ?_⟩
        · show ((T5 b).regs.read 0#5).setWidth 32 = 0#32
          rw [rr5]; simp [read_write]
        · rw [m6, readLe_4, read32_write32_same]; rfl
    · -- stlxr fails: back to the loop head
      obtain ⟨x, t, hl⟩ : ∃ x t, l = x :: t := by
        cases l with
        | nil => simp at hf
        | cons x t => exact ⟨x, t, rfl⟩
      let T3 : Bool → State := fun b => { T2 b with
        exclFails := (T2 b).exclFails.tail,
        regs := (T2 b).regs.write 2#5 1#64, pc := 0x100dd30#64 + 4#64 }
      refine stepStxr32Fail 0x100dd30#64 0xcd30 true 2#5 1#5 3#5 (p.arg.a0 + 4#64) T3
        rfl rfl g2 (fun b => rfl) (ra _ (by decide) (by decide)) x1' alO
        (fun b => by show RwN (S b).mem _ 4; rw [hI.mem b]; exact rwO b)
        (fun b => by show (S b).exclFails.headD false = true; rw [hI.excl b]; exact hf)
        (fun b => rfl) ?_
      have g3 : Good T3 := fun b => hI.good b
      -- cbnz w2 (taken)
      let T4 : Bool → State := fun b => { T3 b with pc := 0x100dd28#64 }
      refine stepI 0x100dd34#64 0xcd34 (.cbz .W32 true (.gpr 2#5) 0xfffffffffffffff4#64) T4 rfl g3
        (fun b => rfl) (ra _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [exec_cbnz32 _ _ _ rfl]
        have : ¬ ((T3 b).regs.read 2#5).setWidth 32 = 0#32 := by simp [T3, read_write]
        rw [if_neg this]
        have e : (T3 b).pc + 0xfffffffffffffff4#64 = 0x100dd28#64 := by
          show (0x100dd30#64 + 4#64) + 0xfffffffffffffff4#64 = 0x100dd28#64; decide
        rw [e]
      refine ih x t hl T4 ⟨fun b => hI.good b, fun b => rfl, fun b => hI.mem b, fun b => ?_,
        fun b => ?_, fun b => ?_, fun b => ?_⟩
      · show (S b).exclFails.tail = t; rw [hI.excl b, hl]; rfl
      · simp [T4, T3, T2, T1, read_write, hI.x1 b]
      · simp [T4, T3, T2, T1, read_write, hI.x3 b]
      · exact (hI.fx b).upd _ _ _ _ _ (fun j hj => by
          simp only [T4, T3, T2, T1]
          rw [hi_write _ _ _ _ hj (by decide), hi_write _ _ _ _ hj (by decide)])
  -- ldr w1, [x0]
  let T1 : Bool → State := fun b => { E b with
    regs := (E b).regs.write 1#5 (v0.setWidth 64), pc := 0x100dd14#64 + 4#64 }
  refine stepLdrR 0x100dd14#64 0xcd14 .W32 .W32 1#5 (.Offset (.gpr 0#5) 0#64) p.arg.a0
    (fun _ => v0.setWidth 64) T1 rfl rfl gE hpc (ra _ (by decide) (by decide)) (fun b => rfl)
    (fun b => by simp [evalAddrMode, CpuState.readReg64, hx0 b])
    (fun b => canRead_of (fun i hi => mb_pubRead (P40 b) i (by simp [MemWidth.bytes] at hi; omega)))
    (fun b => by simp [ldVal, Mem.readSized, hv0 b]) (fun b => rfl) ?_
  have g1 : Good T1 := fun b => gE b
  -- tst x1, #0xf
  have hz : v0.setWidth 64 &&& 0xf#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0xf#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using v0m
  let T2 : Bool → State := fun b => { T1 b with
    pstate := { n := (0#64 : BitVec 64).msb, z := (0#64 == 0#64), c := false, v := false },
    pc := 0x100dd1c#64 }
  refine stepI 0x100dd18#64 0xcd18 (.logicalImm .W64 .ANDS .xzr (.gpr 1#5) 0xf#64) T2 rfl g1
    (fun b => rfl) (ra _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_tstImm64 _ _ _ rfl]
    have : (T1 b).regs.read 1#5 = v0.setWidth 64 := by simp [T1, read_write]
    rw [this, hz]; rfl
  have g2 : Good T2 := fun b => gE b
  -- b.ne (not taken)
  let T3 : Bool → State := fun b => { T2 b with pc := 0x100dd20#64 }
  refine stepI 0x100dd1c#64 0xcd1c (.bCond .NE 0x28#64) T3 rfl g2 (fun b => rfl)
    (ra _ (by decide) (by decide)) (fun b => ?_) ?_
  · have hc : ConditionHolds .NE (T2 b).pstate = false := rfl
    simp only [execInstPure, hc, Bool.false_eq_true, if_false, CpuState.advancePC]; rfl
  have g3 : Good T3 := fun b => gE b
  -- add x1, x0, #4
  let T4 : Bool → State := fun b => { T3 b with
    regs := (T3 b).regs.write 1#5 (p.arg.a0 + 4#64), pc := 0x100dd24#64 }
  refine stepI 0x100dd20#64 0xcd20 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 0#5) 4#12 false) T4 rfl g3
    (fun b => rfl) (ra _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addImm64 _ _ _ _ rfl rfl]
    have : (T3 b).regs.read 0#5 = p.arg.a0 := by simp [T3, T2, T1, read_write, hx0 b]
    rw [this]; rfl
  have g4 : Good T4 := fun b => gE b
  -- mov w3, #16
  let T5 : Bool → State := fun b => { T4 b with
    regs := (T4 b).regs.write 3#5 16#64, pc := 0x100dd28#64 }
  refine stepI 0x100dd24#64 0xcd24 (.moveWide .W32 .MOVZ (.gpr 3#5) 16#16 0) T5 rfl g4 (fun b => rfl)
    (ra _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_movz32 _ 3#5 16#16 rfl]; rfl
  refine loop (E false).exclFails T5 ⟨fun b => gE b, fun b => rfl, fun b => rfl, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_⟩
  · cases b
    · rfl
    · exact hlow.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  · simp [T5, T4, read_write]
  · simp [T5, read_write]
  · exact (Fx.refl (E b)).upd _ _ _ _ _ (fun j hj => by
      simp only [T5, T4, T3, T2, T1]
      rw [hi_write _ _ _ _ hj (by decide), hi_write _ _ _ _ hj (by decide),
        hi_write _ _ _ _ hj (by decide)])

end Q790

end
end

section
section
/-! # q790: `pthread_mutex_unlock` of a held normal mutex (`PthreadOk.mutexUnlock`) -/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q790

theorem returnSites_mutexUnlock : returnSites mutexUnlockAddr = [0x10067d8#64, 0x1006894#64] := by
  decide +kernel

theorem aligned4' (a : BitVec 64) (h : a.toNat % 4 = 0) : MemWidth.W32.isAligned a = true := by
  have e : a &&& 3#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using h
  simp [MemWidth.isAligned, e]

theorem al16u (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 15#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

/-! ## The instructions on the path -/

section
variable (s : State)

theorem mu_movsp : execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) s
    = { s with regs := s.regs.write 29#5 s.sp, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, AddWithCarry64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem mu_mov64 : execInstPure (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 0#5) .LSL 0) s
    = { s with regs := s.regs.write 22#5 (s.regs.read 0#5), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem mu_mvn : execInstPure (.logicalShift .W32 .ORN (.gpr 24#5) .xzr (.gpr 23#5) .LSL 0) s
    = { s with
        regs := s.regs.write 24#5 (BitVec.setWidth 64 (~~~BitVec.setWidth 32 (s.regs.read 23#5)))
        pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem mu_ands (h : BitVec.setWidth 32 (s.regs.read 23#5) &&& 15#32 = 0#32) :
    execInstPure (.logicalImm .W32 .ANDS (.gpr 26#5) (.gpr 23#5) 0xf0000000f#64) s
    = { s with
        regs := s.regs.write 26#5 0#64
        pstate := { n := false, z := true, c := false, v := false }
        pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    CpuState.setPState, h]

theorem mu_and24 : execInstPure (.logicalImm .W32 .AND (.gpr 24#5) (.gpr 24#5) 0x8000000080#64) s
    = { s with
        regs := s.regs.write 24#5 (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.read 24#5)) &&& 128#64)
        pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem mu_and21 (h : BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.read 23#5)) &&& 8#64 = 0#64) :
    execInstPure (.logicalImm .W32 .AND (.gpr 21#5) (.gpr 23#5) 0x800000008#64) s
    = { s with regs := s.regs.write 21#5 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h]

theorem mu_tbz (h : (s.regs.read 23#5)[3] = false) :
    execInstPure (.tbz .W32 false (.gpr 23#5) 3 0x118#64) s = { s with pc := s.pc + 0x118#64 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC, h]

/-- The flags of `cmp w_n, #0` with `w_n = 0`. -/
def mbZ : PState := (AddWithCarry32 0#32 4294967295#32 true).2

theorem mu_cmp0 (n : BitVec 5) (hn : (n == 31#5) = false) (h : s.regs.read n = 0#64) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) 0#12 false) s
    = { s with pstate := mbZ, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, h, hn, mbZ]

theorem mu_lsr (h : s.regs.read 0#5 = 16#64) :
    execInstPure (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 0#5) 31 31) s
    = { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalBitfield, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h]

theorem mu_csinc (h : s.regs.read 0#5 = 0#64) (hc : ConditionHolds .EQ s.pstate = true) :
    execInstPure (.condSelect .W32 .CSINC (.gpr 21#5) (.gpr 0#5) .xzr .EQ) s
    = { s with regs := s.regs.write 21#5 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h, hc]

theorem mu_ccmp (hc : ConditionHolds .NE s.pstate = false) :
    execInstPure (.condCompareImm .W32 true (.gpr 24#5) 0#5 0#4 .NE) s
    = { s with pstate := PState.ofBits4 0#4, pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.advancePC, CpuState.setPState, hc]

theorem mu_cbz21 (h : s.regs.read 21#5 = 0#64) :
    execInstPure (.cbz .W32 false (.gpr 21#5) 0xffffffffffffffb8#64) s
    = { s with pc := s.pc + 0xffffffffffffffb8#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, CpuState.setPC, h]

theorem mu_mov32 (h : s.regs.read 19#5 = 0#64) :
    execInstPure (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) s
    = { s with regs := s.regs.write 0#5 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h]

end

/-- The registers saved in slot `i` of the frame: `x29`, `x30`, `x19`, …, `x28`. -/
def svR : Nat → BitVec 5
  | 0 => 29#5
  | 1 => 30#5
  | n + 2 => BitVec.ofNat 5 (19 + n)

/-- The registers above `x18` other than `x29`, `x30` and `x31`. -/
theorem hiRegs (i : BitVec 5) (h : 18 < i.toNat) :
    i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨
      i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 ∨ i = 31#5 := by
  have := i.isLt
  bv_omega

/-- What the unlock run keeps of the entry besides registers and memory. -/
structure Fz (E T : State) : Prop where
  vregs : T.vregs = E.vregs
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  os : T.os = E.os

/-- The unlock loop's head (`0x100e460`). -/
structure UlInv (E : Bool → State) (a sp' c24 : BitVec 64) (MF : Bool → Memory) (l : List Bool)
    (S : Bool → State) : Prop where
  good : Good S
  pc : ∀ b, (S b).pc = 0x100e460#64
  sp : ∀ b, (S b).sp = sp'
  mem : ∀ b, (S b).mem = MF b
  excl : ∀ b, (S b).exclFails = l
  x20 : ∀ b, (S b).regs.read 20#5 = a + 4#64
  x21 : ∀ b, (S b).regs.read 21#5 = 0#64
  x24 : ∀ b, (S b).regs.read 24#5 = c24
  x26 : ∀ b, (S b).regs.read 26#5 = 0#64
  x27 : ∀ b, (S b).regs.read 27#5 = 0#64
  r31 : ∀ b, (S b).regs.read 31#5 = (E b).regs.read 31#5
  fz : ∀ b, Fz (E b) (S b)

theorem mutexUnlockOk (k : State → State) :
    PlainCall (kernelProgram k) mutexUnlockAddr (fun p => pthShape 1 [(p.arg.a0 + 4#64, 4)] p)
      (fun p s => p.arg.a0.toNat % 4 = 0 ∧ PubIn p s (p.arg.a0, 40) ∧
        (readLe s.mem p.arg.a0 4) % 16 = 0 ∧
        readLe s.mem (p.arg.a0 + 4#64) 4 = 16 ∧ readLe s.mem (p.arg.a0 + 8#64) 4 = 0)
      pthSecOut
      (fun p _ s => retInt s = 0#32 ∧ readLe s.mem (p.arg.a0 + 4#64) 4 = 0) := by
  refine pth_call fun p E hpc gE himg hpre hlow => ?_
  have hx0 : ∀ b, (E b).regs.read 0#5 = p.arg.a0 := fun b =>
    (hpre b).2.2.2.1.1.1 0 (by simp [pthShape]) (by omega)
  have hal : p.arg.a0.toNat % 4 = 0 := (hpre false).2.2.2.2.1
  have P40 : ∀ b, PubBytes p.sec (E b) (p.arg.a0, 40) := fun b => (hpre b).2.2.2.2.2.1.1
  have nwO : (p.arg.a0 + 4#64).toNat + 4 ≤ 2 ^ 64 :=
    ((hpre false).2.2.2.1.2.2.2.2.2.2.1 (p.arg.a0 + 4#64, 4) (by simp [pthShape])).2
  have rwO : ∀ b, RwN (E b).mem (p.arg.a0 + 4#64) 4 := fun b i hi =>
    (hpre b).2.2.2.1.2.2.2.2.2.2.2.2.1 _ (by simp [pthShape]) _ (mb_inBuf nwO hi)
  have lock16 : ∀ b, (E b).mem.read32 (p.arg.a0 + 4#64) = 16#32 := fun b => by
    have := (hpre b).2.2.2.2.2.2.2.1
    rw [readLe_4] at this
    exact BitVec.eq_of_toNat_eq this
  have wait0 : ∀ b, (E b).mem.read32 (p.arg.a0 + 8#64) = 0#32 := fun b => by
    have := (hpre b).2.2.2.2.2.2.2.2
    rw [readLe_4] at this
    exact BitVec.eq_of_toNat_eq this
  have alO : MemWidth.W32.isAligned (p.arg.a0 + 4#64) = true := by
    apply aligned4'
    have := (P40 false).1
    rw [BitVec.toNat_add]; simp; omega
  let v0 : BitVec 32 := (E false).mem.read32 p.arg.a0
  have hv0 : ∀ b, (E b).mem.read32 p.arg.a0 = v0 := by
    intro b; cases b
    · rfl
    · exact (mb_pub32 hlow _ (fun i hi => mb_pubSec (P40 false) i (by omega))).symm
  have v0m : v0.toNat % 16 = 0 := by
    have := (hpre false).2.2.2.2.2.2.1
    rwa [readLe_4] at this
  have hra : ∀ b, (E b).regs.read 30 = 0x10067d8#64 ∨ (E b).regs.read 30 = 0x1006894#64 := by
    intro b
    have := (hpre b).2.2.1
    rw [returnSites_mutexUnlock] at this
    simpa using this
  have ra : ∀ pcv : BitVec 64, pcv ≠ 0x10067d8#64 → pcv ≠ 0x1006894#64 →
      ∀ b, pcv ≠ (E b).regs.read 30 := by
    intro pcv h1 h2 b; rcases hra b with h | h <;> rw [h] <;> assumption
  -- the stack frame
  let SP : BitVec 64 := (E false).sp
  have hsp : ∀ b, (E b).sp = SP := by
    intro b; cases b
    · rfl
    · exact hlow.2.2.2.2.2.2.2.1.symm
  have hst : ∀ b, StackOk p.stackLo pthStackNeed (E b) := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := (hpre b).2.2.2.1
    exact h
  have hSP : p.stackLo.toNat + 1024 ≤ SP.toNat := by have := (hst false).1; exact this
  have hSP16 : SP.toNat % 16 = 0 := (hpre false).2.1
  obtain ⟨sp', hsp'⟩ : ∃ x : BitVec 64, x = SP + 0xffffffffffffffa0#64 := ⟨_, rfl⟩
  have spn : sp'.toNat = SP.toNat - 96 := by
    rw [hsp', BitVec.toNat_add, show (0xffffffffffffffa0#64).toNat = 18446744073709551520 from rfl]
    have := SP.isLt
    omega
  have stk : ∀ j, j < 96 → stackBelow p.stackLo SP (sp' + BitVec.ofNat 64 j) := by
    intro j hj
    have := SP.isLt
    unfold stackBelow
    rw [toNat_add_of sp' j (by omega), spn]
    omega
  have insS : ∀ i, i < 12 → InSet (stackBelow p.stackLo SP) (slot sp' i) 8 := by
    intro i hi j hj
    rw [slot_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stk _ (by omega)
  have rwS : ∀ b i, i < 12 → RwN (E b).mem (slot sp' i) 8 := fun b i hi j hj =>
    ((hst b).2.2 _ (by rw [hsp b]; exact insS i hi j hj)).1
  have spA : ∀ (s : State), s.sp = sp' → s.spAligned = true := by
    intro s h
    unfold CpuState.spAligned
    rw [h, al16u sp' (by rw [spn]; omega)]
    rfl
  let sv : Bool → Nat → BitVec 64 := fun b i => (E b).regs.read (svR i)
  let MF : Bool → Memory := fun b => mfr (E b).mem sp' (sv b) 12
  have WFn : ∀ b n, n ≤ 12 → Wrote (stackBelow p.stackLo SP) (E b).mem (mfr (E b).mem sp' (sv b) n) :=
    fun b n hn => mfr_wrote _ _ _ n (fun i hi => insS i (by omega)) (fun i hi => rwS b i (by omega))
  have stkRw : ∀ b x, stackBelow p.stackLo SP x → IsRw (E b).mem x := fun b x hx =>
    ((hst b).2.2 x (by rw [hsp b]; exact hx)).1
  -- bytes of the mutex are not on the stack
  have nsM : ∀ b i, i < 40 → ¬ stackBelow p.stackLo SP (p.arg.a0 + BitVec.ofNat 64 i) := fun b i hi => by
    have := (hpre b).2.2.2.2.2.1.2 _ (mb_inBuf (P40 b).1 hi)
    rwa [hsp b] at this
  have rdMF : ∀ b c, c + 4 ≤ 40 →
      (MF b).read32 (p.arg.a0 + BitVec.ofNat 64 c) = (E b).mem.read32 (p.arg.a0 + BitVec.ofNat 64 c) ∧
      (MF b).canRead (p.arg.a0 + BitVec.ofNat 64 c) 4 = true := by
    intro b c hc
    have w := WFn b 12 (Nat.le_refl _)
    have e : ∀ i, p.arg.a0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i = p.arg.a0 + BitVec.ofNat 64 (c + i) :=
      fun i => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨read32_congr (P := fun x => ¬ stackBelow p.stackLo SP x) (fun x hx => w.rd x hx) _
      (fun i hi => by rw [e]; exact nsM b _ (by omega)), canRead_of (fun i hi => ?_)⟩
    rw [e]
    exact mb_readable_congr (w.perm _) (w.vm _) (mb_pubRead (P40 b) _ (by omega))
  -- the values computed before the loop
  let c24a : BitVec 64 := BitVec.setWidth 64 (~~~BitVec.setWidth 32 (v0.setWidth 64))
  let c24 : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 c24a) &&& 128#64
  let MFin : Bool → Memory := fun b => (MF b).write32 (p.arg.a0 + 4#64) 0#32
  have nsO : ∀ (b : Bool) x, PlainOut (pthShape 1 [(p.arg.a0 + 4#64, 4)] p) x → ¬ stackBelow p.stackLo SP x := by
    intro b x ⟨y, hy, hx⟩
    have := (hpre b).2.2.2.1.2.2.2.2.2.2.2.2.2.1 y (List.mem_append_right _ hy) x hx
    rwa [hsp b] at this
  have inO : ∀ i, i < 4 → PlainOut (pthShape 1 [(p.arg.a0 + 4#64, 4)] p) (p.arg.a0 + 4#64 + BitVec.ofNat 64 i) :=
    fun i hi => ⟨_, by simp [pthShape], mb_inBuf nwO hi⟩
  have Wfin : ∀ b, Wrote (fun a => PlainOut (pthShape 1 [(p.arg.a0 + 4#64, 4)] p) a ∨
      stackBelow p.stackLo (E b).sp a) (E b).mem (MFin b) := by
    intro b
    have w := (WFn b 12 (Nat.le_refl _)).mono (B := fun a => PlainOut (pthShape 1 [(p.arg.a0 + 4#64, 4)] p) a ∨
      stackBelow p.stackLo (E b).sp a) (fun x hx => Or.inr (by rw [hsp b]; exact hx))
    exact w.trans (Wrote.w32 _ (fun i hi => Or.inl (inO i hi)) (w.rwN (rwO b)))
  have rwF : ∀ b j, j < 12 → RwN (MFin b) (slot sp' j) 8 := fun b j hj => (Wfin b).rwN (rwS b j hj)
  have slotV : ∀ b j, j < 12 → (MFin b).read64 (slot sp' j) = sv b j := by
    intro b j hj
    have ap : Apart (slot sp' j) 8 (p.arg.a0 + 4#64) 4 :=
      apart_set (A := fun y => ¬ stackBelow p.stackLo SP y)
        (fun i hi => by
          show ¬ stackBelow p.stackLo SP (p.arg.a0 + 4#64 + BitVec.ofNat 64 i)
          rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
          exact nsM b _ (by omega))
        (fun i hi h => h (insS j hj i hi))
    show ((MF b).write32 (p.arg.a0 + 4#64) 0#32).read64 (slot sp' j) = sv b j
    rw [read64_write32_apart _ _ _ _ ap]
    exact mfr_read _ _ _ 12 (by omega) j hj
  have codeF : ∀ b, Code (MFin b) := fun b =>
    code_wrote (gE b).1 (Wfin b) (fun x hx => by
      rcases hx with h | h
      · obtain ⟨y, hy, hx⟩ := h
        simp [pthShape] at hy; subst hy
        exact (hpre b).2.2.2.1.2.2.2.2.2.2.2.2.1 _ (by simp [pthShape]) x hx
      · exact ((hst b).2.2 x h).1)
  have spE : sp' + 0x60#64 = SP := by
    rw [hsp', BitVec.add_assoc]; exact BitVec.add_zero _
  have r0 : ∀ pcv : BitVec 64, 0x100e000 ≤ pcv.toNat → pcv.toNat < 0x100f000 →
      ∀ b, pcv ≠ (E b).regs.read 30 := fun pcv h1 h2 => ra pcv
    (fun e => by rw [e] at h1; simp at h1) (fun e => by rw [e] at h1; simp at h1)
  -- the unlock loop, by induction on the store-exclusive oracle
  have loop : ∀ l S, UlInv E p.arg.a0 sp' c24 MF l S →
      Reach k E S (fun T => Fin p.sec p.stackLo (pthShape 1 [(p.arg.a0 + 4#64, 4)] p) E T ∧
        ∀ b, retInt (T b) = 0#32 ∧ readLe (T b).mem (p.arg.a0 + 4#64) 4 = 0) := by
    refine reach_excl' fun l S hI ih => ?_
    -- ldaxr w0, [x20]
    let T1 : Bool → State := fun b => { S b with
      regs := (S b).regs.write 0#5 16#64, pc := 0x100e460#64 + 4#64 }
    refine stepLdxr32 0x100e460#64 0xd460 true 20#5 0#5 (p.arg.a0 + 4#64) (fun _ => 16#64) T1 rfl rfl
      hI.good hI.pc (r0 _ (by decide) (by decide)) (fun b => by rw [readReg64_gpr _ _ rfl, hI.x20 b])
      alO (fun b => by rw [hI.mem b]; exact (WFn b 12 (Nat.le_refl _)).rwN (rwO b))
      (fun b => by rw [hI.mem b, (rdMF b 4 (by omega)).1, lock16 b]; rfl) (fun b => rfl) ?_
    have g1 : Good T1 := fun b => hI.good b
    cases hf : l.headD false
    · -- stlxr w19, w21, [x20] succeeds
      let T2 : Bool → State := fun b => { T1 b with
        exclFails := (T1 b).exclFails.tail,
        mem := (T1 b).mem.writeSized .W32 (p.arg.a0 + 4#64) 0#64,
        regs := (T1 b).regs.write 19#5 0#64, pc := 0x100e464#64 + 4#64 }
      refine stepStxr32Ok 0x100e464#64 0xd464 true 19#5 20#5 21#5 (p.arg.a0 + 4#64) (fun _ => 0#64) T2
        rfl rfl g1 (fun b => rfl) (r0 _ (by decide) (by decide))
        (fun b => by rw [readReg64_gpr _ _ rfl]; simp [T1, read_write, hI.x20 b]) alO
        (fun b => by show RwN (S b).mem _ 4; rw [hI.mem b]; exact (WFn b 12 (Nat.le_refl _)).rwN (rwO b))
        (fun b => by rw [readReg64_gpr _ _ rfl]; simp [T1, read_write, hI.x21 b])
        (fun b => by show (S b).exclFails.headD false = false; rw [hI.excl b]; exact hf)
        (fun b => rfl) ?_
      have m2 : ∀ b, (T2 b).mem = MFin b := fun b => by
        show (S b).mem.write32 _ _ = _; rw [hI.mem b]; rfl
      have g2 : Good T2 := fun b => ⟨by rw [m2]; exact codeF b, (hI.good b).2.1, (hI.good b).2.2⟩
      -- cbnz w19 (not taken)
      let T3 : Bool → State := fun b => { T2 b with pc := 0x100e46c#64 }
      refine stepI 0x100e468#64 0xd468 (.cbz .W32 true (.gpr 19#5) 0xfffffffffffffff8#64) T3 rfl g2
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [exec_cbnz32 _ _ _ rfl]
        have : ((T2 b).regs.read 19#5).setWidth 32 = 0#32 := by simp [T2, read_write]
        rw [if_pos this]; rfl
      have g3 : Good T3 := fun b => g2 b
      -- cmp w27, #0
      let T4 : Bool → State := fun b => { T3 b with pstate := mbZ, pc := 0x100e470#64 }
      refine stepI 0x100e46c#64 0xd46c (.addSubImm .W32 .SUBS .xzr (.gpr 27#5) 0#12 false) T4 rfl g3
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [mu_cmp0 _ 27#5 rfl (by simp [T3, T2, T1, read_write, hI.x27 b])]; rfl
      have g4 : Good T4 := fun b => g2 b
      -- lsr w0, w0, #31
      let T5 : Bool → State := fun b => { T4 b with regs := (T4 b).regs.write 0#5 0#64, pc := 0x100e474#64 }
      refine stepI 0x100e470#64 0xd470 (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 0#5) 31 31) T5 rfl g4
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [mu_lsr _ (by simp [T4, T3, T2, T1, read_write])]; rfl
      have g5 : Good T5 := fun b => g2 b
      -- csinc w21, w0, wzr, eq
      let T6 : Bool → State := fun b => { T5 b with regs := (T5 b).regs.write 21#5 0#64, pc := 0x100e478#64 }
      refine stepI 0x100e474#64 0xd474 (.condSelect .W32 .CSINC (.gpr 21#5) (.gpr 0#5) .xzr .EQ) T6 rfl g5
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [mu_csinc _ (by simp [T5, read_write]) rfl]; rfl
      have g6 : Good T6 := fun b => g2 b
      -- cmp w26, #0
      let T7 : Bool → State := fun b => { T6 b with pstate := mbZ, pc := 0x100e47c#64 }
      refine stepI 0x100e478#64 0xd478 (.addSubImm .W32 .SUBS .xzr (.gpr 26#5) 0#12 false) T7 rfl g6
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [mu_cmp0 _ 26#5 rfl (by simp [T6, T5, T4, T3, T2, T1, read_write, hI.x26 b])]; rfl
      have g7 : Good T7 := fun b => g2 b
      -- ccmp w24, #0, #0, ne
      let T8 : Bool → State := fun b => { T7 b with pstate := PState.ofBits4 0#4, pc := 0x100e480#64 }
      refine stepI 0x100e47c#64 0xd47c (.condCompareImm .W32 true (.gpr 24#5) 0#5 0#4 .NE) T8 rfl g7
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [mu_ccmp _ rfl]; rfl
      have g8 : Good T8 := fun b => g2 b
      -- b.eq (not taken)
      let T9 : Bool → State := fun b => { T8 b with pc := 0x100e484#64 }
      refine stepI 0x100e480#64 0xd480 (.bCond .EQ 0x14#64) T9 rfl g8 (fun b => rfl)
        (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · have hc : ConditionHolds .EQ (T8 b).pstate = false := rfl
        simp only [execInstPure, hc, Bool.false_eq_true, if_false, CpuState.advancePC]; rfl
      have g9 : Good T9 := fun b => g2 b
      -- cbz w21 (taken)
      let T10 : Bool → State := fun b => { T9 b with pc := 0x100e43c#64 }
      refine stepI 0x100e484#64 0xd484 (.cbz .W32 false (.gpr 21#5) 0xffffffffffffffb8#64) T10 rfl g9
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [mu_cbz21 _ (by simp [T9, T8, T7, T6, read_write])]
        have e : (T9 b).pc + 0xffffffffffffffb8#64 = 0x100e43c#64 := by
          show 0x100e484#64 + 0xffffffffffffffb8#64 = 0x100e43c#64; decide
        rw [e]
      have g10 : Good T10 := fun b => g2 b
      -- mov w19, #0
      let T11 : Bool → State := fun b => { T10 b with regs := (T10 b).regs.write 19#5 0#64, pc := 0x100e440#64 }
      refine stepI 0x100e43c#64 0xd43c (.moveWide .W32 .MOVZ (.gpr 19#5) 0#16 0) T11 rfl g10
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [exec_movz32 _ 19#5 0#16 rfl]; rfl
      have g11 : Good T11 := fun b => g2 b
      -- mov w0, w19
      let T12 : Bool → State := fun b => { T11 b with regs := (T11 b).regs.write 0#5 0#64, pc := 0x100e444#64 }
      refine stepI 0x100e440#64 0xd440 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) T12 rfl
        g11 (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [mu_mov32 _ (by simp [T11, read_write])]; rfl
      have g12 : Good T12 := fun b => g2 b
      have sp12 : ∀ b, (T12 b).sp = sp' := fun b => hI.sp b
      have m12 : ∀ b, (T12 b).mem = MFin b := m2
      -- ldp x19, x20, [sp, #0x10]
      refine stepLdp 0x100e444#64 0xd444 19#5 20#5 (.Offset .sp 0x10#64) (slot sp' 2)
        (fun b => sv b 2) (fun b => sv b 3) rfl rfl (by decide) (by decide) rfl rfl g12 (fun b => rfl)
        (r0 _ (by decide) (by decide)) (fun b => spA _ (sp12 b))
        (fun b => by simp [evalAddrMode, CpuState.readReg64, sp12 b]; rfl)
        (fun b => by rw [m12]; exact rwF b 2 (by omega))
        (fun b => by rw [m12, slot_succ]; exact rwF b 3 (by omega))
        (fun b => by rw [m12]; exact slotV b 2 (by omega))
        (fun b => by rw [m12, slot_succ]; exact slotV b 3 (by omega)) ?_
      refine stepLdp 0x100e448#64 0xd448 21#5 22#5 (.Offset .sp 0x20#64) (slot sp' 4)
        (fun b => sv b 4) (fun b => sv b 5) rfl rfl (by decide) (by decide) rfl rfl (fun b => g2 b)
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => spA _ (sp12 b))
        (fun b => by show ((T12 b).sp + 0x20#64, none) = (slot sp' 4, none); rw [sp12 b]; rfl)
        (fun b => by show RwN (T12 b).mem _ 8; rw [m12]; exact rwF b 4 (by omega))
        (fun b => by show RwN (T12 b).mem (slot sp' 4 + 8#64) 8; rw [m12, slot_succ]; exact rwF b 5 (by omega))
        (fun b => by show (T12 b).mem.read64 (slot sp' 4) = _; rw [m12]; exact slotV b 4 (by omega))
        (fun b => by show (T12 b).mem.read64 (slot sp' 4 + 8#64) = _; rw [m12, slot_succ]; exact slotV b 5 (by omega)) ?_
      refine stepLdp 0x100e44c#64 0xd44c 23#5 24#5 (.Offset .sp 0x30#64) (slot sp' 6)
        (fun b => sv b 6) (fun b => sv b 7) rfl rfl (by decide) (by decide) rfl rfl (fun b => g2 b)
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => spA _ (sp12 b))
        (fun b => by show ((T12 b).sp + 0x30#64, none) = (slot sp' 6, none); rw [sp12 b]; rfl)
        (fun b => by show RwN (T12 b).mem _ 8; rw [m12]; exact rwF b 6 (by omega))
        (fun b => by show RwN (T12 b).mem (slot sp' 6 + 8#64) 8; rw [m12, slot_succ]; exact rwF b 7 (by omega))
        (fun b => by show (T12 b).mem.read64 (slot sp' 6) = _; rw [m12]; exact slotV b 6 (by omega))
        (fun b => by show (T12 b).mem.read64 (slot sp' 6 + 8#64) = _; rw [m12, slot_succ]; exact slotV b 7 (by omega)) ?_
      refine stepLdp 0x100e450#64 0xd450 25#5 26#5 (.Offset .sp 0x40#64) (slot sp' 8)
        (fun b => sv b 8) (fun b => sv b 9) rfl rfl (by decide) (by decide) rfl rfl (fun b => g2 b)
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => spA _ (sp12 b))
        (fun b => by show ((T12 b).sp + 0x40#64, none) = (slot sp' 8, none); rw [sp12 b]; rfl)
        (fun b => by show RwN (T12 b).mem _ 8; rw [m12]; exact rwF b 8 (by omega))
        (fun b => by show RwN (T12 b).mem (slot sp' 8 + 8#64) 8; rw [m12, slot_succ]; exact rwF b 9 (by omega))
        (fun b => by show (T12 b).mem.read64 (slot sp' 8) = _; rw [m12]; exact slotV b 8 (by omega))
        (fun b => by show (T12 b).mem.read64 (slot sp' 8 + 8#64) = _; rw [m12, slot_succ]; exact slotV b 9 (by omega)) ?_
      refine stepLdp 0x100e454#64 0xd454 27#5 28#5 (.Offset .sp 0x50#64) (slot sp' 10)
        (fun b => sv b 10) (fun b => sv b 11) rfl rfl (by decide) (by decide) rfl rfl (fun b => g2 b)
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => spA _ (sp12 b))
        (fun b => by show ((T12 b).sp + 0x50#64, none) = (slot sp' 10, none); rw [sp12 b]; rfl)
        (fun b => by show RwN (T12 b).mem _ 8; rw [m12]; exact rwF b 10 (by omega))
        (fun b => by show RwN (T12 b).mem (slot sp' 10 + 8#64) 8; rw [m12, slot_succ]; exact rwF b 11 (by omega))
        (fun b => by show (T12 b).mem.read64 (slot sp' 10) = _; rw [m12]; exact slotV b 10 (by omega))
        (fun b => by show (T12 b).mem.read64 (slot sp' 10 + 8#64) = _; rw [m12, slot_succ]; exact slotV b 11 (by omega)) ?_
      -- ldp x29, x30, [sp], #0x60
      refine stepLdpPost 0x100e458#64 0xd458 29#5 30#5 0x60#64 sp' (fun b => sv b 0) (fun b => sv b 1)
        rfl rfl (by decide) (by decide) rfl rfl (fun b => g2 b) (fun b => rfl)
        (r0 _ (by decide) (by decide)) (fun b => sp12 b) (fun b => spA _ (sp12 b))
        (fun b => by show RwN (T12 b).mem (slot sp' 0) 8; rw [m12]; exact rwF b 0 (by omega))
        (fun b => by show RwN (T12 b).mem (slot sp' 1) 8; rw [m12]; exact rwF b 1 (by omega))
        (fun b => by show (T12 b).mem.read64 (slot sp' 0) = _; rw [m12]; exact slotV b 0 (by omega))
        (fun b => by show (T12 b).mem.read64 (slot sp' 1) = _; rw [m12]; exact slotV b 1 (by omega)) ?_
        (fun b _ => by rw [spE, hsp b]; exact Nat.le_refl _)
      let RF : Bool → RegFile := fun b =>
        ((((((((((((T12 b).regs.write 19#5 (sv b 2)).write 20#5 (sv b 3)).write 21#5 (sv b 4)).write 22#5
          (sv b 5)).write 23#5 (sv b 6)).write 24#5 (sv b 7)).write 25#5 (sv b 8)).write 26#5
          (sv b 9)).write 27#5 (sv b 10)).write 28#5 (sv b 11)).write 29#5 (sv b 0)).write 30#5 (sv b 1)
      let TF : Bool → State := fun b => { T12 b with regs := RF b, sp := sp' + 0x60#64, pc := 0x100e45c#64 }
      refine mb_reach_congr (S' := TF) (fun b => rfl) ?_
      have gF : Good TF := fun b => g2 b
      -- ret
      let T19 : Bool → State := fun b => { TF b with pc := (E b).regs.read 30 }
      refine stepI 0x100e45c#64 0xd45c (.ret (.gpr 30#5)) T19 rfl gF (fun b => rfl)
        (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · have h : (TF b).readReg64 (.gpr 30#5) = (E b).regs.read 30 := by
          rw [readReg64_gpr _ _ rfl]
          show (RF b).read 30#5 = _
          simp [RF, read_write, sv, svR]
        simp only [execInstPure, h, CpuState.setPC]
        rfl
      have spF : ∀ b, (T19 b).sp = (E b).sp := fun b => by
        show sp' + 0x60#64 = _; rw [spE, hsp b]
      have r0F : ∀ b, (T19 b).regs.read 0#5 = 0#64 := fun b => by
        show (RF b).read 0#5 = _
        simp [RF, T12, read_write]
      refine Reach.done (fun b => Or.inl ⟨(g2 b).2.1, rfl, spF b⟩) ⟨?_, fun b => ?_⟩
      · refine ⟨fun b => (g2 b).2.1, fun b => rfl, spF, fun b i hi => ?_,
          fun b => (hI.fz b).vregs, fun b => (hI.fz b).tp, fun b => (hI.fz b).fpsr,
          fun b => (hI.fz b).dit, fun b => (hI.fz b).os, ?_, fun b => ?_, fun a ha hs => ?_, ?_⟩
        · show (RF b).read i = _
          rcases hiRegs i hi with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
            simp [RF, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, read_write, sv, svR, hI.r31 b]
        · show (S false).exclFails.tail = (S true).exclFails.tail
          rw [hI.excl, hI.excl]
        · show Wrote _ (E b).mem (T12 b).mem
          rw [m12]; exact Wfin b
        · show (T12 false).mem.read8 a = (T12 true).mem.read8 a
          rw [m12, m12]
          exact mb_read32_write32_congr _ _ (((WFn false 12 (Nat.le_refl _)).rd a (nsO false a ha)).trans
            ((hlow.2.2.2.2.2.2.1 a hs).trans ((WFn true 12 (Nat.le_refl _)).rd a (nsO true a ha)).symm))
        · exact (r0F false).trans (r0F true).symm
      · refine ⟨?_, ?_⟩
        · show ((T19 b).regs.read 0#5).setWidth 32 = 0#32
          rw [r0F]; rfl
        · show readLe (T12 b).mem _ 4 = 0
          rw [m12, readLe_4]
          show (((MF b).write32 (p.arg.a0 + 4#64) 0#32).read32 (p.arg.a0 + 4#64)).toNat = 0
          rw [read32_write32_same]; rfl
    · -- stlxr fails: back to the loop head
      obtain ⟨x, t, hl⟩ : ∃ x t, l = x :: t := by
        cases l with
        | nil => simp at hf
        | cons x t => exact ⟨x, t, rfl⟩
      let T2 : Bool → State := fun b => { T1 b with
        exclFails := (T1 b).exclFails.tail,
        regs := (T1 b).regs.write 19#5 1#64, pc := 0x100e464#64 + 4#64 }
      refine stepStxr32Fail 0x100e464#64 0xd464 true 19#5 20#5 21#5 (p.arg.a0 + 4#64) T2
        rfl rfl g1 (fun b => rfl) (r0 _ (by decide) (by decide))
        (fun b => by rw [readReg64_gpr _ _ rfl]; simp [T1, read_write, hI.x20 b]) alO
        (fun b => by show RwN (S b).mem _ 4; rw [hI.mem b]; exact (WFn b 12 (Nat.le_refl _)).rwN (rwO b))
        (fun b => by show (S b).exclFails.headD false = true; rw [hI.excl b]; exact hf)
        (fun b => rfl) ?_
      have g2 : Good T2 := fun b => hI.good b
      -- cbnz w19 (taken)
      let T3 : Bool → State := fun b => { T2 b with pc := 0x100e460#64 }
      refine stepI 0x100e468#64 0xd468 (.cbz .W32 true (.gpr 19#5) 0xfffffffffffffff8#64) T3 rfl g2
        (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
      · rw [exec_cbnz32 _ _ _ rfl]
        have : ¬ ((T2 b).regs.read 19#5).setWidth 32 = 0#32 := by simp [T2, read_write]
        rw [if_neg this]
        have e : (T2 b).pc + 0xfffffffffffffff8#64 = 0x100e460#64 := by
          show (0x100e464#64 + 4#64) + 0xfffffffffffffff8#64 = 0x100e460#64; decide
        rw [e]
      refine ih x t hl T3 ⟨fun b => hI.good b, fun b => rfl, fun b => hI.sp b, fun b => hI.mem b,
        fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
        fun b => ⟨(hI.fz b).vregs, (hI.fz b).tp, (hI.fz b).fpsr, (hI.fz b).dit, (hI.fz b).os⟩⟩
      · show (S b).exclFails.tail = t; rw [hI.excl b, hl]; rfl
      · simp [T3, T2, T1, read_write, hI.x20 b]
      · simp [T3, T2, T1, read_write, hI.x21 b]
      · simp [T3, T2, T1, read_write, hI.x24 b]
      · simp [T3, T2, T1, read_write, hI.x26 b]
      · simp [T3, T2, T1, read_write, hI.x27 b]
      · simp [T3, T2, T1, read_write, hI.r31 b]
  -- the prologue
  have WMn : ∀ b n, n ≤ 12 → Code (mfr (E b).mem sp' (sv b) n) := fun b n hn =>
    code_wrote (gE b).1 (WFn b n hn) (fun x hx => stkRw b x hx)
  have rwM : ∀ b n i, n ≤ 12 → i < 12 → RwN (mfr (E b).mem sp' (sv b) n) (slot sp' i) 8 :=
    fun b n i hn hi => (WFn b n hn).rwN (rwS b i hi)
  -- stp x29, x30, [sp, #-0x60]!
  refine stepStpPre 0x100e308#64 0xd308 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64 SP
    (fun b => sv b 0) (fun b => sv b 1) rfl rfl (by decide) (by decide) gE hpc
    (r0 _ (by decide) (by decide)) hsp
    (fun b => by unfold CpuState.spAligned; rw [hsp b, al16u SP hSP16]; rfl)
    (fun b => by rw [← hsp']; exact rwS b 0 (by omega))
    (fun b => by rw [← hsp']; exact rwS b 1 (by omega))
    (fun b => by rw [readReg64_gpr _ _ rfl]; rfl) (fun b => by rw [readReg64_gpr _ _ rfl]; rfl) ?_
    (fun b _ => by rw [← hsp', spn, hsp b]; omega)
  let U1 : Bool → State := fun b => { E b with
    mem := mfr (E b).mem sp' (sv b) 2, sp := sp', pc := 0x100e30c#64 }
  refine mb_reach_congr (S' := U1) (fun b => by rw [← hsp']; rfl) ?_
  -- mov x29, sp
  let RU2 : Bool → RegFile := fun b => (E b).regs.write 29#5 sp'
  let U2 : Bool → State := fun b => { E b with
    regs := RU2 b, mem := mfr (E b).mem sp' (sv b) 2, sp := sp', pc := 0x100e310#64 }
  refine stepI 0x100e30c#64 0xd30c (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) U2 rfl
    (fun b => ⟨WMn b 2 (by omega), (gE b).2.1, (gE b).2.2⟩) (fun b => rfl) (r0 _ (by decide) (by decide))
    (fun b => by rw [mu_movsp]; rfl) ?_
  -- stp x19, x20, [sp, #0x10]
  refine stepStp 0x100e310#64 0xd310 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64) (slot sp' 2)
    (fun b => sv b 2) (fun b => sv b 3) rfl rfl (by decide) (by decide)
    (fun b => ⟨WMn b 2 (by omega), (gE b).2.1, (gE b).2.2⟩)
    (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => spA _ rfl) (fun b => rfl)
    (fun b => rwM b 2 2 (by omega) (by omega))
    (fun b => by rw [slot_succ]; exact rwM b 2 3 (by omega) (by omega))
    (fun b => by rw [readReg64_gpr _ _ rfl]; simp [U2, RU2, read_write, sv, svR])
    (fun b => by rw [readReg64_gpr _ _ rfl]; simp [U2, RU2, read_write, sv, svR]) ?_
  let U3 : Bool → State := fun b => { E b with
    regs := RU2 b, mem := mfr (E b).mem sp' (sv b) 4, sp := sp', pc := 0x100e314#64 }
  refine mb_reach_congr (S' := U3) (fun b => by rw [slot_succ]; rfl) ?_
  -- stp x21, x22, [sp, #0x20]
  refine stepStp 0x100e314#64 0xd314 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64) (slot sp' 4)
    (fun b => sv b 4) (fun b => sv b 5) rfl rfl (by decide) (by decide)
    (fun b => ⟨WMn b 4 (by omega), (gE b).2.1, (gE b).2.2⟩)
    (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => spA _ rfl) (fun b => rfl)
    (fun b => rwM b 4 4 (by omega) (by omega))
    (fun b => by rw [slot_succ]; exact rwM b 4 5 (by omega) (by omega))
    (fun b => by rw [readReg64_gpr _ _ rfl]; simp [U3, RU2, read_write, sv, svR])
    (fun b => by rw [readReg64_gpr _ _ rfl]; simp [U3, RU2, read_write, sv, svR]) ?_
  let U4 : Bool → State := fun b => { E b with
    regs := RU2 b, mem := mfr (E b).mem sp' (sv b) 6, sp := sp', pc := 0x100e318#64 }
  refine mb_reach_congr (S' := U4) (fun b => by rw [slot_succ]; rfl) ?_
  -- mov x22, x0
  let RU5 : Bool → RegFile := fun b => ((E b).regs.write 29#5 sp').write 22#5 p.arg.a0
  let U5 : Bool → State := fun b => { E b with
    regs := RU5 b, mem := mfr (E b).mem sp' (sv b) 6, sp := sp', pc := 0x100e31c#64 }
  refine stepI 0x100e318#64 0xd318 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 0#5) .LSL 0) U5 rfl
    (fun b => ⟨WMn b 6 (by omega), (gE b).2.1, (gE b).2.2⟩) (fun b => rfl) (r0 _ (by decide) (by decide))
    (fun b => by
      rw [mu_mov64, show (U4 b).regs.read 0#5 = p.arg.a0 by simp [U4, RU2, read_write, hx0 b]]; rfl) ?_
  -- stp x23, x24, [sp, #0x30]
  refine stepStp 0x100e31c#64 0xd31c (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64) (slot sp' 6)
    (fun b => sv b 6) (fun b => sv b 7) rfl rfl (by decide) (by decide)
    (fun b => ⟨WMn b 6 (by omega), (gE b).2.1, (gE b).2.2⟩)
    (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => spA _ rfl) (fun b => rfl)
    (fun b => rwM b 6 6 (by omega) (by omega))
    (fun b => by rw [slot_succ]; exact rwM b 6 7 (by omega) (by omega))
    (fun b => by rw [readReg64_gpr _ _ rfl]; simp [U5, RU5, read_write, sv, svR])
    (fun b => by rw [readReg64_gpr _ _ rfl]; simp [U5, RU5, read_write, sv, svR]) ?_
  let U6 : Bool → State := fun b => { E b with
    regs := RU5 b, mem := mfr (E b).mem sp' (sv b) 8, sp := sp', pc := 0x100e320#64 }
  refine mb_reach_congr (S' := U6) (fun b => by rw [slot_succ]; rfl) ?_
  -- stp x25, x26, [sp, #0x40]
  refine stepStp 0x100e320#64 0xd320 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64) (slot sp' 8)
    (fun b => sv b 8) (fun b => sv b 9) rfl rfl (by decide) (by decide)
    (fun b => ⟨WMn b 8 (by omega), (gE b).2.1, (gE b).2.2⟩)
    (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => spA _ rfl) (fun b => rfl)
    (fun b => rwM b 8 8 (by omega) (by omega))
    (fun b => by rw [slot_succ]; exact rwM b 8 9 (by omega) (by omega))
    (fun b => by rw [readReg64_gpr _ _ rfl]; simp [U6, RU5, read_write, sv, svR])
    (fun b => by rw [readReg64_gpr _ _ rfl]; simp [U6, RU5, read_write, sv, svR]) ?_
  let U7 : Bool → State := fun b => { E b with
    regs := RU5 b, mem := mfr (E b).mem sp' (sv b) 10, sp := sp', pc := 0x100e324#64 }
  refine mb_reach_congr (S' := U7) (fun b => by rw [slot_succ]; rfl) ?_
  -- stp x27, x28, [sp, #0x50]
  refine stepStp 0x100e324#64 0xd324 (.gpr 27#5) (.gpr 28#5) (.Offset .sp 0x50#64) (slot sp' 10)
    (fun b => sv b 10) (fun b => sv b 11) rfl rfl (by decide) (by decide)
    (fun b => ⟨WMn b 10 (by omega), (gE b).2.1, (gE b).2.2⟩)
    (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => spA _ rfl) (fun b => rfl)
    (fun b => rwM b 10 10 (by omega) (by omega))
    (fun b => by rw [slot_succ]; exact rwM b 10 11 (by omega) (by omega))
    (fun b => by rw [readReg64_gpr _ _ rfl]; simp [U7, RU5, read_write, sv, svR])
    (fun b => by rw [readReg64_gpr _ _ rfl]; simp [U7, RU5, read_write, sv, svR]) ?_
  let U8 : Bool → State := fun b => { E b with
    regs := RU5 b, mem := mfr (E b).mem sp' (sv b) 12, sp := sp', pc := 0x100e328#64 }
  refine mb_reach_congr (S' := U8) (fun b => by rw [slot_succ]; rfl) ?_
  have g8 : Good U8 := fun b => ⟨WMn b 12 (by omega), (gE b).2.1, (gE b).2.2⟩
  -- ldr w27, [x0, #8]
  let V9 : Bool → State := fun b => { U8 b with
    regs := (U8 b).regs.write 27#5 0#64, pc := 0x100e328#64 + 4#64 }
  refine stepLdrR 0x100e328#64 0xd328 .W32 .W32 27#5 (.Offset (.gpr 0#5) 8#64) (p.arg.a0 + 8#64)
    (fun _ => 0#64) V9 rfl rfl g8 (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => rfl)
    (fun b => by simp [evalAddrMode, CpuState.readReg64, U8, RU5, read_write, hx0 b])
    (fun b => (rdMF b 8 (by omega)).2)
    (fun b => by
      show ldVal .W32 ((MF b).readSized .W32 false (p.arg.a0 + 8#64)) = 0#64
      simp [ldVal, Mem.readSized, (rdMF b 8 (by omega)).1, wait0 b]) (fun b => rfl) ?_
  have g9 : Good V9 := fun b => g8 b
  -- ldr w23, [x0]
  let V10 : Bool → State := fun b => { V9 b with
    regs := (V9 b).regs.write 23#5 (v0.setWidth 64), pc := 0x100e32c#64 + 4#64 }
  have e0 : p.arg.a0 + BitVec.ofNat 64 0 = p.arg.a0 := BitVec.add_zero _
  refine stepLdrR 0x100e32c#64 0xd32c .W32 .W32 23#5 (.Offset (.gpr 0#5) 0#64) p.arg.a0
    (fun _ => v0.setWidth 64) V10 rfl rfl g9 (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => rfl)
    (fun b => by simp [evalAddrMode, CpuState.readReg64, V9, U8, RU5, read_write, hx0 b])
    (fun b => by have := (rdMF b 0 (by omega)).2; rwa [e0] at this)
    (fun b => by
      show ldVal .W32 ((MF b).readSized .W32 false p.arg.a0) = _
      have := (rdMF b 0 (by omega)).1
      rw [e0] at this
      simp [ldVal, Mem.readSized, this, hv0 b]) (fun b => rfl) ?_
  have g10 : Good V10 := fun b => g8 b
  have x23 : ∀ b, (V10 b).regs.read 23#5 = v0.setWidth 64 := fun b => by simp [V10, read_write]
  -- mvn w24, w23
  let V11 : Bool → State := fun b => { V10 b with
    regs := (V10 b).regs.write 24#5 c24a, pc := 0x100e334#64 }
  refine stepI 0x100e330#64 0xd330 (.logicalShift .W32 .ORN (.gpr 24#5) .xzr (.gpr 23#5) .LSL 0) V11 rfl
    g10 (fun b => rfl) (r0 _ (by decide) (by decide)) (fun b => by rw [mu_mvn, x23 b]; rfl) ?_
  have g11 : Good V11 := fun b => g8 b
  -- ands w26, w23, #0xf
  have hz15 : v0 &&& 15#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using v0m
  let V12 : Bool → State := fun b => { V11 b with
    regs := (V11 b).regs.write 26#5 0#64
    pstate := { n := false, z := true, c := false, v := false }
    pc := 0x100e338#64 }
  refine stepI 0x100e334#64 0xd334 (.logicalImm .W32 .ANDS (.gpr 26#5) (.gpr 23#5) 0xf0000000f#64) V12 rfl
    g11 (fun b => rfl) (r0 _ (by decide) (by decide))
    (fun b => by
      have h23 : (V11 b).regs.read 23#5 = v0.setWidth 64 := by simp [V11, x23 b, read_write]
      have hz : BitVec.setWidth 32 ((V11 b).regs.read 23#5) &&& 15#32 = 0#32 := by
        rw [h23]; simpa using hz15
      rw [mu_ands _ hz]; rfl) ?_
  have g12 : Good V12 := fun b => g8 b
  -- and w24, w24, #0x80
  let V13 : Bool → State := fun b => { V12 b with
    regs := (V12 b).regs.write 24#5 c24, pc := 0x100e33c#64 }
  refine stepI 0x100e338#64 0xd338 (.logicalImm .W32 .AND (.gpr 24#5) (.gpr 24#5) 0x8000000080#64) V13 rfl
    g12 (fun b => rfl) (r0 _ (by decide) (by decide))
    (fun b => by
      rw [mu_and24, show (V12 b).regs.read 24#5 = c24a by simp [V12, V11, read_write]]; rfl) ?_
  have g13 : Good V13 := fun b => g8 b
  -- b.ne (not taken)
  let V14 : Bool → State := fun b => { V13 b with pc := 0x100e340#64 }
  refine stepI 0x100e33c#64 0xd33c (.bCond .NE 0x30#64) V14 rfl g13 (fun b => rfl)
    (r0 _ (by decide) (by decide)) (fun b => ?_) ?_
  · have hc : ConditionHolds .NE (V13 b).pstate = false := rfl
    simp only [execInstPure, hc, Bool.false_eq_true, if_false, CpuState.advancePC]; rfl
  have g14 : Good V14 := fun b => g8 b
  -- add x20, x0, #4
  let V15 : Bool → State := fun b => { V14 b with
    regs := (V14 b).regs.write 20#5 (p.arg.a0 + 4#64), pc := 0x100e344#64 }
  refine stepI 0x100e340#64 0xd340 (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 0#5) 4#12 false) V15 rfl
    g14 (fun b => rfl) (r0 _ (by decide) (by decide))
    (fun b => by
      rw [exec_addImm64 _ _ _ _ rfl rfl,
        show (V14 b).regs.read 0#5 = p.arg.a0 by simp [V14, V13, V12, V11, V10, V9, U8, RU5, read_write, hx0 b]]
      rfl) ?_
  have g15 : Good V15 := fun b => g8 b
  -- and w21, w23, #8
  let V16 : Bool → State := fun b => { V15 b with
    regs := (V15 b).regs.write 21#5 0#64, pc := 0x100e348#64 }
  have x23' : ∀ b, (V15 b).regs.read 23#5 = v0.setWidth 64 := fun b => by
    simp [V15, V14, V13, V12, V11, read_write, x23 b]
  refine stepI 0x100e344#64 0xd344 (.logicalImm .W32 .AND (.gpr 21#5) (.gpr 23#5) 0x800000008#64) V16 rfl
    g15 (fun b => rfl) (r0 _ (by decide) (by decide))
    (fun b => by
      rw [mu_and21 _ (by
        rw [x23' b]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_and]
        have hl := v0.isLt
        rw [Nat.mod_eq_of_lt (by omega : v0.toNat < 18446744073709551616)]
        rw [show (8:Nat) = 15 &&& 8 from rfl, ← Nat.and_assoc, show (15:Nat) = 2^4-1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, v0m]
        rfl)]
      rfl) ?_
  have g16 : Good V16 := fun b => g8 b
  -- tbz w23, #3, 0x100e460 (taken)
  let V17 : Bool → State := fun b => { V16 b with pc := 0x100e460#64 }
  refine stepI 0x100e348#64 0xd348 (.tbz .W32 false (.gpr 23#5) 3 0x118#64) V17 rfl
    g16 (fun b => rfl) (r0 _ (by decide) (by decide))
    (fun b => by
      rw [mu_tbz _ (by
        rw [show (V16 b).regs.read 23#5 = v0.setWidth 64 by simp [V16, read_write, x23' b]]
        have h : (v0.setWidth 64).getLsbD 3 = false := by
          simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
          omega
        simpa using h)]
      have e : (V16 b).pc + 0x118#64 = 0x100e460#64 := by
        show 0x100e348#64 + 0x118#64 = 0x100e460#64; decide
      rw [e]) ?_
  refine loop (E false).exclFails V17 ⟨fun b => g8 b, fun b => rfl, fun b => rfl, fun b => rfl,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · cases b
    · rfl
    · exact hlow.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  all_goals simp [V17, V16, V15, V14, V13, V12, V11, V10, V9, U8, RU5, read_write]

end Q790

end
end

section
section
/-! # q790: `ChachaPolyCt.pthreadOk` on the session-13 bundles -/

open Arm64 ChachaPolyCt

namespace Q790

theorem pthreadOk_proof : ∀ k, KernelOk k → PthreadOk (kernelProgram k) := fun k _ =>
  ⟨onceDoneOk k, onceInitOk k, keyCreateOk k, getSpecificOk k, setSpecificOk k, mutexLockOk k,
    mutexUnlockOk k⟩

end Q790

end
end

section
section
open ChachaPolyCt

theorem ChachaPolyCt.pthreadOk_dev : ∀ k, KernelOk k → PthreadOk (kernelProgram k) :=
  Q790.pthreadOk_proof

end
end

section
open ChachaPolyCt
open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → PthreadOk (kernelProgram k) := by
  apply ChachaPolyCt.pthreadOk_dev <;> assumption

end
